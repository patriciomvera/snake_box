import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (lf 12081004712) (lf 12027736546106405347334) (lf 13282196226605859799080)) (node (node (lf 1140973575) (lf 138548666662936) (lf 1140973575) (lf 1140973575)) (lf 15906218125) (lf 1695823) (lf 68727597867123)) (node (node (lf 10182981059645553156114) (lf 136354072559706) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816619602099) (lf 1089990970954113170) (lf 3162371)) (node (lf 6107127819) (lf 103916399648939) (lf 1558296054712647706) (lf 3277113))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 7047028807) (lf 68727060930605)) (node (node (lf 113811198713999) (lf 102266795671606) (lf 113811198713999) (lf 113811198713999)) (lf 792729753094504590) (lf 1712209) (lf 1135043461982617780)) (node (node (lf 1677910023) (lf 138555109113976) (lf 1677910023) (lf 1677910023)) (lf 3825639445) (lf 16443449557) (lf 3244303)) (node (lf 103914654638235) (lf 68723570860077) (lf 6241820701) (lf 3195205))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (lf 11879653513) (lf 8560262142083443769480) (lf 13577380161132188991568)) (node (node (lf 114910844559497) (lf 131953878499386) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446929) (lf 132505178595473) (lf 2072819)) (node (lf 118209782161559) (lf 1396146674501730326) (lf 118761685926086) (lf 3440927)) (node (lf 157232310435854) (lf 139101174472877) (lf 6241853521) (lf 3539279))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 6241787981) (lf 63228563054643)) (node (node (lf 3422773267) (lf 1687630) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 12470404365078758055954) (lf 16980549821)) (node (lf 119307280507017) (lf 35737953542169) (lf 8120901657) (lf 3326251)) (node (lf 2214797329) (lf 12953551008) (lf 128108608643239) (lf 3342685)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (lf 56628540153895) (lf 113812943986823) (lf 136904835915977)) (node (node (lf 3154239499) (lf 113260167282716) (lf 3154239499) (lf 3154239499)) (lf 26941189349391) (lf 1504246261309063238) (lf 68727597867093)) (node (node (lf 99516339626131) (lf 133056342933606) (lf 99516339626131) (lf 99516339626131)) (lf 102816619585683) (lf 7852433491) (lf 3227907)) (node (lf 102814874558611) (lf 12550824107) (lf 121510733439131) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (lf 1035923583082487942) (lf 7047159881) (lf 139104396091597)) (node (node (lf 927820697673220230) (lf 119858981978166) (lf 927820697673220230) (lf 927820697673220230)) (lf 96218677297294) (lf 5436465169) (lf 66527500640313)) (node (lf 3691175955) (lf 12148170901) (lf 9003002018649834406036) (lf 3211543)) (node (lf 103914386137229) (lf 68723839311901) (lf 105181121517887267174711324) (lf 3342661))) (node (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (lf 32438747504683) (lf 1486230763086635018) (lf 132507057856721)) (node (node (lf 7674638247921714299016) (lf 113262583201856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 941365585509941392) (lf 1990843)) (node (lf 963853893275631750) (lf 12282380454) (lf 1777753) (lf 3178789)) (node (lf 4362346525) (lf 9298023808194401697964) (lf 1585337443753328672) (lf 3342675))) (node (node (node (lf 112709673787531) (lf 85772107743256) (lf 112709673787531) (lf 112709673787531)) (lf 3288702989) (lf 7315496973) (lf 1666395090623021106)) (node (node (lf 10403094675) (lf 138552290541646) (lf 10403094675) (lf 10403094675)) (lf 8855301943827363070096) (lf 133605092925651) (lf 1139544861982818492)) (node (lf 972861642219094152) (lf 66524816023577) (lf 119311441764505) (lf 3506479)) (node (lf 106113677893785) (lf 178126521466952) (lf 127558852591782) (lf 3440993)))) (node (node (node (node (lf 2617319431) (lf 3539313) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 127007486173319) (lf 136905372803241)) (node (node (lf 5301723143) (lf 1277980) (lf 5301723143) (lf 5301723143)) (lf 1360113478899417126) (lf 114912858300615) (lf 13724936103172250435636)) (node (node (lf 117108525703317) (lf 1982578) (lf 117108525703317) (lf 117108525703317)) (lf 1089971177462849682) (lf 7852499029) (lf 3350935)) (node (lf 120409073868947) (lf 1548349) (lf 990912328639266970) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670247) (lf 15638012103) (lf 138554573168844)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 7583965257) (lf 13872528070709319761976)) (node (lf 5838659591) (lf 16443154581) (lf 1540279456911474758) (lf 3522841)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 121510733389981) (lf 3342663))) (node (node (node (lf 11476770955) (lf 100065222246416) (lf 11476770955) (lf 11476770955)) (lf 102816082665643) (lf 120410282221707) (lf 132506990739664)) (node (node (lf 1204243) (lf 1572928) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 1728595) (lf 68727329366077)) (node (lf 1253401) (lf 100617260679318) (lf 8120901719) (lf 3309861)) (node (lf 270361) (lf 35738221944865) (lf 23757471843) (lf 3490135))) (node (node (node (lf 95118293082253) (lf 113259898847256) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 13758980237) (lf 134706483716275)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 133604958691475) (lf 1056893)) (node (lf 1946378259) (lf 33539064487979) (lf 136903762026649) (lf 3277107)) (node (lf 105563922071704) (lf 14228750536) (lf 62129454243913) (lf 3539297)))) (node (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 1035945575462789254) (lf 1117020816129196200)) (node (node (lf 96216999387275) (lf 138548935098396) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510375) (lf 936862535504150670) (lf 139104933028053)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 14832804051) (lf 3547567)) (node (lf 981886983751221386) (lf 68723839311931) (lf 8389369947) (lf 3506497))) (node (node (node (lf 900812294115631238) (lf 3506557) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046897705) (lf 14027399305) (lf 1974385)) (node (node (lf 97317584773263) (lf 117660227125306) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688721) (lf 132505178595533) (lf 16712106200)) (node (lf 100615582834835) (lf 31339772796951) (lf 119311441748167) (lf 3490077)) (node (lf 2214780943) (lf 103916399599773) (lf 1135028616763703500) (lf 3359055))) (node (node (node (lf 13624270987) (lf 117657408552976) (lf 13624270987) (lf 13624270987)) (lf 102266259734699) (lf 119860459298954) (lf 132506722107568)) (node (node (lf 5570207763) (lf 138551351017536) (lf 5570207763) (lf 5570207763)) (lf 132504104607917) (lf 63228026216531) (lf 14020102025498824900668)) (node (lf 84628054252200188107210760) (lf 35737953558553) (lf 8120901717) (lf 3309863)) (node (lf 2214830105) (lf 11806492703664302850080) (lf 57731273482279) (lf 3391835))) (node (node (node (lf 918828892453707914) (lf 1245208) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 15906611405) (lf 16309182643)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 1089990970954121427) (lf 8658034753)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 1794139) (lf 3424567)) (node (lf 160532187676712) (lf 56629748359175) (lf 66528037642313) (lf 3424615))))) (node (node (node (node (node (lf 141838208024582) (lf 3244397) (lf 141838208024582) (lf 141838208024582)) (lf 1368103) (lf 12027736550504451858438) (lf 136905372803303)) (node (node (lf 3154255887) (lf 100066027552796) (lf 3154255887) (lf 3154255887)) (lf 8707709976289488486540) (lf 44535523139599) (lf 66528306159701)) (node (node (lf 86321931657363) (lf 138553095848026) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 1744981) (lf 3187075)) (node (lf 6107389979) (lf 12685107379) (lf 1558296054712582170) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 5973352521) (lf 68726792233005)) (node (node (lf 113811198697611) (lf 105565330604086) (lf 113811198697611) (lf 113811198697611)) (lf 96768768688294) (lf 5436465229) (lf 2039929)) (node (lf 3691192343) (lf 7852204085) (lf 14564368533) (lf 3178773)) (node (lf 103914386186389) (lf 68723570860061) (lf 8389369933) (lf 3227973))) (node (node (node (lf 1812062219) (lf 3441023) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 1663051) (lf 13577380161132188991536)) (node (node (lf 114910844690577) (lf 133053390143546) (lf 114910844690577) (lf 114910844690577)) (lf 91882494582086001678942224) (lf 132505178579089) (lf 2072795)) (node (lf 118209782145171) (lf 1396146124410372118) (lf 118761685926038) (lf 3473695)) (node (lf 157231907782670) (lf 139101174472861) (lf 6241853473) (lf 3244369))) (node (node (node (lf 9887797121270329483274) (lf 133050571571216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4094009387) (lf 7315529805) (lf 1666395641519816786)) (node (node (lf 5570256915) (lf 131955220676686) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 12470512451469814947858) (lf 16980484317)) (node (lf 119307817394325) (lf 66524816023605) (lf 66526426767385) (lf 3359023)) (node (lf 4362346521) (lf 106115489988768) (lf 128108608413863) (lf 3318163)))) (node (node (node (node (lf 9799024774) (lf 3457393) (lf 9799024774) (lf 9799024774)) (lf 30239724199943) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 5301723147) (lf 117658213859356) (lf 5301723147) (lf 5301723147)) (lf 26941189316623) (lf 1504246261309063182) (lf 68727597867061)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 133603213631667) (lf 6241853525) (lf 3285391)) (node (lf 120407060603027) (lf 12550824091) (lf 14832853195) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (lf 1035927981128999046) (lf 7047028745) (lf 139104396091565)) (node (node (lf 927837190414786698) (lf 126456051843126) (lf 927837190414786698) (lf 927837190414786698)) (lf 1450033) (lf 62127843434513) (lf 13872528070710125199448)) (node (lf 5838659603) (lf 16443154611) (lf 1761367) (lf 3375385)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 139103053766869) (lf 3162439))) (node (node (node (lf 5033385995) (lf 83572547584016) (lf 5033385995) (lf 5033385995)) (lf 32438747488267) (lf 1486237360156401674) (lf 132507057856689)) (node (node (lf 7674638256168252850316) (lf 117660629778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 1080978823360118928) (lf 1794235)) (node (lf 963870386017198226) (lf 12282380438) (lf 5973401685) (lf 3195173)) (node (lf 270365) (lf 9298010295745849426076) (lf 1585337443753263136) (lf 3359063))) (node (node (node (lf 95118293049483) (lf 100065759117336) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 14027432139) (lf 16443662563)) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 118211795902611) (lf 3129472)) (node (lf 972865490711134344) (lf 94300641405253634983526424) (lf 136903762043081) (lf 3522863)) (node (lf 106113677893777) (lf 1679561) (lf 127008761233574) (lf 3473761)))) (node (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (lf 10847144907794660253702) (lf 127008023044231) (lf 136904835670185)) (node (node (lf 43433863536647) (lf 131951865233436) (lf 43433863536647) (lf 43433863536647)) (lf 1360113478899417102) (lf 114912858300559) (lf 139104933028083)) (node (node (lf 117110136316053) (lf 2031736) (lf 117110136316053) (lf 117110136316053)) (lf 1089973376486105234) (lf 6241820693) (lf 3449251)) (node (lf 120409073868939) (lf 35738222026805) (lf 1810525) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 13490512009) (lf 138554573168812)) (node (node (lf 44533509398543) (lf 138550679928886) (lf 44533509398543) (lf 44533509398543)) (lf 62125695688745) (lf 5436416017) (lf 136905641238745)) (node (lf 5838921751) (lf 1098981675319574676) (lf 1540279456911474710) (lf 3244315)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 139103053766813) (lf 3162443))) (node (node (node (lf 13624254603) (lf 102264245534736) (lf 13624254603) (lf 13624254603)) (lf 96218878664843) (lf 120410416439435) (lf 132506990739632)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 50033618231379) (lf 68727329235005)) (node (lf 48932092846103) (lf 35737953558581) (lf 5973401625) (lf 3326245)) (node (lf 4362346513) (lf 11806492703664571351088) (lf 1884387) (lf 3539287))) (node (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 14832771277) (lf 134706483585203)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 32439284424723) (lf 133605361377491) (lf 8658067521)) (node (lf 1946378251) (lf 33539064487963) (lf 136903761928345) (lf 3309875)) (node (lf 105563922071696) (lf 1630279) (lf 62129454243881) (lf 3162467)))) (node (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 1646665) (lf 1117024664621220008)) (node (node (lf 113809185431691) (lf 105564793733166) (lf 113809185431691) (lf 113809185431691)) (lf 97318524510351) (lf 114363102478478) (lf 139104933028021)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074931) (lf 16443416787) (lf 3383707)) (node (lf 1286173) (lf 33539064504349) (lf 6241869853) (lf 3522881))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879653543) (lf 15638143177) (lf 62129722695729)) (node (node (lf 114909770817679) (lf 119859250413626) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446957) (lf 114912858316945) (lf 136905574121688)) (node (lf 118207768879251) (lf 31339772698647) (lf 119311441748119) (lf 3522845)) (node (lf 1812127759) (lf 106115557138589) (lf 995415378645057692) (lf 3440975))) (node (node (node (lf 11476885643) (lf 119856431841296) (lf 11476885643) (lf 11476885643)) (lf 95669055742090) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 50033618214931) (lf 14020102025498824769596)) (node (lf 84122774184073) (lf 66524816023607) (lf 5973385241) (lf 3162411)) (node (lf 35736342732817) (lf 106115557105825) (lf 1612345848116297766) (lf 3490139))) (node (node (node (lf 918828892453732493) (lf 131951596797976) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906250925) (lf 14832738445) (lf 133605898215603)) (node (node (lf 7748434236364146507923) (lf 1785946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289668611578937106450) (lf 981902380739747986) (lf 1056881)) (node (lf 3959644179) (lf 1414163272303001626) (lf 51133398278171) (lf 3506487)) (node (lf 1417385) (lf 56630687948871) (lf 66528037642281) (lf 3457383))))) (node (node (node (node (node (lf 1138823) (lf 3309933) (lf 1138823) (lf 1138823)) (lf 30239724216359) (lf 118211393167559) (lf 132506789404873)) (node (node (lf 5301739535) (lf 102265050841116) (lf 5301739535) (lf 5301739535)) (lf 1433647) (lf 44535523106831) (lf 66528306159669)) (node (node (lf 99516071190675) (lf 1884262) (lf 99516071190675) (lf 99516071190675)) (lf 133602945179827) (lf 5973385299) (lf 3195139)) (node (lf 50031738707979) (lf 12685107371) (lf 1558295504352788506) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 7047094345) (lf 1639371844329504812)) (node (node (lf 113811198697607) (lf 113261912113206) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688270) (lf 5436465225) (lf 66528306077785)) (node (lf 5838675991) (lf 7852236853) (lf 16443482325) (lf 3277077)) (node (lf 121508719730843) (lf 68723839311925) (lf 6241755165) (lf 3260741))) (node (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 50033081294923) (lf 13577380161132188794928)) (node (node (lf 6493974569610265067656) (lf 136351925076026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783085) (lf 132505178546321) (lf 2072763)) (node (lf 118209782145159) (lf 100617327796375) (lf 118761685827734) (lf 3490079)) (node (lf 1318945) (lf 139100905971869) (lf 1585337443753328720) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 136349106503696) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 5436448781) (lf 1666395641519816754)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320616) (lf 12470512453668838203410) (lf 16980484285)) (node (lf 119307817394313) (lf 35737953443865) (lf 103972048106303450790821912) (lf 3408175)) (node (lf 4362346513) (lf 12953452704) (lf 127558852821190) (lf 3375457)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 43433863536651) (lf 119857237147676) (lf 43433863536651) (lf 43433863536651)) (lf 25841409253391) (lf 1504246261309030414) (lf 13724918087124272185396)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 133602945163411) (lf 7852466261) (lf 3293443)) (node (lf 102814874558603) (lf 12550758555) (lf 14698569931) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (lf 1035927981531652230) (lf 14027399367) (lf 132507057627309)) (node (node (lf 927837190414786694) (lf 1490998) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622125) (lf 7583965261) (lf 13872528070710125199416)) (node (lf 47832446984211) (lf 12685058197) (lf 48934106587159) (lf 3424537)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3211591))) (node (node (node (lf 9597722763) (lf 85771570872336) (lf 9597722763) (lf 9597722763)) (lf 1342097980676988938) (lf 120410416455883) (lf 132507057660081)) (node (node (lf 7674638256168252850312) (lf 119859653066816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 1080978823360086160) (lf 138554707230906)) (node (lf 963870386017198214) (lf 100617260679318) (lf 66526426882133) (lf 3227941)) (node (lf 2214797329) (lf 1581121) (lf 1585337443484827680) (lf 3408215))) (node (node (node (lf 112710479093899) (lf 102264782405656) (lf 112710479093899) (lf 112710479093899)) (lf 7315365933) (lf 14832738507) (lf 16443662547)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 32439284441139) (lf 133605361361107) (lf 8658067577)) (node (lf 972865490711117960) (lf 94300641436780481642561560) (lf 119311441666201) (lf 3211569)) (node (lf 106113677861009) (lf 1745097) (lf 1908841) (lf 3490145)))) (node (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (lf 10847144912192706764806) (lf 963883583378350214) (lf 1117024664621465800)) (node (node (lf 5301985295) (lf 133051376877596) (lf 5301985295) (lf 5301985295)) (lf 1360113478899384334) (lf 114912858267791) (lf 136905641320661)) (node (node (lf 117110136348821) (lf 2064508) (lf 117110136348821) (lf 117110136348821)) (lf 1089973376620322962) (lf 7852433429) (lf 3482023)) (node (lf 981886983818403986) (lf 35738222026797) (lf 6241869909) (lf 3440961))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 14564335817) (lf 131957301805228)) (node (node (lf 88520417992841) (lf 105565599039546) (lf 88520417992841) (lf 88520417992841)) (lf 35737416622097) (lf 7583965201) (lf 136905574121688)) (node (lf 47832446984199) (lf 1499191) (lf 1540279456911376406) (lf 3326235)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 139103053717661) (lf 3293515))) (node (node (node (lf 10403045515) (lf 105562780467216) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 119860593524939) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 133053792796736) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 63227757764691) (lf 68726792364093)) (node (lf 48932092846101) (lf 66524279136309) (lf 66526426882121) (lf 3162407)) (node (lf 270353) (lf 11806492703664571351072) (lf 1982691) (lf 3211609))) (node (node (node (lf 112711552966797) (lf 119856968712216) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 15906513101) (lf 16309313747)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 120410953375891) (lf 8658034801)) (node (lf 3959660571) (lf 33539064422427) (lf 977398781112287384) (lf 3359031)) (node (lf 105563922038928) (lf 56630151028807) (lf 66527500755017) (lf 3309923)))) (node (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 5436416071) (lf 1941613)) (node (node (lf 96216999387271) (lf 1425454) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 114363102445710) (lf 136905641074869)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 7852171315) (lf 14295916693) (lf 3244301)) (node (lf 85837127663781805736280084) (lf 68723570860085) (lf 68725718605853) (lf 3547567))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 14564270217) (lf 62129722499121)) (node (node (lf 114910844559501) (lf 126456320278586) (lf 114910844559501) (lf 114910844559501)) (lf 35737416572945) (lf 132505178595529) (lf 16712007896)) (node (lf 100615582834823) (lf 1396146674501828646) (lf 119311441649815) (lf 3359007)) (node (lf 157232310468630) (lf 139101174472885) (lf 1135028616763703452) (lf 3457359))) (node (node (node (lf 13624369291) (lf 126453501706256) (lf 13624369291) (lf 13624369291)) (lf 102266125508746) (lf 5436448843) (lf 1990771)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 106114751733905) (lf 63227757748243) (lf 14020102025498287898684)) (node (lf 119307280507029) (lf 66524279136297) (lf 8120901705) (lf 3244331)) (node (lf 2214830097) (lf 106115489988768) (lf 1612345848116068390) (lf 3539291))) (node (node (node (lf 1171471) (lf 133051108442136) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 15906480269) (lf 1099011914909499570)) (node (node (lf 1220629) (lf 131956025983066) (lf 1220629) (lf 1220629)) (lf 11289920813158069854226) (lf 1089988771796639890) (lf 8657969217)) (node (lf 6107127827) (lf 1414163272302936090) (lf 51133398212635) (lf 3522871)) (node (lf 1482921) (lf 56630687883271) (lf 13282160193960348811304) (lf 3211625))))) (node (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 43433863553039) (lf 105563585773596) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349415) (lf 43435743043599) (lf 68727329415253)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 102816485367955) (lf 6241820755) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 12685107355) (lf 14832853203) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (lf 819750800968704134) (lf 5436416009) (lf 1639378441399271468)) (node (node (lf 783705509597364358) (lf 117659958689846) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768655502) (lf 7583965263) (lf 66528305946681)) (node (lf 47832447000599) (lf 12685058227) (lf 16443416725) (lf 3162391)) (node (lf 103914654638221) (lf 68723839311917) (lf 8389369885) (lf 3293509))) (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (lf 1400875) (lf 50033081278475) (lf 13577380161131920359472)) (node (node (lf 7674566190327676371080) (lf 138550948364346) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524526737) (lf 1080978823360118984) (lf 1990875)) (node (lf 819738705199775878) (lf 100617260679318) (lf 118211594469526) (lf 3522847)) (node (lf 2214830105) (lf 139100905906333) (lf 1585317652275527712) (lf 3293523))) (node (node (node (lf 95117487743115) (lf 138548129792016) (lf 95117487743115) (lf 95117487743115)) (lf 4094042157) (lf 7315628109) (lf 1666395641519685682)) (node (node (lf 10134659219) (lf 136353267253326) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 120410953392339) (lf 139104664395965)) (node (lf 972865490711134356) (lf 66524816023593) (lf 136903762043093) (lf 3457327)) (node (lf 88521223381137) (lf 696397) (lf 127558852821158) (lf 3408225)))) (node (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (lf 56628003266567) (lf 118211393151111) (lf 136905372803273)) (node (node (lf 3154239495) (lf 126454307012636) (lf 3154239495) (lf 3154239495)) (lf 11142049619144025096206) (lf 1504245711217672206) (lf 13724936101522781667380)) (node (node (lf 99516339658901) (lf 1966192) (lf 99516339658901) (lf 99516339658901)) (lf 837769598330101906) (lf 5973385237) (lf 3326211)) (node (lf 120407060603019) (lf 846779546229620890) (lf 14698504347) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 14564270279) (lf 139104127393965)) (node (node (lf 927837190347636870) (lf 131953610063926) (lf 927837190347636870) (lf 927837190347636870)) (lf 62125695688749) (lf 5436448785) (lf 13872528070710125068344)) (node (lf 3691175943) (lf 16443220149) (lf 48934106488855) (lf 3490073)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 139103053766861) (lf 3293511))) (node (node (node (lf 10403029131) (lf 95667175669776) (lf 10403029131) (lf 10403029131)) (lf 1342104577746755594) (lf 113813212455051) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 1080978823225868432) (lf 2072701)) (node (lf 963870385950048390) (lf 12282282134) (lf 5973401673) (lf 3260709)) (node (lf 4362346521) (lf 35738222010417) (lf 23757373539) (lf 3424599))) (node (node (node (lf 112711552835723) (lf 105563317338136) (lf 112711552835723) (lf 112711552835723)) (lf 7315234829) (lf 15906480331) (lf 16443662515)) (node (node (lf 10403111059) (lf 1753174) (lf 10403111059) (lf 10403111059)) (lf 63225610018867) (lf 120410819158163) (lf 8658067569)) (node (lf 1269787) (lf 1531963) (lf 136903762043033) (lf 3162419)) (node (lf 88521156264080) (lf 1745101) (lf 66528037642343) (lf 3514795)))) (node (node (node (node (lf 4764852231) (lf 3424627) (lf 4764852231) (lf 4764852231)) (lf 100617059377319) (lf 1035941177416278150) (lf 1080992019110232232)) (node (node (lf 81605370723237347941498886) (lf 136349911810076) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360112928808026126) (lf 114363102478534) (lf 136905641320629)) (node (node (lf 954848893111279762) (lf 133057014022256) (lf 954848893111279762) (lf 954848893111279762)) (lf 1482805) (lf 14564368595) (lf 3514795)) (node (lf 981886983818403978) (lf 35738222026781) (lf 6241869901) (lf 3473729))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 15638077641) (lf 138554371571884)) (node (node (lf 114908697059465) (lf 113262180548666) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 16712106216)) (node (lf 84023517546404981246148614) (lf 31339772796967) (lf 1540278906820018198) (lf 3391773)) (node (lf 2214813711) (lf 103916399665309) (lf 139103053652125) (lf 3342667))) (node (node (node (lf 11476787339) (lf 113259361976336) (lf 11476787339) (lf 11476787339)) (lf 102816082649227) (lf 113263389532298) (lf 132506990543024)) (node (node (lf 3422724115) (lf 136352327729216) (lf 3422724115) (lf 3422724115)) (lf 106114751766673) (lf 63228026200147) (lf 14020102025498824900700)) (node (lf 84628054252200188107210772) (lf 35737953558569) (lf 66526426882073) (lf 3211559)) (node (lf 532513) (lf 11806492703664571285536) (lf 1892455) (lf 3359067))) (node (node (node (lf 918828891648401546) (lf 126454038577176) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 14027432077) (lf 16309313715)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 133605092909203) (lf 1056889)) (node (lf 6107144219) (lf 32439015923739) (lf 1117012018828214424) (lf 3408183)) (node (lf 368681) (lf 56630687899719) (lf 66527500754985) (lf 3342691)))) (node (node (node (node (lf 9597689991) (lf 3342709) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 5973286983) (lf 68727060930637)) (node (node (lf 113809185431687) (lf 131953073193006) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 113813011087502) (lf 1135041812513849524)) (node (node (lf 1677910035) (lf 138554706460786) (lf 1677910035) (lf 1677910035)) (lf 4094107701) (lf 14832836821) (lf 3162383)) (node (lf 85837127663781805736280076) (lf 33539064438813) (lf 8389369941) (lf 3178821))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (lf 15637749927) (lf 15638012041) (lf 62129454063665)) (node (node (lf 114909770817673) (lf 1523770) (lf 114909770817673) (lf 114909770817673)) (lf 62126769446953) (lf 114912858284177) (lf 136905574121688)) (node (lf 118207768879239) (lf 1396146674501828630) (lf 118211661586583) (lf 3408159)) (node (lf 157232310468622) (lf 106115557073053) (lf 1135028616763637916) (lf 3490127))) (node (node (node (lf 13624500363) (lf 1179664) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 6241755211) (lf 64329148424243)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 132504104607913) (lf 63228026183699) (lf 16980549869)) (node (lf 119307817394327) (lf 66524279136281) (lf 5973286937) (lf 3309867)) (node (lf 4362346525) (lf 12953551024) (lf 1612345298024710182) (lf 3244381))) (node (node (node (lf 1140973579) (lf 136349643374616) (lf 1140973579) (lf 1140973579)) (lf 15906349229) (lf 8707854109071898132620) (lf 2007157)) (node (node (lf 10182981059645284720658) (lf 133055537627226) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11289920815357093109778) (lf 1089990970819895442) (lf 1056833)) (node (lf 3959644171) (lf 1414162721943142426) (lf 1558296054712647754) (lf 3211577)) (node (lf 1482925) (lf 12027664488512367419398) (lf 13282196222757367775272) (lf 3309929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e15c82c11135 0x226c42782b710a9 0x226e2538488909f 0x126a491c43507e1) (w 0xa4a492c49f085a 0x20fc39e49278106 0x21da494c7910e7b 0x24b62f7892b8ac2)) (q (w 0xf5a497c83f0f21 0x158443d49319252 0x60c0de49339232 0x240446281d7126b) (w 0x28425d849a926f 0x1e6e38c879a9273 0x209a495c92b1215 0x1e563ca893b9052))) (q (q (w 0x15da49ec3d90d5a 0x15b41f8493f886a 0x1d8e41f87629283 0x209c4a1c8290fd1) (w 0x251635785cd104f 0x1aaa4a3c1d70b99 0x1cf43f249498bde 0x1baa4a6c1c11297)) (q (w 0x208a38dc71b107a 0x20fc3f2494f907e 0x254e41f883c92a3 0x255e37589558fca) (w 0x20fc3c149598b9a 0x21724adc7e50f07 0x1fea4aec907096a 0x254c41147fb8e2a)))) (q (q (q (w 0x1dd24afc6eb12a7 0x10dc30d494f929e 0x258e11f861a92c3 0x2a4b2c0250939) (w 0x11ac491496780b2 0x20224b5c49d12d3 0xfc24b6c83d107e 0xfc24b7c4bb097e)) (q (w 0x1c643a34971889e 0x1e8c410880292e7 0xa424bac3e90c4e 0xadc1ec4977841a) (w 0x23f42cd889292f3 0x25f642386ea92f7 0x1d1c37587191091 0x25fe1cb88928e8f))) (q (q (w 0x22324c0c3f30939 0xd2a4c1c3d5072e 0x7842e64985823a 0x60c0df4987896a) (w 0x127a4c5c1d71313 0x1aa4323496b92d6 0x20241ec85cd131b 0x1dba4c7c7910fca)) (q (w 0xbf43a4876f905a 0xd6c19e42fd83f2 0x10c42f186189323 0x265622784969327) (w 0xe641e949978972 0xbc20582289333 0x105c25c83f09337 0x48c0e0499d885a))))) (q (q (q (q (w 0x1e0c3c8499f83a2 0x1c2c3a781f89343 0x25a24d2c7251347 0x20843d149698a2e) (w 0x26a611085e6934f 0x26ae381875b0499 0x7024d6c56f0d79 0xfa24d7c3d71252)) (q (w 0x2a3d2c70b0f4a 0x20d43f349b184ae 0x1fbc3f649b39066 0x172c4dbc799136b) (w 0x1ef640687bc9373 0x1efa4ddc2df07c9 0xef410047bf8fde 0x1de63898778937b))) (q (q (w 0x1e4a4dfc94b0b95 0xf5c4e0c833106a 0x62c0c7800a9387 0x6240c6800a938b) (w 0x1f5e41f87d6938f 0x20d43c249c98fca 0x22ea4e5c73f0f0b 0xf5a4e2c9c7138a)) (q (w 0x269407f49b99372 0x7e44d5874881ff 0xfa438887a8934b 0x103424b49ab8ea6) (w 0x273e27a800a939b 0x2502421c8430dd5 0x1ecc22449418ad2 0x27461f4879f0e06)))) (q (q (q (w 0x6524e9c7150ecd 0x1dd20cac1970012 0x1c5c3bd4197907e 0x27563a283410eeb) (w 0x1d044ebc8290f9d 0x1f2a4edc53513b3 0x1de43a047cb907e 0x1d9c406884493bb)) (q (w 0x277e14a880d8dd6 0xa543b5c7190ed5 0x278e16283e293c3 0x8841a849e58782) (w 0x16be2d783f093cf 0x27a645385511161 0x20ca4f5c7cb0fc9 0x1c5c3a249ed906a))) (q (q (w 0x27c62b786b893df 0x1d2a4f9c23f0401 0x1dfe0fc877f105e 0x1da24fac2c50401) (w 0x1c5e3a282950e2e 0x1d3c17f870b0ee1 0x1d3e3cf83e88e17 0x1c460fc87110ea5)) (q (w 0x1d4e1f483210f52 0x27d23b8c6930d71 0x1a5c4f949f58596 0x8024f9c6b90d7a) (w 0x1d2c0fc49f7875e 0x1dfc1b647078e0e 0xe3c36483108e97 0xa543b187e493f3)))))) (q (q (q (q (q (w 0x27f64db83d693f7 0xdaa4ffc4f50a85 0xb4c1ef436b8efe 0xdec3c287768eff) (w 0x114c00547778686 0x280e184800a9403 0x1f943dcc83f0f71 0x281e41a87d8940b)) (q (w 0x28262c087cd8f9a 0x177a505c7f90bb9 0x1c4c5054a0d8cc2 0x282e10b82008e27) (w 0x283e1e082d907c5 0x7024c9c23f1325 0x1d9e3b387150e86 0x127424b8059014d))) (q (q (w 0x28461938348814f 0xaa2509c22113ea 0x106402f8a158442 0x285e051849d0936) (w 0x28661cc83971131 0x1bac1eb892f1079 0x223a50dc3a9125f 0x235250ec8bd072e)) (q (w 0x1b2c36488cd09b2 0x22441d48914943f 0x288e2f785dc9443 0xa9208dc3290235) (w 0x289e0518a2584ae 0x6ca3b3c7670529 0x150a514c5b7078e 0x28b62b48a2b89d6)))) (q (q (q (w 0x195c32984370c31 0x85c16582a6945f 0x22f40ba888e9463 0x211e3f788469467) (w 0x1d1c0e047458e8a 0x4e4184834a946b 0x10d421d8658946f 0x10d423584ce9473)) (q (w 0x202a51dc49d093e 0xfbc2674a3d8e2a 0x104424e4a3f87da 0x205e41488169483) (w 0x204a521c46b08b1 0x11d431b4813907e 0x196241fc6590ca6 0xfac23a8a458c32))) (q (q (w 0xf52523ca2f0c6e 0x208c3584a499382 0x20964f688249497 0x1c02526c79107a9) (w 0xc3a48a4f905a 0x1a0c3574a5183f2 0x29562b086ae94a7 0x234240ac8351029)) (q (w 0x29664898a5786b6 0x1c0638187010005 0x1272381c42d0831 0x1a043334a5b805a) (w 0x127c381849a94bb 0xa9c138825c8e07 0xd6c43f4a5f8552 0xf2c1ef4a6186b2))))) (q (q (q (q (w 0x298e0fd81fd05be 0x2a532c4bd07e1 0x1c643c54a6781de 0x1e2e1af8a548e33) (w 0x1b5a52ac20d0bbd 0xd6c1ec4a698b4e 0x202c38a879694d7 0x17bc25a86468e2b)) (q (w 0x16ae2d585ae8f2f 0xa922d7c40f0015 0xa92405c27304ee 0xbd41bd4a6d8476) (w 0x29c6152889c94df 0x1272539c51b09f9 0xcac1884a75897a 0x1936326863494ef))) (q (q (w 0x1f1253cc71906f1 0x29ee3cf87c5905a 0x23a23d9c82d0f65 0xad44304a7d8d02) (w 0xa1415b8a7f913e 0x29fe4278a7e9503 0x235a541c2eb0695 0x10bc20b4a8586be)) (q (w 0x1fe2543c5470a86 0xc4c1a547f99052 0x2a2e206849e9513 0x2a36015802f0a8d) (w 0x1262547c51f07e1 0x125a548c027005e 0x7fc1744a93880a 0x25a64b48544952b)))) (q (q (q (w 0x194432b82430c31 0x2a662078546952f 0x1af254dc51907e1 0x293c3cf4a9d8486) (w 0xf823cfc3e90006 0xc3e1878a4f864e 0xbb617682f314a1 0x7e254fc0250015)) (q (w 0x9dc1f049ab9356 0x10bc20a4aa187ca 0x27f64fe85c89547 0x16f62de83ef0b7d) (w 0x127a2dfc4b50b99 0x1fbc4074aa580ba 0x1c2e38581f8901f 0x6f4553c94b0b91))) (q (q (w 0x2aae09281bc9553 0x1cfa556c3030695 0x254c3574aaf906a 0x2ac634089538dd6) (w 0x2102559c9570b91 0x1bac2bf8ab5940e 0x1e7a55bc6f10b32 0x17a2223c445088e)) (q (w 0x70255cc437085a 0xf5255dc33f13ba 0x18da55ec6f30752 0x10cc01d4abf88f2) (w 0x180c32c40238046 0x14d44f585cc9583 0x2b160f483e09587 0x24d43eccaaf0fb1))))))) (q (q (q (q (q (q (w 0x1f0a557c1830b06 0x1e7a4d3c3e9134e 0x1962269c4db09a6 0xf6435882ab0bda) (w 0x9ec55f4ac786d2 0x802564c6590ca2 0x8640058acb84a6 0x252c2e64acd8446)) (q (w 0x12a4568c1bf159f 0x5d40de4ad3810a 0x2b5e206854695ab 0xaa256cc5990b05) (w 0x9c0534a6d94da 0x15424d4adb893a 0x27242e44add80ba 0x1d140df4adf8b02))) (q (q (w 0x1e3c3db47458dd6 0x2b8600184490e1e 0x1f423f6c80f0fd9 0x277419f47758eea) (w 0x1f3c4a185c8901f 0x14cc4ec81c08f9f 0x2b3e56781bc9287 0x6f2571c4a70c81)) (q (w 0x179a4edc13313b6 0x1732572c21d0c0e 0x15842e44ae7894a 0x2bae11d822895d3) (w 0x1f42576c3c307c1 0x14d4423c6eb108e 0x2bc642086ea95df 0x2aca579c5a71565)))) (q (q (q (w 0xecc5624af58b32 0x20cc41a884095ef 0x210636b88338dd6 0x2b123d4c7a907d1) (w 0x270436e4af98786 0x49c0f18ac29383 0x20f44a885c495f7 0x1f463f787d0907b)) (q (w 0x21224a8c13315dd 0x1bac1bf8afd8e32 0x1fc43cd8abc95ff 0x1df63ce877c957b) (w 0x2c06375833f1092 0x2c0e2a0802d0a85 0x125a582c1e31565 0xd0a583c49b0052))) (q (q (w 0x105c2a04b098efa 0x2c1c20c4b0b9606 0x129c3224b0d892e 0xd2c0158228961f) (w 0x4cc0de4b118692 0x25b64b686ea9627 0x1a3c3d387e31039 0xb8c1f24b1587d2)) (q (w 0x2c66079834a962f 0x179a58dc60b0d79 0x1e8c1f44b1d843a 0x179c01784148f47) (w 0x10442f54b1f8bca 0x17944b185ea9643 0x2c8e30186b492c7 0x185a592c0270939))))) (q (q (q (q (w 0x19fc36d4b27847e 0x2cae0c185829653 0x25d23d3c7a707d1 0x209c3554b2d84d6) (w 0x2cc62618656965f 0xfa241ec83d0dd5 0x15c435c4a7b94f6 0x1f6e3f787da9667)) (q (w 0xcfa57ecafd0dd5 0x4442944b358266 0x2af655e85c8966f 0x172a57ecafd06f5) (w 0x16644aac6eb12aa 0x2cee1c883de9673 0x2ad63758ab50b01 0x150259ec4a10b99))) (q (q (w 0x180c3284b3f881a 0x2d0e04281be9683 0xf625a2c3f30919 0x3ac08d4b4786b2) (w 0x29fe1e68a7e8237 0x251a4a4c6f51291 0x4ec51649478dfe 0x28a603a8a28945b)) (q (w 0x261a3c5c6f70f15 0x1bec2df49878df6 0x27f637f89fc8b7f 0x2bea50dc6f31435) (w 0x1be44c74afb8aa6 0x2d260e68934931f 0xa386c70d0005 0x1c14001470f8e1e)))) (q (q (q (w 0xe38480028e0b 0x7e2384c74903f1 0x1d440fc47498e9a 0xfa63d083e883f3) (w 0x1baa3a6c8490dd5 0x20d439b46eb908a 0x1cb6414872c8e6f 0x1ce2397c7ef0e5d)) (q (w 0x1e7439847398fde 0x1cee3ce873a8e63 0x1eaa3a8c82d0fe5 0x20b438f479d905a) (w 0x1c9e41687268e3f 0x1d6a3aac82d0ea9 0x20bc382475b905a 0xfa641783e88e0b))) (q (q (w 0x1d22001c8210005 0x20843d147499042 0x1e8e3f187ae8f43 0x1f1a3d5c7e30f69) (w 0x1f8c38647af8fc6 0x1e9e3f187a68e1b 0x1d8239ac78f0e69 0x1e3c38747618f1e)) (q (w 0x193623a864c8e1f 0x285a3c7c6f31331 0x75456947b5800a 0x1f8e3788af48f8f) (w 0x125a3f7c6f11671 0x6ec24747f387e6 0x275c3de85850a6e 0x2bc442186eb140e)))))) (q (q (q (q (q (w 0x9ec0fd8a449043 0xe5c1ea48298c6e 0x20be21189aa905b 0x17de2fa85f71355) (w 0x1dca41ac71b0f21 0x113458647738e1a 0x21260bb8b12908b 0x11624ccc629152d)) (q (w 0x127424b8a1780b2 0x196413d8636948b 0x4ac3874ad38ca2 0x70459cc13115eb) (w 0x2d361d387109697 0x13ea4e0c9c107ad 0x20d41ec4b4f81e6 0xf643ca86b096a3))) (q (q (w 0x1f2638787c896a7 0x2b225aac2d90401 0xaac4e04ac98c06 0x180c32886590c3a) (w 0x50c0a2800a9383 0x2d6611d834896af 0x6f25adc4130a8d 0x111a5aec97d13de)) (q (w 0x20c436d4b5f89be 0x20d641a83d496c3 0x16400284190939 0x2d9632f86da96c7) (w 0x16741d489c30db5 0x4742a249c38d02 0x2da6013800a96cf 0x20124c2c2eb1309)))) (q (q (q (w 0x9b45b5c6250f4e 0x1c1c3fe85fc96db 0x14d403e898096df 0x24ec3c88ac696e3) (w 0x8025b9c7410e7a 0xb7413b8b758776 0x188430f89aa96ef 0xf8413b82e68c43)) (q (w 0xec41f14b7987ca 0x1ec42004b7b85b2 0x180c58f4b7d8e1e 0x2e06268854296ff) (w 0x1c561ec87150c8d 0x2e0e0bb859d0b01 0x46258cc0f91631 0x2e160da81b101d2))) (q (q (w 0x151a5c3c3f30a8d 0x1eb42014b898052 0x138e53d84e29717 0x17f241ec4a71079) (w 0x16dc1f84b8d8472 0xb6c10045b58b6a 0x78c1ea45b785c2 0x150407984fe971f)) (q (w 0x200c3124b918a8a 0x102c30285e49007 0x2e5620585e49727 0x1a3a5cbc2e30cb1) (w 0x1a3e35586b10646 0x12225ccc1410a89 0x2b4a5cdc46108be 0x13925cec3eb0c0a))))) (q (q (q (q (w 0x2e7e298853501be 0x8025d0c46f08ad 0x29ec5cf4ba3860a 0x1aac5c686ae94f7) (w 0x2e96079800a971b 0xef45d3c2dd0401 0x1e843ef85a89753 0x198c07284e08fbf)) (q (w 0x11c22540e58cca 0x31a331c48d0912 0x5145ad4bab83ce 0x191c2338b2c96b7) (w 0x1512596c5ef0c82 0x1c444004bad87e6 0x1b6c4d985c8975f 0x2ec608d81689367))) (q (q (w 0x2ece2f584310bcd 0xc425dac4130a89 0x26fc0de4bb7864e 0x4fc09d800a9773) (w 0x2eee08180fa827f 0x111a5dec399125d 0xfec2984bbf8262 0x2f0e35386da9783)) (q (w 0x18841b382bf07a5 0x1b7436d868b0d12 0x2f1e30f8640978b 0x2f261f6840b1721) (w 0xd225e5c11d1701 0x16b41f84bcd8616 0x19fc35b45b18b62 0x172c3f389ed0db6)))) (q (q (q (w 0x9324e0c9c10942 0x180c4e04bcf8eba 0x2f4617c86669383 0x179c2f2802f044d) (w 0x1374095853697a7 0x2f5e30783f097ab 0x2f662b5856707e1 0x2e525edc6090bc9)) (q (w 0x5145da4b958c12 0x17942178b1e976b 0x15cc2b883f097bb 0x2b145bb83e48ae7) (w 0x2f7e30186bc96ef 0x248e28f84731245 0x1ae25f0c60f0d79 0xe641ea4be38d3e))) (q (q (w 0x15142f1834e97cb 0x2fa61cc83d697cf 0x1eda5f5c69b0d6d 0x17b42f24bed8e1e) (w 0x2fc62f685dc97df 0xcbc34f4bf38d6a 0xd601a816a97eb 0x1a7a5fbc69b0401)) (q (w 0x8025fcc61703fa 0x2d7a5fdc3c5078e 0xe644fe4b5f89ae 0x2ffe250865897fb) (w 0x211c600c4d91781 0x300e34b86b8908f 0xd2a524ca490db5 0xb6c32d4c058a76)))))))) (q (q (q (q (q (q (q (w 0x27061cc89c0980f 0x6f2604c4351739 0x17cc3104c0b8246 0x2fb65f6844a981b) (w 0x2c42607c3b107bd 0x110c3f94c118616 0x1f2c3eb85310afe 0x304e12186168fe7)) (q (w 0x2c3260ac40d0bc9 0x17aa60bc497085e 0x8c44d54c198baa 0xb0c383876c9837) (w 0x103c4b285448587 0x1db634c86b88e0f 0x2a4b2c51b07e1 0x307e04f8c1d8136))) (q (q (w 0x308630886030451 0x1afa611c69907e1 0x6c2004c258cfe 0x2e42613c5330a62) (w 0x126a614c3ed080a 0x1a0436d4c2b80ae 0x209e41385c8985b 0x2ea2617c3e90f59)) (q (w 0x2ea61f283e105ae 0x1c42618c3c11379 0x702619c2bb057e 0x13643f94c358266) (w 0xbf618c82fc8fe7 0xf8218cc027044d 0x20743464c3783d6 0x11b45474c398f4e)))) (q (q (q (w 0x14362868c38951f 0x150a61cc431092d 0x194261dc4f70286 0x180c4e68c3d88de) (w 0x12e45324c3f8972 0x12f43078ad294cb 0x12f45494c4187e2 0x273450b849c9527)) (q (w 0x4cc49a4a17881a 0x311630e86549887 0x2b4a414c46f1051 0x20a454b4c47987a) (w 0x29142188ad29053 0x312625e83eb0d8e 0x2f3a54dc46d1535 0x1e9c40e4bcf8006))) (q (q (w 0x31363f685cc9897 0x3052627c5510b99 0x8945904c518c06 0x89420885e898a7) (w 0x315e28b84fe98ab 0x10342a280f3167d 0x3dc0778ad698b3 0x179421d896298b7)) (q (w 0x2cbe59785cc98bb 0x80240cc7d11031 0x101c5ed4c5f8c56 0x318611d822697b7) (w 0x1c42631c47507e1 0x18fc1ec4c6586c6 0x24ec3c885cd0d62 0x25f4421871b136a))))) (q (q (q (q (w 0x1fb63f6864698cf 0x802634c4b50b7e 0x13642994c6b877e 0x31be26c853098db) (w 0x2912638c5ef0c8d 0x250a639c3eb085e 0x14da4a1c12509b2 0xf823e6c57f0f9a)) (q (w 0x1a6c35c4c759862 0x31e60918aba98ef 0x194263dc71906f9 0x1dda63ec3f108f2) (w 0x180c2f2477785ea 0x320615583de98ff 0x1adc641c5210d3d 0x321e2d389b2990b))) (q (q (w 0x32262d381dd1365 0x1602645c47100ed 0xac5d24c8d82f2 0x323e2078544974b) (w 0x3246384875b049d 0x324e44185a71165 0x3fa5fec59917f9 0x554287832101b2)) (q (w 0x6742c0823504d2 0x1f5c1ea83d7033e 0x1fc43f2879b0e76 0x143c3a940d9872e) (w 0x67411a826908ca 0x169c55e40ff833e 0xea42d389fc82ab 0xc861b488b084d3)))) (q (q (q (w 0x1162287cb450a89 0x25aa3a9c49f0976 0x2a6420785450a2e 0x17e42fd8620957b) (w 0xee41db82008bf3 0x5ec0bf870e8bf7 0xd8c1d283d4968b 0xf5419186da992b)) (q (w 0xac43844c97874a 0x6043864c99855a 0xd841ea4c9b82fa 0xac40fc4c9d8726) (w 0xa746304c9f855a 0x166c56f4c61804e 0x328e16482a49943 0x13ea652c0a3093d))) (q (q (w 0x8ac1544ca78a2e 0x13645044ca994da 0x11c5704a0998de 0x32b610c85e69957) (w 0x15fa5a7c517169d 0x1a3a4e4c5c91392 0xb741f24c4b9896 0x32c61df8b74995f)) (q (w 0x6ba659c3bb07c1 0x1bfc4be4cb58312 0x32d60848cb4996f 0x2d4e15b85ef16a5) (w 0x3a60d880e90369 0xa8a65cc23f0455 0xec44fb4cbb8432 0x6bc13e8076997b)))))) (q (q (q (q (q (w 0x5dc0df4cbf835a 0x330e20383f09983 0x3316207809f0939 0x1642663c2030529) (w 0x125c24f892300aa 0x2fe435c4cc988a6 0x2940054bf98d7a 0x12f424b4ccb8146)) (q (w 0x331e3b58cc6999b 0x333e2a08ba50a89 0x33460fd82c9145d 0x2a669cc570a89) (w 0x290c24e4cd581e2 0x335e13a82009487 0x2a1a4b4c9690939 0x98c5284cd989ea))) (q (q (w 0x3376110834e99b7 0x17942f5823f044d 0xe5c0ed83d6844f 0x337e27b85d483b7) (w 0x103c54c85170a89 0x338e20685ea99c3 0x2a22672c40d044d 0x2a261a7822903fa)) (q (w 0x2942673ccd30a8d 0x133a103c20f040e 0x2054333420f88e6 0x33ae3b5829099d3) (w 0x2d1a676c2f50679 0x25a456b4b47856e 0x25aa4b4c40d1516 0x303a677c5170a72)))) (q (q (q (w 0x17744824cf185b2 0x10ec218854499e7 0xc38e806299eb 0x1b9e3738bf480c7) (w 0x1c765448027069d 0x17aa5fac5491759 0x1ab267bc0270052 0x15dc2a14cf98d02)) (q (w 0x33f615a8be899f7 0x29d2412c8250db1 0x10c424e4a758812 0x179a67fc4bd15a6) (w 0x116424f4d018c06 0x341623684589a07 0x1062683c65d0ba9 0x149435c4d098862))) (q (q (w 0x343621784189a17 0x19422f8c5f11819 0x20c42b4c0d8c1e 0x12ac3234d0f812a) (w 0x344e04a8a349a23 0x215268ac1330a65 0x5d44444d1783aa 0x5d44494d19916e)) (q (w 0x169c2e44d1b9182 0x345e0eb8d169a3b 0x2b8a68fc1331575 0x1c4c3dd4ae38df6) (w 0xe6453c874c8e27 0x29e604a88c88f77 0xa8c690c27304b9 0xa8c02a8b689a47))))) (q (q (q (q (w 0x146427f4b69854a 0x209435645898b12 0x34961648b68904b 0x349e10f813d06a1) (w 0xc2413c8270d5d 0x2ecc20a40318822 0x34ae28c84fa9a53 0x238a696c62b19a1)) (q (w 0x2262697c4a9096a 0x2272698c5990b36 0x15844344d3384a2 0x158443a4d35912e) (w 0x17542f34d379202 0x34ee2cd88849a73 0x33ea69ec21f06a1 0x33ee1f583ef09fe))) (q (q (w 0x34c444685a71205 0x29f653e88e49a7f 0x218a6a0c6811221 0x21e26a1c8670d02) (w 0x1b246734d458ac2 0x351e12d838e99cf 0x27e2138c2710401 0x31b26a4c38f01e2)) (q (w 0xebc1f047cf8f9e 0x35361c682a89a97 0x51a03bc47b00ed 0xa9a23dc5431606) (w 0x34e26a7ccf70446 0xac1534d398d92 0xb241004d51804a 0x2c9a6aac2cf1aa7)))) (q (q (q (w 0x1adc35c8d578876 0xfb459386bc9ab3 0x356e6ac869f0a42 0x8d418f8461105d) (w 0x1b6436b864104ce 0x1332320c6ef0c86 0x1322265c4cb07d6 0x129c2e544cd87de)) (q (w 0xa9c02b825c905f 0x357e2f786429abb 0xed41ef4d61856e 0x359630186529ac7) (w 0x105a6b3c4c507e1 0x35a627f8b91000e 0x6626b5c60b0bcd 0x1bdc4904d6d80ba))) (q (q (w 0xf1c3744d6f8de2 0xd645a843c78b6a 0x1f326b8c1e30dfe 0xbc66747cd89b2) (w 0x154c43f4d73800a 0x15844394d758aa2 0x35e616583e49aef 0xcac33980f90625)) (q (w 0x185c32782a48ce7 0x35dc47a4d7b886e 0x154c46d4d7d9aea 0xcac1a44d7f90e2) (w 0x360e0a1800a9b03 0x3616477855310f1 0xf7a6c3c3c10401 0xa8a6c4c2c50782))))))) (q (q (q (q (q (q (w 0x3c41894d8b80ae 0x1ba26c6c34f0692 0x362c1534d8f8c6a 0x36341c183489b17) (w 0x90c11f82a69b23 0x34246bd849c9b27 0x33fe1f58cfe9b2b 0x365e1f584591249)) (q (w 0x302a6ccc611107d 0x10c435e4c0b838e 0x12a442f4d9b8a82 0x367e1fd8ac29b3b) (w 0xe26d0c3b307c1 0x15140b5802f0866 0x257e4af894882d7 0x368e45784a71149))) (q (q (w 0x5b26d2c69d07e1 0x19fc1994da7821e 0xdec36d80fd05d6 0x1cdc3c289ed033a) (w 0x2243874da98746 0x77c4dc4dab8f52 0xfbc2ba49b9872e 0x9ec3264dad87d6)) (q (w 0x2d3e29d8b4e8c9b 0x1622373c5250dcd 0x14c645458981ee 0x32ce0f48cb29917) (w 0x35da657c1ed195d 0x1bcc5f44d778aa2 0x32d61db8cb497d3 0x30b225ec4bd1819)))) (q (q (q (w 0x51469e4c0d8dda 0x31ce21a8c72985b 0x20ba64ac6ed1929 0x1bd46b0482f8df6) (w 0x358637f8b8e9a7b 0x9a26cdc56b1b35 0x7ec6cc426983be 0x257e37a895e9b33)) (q (w 0x2112558c6ed1561 0x1bb44e1484587d6 0x20f637d883c9387 0x325a524c6f31491) (w 0x1bc46444c978de6 0x2cbe37b8b2e9913 0x2dca582c6ff1609 0x1be45634b738df2))) (q (q (w 0x2ac00280ac958f 0x52c003814c8157 0x52e2b58c28815b 0x2bea0a6c6cb19cd) (w 0x1bcc67e4afb8dfe 0x2d1e37e8b469853 0x1eea5dec6f31779 0x1bf45a947bb8de6)) (q (w 0x339e5368d9496a7 0x2702596c6f51659 0x5e406c49c18dfe 0x33f61cb892e81b3) (w 0x25a6cac2750c69 0x22626d7c0030e42 0x945c44db18396 0x36ce10f834e9713))))) (q (q (q (q (w 0xf941f082cb1961 0x348669082a09b6b 0x8026dbc26d1355 0x178c65c4db99b26) (w 0xef41ef4dbb805e 0x23a425488669b7b 0x213425488889b7f 0x370e13a825c9b83)) (q (w 0x362c6e14dc580be 0x202c1ef4dc38546 0x37262688a869b8f 0x372e18980070451) (w 0xd3a6e6c4170a89 0x35741514dcf804a 0x37461108d589abb 0xd3a6e9cd970831))) (q (q (w 0x16c5b44dd59ba2 0x179c5d9861a9baf 0x24342f789208c37 0x376e2cd885a9bb3) (w 0x32261d186811911 0x134a5d7cbaf0bfd 0xcbc35b4ddd87ee 0x3786051800a9bbf)) (q (w 0x378e35b832b0695 0x379648485ef1239 0x379e48285ef1225 0x23da694cd290bd5) (w 0x37ae4798de98d02 0x37b6328847d15a5 0x1dfa6f7c23f107d 0x370c32b4df18722)))) (q (q (q (w 0x37d616983e49be7 0x1ae26fbc43f0075 0x13040f74df98ace 0x1e623e80789bf7) (w 0x1dfa6fec0a10191 0x380610b8dff997a 0x351e00480ef1a8d 0xd2a701c2df07bd)) (q (w 0xb40a44e058282 0x304411d8bcc9c0f 0x3826110861a9823 0x303a705c3010401) (w 0x146c34f4e0d858a 0x246c34089169c1f 0x1e364d1878c9c23 0x30e24d1c52517f1))) (q (q (w 0x1c3a61cc617086e 0x1c3a0b8c17302e2 0xebc5d341738242 0x2e9e1f083e50762) (w 0xa92594cb290d71 0xc041c74e1385aa 0xb747054e15876e 0x6241c74e1785ae)) (q (w 0x386e016834e9c33 0xc2c5e6802b0695 0x86c705834a9c3b 0x30cc3d44e1f8056) (w 0x388e29e81489c43 0x35460788d510015 0x1ae26c1cc2d1b05 0x373a712c6990a3e)))))) (q (q (q (q (q (w 0x10d435e4dcf804e 0x102424c4e27886e 0x206640c86668813 0x38a618583010d3d) (w 0xd2a715c18d1c29 0xc241c78e2d81de 0x38c60a1834a9c5f 0x382a719c2210691)) (q (w 0x38d61a5834f043a 0x38de37688331819 0x1844642cc850d79 0x38ee1658cba9c73) (w 0x1af25b0c71b16c1 0x182c6424e3d9906 0x390617a833e9c7f 0x229262ccc590015))) (q (q (w 0x196a721c8df041a 0xc0c1a4465b88d6 0x12a425989d09c8b 0x160c2e3824b09ae) (w 0x281c4da837f191a 0x5e43b287690f0a 0x21c24d88e086ff 0x8341bf829500fa)) (q (w 0x22b448888fb05ea 0x224442f8905117e 0xccc0b18116810f 0x15240e2808686ff) (w 0x30847224087913a 0x7ba2e3c0070402 0x22323b2c34f027a 0x6fc4c48e4782ea)))) (q (q (q (w 0x1c5e45f87171c93 0x2c1c3b282031a1e 0x2c0e282e30556 0x1b0415580870b8e) (w 0x180c32785930d86 0xfc422d85b5151e 0xb6471286b70c1e 0x1ae444e8e0305c6)) (q (w 0x1b141ef83e10dd2 0x57c0f740878efe 0xc541bf45c79512 0x1400482010b8e) (w 0x183c30185b5010e 0x1ba471286b70d72 0xb641f086c50d82 0x1dfc70183df05c6))) (q (q (w 0x21c32586b6810f 0x180c5e9408787be 0x380c5fb808686ff 0x30c4043c3df05b2) (w 0xdec0ba88908b8f 0x1d96724873f0f0a 0x18445fbc6e10d6d 0x1ada043c5c7010e)) (q (w 0x60c72345c78d26 0x30c61158d8a8d27 0x48c4394e038016 0x1bdc4aa4e258266) (w 0x392e2cd88909c8f 0x244a726c6f712b1 0x9741524e4f8ac2 0x2212728c005004e))))) (q (q (q (q (w 0xd044564e5382ee 0x21ac09288a69cab 0x1b9432948a79c4a 0xef41f04e2587be) (w 0x39664f789889caf 0x1d3272dc08310bd 0x7544c44ceb99d6 0x217c4be89ef0106)) (q (w 0x22fc48986f705c6 0x3894169889d11f6 0x397604386c50d86 0x253272fc4c10cb1) (w 0x1baa730c82f012a 0x4cc1a04e638dde 0xa440228cda9ccb 0xadc1eb4e67852a))) (q (q (w 0x2e3e1ac8b8e9cd3 0x1d9a179c2f30685 0x1f645c14e6b812a 0x39be0ba8afc9cdb) (w 0x2de21c80b70071 0x39c624683fb1209 0x213e540884f11a5 0x39ce456820d1209)) (q (w 0xd6c5a84e75852a 0x39e616883e29cef 0x32a73dc3fb0919 0x6c273ec28104f6) (w 0x20c0df4e7f8b26 0x1e9a741c1831d03 0xda46b04e858b3e 0xe961d28b4c9ac3)))) (q (q (q (w 0x1ea25a6c4ad178d 0x1b625e3c5a30b3e 0x15745734e87874a 0x3a162d18e8495cf) (w 0x2eba744c65d1b19 0x5410a4baf8472 0x802745c2910526 0x641094e8d84be)) (q (w 0x179c6c9861a9d1f 0x1ab436886429d23 0x1c243aa8e8a8da3 0x3a4e08e81bc9d17) (w 0x127274ace0b0691 0x27c5204e9780fa 0x25d623389749d33 0x172a512c0991449))) (q (q (w 0x28c1524e9b8b32 0x3a7e3878bc69d3b 0x3a862ac855d0c41 0xa9a751c0a514bd) (w 0x2aca752c0a5043e 0x2f0e38d88311786 0xf545738711178e 0x3a9e38d87e5192a)) (q (w 0x293638d8bc31499 0x2f0e38d87911d4d 0x3325d2c4531749 0x114c24d4ea783ce) (w 0x2daa755c09b1d53 0x5fc3804ead84d6 0x3ac630186b69d5f 0x200a6b5c2191ad5))))))))) (q (q (q (q (q (q (q (q (w 0x47451a47498e92 0x3ace0ba888a9007 0x3ad66b28275107d 0x20d263dcc7b0e99) (w 0x12a44aa4eb783ae 0x3aee44585a71d73 0xf2a75ec79710b1 0x12d474d4ebf865e)) (q (w 0x169c4aa4e9b8dde 0x3b0e37784b51d83 0x1e7a762c12f0e01 0x145406980130846) (w 0x172c36d8465007e 0x6740df81bd0b92 0x27bc4da8831033e 0xdec3c487830e72))) (q (q (w 0x1bc41d181750b4e 0x60c2cc8bb8807f 0xc9c3bf40d38de2 0x10fc21c8658833b) (w 0x1ce62568e2088cb 0x3232710c0271971 0x1d7c1264ec78b36 0x142628486909d93)) (q (w 0x2692348c7550e11 0x83c24d4ecb84c2 0x166c4aa420f924a 0x177c21086009d9b) (w 0x11e41f845df8bb6 0x397a23cc6571472 0x81419e460185c6 0x5ec7574e5f86ba)))) (q (q (q (w 0x3b12767c7091d5f 0x17442ed4ec58252 0x82c10282ec8ba3 0x1b6a125c2490496) (w 0x1a645324ed18b32 0x199428486689da7 0x1c443a8881f0b9e 0x1a1433245098e12)) (q (w 0x1d463fa81f90b9e 0x1c323fac2ab0529 0xa4276ac08f0112 0x10942ff42498492) (w 0x99c13686450c86 0x11e628f84789daf 0x2d1276ccec50e11 0x3a1464f4edb8122))) (q (q (w 0xfa43ea85649dbb 0x19643168bd68acb 0x130c6b347d58cae 0x2c426b3c7d517af) (w 0x38417e4edf860a 0xa9217ec37d06f2 0x12942444acb9596 0x1edc3d4844b07ea)) (q (w 0xd246c58d5087eb 0x21626a8c22119ba 0xcac6ad4ee18106 0x4e40054ee39ab2) (w 0x171c21d8c129dcb 0x10ec35c4ee78ee2 0x3ba65f5869b0c2e 0x2ef2775c1e70361))))) (q (q (q (q (w 0x2544c44eed856e 0x3bc610b8d8c9ddf 0x11a4020826f00c5 0xdf436e811f0242) (w 0x1c644f68ad5033e 0x1fc43f389730e76 0x2262020c1750746 0x220a031c8950d02)) (q (w 0x1544489419f86b6 0x11a626c8a5c84df 0xbfa39dc9911159 0x166448047738ee6) (w 0x2c4c45648959242 0x3bd64a685cc9de7 0x239a77bc04b13a1 0x17242e585510952))) (q (q (w 0x3bee0c8800a9df3 0x61a77ec35b1159 0x327a399c0030e66 0x2941534eff8e1a) (w 0x3c0e153889c9e03 0x22b23b9c0e10ee5 0x2da444e4f058266 0x3c26151889c9e0f)) (q (w 0x2c4a15ec2bd07b1 0xeb2407c133101e 0x12d448d43ad8f1a 0x3c2e513889c8f1b) (w 0x26ba786c0a314d9 0x169c44849af8106 0x26c64d8889c9e1f 0x2382788c3530e11)))) (q (q (q (w 0x2443994f13812a 0x9dc6b24f158116 0xea44484f1784fe 0x3c6e16d8d669e33) (w 0x28d278ec0a50551 0xad44d74f1f8106 0x1c343af824e935f 0x2c862ea8b209e43)) (q (w 0x2192791c77f1139 0x3be677c85c90aa2 0x3c9644b8dc1189d 0x169c4908dbf189d) (w 0x224277ccef91e4a 0x34bc42f48499092 0x3c962d389149a5f 0x10fc01c4f279122))) (q (q (w 0x3ca64fa889c887f 0x2462554c1771551 0x172c2e484b50aa2 0x17a630585e89e57) (w 0x2372796c5251c51 0x17342cc8f2f8952 0x10ec2ba4f318b92 0x3cce35c86b70a3e)) (q (w 0x19625b0c59916c1 0x3cd6260861105c2 0x3cde12882c70549 0xc86530832110d5) (w 0x21ae5308a8510dd 0x3ac435e85211c51 0x285444e4a618c06 0xb3410b82a6950b)))))) (q (q (q (q (q (w 0x3cee15b892e9e73 0x3cf63ed852d0b01 0x21824b6c96d0c8d 0x117c5704f3f8106) (w 0x3d0e10689de9e83 0x36aa7a2c23b17a5 0x137c282845d011e 0x25cc2c085831982)) (q (w 0x1d345598a070846 0x5dc2cd8af112aa 0x4dc382872889bf 0x244426f88908e53) (w 0x25f479e8b5c9b57 0x166c5544f3d9566 0x1f442bd85329553 0x15ee4be8ab316ba))) (q (q (w 0x23827a3c55d0f3d 0x34bc4ac4f49894e 0x21941ad88509e97 0x2ffe2f68bfe9e9b) (w 0x2c3a5d0c05f1741 0x1fb44174b0f856e 0x166442d4f4f894e 0xea448d4f5190ce)) (q (w 0x5dc47e4f539126 0x16843d44f559126 0x15643a745a18b4a 0x331e663834e8b4b) (w 0x38da7abc9731981 0xe6448a4f598752 0x3d762cc89149eb7 0x2d727afc1831e79)))) (q (q (q (w 0x4746634f618306 0x3d9651a874d1ec7 0x3cf644281771e79 0x8027b3c6c11221) (w 0x8746c64edf9dbe 0x3a0e741885e9ed3 0x31ec4f782891311 0x60c1cc897d177a)) (q (w 0x3db67578c989ed7 0xd8c1b3839503f1 0x31941ea4f6f8f4e 0x80c1a74c658b42) (w 0x3dce72d889c9ee3 0x23ba7bacc3511dd 0x4cc4544f778266 0xad47b24f7991d6))) (q (q (w 0x27bc6604f658106 0x1b6c2318b6c9ef7 0x107c2004b6d8dae 0x3df60bb88908803) (w 0x281c7bfc45d0b05 0x3e062cb8af112aa 0x4f404f82250061 0x382c58840318066)) (q (w 0x222c26f88f29f07 0x64c77d4f8591d6 0x3e1e1d28bc69df7 0x3e2600280070331) (w 0x1ae24d3c9a7096d 0x60c4504da59b4a 0x3e3603981ac9f17 0x5b27c7cbe107e1))))) (q (q (q (q (w 0x4745ae4f918072 0x3e562cb89aa9f27 0x26b277bc45d1ded 0xc147024f978c22) (w 0x1be415b8e769f33 0x326c0958b5c9f37 0x3daa7cec08f1daa 0x1bf479d4f6b8de6)) (q (w 0x3e7e71486b89e77 0x21327d0c2f515f9 0x16027d1c1df03ca 0x243a5afc58316be) (w 0x15443584fa5856e 0x1c327d3c6ff06b6 0x129c4874fa9808a 0x225a7d6c8e11f57))) (q (q (w 0xd6c473419f833e 0x12944ac4faf914a 0x77c67e4fb18a9e 0x9fc41f4cfd8dfe) (w 0x166447d4fb38ca6 0x3127dbc9151f6b 0x3ee60b0857300d2 0x2b8a7ddc6971d61)) (q (w 0x1ada5f7c3f317de 0x13543cf4fbd8d2e 0x14cc6ee85349f7f 0x1ea42fa868e9bbb) (w 0x3e743878595103a 0x6e409587e31566 0x154404780891bba 0x210c4eb871b1046)))) (q (q (q (w 0x17140db8f7e8d1f 0x281c34785971566 0x154438d8af10fca 0x1a3e0e58886836f) (w 0x2d0240ec59b110d 0x9fc3294ddd8c52 0x238460089049eff 0x3e7637889149803)) (q (w 0x2dda7e0c175037d 0x3aec47b4b7783d2 0x21c4894ebb90b2 0x3f1648a890f1f87) (w 0x22fa7e3c6f70de2 0x72c7244e839d06 0x22ec46e888d012a 0x3f2e68789de9f93))) (q (q (w 0x3f362cd89bf1981 0x21327e7c1d510bd 0x217a7e8c1cb03aa 0x3f227e9c90f0572) (w 0x1bc448d4fd59982 0x26244634fd78df6 0x9be13788ee9fb3 0x2ec60a08bb11c09)) (q (w 0x3f6e0fe81ff05cd 0x22da7eec1ed162d 0x169c7304fdf812a 0x238c15c88569fc3) (w 0x3f960e58ad49fc7 0x39247eacfd51109 0x23a401f88889fcf 0x3ace75988b89fd3))))))) (q (q (q (q (q (q (w 0x2242741ce8311f5 0x12e432b4feb8396 0x3fbe37d890e9fdb 0x21627f8c4b512b1) (w 0x23dc4788ec39d86 0x3d7c79e4ff39116 0x32c41f04f3d91f6 0x3fde6588ac49feb)) (q (w 0xf7a7fcc11d1fc9 0x7444374ffb85b2 0x3bbc4364ffd83ae 0x15ea7ffc87110ea) (w 0x21622bdc553024a 0x2aa444b50019e3e 0x72c43450039202 0xb8c0f7500583a2))) (q (q (w 0x3f12803c3e107be 0x34645ae50098d46 0x21c42b088e6a017 0x403e2b088c4a01b) (w 0x12a443285611095 0x40462e485cb201a 0x404e44085611241 0x21b27eacfdf1fa9)) (q (w 0x494689500fa01e 0x405e6878a34a02b 0x23a280cc5a7112d 0x70280dc8890b4e) (w 0x16646df501d8106 0x224a6dfc5cd0b92 0x23a280fc91b0b4e 0x25cc77788890082)))) (q (q (q (w 0x116420440418fe2 0x40442cc90128813 0x22042a988f6a043 0x406680c8920a047) (w 0x2162810d0211b7d 0x406c2e450259d02 0x37ec32b50279afe 0x40ae69f8ab2a053)) (q (w 0xb74816c1eb07c9 0x90c5e68c84a05f 0x24ca5e6c1fd0476 0x17242e5900d094e) (w 0x7540e8884aa063 0x21c40ec8888a067 0x21ec0ec8892a06b 0x363241ed035107a))) (q (q (w 0x1cfc74950359422 0x36a60ba8da90696 0x2a9e2cc8aa71269 0x405a749c1eb1fe9) (w 0x3a7a7fac3df05c6 0x12c4044808f02f6 0x40de4718a3516ba 0x49481b8cb11fe9)) (q (w 0x54429588b7204e 0xf8a7fac5cd202a 0x3fd280ac3bf03d6 0x275c5b84ff592ae) (w 0x2c5a5b8c843146a 0x4945b84b1783d6 0x3fd481cc4a1204f 0x2a827fac1d112b2))))) (q (q (q (q (w 0x3fd45594aa183d6 0x344c4744ff583a2 0x2dc281dc12503a2 0x24525b8c9590942) (w 0x2a9c46e4ff59fea 0x34bc77a4aa7916e 0xf0c61b4ef59a1e 0x402e689900a986f)) (q (w 0x8027fac5531fe9 0x1444625503d9ff6 0x257c25884611276 0x393455988430bde) (w 0x40fe3608ff49897 0x3fd24a1c0831285 0x276449a4ff58d86 0x22dc46e88e518da))) (q (q (w 0x154c0e88ff51a26 0x2dc27fad03f024a 0x3fd4092855303a2 0x3fd281fc6c91feb) (w 0x3edc3e750418d96 0x4104821c8fb1222 0x4942a981d1207e 0x40ea7facff50d8a)) (q (w 0x7446898553154e 0x7443638b71024a 0x40da81fc1250aa6 0x8ec5598959107e) (w 0x344c6c688b7047e 0x4942a981d12076 0x7445b881fb03fa 0x3fd481f81250aa6)))) (q (q (q (w 0x223461b885a9feb 0x28d445d81750106 0x3fd4361857b16ba 0x1b247fac12503a2) (w 0x40dc3659042a06f 0x3fd4092855303a2 0x222a7facff50d8a 0xb6401f83df077e)) (q (w 0x40de10088f71172 0xd3c2a3802f150d 0x6f404a8d18a077 0x129c4ac4d198382) (w 0x236c4788d7d207f 0xf7c16e81eea083 0x7ec0fe83cb07c2 0x1adc2b58616a087))) (q (q (w 0x166473050458d72 0xf7c13c81b2a08f 0x9f41ef5049877e 0x7ba13ec2d70192) (w 0x408469b504ba092 0x6fc39e87e50b9a 0x5bc0f58d0f1a5e 0x2aba826c1b3036a)) (q (w 0x34dc7984aaf8886 0x40448108f511206 0x1f9457489129e63 0x240a574cd3f0e7a) (w 0x25347984fd99fb2 0x403455350119a1e 0x32c41ee4aa791d2 0x2a9c73582ab2043)))))) (q (q (q (q (q (w 0x474101901103d6 0x1ae2827c34b0692 0x19b63368679180a 0x178635b85e10cf9) (w 0x7bc3b383bf1901 0x30161428b791a1e 0x32062a086b30bc9 0x320429e85e30d79)) (q (w 0xd2c1a485e10cd6 0x14f42f550518cda 0x178c2a35053868a 0x1ae435b9053069e) (w 0x19b482886770cde 0x2a9c04a8fe6a0a3 0xd2c827811d15d2 0x702827c1d102a2))) (q (q (w 0x186c58b809515d2 0x4741a29011154e 0xf7a829c1d102a2 0x41327bfc2d91efe) (w 0x102826c3bf00d6 0x3f9c7ea8fc90106 0x413469f8ae92062 0x148c28f82011efe)) (q (w 0x2c20585e30aee 0x414c1a785470a86 0xc3433b867916b6 0x544828904f060a) (w 0x7447fa86c711de 0x70480a8ae88083 0x2a9c10082d7012a 0x2a9e0e881512022)))) (q (q (q (w 0xf7c1df8d6703dd 0x411416c856707ca 0xc1433782010d72 0x23bc0a882851622) (w 0x40ea5adc0411fea 0xc1433c8aa7023a 0x1b1c47782851622 0x1065ad80411fea)) (q (w 0x2a9e821902f2021 0x8741a7811d20a2 0x8fc33986b696b7 0x359e1a5834f2076) (w 0x3bd47e4c2df1b31 0x366c20b85410a92 0x359c08e81450cda 0x19b65ad9043205e))) (q (q (w 0x2d6e16e902d2085 0x2a9e336811d154d 0x115622a846f0cb5 0x1154697848b1fc5) (w 0xa5c12380610886 0x1f943b587b9052a 0x343c0558f310fe2 0xf7c5ad81a70342)) (q (w 0x2c142904307ca 0x80c11f821b0476 0x2a9c1a5834f061a 0x54447780410cda) (w 0x1063638ff503a2 0x17247a88fb50f19 0x396c0e044558b9a 0x196e22a87f112e6))))) (q (q (q (q (w 0x19b646381831205 0xf941df827f2051 0x19bc82282d907be 0x414458883050402) (w 0x393c32d478d850a 0x3f9469a4aa783a2 0x34fc5748ab3201e 0x366e1008aa11acf)) (q (w 0x19ac53281150665 0xeec1ef864f182a 0x3f5665883de9f6b 0x214a5aacfb516aa) (w 0x20c24f885b155e 0x34fc57481c100fa 0x19d459f4aaf83a2 0x258451f8c15127e))) (q (q (w 0x103456d8aaf16aa 0x5441428b110692 0x1047fa86c711de 0x312430c8f7e8ceb) (w 0x19dc1008ce3154e 0x1e3433a8305068a 0x1b1c0208ff511de 0x195a33ac11d02a2)) (q (w 0x24fe50b89cd08de 0x2452553cb7507c1 0x128445f88fb01a6 0x2ba40e0807d093a) (w 0xa14588840d1d26 0x366a557c11d03a2 0x1e3433a8aaf060a 0x10447781d102a2)))) (q (q (q (w 0x19d608e8ff50d8e 0x34dc4998e9b10c9 0x1e360a890130ac2 0x2a62557c67915ad) (w 0xd3c55782290cf2 0x31742a24aaf8696 0x23bc33a8aae95d3 0x19d60208ff5050a)) (q (w 0x359a557c16f0365 0x11525aac1d102a2 0x25cc741478d8f1a 0x1b1c0e8878d0fe2) (w 0x115403e894c9acf 0x152429e8d991476 0x7ec1a4823b13e6 0x19bc35c494d823a))) (q (q (w 0x25347e4865b0a92 0x34c433494d823a 0x704041885b10a6 0x15242e687f112e6) (w 0x20a425084910a82 0x29c2a48b3c93e7 0x1b748094b3d8a82 0x195c30e8fb70b92)) (q (w 0x27b43f28b3d092a 0x1f40e0873f0e7a 0xd2433c89f300c2 0x69c0d0823f0c0e) (w 0xf941ef883f0722 0x2d6c82182df1892 0x68614281fb04b2 0x20c42d818310a5)))))))) (q (q (q (q (q (q (q (w 0x25cc0d3c1c1037a 0x2c0d0878d0fe2 0x23bc0a28143129a 0x1b1c7fa81d1023a) (w 0x54433a8b5b0082 0x3f243378d588083 0x68441f8d668343 0xd3c10e823f0476)) (q (w 0x5445ad80410696 0x15da020c67503f6 0x1b2402041a187de 0x7bc1dd83de8083) (w 0x19d60ff8b7905ce 0x31fc3c6c53d0d79 0x3014100494d8c06 0x22424f9c2850cea))) (q (q (w 0x2454470890f1fc2 0x25344f98b3d9d26 0x80c1428b1111de 0x301608e83490baa) (w 0x2c35c853b1991 0x29c33a8a3f0d3e 0x26c5454c498056 0x1034624800b08a6)) (q (w 0x30144778e31129a 0x2c4401585d50d9a 0x7440a882850692 0x1732602c0411fea) (w 0x1f944708c499b3a 0x29c68781c10e7a 0x17ac82282e30c9e 0x175447781450a7a)))) (q (q (q (w 0xf7c35c86b70a92 0xd1418983270656 0x7441428c0501e2 0x301608e80411fea) (w 0x7440a88d132019 0xf9465881ee9993 0x343c3b382ab07be 0x359c58b900a9acf)) (q (w 0x359e08e81d102a2 0xf7c1f28cb12051 0x3054053864f0c92 0x54414288ef081a) (w 0xac02085d51fea 0x18dc22684969b37 0x195c1ef85e304fe 0x366c26082e30c02))) (q (q (w 0x80c02086cd1ace 0x7440a889f28c03 0x80c08e81d1167a 0x25842c689cc93e7) (w 0x103460a8c5d0a82 0x18044f986cd11de 0x3fd414283491622 0x180602085d5180a)) (q (w 0x27ce2ea8ce311dd 0x2cf62b08f1f10c9 0x406c2e684a7203d 0x23846648c489acf) (w 0x343c0e0873d0fca 0x1642624c11d03a2 0x2c4148cc9831e 0x128405384050a7e))))) (q (q (q (q (w 0x3c42e485cd0b26 0x40040a28957167a 0xb8c62489f30d9a 0x7440a88285200e) (w 0x28441ef811d1fea 0x1040788313068a 0x2cf60e8900a814f 0x2c59e8ea916a9)) (q (w 0x30c05c81eb028a 0xf84053867511de 0xd141898a1107be 0x474602860101e2) (w 0x1047fa8151050a 0x3ccc292869e814f 0x3ac07c90490a8e 0x80418985e301ea))) (q (q (w 0x2de433a81ef190a 0x18061a7834b1dc6 0x3f2a59ecde31909 0xaac171864f15b6) (w 0xbc189832707be 0x80c1428c21000e 0xf84061847e96ab 0x7fc193863307be)) (q (w 0x2f64189800b00d2 0x151407c858d0b0e 0x23bc366834b0a8e 0x3b8c30082250bc6) (w 0xd2c1a78b3d16aa 0xaac7ea4601850a 0x1dac4b98fe7052a 0x5446878f310fe2)))) (q (q (q (w 0xaac4ef4c0583a2 0x80c1a5832707be 0x8024efcd0f069e 0x8a42a385e31efe) (w 0xc4c81b800709ea 0x18041428c0513be 0xbac0a881d11fea 0x29c1a782030696)) (q (w 0x193c60a49df8082 0x8940058453139a 0x8a438e8abc980b 0xc0c1ef88ef180a) (w 0x30162ea8285064e 0x1c27a8ad70451 0x1b346028313206e 0xd2c175834f050a))) (q (q (w 0x151c2f18652980b 0x1c07c827f0452 0xc9c18990370796 0x277c1718b1707be) (w 0xd2c1a782eb180a 0x3fd402080a7050a 0x12442c849df83a2 0x248401f88968923)) (q (w 0x1f8c4754c05918a 0x9f2624c8f71afa 0x15dc1f78201098e 0x151c2a180231336) (w 0xc4c00480f9015e 0x37ac4af40af8696 0x23d46be88f111da 0x246c558891684fb)))))) (q (q (q (q (q (w 0x2547f48fde898f 0x359c2e4499b852a 0x266c3b489b51acf 0xf841ef81eb0556) (w 0x19d41a582eb064e 0x393c7a54769850a 0x104053860113be 0x266e0a881d11fea)) (q (w 0x1da42b08e931809 0xbac1018225015e 0xa14820834b069e 0x104053860113be) (w 0x266c0a881d11fea 0x266e2068ae88ed3 0x277c47785d50ed2 0x3fd402080a70c02))) (q (q (w 0x19d46e5476982a2 0x544053834b069e 0x1da414289df0082 0x18c4a4888e95d3) (w 0x24ec4878f2500c7 0x255c60285c91086 0xc9c2a483e103d6 0x1c01783130a8a)) (q (w 0xd2c1a782eb0452 0x1da4574828503a2 0x29c30089df11de 0x29e0208ff502a2) (w 0x2cfc5e48ba51399 0x305462e896312c2 0x6fa300c61b081a 0x1dac3b4c2970092)))) (q (q (q (w 0x2244be874d13de 0xd3c0178a8893bf 0x7f47b44ae99632 0x7f46f78d8c974b) (w 0x29c16f804103f6 0x217c2df890e98bb 0x5445ad897d136a 0x31760538c5d03a2)) (q (w 0x363411f86bd1225 0x7f462e85490ac2 0x15d2053c041014e 0x1af4290842f129a) (w 0x180c7588c7f0696 0x27dc1ef494d94c2 0x298617189f7981e 0x17544a6811d2022))) (q (q (w 0x29c36581510082 0xaac4f04c5d83a2 0x343c79883df0fe2 0xd3c53083830406) (w 0x17544a686cb0696 0x29c02081d118ba 0x366c4f9494d82a2 0x40f24f0c0411fea)) (q (w 0x27841a583010706 0x2536053894d14c2 0x239a4f0ccf11f05 0x29f44a949f39a26) (w 0x25344f04a619a26 0x303a4a6c285014e 0x237262ece0b1c2e 0x6f404a888902ee))))) (q (q (q (q (w 0x17243f889730382 0x3bd474986cb1a7e 0x31a44784d9b823a 0x303c0a682ab10b2) (w 0x17b42f1830918ba 0x2cf41a58e35069e 0x7040f58ee098d3 0x1fc41d9897307c2)) (q (w 0x166455485c91116 0x2aba6cec8f711d6 0x2b3c08c847308ee 0x128451f84cf0766) (w 0x2de433a8adb03de 0x2cfc28d86b8955f 0x127425d8bd907e2 0x1fc44b981c100fa))) (q (q (w 0x2abc7498d3f0b92 0x36742068ce30286 0x4746cd8bdb0d96 0x12ee14285d518d2) (w 0x366a557c6cb2055 0x31a6053894d03a2 0xecc3b587f507bd 0x2de42e681ef0fe2)) (q (w 0x31741428d0f1a5e 0x31a41a5834f0406 0x25340a881d1014e 0x131e263891898d3) (w 0x366e47785d50c01 0x366c47785d51335 0x7440a884bb18d2 0x253405380411fea)))) (q (q (q (w 0x31a662e8b108977 0x185c1f6843b17c5 0x2f8e5888301190a 0x25744308d431291) (w 0x1b2c22a4d9d90ca 0xa144be89b518d2 0x29c0e8894d0976 0x7f410e8d9088ab)) (q (w 0x38e225dc2df07be 0x1b2c69f4c6983fa 0xf7c1d98aae9bd7 0x406c5594aaf85be) (w 0xb741ef83b31a26 0x1b2c6244def9dea 0x4742ea8def19c6 0x7f410e8e3f1c6a))) (q (q (w 0x36441ef4c4983f6 0x37be0fe8bcd1ab6 0xf7a71fcaaf1892 0xd2c11d8e938706) (w 0xecc6f54f1f869e 0x20c6ce82dd07be 0x2acc4ac811d146a 0x38fc78f871b1046)) (q (w 0x11545578ff51892 0x5440e88041014e 0x2abe2ea8ce288ab 0x123422e804b0f3d) (w 0x6fc2a283f3091e 0x25408e811f0242 0x15240e8900d13e6 0x5446be855f0ab6))))))) (q (q (q (q (q (q (w 0x411c47849f38ac2 0x23ae47b8d7f11d6 0xd2434e85e31721 0x1ae435e8e0b0402) (w 0x7bc0c681b29893 0xb5c13c85250a4e 0xec4607869f07c2 0x50c0058c4903fe)) (q (w 0x47436588eb176a 0x412a292c5490d72 0x3cb47148b790a4e 0xd2c71a8c5d0716) (w 0x152414286b90a4a 0x16643658d368a4b 0x273a475d0131cc2 0x16643998d37007a))) (q (q (w 0x1f940df90310b4e 0x12343e087b912e6 0x4842a1854507e6 0x129c475811d023e) (w 0x24648068bb5012a 0x54429290131afa 0x29c1b7804103a2 0x3fd422a85610a92)) (q (w 0x146c5c84525929a 0x1b2c477840d167e 0x10342a247338d72 0x1ccc6be8d9b139f) (w 0x29c02081510a4a 0x25347fa84550a92 0x14945f189128a4b 0x29c0208285129a)))) (q (q (q (w 0x40a2292c4550ac2 0x40644f986dd0c3a 0xecc4f787bf1062 0xf944be871b0722) (w 0x31a416f901307be 0x1584053804102a2 0x239a399c52508aa 0x246408e88eb155e)) (q (w 0x87458d8e351afa 0x244a475c1fb0a92 0x149439988eb1bde 0x10405384550ac2) (w 0x3fea020c1d102a2 0x19fc35540a78782 0x1f942e485930dd2 0x69c3a0873d1276))) (q (q (w 0x401c1ef8c370c96 0x26f472e85ed0d86 0x12ec04380a71226 0x115638d8a4a8783) (w 0xf06360811d0781 0x401c32585b50dd1 0x8041de83df0656 0x397430280a70696)) (q (w 0x29e36084bb0782 0xf7c17186c3034d 0x4740788313077a 0xb7c11f86588783) (w 0xf041428b110692 0xf06250897d13de 0xcac374864b1cb9 0x3892292c3bd07be))))) (q (q (q (q (w 0x1c11482df047e 0xd2c1a785250626 0x2acc4ac85930782 0x1043608285014e) (w 0x104362815103a2 0x29e02080871c9e 0x129c46e8aa91111 0x60c46e43c192f6)) (q (w 0x7040de80951fbe 0x1cce3a381a68a4b 0x23ae4478aa911f1 0x150c2a3842f0aed) (w 0x25362f78454885f 0xf7a4dec6c10081 0x27ce1a48b110476 0x1b0c525c7470a49))) (q (q (w 0x2aa608e804103a2 0x312627f8b4f0ed9 0x19d41998c37022d 0x10344b54117877a) (w 0xaac6c383de8ceb 0x45c33a807d0ece 0x312459f8c810ace 0x50c6718203068a)) (q (w 0x1b0c08e88ef081a 0x45e5d285d5050a 0x2e9408b860111dd 0x7440a88aa90baa) (w 0x26f405380411fea 0x17241e085cc822f 0x149461b873d0fca 0x37e427f43c19dea)))) (q (q (q (w 0x7ba3b3c0f90ce6 0xf7c1f08a2905ae 0x80437080f501d6 0x178c5f586b70626) (w 0x1d9c2a1854717b2 0xd3c1a58ba50d86 0x3fd40a88a2991de 0x2aa608b89bd0082)) (q (w 0x3126478903f11b5 0xef431a85190dd1 0xc4c67d84ff03fe 0x363a31ac0f90ce6) (w 0x2de262ec1ff077a 0x80405780f52096 0x148c28f8c5d0626 0x150c21783ef0a42))) (q (q (w 0xd3c112834b174a 0x2bc3618634815f 0x544142834b1552 0x1044778117137a) (w 0x23ba057cff5014e 0x2bc2ea8a291336 0x26f47fa8151022e 0x40ea057c0a70082)) (q (w 0xf0408e834b0ece 0x18d481d41178d86 0x1b0c525811d0696 0xc4a08bcc49022e) (w 0x8fc1148b11000e 0x1af435c869b1b1a 0x4743df850e8783 0x25468984a712fa)))))) (q (q (q (q (q (w 0x15244998d7d201a 0xa1408b85490782 0x1047fa81d102a2 0x45e05789bd014e) (w 0x1f424c844f17b1 0x256451a84a10016 0x4740a281430a7a 0x23c51a450f8782)) (q (w 0x141c3d4870f0242 0x25ec25889110cce 0x256455989df102a 0x8ec1ef83c315e2) (w 0x2a6406882290d86 0x1a6c339845b0626 0x80c6ac8bd90cfe 0x143c1a5834f05d6))) (q (q (w 0xa140e883c111de 0x2d140b888848a1f 0x12c44af85110f52 0x23c801897b11d6) (w 0x1ccc5ae8a35186e 0x5c64ac8ab308c2 0x1d94399cd3b1175 0x126c1c883c300fa)) (q (w 0x2411d845907be 0x10bc544822907de 0xd3c17586351532 0x1b0c0b8811d0696) (w 0x23bc4ac8ab30942 0x7440a8850f050a 0x15841e0891282e3 0x45c14281710a92)))) (q (q (q (w 0x1047fa89bd015e 0x10602086c5014e 0x20fa053c07d1469 0x7ec16f80af8c0e) (w 0x5c60208878822f 0x3fe21e0ccb318d5 0xbac3f8834b12e6 0x22442d3803f0b92)) (q (w 0x10be45f89150782 0x178409c86c7194d 0xc1434b8a110696 0x2a8a287cf991806) (w 0x1ada2f0c02d0a7a 0x87430583490cde 0x3f441e0884a8c6b 0x1d960e283e103aa))) (q (q (w 0x1d9e10083bb2009 0x1d9c1e0850f0795 0x7141f083e504ee 0x1b1c815450f8c6a) (w 0x10bc475cac50c6b 0x1b1c32d49bd82e2 0x7a41f282df05ba 0x47443c88eb0796)) (q (w 0x7f40fd821d069e 0x1d9a32dc041137a 0xf9413b884b16b6 0xf823b3c1c507c2) (w 0x217a1e0c1c50782 0x1d9c44883c105ba 0x7140e581d507ca 0x27ea1e0c0410cb6))))) (q (q (q (q (w 0x196e04185bf0572 0x224a3b3c1e92041 0x23ae48d88c1007e 0x8024decb712015) (w 0xf724efc8ef1f32 0x3acc81249fb8796 0x292e01f884c9453 0x2214551c1771175)) (q (w 0xcbc0af83e09553 0x3ac435e8c85167a 0x3c3c5594b3d8c06 0x5d4041874496b7) (w 0x2d6c463889910ce 0x10be21783de9893 0x244c42f8c891121 0x3fdc48a88bf1222))) (q (q (w 0x10443c8fdd167a 0x196a59ec3c1174a 0x2d6c6c688670406 0x10bc1428fdb121e) (w 0x10be02088791fee 0x3814477811d1379 0xb5c1e583270696 0x10bc0f683e107ca)) (q (w 0x10459e88791fee 0x3fdc7f583c1174a 0xf045d2804110f2 0xf0609c8aac85af) (w 0x150a217cf271565 0x9bc0a08e050cf2 0x15245ef804110f2 0x5040b5465b85ae)))) (q (q (q (w 0xe42738bb08cf3 0x5045da8b930a86 0x2ab62a888ee937b 0x3f747fb89bd04dd) (w 0x2e942ea86cd02e2 0xb5c2a48bdf0cb6 0x3f6c19783de8cb7 0xf8413b8ebe937b)) (q (w 0x5a259ec1ed07ca 0x2d6e18980390652 0x150c0b3851d0235 0x3cf208dc1411c0a) (w 0x3fdc62ec6c71a7e 0xb5c2a48b1b10f2 0x414447780410a1e 0x5a468788028a1f))) (q (q (w 0x149c51f803915b6 0x363434f82250bc6 0x1ae41428765137a 0x2c6c43c86bd0c12) (w 0x10432d82d70a92 0x21e47fb8b3d0a1e 0x15240208b1b0d72 0xe45d8450f85ae)) (q (w 0x87433c840b03d2 0x150c1a7854509d2 0x21e44778141176a 0x196e2a489130aa2) (w 0x2a84489855113bd 0xd40a0826e8cf3 0x19e60f685490cf2 0x19e43b2c11b04dd)))))))))) (q (q (q (q (q (q (w 0x10432d817103da 0x196e28782d70a92 0x150c20580f916b5 0x5047028bb50a8a) (w 0x244c43c855111de 0x3fda33ccba50a92 0x21e40f68765174a 0x1524287865b0cf2)) (q (w 0x3632020c04105ae 0xae432342d79ab6 0x2a22287c5ef096a 0x150c1a7802f01f2) (w 0x196e0a08e050a8a 0x151c1a7840f0451 0x8a233cc1412076 0x20c7e04765805e))) (q (q (w 0x15444628865112e 0x25b24decfd11452 0x72c60249df8bde 0xb744fd4a29912e) (w 0x36324fdc1fd03f6 0x407256dcb111b96 0x25f44f7885f03aa 0xf9411d834f023a)) (q (w 0x3b7a59ecff703d2 0x2ddc59e4b5b850a 0xfc4474b3d82e2 0x1ae2635c8bd121a) (w 0x2c442b786790ce6 0x19e462e88ee8cf3 0x2cf47e8828502e2 0x9fc51746798082)))) (q (q (q (w 0xc1410082d907be 0x1041428b110cf2 0x219c525885285b3 0x202416c88eb0a1e) (w 0x31ac33c8c050e36 0x3f441428b1105d6 0x28d216cc041167a 0xd3c08e850f9cb6)) (q (w 0x7ec1e583df0476 0x3f4416c867983fa 0x9dc5ad42d9967a 0x27ec0f683e107ca) (w 0x2cf40b882d903da 0x2d541a742778082 0xf7c1f0815f05ce 0x7fc19386b90d6e))) (q (q (w 0x19e45888adb0656 0x9dc0b88041050a 0x26f216ccb3d1fa2 0x27bc62485490cb6) (w 0xa147e882d912fa 0x2cf413b81710082 0x2c445278ada85b3 0x2cf416c81ed13f6)) (q (w 0x104142817104ee 0x5045f389ac8083 0xf0c562817084ef 0x1b0402042d98082) (w 0x7145d48fd085cf 0x2b5449a888c8cb7 0x23ae6d588fa8cf3 0xb9c02082d90d86))))) (q (q (q (q (w 0x10616c80410cb6 0x359a16cd01f1565 0x23aa173c71b0fca 0x1b240208af70d96) (w 0x10232dc04102e2 0x368480248eb8d92 0x2f3410049bd838a 0xf841f283af0762)) (q (w 0x27ec57b889693f7 0x196c0e281cb137a 0x343c3fa465b8082 0x7b4206820307be) (w 0x46c2a2834f0706 0x15447c281411c0a 0x1d34559876b0a92 0x1b2c69f865b0d92))) (q (q (w 0x1fd6020817115ee 0x87610e82430bcd 0xe0c0178aeb07bd 0x5047028545069e) (w 0x2acc2a485511f0a 0x2bdc14286cb1a7e 0x1fd4475804102e2 0x3aec46d41718cb6)) (q (w 0x196e38d87e51df2 0x25646ce84b5203d 0x1fd638d88231566 0x1a8c3fa85511fe5) (w 0x2e9c7e781708feb 0x5c60208171038a 0x1060b886c50081 0x5c6290853d0ae9)))) (q (q (q (w 0x23ae43d855311e1 0x213642684b51125 0x26f643685531171 0x292e4ac8af31099) (w 0x292c4338ff11235 0x293e340895e9497 0xea41ec83d1565 0x32e06280cb0872)) (q (w 0x1e221cc2451bed 0x7c05b40798502 0x2de142884e803f 0x25e2427c0f11a8d) (w 0x1bbc5a649798dfa 0x29a63788a688ddf 0x31a259ec6f51abd 0x74c4d74b4d810e))) (q (q (w 0x251637b8944935f 0x20924dcc6ff1371 0x1bfc75b48258dda 0xfe0e5803e96ab) (w 0x2d820fbc1f71dad 0x1bc40aa4b5b8de2 0x2d860fd8e0282ab 0x2b9a5d3c6fd1789)) (q (w 0x1bc47684ae78dee 0x2f1637d8f4e9753 0x39da587c6fd161d 0x77c0aa4bcd8df2) (w 0x77e0e58fcc82ab 0x137a5f3c15f1f71 0x12a424544df8396 0x13361f684cc980b)))))) (q (q (q (q (w 0x238c46f8a7d1291 0x312625a8d9c9293 0x2e265c4802919a5 0x25ec42684b51bb5) (w 0x3282426cab312b2 0x18ac32b4c5d82f2 0x3ec41fd8a7a98d3 0x118442c885d10ae)) (q (w 0x25f43e88ab312b2 0x31ae340891494f7 0x3762640c5170b21 0x2b52644c4551562) (w 0x90c64241c7838e 0x12ac73d4ca183fa 0x334e165889c8957 0x227467dc2171b21))) (q (q (w 0x10466983df03fa 0x351e36588be99a7 0x3124478902710f5 0x256441184a11a5e) (w 0xb440e28d7d0e36 0x357c56287f49abf 0x22741ef82d1038a 0x175470489130082)) (q (w 0x357e020889d19a6 0x35da6b3c5511171 0x34bc32d895903d2 0x32246f2465b838a) (w 0x5d45554c8988aa 0x35fe704889c9aef 0x1a044408d77118d 0xb64031895f1222)))) (w 0x27bc4118d7d04fa 0x9f638d890512fa 0x71413e81ed0fe9 0x9f64898cbd1962))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(15,114910240563337),(17,109412682498185),(24,8523328107792261324935),(26,7969754636150751019153),(31,68723436568605),(32,106115154051119),(49,7626810005901326202649757012918300),(59,995390085313699978),(60,130302598029450),(67,139104932995265),(83,78623671582742),(85,113261375783055),(86,117659959230615),(87,9298244507665215881385),(91,1080969473349263407),(101,435805674616520401644369838214),(105,4612095889977903415318),(108,7160007530547748276417744959963165),(114,916177787583101432530488442964),(116,8117414157133615882380),(127,386576056749472643801173466243810168381466),(139,1135039612752240809),(141,7969961814378463592601),(159,118207768879242),(165,9187568539678377894089),(166,968382784086392978),(170,562998336295469085),(181,534855082932946762949941444752),(184,9039881987201338376343),(185,1841985993033531402),(202,119859250954395),(203,3383607),(206,1085473625216540847),(207,9150404801458388541468),(208,1117012018358452376),(211,86446239720610822038487062),(219,316949224269422262507725512719),(227,1288061930967343126),(237,96718788228419618215272465),(239,576510785451433998),(251,911232676960712175905661231149),(252,222104838832168),(259,31131758528153741401669642),(263,8855432564711244300430),(270,1040455771018895529),(275,8523413684433464967302),(292,11142099159290017587238),(293,2176963526717933445159),(308,562998336295403549),(311,16644751449),(312,98967926169768),(315,9187518998982964994201),(318,343045836833112708386833551040645879308416),(350,96718788228417968478093329),(353,33851841631294956146851856),(363,623997044361407791257596911796),(371,76171182000704312327208992),(374,17833685210871661313736710),(377,11437247068317056942099),(382,6368958884011645846577117779017768),(391,7121280982050149761170),(396,819750800968704143),(400,1116992773347090489),(437,36269877760486248263516184),(447,75264524642109965081100456),(466,1842040971433844776),(470,37478951172067865624117276),(480,100617461899411),(483,9335151509361906786461),(500,216059672625224),(506,1010260021163242775189194899466),(512,12027736552154121953286),(516,539804728908916651923290013831),(535,1134992876594987040),(540,128103306305670),(543,1049431081818857606),(547,27506161805062804009533446),(554,576527279736946744),(562,132504641470601),(564,111830250545370408986271794),(572,1085489020795486384),(573,7969961829223346929810),(584,66499000698579723998519450),(597,100949475365900790123339790),(605,8929309626192165789865),(606,1121528814205788361),(611,76171477310785256679997496),(613,131955422773392),(614,117112015798416),(617,27506272503542194532073478),(623,576523980329312285),(625,34457559077345613054541842),(644,7504798598752878630140239046606888),(646,36272091640011414164799540),(647,648588718239907862),(658,86446239810705904330080278),(690,36271058496239748084465688),(697,136903761952921),(701,576510785921220633),(708,133055739748507),(720,224306613780509),(722,1747463181846544456),(725,139103053766856),(727,968387732693991562),(728,121510733349021),(730,139103053611165),(731,132503232192657),(734,138553297944732),(735,1585329197147226129),(739,139104933011688),(744,13209463093723271061542),(751,891425031574052344718489354278),(752,119310837670039),(756,1121523314097201318),(760,37783101318067910724976692),(763,36573880323514957748928556),(764,37783396483989687744757812),(765,103916399558813),(768,5030636817228700979763500968902807),(781,9150666051479267508390),(784,37783101318056363772248104),(794,9298253473629562667040),(800,63145794036037720617211347521329856569),(806,15906513073),(813,41875712499082459599994817546344726649),(817,100957481194278136622710854),(822,1135026965348057115),(825,134704335896755),(826,8523373161384681005198),(828,10552519480646496944150),(839,105563585773601),(840,162181455118376),(841,119857236893723),(872,62481180045575623294736281731837919280),(883,134706416558269),(885,3473536),(887,1657393389933232205),(896,213856219643910),(897,8486466158039661658246),(898,216055242899462),(899,972895730972352647),(900,213308745809960),(901,34456525915544702910005266),(902,222652312666118),(903,224851335921670),(904,224853617901608),(905,1508763056686546982),(906,316946806048744554688024018976),(907,539798077934638229733209538574),(908,3547451),(909,3383424),(910,599232499111764944048062873743),(911,3186959),(915,3186967),(916,25993897478173524536410118),(918,3449113),(919,3514649),(920,3547417),(921,981886983817895994),(922,3350811),(923,3416349),(924,34155253821948813988233265),(925,11437801047356919398438),(926,3383583),(930,70370891874318),(931,2351232),(932,4132561606655254822952),(933,36270136028414079079350296),(934,3539072),(935,213310893555784),(936,1000367381845531651190460612648),(937,65894168840374084862853258),(938,3186983),(941,3186987),(944,3350827),(945,3383599),(946,1035937327380496551),(947,869291496381325465),(948,91284451130204739908780043),(949,3547439),(950,139104932790485),(951,3186995),(952,139104933011672),(953,34456525915544701768908806),(954,2810167),(955,34758831188952051053969430),(956,3449143),(958,3547447),(959,132504104698031),(961,3383611),(962,3416379),(965,1693419988129865753),(966,1121523864994111639),(967,11806479192865622130736),(970,3088705),(971,111225898316026437949587473),(973,3547457),(974,3187015),(975,3099395317538511470598),(976,218258695880776),(977,3318087),(978,220457719136328),(979,222656742391880),(980,224306009833544),(981,3318091),(983,3318099),(985,3187019),(986,64685206127272410331078795),(988,3383631),(989,562985691509047338),(990,3481935),(991,3514703),(994,3187027),(995,576509136116858897),(996,186368428949510),(997,3383639),(998,34760011924705551143452694),(999,316947410068982056475947171862),(1000,3514711),(1002,9187564032779745624237),(1003,3383643),(1004,2842911),(1005,3514715),(1007,37480131907821365445066780),(1009,68725584363552),(1014,13023977838920633810992),(1015,68725584298016),(1017,1022601344229814078840305811543),(1018,41875590804629673688231995025753317408),(1020,3449191),(1021,3481959),(1025,83021718093838),(1029,103915594293390),(1030,2482304),(1031,3209985700644520198170),(1033,3383667),(1034,3416435),(1035,3449203),(1036,1544798451580682290),(1038,864776896603971648),(1040,38688983926947801589170246),(1042,37783396497499936803749944),(1043,38690090862202111517982752),(1044,76171477306276165937881288),(1046,96718788228419618752167965),(1047,1585329197416046624),(1049,3121280),(1050,576496490458316832),(1054,72543149938081232161833048),(1055,1135039612819210412),(1056,576529479565672540),(1057,3440768),(1058,8486488679886492393677),(1059,38689869442725882091987023),(1060,10552240221737351307296),(1062,72543592659934603144527904),(1063,6936818040514165268627),(1077,1116998270905163831),(1098,1135043460169924701),(1101,1504264403250921542),(1107,117659959230487),(1141,1080981568514555993),(1169,14832836817),(1170,113813011112078),(1171,1360113478899417105),(1172,2629919),(1173,1117019161626460249),(1174,8486186887577791701081),(1175,576496490458251296),(1176,10589007594799740878880),(1177,1117024659184681049),(1178,1288079525166710806),(1179,86447346669393527330840598),(1180,932357836364963985),(1181,3449209),(1182,316949224343213728106459562016),(1183,72846304009446391815987376),(1184,119311441690777),(1185,284753715345052492021656395793),(1186,4464634531778367258656),(1187,193519952724033),(1188,7626810005901695470844333410418766),(1189,2892063),(1190,4722911480553876947000),(1191,3088695),(1192,576509136654090295),(1193,576527280542253112),(1194,70374918848544),(1195,2891904),(1196,70374650413088),(1197,2892091),(1198,1080990364070625361),(1199,544999334170386520),(1200,1117024664621293736),(1201,9150666051479267770566),(1202,134704336044232),(1203,111610229284998),(1204,1040449725315334286),(1205,977397681265098894),(1206,576522881690370096),(1207,116562259992721),(1208,954876934080757899),(1209,3547423),(1210,4575283473772280610860),(1211,11142297321521979711530),(1212,11806425149669892284448),(1213,1080983767806247005),(1214,3506304),(1215,8855139778499468304443),(1216,114363101986887),(1217,6490910862178492698276088439570464),(1218,12281339927),(1219,1585329197147168785),(1220,1288079525166710798),(1221,1288079525569585166),(1222,911162559004888571988586995760),(1223,124523824041323385426673696),(1224,11437526296992653131814),(1225,136355079839911),(1226,936862535705477259),(1227,1085481323408703627),(1228,76473708761179823231574216),(1229,74962256293718162583183510),(1230,8892366588004559020166),(1231,157233853964302),(1232,2629947),(1233,5111783788315420822729688700616904),(1234,1918668573440794230794),(1235,33853022367048455967801360),(1236,1044962122311065775),(1237,3099395317540793450536),(1238,136904768675993),(1239,4722659249833927426065),(1240,842267148361449518),(1241,38690238436154701194428448),(1242,3514721),(1243,2892097),(1244,3394561233270834855965),(1245,132504104542368),(1246,963872585039945786),(1247,1292603467974180896),(1248,616566985867709920896671506464),(1249,309521584070549411513952895005),(1250,707150362641645626),(1251,102814874558598),(1252,38689020838453646253965344),(1253,2580767),(1254,1040449725382910154),(1255,1040450275608486038),(1256,3099404326940615180298),(1257,3481903),(1258,1292563883072208918),(1259,3449175),(1260,2810143),(1261,3247018808627060539418),(1262,2547999),(1263,4722911480553876881456),(1264,72846267003352858871840936),(1265,869298093920985248),(1266,1139516820342284448),(1267,1040432131183337622),(1268,1117010367546597430),(1269,2892119),(1270,3416445),(1271,3514655),(1272,136905573982361),(1273,8486371572000851640494),(1274,106114953126063),(1275,106115422879912),(1276,56826413423925238221193362),(1277,9298280515572252205216),(1278,3394597262067920928800),(1279,986407080079573139),(1280,986402131471908998),(1281,842273747645841542),(1282,2892111),(1283,3416411),(1284,34760011924706101771681818),(1285,824257699600760999),(1286,108203104070562660382826534),(1287,1139543209829310624),(1288,103916131229862),(1289,8523265060698026549423),(1290,1040432130981970062),(1291,8523377664984039940300),(1292,1134992872366907451),(1293,562985690770702365),(1294,8486340029205837258813),(1295,864793938631483456),(1296,138548934615101),(1297,13208413754460270542886),(1298,842269899086766219),(1299,932347939015483531),(1300,9298276008122253246514),(1301,972895731307430035),(1302,118211795427475),(1303,9150670557827942449320),(1304,869295345141883022),(1305,1035930179346415643),(1306,70370891841550),(1307,102816619372691),(1308,132505715417264),(1309,8855414550312466382990),(1310,3481969),(1311,131955691233424),(1312,1040445877024571527),(1313,8043712772873949134986),(1314,981899081869263046),(1315,76171477306276163790143656),(1316,37783211921949166198521888),(1317,76171181775517733888917536),(1318,38690238458672697787777056),(1319,4612231017211802476632),(1320,1918659564040838266886),(1321,113643749955256794804297784),(1322,13208332681418425950255),(1323,105561236906039),(1324,136352327213111),(1325,936862532081139847),(1326,13651153631026661179442),(1327,837765749099577482),(1328,41875590720418919977025272420071899158),(1329,9298244486775166017692),(1330,132505379938511),(1331,85222285721734),(1332,1711436585663037469),(1333,96718788480624496352821280),(1334,96218677321870),(1335,11585073225236054728730),(1336,96768432914478),(1337,1103514963975757970),(1338,1085481323139809415),(1339,1103514961828012178),(1340,927847080649941007),(1341,313095338594683576659295603217683947192336),(1342,9298248997517256466510),(1343,1080959577744744497),(1344,1080943079768596527),(1345,12282150963),(1346,1040432130646196270),(1347,8486470663288824971398),(1348,599232499111764944048062873734),(1349,1040449725315760270),(1350,118211594215559),(1351,121510599155912),(1352,936862535503896711),(1353,1085485721589465289),(1354,8855301946026721869968),(1355,9150670557827942711496),(1356,968389382498336903),(1357,121510196502728),(1358,136903694622889),(1359,83022926962826),(1360,106114483200145),(1361,981886977240703003),(1362,932353984919879819),(1363,869289297358094493),(1364,981886983817609243),(1365,1288077324331466777),(1366,14362288217),(1367,1089998117846769830),(1368,563016481593032760),(1369,70374918914080),(1370,576511335945879578),(1371,68725584314442),(1372,127007620407462),(1373,2066283061724913516558),(1374,968387729405624455),(1375,138554371711148),(1376,1121528813870252208),(1377,38688873246482259215908886),(1378,106115489833113),(1379,7626978365443625745080110658355225),(1380,9298280541963484373200),(1381,6641620596288398672011),(1382,8523206506205483950226),(1383,4722762843619466625046),(1384,4722762843619466625038),(1385,1135039612819472588),(1386,1288061931168702486),(1387,1040449725517127830),(1388,1558314196654440474),(1389,73148498426729119549341864),(1390,114363102093451),(1391,38689020838453646253621274),(1392,2878034390303264292870),(1393,1657386792527921231),(1394,1085494518957400233),(1395,1585333594590093344),(1396,599232500034174211926862971030),(1397,1035925232752582790),(1398,139101174235293),(1399,576509136654090262),(1400,3408000),(1401,576529477686001693),(1402,1842020077893926918),(1403,106115422724249),(1404,139101174210713),(1405,3210093795282921119769),(1406,576493741612089370),(1407,576493191252230170),(1408,576491542320398358),(1409,118761685926023),(1410,50583440990233),(1411,114363102478471),(1412,1950088878576943126),(1413,8486475169637500305608),(1414,8486466158589753508040),(1415,13577312604387052888111),(1416,1035928531555958952),(1417,1288077325875019802),(1418,37481017459623294560436276),(1419,132504104444049),(1420,14161469587),(1421,136904701575337),(1422,1044962122311065769),(1423,8560329705974331457736),(1424,1089998117309563015),(1425,1121530463808970968),(1426,936862535235461255),(1427,1080992019110232231),(1428,114857140314786375599358012),(1429,1558296054712582203),(1430,7464233779847732961745848897241160),(1431,4464634540574997348384),(1432,1085497266327126161),(1433,136905573965977),(1434,1396163716999209010),(1435,73752592536779443454320793),(1436,224855966539786),(1437,12953452605),(1438,13577348635934797389872),(1439,1040450275608510671),(1440,1121528814205984976),(1441,1288072926284955665),(1442,224854087524358),(1443,96718234826095207838384153),(1444,10551947470165225160721),(1445,15090724729618744590346),(1446,1121529364297031849),(1447,119861331779735),(1448,576496490189815840),(1449,299615645461891771489036132384),(1450,4362567736),(1451,118209782145162),(1452,100617260769449),(1453,68727262109756),(1454,70370891874326),(1455,856689267197407851383156326406),(1456,69519950035413761118060678),(1457,69521130771167260804972683),(1458,940873120095320660024565923891),(1459,118761685827607),(1460,792729753094414482),(1461,4132561611054912176172),(1462,7707632599820903830486333428211784),(1463,33853797224871843798024232),(1464,7637528555652408147990),(1465,710650428004830577800832614425),(1466,869298643475431581),(1467,106113409425553),(1468,8855306445777454497936),(1469,1085473625619144864),(1470,30830486416546749686562822),(1471,75264524642109967228846280),(1472,118761685434451),(1473,1558314196654506013),(1474,544757697290793403921059741836),(1475,118211594076231),(1476,73148055835457595490033799),(1477,14462706768234112671750),(1478,7627077366491404415415201427030088),(1479,11806492703664571342873),(1480,8929206035155875692742),(1481,1085494518957662409),(1482,1121523315976626377),(1483,1085495067505336465),(1484,972895730301067417),(1485,1504253408134668358),(1486,1135039612752363721),(1487,846853145309220565352855535686),(1488,130305953980587),(1489,1094475326778867880),(1490,1089998115900416169),(1491,7708107968796173888456230609363004),(1492,1711436585662898236),(1493,62869935586730328995233928),(1494,118761685434439),(1495,36271648864101102483046444),(1496,65289927314005407328051336),(1497,127008761258150),(1498,1040450275608289415),(1499,1089975025887764626),(1500,4722780858017976107030),(1501,63475173277808086433841299),(1502,562985691509030944),(1503,225331384385924658206475477010),(1504,12618036865563303231567),(1505,2596457950850156081007115670716448),(1506,4169432585602442068000),(1507,224308761436232),(1508,8929264583050610270409),(1509,118761684885527),(1510,544971292731113504),(1511,1697298636805591089158),(1512,13651113095329265180691),(1513,8560329705972183711912),(1514,1540294300318351379),(1515,132505379938449),(1516,136903762043084),(1517,1121523315976560841),(1518,8560329705974532849870),(1519,136905372786904),(1520,136905372664009),(1521,5111783787408652625982783657197736),(1522,96718788498638895130804256),(1523,616559730283776518244101374091),(1524,11806479192865622065184),(1525,139104932921525),(1526,3320756248072293531654),(1527,111229698818183583326920775),(1528,1612416766616059942),(1529,108208048433055081739894822),(1530,118207567044679),(1531,139104932921533),(1532,623997044361407791259610415304),(1533,139100905865373),(1534,37782289566731082144284704),(1535,132502963167313),(1536,103371644007129452095668311),(1537,136905506881717),(1538,1504245711217238030),(1539,8892393620597372199057),(1540,1135039612752437449),(1541,1288059731944095769),(1542,14020088512500852293692),(1543,106115422879917),(1544,8966153550553756868782),(1545,1080992019110232241),(1546,1044962122311327951),(1547,8486479672687237652682),(1548,133056410730662),(1549,25390246441294180282368039),(1550,932325396946477190),(1551,113809252556943),(1552,9187564044322335940742),(1553,1139547611365736648),(1554,136904768684149),(1555,846849518089030855946956030024),(1556,96718677547955175890878481),(1557,936862535503929483),(1558,968374537145409671),(1559,179775788908616),(1560,69519950035413760782459014),(1561,1842034374364004401),(1562,1288077325875019790),(1563,139101174210705),(1564,8855486620551492485288),(1565,1094493471136735379),(1566,1085495067505434827),(1567,9187564043225576104141),(1568,9298280541962209190092),(1569,10551947485560669921312),(1570,1085495067505197165),(1571,1135039612819472587),(1572,62478827583202574600534130422836822097),(1573,316950131222090942203143323680),(1574,1661898637150126112),(1575,12987084355170120368160),(1576,9187564043226314367183),(1577,1040455772629557383),(1578,1044962121035997319),(1579,1089990971155439762),(1580,8523368657784717525126),(1581,1040449725315375251),(1582,38688983931451399874019357),(1583,1139543212782157992),(1584,100067437764751),(1585,130306356682952),(1586,435582699761135632539308260487453407969309),(1587,38690090848689112069111840),(1588,1139543210835968173),(1589,138546586230899),(1590,12618090910408166268950),(1591,12618090910408166268998),(1592,111225898316026437949849648),(1593,119861331747017),(1594,139101174300832),(1595,139104932790453),(1596,2066283061724913541134),(1597,576493741612023834),(1598,8892375600151817486536),(1599,1121528813870399686),(1600,8117553800061904306330),(1601,1135041812513890484),(1602,1135044011537268916),(1603,38690238436152500291895325),(1604,5111781311528204660937309094084664),(1605,111611974123661),(1606,12765561280206010277917),(1607,972895730904776839),(1608,2140056523923073073162),(1609,1135007172125237302),(1610,11806479223652350337056),(1611,114859759342597481028821024),(1612,1747432393037717551),(1613,222657211752454),(1614,96718788228419618550841369),(1615,1819489987075645487),(1616,1135044011536818345),(1617,1085463729074946190),(1618,932356186829086859),(1619,981904030141407378),(1620,8486322025257252274310),(1621,2878034390303264333830),(1622,1044962122311000233),(1623,106114214731921),(1624,106115557032093),(1625,106115020071065),(1626,8117409665079062012051),(1627,3506241),(1628,1049465169229701254),(1629,1040428282691272873),(1630,106115557187752),(1631,544755278406032920444406988938),(1632,1288079523354746894),(1633,1040448076048335047),(1634,968388282986668167),(1635,15975704609030874193934),(1636,8117553796212875042955),(1637,113811198722191),(1638,1085481323207401670),(1639,972895730300936330),(1640,9150670557827942441133),(1641,1089977224978047104),(1642,98416425255046),(1643,130304208887976),(1644,69521315270132641979064454),(1645,18438037404183536125165574),(1646,127005875363990),(1647,124808999886995),(1648,968391031765778567),(1649,1040455773166624934),(1650,69823804979453883109982342),(1651,576949579437753854169768378502),(1652,1878064824006098994),(1653,576487143736950822),(1654,11437499272096421175334),(1655,977399330801049742),(1656,132504104689837),(1657,1612415117415727142),(1658,128107534688406),(1659,127008760782983),(1660,113643749973274493660758072),(1661,8929075412622390976681),(1662,35738087718941),(1663,1135039611141693582),(1664,1121528813870399654),(1665,8043712773423704948874),(1666,121510666264714),(1667,1859699),(1668,1049465171377447046),(1669,136904030486741),(1670,1035947225669755014),(1671,113259361722383),(1672,111225898279992691517685777),(1673,576504186167099414),(1674,1540279456911474743),(1675,12886081569),(1676,86445796998759650079014934),(1677,1080966175620202523),(1678,12987084357369210339357),(1679,3209985700644520198158),(1680,57128607958316401283940490),(1681,6973707026161670078602),(1682,8892118868581959295122),(1683,824256600088977543),(1684,8523413693231168536710),(1685,995415378779332754),(1686,9335169526511208620205),(1687,131955220938833),(1688,138548934844507),(1689,102815948431406),(1690,1116978479696125980),(1691,1117012564556595289),(1692,127558852501670),(1693,837755298839748666),(1694,111225640025577860217970735),(1695,138553096110173),(1696,133049296560245),(1697,9298248963432396005392),(1698,10201538649),(1699,1794106),(1700,56826413423925238221193367),(1701,106115422920864),(1702,842269348727054478),(1703,1040455770549117063),(1704,127005875372207),(1705,1085466478122492072),(1706,132503232192687),(1707,1080992019110371495),(1708,1121530463741853863),(1709,76171514204273412018700455),(1710,837766299459616934),(1711,41875712504042078070111753760954130560),(1712,1441218405574606873),(1713,139101174456496),(1714,1121528814205984944),(1715,963872582959571002),(1716,4908912642396202648349303235002568),(1717,1121523315976298665),(1718,981896331680506002),(1719,16913465473),(1720,35737819283481),(1721,118761685573767),(1722,136349643120727),(1724,106114617516192),(1725,70428415436174596618125454),(1726,136353804386393),(1727,74962256293718160435380270),(1728,134702456807590),(1729,7932924208295196156042),(1730,14362542169),(1732,139101174358189),(1733,96768768655499),(1734,1089973376687440038),(1736,1089975025954881702),(1737,128104850071694),(1738,131957301805227),(1739,981898531710288010),(1740,1135044011469701289),(1743,316943783143931241201653776406),(1745,1080977172481056822),(1746,1121515068162900149),(1747,7969808679346547925128),(1748,31240570030091087412137042179891920925),(1749,8928926763592144248864),(1750,119311374590104),(1751,23575750664013640577925126),(1752,138548935098401),(1753,100617059221639),(1754,106114617442461),(1755,32946327979816186408239144),(1756,1049437680969285774),(1757,128106460790951),(1758,139101174407344),(1759,871585957584250582256518365216),(1760,927827294809628700),(1761,1067455378080784550),(1762,130305752514731),(1763,869291496851218574),(1764,8486470661086043488339),(1766,69521204589668203077222534),(1767,12282093703),(1768,9187577558970112794791),(1769,569518312424582741825109966982),(1770,9187577558970112794774),(1771,792729752087707787),(1774,9335174030110903369933),(1775,136904768463029),(1776,932341339932188806),(1777,1121523862846480534),(1779,136354877808745),(1780,9298122849998177460310),(1782,1135039612819472525),(1784,132504104591421),(1785,8892267494516890919078),(1786,132504104591520),(1789,8892272009660383592600),(1790,62871780364736984255660168),(1791,1085473625619161256),(1792,8892199941072705937575),(1794,118209782366361),(1795,963879731866034322),(1796,74962256293718160435437736),(1797,842273747646120104),(1798,106115422871725),(1799,1135041812513841332),(1800,9298249016208954138736),(1801,1085463728873414798),(1802,6899906541816393212058),(1803,7121285486199533084817),(1804,6936818042713054355603),(1805,109413689245831),(1806,133603213631623),(1807,842273747176317063),(1808,1049465169229701263),(1809,8006783227888810475654),(1811,16711819465),(1812,9298262511619103187123),(1813,6899906541816393212043),(1814,100617260589203),(1815,846779546565165203),(1816,118209782366355),(1817,127005875388591),(1818,1040434330542112918),(1819,563016481593065532),(1820,9298280542513910939817),(1821,1040437628540108969),(1822,9298280544163245916340),(1824,11437499272096421175318),(1825,8486430115490425069607),(1826,100617462005907),(1827,66526628151328),(1828,10552519480646496944142),(1829,10469744731),(1830,66526359715872),(1832,6862981525173181931655),(1833,837755298705260571),(1834,1396215943801389078),(1835,139101174407328),(1836,1932094271880691726),(1838,139104396050625),(1839,11437526291494759424041),(1841,28455182449),(1842,1396163716999208998),(1843,6125438744705404038538038238920710),(1844,96718788444595699669393440),(1845,2914801762269296590870),(1846,1292601818639646749),(1847,576493741612089373),(1848,12323460916986400858126),(1849,126456051392551),(1850,11142869348493644128270),(1852,869298093920878737),(1853,12322888959833724805134),(1854,8744693534779314937998),(1855,6936696433977169379421),(1856,1288055334098911249),(1857,10552519497144875737120),(1858,222659493994568),(1859,1012749804811233951241069928488),(1860,837770148085809267),(1861,6125540256393235927987932551790632),(1862,12080971821),(1863,10847144907794660253719),(1864,74962256293718159898493070),(1865,106115422904496),(1866,842273747176325286),(1867,114363102445583),(1868,1040445877024596103),(1869,12987070839973459787793),(1870,932341891634380939),(1871,4612104892776360001542),(1872,37783396483989686670753832),(1873,7637789812264853913735),(1874,932345739992227975),(1875,62870636581023926715531400),(1876,986402681496125579),(1877,986402681496150155),(1878,4132561611054912176177),(1879,213858971246598),(1880,136905574195431),(1882,76171514199765414411894955),(1884,576511335140163601),(1886,7464456616006681276377449464774704),(1888,576529477149130781),(1889,64682844574687970797551645),(1890,213858702778378),(1891,1558295504352665629),(1892,1819479541178261514),(1893,1918682085339187970058),(1894,576510785451458589),(1895,2176950012070290743302),(1897,9335174032310597722319),(1898,222654258888719),(1900,2029376059480614297610),(1901,1842015682263474191),(1902,37782363281649782474809391),(1904,963849490866233359),(1905,76171514204273412018692263),(1906,824242854582894726),(1907,9335174031211019157681),(1908,9335174029561080225960),(1909,66497856761726133561598092),(1910,4612194960923368480800),(1911,10551947481162623344672),(1912,8929061901823508865193),(1913,1288129554824822810),(1915,3099417838839008919579),(1917,120409073868934),(1918,100063678832697),(1919,19646963250823611354791942),(1920,932341891634348167),(1921,96768164479022),(1922,12214525975),(1923,792727003308638254),(1924,96768433111086),(1925,932347939015188526),(1926,932341341543014539),(1928,14314966166514163875880),(1929,13824811023),(1930,27203745788116975902408719),(1931,1121528813870096557),(1932,85770296107069),(1933,1121528812594897041),(1934,932341341542989959),(1936,2140020494574620327942),(1937,132504104697902),(1940,106114953125934),(1941,871584749912737487254077046801),(1942,9298262516566905512115),(1943,981897974504890385),(1944,7140032177226632345236223594332192),(1946,1121528812259319953),(1947,842269349196734606),(1948,824254950418817166),(1949,508942496047685664),(1951,1080943082922696719),(1952,3431445719713805582342),(1953,4722830383871055749134),(1954,70126220951324129169359015),(1955,36573289942131804184068102),(1956,13825351761),(1958,9150404794861318774800),(1960,1135026962529230864),(1961,9298239962829606625341),(1962,1080983767806246939),(1963,1950108668578209806),(1964,4612231017210392879133),(1965,138542827675707),(1966,16912195675),(1967,4722780864068981317664),(1968,576510784042172438),(1969,15975704552955713871886),(1970,6752084827467281596433),(1971,2072690),(1973,4612095881731566329888),(1974,19647221518752543628550150),(1975,299606879753503327853501440057),(1976,12282150951),(1977,11678121999),(1978,1288147144863383566),(1979,14361747479),(1980,981902378725490711),(1981,1932094270068727822),(1982,10469728283),(1983,132506721984685),(1984,576510785250131994),(1987,4612104892779514535976),(1988,119859250946183),(1989,837769592356388891),(1990,66498483964537087903039633),(1991,1121528812863652044),(1992,534850549461091679044518412422),(1993,83021718093850),(1994,28110882991803498058055720),(1995,1121528812796190873),(1996,1094492919233421465),(1997,4464621008333423632416),(1998,2064513),(1999,76171514087164425658622131),(2000,4722884429816101527578),(2001,85771571175457),(2002,131945757810735),(2003,13872496536164938293303),(2004,1823981489793130502),(2005,16106790991),(2006,16107814993),(2007,9150512902143969075257),(2008,576508586361430048),(2009,1135039612819316912),(2011,16913219677),(2013,1121529914053157045),(2014,136905507012789),(2015,284752506234715910802440798214),(2016,1288061931168702478),(2017,139104395731064),(2018,106111194562672),(2019,12953067632),(2023,1179681),(2024,10470162465),(2025,131951059410991),(2027,16913399937),(2028,86447494243346117275418638),(2030,132504104411281),(2031,927843781712404495),(2034,157234122432534),(2037,1277985),(2038,1085497266461581488),(2039,1966209),(2040,576522880616235025),(2043,106114147655833),(2046,12886147105),(2047,708167596529302825997384810520),(2050,10470228001),(2052,136902150684784),(2055,1116994972370542650),(2057,1135043455740772441),(2059,7600707147086575173654),(2060,1135043456009175133),(2061,1135020366264770638),(2063,1135039057962598493),(2065,1135024764043100249),(2067,62871780148516369492869145),(2068,72846488427326089379152024),(2069,9298140883638878404640),(2070,106114684526737),(2072,871584749913088801013112733728),(2073,10201727009),(2074,1089975026156232870),(2076,62566633927904530836750361),(2079,576522880616620064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb661108a111b21 0x334c020889d04fa 0x354444e427d9abe 0x104791827c99a7) (w 0x227467d8cbc9abf 0x33ee6af83af0082 0x28be517827f148d 0x357c67d8a6307b6)) (q (w 0x85c6ae427d84fa 0xeec1df8d778402 0x227416c83db04fa 0x9f66af804119f6) (w 0x28ba16cc4650071 0x342432c446594c6 0x284e50983e0945f 0x284c7e887f51225))) (q (q (w 0xb2c55383e505a2 0x10444e83e5058a 0x322426347f584fa 0x2a9e6fa889c898f) (w 0x9f6020827d0fea 0x18d613e8d7d0c69 0x230443d8b4911f9 0x196a3fac5ef10be)) (q (w 0x1aac3fa88ed16e2 0x25f433f882313de 0x1b1c08483330e36 0xd2c10f811d0292) (w 0x18d44fa83050692 0x1b2444e82d1038a 0x196e6be804104fa 0x196c48c8ff110c9)))) (q (q (q (w 0x227416881c51afa 0x36a4449465b8082 0x217a3fac91b1182 0x1fd448287978f2e) (w 0x1b1c69f871b1012 0xaac0e28f29060a 0x9f4364889d05a2 0x1fd632d81e90082)) (q (w 0x406444b83051b51 0x1fd449088c50402 0xb2c0e2865b03d2 0x9f4364889d058a) (w 0x19dc1a4465b8082 0xb2c32d8e090442 0xf6c020827d113a 0x25740f5888e87b7))) (q (q (w 0x219232dc95915e6 0x2acc2df901903d6 0x256481c82e68feb 0x222a173caf310d2) (w 0xb9e0e282e715e6 0x322642c90271095 0x1f8c2df8a7b0942 0x7ac38d87e512b2)) (q (w 0x257c625868905ce 0x23f2173cd7d038a 0x71448d87e30d8e 0x71432d890c94f7) (w 0x196c17387f48cb7 0x71432e8d7d14f6 0xb9e13e871b0fca 0x222a3fac1c51495))))) (q (q (q (q (w 0x7b40e285511d86 0x154447b4a7b83d2 0x7b43fa8a7b19f7 0x154452547f583d2) (w 0x7b40e287f511e2 0x3544173891303d2 0xb9e020889d07b6 0x10444e8db50c69)) (q (w 0x312c48643db85ce 0x22746da90048c6b 0xf6e1ed82e70082 0x278a3fac2d107c9) (w 0x362c69149e3877e 0xf8e509822107c6 0x13ec65383ed1f21 0xf04693867d0d8e))) (q (q (w 0xf841978305065a 0x8041f282d10596 0xf6c1f282cb058a 0x227417383e30ba6) (w 0xb9e13e80410d92 0xf6e16984650efd 0x20fc523823f1ab9 0x334413f877e87c7)) (q (w 0x1b2444e82d307c6 0x9f613e82e70082 0x9f444e82d31aa1 0x227213ec2e70082) (w 0xc0450542e78082 0x1196706834b069e 0xf840b781c516b9 0x47414c83af071e)))) (q (q (q (w 0x27d4180834b0692 0x47405382a09427 0x282c1a4834f0702 0xf941ef81c5075e) (w 0x282e1738e0d1426 0x196a509c3f316cd 0x1c6c40487971256 0xaac17382d1121e)) (q (w 0x1284754800a8cb7 0x17bc688864711c2 0x217c366890f0f2f 0x24146168e31053a) (w 0x196c1f083271422 0xaac4fa871b1012 0x9f450582e705a2 0x2e1c2ee465b9226))) (q (q (w 0xc4c101834501f2 0x2242525c3271b1a 0x22fc1008ad5077e 0x2b541dd889094f7) (w 0x47410b88bf14f6 0x17bc525834b0692 0x210c3fc874d12e6 0x7144898905121e)) (q (w 0x282c17383e507be 0x1e5c42f4a4b84fa 0x1c6c4048905121e 0xb4415589f50782) (w 0xd3c366829d043e 0x292c173865b0282 0x28a23cbca0b04fa 0xbac3cb82011966)))))) (q (q (q (q (q (w 0xb2c162865b1c0a 0x282c13e82e71496 0x1e5e08e8b488cb7 0x219c1a589031102) (w 0xb4418286c71f32 0x39ba514c8c713ea 0x312a525ce0505d6 0x2a0c1bd4a7ba026)) (q (w 0x71c0ba811d1693 0x25cc5258881038f 0x29ea525c74d0e32 0xe44525889903d2) (w 0x28a41f283df038a 0x1d344b9865d118e 0x23ec3cb88789453 0x1b1c7cc885f0696))) (q (q (w 0x22fc4fa82d1060a 0x1c644b981c68f2f 0xbac01f41c78e9a 0x71e0e388791c0a) (w 0x21e442f85610b7d 0x71c44881e903d6 0xf941ef81c50722 0x227451488bf0f2e)) (q (w 0x1c6c4b987e50082 0x196c505827d0e9a 0x71e489890f120a 0xf7a13ec1fd1de1) (w 0x190232dc3bf058a 0x8fc30046418c42 0x180660a8ce31336 0xb9c704821d1aa1)))) (q (q (q (w 0xdea3cbc1c70baa 0x28a61d18a0b82ea 0x354433b82cb0c35 0x1e5c17382210692) (w 0xb2c6a841c7838e 0x292e2a48b808f2f 0x221442980831981 0x3df447d4a7b9176)) (q (w 0x2e0603e8d9296cf 0x32f41c182170691 0x2e1e0e382e70efe 0xf6e0e382e707b6) (w 0xf6c169865b07c5 0x35440e382e7170e 0x71e0e382e705a6 0x2d6458843db8d8a))) (q (q (w 0x1be037847e96b3 0x34ba426c6c31099 0x25642df84a11912 0x2e1e6be897d136a) (w 0x25640928b711a5d 0x35f45c388f110f6 0xb441ef4b71838a 0x9f41008b71077a)) (q (w 0xf6c17381c71b12 0x2e1e42681c696e3 0x32262a88ebd11d9 0x1684668c07f0e1d) (w 0x3cac0df81310256 0x21942a781751fca 0x342647a88c5112e 0x34242a88c8911e1))))) (q (q (q (q (w 0x8041de83df0556 0x2dc40f681e9170e 0x25f44da89ef038a 0x362413e86eb147a) (w 0xef61ed82e7038e 0x2dc648c855111e1 0xef25c3cd671189 0x8021dec1c70d82)) (q (w 0x35e41004c8984fa 0x395c17389e51a13 0x34221dec1c7077a 0x8024f2c9e51cae) (w 0x34466de8d099b12 0x25f44da85bf10bd 0x9f46848dbd05a2 0x71c17381c507b6))) (q (q (w 0x348e34285f69a13 0x1ea4090811f19a1 0x21ec2ca89351312 0x1b0c25981e911fa) (w 0x36f41688861109a 0x11844f78d890402 0x2304559895912fa 0xb9c1ed827d1a12)) (q (w 0x71c36081c5038e 0x21360e382e713ca 0xd3c1f982031445 0x21e40a08cd18a8a) (w 0x210c3fc85610a92 0x3b3436188f89a13 0x7b40f4895d111e 0x7144268d091256)))) (q (q (q (w 0x279448981c7077a 0xef60e382e7121e 0x297a426c9f51595 0x1b0464449e58406) (w 0xb4c6968dbd1597 0x71c1ed83bd05ce 0x175413e8e08877b 0xef417386c10d8a)) (q (w 0x125405443db838e 0x283c63480290176 0x8042f58d8b054e 0xb9c16982211b7a) (w 0xf6c36084bb0baa 0x38c20e3c1c7077a 0x7542df43bd8612 0x24ec624895887b7))) (q (q (w 0x293c46144bb9086 0x283e46388c1117a 0x38c2624c2171b15 0x17bc67c4c69861a) (w 0x404c499882310fa 0x131c38d85611256 0x27fe0a189fe9913 0x7c25a9c36916a5)) (q (w 0x33e606680c900ca 0x234c46c8a4f11a9 0xda443c4a4f919e 0x22ea644ca4f1912) (w 0xe646b04d098d8e 0x2846e9849c9a4f 0x2304693887a9abb 0x3222693c8d31236))))))) (q (q (q (q (q (q (w 0x1b24644c1c71a8a 0x21d41b4894c9abf 0x18d26b3c8f9119a 0x349c3638d670b32) (w 0x197438d8ab30f22 0x357c64481c71ffa 0x2ef464a8c329913 0x1bbc5d387a90b86)) (q (w 0x1c6c51e87911062 0x24b44378e630732 0x157480790131266 0x357c64485610ab2) (w 0x19477545c3838e 0x1f8c03189c50ddf 0x164c38d882315e6 0x12ec1c889151566))) (q (q (w 0x75c44e836f1e76 0x28dc0e38a4f0016 0x1b2c47e40638b86 0x18c48d81d70fc6) (w 0x24ba031c1c7149e 0x2f1c74283a5193e 0xe441c7492d9566 0x3cdc1558e0b125e)) (q (w 0x25245138add1e1a 0x40fc41184a10132 0x293c38d8e4d0976 0x2a25dc257038e) (w 0x170c03184bb146e 0x243c0e38a4f03ae 0x199c1758e0480c7 0x5042a184d11222)))) (q (q (q (w 0x15442a48d4111de 0x245425dcaf1102a 0x18e36485c300c6 0x2ef4340863d0db1) (w 0x252648689090732 0x7e46198395125d 0x257c28887a70f52 0xd8c25684b11292)) (q (w 0x3934559883106ce 0x283c0eb871b098e 0x25260e38063149e 0x17dc13581d7125d) (w 0x168c2cf86ab0db2 0x38dc411883106c6 0x3844483871b098e 0x293c48d8399122e))) (q (q (w 0x18c5078949038e 0xf541cc88c2898f 0x24324a4c6a70d02 0x210c3fc8a230976) (w 0xd3c101854507e6 0x154447781410a92 0x12ee48784c70b86 0x26aa263c7e31a11)) (q (w 0x12c415f82bb192a 0x2ef43c885a30b3e 0x131c38d8ab31c9a 0x197446881d70c6a) (w 0x243c0e380630976 0x12ee7b88a2280c7 0xfcc42187f9120a 0x23bc0a085490a8a))))) (q (q (q (q (w 0x243c2e180630aa2 0x22f47b088f880c7 0x170e3608a88898f 0x36da31acc4d0c8d) (w 0x12b44e2c36706c6 0x20244c789791a7a 0xadc38d8f3b0f22 0x28de0eb88d0941f)) (q (w 0x1564625868312bd 0xadc4ef84b1141e 0x23bc61d800a941f 0x2cb2527c5490aa2) (w 0x15742ac85810b82 0x15442a188ee974f 0x283c4824c3b8a92 0x18c468889d0d9e))) (q (q (w 0x71c46881d7038e 0x1c7c3a74a0f921e 0x16fc04b84b10b2a 0x1f9481f8e4d1566) (w 0x13445d34c4b8e36 0x4c7c08c4b1876 0x3d844c48183023a 0x27bc38d8809116a)) (q (w 0x23325d3c97d0fb6 0x1b3c4678ba70d86 0x9b459e4ba7807a 0x1ea46198711125e) (w 0x257c1b383630a22 0x2cf638d8809129a 0x26246258013098d 0x12c459e88bd11f2)))) (q (q (q (w 0x27bc7268ab3095a 0x24d469b4c4b92fa 0x313608e8141201e 0x374619839306f5) (w 0x1ea42e08701131e 0x4c7c085810e9e 0x23e426389890306 0x13441f984bb117a)) (q (w 0x23bc6268c3b0a8a 0x15242a885590aba 0x27bc38d803d1896 0x1d3438c897d0fb6) (w 0x2e9c36188430ff2 0x18c3628285038e 0x12c459e44bb941e 0x2cf67268ab3095a))) (q (q (w 0x1e4415d84b118c9 0x1c6c4978e4d1566 0xfcc4f28a22974f 0x232442a80a1093a) (w 0x393481f85bf0942 0x210c3fc871b0fca 0x32260a18cd098cb 0x31942a4855111de)) (q (w 0x319642187f90016 0x15444778c890015 0x1fe46328b3d0a92 0x2eec50e4b3d9086) (w 0x11457f837d05d6 0x21dc757870f037e 0x1d3c3d481250262 0x14c408e84d10a0e)))))) (q (q (q (q (q (w 0x28424e83f30a6a 0x12b4258895d11be 0x27bc3e887190942 0x1d347268ab3207e) (w 0x22f446788ef12fa 0xda44a94bbb81a2 0x1c9c57f81370cbe 0x16143a7804509c6)) (q (w 0x40c285951316 0x22f462588f9098e 0x25f43ed89ef1566 0x1b0c72684b1095a) (w 0x237c050849b0886 0x393481f84a112ba 0x2eec29580d1050a 0x4de0e388cf066a))) (q (q (w 0x38c20c2c1e70355 0x1c9e61d84e381f2 0x154449588ef0282 0x1b1459e800b026e) (w 0x12ec5078063038e 0x207640e88cc826f 0x237a031c6c500c5 0x40fc250895d1aba)) (q (w 0x3dc0778c3b1c9a 0x18c59e81370016 0x25760e38a0f0976 0x287467e82bf174d) (w 0x30ec4ae818b111e 0x4dc00580f701de 0x12ec59e88bd119e 0x38c403181c7141e)))) (q (q (q (w 0x4dc25d800b01ea 0x4de0eb868e80c7 0x18c25dc1c7146d 0x12cc04b4063921e) (w 0xc3d487211f62 0x1a3e009812b0e1e 0x327422a83950bed 0x1c6c3c883691ac2)) (q (w 0x24bc7b783d892bb 0x1c6c3c880b30966 0xde01b80c68167 0x262e0fc80131f51) (w 0xdaa031c0631225 0x7c40654a0f8be6 0x2acc52585808197 0x111a0f8c97d0fb6))) (q (q (w 0x4740f84a1d8122 0x261457e4a4b96ba 0x149c0d9498596ba 0x1f943628dbe967b) (w 0x145c6e64ba78e36 0x34fa5ddc4ff07da 0xfdc3cf4c4b8d8a 0x31b463781310256)) (q (w 0x3226362891e98cb 0x23da668c6c51219 0x32246688c650d8a 0x2acc3f185950b2e) (w 0x2ab44be87d1007a 0x2272644c8fb0d92 0x12e403d4cd19b56 0x312c7be8a4a80f7))))) (q (q (q (q (w 0x17c6154a4b9912 0x2acc3628fb69857 0x25543408b6c9897 0x20c431c8fb7122a) (w 0x1b142ae85590e36 0xee428c81b29a13 0xd470584ff0a3a 0x5040f3834b0a86)) (q (w 0x24431887d00ca 0x15844688f651a12 0x71c44e8c4b0a92 0xd65258c8900c6) (w 0x354a625c0991c25 0x2e9c513ca271e1a 0x2e9e12b8c4b1c56 0xaa415282171aa5))) (q (q (w 0x342608e8a3500fa 0x13fc1f68a27082d 0x152468485430a8a 0x32240048063174e) (w 0x292c01a82571c56 0x3d6201ac8fb0d92 0x289e481888d1a7e 0x2aca525c3bd0015)) (q (w 0x32265568ba79f6e 0xd601a8a4b0d8a 0x1aac1b385f51259 0x24ec3408ab1192a) (w 0x17d638d87911086 0x24636811d0b85 0x34260db89888b87 0x27bc2e189091186)))) (q (q (q (w 0x2acc7db897d0fa2 0xd444e88ef0aa2 0x349e7b088b48b87 0x2b1c7c9818310d9) (w 0x24ec08e81411a4e 0x128438d87911086 0x245448d279c9a 0x2a226aec063038e)) (q (w 0x27bc2e18d5d189a 0x170e01a800912fa 0x14cc1fe841d09a5 0xff663689090a6a) (w 0x2622269cbbb150d 0x31944618bbb8d1e 0x16544be87d113de 0xf4632cab30b2e))) (q (q (w 0x2eec45e4d5d850a 0x16542cb83fd1aba 0x2acc72689ef0fa2 0x1544142803d12fa) (w 0x6cc4484bbb91de 0xe441a583130652 0x14c15588d1125e 0x28c615849b054a)) (q (w 0x166c2508d2709a6 0x245598e4d0b26 0x165c2fb4d5d9776 0x80425083171c8e) (w 0x99c15282531856 0x1aa45aa83d90556 0x1e4442187f90bba 0x357e05185590e36)))))))) (q (q (q (q (q (q (q (w 0x1c4404b83670579 0x1ea41ca83930e3e 0x3e044c280130e9e 0x22f426381831312) (w 0x120410182171abe 0x2344269834f07e6 0x15642ae8c4d0a8a 0x27bc3c88d5d0a92)) (q (w 0xf4004897d0e36 0x18c01a8bbb050a 0x3f6215ec5c3038e 0x342445f41b7836e) (w 0x23bc4be89ef0cba 0x2452263c905113a 0x7c22e1c7e30d82 0x1b047ae871f8306))) (q (q (w 0xaf42638c4d117e 0x170c01a897d13de 0x26641f844c7857a 0x9ac4d282fc9333) (w 0xf5436e8c9506ce 0xe643cd871913da 0x23443f887e717fa 0x245417ec5990b92)) (q (w 0x2eee19a85510fcf 0x1f9e142803d0fcd 0x25f44f78c4d0e3d 0x23bc3f389150b32) (w 0x71c19a88bf1776 0x1b04142865d007a 0xaf615e8035098e 0x2342263c2cf1891)))) (q (q (q (w 0x3bbc472471f958e 0x3a5c4c447e79802 0x34242508c6f07e6 0x1f942e689ef0fce) (w 0x25f43e888ef0e36 0x1f44c44bbb913a 0x1f9c624c70317fb 0xd45dd88be9a13)) (q (w 0x28b44cc4bbb920a 0x2a1c639871f10f2 0x2c0a18b190a86 0xaf441187911776) (w 0x17342508063174e 0x1c7e0e3871b0fca 0x30ea5ddcd0911dd 0x23bc626854515d2))) (q (q (w 0x27bc38f85490aa2 0x243238fc03512fa 0x31a400541b7836e 0x293c2e1871e95d3) (w 0x2a5a38fc71f057a 0x291424b83eb08de 0x31bc1f98c01149f 0x384c4314d098942)) (q (w 0x23544c4807d0166 0x16542cb88bf1a12 0x2acc4ac89ef0fa2 0x3224696825d12fa) (w 0x1c7c477855100c6 0x2ce0e38035057a 0x264c61ecc3d08b1 0x262403e8a5f0936))))) (q (q (q (q (w 0x138c5434d09949e 0x27bc25081431a12 0x2c45f897d12b2 0xaf438f80b300c6) (w 0x12e44cc44e3806a 0x1c9c271471f87de 0xaf4059800b0286 0x220409c834a8167)) (q (w 0x23642ca859712ba 0xc343f18ab3121a 0xd415e88bf0016 0x15440e380b30d82) (w 0xaf40598ae911de 0xb3c10b82a2806b 0xd601a88fa8167 0x325471b855d1db9))) (q (q (w 0x1e441cc85f5177a 0x3a1436d42bd8e36 0x32541ea8c9f0d4e 0x20c43c88399177a) (w 0x23da271c55d0e36 0x14cc47688f30bea 0x1c9e5e18a7c8beb 0x1aac36c85ed1889)) (q (w 0x257634089b291e7 0xd24d9c911122a 0xda45304bc38d96 0x311615e887c94c3) (w 0x2984436888110ee 0x3b72530c11d0282 0x22f44868be9192a 0x1b6c1cc88be9a13)))) (q (q (q (w 0xaf445f49499292 0x138e27188c2857b 0x252427182bd1a11 0x1c6c41887910aba) (w 0x125c53042bd922a 0x2a2408e85f50a7e 0x22742c884d11632 0x2acc2c9897d0fa2)) (q (w 0x24b2271c9590942 0x115441483670836 0x245464a8c470bda 0x23444ac84a109c6) (w 0xd438d879100c6 0x138e0e38bc3113a 0x403c4958c452025 0x23bc4ff8a890282))) (q (q (w 0x138c2a485510ac2 0xd40e3889d11a2 0x187474344e39786 0x17b42128651178e) (w 0x1a0455886ab06ce 0x1c6c41184a11062 0x264c24b87268beb 0x1964479825f1b86)) (q (w 0xaac1b383e30cae 0x230c1cc8bbd07aa 0x2acc41887910bea 0x1c6c41189590942) (w 0x17b46a086aa87c7 0x208c25083e3188e 0x29921f1c71b12b2 0x28c381849b09ce)))))) (q (q (q (q (q (w 0x138c1f188d08beb 0x24540e380631786 0x214c0428c0487c7 0xa941558bbd116e) (w 0x16402f84531c26 0x5045d647278886 0x1ecc43c88e10cc6 0x17d44be87bf0e9e)) (q (w 0x164c2e085a30b22 0x15842bc87271292 0x20c43c8855d0ab2 0x2c4be87bf0e36) (w 0x1544477854913fe 0x2f0c27188d107c6 0x24540e38063006a 0x138e58c8a8887c7))) (q (q (w 0x1b1c1f186c30069 0x299424b4035806a 0x2c0c4902a87c7 0x170601a8a4b155a) (w 0x33444668a2711fd 0xd40e385c1031a 0x30ec62688ee8b83 0x313427145f58aa2)) (q (w 0x2e9c2a885f511de 0x17062e0897d13de 0x26cc48a8f1911a1 0xd40e3818d1a7e) (w 0x1c9c5258c888e4f 0x34d44e1886e8e4f 0x50443a901310fa 0x2da41558aad0a86)))) (q (q (q (w 0x71c004805b031a 0x15842a485c1006a 0x299c2a148f38e4e 0x152401a88f31912) (w 0x270c44847278e4e 0x234447d8911122a 0x16c0c682a50556 0x1c9c07b800b00aa)) (q (w 0x1b342e08035038e 0x23642d388868b83 0x10be0c7842e8e4f 0x22443408a19190d) (w 0x244448a88bf11a2 0x3bec217800b0316 0xaf615e88d0885f 0x227462581f30235))) (q (q (w 0x23bc2a48d45057a 0x63c0e3805b0aa2 0x154447789ff0016 0x170477d842f0a92) (w 0x46e01a8063038e 0x1f9c63241f38d8a 0x1c0c60089091186 0x35b447788fb07fa)) (q (w 0xd40cc8055007a 0x11844be87d113de 0xaf60f98ab312b2 0x18c24d8d2709a5) (w 0xd40cc80551ada 0x7cc0e389590942 0x1ba215ec2bd11f6 0x2da4100864d078a))))) (q (q (q (q (w 0xd3c54482171a5a 0x13fc56e851b00b6 0x3e4c61d84d30b12 0x1544477811b02de) (w 0xd415e8199032a 0x216a15ec1f300c6 0x2eec45f43fd9e5e 0x106c28384590fbe)) (q (w 0xfcc20c853107d6 0x25f43e889ef11de 0x1f9c45f441b88c2 0x25f43e889ef11de) (w 0x2acc44e841b149e 0x1b3c00481950336 0x30ec4ac84a10236 0xd415e80ef01ee))) (q (q (w 0x106e47d806303e6 0x10641f584591891 0x22c347442f949e 0x10bc60088e51312) (w 0x27bc2ca88bf1ec2 0x1184250897d0fa2 0xa1447d8ab312b2 0x3dc61d80090836)) (q (w 0x18c01a82bd01de 0x38c20f9c1f311de 0xaf40f9841b81ea 0x15438141f3806a) (w 0x1b0c0f942bd80ba 0x7ce364811b8236 0x1f8c32e86c1036d 0x227447d874d12e6)))) (q (q (q (w 0x36fa0dbc8ef0aa2 0x16c62582bd12ae 0x3d471642bd8016 0x15440db86c1057a) (w 0xd403188fb11de 0x23ea07ac1f30236 0x3a0a0dbc11b0b86 0x26647ff84331756)) (q (w 0x15448a899d15ba 0x16640ca8199009e 0x313427481f10a8a 0x18c3a689730bea) (w 0x23ec07a803502de 0x15240f9889d0236 0x2ba20dbc1b70ac2 0x3d408d81b70012))) (q (q (w 0x245417e88be836f 0x404a15ec03d11f6 0x7c217ec2011f32 0x2ef445d41f18b32) (w 0x25cc62681f1119a 0xaf417e81c70e9a 0x131c1528d250556 0xcd4005805500b6)) (q (w 0x3d432e803502de 0x46c0db86c1050a 0x106c0e381f300c6 0x46c363803501ea) (w 0x77442a40358976 0x244a07acfa3110e 0x13747df411b806a 0x7762608eaa836f))))))) (q (q (q (q (q (q (w 0x3a8a0f8c7891691 0x74c42f41f3843e 0x338427f8a98857b 0x1c5c442fd800e) (w 0x338c33d834c8837 0x10ce02c849c885f 0x164225dc14319b1 0x285a2c4ca5f00b6)) (q (w 0x1ae22e0c9cd08da 0x8344c845c39346 0x11622fac8af120e 0x1a04524467b800a) (w 0x227a3f3c3a90d1f 0x180c5ee45f58bea 0x230e11d8d98913f 0x23961bf86030bce))) (q (q (w 0x462479c2571951 0x21ac451492d81da 0x252613c82e890d7 0xa601480250a89) (w 0x1f644abc1830b01 0x75c4664993926a 0x26760e4888c9333 0x16e24d1c1c91121)) (q (w 0x2c8a2dcc3eb07da 0x203414b49b38d2e 0x26fc5a1480d841a 0x184435e49bf8952) (w 0x289e04a889c9387 0x2272524ca9d07c9 0x129c47e4a4b985a 0xb541534a4f91ba)))) (q (q (q (w 0x27564ea81bc94c3 0x234a533c1eb1cf1 0x2e0c448497f92fe 0x2ab60bb8c0a953b) (w 0x231c4428e6d14f5 0x2e0c4444a7b9176 0x2be0fd80ae95d3 0x17aa2f4c2190bd1)) (q (w 0x123258cc4130446 0x8344574b499f56 0x4a43874b89920e 0x2eae04a848c974f) (w 0x239a5a7cb4f0695 0x360c1a84bad94fa 0x180c3158e3c9777 0x25f25e1cd651d62))) (q (q (w 0x21c48f4c019ef6 0x247e37d86f1122e 0x19f2602c7d10a69 0xb4c44e4b4f969e) (w 0x30b60178e1a9817 0x26cc1004c45893a 0x27664ec85369367 0x8aa624c9c30401)) (q (w 0x281c2c04c4d804e 0x38841524c658e7e 0x13645744c878546 0x236e46d88e911ba) (w 0x394a574ce7111dd 0x15fa644c1bd126a 0x1dfc4274cd18886 0x387c0a48201075e))))) (q (q (q (q (w 0x2d34705834b0692 0x2140e0484f99e2 0x342622689cc99b3 0x123220dc0250835) (w 0x1940d64a139426 0x156c2af87a89a4b 0x180c4618d389a4f 0x26244948be49187)) (q (w 0x39a41558cd29a5b 0x360435c4d3587ae 0x2c861128b209a83 0x5d40ed8929037d) (w 0x351604d849c83b7 0x38c26aecbd91b49 0x50c51543038606 0x172c23386449457))) (q (q (w 0x357e25687e51012 0x2592647c145191d 0x259635e86b90c1e 0x172a037c62d00dd) (w 0xba26b3c4a30b2e 0x33d430b40bd817a 0x360608f870e9adb 0x5226c1c3091c31)) (q (w 0x1e7a6c3c0050012 0xa426c7c50701c6 0x3543cf4d9b8466 0x8cc66d40d58a26) (w 0xa4c06d80490032 0x1dac0e081bf052a 0x2b5a289c31f12e6 0x1a645914cdb89ea)))) (q (q (q (w 0x2d0413d8ac09b3b 0x189e5f4862684f7 0xf5a5a0cd9b1d15 0x144e3cd83d90a26) (w 0x1af42188b27069d 0x5b26cdc56f0a8a 0x70a6d0c1ad1246 0x1af40e347478e8e)) (q (w 0x36a60048dd69b4b 0x363a21ec43d0075 0x28142464dab802e 0x3992502c4a70b9a) (w 0x249a6dac7410ef2 0x247c48e49278572 0x31b4466491d8dee 0x21540e6886e923f))) (q (q (w 0x2156521849e839b 0x1ee24d807b00c1 0x17aa437c3b91b05 0x136455a4d838442) (w 0x36fe37f88d09b6f 0x16126e5c7d118dd 0xb3c44e4dcd89b2 0x37663ec85849baf)) (q (w 0x126c064805300f1 0x376e227806080f3 0x1ae26f2c2f51181 0x19ec60b4deb8dbe) (w 0x19ee5228bd91a1a 0x305e136826506f9 0x2272190c32110d5 0x35a427c486b9aaa)))))) (q (q (q (q (q (w 0xf1c34c8f1a9ad3 0x37644c44def8c56 0x184462f4df58306 0x345c7414c5f8d7a) (w 0x1b144be89ef0d86 0xb2416d8dbf113a 0x312662f8c490cae 0x312262fc4d90b01)) (q (w 0x272c1be4c4998ee 0x37e626c85369bef 0x3126624876d14c9 0x19e633c8c891175) (w 0xbc681c0051a05 0x31244704e039842 0x1c5615b87149c27 0x386658f842d0bc9))) (q (q (w 0x14ca710cfaf1191 0x26322abc557024a 0x26363758b51147a 0x14da555c1cf1555) (w 0x33a45784e258fa2 0x38b60be870099d3 0x28c410b8d8b0151 0x70c24385369c7b)) (q (w 0xecc53344878b0a 0x393e2cc85c89c7f 0xb92729c6070cb1 0xa8a172c1fd03fe) (w 0x330a626c2a5189a 0x25bc24d849d089a 0x396e07c83109caf 0x1732730c4b50b95)))) (q (q (q (w 0x88c78e4e63894e 0x2dbe11b8b6e9cdb 0x24f2737c7bf12f9 0x195c32882ab0bda) (w 0x3ac46418bde8ca3 0x320e15a892e927b 0x61a630cc610939 0x20cc36e418781c2)) (q (w 0x39c67e982949067 0x260e6df89831199 0x37c28280470f3d 0x1f6c7c08c8d1656) (w 0x25f44f781bf0026 0x2acc211817516ba 0x153c3d44c8d92aa 0x208c5634e778a96))) (q (q (w 0x1bc47604ac78f22 0x3a1e1fd8aee9cf3 0x2102745c3991065 0x12cc3a74ea98d02) (w 0x292410044b3895e 0x7244164eab865e 0x3ace6df8af0905b 0x233250dc1c91435)) (q (w 0x3de429a499d933a 0xd6c45a4eb798de 0x1f344664ebb918a 0x2cac44248d591aa) (w 0x26744c14ebd911a 0x60c46049839176 0x2c243a6499d91fa 0x3afe17a8afe9613))))) (q (q (q (q (w 0x32ea148c2b70521 0x1dd47204ec1859e 0x10d42674ec38a6a 0x3b3621d8616886b) (w 0x3a2c36c85110d19 0x1a3638d88310732 0xd5c1ca8ecf037d 0x24bc4b9812f06a6)) (q (w 0x36fc3a68a3516a2 0xe4c3844ed1879a 0x3b5e0dd8ec506f6 0x2c0476eceaf1e21) (w 0x1c641768ed716ba 0x3b5e1e68dbf0e9a 0xd5c76fc08b0122 0xf5c1ec8ed1072a))) (q (q (w 0xf346df871b0f22 0x3bae0918f609da3 0x3b92778c2a91139 0x18342204ee5827a) (w 0x5a405a81668883 0x183604a848e816b 0x30d2067c1ed019d 0x11e24ecc13313b2)) (q (w 0x3f5c51a44799246 0x1af41218e929deb 0x3be67eb82e69d27 0x8047068cf10d8a) (w 0x2f8a749c3011d26 0x524362853d1832 0x33c470b8b7902be 0xc2c1008c0f1c1a)))) (q (q (q (w 0x941a283010612 0x71477a4b799d26 0x1f408e86c513f6 0x2de61858b79169a) (w 0x36fc401c07d1005 0x2f8e5bc80991a2e 0x185c1f6843b1f3d 0x303e180830b190a)) (q (w 0xc040598d530545 0x354e1c482a88167 0x14ca4f0cb4d13c1 0x36fc68948199032) (w 0x3ff470b83e49d27 0x39da77ac1c52066 0x21544704efb8e1e 0x1b2c09e8ef51d26))) (q (q (w 0x4745018dcf005a 0x3a4c6a9889c9d27 0x3a4e5018dcf068a 0x27d4150838107bd) (w 0x358c7eb80408703 0x23ac4a188609e1f 0x1bec43d88fd11e2 0x3c3c70b8041123a)) (q (w 0xc2c42786cb113a 0xe0409e8ef5028a 0xd145018dcf1d26 0x136447d484f8602) (w 0x250e15b88d0923b 0x232a501c3fb1bf1 0x95c059491f923e 0x2f642b981489bf3))))))))) (q (q (q (q (q (q (q (q (w 0x36fc5b38b5c9c2f 0x278408e813716cf 0xc2c18086c5127a 0x1b2c1a2884f1bf2) (w 0x1f46ed8d0e9d27 0xfbc78d8d17146a 0x1408e86b91c2e 0x2cf47144ddb9b7e)) (q (w 0x1ac6ed8b3d9e5a 0x22741c58d911d26 0x18444f0820104aa 0xc2c3628c85127a) (w 0x213c6fc83010612 0x1ac59e493d868a 0x3fbc02049e18772 0x37e66df897c9bb7))) (q (q (w 0x199a602c8ef180a 0x146c27f4e29923a 0xa841218c0e9d27 0xc2c6428be3142a) (w 0x95c49e83450602 0x22743628be3909e 0x199c26c89989e1f 0x3acc35c88150cfe)) (q (w 0x244436581ab02ba 0x5040c688ef00ca 0xf8477a81371a2e 0x213c18582eb038a) (w 0x3c465e2890e9deb 0x2aca12ac2550505 0x164c79686b90a92 0x1b1449e8fd71dea)))) (q (q (q (w 0x58c29181188507 0x2cf40d981b10d72 0x405a0b1c3010612 0x4740c6816300ca) (w 0x24f47eb8ef51e1e 0x2cf6362884f0506 0xf7c59e86cb16cd 0x321477a811d0486)) (q (w 0x2cf618586c50602 0xaac15b83df11a1 0x34fc4708f11121e 0x3c4664285ed0d96) (w 0x3c440c6806b02c5 0xc2c1418b3d0402 0x3c3c49e884f0602 0x1ae1c186c51dea))) (q (q (w 0x27ea0b1c3831de9 0x24f477c42838d8a 0xc041a28b790702 0x14f420c43818d8a) (w 0x36fc0b1880293f7 0x3edc2e548038702 0x26d40a08cf90942 0x2d9a59ecdbf1bf2)) (q (w 0x2fe4293816d03ce 0x2cf40a48be70d72 0x1b2c2878005023a 0x303c1218613048a) (w 0x58c427811d0612 0x22741808c851b7e 0x1b145f1830b0702 0x216a287c803127a))))) (q (q (q (q (w 0x14dc041886309b2 0x37e451a87d11dc2 0x38c77d46139b7e 0x1f4404785371abe) (w 0x28d45ae892f1ea6 0x23bc46a8df90e36 0xaac4f08d3f180a 0x18c470b82550d72)) (q (w 0x19c0308443089e 0xe2c6c883f30c26 0x1b2c2f582010712 0x200c287860b155e) (w 0xd1408e83090baa 0x24f4427803d000a 0x32146df816300d6 0x2f8c44e83010616))) (q (q (w 0x3b8a033c3810d8a 0x80471c834f1c6a 0x1ae03383010616 0x25f20b1c6f7104d) (w 0x3f0444c42559cb2 0x373c52f4309918e 0x8ec7738d8c8617 0xe2e6ed889c8703)) (q (w 0x143e6df89430c8d 0x2272309c5991ebd 0x10945d742c7858e 0x1a5c5a78c028c63) (w 0x28e42ba4803860a 0x14867588bdf0a42 0x209e36486c514f9 0x213e0af8e231475)))) (q (q (q (w 0x36945fc814b19cd 0x88414e82d1109e 0x227244cc1c70056 0x946f048d58442) (w 0x36243378ee2927b 0x337410b832b0402 0x71c1a7834b1baa 0x35dc053880a9287)) (q (w 0x47436385d31006 0xf7c1f281c51aa2 0xcbc16b40a7838e 0x29c81a8dd10dc2) (w 0x29e0e38d5107be 0x339c6d28d0d12d5 0x22645008c388dc3 0x1b84718884f1b4a))) (q (q (w 0xb5c197869d07c2 0x8846e88299053a 0xb440e3802b068a 0xb442746e18596) (w 0xf846a0893d1476 0xd2481a8d8d01e2 0x1b8616881c70dc2 0x185c2f58ce31c0d)) (q (w 0x35045f5815f0876 0x40d46c680f107c2 0x213e2ea81c70692 0x213c6e8869b13e9) (w 0x1b8616581c70dc2 0xd246e8869713e9 0xb2c16286e11746 0x71c4a188e1014e)))))) (q (q (q (q (q (w 0x127c235849c814f 0x1adc2f18a3a88d7 0x29c17346e18d72 0x355c1a440a79fde) (w 0x213e1828c031f7a 0x10249eca1107c1 0x311c24d49439f3a 0x28066b781c693c3)) (q (w 0x2c924a1c9431139 0x240a53ec2290eca 0xdec2c18ebd0746 0x392439f8785140e) (w 0x1bdc7e14b258d26 0x29c4a18087038e 0x255c32f8ba89287 0x281c4f6837b167b))) (q (q (w 0x26240c1873f0f0a 0x28424e4b4f8b32 0x57c4fd8dfb03de 0x87c1a5860f0d72) (w 0x6746ef832f0776 0x35441f2877f1422 0x29924fdca0105a6 0x5a25b3c6cd0d2a)) (q (w 0x16442938b6901de 0x1b1c707869f0dce 0x124c2b986b916ce 0x195c81482d90972) (w 0x202c13f80a1014a 0x27ec100865b04e6 0xf943bf8d111402 0x7ec6bb42d985a6)))) (q (q (q (w 0x238416982d903fa 0x1b14053c0a71286 0x30446508c0e85b3 0x3212249c3df13e6) (w 0xebc1008349047e 0x1b2450083b10706 0x1b9e16c8ef88763 0x1b2c717889911c1)) (q (w 0xf7c427869d0532 0x37441108201075e 0x11940358349042e 0x3f5c14186e71c1a) (w 0xb6605382d91402 0xd3a373c5e3164d 0x29a44cc34900ce 0x57c0b849438d92))) (q (q (w 0x2f7c7588c7f1812 0xf7c3bf8b590baa 0x250c5a68201075e 0x21c678806b0696) (w 0x5c616c80a70506 0x5c405386c51401 0x5c62a885c8814f 0x226216cc6110cb1)) (q (w 0x2f6462449438436 0x27ee10d8a7c93e7 0xf760f682dd07b9 0x12ea500c6f11a39) (w 0x1bcc5f244bb800e 0x2d6637e8e68969b 0x393a5b3c6fb1cc1 0x1bec7314b698de2))))) (q (q (q (q (w 0xd637b803496f3 0x230a5f1c6fb1abd 0x2d8c58648c38d8a 0x18d637d863496c7) (w 0x26fa5d8c56f1761 0x1bcc69649bf83aa 0x3e607c854297cb 0xec20edc1c903b5)) (q (w 0x7442bd43b1876a 0x15ee3788af2876b 0x277a4aec6ed12b9 0x1bf469a49df8dea) (w 0x2f9e2958eb695e7 0x2b5a602c6ff18cd 0x994313442f885e 0x1bf637e87148c4f))) (q (q (w 0x2932368c6f50da1 0x1be432846ff8dfe 0xf346df83d68ca3 0x1c563058b1c8df3) (w 0x253201ac6a30069 0x7fc5e146f58dea 0x281637d8a04929b 0x3aa207cc0f101f1)) (q (w 0x1bcc74546ed8dda 0x293637d903e8de7 0x38f258ec1411b35 0x1bdc26f42cb8596) (w 0xad449881be89bf 0x30cc5e349318106 0x24146c28d9e9787 0x15440b14c0f91c2)))) (q (q (q (w 0x30e649189cc9823 0x10340028675199d 0x19d66728ce319ee 0x318e4928c630935) (w 0x71e48986f7038d 0x2272092c12510e9 0x5bc73f4c679946 0x2a8a650c5850afe)) (q (w 0xe040e34aa38d26 0x85c44e438183fa 0x182c2e38ba49a23 0xc1460c4d1d838e) (w 0x34741c04d2d8bc2 0x10c621886e68703 0x2b2a373c5e11831 0x34b47744acb9b12))) (q (q (w 0x29c24081fd18ee 0x34760e3834f0692 0x3ba41008d8915b5 0x34b60e38ee70702) (w 0x36241108d1d0401 0x358c565838a9a3b 0xe0468e4acb9b7a 0x3fbc1738acb1a5a)) (q (w 0xc2c66a43818d8a 0x8847198cdd1132 0x3b3435b430b838e 0xb5c13e832b1a82) (w 0xd241c5830b0702 0xf7a565c1c71132 0x22646e789f51a42 0xe2c1858acb109e))))))) (q (q (q (q (q (q (w 0xd3c078800b038e 0x1ee457440f18692 0x50c41784a70fca 0x34fc1a5800b121e) (w 0x356c32d866f0d8e 0x27dc19781c51aee 0x1f414e83df07ca 0x87c10b80a70702)) (q (w 0xe2c18580f11ab2 0xb146e3466f838e 0x85c0e3884f0402 0x19bc1c5830b01e2) (w 0x34bc60788ee8cdf 0x2c71883c10902 0xf7c08e81c505a2 0x3b8c197834b07c2))) (q (q (w 0xe047f7866f1ab6 0x71c1858d59014e 0x3c61c580f1043e 0x12aa185c6731ab1) (w 0x35b46f144ab9cde 0xb5c0fe8a35023a 0x1b1c1c08fef038e 0x3fbc48284ab11de)) (q (w 0x2ba2255c0a7010a 0x19cc6ea466f9cde 0x29c240834b150e 0x213e0788005038e) (w 0x1cf43f28fb716cd 0x19bc427811d0382 0x22742408d2f0956 0x2141c08fef0082)))) (q (q (q (w 0x12ae42f890f014e 0x57c35e85ed1789 0xaac36581ef1a7e 0x85c10089f71c56) (w 0x95c48784651c1a 0x29c07883810716 0x71c25588990506 0xe041d8849288cb)) (q (w 0xb444fb43b1838e 0x71c44c83b1042e 0xcbc42643b188ca 0x2646ac82170927) (w 0x71c16883df01e2 0x94c1e544ab88ca 0x7ac2558a110542 0xb4404c83df07ca))) (q (q (w 0xec423280f10702 0x124a1c0cfef05ce 0x3564575829d0476 0x27d417343b1800a) (w 0xf841f283b1127a 0x3fbc0e38381038a 0x1b9c6a040f181e2 0x1e5c16289f51746)) (q (w 0xd241a7838b1aa2 0x3c40e380a70902 0xb1411082e6858b 0x20fa078cfef01e2) (w 0xa146108e6b0556 0x22641018e1f014e 0xd2c08e8283038a 0x3c40438cf100d6))))) (q (q (q (q (w 0x3804078406b838e 0x2272141c1c71132 0x4022035c28300d6 0xa0e0e380f10c72) (w 0x10614186f10081 0x5d4141c5a7137d 0x23dc42c888b0de2 0xfec3898e7a858b)) (q (w 0x223c378828285cf 0xa0e4868a3310ba 0xa0c17382c51171 0x7c26681ef1762) (w 0x17b410184a10176 0x3dfc03e82a30cae 0x196c405827304fe 0x21c053848103f6))) (q (q (w 0xb4c6a883e50efe 0x71c0358041113a 0x2804445401f81e2 0x1f940058e3111ee) (w 0x71404381c10e7a 0x10444e82d307ca 0x4746e7807d01e2 0x18da141c1c70696)) (q (w 0xa0c295857507de 0x7bc04c80bb0cae 0x183c35c854902be 0x6746ef832f0696) (w 0xf943bf80870796 0x1ac020889d05a6 0x26600f80f1038e 0x2c5c1dd82cb0401)))) (q (q (q (w 0x29c2408dcf0132 0x3c4020889d0efe 0x130c0644099803e 0x9746c3805117b2) (w 0x1ae40af843d03de 0x6741dd832f0696 0xa94518821f0402 0x1dfc00f8099054e)) (q (w 0x10444e82d307ca 0x7e0e380f100d6 0x6fa020c8151c51 0x22a2035c5810fb2) (w 0x6ca04cc8750246 0x13c0da407180e2 0x2312027c199032a 0xe2053c86d06d2))) (q (q (w 0x3c60b4816703da 0x254a0cac1e913c5 0x90c65d419d86be 0x3cdc44e41b5995a) (w 0x23740c188b6838f 0xa0e0c188be8487 0xb1645f8a1911a1 0x2a2165c2b716a1)) (q (w 0x1fba173c0070012 0xe0646e885703aa 0x23821c5c1d51d71 0x23321d8cfb7105e) (w 0x24bc4f788b5126a 0x3aec45043cb92fa 0x234c1ad8918887b 0x166c6464465915e)))))) (q (q (q (q (q (w 0x10b621684c88927 0x702255c35b1699 0xb0449744c38242 0x19be2cc88e88993) (w 0x21e2373c09511c5 0x13c0d7471383a2 0x6be33788dc809f 0x191a337c2b510b5)) (q (w 0x32cc7e847979e92 0x248c63e47d9a066 0x129c464484f8a3e 0x147c68548b991a6) (w 0x24f625388c08a3f 0x26fe0e28d791a2d 0x2b5216cc2cf05b1 0x12945e349e38266))) (q (q (w 0x1c224fbc5c90b9a 0x8d436e8c9704d6 0x3b2a508c3d707aa 0x28661bd83790092) (w 0x2a4a07fc42301fd 0x10ce2028a650866 0x28c6301884f17bd 0x136463781530a6d)) (q (w 0x22b4535891282a7 0x31c446b4a6b91a2 0x2a1e6df88d3119e 0xf62565c6c5117d) (w 0x1a4c5544ae98392 0x2aa663281bc8d27 0x2bae44483971191 0x1e1459dcb3b14dd)))) (q (q (q (w 0xd644664ba38e7e 0x3e2c4544bb190ea 0x303e6c9889c978b 0x36fc1ea8b5908c9) (w 0x330461a888298cb 0x7260e4889298e3 0x224263ec2b70c89 0x16462c4c8d9982)) (q (w 0x316638389cd093a 0xf542e580ff0b91 0x1cdc3c887e507ae 0x3fe1cb873f0e7a) (w 0x172c4a3854f0b41 0x37042cd83fc87af 0x1c221fecab312b2 0xd4c1ab8c990492))) (q (q (w 0x4b609682f28493 0xbce6b284751581 0x2562378c6f11081 0x109c06a47378aa2) (w 0x32b63df848e9083 0x34046b2823b06fd 0x916122843e99e3 0x78625481e112b1)) (q (w 0x3ff221fc01f11a1 0x4f41a74d0b803e 0x13640c185849a3b 0x144a696c4431a43) (w 0x22457a4d358106 0x355e15a8d3495eb 0x357e48c8b711c99 0xb4548ca91069d))))) (q (q (q (q (w 0x16dc03c4d638932 0x1b245904079952e 0x195c31684589643 0x2272316c005160e) (w 0x10dc2044d659d4a 0x185a204c00507d6 0x373c20486151286 0xbc2358e028813)) (q (w 0x10de44c8dcf043e 0x7c6df8d5710bd 0x7c6df874d03ae 0x18646c98615913a) (w 0x2c8420484371b2e 0x10263658005087e 0x10fc20480a50c29 0x219423488668813))) (q (q (w 0x345a21bc86310b6 0x17bc3684469803e 0x74c432885d10ce 0x1d343cd8b5107a6) (w 0xf4e38d88231012 0xdaa020c04115e1 0x1a041d3890102a6 0x1a9c6374153863e)) (q (w 0x1040a989211206 0xcd421b81d3125e 0x2bc440a897d0fa2 0x2444477801f1b7e) (w 0xd1c17586c507a6 0xba41f9802d045e 0x226412888550556 0x87c78e890f054e)))) (q (q (q (w 0x10fc00f8dbf014a 0x2c8436586c9000a 0x358c0128a9082a7 0xaf469a885e86d7) (w 0x10fc53f889d1b7e 0x7c6df81530e9a 0x94016885482a7 0x242a15ec6cb000a)) (q (w 0x25621e9c8ed189e 0x7c6df84690942 0x15446ab8864886f 0x11a43a6843f086e) (w 0x216221bc01f1b7e 0x36fc3a684371aae 0x10de234843f003e 0x10dc6f186c51909))) (q (q (w 0xaf615e84090d92 0x227415e8c3d160d 0x54c20486cb000a 0xb46a9835082a7) (w 0x54c052821f10aa 0x25620a9c6cb000a 0x36fc2508d0b1afa 0x144469142bd803e)) (q (w 0x2d44357891704ce 0xda43588b531ac2 0x1c6c411874d0f36 0xd464ac8ab308c2) (w 0xed647a83b51201 0x7c6df843f06a2 0x12c44e243518d96 0x165479d8d3d180a)))))))) (q (q (q (q (q (q (q (w 0xd4443a887f10f6 0x10fc4ac8ab308c2 0x7c6df871b1012 0xd466be8d0b0d96) (w 0x241c43b83691809 0x342c6be83511216 0xd46364889d087e 0xfdc2308595134d)) (q (w 0x35f463789591566 0x21f46fc87d11a16 0x120443a887310ee 0x54c058801f1b7e) (w 0x155a204c6390d96 0x1f2c563443789b2 0xc942fb4437886e 0x11542cb859504ce))) (q (q (w 0x2acc41a8b5112a6 0x10de1b484371212 0x99c15886851355 0x1154288842508c2) (w 0x393441a8b5112a6 0x23ba234c8ff1566 0x342c6be8469086e 0xda4365801f1b7e)) (q (w 0x10241da843f0812 0x7c6df82bd06a2 0xd4636486cb113a 0xc0403c85b71d4d) (w 0x29d4019813d068e 0x27c260849d005e 0x11aa019c35102a6 0xdac0028459185a)))) (q (q (q (w 0x1e60a9809f0d96 0x277c4b6831f141d 0x357c15b8f3b12f2 0x37e44da833507a6) (w 0x7c6df874d0f36 0x3cec1368c7c868f 0x12840eb8d5f068e 0xcc38d880900f2)) (q (w 0x7c6df835102a2 0xaf2019c89d087e 0x29040a980330062 0xc60a9809f0066) (w 0x87c79c8f371d29 0xc60a9809f0062 0xce04f896f0939 0x1e677186991ab1))) (q (q (w 0x1e426085b70c59 0x30b470f83010066 0x1b2c70e88991622 0xce018894302a6) (w 0xca03cc6c90ba9 0x87c44c40339642 0x3a8c018c0310066 0x2452019c005043e)) (q (w 0x355c3a64153977a 0x1ae429383f0857b 0x11ac2b981691c4e 0x9c019813d14fa) (w 0x84017821b044a 0x3abc55540219a3a 0x230409ecc9d1932 0x27bc3cd82b710f6))))) (q (q (q (q (w 0x36fc6fc874d16a2 0x86e44e800d003e 0x243c0a9c2b702a5 0x31121a3c8bf0603) (w 0x261c2508853013e 0x230443689bd12b2 0x37e44da80211b7e 0x144a1a8c031003e)) (q (w 0x2f8c3d48b5d15ea 0x1d342a5854f11d6 0x1284622436b8e36 0xed600f8dbf12b2) (w 0xdac5f18b451ced 0xed21b5c71b11d6 0x36fc1e7836b1b9e 0x23bc21f800d003e))) (q (q (w 0xdae0108033113a 0x3cec497813d10f5 0x86c1b5874d0f36 0x23bc21f800d06a2) (w 0x22746fc89ef0042 0xc400f8dbf0066 0x86e3018c54827b 0xd4662986c70ba9)) (q (w 0x145ab842f05f9 0x27c24f436b844a 0xfbc22c8a45099e 0x104400280210aea) (w 0xd441b58c550c12 0x19c435c421b8436 0x86c62982250692 0x7ca10dcc530baa)))) (q (q (q (w 0x9452d41f3800a 0xd444fd834e86a3 0x29ea1a8c0330436 0x6b41758d3f164a) (w 0x200c7c48119069a 0x315c2e986c10d92 0x11342388d0b113a 0x29401381f50886)) (q (w 0x15ac2688a9b00fa 0x33145838bd90ade 0x51454c8ce1157a 0x7c0038351191e) (w 0x2f6464740278436 0x320a08cc0270972 0x154c811884b0732 0x152470988ef137a))) (q (q (w 0x130400f8dbf0902 0x8444e8d0b12b2 0x464018843f0066 0x7c6df80270942) (w 0xd3c185834a804f 0x9c10d81451532 0x4660a28abc8067 0xc461681450299)) (q (w 0xcc09e421b800e 0x323a013c0270436 0x9c68580210ade 0x9e15b86348043) (w 0x23ca019cfc71b7d 0x362a09ec0050146 0x97441f80051972 0xb4c6cc8c4d04e6)))))) (q (q (q (q (q (w 0x1d942a2421b8efe 0x94416482a28617 0x7c09b42a3843e 0x1a46158060869b) (w 0x1a604d8add089e 0x2ef44aa863d0de5 0xdae0fe8a9486a3 0xed615b898d1c99)) (q (w 0x20d455986a716b5 0x33dc1118e9087a7 0xd9c35486408813 0xb04468442f86c6) (w 0x193c630443790be 0x11a62068c1519c6 0x339418c802b1579 0x11ac1f8431999c6))) (q (q (w 0x159c2748b0a88e3 0x103423844cf87da 0x149e59f84e908e3 0x175460c8e1b1a51) (w 0x9cc78b8c868aaf 0x179424a842c8aeb 0x313405d86c90baa 0x7ec1288b7b1946)) (q (w 0x194c32c883f08ea 0x2e04646442d803e 0x7a46ff874d12e6 0x18446b7842d038a) (w 0x1b3c1f2842d1bfe 0x103414f88548b6f 0xecc3bf45d599c6 0x20ca0f7c5b703de)))) (q (q (q (w 0x35bc05d86570c3a 0xe4465e86111b26 0x7bc71f8d3f0efe 0x15e4367842d07ca) (w 0x291c11f8d8a83df 0x9ce643827304ba 0x195c25081df1121 0x196c405827f00fa)) (q (w 0x10b6367877f1ade 0x1b3c69f8d6f12a9 0x47407845b78af2 0x2da4644886d0a92) (w 0x7c4508885155a 0x91c5fe82a481e3 0x26d4078818306fa 0x20ec41c89730e32))) (q (q (w 0x195c728861d0dba 0xe442db84a11be6 0x18146b783e5038a 0x8041dd8d3f065a) (w 0x3ecc1398117085a 0x1b3c3bf801f03de 0x19f448840f18af2 0x9740028c3084e7)) (q (w 0x36643018575189a 0x1b3c3bf8fb301e2 0x172a078c1ef003e 0x207c346442d8fda) (w 0x20475745759866 0x2cba2dbc1c1037a 0x17be31d863d1d42 0x28022fbcc9d1d9d))))) (q (q (q (q (w 0x226418946118aa2 0x1ae411480f90656 0x1ea230acbdf1622 0x2acc4ac8595094a) (w 0x25f44da8d671a4e 0x2d7406f85848c5b 0x18d64be87db02fa 0x20fa0f7c2d303dd)) (q (w 0x272c7e046418532 0x9ac3a4465b9452 0x136c095848684d7 0x129c297848c890f) (w 0x17c42a44db949a 0x36046934671893e 0x1a363018eb48cfb 0x2dba354c1e91af1))) (q (q (w 0xc944d546c1884a 0x1ab413384230ab2 0x210c49d83d508aa 0xd2368c71b0f22) (w 0x127210fc21f0442 0x25023b2c2a71b76 0x1d9432c47ed88de 0x180c24a85e48ecb)) (q (w 0x12cc2e6481f9582 0x1e644fe89b50b3e 0x2c02259cbe90732 0x36fc5ae883506e6) (w 0xc146aa4373879a 0xf22419ce331aa2 0x3ecc1ef43c99e2e 0xfb4219483985a6)))) (q (q (q (w 0x20ee2068c588867 0x2ca242cc2eb1c65 0x284c66c48638732 0xf142dc4873810a) (w 0x152435e8d74878b 0x16542cb874e8b73 0x33b4143837890fb 0x1b1c488487f85ea)) (q (w 0x1bde37b85cc8d8f 0xca475c6c311f5 0x65c39540338df6 0x1b2636489108df7) (w 0x6f2339c6730a85 0xbb41bc48ed9746 0x23ce7a285e685db 0xe6e1cd82f106f5))) (q (q (w 0x179424e864f12c1 0x6ac03b8cb491eb 0x7fc0c483b70212 0x1dc1f280f480ef) (w 0x72449748ff838a 0xcc46088d312fe 0x2ad44188b649213 0x245e019871b15fa)) (q (w 0x1d124a1c27b1365 0x22723a2c033012a 0xcc4b6498785b2 0x269e0198d1292db) (w 0x212a4bec03312f9 0x243a0e7c1d3039e 0xe641bd49ab9bce 0x5f424349b38306))))))) (q (q (q (w 0xbd41a98a18890f 0x16c466449bd846a 0xa3458449c588a6 0xa360198ebf05ea) (w 0x24424e5cbf10d79 0x197418944f389e6 0xc1618289108627 0x1a7a34bc6971221)) (q (w 0x19dc488469f8cba 0x19ae33589108cef 0xc421ecc03307b1 0x197427f43118cba) (w 0x173601985cc89ff 0x1aba2e4c0330b91 0xcc35846af8066 0x1aae01986aa8d63))) (w 0x2442356c0330d59 0x13b448844e989d2 0x13c6278891089db 0x27cc65d09f1)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,218254266155014),(15,1581239),(16,136903090692231),(17,109412682498185),(19,34155991723241357808361504),(20,118761685377159),(24,963884132261617799),(25,129),(26,126456119214201),(27,62871558931738411075223692),(31,68723436568605),(32,8043356940669060571186),(39,544759510679549847462585991314),(49,9150666050926625734784),(51,1121499123834839191),(52,936862535705043083),(53,3394610782210772647950),(55,72845898136035275971076235),(56,66497856833785376934101137),(59,56523960509000858683441290),(60,1859771),(61,40047192331988312521137636160897663115),(67,139104932995265),(76,981884784526180375),(83,9150422813657874776121),(85,113261375783055),(86,117659959230615),(87,1135039612752101545),(89,72844680538322124993282214),(90,7969682573058819367055),(91,1080969473349263407),(94,72543260780689007853240461),(101,3894658449575589667846926940340358),(103,62871263855890825760309384),(105,4612095889977903415318),(106,28110329535413350150782982),(108,7160007530547748276417744959963165),(114,916177787583101432530488442964),(116,8117414157133615882380),(120,8892199935024854704219),(122,105563586428961),(124,118761685672083),(127,710616271570529621901765222426),(139,1135039612752240809),(140,968387731620216967),(141,1117019163707097216),(146,981868287690989591),(150,11437373171306787553299),(155,12886179873),(158,8486434621845811880075),(159,118207768879242),(165,9187568539678377894089),(166,968382784086392978),(169,9297667955645594591264),(170,562998336295469085),(177,4464634533977927385120),(181,534855082932946762949941444752),(184,12987084355170455969824),(185,1841985993033531402),(194,56825306493165181198278796),(195,85232590958001442349342730),(202,869290946961055897),(203,3383607),(206,4722911482202137485337),(207,9150404801458388541468),(208,1117012018358452376),(211,86446239720610822038487062),(215,1135026966689980494),(218,1040455770481967273),(219,34759827421229969580310534),(227,842268247806033966),(228,1080949679992610849),(230,864774701003046945),(231,83572547919905),(237,38688024570136484072529934),(238,1085487920612253835),(239,576510785451433998),(240,576509136116850705),(247,8892199941072168656987),(248,15791237168294584082458),(249,932347389729431687),(251,911232676960712175905661231149),(252,222104838832168),(259,31131758528153741401669642),(263,8855432564711244300430),(269,623997044324469246772938981551),(270,1040455771018895529),(271,100617059360889),(275,8523413684433464967302),(289,981897980947316763),(290,128102769434758),(292,960732746783178471124440047654),(293,2176963526717933445159),(298,576510784042172430),(308,562998336295403549),(309,4132561606655254863912),(311,16644751449),(312,98967926169768),(313,1099002567986659442),(315,9187518998982964994201),(317,1121528813870252205),(318,1089973376687399081),(321,12482994203),(326,34758794277445106273533967),(328,11142342363015744405542),(337,8892172917275381571719),(350,576496489585704977),(353,33851841631294956146851856),(354,1135012671697158205),(355,97318390079534),(357,4722875425365424463904),(363,623997044361407791257596911796),(364,1121528812326477993),(370,1080969475833340078),(371,113259563843727),(374,6368825186185023938097789209231366),(377,1121528813870227632),(382,8929206034605582499975),(384,9298239912798270644256),(385,118209782390931),(386,100617462112370),(388,86447494099214436525146126),(389,69521204589650608743833750),(391,7121280982050149761170),(392,819754100241612915),(393,837768498751094899),(396,69823804979453883109982376),(400,1116998272919207993),(419,9298239979319126777888),(422,12282200097),(424,38690238422643900768804896),(437,1080969475833340048),(441,2398342472750273396758),(447,75264524642109965081100456),(448,8043708236833829290062),(453,70374918840337),(461,11585073224685896048666),(466,1842040971433844776),(470,37478951172067865624117276),(472,12987642854858214481952),(474,38690090848684714022527008),(478,118210050842771),(480,100617461899411),(482,8154442775811992232093),(483,9335151509361906786461),(484,623997044324473749823011897524),(485,539799892430532591217231003670),(489,316950433453446754571456577568),(491,1010265462251754731707113406493),(492,1441187618644951072),(493,193521630511121),(494,869298093518168209),(497,1085484072322023622),(500,216059672625224),(506,1010260021163242775189194899466),(510,65894057930196373654405152),(512,12027736552154121953286),(516,9150666051479267565703),(525,1089990971020664967),(534,38689795660253736099774496),(535,517290344743233387603466977292448157933625),(536,131957033328807),(537,1085485721589457035),(538,1080983221607956624),(539,105562780868657),(540,128103306305670),(542,9150449853955188408377),(543,1499200),(544,69823436013043914066174088),(547,27506161805062804009533446),(554,576527279736946744),(562,9150666030035837517881),(564,72846304045475188767637681),(565,113813212414094),(568,8523364152535823220878),(572,132505983983792),(573,7969961829223346929810),(579,104584702257691367991533587),(584,66499000698579723998519450),(585,576510784042172445),(597,96718677800160054364004384),(601,7869891876649083964522456859017233),(605,8486488680436113793171),(606,1121528814205788361),(609,1288047087291842567),(611,1085468127255666827),(612,4722875425365692776465),(613,131955422773392),(614,117112015798416),(615,9187573049875075080398),(617,599232500292500697545736077446),(621,100949475293838794884833294),(623,544998782937718813),(625,599232500034115663481835536518),(628,118211795902578),(630,120410819158130),(632,117112149532786),(633,120410953375858),(636,981902380739747955),(639,981901281160478835),(644,7504798598752878630140239046606888),(646,36272091640011414164799540),(647,13577668391508072071215),(649,130870942632526845019684878),(655,16711917781),(656,9187564043225508741272),(658,86446239810705904330080278),(659,73450766910246507081433230),(683,8929264580850915664038),(690,36271058496239748084465688),(697,136903761952921),(698,21270183530899178409064774434367635505),(701,68725382578205),(708,4462672394016633341968360865579150),(720,224306613780509),(722,1747463181846544456),(725,139103053766856),(727,968387732693991562),(728,121510733349021),(730,139103053611165),(731,14352854951277199802385),(732,127553550098519),(734,138553297944732),(735,1585329197147226129),(736,8523391177432659263695),(737,623997044361407791259945992392),(739,139104933011688),(740,193520221224992),(742,193519952724000),(744,13209463093723271061542),(746,571996610502402717420214378634),(751,891425031574052344718489354278),(752,119310837670039),(756,1121523314097250473),(759,2535600817008984088925786398326816),(760,37783101318067910724976692),(762,6288141257870824840332470433357874),(763,53171716140775940716398939242125008902),(764,37783396483989687744757812),(765,103916399558813),(768,74962330121229603585056975),(774,1504245711217672239),(776,12987070844371237863453),(777,4722929482856684544032),(778,5050919227134030653211703925604486),(781,9150666051479267508390),(784,37783101318056363772248104),(787,7383589410300383460056998363881504),(790,15053119674932378468377),(792,36271648864106050285371436),(794,576510785048805395),(800,76171219011296498371879079),(806,15906513073),(808,596758433233301089616807788576),(813,4611951758295341178894),(817,100957481194278136622710854),(821,16443531378),(822,1135026965348057115),(823,8043428983966091583535),(824,981898531509198990),(825,9039877491847176020118),(826,69823804979456633566838958),(827,15235178610),(828,10552519497145680920598),(829,75264118755188602257924300),(830,3283862732437419278342),(838,9298280541963484004523),(839,309521584070553915114385768480),(840,162181455118376),(841,119859250954267),(843,136905640812658),(847,1135041810500321395),(852,869290946692620441),(853,1693419988130267224),(854,1693419988130267192),(855,1693419988130136120),(856,1693419987324829752),(864,33853797224876791600390188),(867,1794162),(868,1532018),(872,21270102361636707541986367970941927456),(880,616567892894593469984590135438),(883,1080977167783157775),(885,3473536),(886,563016481593196636),(887,66497856761726133561598091),(888,68727262249052),(889,563009333223759931),(890,544997684231733304),(891,1585333595194130464),(892,1441187618913386528),(893,2547993),(894,34155991687204313848209440),(895,4612231004564197179424),(896,213856219643910),(897,8486466158039661658246),(898,216055242899462),(899,972895730972352647),(900,213308745809960),(901,34456525915544702910005266),(902,222652312666118),(903,224851335921670),(904,224853617901608),(905,1245217),(906,1121523315976364201),(907,539798077934638229733209538574),(908,3547451),(909,3383424),(910,599232499111764944048062873743),(911,76473708761179823164465352),(915,1135012669683376192),(916,25993897478173524536410118),(918,3449113),(919,3514649),(920,3547417),(921,981886983817895994),(922,3350811),(923,576527278596030496),(924,34155253821948813988233265),(925,11437801047356919398438),(926,3383583),(930,43433863675930),(931,70370489188366),(932,4132561606655254822952),(933,36270136028414079079350296),(934,3539072),(935,213310893555784),(936,1000367381845531651190460612648),(937,65894168840374084862853258),(938,3186983),(941,3186987),(944,3350827),(945,3383599),(946,72845455409661261185933454),(947,869291496381325465),(948,91284451130204739908780043),(949,3547439),(950,139104932790485),(951,3186995),(952,139104933011672),(953,34456525915544701768908806),(954,2810167),(955,34758831188952051053969430),(956,3449143),(958,3547447),(959,132504104698031),(961,3383611),(962,3416379),(965,1693419988129865753),(966,1121523864994111639),(967,11806479192865622130736),(970,3088705),(971,13577731450149796642864),(973,3547457),(974,3187015),(975,3099395317538511470598),(976,218258695880776),(977,3318087),(978,220457719136328),(979,222656742391880),(980,224306009833544),(981,3318091),(983,3318099),(985,3187019),(986,64685206127272410331078795),(988,3383631),(989,562985691509047338),(990,3481935),(991,3514703),(994,3187027),(995,576509136116858897),(996,186368428949510),(997,3383639),(998,34760011924705551143452694),(999,316947410068982056475947171862),(1000,3514711),(1002,9187564032779745624237),(1003,3383643),(1004,106115019964449),(1005,3514715),(1007,37480131907821365445066780),(1009,68725584363552),(1011,309521584070553915114117136413),(1014,1067472423128490137),(1015,68725584298016),(1017,1022601344229814078840305811543),(1018,106114617442449),(1020,3449191),(1021,3481959),(1025,9187573047676252905653),(1029,103915594293390),(1030,4722830383870988599310),(1031,3209985700644520198170),(1033,3383667),(1034,3416435),(1035,3449203),(1036,35063091916325800731099158),(1038,981890282352779328),(1039,75264524642109966758838415),(1040,38688983926947801589170246),(1042,37783396497499936803749944),(1043,927844335696650318),(1044,76171477306276165937881288),(1046,11806492703664504242205),(1047,1585329197416046624),(1049,1094507216105824431),(1050,576496490458316832),(1052,1135039612819349679),(1053,1040450275608494287),(1054,72543149938081232161833048),(1055,1135039612819210412),(1056,230281330858954635311359008774),(1057,3440768),(1058,8486488679886492393677),(1059,38689869442725882091987023),(1060,10552240221737351307296),(1062,7121253956603356496011),(1063,1085495068377948360),(1066,981898531508961418),(1068,127005875363891),(1073,940909693458729988909940875323),(1077,132503232192558),(1079,6899906537418346700947),(1081,827030392408698227366784401425),(1086,213311497658440),(1087,6369444173129812637842476311650351),(1098,1135043460169924701),(1100,136901748514982),(1101,1504264403250921542),(1103,75264524642109967430238414),(1107,117659959230487),(1116,1080977173152145472),(1121,1121528813870080169),(1130,127005875298350),(1133,856730677555863171585989828686),(1138,76171514199764864320585902),(1141,2072666),(1142,477898052143236709364678213654),(1145,8560329705972183736494),(1146,614088083290492036487918715022),(1151,56523960581052954961854497),(1156,8855301948774091194416),(1163,37783175028475312430604314),(1166,119854485659731),(1167,846816881224440323224990384150),(1169,14832836817),(1170,113813011112078),(1171,1360149213027319825),(1172,2629919),(1173,1117019161626460249),(1174,954879131560116373),(1175,576496490458251296),(1176,38688024574639534145486865),(1177,1117024659184681049),(1178,1288079525166710806),(1179,86447346669393527330840598),(1180,932357836364963985),(1181,3449209),(1182,1080966170586767418),(1183,72846304009446391815987376),(1184,119311441690777),(1185,75264598474125007254061224),(1186,4464634531778367258656),(1187,193519952724033),(1188,8855301943827094438029),(1189,2892063),(1190,9187568552323835101357),(1191,3088695),(1192,576509136654090295),(1193,576527280542253112),(1194,70374918848544),(1195,1558296054712647739),(1196,70374650413088),(1197,2892091),(1198,37783396492987540009615392),(1199,544999334170386520),(1200,1117024664621293736),(1201,9150666051479267770566),(1202,1121528812863643852),(1203,111610229284998),(1204,1040449725315334286),(1205,977397681265098894),(1206,62129386946608),(1207,116562259992721),(1208,954876934080757899),(1209,3547423),(1210,4575283473772280610860),(1211,11142297321521979711530),(1212,11806425149669892284448),(1213,1080983767806247005),(1214,428),(1215,8855301932278463569979),(1216,114363101986887),(1217,96722109214379864847237176),(1218,6752084824719307833370),(1219,1121528812326428718),(1220,1288079525166710798),(1221,15717659162145441464860687),(1222,316949224232465717916732882976),(1223,124523824041323385426673696),(1224,11437526296992653131814),(1225,3394610782212584636438),(1226,936862535705477259),(1227,1085481323408703627),(1228,119859653066785),(1229,74962256293718162583183510),(1230,1080983769819512859),(1231,157233853964302),(1232,2629947),(1233,10469515297),(1234,1918668573440794230794),(1235,43433863675926),(1236,1044962122311065775),(1237,136355549855849),(1238,136904768675993),(1239,4722659249833927426065),(1240,842267148361449518),(1241,11585118278275161350194),(1242,3514721),(1243,2892097),(1244,3394561233270834855965),(1245,132504104542368),(1246,6368961361402918594352950725189678),(1247,96218610008097),(1248,616566985867709920896671506464),(1249,136905372663977),(1250,8080619774019407945867),(1251,102814874558598),(1252,38689020838453646253965344),(1253,13208990271837422796838),(1254,1040449725382910154),(1255,1040450275608486038),(1256,3099404326940615180298),(1257,3481903),(1258,2066283055127843782678),(1259,3449175),(1260,3210102802481504583694),(1261,3247018808627060539418),(1262,2547999),(1264,9298244508217119465614),(1265,10551929455768729026589),(1266,837765747488931879),(1267,1040432131183337622),(1268,1117010367546597430),(1269,2892119),(1270,3416445),(1271,3514655),(1272,136905573982361),(1273,76473745654659724246352064),(1274,106114953126063),(1275,123323420685049545030754336),(1276,56826413423925238221193362),(1278,3394597262067920928800),(1279,986407080079843475),(1281,103367400792108542871592982),(1282,4169360520860974448654),(1283,3416411),(1284,34760011924706101771681818),(1285,1414163272303001629),(1286,108203104070562660382826534),(1288,7870515857365493512154195773849632),(1290,1040432130981970062),(1291,8523377664984039940300),(1293,68723839205405),(1294,27506161805062804009533455),(1295,864793938631483456),(1296,138548934615101),(1297,13208413754460270542886),(1298,842269899086766219),(1299,11677589519),(1301,972895731307700371),(1302,118211795427475),(1303,72846267097939996992471174),(1304,1121528813870358728),(1305,1035930179346415643),(1306,70370891841550),(1307,1572897),(1308,132505715417264),(1309,8855414550312466382990),(1310,3481969),(1311,131955691233424),(1313,8043712772873949134986),(1314,981899081869263046),(1315,76171477306276163790143656),(1316,1121515067424448672),(1317,968374537145081902),(1318,62128313196576),(1319,1080983771161509969),(1320,1918659564040838266886),(1321,113643749955256794804297784),(1322,13208332681418425950255),(1323,105561236906039),(1324,136352327213111),(1326,13651153631026661179442),(1327,837765749099577482),(1328,1085463728604979342),(1329,9298244486775166017692),(1330,132505379938511),(1331,869298093920854161),(1332,1711436585663037469),(1333,96723216019022086517686304),(1334,96218677321870),(1335,11585073225236054728730),(1336,96768432914478),(1337,1103514963975757970),(1338,1085481323139809415),(1339,1103514961828012178),(1340,927847080649941007),(1344,1080943079768596527),(1345,12282150963),(1346,1040432130646196270),(1347,911198831170329078187952701488),(1348,599232499111764944048062873734),(1349,1040449725315760270),(1350,118211594215559),(1351,121510599155912),(1353,1085485721589465289),(1355,9150670557827942711496),(1357,121510196502728),(1358,1558331241366511698),(1359,83022926962826),(1360,106114483200145),(1361,981886983817371675),(1362,932353984919879819),(1363,132504104468526),(1364,3394610782210772647958),(1367,1089998117846769830),(1368,563016481593032760),(1369,70374918914080),(1370,576511335945879578),(1371,68725584314442),(1372,127007620407462),(1373,2066283061724913516558),(1375,138554371711148),(1376,1121528813870252208),(1377,38688873246482259215908886),(1378,106115489833113),(1380,9298280541963484373200),(1381,2072634),(1382,8523206506205483950226),(1383,4722762843619466625046),(1384,4722762843619466625038),(1385,1135039612819472588),(1386,1288061931168702486),(1387,1040449725517127830),(1388,1558314196654440474),(1389,73148498426729119549341864),(1391,38689020838453646253621274),(1392,2878034390303264292870),(1393,1657386792527921231),(1394,1085494518957400233),(1395,1585333594590093344),(1396,11806492703664302850077),(1397,7600923335263932358715),(1398,139101174235293),(1399,576509136654090262),(1400,3408000),(1401,96722588789153246367678496),(1403,106115422724249),(1404,139101174210713),(1405,3210093795282921119769),(1406,576493741612089370),(1407,576493191252230170),(1408,576491542320398358),(1409,118761685926023),(1410,50583440990233),(1411,114363102478471),(1413,8486475169637500305608),(1414,8486466158589753508040),(1415,13577312604387052888111),(1417,1288077325875019802),(1418,37481017459623294560436276),(1419,132504104444049),(1420,1040455773166362759),(1421,136904701575337),(1422,9187559539076192723097),(1423,8560329705974331457736),(1425,1121530463808970968),(1427,1080992019110232231),(1429,1558296054712582203),(1430,7464233779847732961745848897241160),(1432,1085497266327126161),(1433,136905573965977),(1434,1396163716999209010),(1435,73752592536779443454320793),(1436,224855966539786),(1437,94907798075657602397036570),(1438,7708172341677995272725498113253427),(1439,1040450275608510671),(1440,6125540257300004097690147737665578),(1441,1288072926284955665),(1442,224854087524358),(1443,96718234826095207838384153),(1444,1504334222239252494),(1445,15090724729618744590346),(1446,11806479192865622130720),(1447,37783175023954670305673230),(1448,576496490189815840),(1450,4362567736),(1452,11806425149670160719904),(1453,68727262109756),(1454,70370891874326),(1455,856689267197407851383156326406),(1456,69519950035413761118060678),(1457,8486466158589753491595),(1459,1585329197415661585),(1460,1585335794418778144),(1461,4132561611054912176172),(1462,7707632599820903830486333428211784),(1463,33853797224871843798065196),(1464,1117024663345430617),(1465,710650428004830577800832614425),(1466,869298643475431581),(1467,106113409425553),(1468,1585329197147611168),(1470,30830486416546749686562822),(1471,75264524642109967228846280),(1473,1558314196654506013),(1474,544757697290793403921059741836),(1475,1117010367815032890),(1476,8855473083357954695207),(1477,14462706768234112671750),(1478,7627077366491404415415201427030088),(1479,11806492703664571342873),(1480,8929206035155875692742),(1481,1085494518957662409),(1482,1121523315976626377),(1483,1085495067505336465),(1484,972895730301067417),(1485,1504253408134668358),(1486,1135039612752363721),(1487,846853145309220565352855535686),(1488,130305953980587),(1490,1089998115900416169),(1491,1842002485707882502),(1492,1711436585662898236),(1493,1504246261309030447),(1494,9298276038911934242894),(1495,36271648864101102483046444),(1496,8043645190834743615543),(1497,127008761258150),(1498,1040450275608289415),(1499,1089975025887764626),(1500,4722780858017976107030),(1501,7932924208295196278922),(1502,562985691509030944),(1503,225331384385924658206475477010),(1504,12618036865563303231567),(1505,37783101245992172194791473),(1506,981886985562406939),(1507,224308761436232),(1508,8929264583050610270409),(1509,118761684885527),(1510,544971292731113504),(1511,1697298636805591089158),(1512,13651113095329265180691),(1513,8560329705972183711912),(1514,1540294300318351379),(1515,132505379938449),(1516,136903762043084),(1517,1121523315976560841),(1518,8560329705974532849870),(1519,136905372786904),(1520,136905372664009),(1521,1855545174051389472),(1522,37782289463144991978422286),(1523,103371201177185291808202822),(1524,11806479192865622065184),(1525,139104932921525),(1526,3320756248072293531654),(1527,111229698818183583326920775),(1528,1612416766616059942),(1529,108208048433055081739894822),(1530,118207567044679),(1531,139104932921533),(1532,623997044361407791259610415304),(1533,139100905865373),(1535,132502963167313),(1536,576510782230208526),(1537,136905506881717),(1538,4464621020978478514208),(1539,8892393620597372199057),(1540,1135039612752437449),(1541,132504104607790),(1542,14020088512500852293692),(1543,128104447197230),(1544,4464634533977860276256),(1545,1080992019110232241),(1546,1044962122311327951),(1547,1414190210337841178),(1549,25390246441294180282368039),(1550,932325396946477190),(1551,113809252556943),(1552,9187564044322335940742),(1553,1139547611365736648),(1554,136904768684149),(1555,846849518089030855946956030024),(1556,96718677547955175890878481),(1557,114363102224523),(1558,13356163207),(1559,179775788908616),(1561,1842034374364004401),(1562,1288077325875019790),(1563,139101174210705),(1564,8523391176882903441610),(1565,115458788237401),(1567,9187564043225576104141),(1568,9298280541962209190092),(1569,10551947485560669921312),(1571,1135039612819472587),(1572,9335174030109896728768),(1573,1085463728873414795),(1574,8486322025807343861928),(1576,9187564043226314367183),(1577,1040455772629557383),(1579,1089990971155439762),(1581,1040449725315375251),(1582,38688983931451399874019357),(1583,12765664863547799822362),(1585,1067469673812541582),(1586,6490985163970653630572395663581216),(1587,1085462629361762350),(1588,133605092679827),(1589,138546586230899),(1590,12618090910408166268950),(1591,12618090910408166268998),(1592,86444911419900391755874318),(1593,119861331747017),(1594,139101174300832),(1595,139104932790453),(1596,2066283061724913541134),(1597,576493741612023834),(1598,111225898279994890608189487),(1599,1121528813870399686),(1600,8117553800061904306330),(1602,1135044011537268916),(1603,8597218666330316988586),(1605,111611974123661),(1607,972895730905047175),(1608,2140056523923073073162),(1609,1135007172125237302),(1610,11806479223652350337056),(1611,114859759342597481028821024),(1612,1747432393037717551),(1613,222657211752454),(1614,96718788228419618550841369),(1615,1819489987075645487),(1616,856711332602670283501880361034),(1617,1085463729074946190),(1618,932356186829086859),(1619,981904030141407378),(1620,8486322025257252274310),(1621,2878034390303264333830),(1622,1932087675817869326),(1623,106114214731921),(1624,106115557032093),(1625,106115020071065),(1627,3506241),(1628,1049465169229701254),(1629,1040428282691272873),(1630,106115557187752),(1631,544755278406032920444406988938),(1632,1288079523354746894),(1633,1040448076048335047),(1634,968388282986668167),(1635,15975704609030874193934),(1637,113811198722191),(1638,1085481323207401670),(1639,972895730300936330),(1640,1558357077675171922),(1641,127005875372078),(1642,98416425255046),(1643,130304208887976),(1645,8523382168583599734931),(1646,127005875363990),(1647,124808999886995),(1649,1040455773166624934),(1650,69823804979453883109982342),(1651,576949579437753854169768378502),(1652,576524531696025650),(1653,576487143736950822),(1654,11437499272096421175334),(1655,977399330801049742),(1656,75264524664630714949877934),(1657,1612415117415727142),(1658,128107534688406),(1659,127008760782983),(1660,515041091275998237371667669128),(1661,1135024762164027481),(1662,35738087718941),(1663,1135039611141693582),(1664,1121528813870399654),(1665,8043712773423704948871),(1666,121510666264714),(1667,1859699),(1668,8523382168583667310797),(1670,1035947225669755014),(1671,113259361722383),(1672,100616656707630),(1674,1540279456911474743),(1675,12886081569),(1676,86445796998759650079014934),(1677,1080966175620202523),(1679,3209985700644520198158),(1680,12765664862997775466555),(1682,66496823744058005491163275),(1683,224306345377817),(1684,8523413693231168536710),(1685,995415378779332754),(1686,12766061192959392145467),(1687,131955220938833),(1688,138548934844507),(1689,102815948431406),(1691,1117012564556595289),(1692,127558852501670),(1693,837755298839748666),(1695,138553096110173),(1696,1121515066753458342),(1697,9298248963432396005392),(1698,936862535235281035),(1699,1794106),(1700,56826413423925238221193367),(1701,106115422920864),(1702,842269348727054478),(1703,1040455770549117063),(1704,127005875372207),(1709,76171514204273412018700455),(1710,1121514518407086261),(1714,932345739991900206),(1715,12987084338676909056032),(1716,599232500292505204447992463560),(1717,1121523315976298665),(1718,8855486620552029077654),(1720,35737819283481),(1721,118761685573767),(1722,136349643120727),(1723,6863013053119621095596),(1724,106114617516192),(1725,70428415436174596618125454),(1726,136353804386393),(1727,74962256293718160435380270),(1729,1040455772025577647),(1730,14362542169),(1731,117657945956491),(1733,96768768655499),(1735,28110587807869520008265734),(1738,131957301805227),(1740,1135044011469701289),(1742,9335174030110903435477),(1744,517507299247044817684809220232),(1745,1080977172481056822),(1747,7969808679346547925128),(1748,96768768565387),(1749,230281935322067132098109628426),(1750,119311374590104),(1751,23575750664013640577925126),(1752,138548935098401),(1753,100617059221639),(1754,1292580925569687590),(1755,4722884447410435317786),(1756,1049437680969285774),(1757,128106460790951),(1761,1067455378080784550),(1762,130305752514731),(1764,8486470661086043488339),(1765,15827824379233628250182),(1766,12765664862997775466522),(1769,569518312424582741825109966982),(1771,132503030800430),(1772,1292583126337929242),(1774,9335174030110903369933),(1775,136904768463029),(1777,1121523862846480534),(1778,8855274888140710928435),(1779,136354877808745),(1780,9298122849998177460310),(1781,139104932962520),(1782,1135039612819472525),(1783,76473745654651475627057297),(1784,132504104591421),(1785,8892267494516890919078),(1786,3357676757270472687630),(1787,1292566082363932698),(1788,3506368),(1790,62871780364736984255660168),(1794,118209782366361),(1796,74962256293718160435437736),(1797,842273747646120104),(1798,106115422871725),(1799,1135041812513841332),(1800,9298249016208954138736),(1802,6899906541816393212058),(1803,9187455941986816770182),(1804,8560329705974331482318),(1808,9150512907648506642489),(1810,1932092074401251350),(1811,16711819465),(1814,1751950284638208006),(1817,127005875388591),(1819,563016481593065532),(1821,1040437628540108969),(1824,11437499272096421175318),(1825,8486430115490425069607),(1826,100617462005907),(1827,66526628151328),(1829,10469744731),(1830,66526359715872),(1833,1085494517749383337),(1834,1396215943801389078),(1835,8523382166934332252302),(1837,1089987120515678387),(1838,139104396050625),(1839,11437526291494759424041),(1842,1396163716999208998),(1843,6125438744705404038538038238920710),(1846,1040445325121503367),(1848,11142914363599129722894),(1849,126456051392551),(1850,11142869348493644128270),(1851,224306345467980),(1852,68724845707293),(1853,12322888959833724805134),(1854,8744693534779314937998),(1856,1288055334098911249),(1857,10552519497144875737120),(1858,222659493994568),(1859,4722830402015615115286),(1860,837770148085809267),(1862,12080971821),(1863,10847144907794660253719),(1864,74962256293718159898493070),(1865,1103514964244193426),(1867,114363102445583),(1868,1040445877024596103),(1869,12987070839973459787793),(1870,932341891634380939),(1871,4612104892776360001542),(1877,75264672148490418874843296),(1878,4132561611054912176177),(1879,213858971246598),(1880,136905574195431),(1881,3408064),(1887,4722884429266077171738),(1888,1085494515534741673),(1889,284752808613717738307371589654),(1890,213858702778378),(1891,1558295504352665629),(1892,1819479541178261514),(1895,2176950012070290743302),(1896,2914878330061172637728),(1897,9335174032310597722319),(1898,222654258888719),(1899,1318502717786347765770225310580742),(1900,2029376059480614297610),(1901,1842015682263474191),(1902,160950038866115298091547713542),(1903,195614173428622344027323498511),(1906,100615582834826),(1908,9335174029561080225960),(1909,4722776342875020197913),(1910,4612194960923368480800),(1911,10551947481162623344672),(1912,93469629595694),(1913,1288129554824822810),(1915,3099417838839008919579),(1918,100063678832697),(1919,19646963250823611354791942),(1920,932341891634348167),(1921,96768164479022),(1922,12214525975),(1923,792727003308638254),(1924,96768433111086),(1925,932347939015188526),(1926,932341341543014539),(1929,13824811023),(1930,27203745788116975902408719),(1931,1121528813870096557),(1933,1121528812594897041),(1936,2140020494574620327942),(1937,132504104697902),(1944,7140032177226632345236223594332192),(1946,1121528812259319953),(1948,824254950418817166),(1949,508942496047685664),(1951,1080943082922696719),(1952,3431445719713805582342),(1953,4722830383871055749134),(1955,36573289942131804184068102),(1958,9150404794861318774800),(1960,1135026962529230864),(1962,1080983767806246939),(1963,1950108668578209806),(1965,138542827675707),(1967,4722780864068981317664),(1968,576510784042172438),(1969,15975704552955713871886),(1971,2072690),(1973,4612095881731566329888),(1974,19647221518752543628550150),(1977,11678121999),(1978,1288147144863383566),(1979,14361747479),(1980,981902378725490711),(1984,576510785250131994),(1987,4612104892779514535976),(1990,66498483964537087903039633),(1991,1121528812863652044),(1994,28110882991803498058055720),(1995,1121528812796190873),(1997,4464621008333423632416),(2000,4722884429816101527578),(2002,131945757810735),(2003,13872496536164938293303),(2006,16107814993),(2011,16913219677),(2013,1121529914053157045),(2014,136905507012789),(2016,1288061931168702478),(2018,106111194562672),(2023,1179681),(2024,10470162465),(2030,132504104411281),(2031,927843781712404495),(2034,157234122432534),(2037,1277985),(2038,1085497266461581488),(2043,106114147655833),(2046,12886147105),(2057,1135043455740772441),(2060,1135043456009175133),(2061,1135020366264770638),(2063,1135039057962598493),(2070,106114684526737),(2072,871584749913088801013112733728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140227ec65d09f9 0x13dc48845018cba 0x1916019864489ef 0x1b7236bc0330dad) (w 0xcc32146dd8066 0x1b6601986d88c87 0x17122e5c0330b95 0xcc36d45c58066)) (q (w 0x1b3632e86cc8db7 0x244218ac65d0629 0xc3448846958d2a 0xf5601983d4861b) (w 0x28d2323c0330c8d 0x197453949df8066 0x28060198a5293f7 0x2aca507c0331585))) (q (q (w 0xcc3e34a138066 0x28660198b008f8f 0x2b7a514c033159d 0xcc4a84a358066) (w 0x290632e8b9092a3 0x1c6a410c0331041 0xcc4a9471b8066 0x294e0198b8c92a7)) (q (w 0x210a3a6c0330e99 0xcc57848438066 0x1bae01986ea94b7 0x2d72539c03315fd) (w 0x19745e44a7b8066 0x211e019884694fb 0x52a06cc03301b1 0xcc64e414b8cba)))) (q (q (q (w 0x2a2632e8a8894ff 0x2fe24acc03312b1 0x197438e4a918cba 0x2a5632e8d5a8e3b) (w 0x255254cc65d1a85 0xcc5dc49558066 0x2ab632e8e109557 0x2bf22e3c5c71221)) (q (w 0xcc5c74ab38066 0x24be019892e957b 0x7da3b8c7711221 0xcc67541f78066) (w 0x2b1e0198f5e9587 0x2db2567c0331e85 0xcc7c04add8066 0x2bc60198c7a95bf))) (q (q (w 0x26ba3e7c0330f9d 0xcc81849af8066 0x77e01981de95eb 0xb5a57ec0331f41) (w 0x197430042d78cba 0x2b6e32e8ada8c03 0x3cc257fc03318b9 0xcc22a4b018066)) (q (w 0x20f6019883c88ab 0x18a13ec65d04f9 0x197427140638066 0x2c260198f6089c7) (w 0xbf220dc65d0835 0x197426942fd8cba 0x272601989c889a7 0x2e9208dc0330235))))) (q (q (q (q (w 0xcc4064b118cba 0x2c8632e8bb6901b 0x170a55ac0331569 0x19745d645c38cba) (w 0x253632e894c964b 0x144a594c0331acd 0xcc6db45138066 0x2d460198b50965f)) (q (w 0x24425a9c65d1ad1 0x197453b4b579806 0x2d7632e8e0e94ef 0x76a416c0331059) (w 0xcc75f41db8066 0x2db60198eea96cb 0x3a1a4c6c0331319 0xcc6004b7b8066))) (q (q (w 0x2e367de89109703 0x5c2249c0330925 0xcc3a341718066 0x2bbe0198aee8e8f) (w 0x2442309c0330c25 0x19746424b8f9f76 0x261601989849723 0x33a25d1c65d18ad)) (q (w 0x19745574ba58066 0x24c60198930955f 0x24425d6c65d1d25 0xcc56848039006) (w 0xff601983fc95a3 0x1322574c03315d1 0xcc41a44c98066 0x676019819c906b)))) (q (q (q (w 0xf2a12ac03304a9 0xcc4fb43cb8066 0xf5e01983d693ef 0x1e5a5dbcc691221) (w 0xcc07f47978066 0x28460198a1081ff 0xaf2535c03314d5 0xcc16542bd8066)) (q (w 0x10b6019842c8597 0xe2a1a8c03306a1 0xcc1da438b8066 0xf4e01983d2876b) (w 0x18b2020c0330081 0x149c488462d8066 0x185632e86148a4f 0x17da5dcc03318f9))) (q (q (w 0x197472d45f78066 0x78601981e09793 0x24422bac0330ae9 0x19742ab44cf899e) (w 0x18d601986348aaf 0x12ca32ec0330da1 0x20cc48844b38066 0x1cde01987368da3)) (q (w 0x2442019c03310c5 0x25fc46048339286 0x24466878e7090c7 0x38140a0856f0ce5) (w 0xd6c3f3467393e2 0x250e34086ac8fcf 0x244a4bfc3591069 0x8842ab4bf9935a)))))) (q (q (q (q (q (w 0x2ff62a889008aaf 0xb4c6c58cb9107d 0x2c2a600c005003e 0x16643764b5396a6) (w 0x1b2c47d86c5122a 0xf842b78ffc9807 0x2d4c2a487e3038a 0xe1430e8c031226)) (q (w 0xfac36588fb122a 0x9d4362863707de 0x244c33f86b896a7 0x15247db85510de2) (w 0x23ec5a988ef108e 0x238436286cb122a 0x1b325a9c9050c3a 0xfbc27e4c199bd6))) (q (q (w 0x1b0c55f86370b22 0x30c602d800904ea 0x15340958bbf1041 0x152460c89130aaa) (w 0x23ec42384d91406 0x97447783fb1862 0x15364be87d104ea 0x71445681b10699)) (q (w 0x4740c18b0916ca 0x1b3426986e50dc6 0x244261455591f6 0x381438788791ffa) (w 0xbe42cf88ad07ea 0x1eec37982eb05ea 0x245422d8c0111a2 0x15e436186370c66)))) (q (q (q (w 0x9d412e803d04b2 0x22fc4be87bf13de 0x23844828b530a9a 0x15545d0861d048e) (w 0x2402d80510a9a 0x2d4c12e88bf000a 0x9d412388e1120a 0x91c5b242f99742)) (q (w 0x3822261c6c5117e 0x14f466b864b1a82 0x360c58882a7069e 0x15c68382211352) (w 0x22b22a6c27504b2 0xbe40c1854d0986 0x130a2aac6c5117e 0x155c45688bf0306))) (q (q (w 0x1b1412c82f90aaa 0x256c2e544c384ea 0x130e26188fa8aab 0x341c4728c031225) (w 0xa5c3b5874c8de7 0x1bcc1a48203012a 0x18cc1c48257113a 0x91c30e84c30d9a)) (q (w 0x130e47082f904ea 0x155e1108bbb0aad 0x2884379c1090365 0x7bc468835b104a) (w 0x335c6a786810016 0x17b4303864b1226 0x341c30e85e71a02 0x2afc1c2838d11f6))))) (q (q (q (q (w 0x18dc23e89150c66 0xe242ab88ad0d8a 0x130c13a825b04ba 0x1dfc468460785f2) (w 0x24ec356835b0eff 0x1bcc69886d7106e 0x335c48985ed0d02 0x88c005868d107e)) (q (w 0x22b430382990432 0x18cc48a847d0aae 0xe141c48abf0c6e 0x97412d86c5071a) (w 0x9d430e88fb0986 0x37c41bc44c385f2 0x244c52e881b0e32 0x245412382d30d1a))) (q (q (w 0x15bc5ef455785ea 0x297455e891310f2 0x1e1c3c188170f22 0x155c468839906f2) (w 0x153426888ad05ea 0x245402d8c310b22 0x96445f8abf0c66 0x130c36586c304ba)) (q (w 0xbe45d08275048e 0x340414c868c85f3 0x153632085e68987 0x155e6e1864b0bcd) (w 0x6ca303c35b19d9 0x1b1c47d4641822a 0xe643bf464b85f2 0x166436e868d8722)))) (q (q (q (w 0x96430e88bf122a 0x9d47b386c90c66 0x1dfe418864b05f2 0x24540c1868d06f9) (w 0x91c3bf8783117e 0x3d9c13a863304b2 0xbe632582f90d92 0x192e5c785d31005)) (q (w 0x1cfc1d489ed0db9 0x22440f78cc111a2 0x1bcc47f8d3f122a 0x2afc30e82d919ae) (w 0x2c050807d08fa 0x2c1c47d8385071a 0x1b2c12d849b0536 0x11bc25c8c2b04ba))) (q (q (w 0x1a3617c82750c6e 0x23442ce87e71159 0x7023bfc9151122 0x2344456812316e6) (w 0x40c2a188790a92 0x1dfc0d980ed01ce 0x1a3448983df1a2e 0x2afc20c8bbb11f6)) (q (w 0xfbc1f1847d07d6 0x2c14f80a100fa 0x1b24365838d160e 0xa6c12e8389070a) (w 0x30ac12d846f0936 0x9d417c86370972 0x4744f38c708d1b 0x1dfe66081c11116))))))) (q (q (q (q (q (q (w 0x1b5a3c3c55118dd 0x222c47b8de90b3a 0x1d044f689d70f0e 0x1dfe364877f0e7e) (w 0x1e1e08e89e71ef1 0x1cfc4f68d3f0dad 0x240c34087870382 0x335c37988ff0efe)) (q (w 0x175426180af1226 0xe141c48d070d1a 0x2c1c686cb0d92 0xfcc03e80a10536) (w 0x126c583825d04b6 0x11bc23e8c2b07c6 0x2afc31b83ef0972 0x96e17c82750c3a))) (q (q (w 0x2bec43a81130665 0x172a23ec8cd1152 0x225c2cd8aff01b2 0x31ba06cc8c511ae) (w 0x166c2a8817113d6 0x26443ba8c6e8bab 0x220c44382f50aa2 0x136406c85d5110a)) (q (w 0x190407a847d1d62 0x88456688ef062a 0x1b943618f671516 0x16c00486df0dc6) (w 0x13042508c6300a2 0x371402b849f07e6 0x362c10186491cba 0x97417c8c2b0c9a)))) (q (q (q (w 0x9d412d86c504b2 0x166c2aa837c81b3 0x224445f8179072e 0x55a0bcc8d101ea) (w 0x21e41a085610df6 0xc8408e8913115a 0x147408881c50a86 0x6c46bb80fd0a46)) (q (w 0x23ea07ec6410366 0x1c0c4f980fd02f2 0x39746c5820301b2 0x128426086490c9a) (w 0x14402b8c2b18c6 0x9646e2800500b6 0x1b94371862904ba 0x91c12d86c50d86))) (q (q (w 0x97202bc2f904ea 0x18cc23a86c51856 0x9d417c80571b2a 0x3a40cc81b080af) (w 0x1914318864281b3 0x3f60fe8ee881d3 0x31bc0bcc7d112f9 0x152468385eb07e6)) (q (w 0x6667b388eb11de 0x10412dc2f51159 0x19fc34d88bf1d12 0x1067b386c30d8a) (w 0x25f43e88d151159 0x15247b388eb09b2 0x185c0fe8e8911de 0x66402086b70876))))) (q (q (q (q (w 0x1067b386c511de 0x16540ccc4b10e71 0x2c146b8895914fe 0x78e3a6879b03c6) (w 0x2244100862f078d 0x304c5fb427587e2 0x7147fe83e107ca 0x284a17cc56f0ad6)) (q (w 0x78c44143158e66 0x78e2cd897b10d2 0x3d9c36280fd1d11 0x22b45b6887886fb) (w 0xbe42b788eb117e 0xbe61be86c50082 0xdf661b8b6d1095 0xdf42df8b6d10f5))) (q (q (w 0x23ac509859b1122 0x22da1bec97d136a 0x22921e3c8c1149a 0xdf421dc8af149a) (w 0x31d21bec6c5078e 0x3221bec37d038a 0x1f412382a905ca 0x60c12a827516ca)) (q (w 0x34bc2cd81e300e6 0x256450984a11172 0x10ec47586c31ece 0xd3c1be8ffd078e) (w 0x1acc01185e107e2 0x179c2f58ce30c16 0x15ac2b7856705f2 0x341c36285490082)))) (q (q (q (w 0xbd450c40239ece 0x7660ec857a8083 0x23920d0c3eb0341 0x78e04382f305a6) (w 0x37320bcc17918d9 0x6040df8275808e 0x284c20e887d0e02 0x5e409581311c9a)) (q (w 0xb964be87db13de 0x1d3217cc16f14f5 0x1314603437d92e6 0x10ee3158def0c1e) (w 0x2b3a23ac4a112b1 0xb2444e447d8106 0x148e1298e9c898b 0x7ee0fd82511899))) (q (q (w 0xd6c356879507a9 0x155631186dc84a3 0x16fe19f8e8f0679 0x345a2eac6291fd9) (w 0xa343a346178fb2 0x18be0e5888c8c47 0x1c2410282b30529 0x309a102c1b91d8a)) (q (w 0xace43e879d09b2 0x9b411c831f0759 0x2c3c4bc8b59004e 0x28f43f8879b094e) (w 0x13e2318cb790fd6 0x341c70c46378a2e 0x19366838d6a8c87 0xe2346c3950a11)))))) (q (q (q (q (q (w 0x369c0d581ad078a 0x1441298201021e 0x12845608d2e878b 0x1b8e1ad83d48dbf) (w 0x14d43e9877d1ca9 0x2dfc44f8be08dcb 0x1ce62ce8c5e8df7 0x5c23bac2d31581)) (q (w 0x93a3bfc6e3136e 0x26dc1ec426584ca 0xd6c2a88c048f0f 0x1e760a28db28f2b) (w 0xbf23ecc19912a9 0xb0432247e7828a 0xae423e4803896a 0x11f660e8d168573))) (q (q (w 0x206e36486cb0a01 0x10ce219897107c5 0x126604d896f0931 0x20860798c1f093d) (w 0x7c08e8d1713bd 0x277a410c07d1042 0x208424f48258106 0x20de0c18dd89043)) (q (w 0x211e42d8853034e 0x732425c82510bd 0x2ae429341cd839e 0x73442541cf955e) (w 0x149e08e8141003e 0x3aca41bc8371269 0x3282425c01f140e 0x13442c2869303ea)))) (q (q (q (w 0x17da425c01f1096 0x7040de83650102 0x1d343cd897307b2 0x21d446688bb072a) (w 0x7341c8838f1096 0x7341e54081803e 0x1aec08d41cd803e 0x7343648bad0797)) (q (w 0x3c346bd80530102 0xaa41a2885f093a 0x17450a82a50556 0x323c005845300be) (w 0x149c44e80f30a76 0x47441084430282 0x14ec64780f312ce 0x20dc45a40819042))) (q (q (w 0x17b428741cd919a 0x18c03386bb133a 0x227438d8a7b1012 0x47415481cf0692) (w 0x128429d8c8f003e 0x2c9c1e540678a36 0x73c35c8600839f 0x146c29d8c8f00ce)) (q (w 0x12fc7fe84e91a0e 0x7c24e896f0982 0x114c040809b0282 0x29ea033c82100be) (w 0x19c00540818d26 0x19e079853b191e 0x210c4eb8d7d0a65 0x4740a4802111de))))) (q (q (q (q (w 0x3b9403380f309a2 0x114c23e849e8293 0x6b20e7c005003e 0x11f468b8065154a) (w 0x7c09b81c5000a 0x14c02e81ac868b 0x13ec28e83448693 0xf2a0e7c1cf1a56)) (q (w 0x1ed450a8f0d1af6 0x146c1f68ca7000a 0x17c079806709f6 0x23ea1a2c14900b2) (w 0x1a4c39f8a070b0a 0x26bc0e643cb8cf2 0x6cc0f38391108e 0xd1444e83cb0692))) (q (q (w 0x474221805300ba 0x361c0e7801f09a2 0x206c27d851d1a56 0x73607980670292) (w 0x22fc1a2c83711f5 0x12fe7b389148797 0x329444e88d11852 0x69c42f873d0f22)) (q (w 0x143e652889d003e 0x79c03282f90359 0xbe428788be85f3 0x147440d81cd0102) (w 0x47469584fb0a02 0x19c0a48d87039e 0x1f424f408181e6 0x114c0e7811d13be)))) (q (q (q (w 0x19c07981490102 0x206712897c80cf 0x52647783f309a2 0x5220e6cb111c11) (w 0x19e033853f023a 0x69a0a4c1e71a49 0x127a0e7c89d06fa 0x53c012802d0b1a)) (q (w 0x248217cc06701e6 0xb4681450f99f6 0xfbc033814f004a 0xb607982f909f6) (w 0x2aaa17ccf510b95 0x7a40d6451b8d26 0x127c0798a9e8a4f 0x1ed6016853f0d77))) (q (q (w 0x70215cc2b910bd 0x206e4308f3f03aa 0x208642e81d51049 0x206c41082b91159) (w 0x2274672897d13de 0x1ed40028499194a 0x14fc033811d07c6 0xb42798d0709ce)) (q (w 0x19c474e44f38b1a 0x341c67284690146 0x28c3388ca88b1b 0x1636667858d045a) (w 0xd1628d83450e65 0x1802116cce50459 0xac116813d13e2 0x4dc1688e9c8a37)))))))) (q (q (q (q (q (q (q (w 0x524116851b068a 0x127c221805f00ba 0x12842c68a3f0136 0x333c0158147148a) (w 0x2eb403384d1023a 0x14741f78d0701e6 0x14ec29f8a410a32 0xaa2015c4f3005a)) (q (w 0x19e2116c0a30ce2 0x127a0d3c1a70292 0xd160d68349009a 0x70c2c0828d0e65) (w 0x22b41a286930c5e 0x22fa0d3c1a7038a 0x5bc0e188ad051a 0x25f44f787db034e))) (q (q (w 0x140a3822d113a 0x147407984d1023a 0x14ec29f8a410a32 0x19c016802b09e6) (w 0x2c0128854834f 0x69c01680258a7e 0x1aea0d3c4f301e6 0x14fc52083ef08b2)) (q (w 0x70e279802d0a76 0x36c2116c18d0689 0x1b14116862f153a 0x8b64be87db038a) (w 0x34fc4aa84a11489 0x52442f43458d8a 0x277c0b78083068a 0x51c44e822d14f6)))) (q (q (q (w 0x69c0e18005027a 0x147428c802b19c6 0x4745208d0707de 0x14ec03380f309a2) (w 0xae01684f30a7e 0xdc54d41a78d92 0x26c24c806503ce 0x3a5c4ef406592de)) (q (w 0x110c1e541c3823a 0x25bc0e784d1194a 0x13cc08e81a70386 0xb429f802b09d2) (w 0x3a7408789f4834f 0x28c65286710692 0x13a44b78fce821f 0x70e0d3802d0056))) (q (q (w 0x227441082b91035 0x71468b8fd1021e 0xfc2087c97d13de 0x12642278053006e) (w 0x70c41d810f0136 0x10cc279853b023a 0xb429f802b09d2 0x7140798005028e)) (q (w 0xde03381a7115a 0x1264032844f0b75 0x214c4ab885a80cb 0x1944be87db03aa) (w 0x13cc26880370b26 0xb429f802b09d2 0x3cc0338005028e 0xae01586c9034e))))) (q (q (q (q (w 0xb401584f30049 0x13f4363402581e6 0x35d4299402b89f6 0xde654889c805b) (w 0x1d9a032c25b06f1 0xb446c580c5047a 0xf12033c05103d2 0x32a402d80671af2)) (q (w 0x7a4002801f167e 0x25aa033c0a3004a 0x1d9a079c53d0ad2 0x19a087c2d30d52) (w 0x32a402f8925138a 0x7c05180f3167e 0x1502033c025000a 0x69e4e284050ada))) (q (q (w 0x188a0e1c0250a81 0x22ac47c88bd0306 0x230451188c4839f 0xd0c2f682f50d7a) (w 0x73c456820d0bba 0x7c42187f90ef2 0x8b62e98272839f 0xecc00f830f039e)) (q (w 0x9040b681110d42 0x8041f28a4905be 0x32cc56283c3077e 0x7a408e81c307e6) (w 0x51c0d38067113a 0x140a78025167e 0x36844ca4067803e 0x3ca0d3c06d03d2)))) (q (q (q (w 0x5844a081a700aa 0x53c033853d02ba 0x19e00f8005028e 0x11cc16e8b75009d) (w 0x1b455080c7018a 0x31e0c6818f00aa 0x11fc1e183bf0c65 0x132c56281a5009e)) (q (w 0x1740c7818d018e 0x1764a0806d03d2 0x34bc4be89b50b89 0x1b429385930a92) (w 0xb7406740c79282 0xeec1df8201018e 0x1b402e81ab1b42 0x53c0ae81611282))) (q (q (w 0x7c002814703d2 0x9041f2405d80ce 0x31a067c16d018f 0x7c002814703d2) (w 0x7c00281471fee 0x140a381e902da 0x182063c05d003e 0x2b140a3415d84b2)) (q (w 0x249a0d2c01f000a 0x69e42f8b89050e 0x1dac68789111cea 0x6ae44e801f0e9a) (w 0x32c40d5840b0881 0x11440ae41ab8996 0x2454245838082bb 0x184221897d0f7e)))))) (q (q (q (q (q (w 0x227468780ab04b2 0x6ac1f8815d1a5e 0xecc1df83c30156 0x56c08881a91af2) (w 0x32c40a7806700ba 0x31c002814703d2 0x32c465781a5003e 0x7c0028147034a)) (q (w 0x32c40d180ce80cf 0x1740338ac503d2 0x17600f8005028e 0x1747fb81e91375) (w 0x17600f8005028e 0x141407187c909c9 0x2441fd8b7b0102 0x19e4ef8a7b0086))) (q (q (w 0x11840ab884102b1 0x31e29c8d0c8157 0x195a067c33b16a1 0x44641d89cd0fda) (w 0x56e59f8025139d 0x68e61f815d97b2 0x25aa0d2c2631921 0xa9a0d4c0a5081e)) (q (w 0x152401941ab859e 0x70e1cb8a0a8067 0x6fa0e7cc3902b5 0x5ca120c08b0302) (w 0x8640d54173823e 0x9665eb86568357 0x9ce0df892907b1 0x1ac4357868516dd)))) (q (q (q (w 0xae65ec86bc850f 0x30d2167c4c11989 0x37dc0de42dd93ba 0xc3e6c7853285bf) (w 0x7960f2878716cd 0x166c1a2c3d10fb1 0xd2615d82bf075a 0xe062cb85951629)) (q (w 0x23020a1c14319b5 0x234c45789190956 0x1e4463243b39236 0x388416543bb8e36) (w 0x25428943bf91c6 0xf2e15b83c58e9a 0x1c021e8c3cd077e 0x3b12046c093011a))) (q (q (w 0x23414b87450092 0x2f3406e831b1932 0x24642328341067a 0xefc1e888af1712) (w 0x1bac4e988430ef2 0x1da2046c3cd0776 0x326464f8ec51daa 0x17d41a080dd0636)) (q (w 0x2f343bc89d313de 0x210c375897d0776 0x246445782851712 0x2a049c3cd08ca) (w 0x25a404d809f19be 0x4744778ad71336 0x27bc45789df186a 0xc6c38443d192fa))))) (q (q (q (q (w 0x2241a0833d1d8a 0x2a0415883d10516 0xeec5e68779055a 0x119448c88af1086) (w 0x25a2049c093079a 0x5c5be431b823a 0x2042a7804302fa 0x13640bc89df14f6)) (q (w 0xeee68386fa82f3 0x3eda1e8ce331139 0xb243ea44419ece 0x12662a985cc88ff) (w 0xe8e2d383a312b9 0x21f2265c1ed0fe9 0x129412084e59d8a 0x25f44ac8a1313de))) (q (q (w 0x1c142528b8a89e7 0x1efc097848b091e 0x3a2227dc97d13be 0x27740de45199c8a) (w 0x26c21a451b867e 0x10d624f84970a82 0x180229dca431515 0x20d229ec15b0ade)) (q (w 0x3f022a9c8d310c6 0x242457889ef0512 0x218c44988c112fa 0x3f022c0c8d30392) (w 0xbc413082351316 0x2bc42a9890913de 0x23044be8a7b1566 0x234c0e488631126)))) (q (q (q (w 0xbc60e588928393 0x17f22a9c94b02e1 0x1cc0c2458d9002 0x2bbc2428958830b) (w 0x72668d81c88b77 0x128c1fd8b9b12a9 0x1c3c3ac8e770426 0x5fc04885bb0e1a)) (q (w 0x1efc4d38a7b13be 0x26d40f845c592fa 0x42e0858cbe83e3 0x17245b4831d0701) (w 0x107449d87e50d5e 0x28a440787410e7a 0x174e0998b1313b6 0x22bc469846503ae))) (q (q (w 0x10941c045f59232 0x1ac42e48b69063a 0x1cf449d87e50d5e 0x6f4514851b0e82) (w 0x90403f84b68703 0x21f43d08ec50f86 0x4ec2a144b78b2a 0x28c049889c8c5f)) (q (w 0x25a456b84f70016 0x18ce0cd8aa289ef 0x1da02ec00900b9 0x21c4f940778012) (w 0x124e0e584928cf3 0x2b5a10dc01f0435 0x3cea350c15b1746 0x3f02354c8d1058a))))))) (q (q (q (q (q (q (w 0x1aee45a888706fa 0xa4e37c83750525 0x27bc3cd876b037e 0x126a3accdf90e9a) (w 0x28c4d48d8b0c9e 0x2f7c48947678442 0x26d42e685490aa2 0x12844778c290f32)) (q (w 0x234424d8a8b03ae 0x14b43344769803e 0x80c14784b306ee 0x3abc3fb834f0b9e) (w 0x24c447781311696 0xe644d7811d056a 0x1e4440987630e7a 0x7c46881d31852))) (q (q (w 0x2b5c273843283a7 0x26bc08e81d3081a 0x23441cc876900fa 0x175c00f803d122a) (w 0x1b1c6838767113a 0x77442f88bf08a6 0x11f40e041d38d96 0x27bc03e801f051f)) (q (w 0x28c544811d12fa 0x24002852b0e06 0x2342219c6c708a6 0x47438e447d925e) (w 0x25f44f78d170382 0x7c004807d0146 0x12ce0e981dd0d8e 0x1852334c5490b99)))) (q (q (q (w 0x24bc4e182ab1b52 0x164c39390190b22 0x7c002803512aa 0x139c4be89b50cd2) (w 0x271407a801f058a 0x126c2508a6509ce 0x2a4c0ee86c7003e 0x114c0e9843311de)) (q (w 0x11f207ac6cb0966 0x74e00f8da90556 0x5bc07a8f3b0b01 0x7c16281d3113a) (w 0x74e00f8137087e 0x10ce00f8f3b0d75 0x230444981db10c1 0x227405b843311a6))) (q (q (w 0x3d403e809b0146 0x2de00f82c5069a 0xba20edc01f0d51 0x378a219c01f04fa) (w 0x5d457844b38f1a 0x16061238891117e 0x18453689491d39 0x160600f84530b02)) (q (w 0x160444e81db121d 0x7c162834d01ea 0x25520edc1d3016e 0x243c2508f3b0e4e) (w 0xb141a684530936 0x2dc07a889d003e 0x114c0028702869b 0x164428f80628b03))))) (q (q (q (q (w 0x114c002858109ce 0x385c6a0451f87e2 0x38241298201069e 0x249428f8a150442) (w 0x76c1a689391e72 0x140e980b71a0e 0x3d436384530012 0x139c5488062816f)) (q (w 0xd3c1108581018e 0x329449289c5004a 0x1b1c22980050146 0x10d20e9c0b701ea) (w 0x114c4e283eb080a 0x76c01284e283b7 0xa3a1a6c6c7000a 0x1f438e89ef023a))) (q (q (w 0x141a6858112fa 0xa3e363801f0012 0x2f6c24b89610bc9 0x26c738434d880e) (w 0x5246ba440580fa 0x178c29886b5147e 0x101424f849b07e6 0xd3c28e85170406)) (q (w 0x134401284fd13f6 0x1dac1a689c50b62 0x2c444be874d0fa2 0x114c00488ef1a0e) (w 0xa3c44e818f0d8e 0xd3607a80b703a6 0xd2c0d883270625 0x94683853d03ea)))) (q (q (q (w 0x73c0ed809b009a 0x74c147834d1516 0x114c00480b7031e 0x1b2c07a86c7003e) (w 0x2bf445640b78d86 0x2dc02d8ca881eb 0x28c00284531516 0x23444dc889083a7)) (q (w 0x27142c88593117e 0x24945328c0109ce 0x1b0c09e849b0942 0x2dc0e98ca904a6) (w 0x28c00284531516 0xb1449741db8556 0x170c1688a87026e 0x24942d88923041e))) (q (q (w 0x114c361849b0942 0x28c38d88090556 0x191a147c0b7027a 0x3f444aa901f1bce) (w 0x191a189c71b1012 0x24ac80986450be2 0x25542e6850b1266 0x27d465983170c2e)) (q (w 0x20244be89b50556 0x345c53543278e36 0x25bc5488313064e 0xa3c2c884e7018e) (w 0x140ed874d0f36 0x126c2508925194a 0x1b0c05b8a8b0d8e 0xaac051845303a6)))))) (q (q (q (q (q (w 0x164c0e28954818f 0x139c51f8591018a 0x8f4028849b0942 0x362c6dd883f0456) (w 0x32a412986c3194a 0x2a2c0e980c7000a 0x74e05b80a308a6 0x24bc1ea82c11e99)) (q (w 0x24820edc74d0f36 0x76c1cc88b30c0e 0x1e6c45f83b311a2 0x1920edc74d0efa) (w 0x26fc0ed83df0722 0x1d3438c81d312de 0x22fc0fe883f152a 0x362c101822b1b76))) (q (q (w 0x32a41238253018e 0x329400286c70d86 0x114c545813d0936 0x1b92032c0b70146) (w 0x4cc3bb40c78642 0x63c16288bf115a 0x16c15482030d86 0x23bc0b781930d8e)) (q (w 0x74e05180b700ca 0xbd40de89dd0685 0x23bc78288bf115a 0x74c16889f50c2e) (w 0x1b1c6d482a90406 0x2dc0b7805b0326 0x213202dc0650146 0x7143fa89bf0c2e)))) (q (q (q (w 0xac2c841d38146 0x126c0048a3f041e 0x19422980a303b7 0x3614507423d80b6) (w 0x8f43fa81ed114e 0x126c2508ca507e6 0x19447780a308a6 0x20fa0e9c1d3016e)) (q (w 0x362c291828f9b76 0x329405b81d305a6 0x362a0e9c4530d86 0x3994451428f851e) (w 0xaa63cd877d07b2 0x14c429b813313d1 0xc82189c8ef0fa6 0x2f7c18982a902d2))) (q (q (w 0x45426880250a2e 0x179c03d8203138a 0xa3c155864f0a9a 0x23bc65283f30402) (w 0x1b1c68386c3016e 0x6ac01c849b14ca 0x1449280650e06 0x16c0ee81d31a2e)) (q (w 0x148a01cc0a308a6 0x18201cc0390592 0x2f203dc25304f2 0x28c03d806114da) (w 0x6ae4918c80817b 0xba44b7869d0d72 0x179c748860b1b72 0x126c03d80bd0532))))) (q (q (q (q (w 0x341c03280050e06 0x28c02d84530d8e 0x31a03dc03903a6 0x52445385b90d7a) (w 0x2f647785b1022a 0x44c0b480bf02cd 0x6ac05e814f0196 0x126c1f9892512de)) (q (w 0x2dc6dd820303a6 0x362c5668219194a 0x1403287030012 0x16c03d82a500a2) (w 0xe411e80a308a6 0x14609980808073 0x244a02dc45303b5 0x22b446888bf0956))) (q (q (w 0x1ee3cd8065922a 0x246205ec9271559 0x219205ec0bd124e 0x22fa05ec0bd1532) (w 0x91c05e8ba504b6 0x2a4423b876b00c2 0x33bc53283f10e9a 0xe444e8a8b09ce)) (q (w 0x249424d86cb0d86 0x134405b86c708a6 0x7547b98c3480c3 0xc4c4b988ad10be) (w 0xac2c081ab17be 0x134403088ef00b6 0xfcc24d80390012 0xae05b8453093e)))) (q (q (q (w 0x224417a8f730cb5 0x16e48a88ad117e 0xe401589c51fa2 0x114c49286cb0d86) (w 0x2552015c0b70d8e 0x164c24d84a11fd6 0x1862298591138a 0x139c47781330a6d)) (q (w 0x127c24d83f312de 0x114c456897d0fa2 0x184268802b016e 0x3f3a015c453124a) (w 0x33ca030c02b0136 0x2f642187f91ce6 0x2fe04d81a70809 0x19641f985ed0179))) (q (q (w 0xaac05f8a6507c6 0x33943a6876b1cea 0x2dc00284e71a0e 0xac03e8039113a) (w 0x70205ec4530d8e 0x11e42a180c7823a 0x1dac73a82ab017e 0x73c4be874d13de)) (q (w 0x2dc22980bd0b22 0xac03e8039113a 0x125451740bd80c2 0xc2437689128197) (w 0x16444e285930d7a 0x25f44f786c300c2 0x18741f181ab199a 0xaac06584970c92))))))))) (q (q (q (q (q (q (q (q (w 0x39d405f8453000a 0x1b1c3a6876b00fa 0x227401586cb017a 0x244a08ac0b70072) (w 0x4544fd86b50e6e 0x6ac03080090c92 0x32c24b84a107c6 0x1dac73a82ab017e)) (q (w 0x2dc47786c70e9a 0x2f401c889d00fa 0x45622980050056 0x52653189650c31) (w 0x149c45386b90059 0x27ec2c3851d0292 0x1f4436586c309a2 0xb647786c712fa))) (q (q (w 0xb42c885930b95 0x194c42f82b511a2 0x265c0d584a1022a 0x32c1f18ccd092e) (w 0x1dac73a82ab017e 0x144be874d136a 0xe444e84530012 0xac026809b00fa)) (q (w 0xb605b80bd00c2 0x22b44e284d113b1 0x89c20383f300b6 0x1b2c3638d07005a) (w 0x1f401c80050d86 0x23bc030802b0136 0x217a015c0b7017a 0xb64be89ef1d02)))) (q (q (q (w 0x63c0b781dd1fa2 0x13601c889d0056 0xac0b7802d1139 0x3c1453d402d8072) (w 0x18605b88ac80b7 0xf7472f8d6d17f1 0xa241c888d11cce 0xbd457e83970736)) (q (w 0x224443c820d16ca 0x4a40918905117e 0x4c78288ef00c2 0x1df438c811d037e) (w 0x1d3453d89ef0ed6 0x5bc01686c712fa 0x13401c889d031e 0xb605b802b0326))) (q (q (w 0x22fa030c2f70685 0xe6c102409b8c46 0x39d445f8891055e 0x1dac38c809b0372) (w 0x22b417886c70e9a 0x2dc01e804d005a 0x63c0b78039113a 0x2212016c02b0326)) (q (w 0x5bc3a3828d0396 0xe444e818f0326 0x2a2c47788ad0266 0xac02a8453005a) (w 0x276a01cc6c7016e 0x5bc02d404d8aa2 0xb454588ef0072 0x2dc015805508a6))))) (q (q (q (q (w 0x153c2a587de8057 0x1ef44aa89471736 0xb638d87e50dd6 0xcfc50082f70f3d) (w 0x1565fa848c8073 0x5c20e84611b1d 0x2c4c24c8a130086 0x1c6c3f281d1133e)) (q (w 0x1f44093853313de 0x197c19f405b92fa 0x37ca04dc35b0d5e 0x227205bc22105aa) (w 0xd9c38440bd94be 0x32544978b51074e 0x298205fc71b0f22 0x2f5478a409d813a))) (q (q (w 0xdea065ca0307f6 0x29ea08ac3790092 0x26920a4cab30672 0x2d9412a8395008a) (w 0xd4c1ab82f51566 0xe8460b86dc829f 0x3c2cb80d482cf 0x55c2e485cd084e)) (q (w 0x1dec39789b502b2 0x31e419f851b0086 0x2aa06ac12303a2 0x17242e6800f0302) (w 0x26d40ac81bd133e 0x48c0e8872f13de 0x165c32f8a34801f 0x1c043d282ff0302)))) (q (q (q (w 0x40439187250ede 0x10ac00880d70a2a 0xc740e8815902ae 0x109401c877281af) (w 0x17340c080150b2e 0x1fc40de899f0b92 0x35c39587310e7a 0x1e2c3588341063a)) (q (w 0x354007882b0ef6 0x3e2b081d10246 0x25f201cc5990f9d 0x115206bc3fb195a) (w 0xd0410185e70bda 0x31ac35741a79a0e 0xd7c0d381971046 0x22ba0d3c1230d86))) (q (q (w 0x10a45d741ab9bca 0x1be41ec8b79063e 0x2c8a0dcc7910fca 0x20fa0e7c2f317b2) (w 0x146a0e8c603129a 0x3a220e9c35f0246 0xbd40e941d58442 0x29bc4d086e283a7)) (q (w 0x90457384e483b7 0x3d1a0eec9ef136a 0x172c22e804709ae 0x6fc5958ec70b92) (w 0x166c4f787db136a 0x89e3c48b3a840b 0x8f61ec8b6f0d59 0x255212dc70f0c59)))))) (q (q (q (q (q (w 0x1efc251848b08be 0x244716428992fa 0x9040b989df14f6 0x394a146c97d13de) (w 0x2445af42a585c2 0x165c33e42a9837e 0x111461742af8242 0x1ee4246848b0806)) (q (w 0x48415785cb0fca 0x156c4b982410382 0x2b8a090c4a70abe 0xafc15d85ff12ea) (w 0x191413681b8855f 0x1e4415786f90c8e 0x15f43fe81bf0e7a 0x2ca42e583e90b32))) (q (q (w 0x1f043f888110916 0x129c2af855b0242 0x156c2af89748243 0x20445bc85cb161e) (w 0x25415b85130fe2 0x204432341b9894e 0x22d2157c2b70a26 0x227215ac8cd0306)) (q (w 0xb8615582d5078a 0x29ec0df84b70551 0x107c380887c8553 0x15f4244848b002e) (w 0x1ca2178c24102fa 0x9044c489350122 0x3b142d284f285ff 0xc4e4be89ef0482)))) (q (q (q (w 0xaa218ecfb70de1 0x27bc25184a5094e 0xb0a154c97d0fb6 0x26441c983950462) (w 0x17aa190c6e3179a 0x269a112c2250826 0x166460643278246 0xd2e69f883c8673)) (q (w 0x2a1a6c7791085 0x2ddc389437980ba 0x38da0e5c1cb1122 0x3cc0ad437b8756) (w 0x4ec1bc40f392d2 0x72e0e58fce86f3 0x31606684770189 0x1642066c1cb146d))) (q (q (w 0x56a0e5c4f50316 0x8cc3a543ab8a92 0x8b634a822c8767 0x3e321eac0a11139) (w 0x28b42a183f101ee 0x1aaa081c13b0206 0x10c41a743dd8d02 0xfa60a08b990d7a)) (q (w 0x1432201c2d51139 0x245c1e98c97094a 0x16643f787e31752 0x296c4f68adf0732) (w 0x1d321e9c71b0f22 0x101e15b84058a26 0x1474c84110ea5 0xf8475586b88823))))) (q (q (q (q (w 0x224457b88be8827 0x15942828b8312ae 0x1bc421184630fb6 0x3343f187ef12fa) (w 0x1b1c47d844102a2 0x1a8c2958771122a 0x109e4f8867f0ade 0xbd45848bcb1749)) (q (w 0x19fc00f88ad117e 0x2f2c55a442b91f6 0x7bc44e443194f6 0x5dc2cd843083df) (w 0x23ec2158af71122 0x109c2b789f1019a 0x174448442b8d96 0x47409d8ad50016))) (q (q (w 0x2e9426885431606 0x27bc21588bf05ea 0x27c433f842712fa 0x7c45680cd0ade) (w 0x150c581837880bb 0x297457689148277 0x20540f4813b09a2 0x22b445f82f514b6)) (q (w 0x397c1264379803e 0x3b1438687090ebe 0x2bf41cd8045073e 0x5d4097812916ca) (w 0x93617a8fe51f82 0x22fc12683791121 0x25cc00f88ad019a 0x244c3a687190efa)))) (q (q (q (w 0x20bc4e8437980ba 0x118c1368b6b0096 0x2adc218855d0ab2 0x1f8c3f78b5b0dae) (w 0x1b1448a8fb70d02 0x4ec26886cb11f6 0x1f9402e8913019a 0x4ee1bc871b1062)) (q (w 0x18842fc835d0d59 0x169c2ae855915ba 0x1a042bd8e7914d2 0x1c6c4188823019a) (w 0x1b1448a85a706f6 0x22b41bc813b1122 0x4ee02e8913003e 0x4a4361820511f5))) (q (q (w 0x89c4768915025e 0x43c44881750746 0x7c45680cd05a6 0x4ec2a4805d1226) (w 0x13ec0978bec821f 0x269c279817b02fe 0x19d44708745012a 0x22b4066810f113a)) (q (w 0x1524683852b003e 0x4ec4a0845b0ad2 0x293447042058bae 0x341c066890f0a7a) (w 0x1b2c7db8a12844f 0x89c10288bf0d8a 0x81609d8549019a 0x25642548fdd10bd))))))) (q (q (q (q (q (q (w 0xc72113c0cd11c2 0x2454365861d0d02 0x89c38f84b9152e 0x25042a4805d1226) (w 0xc76102813b0ada 0x7a456782ab07c9 0xfc631889100fa 0x2a5c48a8829113a)) (q (w 0x17438f84b9021e 0x4ec2b4856d1282 0x22fc17a8205120a 0x89c00f88ad063a) (w 0x2242087c13b0a92 0x7b445f8aed049a 0x12d448a885f0d8a 0x1a044b9877d0e32))) (q (q (w 0x243c4af874d12b2 0x3341028905021e 0x174489801f115a 0x3eda02ec13b0a92) (w 0x1740668a130d8e 0x3d9a087c05d1ece 0x174364413b80ba 0x3edc0c1843083db)) (q (w 0x7b445f86c711f6 0x33408785490276 0x2ca4189405d80ba 0x43e38d87e51612) (w 0x165c178831314f5 0x157472389ef0f7e 0x238452684a712fa 0x22fa09dc90f019a)))) (q (q (q (w 0x4cc06686c91612 0x7c456805d11de 0x2bdc44841ed91f6 0x1b147db8aa902ee) (w 0x7c4568133019a 0x23bc47d81ed09b2 0x2be4448420580ba 0x22fc4c98fb70b36)) (q (w 0x23ec0f684d9040a 0x1744778133019a 0x1b0c0f6c01f115a 0x5c41ce83b2840b) (w 0x1f9453781670686 0x1cf43c289ed0ef2 0x2c4c407873f0e82 0x1e92113c2f50266))) (q (q (w 0x1d2c3c083a10aaa 0xc8c36d424d86da 0x153c126c24d063e 0x5c42e482330a96) (w 0x1de43f28e410686 0x1cfc3a0873d13da 0x152c40c431d85ea 0x284a191c4d50d0e)) (q (w 0x17447780cd0a9e 0xde638d883086db 0x934119834d0685 0xf340a8837906da) (w 0xbd410289150646 0x1744778133117e 0x1c32126c01f115a 0x1df40fc8343002a))))) (q (q (q (q (w 0xd5460687f10742 0xde4126817106ba 0x5ec0bf831d186a 0x24541e68151044e) (w 0x4cc45f82f5040a 0x7c456805d11de 0x22fc17a8a19019a 0x23bc00f88ad0266)) (q (w 0x132c44e415180ba 0x2d142db808f10be 0x3342a78e770e9e 0x22b402e88ef0266) (w 0x10746d54227803e 0x3b0c68a824d8b9a 0x203c68f80430266 0x2cd43bd89b50fa2))) (q (q (w 0x1dec4f7822705ea 0x33459a8d1f101e 0x4cc45f82f50646 0x174477801f115a) (w 0x81448a81510b46 0x3341138b12863b 0x174477801f115a 0x22fc17a832306fa)) (q (w 0x23bc00f88ad0266 0x24540a885a300ba 0x93429a4227840a 0x25f43e889b51a2a) (w 0x89c1be8b1302fe 0x1744778133019a 0x168c00f88ad117e 0x89e102891502a2)))) (q (q (q (w 0x39dc29a841d0b99 0x104a126c5a3178e 0x15242a88913032a 0x741058535113a) (w 0x22b402e88ef0266 0x1c4200ec1e9003e 0x2d1453783a1073a 0xd0c119824d003a)) (q (w 0x1e143bc89d70fca 0x30d439f87410e7a 0x22440a8831d044e 0xbd41028915007e) (w 0x23bc09980cd117e 0x1b2c00f88ad00ba 0x760f686c703da 0x146b9802914bd))) (q (q (w 0x29ec76d87a88053 0xfc4470845b13be 0x51c0058cf50056 0x22fc23d84e70d7a) (w 0x21e445681230d96 0x1f44f28342807f 0x1763a689df0efa 0x334091803f0012)) (q (w 0x22fc17a855f0ab6 0xa400f88ad0d8e 0x21e42b089130d96 0xa62a4801d1b0a) (w 0xb4c5ef8b61051d 0x1514526890f010e 0xac4708029019a 0x2400f8005028e)))))) (q (q (q (q (q (w 0x190c363403f803a 0x243c48286030eea 0xa40668a4d16f6 0x48c0a8c8ef11c2) (w 0x7c00e8879115a 0x32e201fc02b007e 0x1b1c6c58839034e 0x1400f82d30d86)) (q (w 0x654526890e832b 0x7443c88ad019a 0x244c01588e10052 0xfe01f8195803e) (w 0xb4c0f18b611801 0x341c526890f010e 0x7c0668bd90d8e 0x238400480050052))) (q (q (w 0xfe0ca803f0056 0x49c0ca802b02a1 0x7443c803f11de 0x17201fc01f115a) (w 0x1b2c45f82f5019a 0x21e44778127007e 0x1b1c00f88ad003a 0x217c25a8958807f)) (q (w 0x33416982d1121e 0x217c168902c80bb 0x25642bd84b51122 0x1b0c48a890f019a) (w 0x314410d41278052 0x1b1c68386cb0d86 0x217c816889082a3 0x54447081e10af6)))) (q (q (q (w 0x1b0c48a812705a6 0xa400e8879019a 0x2ffc22a403f807e 0x1f44cf412792b2) (w 0x1bd4093890e82a3 0xd7c066890500ba 0x22b400e88791226 0x69c014803f003e)) (q (w 0xfc48980290d8e 0x7c456801d10f2 0xfe02d89508053 0x1f8c7e2835f024d) (w 0x21e400f88ad019a 0xb4c48788fb003a 0x299c42f84b5121e 0x24542cd88910786))) (q (q (w 0x3343f18a1312b2 0x22b202dc02911f6 0x7443c801f02a2 0xb4c0788fc480bb) (w 0x21f2078c8fb0c72 0x129c3168955051a 0x157c47d80cd11c2 0x21e42b080f1121e)) (q (w 0x546014805b003a 0x7c6b98cb90d79 0x31dc74d8914832b 0xa9c16889f510be) (w 0x1f944f7805d032a 0x5440ad871b12fa 0x158448980f1121e 0x33402d85491b0a))))) (q (q (q (q (w 0xa447d801d10f2 0x128468484408053 0x1cf43f285c90b9a 0x1f468381230382) (w 0x15242b3846b0cea 0x3340ad840d02ba 0x7443c801f115a 0x2db445f405b8052)) (q (w 0x7443c80cd0d8a 0x17600f88fb115a 0x942a083f31395 0x2ad477b8ab6804b) (w 0x157c012854309a2 0x1f8c3f785490ab6 0x1fe402e89151f6e 0x21e406688fb1086))) (q (q (w 0x24141068481003a 0x22b4014889d00b6 0x13d42d7405d803e 0x3c601585430a8a) (w 0x3c442187f90049 0x2c1c0e5800a804b 0x284c25088910b26 0x2f64226895903b2)) (q (w 0x21e406680250a92 0x16c482820d003a 0x7c4568029113a 0x2452012c05d0056) (w 0x174012805b8d86 0x21e401f88ac804b 0x946c2801f11de 0x3341934025803a)))) (q (q (q (w 0x7443c801f115a 0xa444e802511c2 0x60c17a8380804b 0x334091800f01aa) (w 0x158400f88ad06be 0x7443c80251226 0x118436987de807f 0x1ac42e48511084a)) (q (w 0xb7c49d87e50f16 0x6f412587410e7a 0xd7c514851b13aa 0x67202ec1230ac2) (w 0x22b401289130ac2 0x35600e8879003e 0x4040ab871b0e55 0x3340478eaf0e46))) (q (q (w 0x15841af8029113a 0x22b409180251226 0x5ec00e8879003e 0x172400880aa81e3) (w 0x1f940ac83410dee 0x1d0439e872d0ef2 0x3c2008c56106be 0x245406a868b0d12)) (q (w 0x1740bf80110382 0x244c014889d007e 0x7c4568123004a 0x1b0c066801d10f2) (w 0x23ec6a3803f11f6 0x166c5094011807e 0x244c2b080cd11f6 0x7443c8011004a)))))))) (q (q (q (q (q (q (w 0xa42bd805a8053 0x944898561019a 0x4600e88790022 0x22fc2cb8c1b19d9) (w 0x245436186c511f6 0x1d343be86850d02 0x173a00ec5590aba 0xeb40728ced0bb2)) (q (w 0x1e9c3fb85a10b2e 0x960fc87110f5e 0xbbc19f8bcb0ccd 0x1ab411b8f87004a) (w 0x205438d8823003a 0x15243a6877d14b6 0x4446885590aba 0x76133855111de))) (q (q (w 0x17b431f8659121d 0x9625082ab0d5a 0x1d343be8ced1595 0x2412014c681122a) (w 0xb0c470820d02b6 0x8c432e84af0946 0x1a9434283450052 0x99c00e8955004a)) (q (w 0x234453588ef106a 0xcd400885510ab2 0x1a8c38d88230f22 0x5f453d401d8a92) (w 0xa60998342804b 0x240a01fc2f50685 0x17644688cd04d2 0xd0c0bd82330b89)))) (q (q (q (w 0x2272055cb131c82 0x17a444e40d58546 0x19e03388f881cb 0x2402078c39912fd) (w 0x16ec4ef410198da 0x55e15583d882a3 0x2bca0acc4091139 0x60c1c04195936e)) (q (w 0x275c04d8532833b 0x372a04dc93b0ef2 0xc3a0d3ccb705ca 0x107400b804308c2) (w 0x29ec4ef8a130fa2 0x5e4ac897d15de 0x1f44637841d0565 0x72e4be8a1312b2))) (q (q (w 0x22c0df804b01ad 0x2e6c2528bc1036e 0x4c44b989d70f7a 0x210c3758a1312b2) (w 0x35e1fd8b7b0e9a 0x2b7c6e68cab037d 0x7664be87db13de 0x1d1a0f0c3cf1379)) (q (w 0x1d5c382808b02fe 0x39041a1835d0426 0x78e3a6877d05ea 0x4020f6c1771551) (w 0x275c48f89d70136 0x81668381cc8203 0x17b4358894f19d9 0xfe099803e8427))))) (q (q (q (q (w 0x39da10dc1310e1d 0x72c0bc8adf1672 0x4cc06b88a4844f 0x7ee16481fa8467) (w 0x92e46f8a4d120d 0x93647d81a711a1 0x6da119c233002d 0x12c44ac428d97c6)) (q (w 0x2ef40f08b4c8547 0x296c3c2871b0f22 0x22cc62188c6854f 0x3bb415342b39206) (w 0xb4e2f686aa8587 0x2f14113827504a9 0x9d64be87db1142 0x23bc13a813302f1))) (q (q (w 0xb7e7db835084eb 0x22cc099835b0701 0x16642a98c4285cb 0x1ee03d874c861f) (w 0xc76417817111cd 0x30d2191c6910b7d 0x325464c43279b6a 0x220c24988a8869b)) (q (w 0x120c2c143559142 0xc8444b435d92aa 0x2074399859b05ea 0x1d343be879b06ba) (w 0x22341cb81da86bf 0xd7c45d88cd1202 0x6fc5a18cdd06aa 0x227408e8a0713de)))) (q (q (q (w 0x1d1453d8eb312fa 0xd7e34981370c72 0x27bc0df8e4b06b9 0x4dc759897d140e) (w 0xe5c371436d8d26 0x2334480888d0f36 0xd541b6874d1176 0x1d1444e4355826e)) (q (w 0xd7c1aa86d106db 0x337209bc1370d26 0xd7e53d8355823a 0x2dc42d43798506) (w 0x1f7a05bc4a10952 0x393472385591736 0x341c6c183f3016e 0x26d457387bf0d9e))) (q (q (w 0xaac6a840b792fa 0x240405b8903177a 0x2de21f83791176 0x277c2ac80910f3d) (w 0x2b9c1558313024e 0x2ca421e88c516a2 0xad40c1817d178a 0x25f44f78241136a)) (q (w 0x2284573831286f3 0x25f44da8b29118a 0x2b9c18988ac86f7 0x25f44da8b291226) (w 0x66c05b837914f6 0x7744594313826e 0x29ec1ae88950b32 0x7764be89ef037e)))))) (q (q (q (w 0x12a41aec54910e5 0x10419082871ef2 0x2b9c17a86e304ce 0x24044548ed106b6) (w 0x2dc18988bb119a 0x4dc0cd86390bae 0x25f44da87bf13de 0x208c3a6877d0f36)) (q (w 0x10651b82850e36 0x25f44f78989117d 0x10405bc89d012a 0x94410a4137946e) (w 0x1d5c2fe86830726 0x1c1440087a91932 0xac400c870f0e02 0x112c00d860c84a3))) (q (q (w 0xddc3a887ab0e1a 0xab4128c251052e 0xa4c0bf817b0562 0x2b9c14487450a4a) (w 0x266445d88cd1202 0x10444e8095026e 0x1efc4da879b0ed6 0x25f43a6881513de)) (w 0x120431c85d71d66 0x2b9c08788ac8083 0x43e4be89b51226 0x20c0411ecd))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,218254266155014),(7,36573363612003516077539353),(8,193),(11,48384350355478),(14,4464630028726885081120),(15,1581239),(16,136903090692231),(17,1139547611030298790),(18,50029926727699),(19,34155991723241357808361504),(20,1396163716932059174),(21,14698537099),(22,2515241646356966912511776911523868),(24,963884132261617799),(25,114857139904939015883202619),(26,126456119214201),(27,8486322022506594091054),(28,37783175023970065347510294),(31,11437499287489785290790),(32,626472622171589621009368957007),(38,4464503917491890946074),(39,544759510679549847462585991314),(40,47834259308599),(42,100953238713362108937527310),(43,1941675),(45,1794172),(46,76170370280914671773614128),(48,11437499269896189689875),(49,1117024664419754118),(50,96723363845181756778397728),(51,569518308734706944349917413398),(52,936862535705043083),(53,3394610782210772647950),(55,72845898136035275971076235),(56,66497856833785376934101137),(59,6899897523071393882256),(60,1859771),(61,9298276011422801903648),(64,47834259308566),(67,139104932995265),(70,614090803521155609590000640032),(73,614090802672497257325397401632),(76,981884784526180375),(77,1042382087327481035551121268758),(78,1085463728604979335),(83,9150422813657874776121),(85,51513385890564640539829160175129067542),(86,117659959230615),(87,1135039612752101545),(89,72844680538322124993282214),(90,7969682573058819367055),(91,837765194310082592),(94,837760799686606894),(95,14315236417676849315872),(98,7563957791725995540616),(99,157240296472590),(101,56826829551951518652948248394123624463),(102,33),(103,2398324453952643661847),(105,4612095889977903415318),(106,8892172917275247042606),(107,4243215056099166773280),(108,544759510679549847462585925770),(114,1121523314097201198),(116,7464223873909382567510261274902572),(120,4611978784842451255321),(121,1040449725315358862),(122,819718358127042586),(124,118761685672083),(126,1139547611030405301),(127,86743822051025619362488346),(128,69955653855569445169670854628402978838),(129,4462664967887481000125215976611985),(133,4462657536921223530864991035064458),(135,9150404765725200179232),(136,72846303995931744575815833),(138,1414163272303001611),(139,1135039612752240809),(140,968387731620216967),(141,136354878382214),(144,163354313536522035960517582520910491099150),(146,981868287690989591),(147,8892123343588780605472),(150,11437373171306787553299),(157,1080977168387498039),(158,8486434621845811880075),(159,118207768879242),(161,8523382168583600005267),(164,2213875032562933694490),(165,9187460451637516640371),(166,968382784086392978),(167,2332702429154313579237805771718682),(168,396364601266274326),(169,9297667955645594591264),(170,562998336295469085),(171,1441249191900151840),(172,9150666051479267237934),(173,127008090284239),(174,1121523315238363340),(177,4464634533977927385120),(179,114859537981668596111482906),(181,534855082932946762949941444752),(184,1585333595462623264),(185,224851805790218),(188,34760380859587025602609174),(194,61964384938171274156474513),(195,85232590958001442349342730),(202,106696226800973937059004448),(203,3383607),(204,4169342507561641214001),(206,2454453839877118476933249043267606),(207,9150404801458388541468),(208,136354006147224),(209,1121528813870309583),(210,2250764014361141116938),(211,36574249204355436173074464),(212,8006855318471955570823),(213,8855274924974552252467),(215,1135026966689980494),(218,1040455770481967273),(219,34759827421229969580310534),(220,307043284812056744912532799513),(225,1414166021082071069),(227,842268247806033966),(228,72542633564357355266506770),(229,34760380859587575962779680),(230,614090803558139171936910303347),(231,9187577559523090161840),(232,9298280541963484004467),(233,36574249060222102464053273),(234,8523233532201898729587),(236,284753715308118463230851039238),(237,299616248522722925113529073690),(238,7018337719604722214572609562214426),(239,50033148010510),(240,777461103686875206525452165166),(241,20106906165914918995887324693736341510),(242,4169378527561963143185),(246,3394610782210772672534),(247,8892199941068812935214),(248,13024225557238151340058),(249,932347389729431687),(251,111234457600773039487164461),(252,222104838832168),(253,8892366574258851537069),(258,74962256293696170202882163),(259,31131758528153741401669642),(263,8855432564711244300430),(265,576916632556178036795283791910),(269,1842020077893992458),(270,1040455771018895529),(271,100617059360889),(274,1040455773166428295),(275,284757040001736913736574386186),(278,9187514493733734596722),(281,62266394842966820676886560),(286,4192975678860342424932223391143930295453319200),(288,1288079526508888075),(289,981897980947316763),(290,128102769434758),(292,960732746783178471124440047654),(293,8855473096551423475744),(294,65893541263720377226027040),(296,46007469079080659208399233069571291445423653823321782456112373687546700248920776731901962),(298,50031738748942),(300,1085497266796888209),(301,27505977125925393012965382),(306,1342132616232787978),(308,562998336295403549),(309,4132561606655254863912),(311,16644751449),(312,98967926169768),(313,2398328957551801221134),(314,4422095188154644040071282854314016),(315,9187518998982964994201),(317,1121528813870252205),(318,837770147750289523),(321,12482994203),(324,43435876941838),(326,68457574539828333474201179649470447622),(327,623994624923087333194286334091),(328,11142342363015744405542),(329,6491118808599484406086204083363854),(337,62128313147424),(338,1085494517749325969),(339,37783174906860529969905696),(340,34759974986177008128753690),(343,34155991687204313244106766),(345,708177872841491424612241301536),(346,981890284365807643),(348,136904768676044),(350,35737282281489),(353,37783175123036610887082016),(354,1135012671697158205),(355,97318390079534),(357,508942495779250208),(359,1085485721588998279),(361,1693481561117065304),(363,623997044287575754777027838067),(364,1121528812326477993),(366,1400667316559282190),(367,76170369979149855561834528),(368,8892127860381943603232),(370,343034868308528484807247923300775426785306),(371,113259563843727),(374,6368825186185023938097789209231366),(376,6775032937433012173441520281845787),(377,1121528813870227632),(380,106394770266964405961097232),(382,8043748803866770071667),(383,5800994477726347653479185850236946),(384,9298239912798270644256),(385,118209782390931),(386,100617462112370),(388,86447494099214436525146126),(389,69521204589650608743833750),(390,100617327632498),(391,37783396384898398227456032),(392,819754100241612915),(394,8043618171435868438560),(396,69823804979453883109982376),(397,1040449725315268631),(398,106394622638951579131764768),(401,6287799533827022899667315317899304),(403,3209985700643714891790),(412,14020088512500852285500),(418,34155548983360943664037937),(419,9298239979319126777888),(420,2515298592807847370516298067247153),(421,76171182054774997525921880),(422,960738189163255253375413248032),(424,4612194975767178207264),(426,127005875363863),(430,827030392371237285666316615697),(431,1040432130980839450),(437,1080969475833340048),(438,95662813478938),(441,2398342472750273396758),(445,614074481251185410437558829079),(447,75264524642109965081100456),(453,6174662673),(466,1842040971433844776),(469,127008023109721),(470,37478951172067865624117276),(472,12987642854858214481952),(474,4464621016580431929376),(477,9187564043225508986995),(478,118210050842771),(479,5030631855191235327246594361122848),(480,100617461899411),(482,355820107911782432),(483,8855364999164310536224),(484,623997044324473749823011897524),(485,508950192964624416),(488,127005875388462),(489,37782289526198685497819162),(490,113809185431598),(491,123323420500377219753050141),(492,1441187618644951072),(493,193521630511121),(494,13872514559911175979096),(497,1085484072322023622),(500,9187559531379611328665),(506,1010260021163242775189194899466),(510,8043708243432174190624),(512,12027736552154121953286),(513,132503030603822),(514,292760367212527630),(515,508942495175147534),(520,8523377660581765038215),(525,981902925864427635),(534,4169432585602509176864),(535,517290344743233387603466977292448157933625),(536,7969961764346053001242),(537,594267440659900176538755268723),(539,105562780868657),(540,128103306305670),(541,9335174030107010637969),(542,9150449853955188408377),(543,1499200),(547,27506161805062804009533446),(554,66527433523256),(562,9150666030035837517881),(564,72846304045475188767637681),(568,8523364152535823220878),(570,14026473504),(572,132505983983792),(574,105557143191584),(575,9187564032779745616045),(579,104584702257691367991533587),(584,66499000698579723998519450),(585,6107389981),(601,9187523502031762809013),(605,8486488680436113793171),(606,1121528814205788361),(607,1015922),(609,76171514199764864320528555),(610,132503030833198),(611,1085468127255666827),(612,508942496047562769),(614,117112015798416),(615,9187514494833447780466),(617,569518312461471699435135221875),(621,100949475293838794884833294),(623,544998782937718813),(626,3431504264862177091594),(628,118211795902578),(630,120410819158130),(632,117112149532786),(635,2765619114075860979391772768236775427145211936),(636,981902380739747955),(639,981901281160478835),(640,981902380672106611),(644,7504798598752878630140239046606888),(647,1135043459901522009),(649,15975173128199684227086),(652,837770147146129523),(653,2066283061724913549334),(656,9187564043225508741272),(657,932341891634405515),(658,86446239810705904330080278),(669,69823509831548704830636170),(670,72544072590571531473723507),(683,72846525428928117323718822),(690,36271058496239748084465688),(697,136903761952921),(698,2535598340524442603861469882122289),(708,4462672394016633341968360865579150),(710,15053047625036465766440),(725,139103053766856),(727,968387732693991562),(728,121510733349021),(730,139103053611165),(734,138553297944732),(735,767611684168065468537604784168),(736,8523391177432659263695),(739,139104932921458),(740,193520221224992),(741,193520221159456),(742,193519952724000),(744,13209463093723271061542),(745,2454453839877118603034038609641498),(746,1139543210769096880),(751,891425031574052344718489354278),(752,119310837670039),(759,2535600817008984088925786398326816),(762,41210936123061253877660359395440779290),(763,6490532023206920968054703158140934),(765,103916399558813),(768,74962256293718162583183475),(776,12987070844371237863453),(777,562999987039330336),(779,12147884065),(781,9150666051479267508390),(784,37783101318056363772248104),(787,7383589410300383460056998363881504),(791,972895731106128019),(792,2515298591900968538362939084898332),(793,119859249913883),(794,50032745381907),(795,981904030141407347),(800,66498779238556251163148428),(803,1657386792259289136),(805,9187564036076602826866),(806,1121523312553697395),(808,596758433233301089616807788576),(817,100957481194278136622710854),(821,16443531378),(822,1135026965348057115),(823,8043428983966091583535),(824,981898531509198990),(825,1121514517198987417),(827,15235178610),(828,9335174030109829619916),(829,75264118755188602257924300),(830,3283862732437419278342),(838,503638508511097501599067267999990800597032),(839,309521584070553915114385768480),(842,136905641074802),(843,136905640812658),(847,1135041810500321395),(848,69823509831548701609443443),(853,1693419988130267224),(854,1693419988130267192),(855,1693419988130136120),(856,1693419987324829752),(864,33853797224876791600390188),(867,1794162),(868,1532018),(870,138553096355955),(872,1085494516071653490),(875,1711436585663037532),(876,1711436585663037500),(878,1711436585126035516),(879,9187518993482789290065),(880,616567892894593469984590135438),(881,11806461178467179749408),(883,1080977167783157775),(885,424),(886,563016481593196636),(887,66497856761726133561598091),(888,68727262249052),(889,66497856869814173953056908),(892,1441187618913386528),(893,9187564043226314358990),(894,34155991687204313848209440),(895,4612231004564197179424),(896,213856219643910),(897,8486466158039661658246),(898,216055242899462),(899,972895730972352647),(900,213308745809960),(901,34456525915544702910005266),(902,222652312666118),(903,224851335921670),(904,224853617901608),(906,1121523315976364201),(907,539798077934638229733209538574),(908,3547451),(909,413),(911,76473708761179823164465352),(916,25993897478173524536410118),(922,3350811),(923,66526292607008),(924,104576695600647841765367834),(925,11437801047356919398438),(926,3383583),(930,43433863675930),(932,4132561606655254822952),(934,432),(938,3186983),(940,58030837683970552075911182),(941,3186987),(944,3350827),(946,72845455409661261185933454),(949,3547439),(950,139104932790485),(951,3186995),(956,3449143),(958,3547447),(959,36573400636101000828477472),(961,3383611),(962,3416379),(967,11806479192865622130736),(970,4464621020428722692128),(971,1657437920154157104),(973,3547457),(974,118209782341767),(977,3318087),(980,224306009833544),(981,3318091),(983,3318099),(985,3187019),(989,562985691509047338),(990,3481935),(991,3514703),(994,3187027),(995,48383813435409),(997,3383639),(998,34760011924705551143452694),(999,34760011924706101771370518),(1000,3514711),(1002,9187564032779745624237),(1003,3383643),(1005,3514715),(1007,37480131907821365445066780),(1009,68725584363552),(1011,8043748803868984664179),(1015,68725584298016),(1017,1022601344229814078840305811543),(1020,3449191),(1021,3481959),(1025,1657386792527601681),(1029,103915594293390),(1030,463901001343385614),(1034,3416435),(1035,3449203),(1039,75264524642109966758838415),(1043,927844335696650318),(1046,1441187618846343197),(1047,1585329197416046624),(1049,75264524642104469267742834),(1050,35738154893344),(1055,1135039612819210412),(1057,420),(1058,8486488679886492393677),(1060,10552240221737351307296),(1063,1085495068377948360),(1066,981898531508961418),(1068,127005875363891),(1077,132503232192558),(1079,6899906537418346700947),(1087,6369444173129812637842476311650351),(1098,1135043460169924701),(1100,136901748514982),(1101,1504264403250921542),(1107,117659959230487),(1116,1080977173152145472),(1121,1121528813870080169),(1130,127005875298350),(1133,856730677555863171585989828686),(1138,76171514199764864320585902),(1141,2072666),(1145,8560329705972183736494),(1146,614088083290492036487918715022),(1166,119854485659731),(1174,954879131560116373),(1175,35738154827808),(1178,1288079525166710806),(1179,86447346669393527330840598),(1181,3449209),(1182,1080966170586767418),(1183,72846304009446391815987376),(1184,119311441690777),(1185,13872514559911175979064),(1186,4464634531778367258656),(1187,193519952724033),(1193,66528238829624),(1194,6174670880),(1196,5906235424),(1201,9150666051479267770566),(1204,1040449725315334286),(1205,977397681265098894),(1206,62129386946608),(1207,116562259992721),(1209,3547423),(1210,4575283473772280610860),(1211,11142297321521979711530),(1212,11806425149669892284448),(1214,428),(1216,114363101986887),(1217,96722109214379864847237176),(1218,824191721117319194),(1219,1121528812326428718),(1220,1288079525166710798),(1222,36574175408367542557081632),(1223,124523824041323385426673696),(1224,11437526296992653131814),(1230,1080983769819512859),(1231,157233853964302),(1233,10469515297),(1234,1918668573440794230794),(1235,43433863675926),(1236,1044962122311065775),(1237,136355549855849),(1238,136904768675993),(1240,842267148361449518),(1241,11585118278275161350194),(1242,3514721),(1248,616566985867709920896671506464),(1249,136905372663977),(1251,102814874558598),(1252,3394610785512663367712),(1254,1040449725382910154),(1257,3481903),(1260,3210102802481504583694),(1263,2147663886),(1264,9298244508217119465614),(1265,10551929455768729026589),(1268,1117010367546597430),(1270,3416445),(1271,3514655),(1272,136905573982361),(1275,15054128499941211496480),(1276,56826413423925238221193362),(1278,3394597262067920928800),(1279,986407080079843475),(1281,103367400792108542871592982),(1282,4169360520860974448654),(1283,3416411),(1284,34760011924706101771681818),(1286,108203104070562660382826534),(1288,960756330244797690802749276192),(1289,6174736416),(1290,1040432130981970062),(1291,8523377664984039940300),(1292,30790016974870),(1293,68723839205405),(1294,27506161805062804009533455),(1295,864793938631483456),(1296,138548934615101),(1298,842269899086766219),(1299,11677589519),(1300,396360749821411350),(1301,972895731307700371),(1304,1121528813870358728),(1305,1035930179346415643),(1307,1572897),(1308,132505715417264),(1309,8855414550312466382990),(1310,3481969),(1312,8043753311868605218931),(1315,76171477306276163790143656),(1317,968374537145081902),(1318,62128313196576),(1319,1080983771161509969),(1320,1918659564040838266886),(1321,931039717331005828323848421448),(1322,13208332681418425950255),(1323,105561236906039),(1324,136352327213111),(1326,13651153631026661179442),(1327,837765749099577482),(1330,132505379938511),(1333,11807033205447031390240),(1335,11585073225236054728730),(1336,96768432914478),(1337,32438948806682),(1338,1085481323139809415),(1339,1103481976277581939),(1340,927847080649941007),(1341,2147696662),(1342,8523377665534265466995),(1343,11806208973589042167833),(1345,12282150963),(1346,1040432130646196270),(1348,569508639874179046496250413171),(1350,118211594215559),(1351,121510599155912),(1354,76171514195260711850270835),(1363,132504104468526),(1364,3394610782210772647958),(1365,414375148330893334),(1368,563016481593032760),(1369,32989308665882),(1371,68725584314442),(1373,2066283061724913516558),(1376,1121528813870252208),(1377,26391433527334),(1379,414381199336103968),(1380,9298280541963484373200),(1383,463901001410535438),(1384,396360749821411342),(1385,1135039612819472588),(1387,1040449725517127830),(1388,1558314196654440474),(1389,69520097640894297032425587),(1390,940872213068901044927098134600),(1391,50032946708506),(1392,2878034390303264292870),(1393,1657386792527921231),(1394,1085494518957400233),(1395,1585333594590093344),(1396,1441187618644951069),(1397,7600923335263932358715),(1401,96722588789153246367678496),(1402,106394622792125097779626016),(1403,106115422724249),(1406,517946946456313882),(1408,871585959134110393705593700384),(1412,50031738748950),(1413,8486475169637500305608),(1414,8486466158589753508040),(1417,1288077325875019802),(1419,132504104444049),(1420,1040455773166362759),(1421,136904701575337),(1422,9187559539076192723097),(1423,8560329705974331457736),(1424,851280397144834163),(1426,9298276019114752237646),(1428,1585317101915709472),(1429,1558296054712582203),(1430,7464233779847732961745848897241160),(1431,517964540790104090),(1432,1085497266327126161),(1433,136905573965977),(1434,1396163716999209010),(1435,73752592536779443454320793),(1438,7708172341677995272725498113253427),(1440,6125540257300004097690147737665578),(1442,224854087524358),(1443,96718234826095207838384153),(1444,1504334222239252494),(1445,15090724729618744590346),(1446,11806479192865622130720),(1447,37783175023954670305673230),(1448,35737886392352),(1450,4362567736),(1451,136903694655602),(1452,11806425149670160719904),(1454,1135041810433212531),(1457,8486466158589753491595),(1458,517946396431958042),(1459,1585329197415661585),(1460,1585335794418778144),(1462,409860005374984217),(1463,33853797224871843798065196),(1464,1117024663345430617),(1468,1585329197147611168),(1470,30830486416546749686562822),(1471,75264524642109967228846280),(1472,50029926785038),(1474,544757697290793403921059741836),(1475,1117010367815032890),(1478,136904768397426),(1480,1135044010865754227),(1481,1085494518957662409),(1482,1121523315976626377),(1483,1085495067505336465),(1484,972895730301067417),(1485,1504253408134668358),(1486,1135039612752363721),(1487,846853145309220565352855535686),(1489,981904029939548275),(1490,63779392602162),(1491,1842002485707882502),(1492,1711436585662898236),(1493,1504246261309030447),(1494,1103501769634365555),(1496,8043645190834743615543),(1497,127008761258150),(1498,1040450275608289415),(1499,118209782112370),(1500,13577312604387119996975),(1502,562985691509030944),(1505,37783101245992172194791473),(1506,981886985562406939),(1507,224308761436232),(1508,950359589014364275),(1510,544971292731113504),(1511,1697298636805591089158),(1512,13651113095329265180691),(1513,8560329705972183711912),(1514,1540294300318351379),(1515,132505379938449),(1516,136903762043084),(1517,1121523315976560841),(1518,8560329705974532849870),(1519,136905372786904),(1520,136905372664009),(1521,1855545174051389472),(1522,37782289463144991978422286),(1523,103371201177185291808202822),(1524,11806479192865622065184),(1525,139104932921525),(1526,3320756248072293531654),(1527,111229698818183583326920775),(1528,1612416766616059942),(1529,108208048433055081739894822),(1533,139100905865373),(1534,1117012560395837527),(1538,4464621020978478514208),(1540,1135039612752437449),(1541,132504104607790),(1542,14020088512500852293692),(1543,128104447197230),(1544,4464634533977860276256),(1546,1044962122311327951),(1552,9187564044322335940742),(1553,1139547611365736648),(1554,136904768684149),(1557,114363102224523),(1558,13356163207),(1561,1842034374364004401),(1562,1288077325875019790),(1565,115458788237401),(1568,9298280541962209190092),(1571,1135039612819472587),(1572,9335174030109896728768),(1573,1085463728873414795),(1574,8486322025807343861928),(1577,1040455772629557383),(1581,1040449725315375251),(1583,12765664863547799822362),(1587,1085462629361762350),(1591,12618090910408166268998),(1593,119861331747017),(1595,139104932790453),(1599,1121528813870399686),(1603,8597218666330316988586),(1605,111611974123661),(1609,1135007172125237302),(1610,11806479223652350337056),(1611,114859759342597481028821024),(1612,1747432393037717551),(1613,222657211752454),(1615,1819489987075645487),(1617,1085463729074946190),(1618,932356186829086859),(1621,2878034390303264333830),(1627,3506241),(1629,1040428282691272873),(1630,106115557187752),(1633,1040448076048335047),(1635,15975704609030874193934),(1637,113811198722191),(1639,972895730300936330),(1640,1558357077675171922),(1641,127005875372078),(1642,98416425255046),(1643,130304208887976),(1646,127005875363990),(1649,1040455773166624934),(1650,69823804979453883109982342),(1651,576949579437753854169768378502),(1654,11437499272096421175334),(1656,75264524664630714949877934),(1659,127008760782983),(1660,515041091275998237371667669128),(1662,35738087718941),(1663,1135039611141693582),(1664,1121528813870399654),(1666,121510666264714),(1667,1859699),(1671,113259361722383),(1672,100616656707630),(1674,1540279456911474743),(1675,12886081569),(1676,86445796998759650079014934),(1680,12765664862997775466555),(1683,224306345377817),(1684,8523413693231168536710),(1686,12766061192959392145467),(1687,131955220938833),(1688,138548934844507),(1689,102815948431406),(1691,1117012564556595289),(1692,127558852501670),(1693,837755298839748666),(1695,138553096110173),(1698,936862535235281035),(1700,56826413423925238221193367),(1701,106115422920864),(1702,842269348727054478),(1704,127005875372207),(1710,1121514518407086261),(1714,932345739991900206),(1717,1121523315976298665),(1723,6863013053119621095596),(1724,106114617516192),(1727,74962256293718160435380270),(1729,1040455772025577647),(1730,14362542169),(1731,117657945956491),(1740,1135044011469701289),(1742,9335174030110903435477),(1745,1080977172481056822),(1750,119311374590104),(1751,23575750664013640577925126),(1753,100617059221639),(1764,8486470661086043488339),(1766,12765664862997775466522),(1769,569518312424582741825109966982),(1771,132503030800430),(1774,9335174030110903369933),(1775,136904768463029),(1777,1121523862846480534),(1782,1135039612819472525),(1783,76473745654651475627057297),(1786,3357676757270472687630),(1788,3506368),(1790,62871780364736984255660168),(1797,842273747646120104),(1798,106115422871725),(1802,6899906541816393212058),(1804,8560329705974331482318),(1808,9150512907648506642489),(1811,16711819465),(1819,563016481593065532),(1821,1040437628540108969),(1825,8486430115490425069607),(1827,66526628151328),(1835,8523382166934332252302),(1842,1396163716999208998),(1843,6125438744705404038538038238920710),(1846,1040445325121503367),(1851,224306345467980),(1853,12322888959833724805134),(1854,8744693534779314937998),(1856,1288055334098911249),(1857,10552519497144875737120),(1858,222659493994568),(1862,12080971821),(1864,74962256293718159898493070),(1871,4612104892776360001542),(1878,4132561611054912176177),(1879,213858971246598),(1880,136905574195431),(1881,3408064),(1888,1085494515534741673),(1890,213858702778378),(1892,1819479541178261514),(1895,2176950012070290743302),(1896,2914878330061172637728),(1897,9335174032310597722319),(1898,222654258888719),(1899,1318502717786347765770225310580742),(1900,2029376059480614297610),(1901,1842015682263474191),(1902,160950038866115298091547713542),(1903,195614173428622344027323498511),(1910,4612194960923368480800),(1911,10551947481162623344672),(1912,93469629595694),(1913,1288129554824822810),(1918,100063678832697),(1919,19646963250823611354791942),(1920,932341891634348167),(1921,96768164479022),(1922,12214525975),(1923,792727003308638254),(1924,96768433111086),(1925,932347939015188526),(1929,13824811023),(1931,1121528813870096557),(1933,1121528812594897041),(1936,2140020494574620327942),(1937,132504104697902),(1946,1121528812259319953),(1949,508942496047685664),(1952,3431445719713805582342),(1962,1080983767806246939),(1963,1950108668578209806),(1965,138542827675707),(1969,15975704552955713871886),(1971,2072690),(1973,4612095881731566329888),(1974,19647221518752543628550150),(1978,1288147144863383566),(1979,14361747479),(1980,981902378725490711),(1987,4612104892779514535976),(1991,1121528812863652044),(1994,28110882991803498058055720),(1995,1121528812796190873),(1997,4464621008333423632416),(2002,131945757810735),(2003,13872496536164938293303),(2006,16107814993),(2011,16913219677),(2031,927843781712404495),(2034,157234122432534),(2061,1135020366264770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281c141835f03b9 0x28dc05b80411d66 0x158c5b7404191f6 0x2d4455886ad074e) (w 0x208c43680a7106a 0x29e46286810e36 0x22c4490839914dd 0x21644d940b791ae)) (q (w 0x4de49a873f0f0a 0x76a141c2310645 0xd5409b42878732 0xc4e03e831a826f) (w 0x2cbc0958f411b99 0x224047896911de 0x9543ed811d00fa 0xc6e0c1897d1612))) (q (q (w 0x31ba190c04111c1 0xd7c3e88183170e 0x338c1f988ef12fa 0x3621aac2211b06) (w 0x23d46a280730172 0x103450b893f0b82 0x2e1c0d340738982 0x214c5fd807311de)) (q (w 0x231426f82bd110a 0xd5444e8ae5116a 0x23ba039cd070642 0x1f40448969044e) (w 0xc6c03940b9823a 0xc841aa889d0082 0x11d449f40739a0e 0x9d40ad84690a92)))) (q (q (q (w 0x1cc4708d070bae 0xeac47740418082 0x10602086cc80e7 0x366584831304a9) (w 0xc4e7b581371139 0x22fc18dc8d1122a 0xdde0208f6686ab 0xfcc489804d1159)) (q (w 0xde65c38b68809b 0x19521aac37706a9 0x17b453283e308de 0x1ac42b489410556) (w 0x1e6c49d886d07b2 0x5543f887e9001e 0x228421e854916d2 0x3e45a88c5118e))) (q (q (w 0x37d4268813f15ad 0x684227844300fa 0x56c50b89cd093a 0x4745144155881a) (w 0x128453284e915ae 0x60c0ad854902aa 0x1040ad840d001e 0x3e1aa832106ee)) (q (w 0x2cd47d382370e15 0x1df449d83a707b2 0x1dfc0be868b0f36 0x174c60887f10fd2) (w 0x23bc5c383790b32 0x231c450843d118a 0xd541bb8041116a 0x68628782e482ab))))) (q (q (q (q (w 0x281c595889515b2 0x1f422189890e7e 0x8de0c1849d092e 0x8da0d0c1a11241) (w 0x235a026c183009a 0x13445188d9061e 0x5541aa88ef06ee 0x1360208321001e)) (q (w 0x684456813301a5 0x154451441a18306 0x68445188d70266 0x5540c1804d0942) (w 0xddc020800f11de 0x84a007c8fb06aa 0x338c60a85490406 0x28dc007404182b6))) (q (q (w 0x2274178835e801f 0xed44aa89ef0f7e 0x23042538a4d12fa 0x13645d88b7118a) (w 0xdb20aac35f1139 0x18d20d0c183040a 0x1ca43d982138892 0xd9c1ca82270e12)) (q (w 0x224047836906c6 0xb2c79d8b0915be 0x239c102889d080e 0xcd42eb81a111c6) (w 0x60c3a241a18306 0x552102c89d11c2 0x50466e41558e8a 0x1cdc69b889d11de)))) (q (q (q (w 0x129c11bca4d076a 0x68446e890111fa 0xd22026c00f009a 0x20d450c87ef05de) (w 0x15642538bcd06f6 0x2314450843d1182 0x3b620d0c3c7116e 0xe541c98045057e)) (q (w 0x29cc76882551612 0x22c448c82f51566 0x147402742e58306 0x150c53e810309fe) (w 0x3c487404f83ce 0x1a945e884468207 0x134444d897515c6 0xaec2a2854307e6))) (q (q (w 0x2054048811d11de 0x15644c687bf1012 0x255439b85490aba 0x1c6c75982551612) (w 0x40c2538a4d12fa 0x79e00782e50d9e 0x79c4be87db03b9 0x1fc27241dd8306)) (q (w 0x215c160827303ca 0x47453e85b5009e 0x23bc47485490aba 0x146c438839115d6) (w 0x76c3ca8287180a 0x229471082f503a6 0x60c0ee88e311ce 0x1fe007804d0342)))))) (q (q (q (q (q (w 0x4740d0c391009d 0x260c477885b0b26 0x152469b8a19106a 0x1e543cd82c112aa) (w 0x129c52682f506b6 0x23f4454874d179a 0x1fc46e88bb1202 0x552026c00f009a)) (q (w 0x12d44c7407f8306 0x2e444e41d38582 0x15240ad8b868173 0x2c241af80b883b7) (w 0x60c24085d704aa 0x23ec45f804d0173 0x231421e8c0483bb 0x56c2a480d903cb))) (q (q (w 0x13424085d704ea 0x79206cc10303ba 0x1cc60241e583b6 0x23f4454879506b6) (w 0x13400780d91202 0x1364688a3703ba 0x1ce473807f1189 0x25544b987bf05e1)) (q (w 0x5543a6897d149a 0x84c76a407f894e 0xd9c1ca81f90f56 0xb2c79d808906c6) (w 0x9541af8adf113a 0x1cc03f88b70486 0x240411b88dc80e7 0x22b2039c073149e)))) (q (q (q (w 0x40c03989130276 0xfcc5cd407f801e 0xe641cb85450fbe 0x15742ac88ef023a) (w 0xdcc41a87bf0a92 0x25f4526879512aa 0x22a4527835b1176 0x1cc03f88dd1202)) (q (w 0x12fa039c103001e 0x23ec02688bf0626 0x14ec004814680ff 0x284208896901e6) (w 0x3ce4f48c0481b3 0x28ec08e80a509ed 0x10342a480d9033a 0x2274457891902b6))) (q (q (w 0x2dc42fa40938126 0x3c232809311de 0x60c03f8073009a 0x3bf4602400f917e) (w 0x3ca026c15b0a92 0x1344778efd0f2a 0x1fc039800f1226 0x3e51b88d111f6)) (q (w 0x1efc0bf817b04a1 0x1d343b589df12fa 0xa243a282ad0562 0x168c2e5404d95ce) (w 0x349c4fb40738946 0x1cc1b0871100ff 0xb142d38e368127 0x23a206cc8c7110a))))) (q (q (q (q (w 0x13638d87e5009a 0x38dc36c85a30e91 0x1341cc8681192a 0x1e6c14982b1055a) (w 0x1c6c418874d0ed6 0x3abc1a68bbc809b 0x13404a808f11d2 0x2e1a026c74d0f36)) (q (w 0xd72081c54913fe 0x25f44ac89730f7e 0x2054026413b8e9a 0x2f42026c7451d66) (w 0x1ea453d80df0d06 0x1c243888eaf0e02 0x23c0448395102a 0xd8c1b384ad0962))) (q (q (w 0xed42038f3b1d66 0x129c1da419d8596 0x1a9c21788b283bb 0xafc19141e786b6) (w 0xa5a109c3950726 0x39da10ac2150092 0x2443f28b4500e6 0x277c0a8871b14f6)) (q (w 0xaec15f8ede82a3 0x2e7a11bced113be 0x327c3e28e85083a 0xd8c3e8859f1932) (w 0x2d5465b8bbd0dfe 0x9462a883990e6e 0x78a04dc1330135 0xc220f1c17b0122)))) (q (q (q (w 0x244c71b88e9012a 0x27bc1558d51113a 0xb14143c97d125e 0xb062c9800f0d86) (w 0x231446084a71c8d 0x278c44b4309916e 0x27bc509817113d2 0x23bc38d897d0fca)) (q (w 0x2dc71b88b2861f 0x1c640cf817514de 0x1a3a05bc74d106a 0x22b4489891506b6) (w 0xc3c5c985ab058a 0x3c2c98d07117e 0x78c441419f8582 0x277c68c88971112))) (q (q (w 0x151408e8fe514f6 0x2da0f1c97d13de 0x78c20585ab058a 0xc3c3f285c90a92) (w 0xb040cf83090e36 0x67e2c9800f0bae 0x1c6c3f281711225 0x78e6838b9311de)) (q (w 0x102c57a856d1731 0x5c418e89188583 0x1f9416088ef061f 0x16c40f1807b0e36) (w 0x164c007819f0b66 0x1b0c06c419f946e 0x3a0f1c00f118a 0x13480d42c18d86))))))) (q (q (q (q (q (q (w 0x354444e89130bae 0xb14143892f0556 0x3c2bc81e30582 0x1bbc00541e38c72) (w 0x40c4298391176a 0x284c1c58e370a92 0xa1e462815502de 0x134401e818714b9)) (q (w 0x40c61d8bb50016 0x1cd43ff8a530a92 0x5041438bc71d0a 0x1a040cd85790bae) (w 0x205c38d882302aa 0x2c7a01ec8c51086 0x29c01e8b8705a6 0x26d44118c9515ce))) (q (q (w 0x32dc340871b0f36 0x22dc46288c70e9a 0x341c36186390bae 0x29e29f834e807b) (w 0x40e50a805f14bd 0x2a422b82d51661 0x16442ab810300b2 0x360c10f816f014e)) (q (w 0x166683822506be 0x13647085d70099 0x244c02680591139 0x67c36186390af2) (w 0x39dc4fb4059801e 0x5fc0dd8b4b030f 0x24840aa815100e6 0x27bc38d87e511ce)))) (q (q (q (w 0x30b420a422592fa 0x894026889d1b06 0x18e42bc805911de 0x78c01e8d070d86) (w 0x2e7201ec00f033e 0xf45c986051c32 0xf6683800f0d86 0x22c444b82f50385)) (q (w 0x1b8c649404d918a 0x1e4416280d9016e 0x1d3438c804d0e36 0x166254813a809b) (w 0x1e4400786c300c9 0x230201ec03d0e36 0x1d6205bc8b703ba 0x238a06cc0951f4a))) (q (q (w 0x2dc06c813b833a 0x341c0e6889d1226 0x1b0c46340b7807a 0x2f3437182bf1f0e) (w 0x2304450830915ce 0x1c6c3f28791116e 0x3abc3a285be81b3 0x4bc11887090eaa)) (q (w 0xdcc67683950726 0x11940d58bcd0dc6 0x1c6c3c888e3115e 0x2e6a0cec8430ef2) (w 0x1f7a0cfc46717de 0x1340f3819b169a 0x2934285819f0d86 0x3c2bc8ae7105e))))) (q (q (q (q (w 0x20243f287911a0e 0x25f43df871b1062 0x84a026c5d7033a 0xefc5aa83d905ea) (w 0x1e440268e21114a 0x67442187790e36 0x2dc48980d90bae 0xf651b800f007a)) (q (w 0x2b9c3d4855913ed 0xf4468404d80e6 0xac0a1800a807b 0x109475640b798a6) (w 0x2ef42cf86ab0db2 0x208c48a83990d02 0x1b0c230871b1062 0x18e42a8873702e2))) (q (q (w 0x244c45f871b0fca 0x341c01e80b711de 0x1a1436040d9801e 0x1b8c4a9845504ce) (w 0x228421e8959179a 0x1020a1c5d703b6 0x22b2020c8ad06b6 0x10447785510136)) (q (w 0x3640a188431a0e 0x18e4489874d0f36 0x13542984041807a 0x12c424e87df07e6) (w 0x5c42a88be30942 0x1f4438d87e50e6e 0xe5c03e80d992fa 0x244c45f8eed0eb2)))) (q (q (q (w 0x243c44e82b71e76 0x23bc0078579039a 0x341c01e80410c02 0x5c60f288c08287) (w 0x6645f48cfd01b1 0x1e442bc8e570a06 0x227206cc7370e36 0x36403e80a1080e)) (q (w 0x3cc0e9836310a2 0x210c2a8809b115e 0x50c0b889130e36 0x3c020860111de) (w 0x2a01ec03d1a0e 0x26e11080418a32 0xf64688a370079 0x5d41cb81491059))) (q (q (w 0x3a06cc71b0f22 0x702007c03d0d8e 0x3b6c53d403d825e 0x4bc5d340f393be) (w 0xf2c48c40f381e6 0x3db4149414391ce 0x28472b4171837e 0x23ec2498890833b)) (q (w 0x4746d9889c833f 0x244c58480351dde 0x25f44f788fb11c2 0x9bc12689128357) (w 0x6ae00781aa8387 0x6ac454810f1149 0x23ea0d5c6c3117e 0x22fc4708335021e)))))) (q (q (q (q (q (w 0x73652c8834821f 0x43e0d586c3021d 0x1284207873711dd 0x1c7c22c849b093e) (w 0x1d620d5c00514ea 0x1f404f89890cde 0x22746fc89ef0356 0x3c489803503e6)) (q (w 0x27e45688bf021e 0x2274087c2470541 0xaac00e81268357 0x27c489835b179a) (w 0x36cc031409f8d86 0x24dc458889d023a 0x49e4be89ef0286 0x50e12181dd1339))) (q (q (w 0x4ee0a187450275 0x1cdc2a881a7149d 0x1e7401a414391de 0x4ec44e8143115a) (w 0x49e007809f024e 0x4ee48082e511cd 0x6fc5b2807d021d 0x80c00c82311d9e)) (q (w 0xaac1b98393072a 0x2f341ad86e31322 0xbd4046889d0276 0x1e4404f8127066a) (w 0x1de44be89ef0e36 0x32aa046c00f1086 0x2cbc690812b08be 0x22c0df410f8026)))) (q (q (q (w 0x2b9c2ac8b2c824f 0x4ee2538a4d105e 0x23ba046c08d117d 0x27c03187e70386) (w 0x18e456808d001e 0x18c1ad801d1809 0x1b0c04f8913121e 0x18e13586d8803b)) (q (w 0x1f5c4f68b3d1365 0xe643c887930f06 0x27e00e8914811b 0x168c1b1836700c5) (w 0x2ef437f88351062 0x1a0431c83990e36 0x18e45f809f1226 0x325436c85ef121d))) (q (q (w 0x2d3411a89130d02 0x20c448a8399177a 0x22fc031871b0f22 0x6aa00ec8d1003a) (w 0x108c56e40638556 0x20ba04fc5cb0b92 0x6ae253814385e2 0xd3a0e1ca650939)) (q (w 0x3d9c46341d3843e 0xafc15d8ed683b7 0x3d9a0eeced10116 0x22720f1c915003a) (w 0x79e00581e583e6 0xd4026800d0e1d 0xd41288d6483e7 0x2272109cbbd0556))))) (q (q (q (q (w 0xd40e9800d1dfe 0xd8c1b488750282 0x5ec4808bbd106a 0x26141cc818302fe) (w 0x78c00788bf0732 0x5fc3f281f283a7 0x90a0f9c71b02f6 0x60c48081f30426)) (q (w 0x23bc45f8399130a 0x78c00e800f03a6 0x1f8c2a48430801f 0x3c03d41d38b32) (w 0x2fa007c1e30d9e 0x22476a8701193e 0x1ee38d8791192a 0x123c22e804b17d9))) (q (q (w 0x74363404b9cf6 0x3fc0df400f801e 0x75c00788d0803b 0x19b43e3400f91a2) (w 0xfc205fc8e910ce 0x1c5a07fcbd91b3a 0x22740fa8d0f170a 0x80478b82c9135a)) (q (w 0x11dc155823b17d6 0xfbc1798ddd08e6 0x80c3018b9501fe 0x1bec366800f1a02) (w 0x80207fc00f1a0e 0x9ec15281d797d6 0x159c6ce41e38c06 0x180c0f18bd71c32)))) (q (q (q (w 0x34fc16289fc83c7 0x3fc0f186cc83e7 0x20ca07fc00f1a0e 0x2e140f942139386) (w 0x2b240fa8b8d0792 0xfbc56082ab1bda 0x15243018f6715a6 0x19ac5bf41f38426)) (q (w 0x84c0f9856f1d62 0x7ce0078f67173a 0x22fa109cbdf001d 0xbcc3cd82ab17d2) (w 0x2fc4a383f10fe2 0x133410985491812 0x3fc7b381f30942 0x2e3410040bf801e))) (q (q (w 0x3fc301827b054a 0x1ada0f9c0bf001e 0x2fc0f98bd70d2a 0x2fe007860301fe) (w 0x1c6c40484370c8d 0x34bc35e890f0bda 0x256207fc00f017e 0x3fc2a480bf1a5e)) (q (w 0x267415488e281ff 0x164c0d041f3949e 0x68608e888910e2 0x772109c0bf1f59) (w 0x752112c2550026 0x884011423198ee 0x21b409086308047 0x2902090c0951182)))))))) (q (q (q (q (q (q (q (w 0x1ef424683f30eda 0x77c0908eef0e86 0x14ac36785d70d46 0x6e2090c09504ee) (w 0x80443a88fd04be 0x31dc58d86cf0242 0x3e54216412184ee 0x157c2ad836506c2)) (q (w 0x9c37e82b704be 0x237447188710402 0x9dc63b8b1b0242 0x9c2f686bc804f) (w 0x9e63b81d5113a 0x4864ce86e715a1 0x5cc5a088070c4d 0x3f7c04a808910e2))) (q (q (w 0x2ee418f826d0a26 0x48415b897916b2 0x28f42928bd908b6 0x1fac3cd876b12e6) (w 0x15bc2a489470fe2 0x175c0138023113a 0x90c0ec4027866a 0x25642978bab11ba)) (q (w 0x149409581310f7e 0x486477897d13de 0x48444e80230461 0x13c4364023804e) (w 0x6f45fd811d0246 0x1efc2c98d3b05e2 0xf1c4be895513de 0x16a2013c8bb1142)))) (q (q (q (w 0x6ec090c7e10512 0x255411b80f30a16 0x2f140bf818312b2 0x77445641738c66) (w 0x2620dcc2550122 0xe442c9811d009e 0x2bf44aa8237111a 0x5cc0dc88a901b2)) (q (w 0x8c367860b004e 0x8c3268026809f 0x150c0688bac804f 0x19f4295811d0e52) (w 0x6fc045809103ba 0x25f44ac8a7b13de 0xfc422d802702e6 0x1b3c02786b50d32))) (q (q (w 0x84c011890f14fa 0x9e05f800f01fe 0x2bf44aa81a114f5 0x90c45280d916da) (w 0x8c01388dd116e 0x3c05f80ff0426 0xadc1e288e0804f 0x243c013889d009f)) (q (w 0x15244ac4027817e 0x2c4a013c213004e 0x22ec46088a10356 0x348450e82548133) (w 0x1f444f788a9090e 0x267207fc97d0fb6 0x26407f8b1302e6 0x1efc4f7871b0fca))))) (q (q (q (q (w 0x25642a7854b12fa 0x26413a88dc8133 0x84c011802711de 0x2fc2eb800f0d9e) (w 0x4dc5138b4e8047 0x129c48d88c10732 0xe640468af2804f 0x238c45b88e9035e)) (q (w 0x9e5278027011b 0x237204cc2bf07b1 0xe6445d408d811a 0x19b44ce8af30fde) (w 0x23438d81550f22 0xbd44d94027804e 0x129c38c88b711d2 0x368c52781f30e9a))) (q (q (w 0x22bc1cc8afc811b 0x3fe4ce891b1182 0x4de45d87ef118d 0x22cc336822514f5) (w 0x60c07a41739206 0xaec0978edc81eb 0x3b4411b8835057e 0xe6407a88a915fa)) (q (w 0x3d20b9c13702e6 0x5cc46e88e90732 0x9c04680ff026e 0x22da011c0bf0046) (w 0x107c3314027927a 0x129c1e9891a811b 0x293c01388e10306 0x2661ab809881eb)))) (q (q (q (w 0x245201ec0910079 0x23ec7b380f50fde 0x23ba011c0bf0046 0x34842c28db31b92) (w 0x1f6c08e8483113a 0x25f458482550e8a 0x2a0c53940bf8306 0x270c1008ca3048e)) (q (w 0x1f444e854918ee 0x9543a28959023a 0x60c47080bf1612 0x2fe366800f117e) (w 0x3d616c847f0401 0x59c04940ff8c96 0x1e144f687e506ca 0x1cfc39e867310f2))) (q (q (w 0x227404a8eef17ca 0x23bc2cc818301fe 0x4740f840ff91c2 0x34c0b3c5cb026f) (w 0x23bc26780ff0942 0x12fc1cc86130b32 0x8c05f88bf0306 0x34a05fc8fb001e)) (q (w 0x34e253882f026e 0x134c068825b05fd 0x27bc08e80130116 0x14ac4be8b0904aa) (w 0x1e7447088bf066a 0x3fe01188bf040a 0x39dc12583f718dd 0x4c095870f0f52)))))) (q (q (q (q (q (w 0x95456f8595008e 0x60c5638d211612 0x25f43e887db117e 0x2fc01180ff11de) (w 0x34c48740ff91f6 0x3d9c48a83990b32 0x2fc47088bf0306 0x195a05fc8fb01fe)) (q (w 0x3de403340d380ae 0x9c3f781da80cf 0xe5476440279176 0x2d9453781290e1a) (w 0x23844568eef0482 0x60c58482550026 0x1d3438c897d13de 0x3fe05f88fb117e))) (q (q (w 0x3d9c09bc1d31229 0xaca0b9c8bf0306 0x184c4be89ef1ece 0x22fc0b981a191de) (w 0x3e5c7468ece82e7 0xd5c1a9856f16ae 0x3c45a688750292 0x1e447b389030732)) (q (w 0x25f44f7803d0e36 0x19c47741ab91ba 0x22ec46e88a90356 0x774474406782e6) (w 0x74c009891b1166 0x60c7b38b0904aa 0x9c0d08067004e 0x3c07f88fb00ce)))) (q (q (q (w 0x150a011c0bf0046 0xbcc0e78bd916ba 0x19e2598b90804f 0x180c68385e50d86) (w 0x2fe00780230776 0x8a07fc2ab03a1 0xb140ca41738d86 0x6562c985b1105e)) (q (w 0x31a0d0c095055d 0x15243e0854312e6 0x6ae2538a05091a 0x1f450a81030b11) (w 0x29c48781950356 0x341c1108d8307e6 0x243a053c00f0c12 0x129c0d04103817e))) (q (q (w 0x17b4053889d0206 0x29e0b980bf0046 0x1fc45bc85490d79 0x25448782b70a26) (w 0x29c68389a9113a 0x2272053c0bf001e 0x15242978231134e 0x243c2538a4d005a)) (q (w 0x40e47785790d9e 0x1cc0988b45030d 0x2bca0cac91b02a2 0x1e4408181951eb6) (w 0x5540ba871b0fca 0x8c00780a711de 0x29e47080bf117e 0x1b1a05fc407121d))))) (q (q (q (q (w 0x72053c023014e 0x1ca2081c88f1466 0x39dc50941558bee 0xb5402b8258832b) (w 0x68642e800b1896 0x284c2a48be11615 0x2c2a0d5c5930b0e 0x24b20dcc4e70ace)) (q (w 0x16440d881ad065a 0x63e228818f00da 0x40e08185a7111d 0xfc405881f5031d) (w 0x2c600581b90342 0x40a0c7c56b17c1 0x243405881a1010a 0x2452058c00f0372))) (q (q (w 0x17b42ee801b1d3e 0x129403782011bc6 0x15244ac8a130942 0x1514101821708a2) (w 0x5fc0bd834f0016 0x1e744ef81bf023a 0x210c3fc897d13de 0x2f5c16a8cf88037)) (q (w 0x2c263803b10be 0x2c402c801b00fa 0x1e7433981ab082e 0x6e41f884bb117e) (w 0x8c05386c3031e 0x340aa401b801e 0x47415882ad1512 0x1d643c8817f02f6)))) (q (q (q (w 0x25438d8745134e 0x14ac25d801b113a 0x8c05388bf066a 0x1be0c3890c8037) (w 0x2d1403783fb0095 0x277c0df812b0262 0x1c6c3f285790512 0x1be4be87bf13de)) (q (w 0x12140ca8bd50e1d 0x25f43e889550946 0x2612058c08b0122 0x24341cc81510376) (w 0x35e73b80d68207 0xfec5cd8bd50e1e 0x24404580b10206 0x25f43e887bf00de))) (q (q (w 0x22fc361801b11de 0x293200dc0a70046 0x47448784a700aa 0x1564be87bf13be) (w 0xe645088eaf1309 0x1f943c8882f1236 0x2ef2037c71b1062 0x245453f855f1786)) (q (w 0x29342a483e910f2 0x1bc38d8791121e 0x22fc0b980550122 0x277a02ac00f0036) (w 0x1be4be87bf09b6 0x241c03786c30205 0x4c45a280d680df 0x27bc14489df037e))))))) (q (q (q (q (q (q (w 0x128c01640b192fa 0x2f540e480d70336 0x40e4be87d107f6 0x40c25383d70059) (w 0xb61fd871b0fca 0x1c3c016807301ad 0x2f5405880910116 0x1f4438d87e507f6)) (q (w 0x154477806f12fa 0x8c2bc801b117e 0x8c36388e1014e 0xb607f8bbc8037) (w 0x74202acd0703c5 0x164429805505c2 0x15600783bb116e 0x16443382d503a1))) (q (q (w 0x2392016c02d11d2 0x3c361802d1a0e 0xb600783bb00aa 0x1c3c0db84a307ad) (w 0x2f54040808b0196 0x30d4589803d0a9e 0x228411983fb0266 0x1c6c3f288bd116e)) (q (w 0x1564be87d113de 0x27bc17a81330155 0x1be421877912fa 0x22b4045c2a71229) (w 0x167c50840a7850a 0x241448a83f50732 0x5fc45680f31d8a 0x29c44e8745134e)))) (q (q (q (w 0x1c6c41887910af2 0x116c45f897d0f7e 0x29e0c781b907e2 0x2382055c67f13e1) (w 0x49c38740a7814e 0x39dc5ea8131168a 0x8cc1fd807302a2 0x1f9403788ab1166)) (q (w 0x25f43e889ef0e36 0x80c721806280df 0xfc5de87bb00fa 0x229447482f5186a) (w 0x29c477805500de 0x210c4f7877902e6 0x8c007802d12fa 0x2d140df402d8036))) (q (q (w 0x25f44f7803d03ba 0x154285812080ab 0x1f94526882f03ba 0x27bc01e80d90e36) (w 0x1b3c2bc890f12fa 0xb445688bf11c2 0x293a016c01b0046 0x2f3a02ac5cd16d2)) (q (w 0x2bf40df8263008a 0x18e097812916ca 0x1be0ba85a71555 0x11c2053cd0719ed) (w 0x2cca058c15b0ace 0x4442bb40cb8d2a 0x28e456b851714ca 0x247404040d982b6))))) (q (q (q (q (w 0x20bc5b3809681e7 0xc3878721178e 0x23e40e9890c812f 0x4462ae82a28207) (w 0x28626080a10ec9 0x2b3c02482611e41 0x4a409781bb101a 0x154526891a8243)) (q (w 0xc3c0d788950aa2 0x49e27a862e80ab 0x22720a8c4a70fdd 0x29444e415585a2) (w 0x5ce111889c814b 0x22720bfc2571139 0xa7444e4187853e 0x28e051889c832b))) (q (q (w 0x22720cdc29b1139 0xb3444e41a18432 0x6b614c889c8357 0x8a20d8c2531139) (w 0x202c44e41b7850a 0x7261428ce48373 0x22720e7ccbb1139 0x383444e41d19a9a)) (q (w 0x76e665889c83ab 0x22720eec2851841 0x339c44e41e39bfa 0x7ce1428bd283e3) (w 0x2b6a102c28506fd 0x329444e4213850a 0x866263889c842f 0x2272110c28511c9)))) (q (q (q (w 0x2c6444e42239ad6 0x8a6643889c844b 0x2272118cd791139 0x3b0444e4233989a) (w 0x8de736889c846b 0x227211dcd771139 0x289444e40b38166 0x6d60da889c8487)) (q (w 0xc62125c28519e1 0xa14185424d850a 0x4f609e889c84a3 0x23ca129cf011139) (w 0x1b4444e4257850a 0x87e10f889c84b3 0x227212dce911139 0x148c44e41fb83f6))) (q (q (w 0x986261889c84bf 0x22720d4c1a91139 0xa3c44e426b8866 0x9be71d889c84db) (w 0x227204ec09d1139 0x337444e40a18142 0x9de13e889c84eb 0x227204dc09b1139)) (q (w 0x3d444e419d833a 0x9f661186b881eb 0x4d473342858c12 0xa1e1068343025a) (w 0x2f6413e428f86e2 0x1140d2427d8296 0x69645e8acf12ee 0xbd41ca82870a11)))))) (q (q (q (q (q (w 0x264165831f034a 0x1c6c3c882b71e76 0x205c3a6877d0ed6 0x5476741a59086) (w 0x5661a803f1626 0x17745d285ed1849 0x15142a183f309a2 0x1d343be8343023a)) (q (w 0x18a01fc8430ff2 0xe4c09787091d5e 0x2d545a8837304ce 0xfa031c74d12e6) (w 0x83447782878ade 0x24340d288810527 0x1e443518eed168e 0x233214cc2f50e36))) (q (q (w 0xa6e46c88b90fde 0x20c42cc80330fc5 0xd5c14740338e36 0x24bc5a88977063e) (w 0xa3e3a6877d0ed6 0x1f41f98443093d 0x1f5c0e085370afe 0x1fc43f289730f96)) (q (w 0x15cc45387ce853b 0x3e3a14fc8ef0a92 0x282065c5730196 0x15440e540a18806) (w 0xa0a0e5c8d7119a 0x2d4467683950726 0xbd43a6877d106a 0x1c6443f878e8507)))) (q (q (q (w 0xa861cc879b0efa 0xa162b982850d79 0x2762151c5730d71 0xd4c34642a589b2) (w 0xa9e1658f3b0132 0x2363db808d0f51 0x3a157c01111a1 0x22c468400f8022)) (q (w 0x4445f86c30117 0x23ec0c1814e8567 0x1c6c3c8809900c6 0x22fc15982af121e) (w 0x24120a7c011146e 0x243c48988e10276 0x1b3c38d88090fca 0x5600a88ee8277))) (q (q (w 0x1c6c3c886e31225 0x21e40d282928567 0x234417a890f120a 0x1a8c008814f117e) (w 0x243c7cd8b471226 0x53c468871b0f22 0x69606686cf0022 0x44487829900c9)) (q (w 0x53c38d8791066a 0x33445f81a5055e 0x243c15b8a6a834b 0xa4e38d8791066a) (w 0x1c6c3c882a7121d 0x1a8c421881705ea 0xabc36785d70526 0x22fc0a781a50022))))) (q (q (q (q (w 0x243c1618914829f 0x33445f814f055e 0x2cda0d2cf67029f 0x1a542d6857109da) (w 0x69448a419d833a 0x8441fc85dc8527 0xbb4310863b120a 0xaec2ba859f134a)) (q (w 0x1fe43a6871906a2 0xd4c1cc8bbd1086 0x1c6c3c88b4d06ae 0x241419b85d08533) (w 0x30cc08a863b0fee 0x1d3438c82990aea 0xe645de88430ff2 0x1c6c3c88b4d06a6))) (q (q (w 0x22fc0a78293121e 0xa66157800f0d46 0x25640ce808d11c1 0x3edc448887910be) (w 0x167c2cc85a30c7a 0x13242ba8c330b4e 0x1efc5de86a306a2 0xd4c487839912fa)) (q (w 0x6940a780f1106a 0xa4c1cc8299001e 0xd1a046c2af117e 0x23604682af034a) (w 0x232078c153117d 0x1e440ab408d819a 0xa145ec8520829f 0x81412b86291636)))) (q (q (q (w 0x18a0a9c6030496 0x1df467682830412 0x15bc00a40638e9a 0xb44978c49072a) (w 0x25cc00881e110f2 0xd4c3a687190efa 0x22fc031835706b2 0x3d9c157808d001e)) (q (w 0xe4c1458170802b 0x33b441a8b510416 0x25cc3b5871b0f22 0x54468874d0efa) (w 0x452016c011117e 0x4b41478701079e 0x92414388ef026a 0x1dac106834310f2))) (q (q (w 0xbd43a687190efa 0xb4482806386b2 0x3c45f801111a2 0x171a016cf67002a) (w 0xb430181531a0e 0x3c0468335002a 0x440324015819a 0x5438d8791066a)) (q (w 0x5404588be805b 0x18c15040658022 0x22fc4688915120a 0x443a6802d00ca) (w 0x1f52016c0cd002a 0x34c1194063898a 0x2fc4623408b930e 0x29940e1849b07e6))))))))) (q (q (q (q (q (q (q (q (w 0x456031820081a7 0x11bc36c80ab1619 0xfac25c86570c3a 0x1b1c5d840ab8196) (w 0x2ae38d88310156 0x4405586c70045 0x2ef4155802d011a 0x2d341cc81490306)) (q (w 0x2452011c71b0f22 0xcc47d402d802a 0xb4011800e8067 0x3102011c2af117e) (w 0x8a016ca65108a 0xe942c64023819a 0x32e226849a8157 0xbca032c0cd00c9))) (q (q (w 0x1a5434b83f110d6 0x545ef8eb11812 0x194011808d001e 0x341c3358eb080cb) (w 0x5404680650442 0x5600783350046 0x8e53284ef0921 0x23ba00ac0151159)) (q (w 0x233415a81d30c26 0x19600888b511b2 0x7d44b782c703c5 0xfbc2da8075170a) (w 0x9f4339803b1122 0x1b0c01080110296 0x95403e82010372 0x26141cb827701fa)))) (q (q (q (w 0x3c00a88eb0306 0x1c0a01dc8bf055e 0x1f401d88ef1a5a 0x23ac01088bf04aa) (w 0x3c4be87db002a 0x243c16f89148077 0x7fc16b408d80ca 0x2ef41558a7104ba)) (q (w 0x4401588d1122a 0x5401d88bf011a 0x10dc5de412d801e 0xf5448788d1122a) (w 0xec45f8011025a 0x4b612f823a8077 0x3d9c363808d117d 0x15c40b6403b8076))) (q (q (w 0x25bc08980c10186 0x30ac6c3827104d6 0x2a1405e8f030362 0x341c671827704ea) (w 0x28c04d408d91aa 0xec00a8021011a 0xfac058408d801e 0x19dc111409b82ba)) (q (w 0x6c41e883050402 0x5446a8a85017a 0x2c6007808d0076 0x2c40ed830d07a1) (w 0x33401d8015011a 0x2366e988548077 0x492058cbb70015 0x357205ec1c11312))))) (q (q (q (q (w 0x28ac1f840c1831e 0x5a2061c18f17b2 0x2e4434f8245020e 0x15cc35c83c10272) (w 0x319c0f881d6820f 0x794381808d00be 0x2a02fc03b0d86 0x80422781138606)) (q (w 0x159c25c80630936 0x79401d805f0cf2 0x1cf43f285cc80bf 0x15cc47784a1017a) (w 0x152436186790cf6 0x312402f807d117e 0x3c13b803b0022 0x65402040bd802a))) (q (q (w 0x17c05180bd0baa 0x312400a827703ca 0x106007803b0022 0x5d42d3816700dd) (w 0x42c16289151122 0x130408381f5117e 0x162c2c7849d0942 0x310406187030832)) (q (w 0xac0058cff0022 0xec00780410d9a 0x32a02fc01503ca 0x104366805f0972) (w 0x16c4085405f8076 0x79a037c3ed0316 0x5402086cd0056 0x5d42d3801c817b)))) (q (q (q (w 0x4448a88d11122 0x41c0fa806f117e 0x7601580111882 0xb403183030401) (w 0x2f400e83ef0972 0x79402f807d07aa 0x3c02086cd04ee 0x4b200ec0150076)) (q (w 0xec10c8201098a 0x106058808c805b 0x3d202fc4f10459 0x192c186805f14ca) (w 0xb402081db0d8e 0x3c01086c70c96 0x7600a803b003a 0xec0078d071a01))) (q (q (w 0x96400a801d11aa 0x33401d8015003a 0x3441178a50803b 0x23c044800b0426) (w 0x3cec3ac8393072a 0x8448782b70022 0x5407e801d0056 0xb615788bf001e)) (q (w 0xabc01680f10039 0x10741ff402d921e 0x17744b688fb03b2 0x7e456185f306ea) (w 0x1eb442187f9040e 0x2240478ed50e0a 0x23bc58e88788077 0x5ec53d812b023e)))))) (q (q (q (q (q (w 0xec4824041801e 0xb2c3ac831f072a 0x120400882b71e76 0x54020890f003a) (w 0xb601682af117e 0xabc45f8f670601 0x5e2016c02d003a 0x16a01dc2270376)) (q (w 0x10600e890f1dda 0x22fc02080b911f5 0x7477684be8083 0xabc02088bf121e) (w 0x330a016c015005a 0x1064b7849d00d2 0x1ba2016c0cd0059 0x2fec31482010d36))) (q (q (w 0x31cc18a867b1bde 0x164c4298f350d86 0x256450982bd0942 0x31242a4801d116a) (w 0x16e007802d0022 0x80447780690225 0x3cd421d810f0cf6 0x60c58482550982)) (q (w 0x8447d8e83033e 0x3124361805b002a 0x3acc503802d0902 0x3c4be89ef0022) (w 0x6dc28c405b803a 0x2c15e885f1e6a 0x54010801111a2 0x3c00e802b005a)))) (q (q (q (w 0xce0198914803b 0x16c00e8065117e 0x3b4c374401d801e 0x804315827b1e2e) (w 0x31cc4278d070e2a 0x180c6248beb0d86 0x8046ef86f280b7 0x62c011827b1bda)) (q (w 0x24544e085a71122 0x2c51888bf11a2 0x341c38a8bdb0bca 0x16c30180210056) (w 0x3c00a802d003a 0xc6c47d40238022 0x7402d8023117e 0xb400a800f0022))) (q (q (w 0x1b1c01982ae803b 0x22fc007801d1ece 0x113c24d400f819a 0x4400d88d0803b) (w 0xd3a007c015001e 0x28dc007401584a2 0x87c04e400f8022 0x3e5c00a401b806a)) (q (w 0x12a439b40158ade 0x23bc48988e110be 0xb61b7800e8047 0x3a019c6c5001d) (w 0x29644a1405b8d96 0x22b448989151356 0x200a02fc71b1046 0x217c4978b670daa))))) (q (q (q (q (w 0x1c6c40487e5086e 0xc1c007406591a2 0x1be1d7800e80d3 0x3a04ec3b7001d) (w 0x64400740b18326 0x2f61c3800e8173 0x3a065c18d001d 0x62400740f1871a)) (q (w 0x3f61c7800e81eb 0xbea083c02d049d 0x1b24007410b805a 0x44e1c2800e821f) (w 0x3a08fcd33001d 0xe24007412582fe 0x4d61c1800e825b 0x3a09cc3b9001d))) (q (q (w 0x287c00741499e16 0x54e65e800e8297 0x3a0abc1d1001d 0x3524007414d829a) (w 0x59e4fc800e82bb 0x3a0b4cd39001d 0x382c007416d83aa 0x5d670a800e82e3)) (q (w 0xeb20bccaf7001d 0x71c007417b805a 0x60e4e3800e82ff 0x3a0c4c5fb001d) (w 0x230c007418b877a 0x63e437800e831b 0x3a0c8c899001d 0x209c00740b38166)))) (q (q (q (w 0x676121800e8327 0x3a0cfc1ef001d 0xc4007413d827a 0x35606a800e8063) (w 0x3a03bc077001d 0x26c400741a59a96 0x70601682648363 0x3a0e1c1fb001d)) (q (w 0xb41a4400f80f2 0xb6016812080f3 0x2342090c1291159 0x29408c41c78df2) (w 0x34440c841198062 0x7561ad827283a3 0x215208cc1190235 0x2960528253005e))) (q (q (w 0xbc6678ba31519 0xbe003841b1e06 0x75e0f481eb1601 0x22ca03cc0791205) (w 0x7666d188a90fde 0x29ec3ed8dcd1ef1 0x23f20edc8ef12fa 0xaac04084d9051a)) (q (w 0x215400680a507e6 0x1f4021854f011a 0x1c6c0998c35002e 0x36456874d12e6) (w 0x1c3c56f8e7707b5 0x4ac09888af1b5e 0x2c4c0df80471ef2 0x25cc47781db037a))))))) (q (q (q (q (q (q (w 0x11e38d87e50e9a 0x25cc25381431499 0x1efc38d87e50e9a 0x2b8455b414392fa) (w 0x12b42a4854309a2 0x4bc48a87ef0fc6 0x5f424089df023a 0x28341a1412f8302)) (q (w 0x25c2218211156e 0x1fbc25084b10936 0x6ec42a83f3122a 0x1df409e812f00fa) (w 0x1fec38d87e50e9a 0x23ec0c0817d0dd6 0x4dc4878905115a 0x34023409791f6))) (q (q (w 0x4f4240809711de 0x36087803300b6 0x245447d8fad0fdd 0x33402d8033001a) (w 0xc945c0817a801b 0x8bc356807d0d02 0x20fc52385ed181e 0x6c42758a64808f)) (q (w 0x15c17e85430ca2 0x244c48a8681027e 0x70c114883e812f 0x18742508650825f) (w 0x27b44da86d70b96 0xaac1ec87930f32 0x158443c8097025e 0x30440b188ef0a92)))) (q (q (q (w 0x1a042cc88d106b6 0x244c47d8915033e 0x16c019800d027a 0x3c8a04bc10f115a) (w 0x302c6cc812f82a6 0x5ee07a80fc826f 0x23bc04e86f30b5d 0x5bc0bb84d91122)) (q (w 0x322c56c857f08da 0x215424d844308b2 0x23ec2cc82010336 0x1c1c03e8036833f) (w 0x1a8c4778565133e 0x2c3201bc549115a 0xdc29584d919a2 0x1a1c30e8463097a))) (q (q (w 0x16640878ba90dba 0x5ea01bc4230942 0x3e6383800b01f2 0xccc0ef81891121) (w 0x3c0c34e810d00fa 0x8ac03484a114ca 0x294100808b0016 0x23ec09e81c31b32)) (q (w 0x193c34e86be8117 0x43c100819f14ca 0x136414e40a59bae 0x193c07c88ef0266) (w 0xea444880a50d7a 0x1e6c3eb86f90722 0x28409e87f10fca 0x1664456810f0386))))) (q (q (q (q (w 0x2a052c2ab11f6 0x55e20781570de6 0x55c47781330f99 0x1be41c883a91122) (w 0x1164645879b08da 0x126c3ee83f30886 0x66c0d6819f10aa 0x1664456813d0402)) (q (w 0xda0abc2ab11f6 0x1e4c39e87d713da 0x21aa01bc6f90f22 0x5bc07e81b30652) (w 0x11646458aa908da 0x23bc586813309b2 0x1af4448860f01f2 0x55c01b83910752))) (q (q (w 0x375c05285cb0942 0x4f42a4808b0556 0x2344456810f0142 0x24542cc81c3026e) (w 0x2f6414f403791f6 0x80403b800a81f3 0x23bc2b781a903ea 0x3e41f784b90fe6)) (q (w 0x375c1348891014a 0x2da43f2808b0556 0x24544688599006e 0x25c09b810f11f6) (w 0x340e180a1027a 0x345a01bc05b0066 0x28401b81c5154e 0x99c0234037801a)))) (q (q (q (w 0xd6c5e686e30556 0x208c3a6879b0386 0x22b447d89130e36 0xcc006801111a2) (w 0x1bc2023c10f00b6 0x284434383a70c4a 0x1c3c38088050f52 0x1294154817d1936)) (q (w 0xf448a85990fde 0x234447082411652 0x1d344b9879b0c72 0x43c38d88310fca) (w 0xcc45688fb026e 0xdc006805b008e 0xde08c800d819a 0x1c6c3f2813b0761))) (q (q (w 0x69a023c0cd121e 0x375c0b8408b8aa2 0x3540028a4b005e 0xd400d8023000b) (w 0x11c489801b1a2e 0xdc006801f00b6 0xe94497401b821e 0x17743d481990be6)) (q (w 0x64455b820309ae 0x126c24e844307e6 0xf5425084ad0962 0x24540328955192e) (w 0x1e6c48288d11f6e 0x23ec3fd88310e9a 0xcc487871b0dd6 0xf540bf4023803e)))))) (q (q (q (q (q (w 0xc0c5158114805f 0x12e4031403583a2 0xc0c061820107de 0x12e400e403783a2) (w 0x74463382010182 0xdc00581b10146 0xa8c6c2401d8042 0x29944e482010d3a)) (q (w 0x2d8c221844f18ce 0x2343818cff024a 0x334011802103a2 0x23bc26c80331f6e) (w 0x16c006801b11f6 0x11e0c38190806f 0x11c0c781750401 0x2c0b781771122))) (q (q (w 0xdc03e80a300d6 0x3edc00e88ef09b2 0xcc01081d111f6 0x3400d80cd0046) (w 0x1f941d8401d80b6 0x16c48780330e36 0xd40054023803a 0x100c2508549033a)) (q (w 0x3edc42f89551426 0x1447080590066 0x121c10d80d6800b 0x90448288ef1406) (w 0x23ec4708b29006b 0x1f943e887db000a 0x1d3438d897d12e6 0x3400d805b0046)))) (q (q (q (w 0x1608780cd003a 0xf7a006c2310401 0x694006401b9642 0x21c09b400d823e) (w 0x6fc0098a7a803b 0x2a009c97d13de 0xaba011c0b90162 0x23bc45689130f2a)) (q (w 0x33468380050c02 0x13640284037921e 0x23bc5f38bfd13d2 0x43a023c97d0fa2) (w 0x5640d84037806e 0x762028cd07000a 0x2d240c94059839a 0x96c2f6807d0d5a))) (q (q (w 0xd12031c00502d2 0x80418b80791f0e 0x258c1f980630342 0x30142a4855914fa) (w 0x341c00280990222 0x1d343cd897d0f7e 0x16c019871b1046 0x132031cbcd06b6)) (q (w 0x246c120803d0e1e 0x27bc03188fd11c6 0x16c019897d136a 0x239c0a88900807b) (w 0x16401e89211232 0xa6c02a81d911de 0x26d408f803300b6 0x144068803712fa))))) (q (q (q (q (w 0xde08780cd0022 0x234415981891345 0xe440da88ad02a6 0x1401b80fd001e) (w 0x23ec15288ac806f 0x1360968036807b 0x3c1448a803911f5 0x23bc489805b0aa2)) (q (w 0x140198d070c02 0x1a40b682008073 0x172c0eb8d3e80a3 0x5541f080559a5e) (w 0x1444be89b50036 0xdc09a805b0072 0x134002803304de 0x6c0e283e08037))) (q (q (w 0x244a00dc037026a 0x1d343be829b0e76 0x341c002861b0406 0xa4456405185d6) (w 0xdc01980508053 0x6e01c805b0036 0xc4477881ab05cd 0x6c0fe81a1039e)) (q (w 0x13401b80050072 0x4ba00dc10f019a 0x6c0028033022e 0x338c0c38670806f) (w 0x178c338404d881a 0x375c05740519e06 0x24546988c0c80b3 0x1b8c3c989ed11f6)))) (q (q (q (w 0xce448a406391a2 0x1b8c3c989ed11f6 0x19648988ad11a2 0x1fa43cd893b0479) (w 0x25142ae85cb0fe2 0x194425088fb0b32 0x18e42eb8681074e 0xcc02c8201062e)) (q (w 0xd6c48a8005023e 0x16c02b88d100ca 0x244c01b801b0066 0x28840314037915a) (w 0x240a02cc8d100af 0x33401b40658116 0x62403188ac806f 0x8d40a989130722))) (q (q (w 0x16740f64063800a 0x236444388cd0296 0x16c031406b80b6 0xdc00d803301fa) (w 0x1e611a812e80c7 0x21e01b80050036 0x11a40a48cd501b1 0x1c2045c005044a)) (q (w 0x319c2a180a908f2 0x21ac0ae800901d6 0x8d41888bc90402 0x47455d4071800a) (w 0x29c4136807d029a 0x58c2ac809e811b 0x166434089ed136a 0x23ec48a87930f32)))))))) (q (q (q (q (q (w 0xd6c04682ab07b2 0x244c46888ad0c72 0x1c40ff80690016 0x89409a82eb0066) (w 0xdc043805b0116 0x6c6838063000a 0x22b402b89128037 0xcc00d805791a2)) (q (w 0xc9a00dc08700b6 0x4cc035407186b6 0x53c538406b9146 0x2aec19f807d032e) (w 0x2344456813306b6 0x21c00d88ef1226 0x33401b806305d6 0x281c39c401b821e))) (q (q (w 0x1cfc48a88fb006f 0x224445680639626 0x281c62f8bfc810f 0x4cc39f87410202) (w 0x23bc69f88ad1626 0x236078801a8117 0x25e07780f70a8d 0x2e405881590015)) (q (w 0x27e683801b000a 0x2c044ac854902d5 0x26d40aa80551a5e 0x248202ac11d12fa) (w 0x2344574835b1436 0x1540c188ad1122 0x3bc453881b50556 0x6fc477807d044a)))) (q (q (q (w 0x5bc0028a7b1de6 0x27c683808d0036 0x1d343cd897d13de 0x8a01cc0330072) (w 0x220a02ac005046e 0x1cfc45988a9006e 0x1aa01bc1bf064e 0x23bc48980371dfa)) (q (w 0x1f462d80bd1e46 0x29c478381830406 0x1411b816f1e12 0x23401c803300aa) (w 0x60c04540378036 0xcc01b8c0b08d2 0x6c0b7823700aa 0x341c002808d0072))) (q (q (w 0x2a9c05d8b96806f 0x3c2404b85e300b2 0x1478380f514e2 0x1e403888d080ab) (w 0xb9c456805511de 0x3c1c101807d1226 0x6c0028f0914e2 0x16c01b8039011a)) (q (w 0x75445640378066 0x3bc4468807d1226 0x3d4065800b02e6 0xdc1558c0b00ae) (w 0x1401c805b0066 0x334046801b02de 0x874669401b821e 0x1400d800f1afe))))) (q (q (q (q (w 0x2b940b883d0806f 0x6c01b811f1a0e 0x2cc1e84039800a 0x6c01b88d50072) (w 0x212200dc10f000a 0x25cc06288fb00ee 0x1f4c056816102be 0x18dc1f88be701f6)) (q (w 0x1a741988549115a 0x23bc03486b70d7a 0x494028885507e6 0x13408f82230402) (w 0x1400d8bdb00b6 0x1a7427c40379a0e 0xe6034833301f6 0xf62f583f30079))) (q (q (w 0x23bc01b807d030e 0x14683805b009a 0x1acc0768332806f 0x13603485450a8e) (w 0xcc41f88dad0d71 0x13401c810d020a 0x88c10085e50c12 0x44c02d811f1a0e)) (q (w 0x3ea026c0050036 0x1af41988bdd0a72 0x1a402685e30d6e 0x6c68382230402) (w 0x6ba026c11f000a 0x1b7c4aa82f9010a 0x1464be89b5030a 0x7e40fb82bb08f9)))) (q (q (q (w 0x244387870d1002 0xd5c0288f5511b6 0x1df440480430682 0x22b453d89df0fb6) (w 0x23444be874d0e36 0x1acc1f88a41015a 0x1a8c2eb85e50c12 0x16c01980d1062e)) (q (w 0x47401b811307be 0x88c100869d01ce 0x6c08f80051a0e 0x178c2f086bc8087) (w 0x13407383330086 0x88c100811300d2 0x6c08f80051a0e 0x21c2021c203006e))) (q (q (w 0x1efc0ec899f1692 0xcc026c97d13de 0x1ae419880b500a3 0x47c68382230402) (w 0x1f4002801b00b6 0x1362b7804c80ab 0x49402a813f00a1 0x2a4026807d00b6)) (w 0x3c0c69483f300fa 0x16c01b80430bd6 0x341c0d88033024a 0x1bc0050036)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,218254266155014),(2,1884206),(6,106114349006894),(7,227),(8,193),(9,2147696647),(10,616566985831221806749401137199),(11,48384350355478),(13,2031662),(14,136905372475438),(15,1581239),(16,136903090692231),(17,14698111110),(18,50029926727699),(19,5111783787106089062127956420378739),(20,1396215945881862182),(21,14698537099),(22,463901001343262743),(23,113811064496174),(24,117661637206151),(25,253),(26,57496048109953283975964431274826367008),(27,4868228968249746323312313555599392),(28,41376643463994265614363051978820575347),(29,284757040001736913736574296074),(30,4685796233234465391316955650326542),(31,616559429490996489155993026598),(32,8523350638984000815243),(35,9150566962938663297094),(37,55497358135064917938633509464619204614),(39,927803650007752736),(45,219),(46,76170370280914671773614128),(47,76171477301772565236596851),(48,11437499269896189689875),(49,623987670500143636198675685402),(50,623987670832338184901818327072),(51,76171514159223669769298035),(52,12148170899),(53,76169411005186842401701920),(55,12953559221),(57,1585335793613381664),(61,309521582225676827615438168070),(63,123323420671513456575512601),(64,47834259308566),(67,623987672972318123439084011546),(73,7139717689373892605146036376436761),(76,11806425149669825126432),(77,1121523315238363278),(78,12685058205),(81,113809051181102),(83,127003190681715),(85,309518863618569940569451634728),(86,117659959230615),(91,8523413695980551921847),(95,1080899647851200526),(99,157240296472590),(102,33),(103,2398324453952643661847),(105,886441239347253518923769634854),(114,1121523314097201198),(116,7464223873909382567510261274902572),(120,1400987),(121,981847946524409878),(126,103366039781530),(127,9298280541963483504689),(129,76170813119898467512352794),(131,163830185680906),(133,1378131176279400466),(135,114),(137,1548459),(139,1135039612752240809),(141,136354878382214),(143,11611234350),(144,12214001683),(147,986407080079597715),(156,12684992669),(161,508956790973792283),(164,113811265773614),(166,118210788769938),(170,106114751537198),(173,127008090284239),(174,6936795525814429106327),(179,6936795525814429106322),(180,15571148966),(185,127004801294382),(188,12953297049),(193,10537361542),(194,61964384938171274156474513),(196,12684951709),(197,14429905043),(198,136905372786857),(200,16711606438),(202,97317987409966),(205,97318255845422),(209,1121528813870309583),(214,97318256042030),(216,94018043166766),(218,1040455770146414638),(219,1035920284480225327),(220,103915459821614),(224,163834547757066),(227,1441257437901750304),(228,69823804979453883109654575),(229,5030577381595425242992923902476320),(233,968342645468561434),(238,9187564044321865908271),(249,8560329705972183662639),(251,111234457600773039487164461),(252,222104838832168),(259,31131758528153741401669642),(263,8855432564711244300430),(266,50184320121860138040179832348880232454),(267,932356186828791854),(272,76171514199764864320585775),(273,1121523315976249390),(274,1040455773166034990),(294,69823804979453883109933103),(304,76171514199764864320495662),(317,1121528813870252205),(324,43435876941838),(328,11142342363015744405542),(343,64),(348,136904768676044),(357,508942495779250208),(359,1085485721588998279),(366,1400667316559282190),(380,106394770266964405961097232),(421,76171182054774997525921880),(437,1080969475833340048),(466,1842040971433844776),(494,13872514559911175979096),(510,8043708243432174190624),(512,12027736552154121953286),(513,132503030603822),(514,292760367212527630),(536,7969961764346053001242),(540,128103306305670),(543,1499200),(554,66527433523256),(610,132503030833198),(640,981902380672106611),(649,15975173128199684227086),(670,72544072590571531473723507),(734,138553297944732),(740,193520221224992),(751,891425031574052344718489354278),(768,74962256293718162583183475),(776,12987070844371237863453),(779,12147884065),(800,66498779238556251163148428),(848,69823509831548701609443443),(853,1693419988130267224),(854,1693419988130267192),(855,1693419988130136120),(880,616567892894593469984590135438),(881,11806461178467179749408),(885,424),(886,563016481593196636),(893,9187564043226314358990),(900,213308745809960),(902,222652312666118),(903,224851335921670),(909,413),(930,43433863675930),(932,4132561606655254822952),(934,432),(938,3186983),(941,3186987),(944,3350827),(949,3547439),(951,3186995),(956,3449143),(958,3547447),(971,1657437920154157104),(973,3547457),(977,3318087),(983,3318099),(991,3514703),(1000,3514711),(1005,3514715),(1011,8043748803868984664179),(1021,3481959),(1035,3449203),(1039,75264524642109966758838415),(1050,35738154893344),(1055,1135039612819210412),(1057,420),(1130,127005875298350),(1175,35738154827808),(1194,6174670880),(1205,977397681265098894),(1209,3547423),(1211,11142297321521979711530),(1212,11806425149669892284448),(1214,428),(1216,114363101986887),(1235,43433863675926),(1242,3514721),(1257,3481903),(1263,2147663886),(1264,9298244508217119465614),(1271,3514655),(1272,136905573982361),(1278,3394597262067920928800),(1284,34760011924706101771681818),(1289,6174736416),(1307,1572897),(1319,1080983771161509969),(1322,13208332681418425950255),(1323,105561236906039),(1326,13651153631026661179442),(1336,96768432914478),(1339,1103481976277581939),(1340,927847080649941007),(1341,2147696662),(1351,121510599155912),(1354,76171514195260711850270835),(1377,26391433527334),(1383,463901001410535438),(1387,1040449725517127830),(1417,1288077325875019802),(1419,132504104444049),(1426,9298276019114752237646),(1440,6125540257300004097690147737665578),(1452,11806425149670160719904),(1454,1135041810433212531),(1460,1585335794418778144),(1470,30830486416546749686562822),(1471,75264524642109967228846280),(1490,63779392602162),(1497,127008761258150),(1508,950359589014364275),(1510,544971292731113504),(1514,1540294300318351379),(1516,136903762043084),(1517,1121523315976560841),(1519,136905372786904),(1529,108208048433055081739894822),(1534,1117012560395837527),(1546,1044962122311327951),(1562,1288077325875019790),(1581,1040449725315375251),(1587,1085462629361762350),(1599,1121528813870399686),(1610,11806479223652350337056),(1612,1747432393037717551),(1615,1819489987075645487),(1635,15975704609030874193934),(1643,130304208887976),(1649,1040455773166624934),(1659,127008760782983),(1663,1135039611141693582),(1666,121510666264714),(1667,1859699),(1671,113259361722383),(1674,1540279456911474743),(1684,8523413693231168536710),(1695,138553096110173),(1740,1135044011469701289),(1775,136904768463029),(1808,9150512907648506642489),(1811,16711819465),(1842,1396163716999208998),(1843,6125438744705404038538038238920710),(1851,224306345467980),(1854,8744693534779314937998),(1856,1288055334098911249),(1880,136905574195431),(1890,213858702778378),(1898,222654258888719),(1912,93469629595694),(1919,19646963250823611354791942),(1922,12214525975),(1923,792727003308638254),(1924,96768433111086),(1929,13824811023),(1931,1121528813870096557),(1933,1121528812594897041),(1946,1121528812259319953),(1949,508942496047685664),(1962,1080983767806246939),(1963,1950108668578209806),(1969,15975704552955713871886),(1978,1288147144863383566),(1979,14361747479),(1997,4464621008333423632416),(2002,131945757810735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5e41f8818506d5 0xe419980ad0d3a 0x44c02d810900d2 0x22440bb80628073) (w 0x23bc45688fb0087 0xcc01c805b009b 0x47c11182010362 0x26c68381ad1766)) (q (w 0x1401b819b0036 0x20243cb890e8073 0x17b401c82ab0e36 0x341c01b81ad0bce) (w 0x4cc0794037800a 0x16c47783f3115a 0x140b982250bd6 0x3451b40399a0e))) (q (q (w 0x3c401c8037038a 0x1a8429e8146801b 0x6e4051800a806f 0x3c0da81670402) (w 0x190201cc005001a 0x85c4b58053151e 0x29dc35b86b90bc6 0x2f6c0da818901fa)) (q (w 0x1460518ef1001e 0x55407e8a770dc1 0x27f2029cef100de 0xe4419685290a92) (w 0x22b4021805c80ab 0x3f419485290a92 0x16f469f806b00aa 0xba4020869d11de)))) (q (q (q (w 0x28c155805100a6 0xe40ff800b0292 0x3c0da80370a02 0x34002801b0066) (w 0x2f2456b403980b6 0x80409c80fd02ba 0xd0a020c40d01ca 0x1f44568f0505ba)) (q (w 0x10e7848a710406 0x83c03e81950079 0x10c13c81b31a0a 0x62407e82eb005e) (w 0x3ac4778d07036a 0x6d4100818901fa 0x1400d80411a0e 0xe4004805b001a))) (q (q (w 0x22447ab87f0805f 0xf603e85c911f6 0x56c04d8d3f0a92 0x134002801b0066) (w 0xbe02d802f0066 0xcc04d8d3f0079 0x152402680050036 0x3f404e832f0d72)) (q (w 0xcc01c802f00d2 0xbe02d800d0036 0x284a01cc18902cd 0x1d401ec1b30b26) (w 0x6c2a18bd90a92 0x1df401440418272 0x23bc69482030e9a 0xbac5e480eb0082))))) (q (q (q (q (w 0x80409c80fd02ba 0x1468381b50072 0x3d5201cc02f001a 0x1f40df88fb0286) (w 0x27bc47082010372 0x15242e4404192fa 0x3f40ae8bc90a86 0xe40198d3f0082)) (q (w 0x340028d07036a 0x16c017897d136a 0xcc02d8039009a 0x2f64036803c8073) (w 0x6c35c85490016 0x34a41018028807b 0x1d343be803d11de 0xbac03483290656))) (q (q (w 0x3c002809d01fa 0x3e017800d0072 0x3dd42a489f10695 0x24bc1558a7100fa) (w 0x1bc19788d10d72 0x25f44f788ad0722 0x152469f8a128053 0xa407e832b0d72)) (q (w 0xbc01c800f0066 0x3e006801b00b6 0x316c01b40298306 0xbc04388ee805f) (w 0xcc68380230052 0xa6007816f000a 0x24544aa81d3149d 0x2c4c477816f1a7e)))) (q (q (q (w 0x5bc456897d13de 0x3c01480230306 0x29c778400f8066 0x334007402982e6) (w 0x43c002800d0052 0x5740778f06801b 0x389c40f8b7f004e 0x9ec78b84c518ce)) (q (w 0x341c130818d0402 0x3e0028033021e 0x2822013c32b1d61 0x68c477805d1a7e) (w 0xa430b83fc8053 0x9c07e816f0306 0xaac5ef84030a92 0x7fc6ef883f003a))) (q (q (w 0x9841f98173001e 0x341c02d8c7f02d2 0xcc006810f0c06 0x642006c0050036) (w 0x1400d800d11aa 0xcc008805e800b 0x277c01681be801b 0x91c4bb8904801f)) (q (w 0x1415b86eb13a6 0x7e410681f68037 0x3443868e670ffe 0x1a8c04c801b02ce) (w 0xc7c1c88791001a 0x2240478f3b0596 0x1bac4e9874d0a26 0xabc38d8809056e)))))) (q (q (q (q (q (w 0x3648788ad000a 0xcf200dc75b020d 0x3200ec2ef06a6 0x3a006c011146e) (w 0xd02007c97d13de 0x745e68c991d8a 0x210c3bc8a791c42 0x2aa013c089012a)) (q (w 0x1b8c35686af0852 0xa61ad87911046 0x23c090807b11a1 0x13044c0402d801e) (w 0x295c0168340805f 0x8344218779122a 0xac4014402d9226 0x24344678681179a))) (q (q (w 0x18e4008802d1216 0x3445680050e36 0x2f6401f40378066 0x8341a1813311de) (w 0xe600288430ef2 0x10841ff82391cc9 0x83452a85db0bbe 0x2d741f98bf2807b)) (q (w 0x23bc5ec85430a8a 0x14106811d0266 0x128426082f8807f 0x17b415c88ee8083) (w 0x1bac3fd85dd0102 0x237c79a885c8087 0x10a026c0950106 0xf4330885f005e)))) (q (q (q (w 0x3b5438787ff0f62 0xfbc01f803905ee 0x1fec351863901a6 0x83442187790dd6) (w 0x22404a808f00fa 0x25447080050106 0x1ae2017c005001e 0x21dc2b7854316ba)) (q (w 0x30d408e812311de 0xbc4be89ef13be 0x106409384588073 0x1c004843902ca) (w 0xa0473e81670192 0x195c1f7827f19ae 0x3c6c24d849d13c2 0x80467f84c105b6))) (q (q (w 0x20c02688df10ba 0xbc01c807d012a 0x3401b8033000a 0x1c22004c0cd115a) (w 0x3c13180890036 0x3cec4bc83570522 0x274c38d879111a2 0x243c006c20d0dd6)) (q (w 0x22b40088905062e 0x2b0a00dc009000a 0x4a40304037841a 0xf603783de8073) (w 0x98c0e3403f85c6 0x1d7442f8107007e 0xe404780830006 0x2b3c001c045041a))))) (q (q (q (q (w 0x1c6c3c88009006e 0x1448288430ef2 0x3bfc468401b8036 0xe4007808f0112) (w 0x8344218779062e 0x6c155803d001f 0x22b400289050012 0x1a040144009819a)) (q (w 0xd4c19d8e668037 0x25e45ac82b70132 0x40a014c907119e 0xa442e82cf0046) (w 0x274c38d879111be 0x3a0400987450dd6 0x29ec4be89ef000a 0xc01b401382de))) (q (q (w 0x1e44016802f001e 0x4c0df87790e36 0x27bc58988ef0022 0x5bc53d812112fa) (w 0xe00480051086 0x243c468801d0019 0x44009820d0006 0x29ec589812111de)) (q (w 0x25f44f7800902de 0xcc00288430ef2 0x26c3004003915a 0x1ffc0fb81f88013) (w 0x9c1458bcc801b 0x3e04a88c911ce 0x140048cf70391 0x4e06782948013)))) (q (q (q (w 0x13745ea84011a29 0x202400687a31daa 0x1c6c1ab83530fa2 0x23c1658f3b12fa) (w 0x3e94009400d9f36 0x1d343b589df055e 0x760028f13000a 0x4c158801b1225)) (q (w 0x144ef871b0bae 0x2454157874d0ed6 0x341c00282210c72 0x5dc2ce84308027) (w 0x16c35588dd0a92 0x1c6c41181f30bda 0x6c30888ee8037 0x2c9447381171112))) (q (q (w 0x2540078b1711d2 0x7411080131a1e 0x26d468380330006 0x277a007c00512fa) (w 0x4e68380091eee 0x14240800d11a1 0x341c00488ef121e 0xc00785d70026)) (q (w 0x107c0128b7c8013 0x23bc00b804717fa 0x260088008801b 0x338c60a823f0499) (w 0x4cc240800c8023 0x16c047808911de 0x2411085d713be 0x4447781330066))))))) (q (q (q (q (q (w 0x14001800f1a0e 0x3d8c4d34003915a 0x1fa004c0950e9a 0x10fc001400d874a) (w 0x25cc0638cc6801f 0xc027843e8023 0x1bea009c90f000a 0xcc3018c7f00ce)) (q (w 0x5e00980031a0e 0xfec09880350095 0x27bc47789050512 0x25f43ed87d10f7e) (w 0x3441a401b81b6 0x25f44da80730126 0xac4156891510f2 0x5400d400d8012))) (q (q (w 0x269c3a2811d001a 0xcc21f88e1012a 0x4c0018005002e 0x1c343aa8214801b) (w 0x561588c9f1932 0xa5a00bc0331229 0x400c801b820e 0x36c64c80150eb6)) (q (w 0x344894001855a 0x5c64a80008033 0x243cd876b0032 0xcd43a689a70e8a) (w 0xc00280950bae 0x38452e4001801e 0x277c047807b01c6 0x26421881714f6)))) (q (q (q (w 0x6606e80df1749 0x238200ec08f00f5 0x1d2437640018002 0x297427083e70a0e) (w 0x32643d7876f0216 0x144c15682b1193e 0x6a011c79b192a 0xab464c82070eb6)) (q (w 0x1aaa00dc76b0a26 0x2974332852d0bb2 0x1dbc01182970216 0x6c64c81810092) (w 0x25f44f781bf0a26 0x205c38d88230ed6 0x1d343cd8c951086 0x6e34080090032))) (q (q (w 0x8e04a8913120a 0x6c00480190039 0x8c46f88e7164a 0x400780170d9e) (w 0xc19a8005001a 0x23f2000c0130c72 0x2fc002400d8076 0x284c3b08e768027)) (q (w 0x2d0430f86d50382 0xc7c1d388ef01d2 0x1a8c1658f3b056e 0x1c6c404874d0ed6) (w 0x344784017800a 0x26c48a805b002e 0x14009807d0112 0x362eb8481066a))))) (q (q (q (q (w 0x2782009c0ff0021 0x4c03e80830082 0x14006860300b6 0x44be89b50e9a) (w 0x3600780330006 0x6440db81fd1529 0x642007c021000a 0x441558d99036e)) (q (w 0x642008c74d000a 0x20c02089e103ba 0x3c02d801100fa 0x25f44da8033001a) (w 0xc0008021000a 0x1c207814c801b 0x2da44904007828a 0x194490400f9202))) (q (q (w 0x6fc00a84048023 0x24095813100f6 0x32543b5897d13de 0x2362004c74d0f36) (w 0x1a82009c8d707ba 0xda40c588810282 0x208c35584550d02 0x3c0ad85490e36)) (q (w 0x30542a485ed0026 0xcc00f815b016e 0x208c4be89b51a0e 0x16c0e5400f8e36) (w 0x175c240801f1196 0x4447b4013801e 0x4400488ee8023 0x3c009805b1226)))) (q (q (w 0xcc2eb8335000a 0x16000800d0006 0x62c01580070015 0x1c3f3811a800f) (w 0xc000800d000a 0x1c018811a800f 0x340008003000a 0x10f019a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h31 h53 h55 h59 h61 h79 h92 h95 h112 h117 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1769 u33 33),(R Z2673 u50 50)⟩,⟨⟨(R u15 Z305 15),Z3939,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1121 82),Z1958,Z2966⟩,⟨⟨(R Z484 u2 2),Z4131,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1262,(R Z2116 u97 97),Z3317⟩,⟨(R u15 Z633 15),Z1478,(R (R Z2299 u47 47) u61 61),Z3585⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,(R u34 Z1802 34),Z2768⟩,⟨⟨Z336,Z4034,Z336,Z336⟩,(R Z1176 u95 95),Z2011,(R Z3017 u114 114)⟩,⟨⟨(R u15 Z517 15),Z4167,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1302 18),(R u98 Z2157 98),Z3385⟩,⟨Z700,Z1509,(R u48 Z2342 48),Z3633⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1008 82),Z1850,(R Z2880 u55 55)⟩,⟨⟨Z398,Z4061,Z398,Z398⟩,Z1202,Z2047,(R u127 (R u125 Z3151 125) 127)⟩,⟨Z548,(R (R Z1366 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1541,(R u48 Z2446 48),Z3688⟩⟩,⟨⟨⟨Z244,Z3914,Z244,Z244⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2932⟩,⟨⟨(R u1 Z423 1),(R (R Z4109 u53 53) u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,(R Z2086 u33 33),(R u125 Z3210 125)⟩,⟨Z600,Z1406,(R u48 Z2242 48),Z3525⟩,⟨(R u48 Z795 48),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2624,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,Z926,Z1779,Z2681⟩,⟨⟨(R u15 Z314 15),Z3949,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1132,(R (R Z1979 u47 47) u55 55),Z2977⟩,⟨⟨Z491,Z4155,Z491,Z491⟩,Z1273,(R u34 Z2125 34),Z3321⟩,⟨Z650,(R u125 Z1491 125),Z2309,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z966 u81 81),(R u34 Z1813 34),Z2793⟩,⟨⟨(R Z348 u79 79),Z4040,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2020 48),Z3091⟩,⟨(R u15 Z524 15),(R u82 Z1322 82),Z2166,Z3424⟩,⟨Z714,Z1516,Z2354,Z3641⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3886,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1025,(R (R Z1875 u33 33) u53 53),Z2897⟩,⟨⟨Z402,Z4067,Z402,Z402⟩,Z1212,(R Z2059 u112 112),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z560 u79 79),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2223,Z3488⟩,⟨(R u15 Z780 15),Z1548,(R u48 (R Z2458 u47 47) 48),Z3706⟩⟩,⟨⟨⟨Z277,Z3918,Z277,Z277⟩,(R u18 Z1088 18),(R u34 Z1924 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1234,Z2093,(R Z3229 u128 128)⟩,⟨(R Z615 u92 92),Z1413,Z2253,Z3542⟩,⟨Z815,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2645 u119 119) u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3832,(R u1 Z91 1),(R u1 Z91 1)⟩,Z937,Z1791,Z2691⟩,⟨⟨(R u15 Z318 15),(R (R Z3956 u53 53) u117 117),(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1151 u31 31) u55 55),Z1985,(R Z2991 u50 50)⟩,⟨⟨Z498,(R (R Z4159 u53 53) u117 117),Z498,Z498⟩,(R Z1285 u81 81),(R u34 Z2134 34),Z3328⟩,⟨Z663,Z1500,(R Z2324 u111 111),Z3614⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,(R u18 Z971 18),(R u98 Z1828 98),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,Z1187,(R u48 Z2028 48),(R Z3096 u59 59)⟩,⟨(R u15 Z530 15),(R u82 Z1334 82),(R (R Z2191 u47 47) u59 59),Z3439⟩,⟨Z721,Z1528,Z2364,Z3651⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3901,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1051,Z1887,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z406,(R (R Z4074 u53 53) u117 117),Z406,Z406⟩,Z1216,Z2064,Z3195⟩,⟨Z565,(R (R Z1393 u95 95) u123 123),(R u48 Z2229 48),Z3495⟩,⟨(R u48 (R u15 Z784 15) 48),Z1620,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3722⟩⟩,⟨⟨⟨Z287,Z3928,Z287,Z287⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z2947⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,Z2100,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u15 Z619 15),Z1452,Z2265,Z3559⟩,⟨(R (R Z826 u79 79) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2653,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,(R Z1796 u97 97),(R Z2697 u114 114)⟩,⟨⟨Z329,Z3960,Z329,Z329⟩,Z1156,(R Z2006 u111 111),Z3003⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3339⟩,⟨(R Z670 u79 79),Z1504,(R u48 Z2332 48),Z3618⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3878,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z985 18),(R u98 Z1838 98),Z2859⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,Z1192,Z2040,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z541,Z1344,Z2198,Z3456⟩,⟨(R u15 Z729 15),Z1534,(R Z2376 u112 112),Z3680⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3907,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1071 u81 81) u117 117),(R (R Z1903 u97 97) u117 117),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4078,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1223,Z2076,(R Z3199 u61 61)⟩,⟨Z590,Z1400,(R u48 Z2235 48),Z3505⟩,⟨(R u48 Z790 48),(R Z1631 u31 31),Z2598,Z3735⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3935 u53 53) u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),(R u98 Z1948 98),(R u125 Z2957 125)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,(R Z2111 u97 97),(R u63 Z3271 63)⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2276,Z3575⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1756,Z2664,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3813,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z917,(R Z1770 u33 33),Z2678⟩,⟨⟨(R u15 Z308 15),Z3944,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1126,Z1962,Z2968⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,Z1264,Z2117,Z3318⟩,⟨(R u15 Z634 15),(R u125 Z1480 125),(R (R Z2300 u47 47) u61 61),Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,(R u34 Z1810 34),Z2773⟩,⟨⟨Z342,Z4035,Z342,Z342⟩,(R (R Z1177 u95 95) u119 119),(R u48 Z2013 48),Z3071⟩,⟨(R u15 Z518 15),(R u18 Z1303 18),(R u98 Z2158 98),Z3412⟩,⟨Z703,Z1510,(R u48 Z2343 48),Z3635⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3883,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),Z1852,(R Z2881 u55 55)⟩,⟨⟨Z399,Z4062,Z399,Z399⟩,Z1205,Z2053,(R u127 (R u125 Z3153 125) 127)⟩,⟨Z554,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1542,(R u48 Z2448 48),Z3691⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3915,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1081 18),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1228,(R Z2088 u33 33),(R u125 Z3211 125)⟩,⟨Z604,Z1407,Z2243,Z3536⟩,⟨(R u48 Z796 48),(R (R Z1656 u95 95) u128 128),Z2630,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3829,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z934,Z1780,Z2682⟩,⟨⟨(R u15 Z315 15),Z3950,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1135,(R (R Z1982 u47 47) u55 55),Z2978⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,Z1274,(R u34 Z2128 34),Z3324⟩,⟨Z651,(R u125 Z1492 125),(R u125 Z2310 125),Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z967 u81 81),(R u34 Z1815 34),Z2794⟩,⟨⟨(R Z350 u79 79),Z4044,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1182,Z2021,(R Z3092 u59 59)⟩,⟨(R u15 Z525 15),(R u82 Z1323 82),Z2170,Z3432⟩,⟨Z718,Z1519,Z2361,Z3642⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3895,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1037,(R (R Z1877 u33 33) u53 53),Z2898⟩,⟨⟨Z403,Z4068,Z403,Z403⟩,Z1213,(R Z2061 u112 112),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z561 u79 79),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 Z2224 48),Z3489⟩,⟨(R u48 (R u15 Z781 15) 48),Z1551,(R u48 (R Z2459 u47 47) 48),Z3716⟩⟩,⟨⟨⟨Z281,Z3923,Z281,Z281⟩,(R u18 Z1089 18),(R u98 Z1932 98),(R u125 Z2943 125)⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,Z2094,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z616 u92 92),Z1418,Z2257,Z3543⟩,⟨Z817,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z940 u17 17),Z1792,Z2693⟩,⟨⟨Z319,Z3957,Z319,Z319⟩,(R (R Z1153 u31 31) u55 55),Z1988,Z2992⟩,⟨⟨Z501,(R (R Z4160 u53 53) u117 117),Z501,Z501⟩,(R Z1286 u81 81),(R u34 Z2135 34),Z3333⟩,⟨Z664,Z1501,Z2329,Z3615⟩⟩,⟨⟨⟨Z172,Z3874,Z172,Z172⟩,(R u18 Z972 18),(R u98 Z1829 98),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z363,Z4049,Z363,Z363⟩,Z1189,(R u48 Z2029 48),Z3111⟩,⟨(R u15 Z531 15),(R Z1337 u92 92),(R (R Z2193 u47 47) u59 59),Z3445⟩,⟨Z722,Z1529,Z2365,Z3661⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3902,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1052,Z1893,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4075,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,Z2065,Z3196⟩,⟨Z575,Z1395,(R u48 Z2230 48),Z3496⟩,⟨(R u15 Z785 15),(R Z1628 u31 31),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3724⟩⟩,⟨⟨⟨Z288,Z3929,Z288,Z288⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z2948⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1247,Z2102,(R u63 Z3268 63)⟩,⟨(R u15 Z620 15),Z1453,Z2269,Z3560⟩,⟨(R (R Z827 u79 79) u112 112),Z1746,Z2654,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,Z1799,(R Z2699 u114 114)⟩,⟨⟨Z330,Z4019,Z330,Z330⟩,Z1158,(R (R Z2008 u111 111) u119 119),Z3004⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3341⟩,⟨Z671,Z1506,(R u48 Z2333 48),Z3619⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3879,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z997 82),(R u98 Z1839 98),Z2872⟩,⟨⟨Z388,Z4055,Z388,Z388⟩,Z1197,Z2041,(R (R Z3121 u92 92) u123 123)⟩,⟨Z542,Z1349,Z2200,Z3458⟩,⟨(R u15 Z735 15),Z1538,(R Z2377 u112 112),Z3683⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3908,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1072 u81 81) u117 117),Z1905,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,Z2077,(R Z3200 u61 61)⟩,⟨Z593,Z1401,(R u48 Z2236 48),Z3517⟩,⟨Z791,Z1646,(R (R Z2616 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3936,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1115 82),(R u98 Z1949 98),Z2958⟩,⟨⟨Z455,(R (R Z4128 u53 53) u117 117),Z455,Z455⟩,(R Z1256 u17 17),(R Z2112 u97 97),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u15 Z630 15),(R (R Z1470 u31 31) u61 61),Z2283,Z3578⟩,⟨(R u82 Z906 82),Z1763,Z2665,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R u65 Z24 65),(R u65 Z24 65)⟩,Z922,Z1777,Z2679⟩,⟨⟨(R u15 Z309 15),Z3945,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1129,Z1965,Z2969⟩,⟨⟨Z488,(R (R Z4153 u53 53) u117 117),Z488,Z488⟩,Z1265,(R u34 Z2119 34),Z3319⟩,⟨Z638,(R u125 Z1482 125),(R (R Z2302 u47 47) u61 61),Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,(R u34 Z1811 34),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2016 48),Z3085⟩,⟨(R u15 Z519 15),(R u18 Z1306 18),(R u98 Z2160 98),Z3417⟩,⟨Z707,Z1513,(R u48 Z2344 48),Z3637⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),Z1854,(R Z2883 u55 55)⟩,⟨⟨Z400,Z4063,Z400,Z400⟩,Z1210,Z2056,(R u127 (R u125 Z3154 125) 127)⟩,⟨Z558,Z1381,(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨Z777,Z1545,(R u48 (R Z2456 u47 47) 48),Z3697⟩⟩,⟨⟨⟨Z275,Z3916,Z275,Z275⟩,(R u18 Z1083 18),(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1230,(R Z2089 u33 33),(R u125 Z3212 125)⟩,⟨Z609,Z1411,Z2247,Z3538⟩,⟨(R u48 Z797 48),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2641 u119 119) u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z935,Z1789,Z2683⟩,⟨⟨Z316,Z3951,Z316,Z316⟩,Z1141,(R (R Z1983 u47 47) u55 55),(R Z2989 u50 50)⟩,⟨⟨Z495,Z4157,Z495,Z495⟩,Z1277,(R u34 Z2131 34),Z3325⟩,⟨Z652,(R u125 Z1493 125),(R u125 Z2319 125),Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z969 u81 81),(R u98 Z1826 98),Z2795⟩,⟨⟨(R Z351 u79 79),(R (R Z4045 u53 53) u117 117),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1184,(R u48 Z2025 48),(R Z3093 u59 59)⟩,⟨Z528,(R u82 Z1331 82),Z2174,Z3434⟩,⟨Z719,Z1525,Z2362,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3896,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1046 u17 17) u53 53),Z1880,Z2901⟩,⟨⟨Z404,Z4069,Z404,Z404⟩,Z1214,(R Z2062 u112 112),(R u125 (R Z3175 u117 117) 125)⟩,⟨(R Z563 u79 79),(R (R Z1391 u92 92) u123 123),Z2226,Z3491⟩,⟨(R u15 Z782 15),Z1606,(R u48 (R Z2460 u47 47) 48),Z3718⟩⟩,⟨⟨⟨Z282,Z3924,Z282,Z282⟩,(R u18 Z1094 18),(R u98 Z1936 98),(R u125 Z2944 125)⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1236,Z2096,(R u63 Z3265 63)⟩,⟨(R Z617 u92 92),Z1420,Z2258,Z3546⟩,⟨Z820,(R u98 Z1736 98),Z2647,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z941 u17 17),(R Z1794 u97 97),(R Z2694 u114 114)⟩,⟨⟨(R u15 Z320 15),Z3958,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1154 u31 31) u55 55),Z1991,Z2994⟩,⟨⟨Z504,(R (R Z4161 u53 53) u117 117),Z504,Z504⟩,(R Z1287 u81 81),(R u34 Z2137 34),Z3335⟩,⟨(R Z667 u79 79),Z1502,(R u48 Z2330 48),Z3616⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,(R u18 Z981 18),(R u98 Z1836 98),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z384,Z4050,Z384,Z384⟩,Z1190,(R u48 Z2031 48),(R (R Z3118 u123 123) u128 128)⟩,⟨Z532,Z1341,(R (R Z2195 u47 47) u59 59),Z3449⟩,⟨Z723,Z1530,Z2374,Z3668⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3903,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,(R (R Z1899 u97 97) u117 117),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,Z2067,Z3197⟩,⟨Z581,Z1398,Z2231,Z3498⟩,⟨(R u48 (R u15 Z786 15) 48),(R Z1629 u31 31),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3726⟩⟩,⟨⟨⟨Z293,Z3930,Z293,Z293⟩,(R u82 Z1109 82),(R u98 Z1943 98),(R u125 Z2955 125)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,Z2103,(R u63 Z3269 63)⟩,⟨(R u15 Z621 15),Z1455,(R Z2271 u112 112),Z3572⟩,⟨(R (R Z828 u79 79) u112 112),Z1752,Z2655,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u34 Z1800 34),Z2753⟩,⟨⟨Z332,(R (R Z4029 u53 53) u117 117),Z332,Z332⟩,Z1161,(R (R Z2009 u111 111) u119 119),Z3007⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u18 Z1297 18),(R u98 Z2152 98),Z3375⟩,⟨Z694,Z1507,Z2339,Z3620⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,(R u82 Z999 82),(R u98 Z1840 98),Z2875⟩,⟨⟨Z395,Z4059,Z395,Z395⟩,Z1199,Z2043,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z546,(R (R Z1363 u31 31) u59 59),Z2205,Z3460⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1539,(R Z2378 u112 112),Z3684⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3912,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1074 u81 81) u117 117),(R u34 Z1906 34),Z2912⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1225,Z2080,(R Z3201 u61 61)⟩,⟨Z595,Z1403,(R u48 Z2240 48),Z3521⟩,⟨(R u48 Z792 48),(R (R Z1653 u92 92) u95 95),(R (R Z2619 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨Z300,Z3937,Z300,Z300⟩,(R u82 Z1119 82),(R u98 Z1950 98),(R Z2962 u123 123)⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,(R Z1259 u17 17),(R Z2114 u97 97),(R u63 Z3273 63)⟩,⟨(R u15 Z631 15),(R (R Z1471 u31 31) u61 61),Z2285,Z3579⟩,⟨(R u82 Z907 82),Z1766,(R Z2670 u50 50),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1778,Z2680⟩,⟨⟨Z310,Z3946,Z310,Z310⟩,Z1130,Z1971,Z2971⟩,⟨⟨Z489,Z4154,Z489,Z489⟩,Z1267,(R u34 Z2122 34),Z3320⟩,⟨Z643,(R u125 Z1483 125),(R u125 Z2308 125),Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z964 u81 81),(R u34 Z1812 34),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R Z347 u79 79),Z4039,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2019 48),Z3087⟩,⟨Z522,(R u82 Z1319 82),(R u98 Z2163 98),Z3422⟩,⟨Z711,Z1515,(R u48 Z2345 48),Z3639⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1023,Z1867,(R Z2884 u55 55)⟩,⟨⟨Z401,Z4064,Z401,Z401⟩,Z1211,(R Z2058 u112 112),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z559 u79 79),(R (R Z1388 u92 92) u95 95),(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨(R u15 Z778 15),Z1546,(R u48 (R Z2457 u47 47) 48),Z3704⟩⟩,⟨⟨⟨Z276,Z3917,Z276,Z276⟩,(R u18 Z1087 18),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1231,Z2091,Z3222⟩,⟨(R Z614 u92 92),Z1412,Z2252,Z3540⟩,⟨Z814,(R u34 Z1723 34),(R (R Z2642 u119 119) u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,Z936,Z1790,Z2690⟩,⟨⟨(R u15 Z317 15),Z3955,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1150 u31 31),(R (R Z1984 u47 47) u55 55),(R Z2990 u50 50)⟩,⟨⟨Z497,(R (R Z4158 u53 53) u117 117),Z497,Z497⟩,(R Z1282 u81 81),(R u34 Z2132 34),Z3327⟩,⟨Z653,(R Z1494 u95 95),(R u125 Z2322 125),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,(R u98 Z1827 98),Z2799⟩,⟨⟨(R Z352 u79 79),Z4046,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1186,(R u48 Z2026 48),(R Z3094 u59 59)⟩,⟨(R u15 Z529 15),(R u82 Z1332 82),Z2179,Z3437⟩,⟨Z720,Z1527,Z2363,Z3649⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3900,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1048 u17 17) u53 53),Z1882,Z2904⟩,⟨⟨Z405,Z4073,Z405,Z405⟩,Z1215,(R Z2063 u112 112),Z3177⟩,⟨(R Z564 u79 79),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u48 Z2228 48),Z3493⟩,⟨(R u15 Z783 15),Z1617,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3719⟩⟩,⟨⟨⟨Z283,Z3925,Z283,Z283⟩,(R u18 Z1095 18),(R u98 Z1937 98),(R u125 Z2945 125)⟩,⟨⟨(R u65 Z443 65),(R (R Z4119 u53 53) u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1239,Z2097,(R u63 Z3266 63)⟩,⟨Z618,Z1447,Z2259,Z3553⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1739 98),Z2652,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3837,(R u1 Z101 1),(R u1 Z101 1)⟩,Z948,(R Z1795 u97 97),(R Z2696 u114 114)⟩,⟨⟨Z323,Z3959,Z323,Z323⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z2995⟩,⟨⟨(R Z507 u66 66),Z4162,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1288,(R u98 Z2145 98),Z3337⟩,⟨(R Z668 u79 79),Z1503,(R u48 Z2331 48),Z3617⟩⟩,⟨⟨⟨Z185,Z3876,Z185,Z185⟩,(R u18 Z983 18),(R u98 Z1837 98),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z386,Z4053,Z386,Z386⟩,Z1191,Z2034,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z536,Z1343,(R (R Z2196 u47 47) u59 59),Z3452⟩,⟨(R u15 Z726 15),Z1532,Z2375,Z3670⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3906,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1063,(R (R Z1901 u97 97) u117 117),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4077,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1222,Z2070,(R Z3198 u61 61)⟩,⟨Z588,Z1399,Z2233,Z3500⟩,⟨(R u48 (R u15 Z787 15) 48),(R Z1630 u31 31),Z2594,Z3733⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3934,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),(R u98 Z1944 98),(R u125 Z2956 125)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,Z2106,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u15 Z622 15),Z1464,(R Z2275 u112 112),Z3574⟩,⟨(R u18 Z890 18),Z1754,Z2656,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3849,(R u65 Z115 65),(R u65 Z115 65)⟩,Z960,(R u34 Z1801 34),Z2767⟩,⟨⟨Z333,Z4030,Z333,Z333⟩,Z1167,(R (R Z2010 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨⟨(R u15 Z513 15),Z4166,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1299 18),(R u98 Z2154 98),Z3382⟩,⟨Z695,Z1508,(R u48 Z2341 48),Z3632⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1000 82),(R u98 Z1841 98),Z2878⟩,⟨⟨Z397,(R (R Z4060 u53 53) u117 117),Z397,Z397⟩,Z1200,Z2044,(R (R Z3123 u92 92) u128 128)⟩,⟨Z547,(R (R Z1364 u31 31) u59 59),Z2211,Z3462⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1540,(R Z2379 u112 112),Z3686⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3913 u53 53) u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R u34 Z1910 34),Z2922⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1226,Z2083,(R u125 Z3208 125)⟩,⟨Z598,Z1404,(R u48 Z2241 48),Z3524⟩,⟨(R u48 Z793 48),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3745⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3938,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1120 82),Z1955,Z2965⟩,⟨⟨(R Z483 u2 2),Z4130,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1260 u17 17),(R Z2115 u97 97),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u15 Z632 15),(R (R Z1473 u31 31) u61 61),(R (R Z2297 u47 47) u61 61),Z3582⟩,⟨(R u82 Z910 82),(R Z1768 u33 33),(R Z2671 u50 50),Z3799⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
