import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3825639475) (lf 13429734148749316948012) (lf 141838208024582)) (node (lf 12013707411) (lf 68723839311901) (lf 7047159865) (lf 12013707411)) (node (lf 105563922071696) (lf 5369315342) (lf 3178861) (lf 105563922071696)) (node (lf 26941189349391) (lf 14094516378) (lf 138554169589866) (lf 26941189349391))) (node (node (lf 13745036271623) (lf 30239925518358) (lf 62129454063665) (lf 13745036271623)) (node (lf 47832446984199) (lf 630857) (lf 16980541660) (lf 47832446984199)) (node (lf 100616656707719) (lf 63227757764691) (lf 85772107743256) (lf 100616656707719)) (node (lf 35737416622121) (lf 6241853473) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 13624270987) (lf 3825541145) (lf 63779392602162) (lf 13624270987)) (node (lf 1270030489893355530) (lf 7047028807) (lf 3195173) (lf 1270030489893355530)) (node (lf 58827026571307) (lf 14832804051) (lf 1425454) (lf 58827026571307)) (node (lf 132503030849681) (lf 57181517660198) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1187857) (lf 12550815914) (lf 8389566549) (lf 1187857)) (node (lf 990879889489084556) (lf 128656552321162) (lf 3195205) (lf 990879889489084556)) (node (lf 1053937981860438154) (lf 5973401625) (lf 105565599039546) (lf 1053937981860438154)) (node (lf 63225878470707) (lf 59380809351242) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 132507057873069) (lf 9799024774)) (node (lf 12013756563) (lf 35738221944865) (lf 6980042808) (lf 12013756563)) (node (lf 1482925) (lf 663629) (lf 3285391) (lf 1482925)) (node (lf 26391433527310) (lf 8389369933) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 110511187435657) (lf 1515577) (lf 62129386946608) (lf 110511187435657)) (node (lf 118207768879251) (lf 1745101) (lf 3187075) (lf 118207768879251)) (node (lf 1035927981128999046) (lf 1522279351851835410) (lf 131951596797976) (lf 1035927981128999046)) (node (lf 62126769446957) (lf 6174736416) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 7453250302387237781643) (lf 106115288719513) (lf 16443662515) (lf 7453250302387237781643)) (node (lf 10537361547) (lf 14027399367) (lf 3326245) (lf 10537361547)) (node (lf 58827026554891) (lf 16443482325) (lf 1753174) (lf 58827026554891)) (node (lf 106114751733905) (lf 1908841) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 97316510998665) (lf 102816283967642) (lf 139104664330421) (lf 97316510998665)) (node (lf 35736342732817) (lf 5436448781) (lf 3211591) (lf 35736342732817)) (node (lf 4094009387) (lf 5973286937) (lf 126456722931776) (lf 4094009387)) (node (lf 11289920815357093109778) (lf 130307900334251) (lf 11289920815357093109778) (lf 11289920815357093109778)))) (node (node (node (lf 4764852231) (lf 12416622741) (lf 1135039063399416012) (lf 4764852231)) (node (lf 86321931657363) (lf 35738154827808) (lf 68727329235005) (lf 86321931657363)) (node (lf 56628540153895) (lf 7583965261) (lf 83572547584016) (lf 56628540153895)) (node (lf 792729753094504590) (lf 14832803997) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 2885804043) (lf 35737953558553) (lf 1085497268139327664) (lf 2885804043)) (node (lf 1253401) (lf 6912794631) (lf 3293443) (lf 1253401)) (node (lf 7046832169) (lf 14430134419) (lf 102265050841116) (lf 7046832169)) (node (lf 106114751783085) (lf 63229100089443) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 918828892453707914) (lf 864792845495992488) (lf 16309182643) (lf 918828892453707914)) (node (lf 1286173) (lf 15638077641) (lf 3309867) (lf 1286173)) (node (lf 102815948431499) (lf 48384350765078) (lf 1982578) (lf 102815948431499)) (node (lf 8855234388183685070992) (lf 7047274537) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850312) (lf 68723839311931) (lf 1990871) (lf 7674638256168252850312)) (node (lf 4362346521) (lf 15906480331) (lf 3293523) (lf 4362346521)) (node (lf 7315267629) (lf 14832787611) (lf 138551351017536) (lf 7315267629)) (node (lf 133603213615283) (lf 129207784521898) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 10134610055) (lf 31339772796967) (lf 1135039063399170220) (lf 10134610055)) (node (lf 954862087519248530) (lf 12953518256) (lf 68726725247036) (lf 954862087519248530)) (node (lf 10847144907794660253702) (lf 132505178579089) (lf 105562780467216) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 139103053717661) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476770955) (lf 35737953542169) (lf 64329148555347) (lf 11476770955)) (node (lf 7969822186296669536392) (lf 127007083520135) (lf 3211543) (lf 7969822186296669536392)) (node (lf 15637815465) (lf 7852433491) (lf 128653330300956) (lf 15637815465)) (node (lf 97318524493969) (lf 16242229475) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 3154239499) (lf 32989308665882) (lf 8389566579) (lf 3154239499)) (node (lf 121506840682651) (lf 1663051) (lf 3309875) (lf 121506840682651)) (node (lf 129204361715851) (lf 972895731106496662) (lf 126456051843126) (lf 129204361715851)) (node (lf 63225610018867) (lf 132506789404873) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 3422740499) (lf 35738221977629) (lf 1761463) (lf 3422740499)) (node (lf 106113677893777) (lf 5436432455) (lf 3309923) (lf 106113677893777)) (node (lf 15906218125) (lf 120960373571738) (lf 128658296356966) (lf 15906218125)) (node (lf 133603213598867) (lf 68726792478797) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 1138823) (lf 4094074931) (lf 13429788191944845393964) (lf 1138823)) (node (lf 10403111059) (lf 95507501207548606221221916) (lf 7785480280) (lf 10403111059)) (node (lf 160532187676712) (lf 5369282574) (lf 3244397) (lf 160532187676712)) (node (lf 26941189316623) (lf 1810525) (lf 133057014022256) (lf 26941189316623))) (node (node (lf 84122371432583) (lf 101717107957927) (lf 62129655578704) (lf 84122371432583)) (node (lf 10256632912558071889926) (lf 178126521466952) (lf 16980476124) (lf 10256632912558071889926)) (node (lf 100617059360903) (lf 63227623530515) (lf 1245208) (lf 100617059360903)) (node (lf 35737416622097) (lf 6241787937) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 11476885643) (lf 106115288719541) (lf 63228495937586) (lf 11476885643)) (node (lf 102814874558611) (lf 5973352521) (lf 3227941) (lf 102814874558611)) (node (lf 58827831877675) (lf 16443416787) (lf 1490998) (lf 58827831877675)) (node (lf 106114751766673) (lf 57181517430822) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 2951695242168969052168) (lf 12550815898) (lf 8389566517) (lf 2951695242168969052168)) (node (lf 990879889489035404) (lf 6241755211) (lf 3227973) (lf 990879889489035404)) (node (lf 1053944578930204810) (lf 729173) (lf 126456320278586) (lf 1053944578930204810)) (node (lf 63225610002451) (lf 59380809351210) (lf 63225610002451) (lf 63225610002451)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 139104127639725) (lf 1105927)) (node (lf 14161240211) (lf 35737953509409) (lf 2072701) (lf 14161240211)) (node (lf 12081004712) (lf 663625) (lf 3252619) (lf 12081004712)) (node (lf 26391433494542) (lf 6241755165) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 900812294115631238) (lf 35737953558581) (lf 132507057856689) (lf 900812294115631238)) (node (lf 100615582834823) (lf 14228750536) (lf 3195139) (lf 100615582834823)) (node (lf 1384489) (lf 118211795902611) (lf 138548666662936) (lf 1384489)) (node (lf 62126769446953) (lf 6174670880) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 86321394720907) (lf 101717107875993) (lf 134706483585203) (lf 86321394720907)) (node (lf 12550643867) (lf 14564270279) (lf 3162407) (lf 12550643867)) (node (lf 10994736881380184383498) (lf 16443416725) (lf 1884262) (lf 10994736881380184383498)) (node (lf 132504104607913) (lf 7584161895) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 6493974569610265067656) (lf 35738222026805) (lf 138554908754100) (lf 6493974569610265067656)) (node (lf 2214830097) (lf 7315628109) (lf 3162443) (lf 2214830097)) (node (lf 7315234859) (lf 729113) (lf 128655746220096) (lf 7315234859)) (node (lf 102816619602099) (lf 130307900137643) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 1135039063399415980) (lf 2617434119)) (node (lf 117108257235091) (lf 35737886392352) (lf 68727262249052) (lf 117108257235091)) (node (lf 30239724199943) (lf 5436448785) (lf 85771570872336) (lf 30239724199943)) (node (lf 96768768688294) (lf 16980353229) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 5033287691) (lf 4362543159) (lf 132506990543024) (lf 5033287691)) (node (lf 6789122479188201341064) (lf 56630687883271) (lf 3326211) (lf 6789122479188201341064)) (node (lf 7046897705) (lf 16309182611) (lf 105563585773596) (lf 7046897705)) (node (lf 97318524526737) (lf 194620672491619) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 1171471) (lf 833265998702641304) (lf 133605898215603) (lf 1171471)) (node (lf 33537319477275) (lf 15638143177) (lf 3211569) (lf 33537319477275)) (node (lf 129205167038635) (lf 48384350666774) (lf 2064508) (lf 129205167038635)) (node (lf 8855301943827363070096) (lf 7584161865) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 7674638256168252833928) (lf 68723570860085) (lf 1990839) (lf 7674638256168252833928)) (node (lf 4362346513) (lf 14832771277) (lf 3342675) (lf 4362346513)) (node (lf 11879686315) (lf 14832722075) (lf 126458199326806) (lf 11879686315)) (node (lf 102816619585683) (lf 1941613) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 11208351879) (lf 30790016974886) (lf 1974385) (lf 11208351879)) (node (lf 1237015) (lf 12953518240) (lf 139104664527069) (lf 1237015)) (node (lf 100617059377319) (lf 132505178546321) (lf 117657408552976) (lf 100617059377319)) (node (lf 1450033) (lf 139103053652125) (lf 1450033) (lf 1450033))) (node (node (lf 13624254603) (lf 4362543157) (lf 64329148424243) (lf 13624254603)) (node (lf 7969822190145161576584) (lf 117661167575174) (lf 3277079) (lf 7969822190145161576584)) (node (lf 15637881001) (lf 6241853525) (lf 131951865233436) (lf 15637881001)) (node (lf 132503030849705) (lf 16242262243) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 3154239495) (lf 32989308600346) (lf 7852679253) (lf 3154239495)) (node (lf 720662262378037388) (lf 1486246156249423882) (lf 3326269) (lf 720662262378037388)) (node (lf 129205167022219) (lf 1777753) (lf 128655075131446) (lf 129205167022219)) (node (lf 63225878454323) (lf 132506789404841) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 5570224147) (lf 68723839311925) (lf 133056343752886) (lf 5570224147)) (node (lf 106113677861009) (lf 5436399631) (lf 3342691) (lf 106113677861009)) (node (lf 1062946280693907596) (lf 14765670554) (lf 131956831289446) (lf 1062946280693907596)) (node (lf 1089971177462849682) (lf 68726792478765) (lf 1089971177462849682) (lf 1089971177462849682))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 13429788193594314162220) (lf 1204359)) (node (lf 12013723795) (lf 1581121) (lf 7785480248) (lf 12013723795)) (node (lf 1417385) (lf 4966629390) (lf 3309933) (lf 1417385)) (node (lf 25841409253391) (lf 8389369941) (lf 138554572243056) (lf 25841409253391))) (node (node (lf 110511187370119) (lf 12282388647) (lf 62129655578672) (lf 110511187370119)) (node (lf 10256777027746147745798) (lf 1679561) (lf 139104597410012) (lf 10256777027746147745798)) (node (lf 127005875364007) (lf 63227757748243) (lf 100065759117336) (lf 127005875364007)) (node (lf 62126769446959) (lf 5973352481) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13624369291) (lf 101717107974297) (lf 16443662563) (lf 13624369291)) (node (lf 10537361555) (lf 7047094345) (lf 3260709) (lf 10537361555)) (node (lf 32438747488267) (lf 14295916693) (lf 1523770) (lf 32438747488267)) (node (lf 132504104607917) (lf 56631426072614) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 114908697059469) (lf 12550750362) (lf 139104664576213) (lf 114908697059469)) (node (lf 1318945) (lf 7315497035) (lf 3293509) (lf 1318945)) (node (lf 1417261) (lf 5973385241) (lf 138550948364346) (lf 1417261)) (node (lf 11289668611578937106450) (lf 59380809154602) (lf 11289668611578937106450) (lf 11289668611578937106450)))) (node (node (node (lf 1543626759) (lf 12148170901) (lf 139104396091597) (lf 1543626759)) (node (lf 14161436819) (lf 35738154893360) (lf 68727329366109) (lf 14161436819)) (node (lf 1368103) (lf 925777) (lf 3187075) (lf 1368103)) (node (lf 25841342136334) (lf 8389369885) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 1138699) (lf 3825655861) (lf 132506990739664) (lf 1138699)) (node (lf 118207768879239) (lf 1630279) (lf 3260675) (lf 118207768879239)) (node (lf 3288670247) (lf 16309199059) (lf 1277980) (lf 3288670247)) (node (lf 62126769446929) (lf 5906235424) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 95118293082253) (lf 106115288703129) (lf 16309313747) (lf 95118293082253)) (node (lf 12550627475) (lf 13490512009) (lf 3211559) (lf 12550627475)) (node (lf 102816082665643) (lf 48934106488855) (lf 1917034) (lf 102816082665643)) (node (lf 132503030800529) (lf 62129454243881) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 7674566190327676371080) (lf 35738222026797) (lf 134706416484532) (lf 7674566190327676371080)) (node (lf 4362346525) (lf 14027432139) (lf 3195211) (lf 4362346525)) (node (lf 4094042157) (lf 119311441764505) (lf 131954281152576) (lf 4094042157)) (node (lf 100617462112403) (lf 129758144512202) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 4764917767) (lf 16443154581) (lf 1080994218401956012) (lf 4764917767)) (node (lf 99516339658901) (lf 106115288670369) (lf 68727262249020) (lf 99516339658901)) (node (lf 56628540203047) (lf 7583965257) (lf 1179664) (lf 56628540203047)) (node (lf 96768768688270) (lf 14832738461) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 2885902347) (lf 3825655849) (lf 132506722107568) (lf 2885902347)) (node (lf 7969714099905612644488) (lf 12027736550504451858438) (lf 3350935) (lf 7969714099905612644488)) (node (lf 12416524455) (lf 1089988771796639890) (lf 117658213859356) (lf 12416524455)) (node (lf 132503030849709) (lf 194621209362531) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1140973575) (lf 1531963) (lf 1099011914909499570) (lf 1140973575)) (node (lf 3394471143134332141588) (lf 14564270217) (lf 3162419) (lf 3394471143134332141588)) (node (lf 102816082649227) (lf 14564384979) (lf 102266795671606) (lf 102816082649227)) (node (lf 1466419) (lf 7584161833) (lf 1466419) (lf 1466419))) (node (node (lf 1204243) (lf 68723570860077) (lf 1892567) (lf 1204243)) (node (lf 88521223381137) (lf 15906513101) (lf 3318163) (lf 88521223381137)) (node (lf 15906218155) (lf 14161633435) (lf 131955757547606) (lf 15906218155)) (node (lf 133603213631667) (lf 68727060930667) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 13355835527) (lf 30790016974870) (lf 62129722695761) (lf 13355835527)) (node (lf 47832447000599) (lf 12953452704) (lf 139104597410012) (lf 47832447000599)) (node (lf 96218610196615) (lf 114912656949392) (lf 126453501706256) (lf 96218610196615)) (node (lf 35737416622125) (lf 1135028616360984732) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 10403045515) (lf 4362543145) (lf 63779392733266) (lf 10403045515)) (node (lf 7969822190145161560200) (lf 126457260597382) (lf 3244315) (lf 7969822190145161560200)) (node (lf 1400875) (lf 7852466261) (lf 133051376877596) (lf 1400875)) (node (lf 106114751783057) (lf 1892455) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 32438948806682) (lf 7852679221) (lf 96216999387275)) (node (lf 8117288054694580748428) (lf 13758980235) (lf 3350935) (lf 8117288054694580748428)) (node (lf 837765199746654346) (lf 729175) (lf 131953610063926) (lf 837765199746654346)) (node (lf 63225475784723) (lf 128108541313192) (lf 63225475784723) (lf 63225475784723))) (node (node (lf 5570453523) (lf 35738221912093) (lf 7852597305) (lf 5570453523)) (node (lf 88521156264080) (lf 5033746447) (lf 3211625) (lf 88521156264080)) (node (lf 1433647) (lf 14765605018) (lf 138553901154406) (lf 1433647)) (node (lf 1089973376486105234) (lf 68727060930637) (lf 1089973376486105234) (lf 1089973376486105234))))) (node (node (node (node (lf 1204363) (lf 3825639445) (lf 139104396091627) (lf 1204363)) (node (lf 14161207443) (lf 35738222010401) (lf 7785349176) (lf 14161207443)) (node (lf 1482921) (lf 1712209) (lf 3342701) (lf 1482921)) (node (lf 26391433527334) (lf 6241820701) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 92919001391241) (lf 828762948696850582) (lf 62129655382064) (lf 92919001391241)) (node (lf 100615582834835) (lf 1745097) (lf 3162371) (lf 100615582834835)) (node (lf 127005338427527) (lf 1522263958689046546) (lf 117657945423896) (lf 127005338427527)) (node (lf 62125695688721) (lf 6174736464) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 13624500363) (lf 106115288719529) (lf 16443662547) (lf 13624500363)) (node (lf 102814874558603) (lf 7047159881) (lf 3309861) (lf 102814874558603)) (node (lf 58827831894059) (lf 14832836821) (lf 1572928) (lf 58827831894059)) (node (lf 132503030833297) (lf 1044962122311188646) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 114909770817679) (lf 102816283967642) (lf 139104664576181) (lf 114909770817679)) (node (lf 2214830105) (lf 6241787981) (lf 3342661) (lf 2214830105)) (node (lf 3288703019) (lf 729161) (lf 117660629778496) (lf 3288703019)) (node (lf 11289920813158069854226) (lf 58830449360938) (lf 11289920813158069854226) (lf 11289920813158069854226)))) (node (node (node (lf 2617368583) (lf 16443154611) (lf 139104396091565) (lf 2617368583)) (node (lf 7748434236364146507923) (lf 35738154893344) (lf 68727329366077) (lf 7748434236364146507923)) (node (lf 30239724216359) (lf 663569) (lf 3219847) (lf 30239724216359)) (node (lf 97318524510375) (lf 16980353237) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 1812062219) (lf 35737953558569) (lf 132506990739632) (lf 1812062219)) (node (lf 963870385950048390) (lf 6912925767) (lf 3285391) (lf 963870385950048390)) (node (lf 3825606697) (lf 16309215443) (lf 100066027552796) (lf 3825606697)) (node (lf 91882494582086001678942224) (lf 1859683) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 112710479126669) (lf 106115288604825) (lf 16309313715) (lf 112710479126669)) (node (lf 12550627467) (lf 14564335817) (lf 3162411) (lf 12550627467)) (node (lf 129204361732267) (lf 48384350765126) (lf 1966192) (lf 129204361732267)) (node (lf 132504104607889) (lf 7047274569) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 7674638256168252850316) (lf 35738222026781) (lf 1990887) (lf 7674638256168252850316)) (node (lf 2214797329) (lf 14832738507) (lf 3162451) (lf 2214797329)) (node (lf 3288702989) (lf 119311441666201) (lf 133053792796736) (lf 3288702989)) (node (lf 102816485367955) (lf 129758144512170) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 1135037413930401964) (lf 13355786375)) (node (lf 117108525703317) (lf 106115221553312) (lf 68727262117948) (lf 117108525703317)) (node (lf 56628003266567) (lf 7583965201) (lf 100065222246416) (lf 56628003266567)) (node (lf 96768768655502) (lf 16980353181) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 5033385995) (lf 3825655833) (lf 1990771) (lf 5033385995)) (node (lf 7969822190145161576596) (lf 118210990497927) (lf 3162391) (lf 7969822190145161576596)) (node (lf 12416589993) (lf 5973385299) (lf 126454307012636) (lf 12416589993)) (node (lf 106114751783081) (lf 15705358563) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 3154255887) (lf 32989308665898) (lf 2007157) (lf 3154255887)) (node (lf 3394471143134332141580) (lf 8560262142083443769480) (lf 3277107) (lf 3394471143134332141580)) (node (lf 129205167055019) (lf 14430134423) (lf 105565330604086) (lf 129205167055019)) (node (lf 32439284441139) (lf 13282160193960348811304) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1812127763) (lf 68723570860061) (lf 1892535) (lf 1812127763)) (node (lf 106113677893785) (lf 15906611405) (lf 3162467) (lf 106113677893785)) (node (lf 15906250925) (lf 14765670602) (lf 138552827412566) (lf 15906250925)) (node (lf 133602945163411) (lf 62129722712109) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 11208417415) (lf 30790016876566) (lf 62129722695729) (lf 11208417415)) (node (lf 47832446984211) (lf 106115221553312) (lf 16980541676) (lf 47832446984211)) (node (lf 127005338443943) (lf 1728595) (lf 138548129792016) (lf 127005338443943)) (node (lf 62125695688749) (lf 6241853521) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 11476787339) (lf 4362543129) (lf 63779392733234) (lf 11476787339)) (node (lf 1269787) (lf 5973286983) (lf 3178789) (lf 1269787)) (node (lf 32438747504683) (lf 5973385237) (lf 138548935098396) (lf 32438747504683)) (node (lf 132504104607919) (lf 57181517660230) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 96216999387271) (lf 102816351084699) (lf 68727329415221) (lf 96216999387271)) (node (lf 990879889489084564) (lf 15772246155) (lf 3178821) (lf 990879889489084564)) (node (lf 1053944579064430763) (lf 5973401625) (lf 138550679928886) (lf 1053944579064430763)) (node (lf 32439284424723) (lf 1925227) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 10403094675) (lf 68723839311917) (lf 7852466233) (lf 10403094675)) (node (lf 105563922071704) (lf 5369315398) (lf 3342697) (lf 105563922071704)) (node (lf 26941189349415) (lf 120960373571738) (lf 131957099724906) (lf 26941189349415)) (node (lf 1482805) (lf 68727060930605) (lf 1482805) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a22c3c2cf0555 0xdbc155452986d6 0x162e1e584828b13 0x16362a783170a29) (w 0x140a2c7c2ed0b0d 0xa8c20184e30a16 0x16460ab81988807 0xa4a2c9c115030d)) (q (w 0x55c2a24595834a 0x51c0c445978a82 0xeb424084288b33 0x7e4004459b8526) (w 0x135628684d48b3b 0x79e08181e7097e 0xa322cfc2330435 0x9cc24a45a184e2))) (q (q (w 0x101c21645a388c6 0x169e126810a8b4b 0x222d4c1cb053d 0x139a2d5c0c50192) (w 0x16b626482a3096a 0x16222d3c24f0b4d 0x20c057458986da 0x16c60d8829c8b5f)) (q (w 0x135a2d9c3930555 0x12be26281e9095e 0x1322262c4df0545 0x139c25ac103096a) (w 0x64a103c2a3040e 0x6fc14c44c982ae 0x16d60e2829c89af 0x16de138826f0a7d)))) (q (q (q (w 0x15322dcc3cb0785 0x16f62a885bb8762 0x10cc21782d107b9 0x46c0db81968b7f) (w 0x170e0f582608b83 0xb3e16782d30869 0xb4e082810904a5 0x1aa2e2c0cb01f9)) (q (w 0x105a01cc039007e 0x171e21a842f05ea 0x4ec16b45c98276 0x173610582628b97) (w 0x425f850d094d 0x5040a485cf8206 0x174e1b584868ba3 0x22eac4590aa5))) (q (q (w 0x1102253c4a9094e 0x8dc29144a988b2 0x174e11b85d28baf 0x124a2ecc1150789) (w 0x1141f845db871a 0xb4418e45dd8086 0xa4a18ec42f0866 0x101c1f745df8466)) (q (w 0x178e22b849c8bc3 0x10a22f2c4570941 0x17a61e585e7862e 0x151a2f5c4070939) (w 0xe3c2d945ed8466 0x178a2f7c3770b67 0xdea2f1c43d07e6 0xd0c19a45f1819a))))) (q (q (q (q (w 0x17d612382988be7 0x128a2fbc3f30945 0x143427745f98692 0x13aa26fc4df09df) (w 0x66c21344eb8a1a 0x17f61fa84988bf7 0x109a197c32f0701 0xd1c15545ff87ea)) (q (w 0x74e08481d28c03 0xb82301c2f105c1 0xec42b54605808a 0x178c1f046078ad2) (w 0xa6c09b82528bc7 0x7d41344609853a 0x16b62d681028c17 0x40a306c3170759))) (q (q (w 0xbbc1bd44af895e 0x116424342ef8702 0x11c423a83b88c1f 0xdec30283768c23) (w 0x184e140828e8c0b 0x112e107844b08d9 0x120a30ac2f7082d 0x10ba30bc3c908ae)) (q (w 0xfd41f046198396 0x187607b829a8c37 0xfc230fc20f04c1 0xc34211462185be) (w 0x189602580488c47 0xea2313c30b0759 0x139c1514629871a 0xefe1e583be89cf)))) (q (q (q (w 0x18ae04e82370439 0xa8a316c0f10751 0x139415144e389c6 0x100e0b8840289cb) (w 0xe0226fc4df0545 0xe3c24e462f819e 0x18ce11882928c63 0x2258c4b10001)) (q (w 0x12ac00044b38966 0x625680008957 0x40a256c4bf0205 0x130c08144bf8982) (w 0x40e26381028983 0x13da151c4e10545 0x143425b44c38a1a 0x131e28684ca896f))) (q (q (w 0x13b2265c50d099d 0x143c25544cf8a1e 0x12fe28784be8957 0x1302151c50f0545) (w 0x142c27144c18a16 0x6284800089c3 0x12c2271c4f509e1 0x13d427244b189ea)) (q (w 0x136e26e84da89cb 0x112a259c4dd0965 0x9bc147444b8686 0x13b616185ac89bb) (w 0x13c61e783d10b59 0x98a27ac04302c1 0x9fc25a44f78116 0x142e0e2810a8a13)))))) (q (q (q (q (q (w 0x17ea286c2290535 0xd0c250450f87e6 0x18d60ba84188bf7 0x121a31bc01b0011) (w 0x13942824639846e 0x13f41eb45058802 0x2b400444fd897e 0xffc1fe85ac8c77)) (q (w 0x18fe1fa84228c7b 0x1872320c1d504c5 0xc341d346438492 0xe641cd82aa8c8b) (w 0x141e25a85068737 0xf54214812f0909 0x19261fa84928c8f 0xa72200c5030801))) (q (q (w 0xb44217464b839e 0x73c21a42d18866 0xb9c17182fe8c9b 0xcc00684b28c9f) (w 0xca2259c30305fe 0x19461a7835300f6 0x1ec19484b309e5 0x1942194c34f06a6)) (q (w 0x1f419344b389be 0xa7a26fc43f087a 0x194e07c84f3839e 0xc0c17f803305b5) (w 0x10a4175840285b7 0x128a17fc3cb0846 0xb8c1f04303880e 0x103c24f42eb85d6)))) (q (q (q (w 0x100e22c864887c3 0x127232ac37304c5 0x32c131465787e6 0x196e06382648cb3) (w 0x23427b465d82b6 0x197e1fe842289ef 0x22c330c2e106f9 0x22e3028335000e)) (q (w 0xeaa331c5e5090d 0xe441554665871a 0xbdc31a4667872a 0x131231ac3ed07e2) (w 0x178a275c2db09d6 0xdec1be831f05b2 0xd1c17985868bc7 0x161e138828e85e7))) (q (q (w 0x7ea334c40b0945 0x19ae13082650112 0x18fa336c3070865 0x134035466f861a) (w 0x6bc25f84d28ce3 0x117c0ec843e835f 0x129622584a488bf 0x125a049c093011d)) (q (w 0x6ac25a44d388b2 0x4441e046738352 0x70c2d343d187a2 0x10c233ac29b053a) (w 0xf6c30c467787e6 0x19e61ae83ac8c33 0x105233dc40d0945 0x1084149467d8552))))) (q (q (q (q (w 0x127a33fc3ad0912 0xbdc216468188ce 0x23419a442d8556 0x1a16109829a8d07) (w 0x1a1e23184610c79 0x5bc174833f040d 0x35606b80d5025e 0x126206bc15704d1)) (q (w 0xf5431e416f84ee 0x9ec147420787a6 0x68425642e98476 0x684081433f833a) (w 0x32c1324689833a 0x1a3602f81968d17 0xa72347c15704c9 0xfcc336469181ca))) (q (q (w 0x1a4e0f882608cdb 0x1a560e4824f053d 0xa7234bc24d0535 0x30c06f46998386) (w 0x99404482608d37 0x111c1a1846c8d3b 0x3ae075852c8687 0x7ea223c5b306f5)) (q (w 0x6d42df469f841e 0xfec24a46a1820a 0x1a961d8843c8d47 0x86a265c4cb0959) (w 0x71414c46a783c2 0x1aae1cb837c8d53 0x18bc19a834106f9 0xe3c2fd84468d5b)))) (q (q (q (w 0x9cc12b438f854e 0xec421f41d783ae 0xfbc17883f0888f 0x1abe02b851485e3) (w 0xc02204c40907dd 0x184c29646b1861a 0x95a309c5530a8e 0x6c408546b384e2)) (q (w 0xf431b46b5836e 0x1a7401ec1950326 0x53435bc2650c6f 0x127c1a4846c8d73) (w 0x159a35dc4a30693 0xabc2b346bd86ba 0xd2433445678ad2 0x17e423643498816))) (q (q (w 0x19a620786a08bf3 0x102e0a7840b07dd 0x11aa350c20b04c1 0xdac290446b8bf2) (w 0x10be203842e8bf3 0x13ee25a84fb0769 0x1afe1c082ef05c1 0x1b062e681fb04c5)) (q (w 0x55c361c2f70829 0x1a84362c4a1093e 0x23413146c78426 0x1532364c0cd0702) (w 0x1b0c25046cb87ea 0x1b3610986c3893e 0x1b3e0c981570b8d 0x1152363c6c70535))))))) (q (q (q (q (q (q (w 0x47434646d186e2 0x554004810b0da7 0x17400446d5829a 0x1b540ca86d780be) (w 0x6400f81968dab 0x1b6e2d984a28db3 0x13b236ec14f0811 0x5b4097820505ce)) (q (w 0x109424a84930846 0x1b7e064837c89db 0x1092370c30d0755 0x73408546e38796) (w 0xa405a46e5838e 0x1ba6203849e8dcf 0xaaa375c64b0a29 0x32c1bd46ed8636))) (q (q (w 0x1bc60a383e28ddf 0xf12319c0f10c65 0xdac29346f38762 0x1bd61b585228a4f) (w 0x1bde0db8247053d 0x64a293c35d0a4d 0x11e435e46f9807e 0x11e41ae85488d7b)) (q (w 0x14b418b86648df7 0x39407d80f70a2a 0x1be637c81968dfb 0x1542285c1cb0a15) (w 0x3cc28a46ff88de 0xe0c2fb842681e7 0x1c0e04a80bc8e03 0x151a382c4690555)))) (q (q (q (w 0x3dc34b40f381e6 0x1a5607d86948e0f 0xd22318c4650c61 0x42436343498212) (w 0x1c2616982988d8f 0x147a1e0c3b10781 0xc3c289451f861e 0x1c3612182988e17)) (q (w 0xa9420b470f8216 0xf0e15783c2882f 0x5721eec41707b9 0x5761f783ed008e) (w 0x106202ac05500c5 0xfb2031c3ef05e2 0x55c35b441786e6 0x1c4606c80fc8833))) (q (q (w 0x98a111c22304c1 0x13d413147138106 0x1c5e08485c30e2b 0xf822fac1cb0be9) (w 0x642235c40f08d6 0x7ac08542238446 0x161422c85828e33 0x170c0c782988e37)) (q (w 0x1c7e2ea85508e3b 0xee2390c3cb0909 0x32c1be4723824e 0x12ac25c80a28e4b) (w 0x1c7e239871e8973 0x652393c2df0c5d 0x17c0cc47298382 0x1cb602f80088e57))))) (q (q (q (q (w 0x1b32397c6d90011 0x19f423646cd8212 0x1aea236c6c30d76 0xfba33ec46d02ee) (w 0x1452031c06302ee 0xb641c04731834e 0xf761ee85c68e67 0x872194c2af0651)) (q (w 0x53434e473583c2 0x1ce618c82aa8e6f 0xf9239dc08d0d7d 0xa4239ec3f305b2) (w 0x2a431d473f834a 0x156c08a85788c77 0xa723a0c18b0b32 0x5dc0374743837a))) (q (q (w 0x4740cb417982f2 0x1d1e1c284e48e8b 0x197a284c27b0a11 0xe24278465f8622) (w 0x1d2e018814a8e93 0x1d361c4838509cd 0x1d2e0c3874b0315 0x1d1a313c3670c4d)) (q (w 0x118c27d47478712 0xf4c27344fb88b2 0x1d4600981188e9f 0x1d4e11a822d0969) (w 0x98a3aac04b01b5 0x130420047578186 0x1d660da810a8803 0x4f4359475b8376)))) (q (q (q (w 0xe3418783aa8ebb 0x6fc14e45358a6a 0x17a62f4851a8ebf 0x1ad23b0c0f70539) (w 0x135a3b0c7610e0e 0xf6c21747638416 0x131e26384ac885f 0xc723b2c2130941)) (q (w 0xaaa176c2ed00ce 0xbde21982cf05ee 0xc7611a810f0435 0xeca3b3c14704ad) (w 0xc9a261c4ad0986 0x117421f432780f6 0x1da627c81030766 0x10ca232c4650941))) (q (q (w 0xd1c17b476b880e 0xc6618c86ec85ef 0x128a376c213093d 0x58c0c9476d872e) (w 0x1dbe08d86f98df2 0x223b8c2d10db5 0xe0c1d44773814e 0x141e28384048eeb)) (q (w 0xc6e1ec831b0869 0x14fa381c2450e05 0x171a29ec53d08b2 0x68c2ef45c7829a) (w 0x1dde0aa865a8347 0x9923bcc35d0751 0xabc2ec477b82ea 0x1cae0ab872a8efb)))))) (q (q (q (q (q (w 0x19e23bfc70b0cf1 0x1de43bf838d0a3e 0x1e060d981948eff 0x1496119823f0a49) (w 0x10223c1c09d0a45 0x46c0cb440982a6 0x19ec15547858372 0x4540c547878736)) (q (w 0x1c5638a82608f13 0x5823c5c2330a2d 0x1dec1bf804707d6 0x128413184a30896) (w 0xdfe34583970196 0x112e02383eb0c05 0x1fe03f834b0131 0x2661c5838709cd))) (q (q (w 0x150c1a5c233051d 0x5460a88264870f 0x3721c5c04d01c1 0x2ca301c391012e) (w 0x6942ef477b812a 0x1d5e0f987568f1b 0xf0a3b9c0ab0ee5 0xd74244478f822a)) (q (w 0xbcc06e47918466 0xd3c03d84b88f27 0x5cc08544b986a6 0x1e5e08a83c08f2b) (w 0x1e660cd86af0b31 0x146e28d85350aed 0x121a29ac5a70531 0x424361479b86ba)))) (q (q (q (w 0x1cc6398854e8f3b 0x1e7e083810903a1 0x1452279c0fb09e5 0xfcc21340eb81d6) (w 0x1e8e16f80088f43 0x14542a4835d0c19 0x3c429147a58a9e 0x148c073852c8f4f)) (q (w 0x186620386188f53 0xa6c14c81cf01f9 0xc3c1b585108f57 0x14aa288c3a90756) (w 0xe3429d452b86d6 0xc3429447ad8b0a 0x148a294c3a90756 0x1ec628a87af81de))) (q (q (w 0x11aa3d9c0f90c95 0x101c0ae446b8212 0x11dc23583b90f6b 0xa6c06c87aa8f6f) (w 0x42c12187170606 0x1c5e235871904c6 0xdf41c084530c69 0x98c1c786828703)) (q (w 0xe3e06583970dde 0xeb2229c30d0759 0x51c2c046358b1a 0x56c1f846838aca) (w 0x1c5e2fa87168f57 0x14b23dcc3cb0911 0xc3c1c685150ca6 0x183c1d683a90452))))) (q (q (q (q (w 0x194e2a984730aa2 0x194c3ddc4530a9d 0x123624684228ca7 0xc341e5858b0c8a) (w 0x1ef423b854a8f7b 0x1ebc28a864b0a9e 0x154c058865301ca 0x39414d46538df6)) (q (w 0x1ef6186854e8f5f 0x15342de85f70de1 0x152c2a2817d0f6e 0x67c32b86e28bef) (w 0x117412084e50206 0xc54244845708b6 0x17dc2a783cb0b16 0xeb41d4838305ce))) (q (q (w 0x11cc2a8836b0ca6 0x67e3d784770a96 0xf2c22b83e10a9d 0x91c24484870216) (w 0x152c0cf82290486 0x67e329836b08ee 0x153c14d80e508a5 0x67c32984730e2e)) (q (w 0x90637d817d0162 0x11cc38b87b90a9d 0x8a41b584770a96 0x2c40cf86530482) (w 0x5dc0e8419f82fa 0xc5c0d384288483 0xf2c21443e18796 0x17de07d829a8853)))) (q (q (q (w 0x160c2bf871b088d 0x67c32185228b07 0x67e0cf85228c87 0xeb22f1c3b10bc5) (w 0x145418786538df6 0x13ce0cf824909e6 0x13cc2a583e10a9d 0x17dc28a80eb08ee)) (q (w 0x67e321819f0492 0xf8622987ad0751 0x146a201c38d0805 0x101c20b44f38efe) (w 0x11e43d243038606 0x147c1c6870a8a37 0x14ea28fc3a9075a 0x5e2321c513062e))) (q (q (w 0x5e6209841105ea 0x1c4a03fc21500fd 0xdcc1324085810a 0xbd6121871c842b) (w 0x15ea208c5c30215 0xaa433044138b06 0xd0635f83350682 0x16cc250867b0e09)) (q (w 0x195e121829a8b07 0xfec19081db09e1 0x1bc421e843f07f2 0x152a1fcc4590762) (w 0xe3c07e44f1855e 0x19860db8540871f 0x1322043c0870d7d 0x17c07e44c98236)))))))) (q (q (q (q (q (q (q (w 0x99406780cb0012 0x88e0a687370446 0x149a371c1570821 0x163427983ad01ee) (w 0xa640de84f381ca 0x13cc07c83e08e0b 0x1c14124852701ca 0x15021f0c19f0a82)) (q (w 0x1c1612484f389ae 0xf2421a83070759 0x6fc114870b8912 0x149c072854109ae) (w 0xf860cf83e10e0a 0x14f21eec3dd0b7d 0x135e24c8495071a 0x6dc14d82430215))) (q (q (w 0xf842a0829d0362 0x1d7c2a04243833e 0x1594314853087c3 0x15de1ae85768a7b) (w 0x1602121c4790485 0x18f427645bf8762 0x67e0cf854089db 0x221c7c1bd071d)) (q (w 0x170c0aa838f0156 0xa5417a82270106 0x6c438c867d04c6 0xbd6121819f036e) (w 0x92412382230215 0x67c17a82990e1a 0x1b8c0db84c88447 0x195c33e42478692)))) (q (q (q (w 0x91c23c8223053a 0x1c3a111c243033e 0x91e2fa81bf0cd2 0x67c12384730445) (w 0x6dc3b742238486 0x3942938634848f 0xbd40de829885eb 0x17a42b942f5833e)) (q (w 0x66c1ae857506ba 0xbd407d86350532 0x1ee42a542f581ca 0x8a412485270a9e) (w 0xd742ba424985ea 0xe3e0db829e85eb 0x67c2d886f70215 0x92623c82490cae))) (q (q (w 0x101c3b582ed07d9 0xf841dc85c1048e 0x19a438684730216 0x9240cf817d037e) (w 0x67e23b82430446 0x162a111c7a70a8d 0x90e2a7854b0e3e 0x90a123c69d0011)) (q (w 0x11e42a442438df6 0xbb6214854a8493 0x13263bb87570011 0x222b9c19f0a8d) (w 0x222bac26303e6 0x170e06785c1819a 0x10a22f4c0c30011 0x151c0d2854b061a))))) (q (q (q (q (w 0x37a2fac541033e 0x2ca31ac0290736 0xd3a31ec09101ea 0x17d42a74657855e) (w 0x19a637d84528beb 0x36a0acc1590c41 0x7cc134462181ea 0x3b4296467d82ae)) (q (w 0x132626480ed8a8e 0x834072875501d9 0x4341e146e383fa 0xe5c1bd43c3844e) (w 0x26c1a8831f0def 0x3b407986e30786 0xf2c239854906ba 0x15241ae87b90452))) (q (q (w 0x242a584c908f2 0x8a431a863c8787 0x2442a4835d0f72 0x29c07680f308f2) (w 0x152c0cf80e50446 0x17d4121819f0786 0x32407643c38cd2 0x17a62f480ec8993)) (q (w 0x18f4014839b0941 0x1ee42c5822908ae 0x152c07680f30446 0x132400480830df6) (w 0x19a4121819f0786 0x17439440838a9e 0xf0e33e80088487 0xc1c2f586170b49)))) (q (q (q (w 0x13261d483ad0706 0x64a2fac46b0f69 0x19da30bc1bb0236 0x18d624184950792) (w 0x1282334c5e30ad5 0x19a42b74677841e 0x13c41a746698ad2 0xe0c1bd831f0cfb)) (q (w 0x11e42a4835d0752 0xb2c16680b886f7 0x15c41c685328597 0x1a0c3148538859b) (w 0xb342db825b028e 0x147a341c53d0752 0x32434185410486 0x18d2021c0bf0086))) (q (q (w 0x59c0f3855308b2 0xa3c100819b025e 0x16dc12c829104b6 0xea41d682cd060e) (w 0x2403a80c50a7a 0x170c05f82170086 0xdec041819f0df6 0x1d62ee85c08087)) (q (w 0x4be02183b906f6 0x8f420084d70aa5 0x96414781670402 0xb9c2db825b0522) (w 0xea41d6853d059a 0x2fc00480c507be 0x4bc37d83b90bba 0x20c20d819f0086)))))) (q (q (q (q (q (w 0x17cc250404386f6 0x22c2fd8604825f 0x20c1d483830cf6 0xc0c37d84790086) (w 0xdec04183b90086 0x13dc047404388e6 0x31c2f4416783e6 0x1bdc2b841e781da)) (q (w 0xa2c21c8486859b 0x3408b818b078a 0xabc1a9834f0972 0x1544124802d06ba) (w 0x2c410b80090ae6 0x10c2a0854b0446 0x29c0b3402d833e 0x45e07682230122))) (q (q (w 0xee41cb85f50cd1 0xa433380de82cf 0x15c430782290c7a 0x3942b786bd02ce) (w 0x88c04880a701e6 0x10c016811701da 0x5720b3c19f0106 0xe241f9850502ca)) (q (w 0x134c24a854d070a 0x120c13883cf07f2 0x150420d85d50aa6 0x15320aec35d0a8a) (w 0x15441cb85f50bc6 0x5940ae824882cb 0xb408b81670aa2 0x152c07680830772)))) (q (q (q (w 0xd3a016c19f0086 0x11cc01641178ace 0x10c0cf80ed0b56 0x1bc0148738805b) (w 0x12c02e80390c06 0x15d40aec1c10486 0x67c11180f301da 0x20c02180e5005a)) (q (w 0x9c36e810a82cb 0x8a41d8863d0ad6 0x75422c860f087e 0x29c04781ed059a) (w 0x45c2a441678122 0x67c0b3831f0662 0xee40cf86bd0ade 0x12540b58748822f))) (q (q (w 0x1acc11d832109a6 0x1e6c241844104e2 0x1bdc12485d50aa6 0x244053808f03aa) (w 0x2408b85450aa2 0x3cc07680e502ba 0x594041802d0446 0x45e0cf80430a96)) (q (w 0xc7c19886570a91 0x3940ae8009022e 0x88c07980ed0a96 0x67c0218083005a) (w 0x7dc04741178df6 0x29c04881170666 0x394041815d0012 0x3b40798223005a))))) (q (q (q (q (w 0x3b42d5819f0086 0x1ab2016c19f0086 0xdda021c007019e 0x1522047c60505be) (w 0xcb430240a78f06 0x4540c641178552 0x596365854e82bb 0x65a0b3c24f071d)) (q (w 0x2a405a41ed8382 0x101c16841f78122 0xaa60d2828c8487 0x145a166c5250525) (w 0x1a32190c51d022a 0x554004432d824e 0xd3e0cd86b68667 0xdee2bd81150ab9))) (q (q (w 0x3a629680e90a29 0x1b6a1a7c34f0525 0x6542a0438f880e 0x29e0538542878b) (w 0x139a00dc01b0251 0x38a094c36506d2 0x9ac14640e38736 0x51425881030456)) (q (w 0x6240878113027e 0xd741d343658316 0xfe62d38296879f 0x36a200c2f30179) (w 0xbcc0394439812a 0x51c12e44b9816a 0x145e0b684b489af 0x15c2043c0cd010d)))) (q (q (q (w 0x1a84335451d88b2 0x58402380428a4b 0x103420386048087 0x10e021815e881b) (w 0x1d042b187890aa9 0x14f60da86b882bf 0xd3a24ec40d0939 0x53c3c0434f82ae)) (q (w 0x1cac0f88722829f 0x17c01180708ac7 0x15ce03287928acf 0x1ada2bac3db0869) (w 0xaea2e1c14d0362 0xfd424a45dd803a 0x65400d81928bc7 0x23604681fa8037))) (q (q (w 0x1aea0cac3170755 0x12ba2f4c52502ea 0x42433545f380f2 0xc5c38081948bf7) (w 0x1b0c107846c832b 0x18d630f849e862f 0x1aea334c1570bc1 0x4c427e46838dda)) (q (w 0xf1c16485dc89fb 0xf6c08f8575032e 0xb260cd85de823f 0x1a842e6840709e9) (w 0x171c35b43db8dda 0xa6c09b879489eb 0xeec1e345c7853a 0xabc1a945dd88de))))))) (q (q (q (q (q (q (w 0xa403480e28d1b 0x38e138849880d3 0x1a92356c4590925 0xd8424346b9863e) (w 0x89611282688d97 0x1582134c6cd08d9 0xa4c2a345618466 0x1b6e0da85408d9b)) (q (w 0x97236ec459087d 0x6940c3425d83c2 0xae615c83c68dc7 0xedc24f83e904c1) (w 0x11162378445089e 0x1c06684f70d7d 0x1bb61cb872489ef 0x1b9a380c0250171))) (q (q (w 0x6642a046e781ea 0xa6c10585c68333 0x2dc16a86008e0b 0x30c06d42d58166) (w 0xbde17982f68c03 0x7ac30b87590325 0x153c2f385148e1b 0x153c33785528bcf)) (q (w 0x6942ff466f8a9a 0x152c2de843e8e1f 0xdfc07e45bd8aa2 0xfbe0ab83ee8e27) (w 0x1c5e09a85cd0215 0x1c761af809d06a5 0x1c7e13082150ced 0x15ac2b484470add)))) (q (q (q (w 0x15a61c9867a888f 0x2ac090824b044d 0x92e09185408243 0x3b22b5c0ad0e01) (w 0x3a42a3456f8dee 0x21e003808681d3 0x47a1edc10907b5 0x4242f4411f8376)) (q (w 0x128422286d08bd3 0x17b42a1467b84c6 0x1c1c07b85c68bdb 0x1a8e13a86a28da3) (w 0x42a08dc11b0a81 0x4ec12847238cee 0x2dc07d802a8e53 0x38407640b78172))) (q (q (w 0x15842aa473981ca 0x1574119856c8ac3 0x1d06390854a8adb 0x143e251850f0531) (w 0x14523a4c2330b0d 0x18f20d6c54f035a 0x16240fb47558152 0x14c4140856483ef)) (q (w 0x1c1c07545b78b6e 0xbcc21647578f62 0xc2c3a6442d868e 0x148a3acc3a9075a) (w 0xb0c06a476b847e 0x6cc0dc810a81ab 0x3943a182228367 0x2441cb869a8edf))))) (q (q (q (q (w 0x6cc07686d50f03 0x1dbc29a80e50ede 0x122229ac1050366 0xe241d086730e9e) (w 0x118c23085fd051a 0x153c2a3854d0bc6 0xe842cb81928743 0x8a409a813b0d9e)) (q (w 0x154c12a810502fa 0x15d42f683a08d9f 0xd6c2b9868d0a96 0x2f404d87730a92) (w 0x154c367863d0eaa 0x2440618007004e 0x2f6072869501da 0x10cc2a787bd0bfd))) (q (q (w 0x151c2a980bd0512 0x174004854d0d2a 0x36c30a806500be 0x79c004809101be) (w 0x3b4082805f00ba 0x19620c80e50d2a 0x24409a840101bd 0x1c436a81970186)) (q (w 0x3b403281b3004e 0x3940d986950a6a 0x2f627d83e280cb 0x152405383610d19) (w 0x1dbc083806483cf 0x3943a180ec80cb 0x242b180628743 0x1a740e081b304c2)))) (q (q (q (w 0x5f42cb84190cba 0xe8c2fe440184aa 0x87414582870bfe 0x2401180b30136) (w 0x7ac0f7820b0a86 0x2542a380e503aa 0x3943a1854f0cb2 0x1ddc200854d0aa6)) (q (w 0xb5227dc76f0742 0x37c02781ef0e5e 0x32c06d82630b9a 0x39404a84fb0382) (w 0x36e1d087770ede 0x1cdc29e872d02f1 0x42c0a6804d02f6 0x3943bb80db0366))) (q (q (w 0x36e1d080650802 0x8720bcc0910c01 0x2cc2a185ed0136 0x98c2e681d503d6) (w 0x1d0c03480950196 0x83c32c4069812a 0x26e20c81090d86 0x159c3c0863b015d)) (q (w 0xc6401486e70e06 0x2541cc839b05ee 0x2418c8566815f 0x2bc250869b08d2) (w 0x1ddc04a80690136 0x17c011867080d3 0x42c39b80090137 0x36c3bb80690366)))))) (q (q (q (q (q (w 0x3943b780650742 0x1a60f3852280cb 0x2be15783b1077d 0x2ce05d82110169) (w 0x109a06dc14704b5 0x67c299417b834a 0x148411b823f0a5e 0x8461cc846483cf)) (q (w 0x1d9c0c382190b41 0x35a10cc271028e 0x1e841f6423f8b3a 0xc3c07783ac85ab) (w 0xbde2ea874081df 0xbb62a781a505d9 0x1e5438c8245044d 0x916122877a8733))) (q (q (w 0x166a0e9c10703a5 0xcec249439b834a 0x14242738461090e 0xe8621283d3051a) (w 0x8ec11e848109d9 0xe9c20e86ac877f 0x14242fb8532874f 0x106c321841d092a)) (q (w 0x145a200c1330452 0x107624a8427040a 0xffc10382010ed1 0x1d1c200841d07ea) (w 0x120c09983d30e9a 0x79c1c284590b16 0x67c3a9852e8267 0x107429983ff03cf)))) (q (q (q (w 0xe7c3a683bf0c8e 0xe1422c813306ce 0x9d40f385328267 0x79e24585310b6e) (w 0x14bc25483270439 0x14cc25a819f0406 0x178c2ff850902da 0x1c841ea84df0766)) (q (w 0x131427c84ef090a 0xd9c1cf874d0e8e 0xe24099860f06ba 0x1da2099c459070a) (w 0x1c841ea82070406 0x8061ff8459090a 0x8140f382550505 0x139426d8201077e))) (q (q (w 0x1ab41ff83fd09ce 0xd9c22c864909a6 0x120a0f3c13306c6 0x116409981e7074e) (w 0x8601080548267 0x1560ab80630831 0x18a433280d5051d 0x642c840d5871a)) (q (w 0xc343324019803e 0x79e121838e803f 0x49609181250059 0x10fa100c1270e55) (w 0xc8c2214203891e 0x140c25384e103ba 0x107c20285070a02 0xcc00881710262))))) (q (q (q (q (w 0xf040c681870582 0x5c61d883e705ca 0x38a0eec27709a5 0x11c42a8420587e6) (w 0x11b423a811e840f 0x90e1dd85e904a6 0x4ec21a80670b89 0x67c33d821304a6)) (q (w 0x1adc12f8299053a 0x8a4365854880cf 0x19c36184570532 0x11c429185c30832) (w 0x75410e854280cf 0xa64114806704c6 0x19e238819f014e 0x97c08584670cf5))) (q (q (w 0x65a129c717026a 0x170c35b825300ce 0xa642e185a70532 0x1a4c23386c480cf) (w 0x6fc0db81b10216 0x3941d5406780ce 0x143c17a41978706 0x6f42c68197075a)) (q (w 0x6fc363829501ca 0x160a0cbc1b70216 0x128406c80fd0636 0xa7412185cd0426) (w 0x14940ab82690b4e 0x19c0cb8299033e 0x366033819f08f6 0x19c06c814d0bf5)))) (q (q (q (w 0x5cc3844067833e 0x67c30440d9833e 0x90438440fd8212 0x65e082819f0946) (w 0x5dc24f84570f35 0x152414d829d0452 0x8a43cd85488427 0x12841c187788487)) (q (w 0x3942a4824308ae 0x16341d542438426 0x1aa40bb84a30706 0x39407d82430532) (w 0x1c440cb41778426 0x19c14c86a90386 0x5dc06c826501fa 0x3660cf817705a6))) (q (q (w 0x19ac292879f0531 0x7c433d40fd833e 0x112423d417788ce 0x70e0cf80a6832f) (w 0x1524293868d0a95 0xc5c38a41c38386 0x90e0cf85428427 0x10bc38a81d50439)) (q (w 0x1b0c224826884a7 0xab41a942838e2a 0x149434183e9078e 0x4ec129828308de) (w 0x72414c8229026a 0xfac38f4135833e 0x127c10786548277 0x1eea09dc13b0946))))))))) (q (q (q (q (q (q (q (q (w 0x94e07281c98a4e 0x94c0e783db0531 0x149c05381350216 0x67c06c80670a92) (w 0x1282053c2430386 0x70e22b81358eea 0x29e03380a70e25 0x39c121c1c3090d)) (q (w 0x8a41bf85230a5a 0x19c053829b0a4e 0x101c09d83ec814f 0x434357818a81cf) (w 0x3ec14c819b0a82 0x19c06c85a70536 0xae42c1413b814e 0xb2c21680b684a7))) (q (q (w 0x10ac1e382530b5e 0x97c33b820d0c6a 0x5dc23d80e70e2a 0xa640cf81cb0216) (w 0x19c06c85a70276 0xaec1e340b7814e 0xb542a740e788f6 0x1e8c1f841cb87d6)) (q (w 0x72e2c681cb0d3a 0x72c38a81970d85 0x1052073c0e708de 0x66c07382a500ea) (w 0x17ba03ac1d10272 0x11ec15c85b3025e 0xdda073c005033e 0x39c33d83430936)))) (q (q (q (w 0x4e43cf825f07d6 0x3ec09d807503a2 0xa6c05b819f0532 0x29c03380d90b4e) (w 0x112410a84a080eb 0x1d4130866b07e2 0x19c05b879f033e 0x169c14d80fb0532)) (q (w 0x84a03ac0a701b2 0x1d438a86c30892 0x1d605b806701b2 0x2de04484490d3d) (w 0x127c05b84170e29 0x3640cf80750946 0x1abc0c4407580ce 0x127c35d861f027a))) (q (q (w 0x3ec14c819b0a82 0x19c06c85a70536 0xfa407e40b7814e 0x11141dd80b7080e) (w 0x169c14d80fb00ea 0x1d6053806701b2 0x66c28a81950a9d 0x83c3748042816f)) (q (w 0x98c05b850b02ee 0x39407d807504ca 0x29c2d382990536 0xaa033c06701b2) (w 0xd6405c82cb002e 0xae2358714802f 0x62419081a706f5 0x11d40334075831a))))) (q (q (q (q (w 0x151c0d686cc814f 0x17431240b78bda 0x15e02b832080bb 0x2e61b581c30c71) (w 0x148c3de836b0759 0x1abc0e780e501f6 0x39e21b81fc81b3 0x154207ec4730aa1)) (q (w 0x119c2a8412f83e2 0x4ee22a85508273 0x15420bbc4370775 0x113c2a84197889a) (w 0x6b621b81fa834f 0x15420e1c4370669 0x10dc23d41cb88a2 0x7c60fa855083a3))) (q (q (w 0x15420fac1f90aa1 0x10dc1dc41f9865e 0x7f6318855083f7 0x1b02045c4370115) (w 0x10dc1a44213886e 0x94e21b846a842b 0x1aea141c4370e35 0x10dc2364295886e)) (q (w 0xab621b866a854b 0x104a15dc3810aa1 0x10dc2fa42cb886e 0x45e08b855085a7) (w 0x10a16ac60b0aa1 0x10dc1a04043886e 0xc5e21b852485eb 0x111a18dc4370d3d)))) (q (q (q (w 0x10dc2de4321886e 0xc9e21b85fa8647 0x1542108c2110aa1 0x8fc2a8432f8d26) (w 0x23621b808c847f 0x1542134c43704d1 0x10dc01543358d02 0xd063c585188057)) (q (w 0x12121a1c1050b91 0xec41f1434988b2 0x15342dd86f086a7 0xf2c1e0437b8a96) (w 0xe060f084d686ff 0x15021b8c37106b1 0xe340ee434f869e 0xe3e286860e83bb))) (q (q (w 0x1e6c1d6830f0681 0x115c103854906ba 0x71c0e280e9093e 0xe5c207821705a2) (w 0x94c20784a30b66 0xb463538544838b 0x6e082814d0035 0x86a082c1bf03cd)) (q (w 0x3ca1a0c21d0ea2 0x134039439f8eae 0xfe43d441c7838e 0x71407280eb039e) (w 0xe5c076819f0a86 0xee61ae87b8874f 0x15021ddc3970f51 0x9342fb43bf8e86)))))) (q (q (q (q (q (w 0xf1e1dd80eb01da 0xf1c1edc6990215 0xeec07280ed0d2a 0x2040d643c781d6) (w 0x20613180df041a 0x52a1f4c3f506a5 0xd7433f43ed82d6 0x11406e43f98466)) (q (w 0xee07280ed0076 0x153c2a385ed0b29 0xe1e1c38546808b 0x15021fec24f0b51) (w 0x15c0c443ff837e 0x81c2a44057830e 0xd0e1a183dc8803 0x10fa202c6650aa5))) (q (q (w 0x9841d785d503aa 0x15342cb8055065e 0x153c0be85530bfe 0xe7c0ca440f8a8a) (w 0x16340858515081e 0x6dc0de81b10a9e 0x79a0cac19b037e 0x103e11982930336)) (q (w 0xf0a1e3c397078d 0x48e09181590b82 0xeaa1e1c3190865 0x19dc0d644138612) (w 0x24e1958092882b 0x67c2ea85d30a85 0x18b41d485470776 0xcae1c185230dea)))) (q (q (q (w 0x16e02d8059094d 0xf5a20bc35f0759 0xe0c26943d789fe 0x10761d8857e8833) (w 0x14b220fc19f0d79 0x10ec1a84405880a 0x8dc04e8639043a 0x9fc11e84ac813b)) (q (w 0xd4617482910526 0x9620f6c05f03d9 0x188201ac257006a 0x2212cc1b3012a) (w 0x39403785670096 0x3cc36b80ed0446 0x17b430783288857 0xc64215432986ba))) (q (q (w 0xa1c12b442b81e6 0xd4a216c1e10e6a 0x354148442f82e2 0xabc18240d58502) (w 0xc1630785528503 0xeaa21bc4fd0909 0xb8e184830105c6 0xa740de876101d5)) (q (w 0x8c059430181ca 0x704215443b815a 0xeec2f286388857 0x150c11b860f0aa6) (w 0x148c37a8207033e 0x111611b860e8777 0x4ce29f81330a75 0xeec072869507b5))))) (q (q (q (q (w 0xf6e07283bb0d2e 0x111e18e84c3087d 0xf6c07587070775 0x112428586908893) (w 0x113623a854a8893 0xe9421485ff0af1 0x1b44307819b00c6 0x11d41038611053a)) (q (w 0x122c22480e50a9e 0x3ac1dd87af0452 0x9043b6406387b6 0x39414d829d049e) (w 0x154c07583010892 0x18e1dd83db00c6 0x10ec05d872905ad 0x8c1b78479056e))) (q (q (w 0x3b407980ad0cce 0x90603180e50446 0x11e430882f102bd 0x32c0c4813d08ea) (w 0x1504039819b00a6 0x1624027806d00be 0x88c01180e501da 0x13c070806301e6)) (q (w 0x3b412080e50b12 0x386031822301e6 0xaac08582b70b95 0x9420afc04f009a) (w 0x57c039813708f2 0x10ec05a80bb012e 0x3cc056802301c2 0x18c072822301da)))) (q (q (q (w 0x57e03180f281c3 0x18c0af80230445 0x1504176854682bf 0x11e412881370da6) (w 0x11d405d843b060e 0x2b405a80970632 0x3b4111815f01ca 0x2b6070806301e6)) (q (w 0xdda05ac5ff0a9d 0x2b41b6858f05e6 0xd5403180e10446 0x3141bc40ad815a) (w 0x1b7c00440e18662 0x18c07680ad01c2 0x57e3c4844c81c3 0x1cc2a080530336))) (q (q (w 0x39418c842b00da 0x3b405680090096 0x18c07982230052 0x9060d2854680e7) (w 0x14c2a3875d0091 0x3b4025824102be 0xe2024c06301e6 0x1242a0805d04b2)) (q (w 0x3940f080730a9e 0x2b4004804b0a8a 0x3cc111802901da 0x11e42a1404980c6) (w 0x7e433383910092 0x2b400480c901c2 0x1b9a024c06301da 0x2a404886670b12))))))) (q (q (q (q (q (q (w 0x88c07083950092 0x12603180f301da 0xcc4062856f0aa5 0x154a02ec06301da) (w 0x17400480c90d56 0x18c07680ad0092 0x4dc1ab80ba8093 0xaac085802900d6)) (q (w 0x25404b838b0b12 0x32402082dd011e 0x241cb804b0076 0x2b4072805d0aa6) (w 0x18c07980ed0446 0x66c05a403b8092 0x1b403583070632 0x180c2a682ab0052))) (q (q (w 0x12c16f804105ba 0x3cc076822301ca 0xa40fb405d80c6 0x24406f83950cce) (w 0x2b4072805d0012 0x18c07980ed0446 0x3b4024803b0b56 0x150201dc0ad00c6)) (q (w 0x7042a040498322 0x24063815080bb 0x2b4072804d02f2 0x3cc07682230076) (w 0x196c076404d80c6 0x154a035c03b00c6 0x3b401d85ff0dda 0x7342a7830700c6)))) (q (q (q (w 0xe42a6806d0336 0x1ac0ad8047007e 0x31c21c810b004e 0x3b4111803b01ca) (w 0xe6026806301e6 0x9c3aa81370971 0x24421c80dd0216 0xe400480c30152)) (q (w 0x88c01d80ad01ca 0x13403180f301da 0x42c0f780928073 0x24437380270556) (w 0x16240fb80c30152 0xe4025804f0012 0x88c07680f3009a 0xec056806301ca))) (q (q (w 0xe8c0b68498804f 0x139421184250206 0xe6230865f0d0e 0xe418a848d079d) (w 0x122411a822d0906 0x8dc385403986ba 0x3c00886f28077 0x462e18540801f)) (q (w 0x179a01fc14d0a81 0x1a3c2a040478792 0xe1418584b2809b 0x18e1d483ad0c9e) (w 0x1c2a035c2fd0c35 0x19fc2a7406d8336 0x6a039c5470bda 0xc541d6401b836a))))) (q (q (q (q (w 0x24e19f8350811f 0x1ba204ac3cb0071 0x1ef420240978272 0x2b626383408153) (w 0x139a05ac27f086d 0x183c2b240bb86c6 0x12c426c40c58ac2 0xc241c483aa818f)) (q (w 0x37609487588193 0x3860648239096a 0x1522094c4b109a1 0x9ec05a413788ea) (w 0x1584062828f06ce 0x15542ef856508b2 0x26413c8672816b 0x139c1b18758818b))) (q (q (w 0x150a0a6c0c90c4e 0x264209415188ee 0x9e408184b509ca 0x189c1b182fe82b7) (w 0xc340afc4530dc2 0x50c1fd83e282db 0x17e02f85408287 0x5e615082e705fd)) (q (w 0xb6a0c8c1ab0525 0xa8c15f82c70c7e 0x8bc0c841ab899e 0x53c3c2810a8323) (w 0x1ed40b981e6829f 0x179421f41738bc2 0x7062cc854c836b 0x6f40d8839f0215)))) (q (q (q (w 0x6c6072829f036e 0xe5c3b6873d06f9 0xc440bc83aa836f 0x23e1b3808e82f3) (w 0x25601380950a91 0x6f60ed82730ecd 0x174c29687610a45 0x76e2a985d503ba)) (q (w 0x152c1bd83b10405 0x4540b885d883ef 0x51c2a5837b0762 0x7e63af82d282e3) (w 0x1512101c48b02bd 0x1434353423983b6 0x151411c8541022a 0x152c2a787bd0406))) (q (q (w 0xff4085420387be 0x148c120c5b50e0e 0x17540ee85d30a5a 0x7e4128c5450aa6) (w 0x4da0fcc20303f6 0x80e3de81378cf2 0x1a14374425983f2 0x9440e286190216)) (q (w 0x19e20fcc1f904b2 0xcdc1d442518f7a 0xecc27c874709ca 0x189c2ea84a9087e) (w 0x12d212cc5530192 0x188c273845d07ee 0xf44175843f0676 0x114c37083cb011e)))))) (q (q (q (q (q (w 0x152c2a781e10b76 0xa7e2a682738a8a 0x1522150c47503f2 0xa72150c2a104a2) (w 0x1d7c2a0864b0f32 0xa840fc854d0a8a 0x1d9c0fb817083f3 0x19e420041f783c2)) (q (w 0xa8e0fc82a18f7a 0xff4155c6970215 0x81c0cf854b00d2 0x18a16bc6ff038a) (w 0x81c2a484f106ba 0xb5c16dc5530dfe 0xf9a0fcc1f90546 0xbe415784f9076a))) (q (q (w 0xd743bc80630e8e 0x1dc2031c6270cf2 0x150a151c3350a16 0x5ba0fcc19f03f2) (w 0x11342a4416f871a 0x1ef42a7825102be 0xad20afc48b07be 0x1cc435780210f12)) (q (w 0x8e427484eb0a82 0x6ac28a835f06d2 0x1bf41c480f90a46 0xf7c0af8553080a) (w 0x1ef41d5833b03f2 0x9ca010c54f08a6 0xa84010854d0406 0x6ae20b84008043)))) (q (q (q (w 0xa8c0fd810502e5 0x1322082c021080e 0x41423a854906ba 0x19b40b741058042) (w 0x73c07c852d080a 0x1bd422242038aa6 0x1bd407742398a46 0x41410185150a46)) (q (w 0x9ce0fc80210a8a 0x14142a0813f0b25 0x10cc19e819b037e 0xb0c18983f3092e) (w 0xe3413b8629060e 0x3dc296840502de 0xf7c20d854b04e6 0x41410185150aa6))) (q (q (w 0x5be0fc80210a8a 0x9cc07b81dd0a59 0x4142a9816f0dfe 0x1a9a082c54503f2) (w 0x1be408683c108fa 0x7842a0843f037e 0x152c2a281710b76 0x15020b7c1c50916)) (q (w 0xf9a0b8c1f703b6 0x6fe221831f0e66 0x19e42a4816f040d 0x7e407d8515061e) (w 0x5be01081050a9a 0xc1c28a83c90c99 0x8dc1d680ef0912 0x840b785230dea))))) (q (q (q (q (w 0x1454187840482df 0x100207bc0fb01ee 0x3e4296862906be 0x5c40d5830f0a2a) (w 0x5bc2a980f70a46 0x4142a681f90a8a 0x144c2fc80ee820b 0xe3428840ef8a42)) (q (w 0x3be28f80ef0a56 0x4de28a830f026d 0x3ec29186f50075 0x4140fc8137039e) (w 0xd8404e40218042 0x2760ab85408077 0x1502082c1270a81 0x64c2a0411d823a))) (q (q (w 0x4de0dd8540824f 0x15020abc17d02c1 0x6e42a0415582aa 0x5be0c7854082c3) (w 0x15020b8c6b50a81 0x1b642a0403d807a 0x64e3a28540831f 0x15020d5c6370a81)) (q (w 0x1cac2a041b98ec6 0x76e0be82d28377 0x5ca0eec6170a81 0x16c42a0417382fa) (w 0x5660ac854083ef 0x10a0fcc32d0a81 0x35c2a0404382fa 0x59e0b3854081af)))) (q (q (q (w 0x1502101c17d0e29 0x102c2a0423787de 0x9de334854084e7 0x150208fc11f0a81) (w 0x1c342a042a389ea 0x1960328540855f 0x150215ac6d70a81 0x26c2a042c38eb6)) (q (w 0xb4e36985408137 0x15020d9c1b30a81 0x1542a0423f847e 0x6600c854080ab) (w 0x1502015c17d0055 0x4942a0417d8402 0x8061998540824b 0x150200dc01b0a81))) (q (q (w 0x6542a042d78df2 0x48e0918540832b 0x15020f6c1ed0a81 0x6c42a0414f829e) (w 0xb7601385488363 0x1db4075878f077d 0xb74072862307e6 0x842a5854f0796)) (q (w 0xbae04a855285cf 0x842a5854f05ce 0x101c1d384a285cf 0x90432580ea85e3) (w 0x152c0cf806901ca 0x1a6010802705ce 0x1e0c0fb81670555 0x78416e80e5043a)))))))) (q (q (q (q (q (q (q (w 0x842a281b10452 0x1bfa0b3c0690dfe 0x3aa0d8c35d0c1e 0x42c34a824f0c3a) (w 0x85431585230d2e 0x78401082dd01ca 0x7de03486ff0a8a 0xb741ae80e5071d)) (q (w 0x840fb82158aa6 0x95a0fbc0690dfe 0x8b4223813f04ea 0x166209fc1e10c1e) (w 0xa5c060819b005e 0x13041928229097a 0x6f435184a90c1e 0x51c0db85530baa))) (q (q (w 0xc74069852d017e 0x3940f083810ece 0x1bfc16e835d0a9a 0x840b3854503ee) (w 0x78436e402180d2 0x1a61de86ff0766 0x50c35185d50769 0x1a41fa85a30206)) (q (w 0xf4c1ea874709f2 0x153c1de86450072 0xe616e835d0aa6 0x860cf80210a85) (w 0x13940d482090205 0x644242834b02f2 0xb741b183670526 0x842a383b90f72)))) (q (q (q (w 0x152c1ef854f0796 0x122c10b80210bda 0x79c02e80f280d3 0x151c0fd81db081e) (w 0xf0a060c0690042 0x101c07980970dca 0x101c2a381fd081e 0x1a601080690182)) (q (w 0x154c13882eb051d 0x25e01085470a8a 0xc1c1d182050861 0xf2424383390652) (w 0x66c3c8835d0cae 0x153c147828d05ba 0x1a42a98271012e 0x15142a585470bda))) (q (q (w 0xf3a034c021042e 0x17ac2d28383060e 0x121c24484570792 0x1e4094409786ba) (w 0xc400681690296 0x164c353821b043e 0x69415481150f12 0x1ce1ae80728183)) (q (w 0xef41ef815f04b1 0x34e2a281e100d2 0x9b4135812d0159 0x78414782930d4e) (w 0x12fc1368034815b 0xb4408c84cd0956 0x28404f83d508ba 0x78410e8489090e))))) (q (q (q (q (w 0xb741de803586ba 0x153c10b85ed01a6 0x8403485470a8a 0x161c207855281a7) (w 0x4662a382170bda 0x25e1ae80970609 0xb741ae82f10609 0x151410b85ed0232)) (q (w 0x972069c0d30042 0x40c0c284b1005e 0x9ac353831d06ca 0xa34050809f04da) (w 0x6940f0821d05ba 0x153c2a285470b2a 0x46610b80210bda 0x34a094c459027d))) (q (q (w 0x842a341198232 0x103c01080b4825b 0x106c03483bd042e 0x4fe3a48552816b) (w 0x4b408c80b5081e 0x2840898220816b 0x10fc22b86e88227 0x34c0b983af03c2)) (q (w 0x4a20a1c1190a8a 0x25a094c57106ba 0xb741ef81290466 0x34c08c85450286) (w 0x8403480b5077a 0xa7c034c0690dfe 0x7841d886dc816b 0x154c1e381b481a7)))) (q (q (q (w 0x15141d881e101a6 0x1a405a854d0a96 0x15fc0b68578816b 0x46620e857a81a7) (w 0x2b410b80210bd9 0x4b42a280ad877a 0xd42a74129816a 0xef410b80210bda)) (q (w 0x151416e812d016a 0x8402240358252 0x70a05ac217006a 0x1bdc06f83450122) (w 0x43c2e74091872e 0x1b8c135826d013e 0xe043b3802f085a 0x44c2a681c1028e))) (q (q (w 0x69416e806903c2 0xd409685450a9e 0xc441d04035816a 0x152c2f683b8816b) (w 0xa8206fc54f05ba 0xe0c2504035806a 0xd7424384570c8a 0xd416e82170bda)) (q (w 0x37a089c54f0042 0xe40108035042e 0xd601a81130a8a 0x1c2c25b835d0149) (w 0x177c136819b095a 0x8742cf80130696 0x1272009c03503c2 0xc7c03d8013074e)))))) (q (q (q (q (q (w 0x11741d881110886 0x1534191854b08ae 0x167c10b85ed043a 0x4b40108069006a) (w 0xb5a01cc54503c2 0x43405680f300ba 0x8403480350b3e 0xdac03640a583c2)) (q (w 0x29401c80f10c66 0x151401a812d038a 0xe601082170bda 0x1b6121835d0801) (w 0xe401082170bda 0x10d408b8318814b 0xd7402e84890792 0xb742f680f3074e))) (q (q (w 0x840348217014a 0x4a01cc039006a 0x1cd403b870b06d6 0x1514147826b0702) (w 0x17b414981a10336 0x8401a854d042e 0x4e096803900d2 0x57407a805300e1)) (q (w 0xc642a586f50052 0x84437f82430f0e 0x1454296819b0026 0x4b40d184dd0526) (w 0x15140a382170bda 0x8401a80390a9a 0xd74331401380d2 0x17b400982dd074e)))) (q (q (q (w 0x4e0108035042e 0x164a014c35d0485 0xc8201cc141033a 0x6842f940538a3a) (w 0xa4c10d821f04f6 0x4c09f4071851e 0x38a03bc545025a 0x6bc19483fb0746)) (q (w 0x4c4243846308c2 0x1843c8835d0b42 0x3cc2a9854b0bda 0x153416e841b042e) (w 0x1dc0348013006a 0xd62a28021025a 0x87c006802f094d 0x57406d81df067e))) (q (q (w 0x86435981d7022a 0x154c2a585ed04e2 0x151401a8147042e 0x1a42a680130042) (w 0x6c416e400d825a 0x3410b85ed0aa6 0x3603b80130042 0x43c2448131030d)) (q (w 0xb043284013846a 0x67434484fd09c6 0xd628483d6805f 0x922030c3fb0b59) (w 0x342a1406984a2 0x58c024406980d2 0x6cc092809b029e 0x9140028003056a))))) (q (q (q (q (w 0x342a180ab0046 0x1ef404182ed01ca 0x150c11180ed01e6 0x842a38069001a) (w 0x12600681508007 0x4940f640038006 0x71c183865280d3 0x39c00181210216)) (q (w 0x8c0558245000a 0x150c016800d0a86 0x342a180fd001a 0x1bd438540238092) (w 0x1de3b582930336 0x842a380030046 0x8c07a80768047 0x8e01085470006))) (q (q (w 0xc3c00686530a85 0x8e01180778a2a 0x1dc034c0690059 0x124001800d0a86) (w 0xea418480ba80ef 0x12d431380990756 0xa4411d823d033a 0x15142a3826f051e)) (q (w 0x1dc011852d0042 0xc03480f28047 0x8c00680210a86 0xe006854308ee) (w 0xa04144803704b5 0x40a280590312 0x195c03d80a30976 0x2c16e800d0d1a)))) (q (q (q (w 0x342a1802d06ba 0x8c16e85470a8a 0x2c4010854b0006 0x12401080230446) (w 0xe06480dc8003 0x2005c4e50d11 0x564123400d84aa 0x86000809d03f6)) (q (w 0x9941b9841504c1 0xfc402a8021000a 0x8600081fb013a 0x8e000820700cd) (w 0xb7c15d40378a8e 0x6ac08e823f01ae 0xcbc0858661024e 0x151c000809d0022))) (q (q (w 0x1832008c021006e 0x6ec0798519083e 0x67c2a78083024a 0x15b2008c0010022) (w 0x1a2c076834f02da 0xa1404e83df0916 0x27413040378002 0x8cc1a740498002)) (q (w 0x1a2c01b80ed0ab2 0x40088285013a 0x440d380548023 0x4600080210092) (w 0x1c6421381610b19 0x40cd854f0092 0x15413983f3024e 0x2740fd82370246))))))) (q (q (q (q (q (q (w 0x4407e80010022 0x9a40ca82988023 0x86000800d007e 0x98434e831b0d85) (w 0x860008021064e 0x19641cb86770549 0x9e428340378002 0xd2c13e83e705ca)) (q (w 0x15fc08c83d106a6 0x1262ae857b0a76 0x41d88641037d 0x16606286e080ab) (w 0x14dc2ef834b0c4e 0x1c0202ac0550ab2 0xe4c294863b0b12 0xc7c25185ef0706))) (q (q (w 0xf9c21e83f305b2 0x152c09e83b106a6 0x1b0c004845700fe 0x12402a80cd04d2) (w 0x4245813d006e 0x15241fc854280ab 0xdc2a3804900aa 0xde24580d3027a)) (q (w 0xe5c37b844b0949 0x406586ed0cb2 0x15602c85de8093 0xfc0088021006d) (w 0x3b201bc00102aa 0x4401080370092 0xfcc31a82ac806f 0x1661e586230002)))) (q (q (q (w 0x156429b80550695 0x4345808f00b2 0x9f41b1815a80ab 0xd2c1e886270486) (w 0x15ec29d856d0232 0x3b42a380550aba 0x8401b80010d16 0xb6439240218022)) (q (w 0xfd435683e50706 0xb2c0df83b10afa 0x4065865903aa 0x1561f48552806f) (w 0x15402cc01f0af9 0x19407540698a9e 0xdc099806900ef 0xde000813d0a9a))) (q (q (w 0x19ba034c68b0001 0x202cc0590796 0xd8c030407780ee 0x18a41e881d90bb6) (w 0xb2c14180c90c4e 0x15742bd85850232 0x1a4099807700b2 0x4401080370a9a)) (q (w 0xde13280008043 0x202cc1eb0001 0x4bc000406183de 0x1fe0a9800080f7) (w 0x2047c09d0001 0x3340004099819e 0x27606580008137 0x2051c25f0001))))) (q (q (q (q (w 0x98400040a58186 0x2c61338000815b 0x7a205dc2630001 0x340f240c3801a) (w 0x3260f88000818b 0x201fc03f0001 0x7d400040cb82aa 0x33e0f98000819b)) (q (w 0x2069c61f0001 0x1a7400040db8be2 0x37e317800081bb 0x2071c2130001) (w 0x173400040e78dde 0x3d6350800081e3 0x2086c7190001 0x21400041118e4e))) (q (q (w 0x44e3648000810b 0x208bc00d0e95 0x1c9400041198356 0x4963d580008243) (w 0x2094c2d50001 0xab4000412d862e 0x1360268000825f 0x206bc0d70001)) (q (w 0x80c0004087810e 0x4fe13b80008263 0x20a1c2a30001 0x894000414589ee) (w 0x52e32c8000828f 0x12ba0a7c2af0001 0x10240004151801a 0x556193800082a7)))) (q (q (q (w 0x2032c0650001 0xe64000415b847e 0x6600c800082bf 0x2033c0670001) (w 0x5f4000402b8056 0x59e100800082c7 0xfb2040c0810001 0x6c000416d801a)) (q (w 0x5ce00681948037 0x2053c0a70001 0x1bb400041238246 0x6208800082f3) (w 0x14e2006c00d00e1 0x1522038c581003e 0x584169407380e6 0x81c033807282c3))) (q (q (w 0x18c2a640738042 0x81c2a4813d0aa6 0x86008802100e6 0x18e01b809d0151) (w 0x157c2ab80d50a5d 0x8403980628153 0x18e1ae867c8043 0x1ce06586bf063e)) (q (w 0x1cc04e83bf01d5 0x1da039c2dd01ca 0x4403940d181a2 0x19407940738042) (w 0x1ce010807301ab 0x153c2a980950a6d 0x9c033806901a2 0x842a1807301aa)))))) (q (q (q (q (q (w 0x32c23c82f48043 0x89a039c083000a 0x2ac0e4409584d2 0x1cc0518479012a) (w 0x256041824b007e 0x114c03884030aed 0x1cc04e84790266 0x4407e854f012a)) (q (w 0x17c28d40718042 0x1c4041824b0332 0x52c07640718042 0x2bc0644073833e) (w 0xb742a6854f00e6 0x4401080710a96 0x8603185488023 0x1d92031c3ff07b9))) (q (q (w 0x13cc0c782cf06e2 0x2ca038c2b707fe 0x40431d802506de 0x32c0cd805d059a) (w 0x152c352854c804b 0xd64250831f08ae 0x940c782cf06e2 0x160c15b80710a8e)) (q (w 0x274065809b0012 0x1c600881d1011e 0xfcc2a583530a99 0x23c09e8071052a) (w 0x175435c854c80e3 0x15241ad83590a96 0x63c3bf851f003a 0x1ce09b81610326)))) (q (q (q (w 0x2a42a382c907b9 0x6c038807300c6 0x32c04d80090022 0x2ec04780bf013a) (w 0x1dc424d840c80c7 0x1c609c810b026e 0x1dfc02e816107b9 0x8418f813b00e2)) (q (w 0x2404e82070a92 0x18c06580bb0136 0x23c008801b076e 0x32c39d81668043) (w 0x18e04780210146 0x1444183805f00dd 0x9438083ab01fe 0xd541ab80510706))) (q (q (w 0x12439185690b06 0x8340dc810701c6 0x1417a86bf035a 0x9604780a30196) (w 0x9422c85bf0af9 0xc7c22084430c0e 0x140d681b90d7e 0x23c008801b00c6)) (q (w 0x8405181d50196 0x940e586be804b 0x23c06580210146 0xd6c00b80ee8043) (w 0x6410681d10a3e 0x6b4096805d026e 0x26c08c83750012 0xfc4056804d013a))))) (q (q (q (q (w 0x440fd813f02b2 0x65c09240178042 0x4740ad87a30222 0xb0c0858127007a) (w 0x5c056807b019a 0x5e01080110036 0xea4288835b0ad5 0x1c8c2c181d10706)) (q (w 0x2a200cc20d0036 0x2400c80530592 0x4b4056812f03aa 0x4641ff805d026e) (w 0x2fc04e80990136 0x5c0108011006e 0x1040e580de802f 0x49c1e2811d0012))) (q (q (w 0x1ec06682c30216 0x6c0108017015a 0x9c0e840178022 0x3941f080d48033) (w 0x48a00bc011002e 0x35c094814f03f6 0x1b6c000401b811e 0x23c0ee801b0232)) (q (w 0xb8408982f48037 0x49a010c5690196 0x6c23c8021028e 0xd0c08d82268043) (w 0xbd4067808707ba 0x6c01f80cb08f2 0x2ea010c0370042 0x1b6c09b8025821a)))) (w 0x5c00880fd0042 0x43 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,100616858058920),(1,224308760936473),(5,25390246441301327309316143),(6,2535583470432526721493883951562784),(7,517972787932028935),(8,16108011566),(9,396347006932828201),(11,15436529710),(12,126456051949601),(13,1085496718249091118),(15,68727060299805),(16,15436300334),(17,16980123762),(18,100616858042522),(19,1761313),(20,139094059843616),(21,9335137997462036176943),(22,15436537990),(23,155187370637794502912537229707044658225199),(26,309518863618569940569451634728),(27,1392794),(28,3948067138273282482221),(29,63227757518873),(30,792727003308638254),(31,11611234350),(33,8634040091385803989039),(34,1080969475899383840),(35,131957032878128),(42,9297676989236350083114),(43,8486322008206633984042),(44,12282405043),(45,213858165866511),(46,132503030603822),(47,79724190687278),(48,12148170899),(50,9731162145),(51,16980295873),(52,1392797),(53,4612194984015730106383),(54,139095871782944),(58,72544035498885957049204750),(59,10469359649),(63,15772000427),(64,8117387135535851716723),(66,1237139),(69,8634067136076064587891),(70,950359589014364275),(71,15771983918),(72,76472454017751105366335603),(73,14315236386889651314720),(75,1085496710530785336),(76,1269899),(77,1269907),(78,1286299),(81,12013887643),(82,10537361555),(83,16980435137),(86,1458346),(88,11946770586),(90,309519165960610729227933057064),(91,1080969475900178464),(92,139091912163353),(93,1458330),(94,309520374886547457787579154472),(96,284760365101215226626914574383),(97,1378164161628233746),(98,1378131176279400466),(99,168776242905094),(101,11476754478),(104,3087278109),(105,16443154602),(108,869292045666476047),(109,14765670547),(110,1392787),(112,37781330196416114651824153),(115,14765670557),(116,105563586428961),(117,10470162465),(118,12886179873),(119,1134992878206058528),(120,12416622746),(121,12886081569),(122,12416622762),(123,1135013219775225888),(126,1499250),(129,222104838832168),(130,127004801294382),(134,100617327837352),(137,1654931),(139,10994736875882827579430),(140,96768433020974),(143,8892371099301103083566),(144,14765605021),(151,100067639115891),(152,128654807236655),(153,1135039057962623004),(154,139104596197408),(155,132503030800430),(157,1099002567986659442),(161,9298244509318241452078),(162,1917075),(165,1458333),(166,27381440544),(168,4206091864026900660242),(169,132506923581613),(170,100067169353843),(171,1053936882281431087),(174,463901001343385614),(175,453139555692417297216544383126),(177,1058472915756965934),(178,131957099831405),(179,94018043166766),(182,1342132619454013450),(183,97318256042030),(184,106114953125934),(185,12953460782),(187,15705333875),(188,16980197533),(189,508966136890007599),(199,96767157788718),(204,93469629595694),(207,1581239),(214,819754100241612915),(233,1080969475833340048),(243,139104396075184),(252,1040428280677720110),(253,15436898419),(259,1761394),(266,138551418052641),(273,12886147105),(284,83571273261111),(289,139094126952480),(293,100616522227758),(297,139104395567219),(300,9297676985387723407392),(330,139104060080243),(348,8560329705973458714759),(365,16912367648),(366,704545),(369,5167644686),(372,68723839246368),(374,1080990359775354927),(375,14094540954),(378,8634040081488521805939),(379,1135033557653004344),(385,1139543212648317083),(398,30239925592105),(401,1053968764427460658),(405,14832304243),(415,1747432393037717551),(417,76171219020333935068840108),(420,68727195107384),(421,35738154885152),(425,517973337956999210),(447,517976086736068646),(451,105565330571296),(461,508950742720438304),(463,12147884065),(467,139104395960353),(480,517972787999858726),(487,6174728272),(488,56631425949737),(496,132504104468526),(500,4612203994514123972650),(511,132504104607790),(514,138548934737952),(519,9335137998004208197664),(524,121504424419388),(535,307043890308155370335036063782),(553,7584022560),(559,563013181917028405),(598,213308745809960),(600,222652312666118),(602,224853617901608),(613,164380478373928),(618,3186995),(630,20771540473459218341595872759017537576),(632,15435751495),(633,132504104665134),(644,1842040971433844776),(645,132504104632497),(646,12953321529),(659,14362542169),(692,16980517069),(705,139104395788469),(709,63779258556504),(713,463901001410535466),(714,508942495779250208),(719,35737819299878),(725,10537361542),(732,62129319755814),(733,128650578813027),(739,106114953076896),(743,1918659564040838266886),(744,32340684347767820887670790),(746,16912392307),(747,10201014327),(748,463924642386993199),(749,68727262248989),(750,1053969871657287846),(751,35737819283488),(752,1139543212648317098),(758,12886392889),(770,128657626120396),(775,68727194976312),(777,1135012669683073056),(787,598048),(793,35737819283481),(804,563013732679901276),(811,56630755123282),(818,68724845707293),(822,132502963200081),(826,106113610752145),(828,5839126560),(830,126449743487058),(836,1819489987075645487),(842,106114214731921),(855,9664061455),(856,7583907854),(865,1139544862251368620),(877,132503030833198),(880,7584055328),(881,508942495175229478),(885,132504104468496),(889,517972787932479526),(893,1499225),(895,1892466),(898,106114885968032),(903,4612194984014522097711),(910,47833453879321),(920,131951059410991),(924,990897481473687585),(925,1053940729431351434),(927,508942496047685664),(931,222659493994568),(953,100615582834826),(958,463924643527843887),(964,463901001410535438),(966,508942495712141344),(970,98967926169768),(971,4243233079294842822703),(974,1139544862251368629),(980,10470228001),(985,132504104444049),(990,1966161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd0c014c0290a91 0x11e40c782270452 0xfc05181670496 0x67c04e80ed007a) (w 0x5c00d80210136 0x2ac19540418022 0x22c1498229044e 0x59c2c182a70a8e)) (q (w 0x274076816f0f2a 0x6c010809b033e 0x4dc36d810d0336 0x4423c85690082) (w 0x4dc36d8001002e 0x600880170082 0x2b4077877302bd 0x17409b810d0002))) (q (q (w 0x27407680410db6 0x264016824b033e 0x3f400b80110042 0xfa42af4001802e) (w 0x177c2a340118ab2 0x1542a640178a86 0x82c14c401b8a96 0x442ae4021835a)) (q (w 0x6c2a740118ab6 0x4bc06986c28037 0x1062f68612805b 0x4ca024c5d50645) (w 0x136053814b01a2 0x32c000847505e9 0x14e0cd81f880a3 0x23c39d808f00a1)))) (q (q (q (w 0x437f80bb0196 0xf6415c4051806e 0x2dc029801680ab 0x29c00f855280a7) (w 0x59c2a7852d00a6 0x144000809d0136 0x14e04e80ec803f 0x3b4051804d0001)) (q (w 0x7e028801f013a 0x8a41e483490aa5 0x160c1ff84f30286 0xfc23a811f0216) (w 0x26c0b3810500aa 0x7c047817700a2 0x42c2c180410002 0x41423a8055023e))) (q (q (w 0x404e809b02ce 0x23c0bb8051007e 0x7e40b3403f803e 0x3b407980a500ba) (w 0x7c01f80e507c2 0x437f80510002 0x26404d8008803f 0x5cc0e9403f80a2)) (q (w 0x46401f8163025e 0xfe00f80510002 0x7402f80470bb9 0x66c00481050332) (w 0x404d80990232 0x2601f801f00a2 0x4640cd83ff002d 0x2600f800900a2))))) (q (q (q (q (w 0xf40b880f50535 0x39400f8077014a 0x3a200ec0510012 0x3ca01ec5ab00ca) (w 0xf4082819900be 0x7c0288001003a 0x11dc00086ff0012 0x1abc03a40018002)) (q (w 0x55c1f581128013 0x1c000829502ea 0x2ea00ec0bb035a 0x3e42e3401f835a) (w 0x114a01ec13d0012 0xa9c15e83590a4e 0x36c177839d068e 0xf400287a90a9e))) (q (q (w 0x2403f810b0d2a 0x2ec0468085027a 0x51400f8001003a 0x2002c037003e) (w 0x164c2a54009808a 0x151c2a1854f034a 0xdc09e80050002 0x7609e8036800b)) (q (w 0x7e0b484cb022d 0xf60b584cb02d9 0xfe0ec822b0435 0x88c013809101d9) (w 0x4f4058404581ca 0xe8c24c404783aa 0x8bc018803d02f6 0xfc371818b050e)))) (q (q (q (w 0x151c08a80c1034a 0x150c1ef854b0aa6 0x55a018c0010a9e 0x142c0d681e7000e) (w 0x1e01b80bb04a6 0xf600284070529 0xa52026c1810bbd 0x86a028c35307e6)) (q (w 0x17b408a8051008e 0xf42a585430a9a 0x1e0008005000e 0x57435786950471) (w 0x154c0858037027a 0x1c000854b0a86 0xf600281fb02a6 0x121424382c70069))) (q (q (w 0x57202ac2330696 0x78c058813d00b6 0x12b42cf805b83aa 0xa3c095819d04f6) (w 0x151c0858115002e 0x42a585530bda 0x7ec0028153000e 0x86a002c543007a)) (q (w 0x173a01ec1d9045a 0xf9c00783fb0066 0x1742007c15d06a6 0xf40f1800f0562) (w 0x4541e885d9087e 0x17542a685530b76 0x142a180010a96 0x183c2174005800e)))))) (q (q (q (q (q (w 0x87c04f834d0ba2 0xacc01e83d10bda 0x12003c1150de6 0x3640c440058032) (w 0x4f414c819b0536 0x4002803701e2 0x8bc00f86e2801f 0x660d2873f0b2a)) (q (w 0x152c2a78547022a 0x400281ff001e 0x1e72007c54307be 0x7e0848131041e) (w 0x153c2a6811506fd 0x7400840338a96 0x40078033003e 0x73c02b400f800a))) (q (q (w 0x4f403080210336 0x1400080370176 0x742c9400f801e 0x167c02d833e8023) (w 0x140ff8547002e 0x42a58115001e 0x3c414d400f8a86 0x4008854a803b)) (q (w 0x73c1cf40118a86 0x25a00fc0e5053a 0x1400e85470516 0x4400782dd01ca) (w 0x15342dd80068023 0x4008801f0a96 0x3c2a182dd000a 0x1400e8030800f)))) (q (q (q (w 0x1e003800f01ca 0x1c01380670089 0x10c01b4007801e 0x3c01380070212) (w 0xa62002c001000a 0x4f407a829b01b2 0x1e00085930f12 0xa6412682390aa5)) (q (w 0x150c2a580070336 0xa641278238800f 0x42c28585530a86 0x1e0fd800702a6) (w 0x162c15f836309d9 0xbdc1e585b9046a 0x154c2a781150baa 0x4003854b0a86))) (q (q (w 0x175c17b400f83fe 0x164c08587310d2a 0x153c2a5813d00fe 0x1c0078543025e) (w 0x116402a40078002 0x1404e8040801f 0x3ec33a4007800e 0x4f401080ac8023)) (q (w 0x760c5818d0336 0x57400e813d01b9 0x2e4291401d822a 0x152c00e86af0022) (w 0x153a00fc0070002 0xf7c01f8019081e 0x152c08a801f0a8e 0x1e2a180070002))))) (q (q (q (q (w 0xf4421f81e30ba1 0x6622f815d08b2 0x1e2421087470755 0x40c08a86f30582) (w 0x16ec22f801b0282 0x1e5c2a783cd0aa6 0x42a580070a9a 0x1ecc332852c8037)) (q (w 0xac400c86af05f6 0x7e00081150de6 0x7c2a7806b0035 0x153437985530b76) (w 0x42a58115000e 0x17b400a821e8037 0x6608a86f30032 0xbf41f38181002d))) (q (q (w 0x1bcc2a985bb0032 0x6c2a581150a9a 0xa6a00cc001000e 0x6b4105802101b2) (w 0x1bca00dc02b0112 0x454026801f885e 0x78c00a84b08043 0x1a24119859f043e)) (q (w 0x52401f80210316 0x5608a86f3003e 0x7400d81550059 0x7c09e80150a8e) (w 0x122c2a5854d022a 0x1c00080050032 0x11d401440058a86 0x1e00280a70bda)))) (q (q (q (w 0x96420281d50295 0xf7c00383bd0f7a 0x6840074015800a 0x1432007c547002e) (w 0xec291809701ee 0x154c00784750a92 0xef400080150836 0x48200ac007000a)) (q (w 0x1ef4358840505b2 0x175432483830a9e 0x154c00a854d0a9e 0x3dc3754015800e) (w 0xec2918679061e 0x106c00784750a92 0x400283bd002a 0x20200ac0070aa6))) (q (q (w 0x10141c180f9013a 0x151c2a787bd0dc2 0x1abc003854f0f1a 0x199200cc001002a) (w 0x1ecc29685db0cda 0x106c00785d5039e 0x154c00a86af0032 0x1c00283bd0002)) (q (w 0x1e23b80058a86 0x67c2a387bd0735 0x3e000854f000a 0x6840708509051d) (w 0x622001c003033a 0x17840f3813d0336 0x116c00540158002 0x60c00f400b88ba))))))) (q (q (q (q (q (w 0x73401240198302 0xc0c00a81e70d5e 0x7ec0a98001000a 0x53200ac00f000e) (w 0x6740d0801b896a 0x6a00ec19f0a8e 0xa44149827f047a 0x542a982e9003a)) (q (w 0x4002819f0a8e 0xe0c37d83a8802b 0x16ec21e831f0c0a 0xb8c005401b8a96) (w 0x6c0cf85470c4e 0x1c00a800f0ad2 0x4d2005c001000a 0x115c005829308fe))) (q (q (w 0x67c2a385690036 0x3c00a8007000a 0x11f40c283c08017 0x75402c832300a2) (w 0x6414982530262 0x151c00785530016 0x542a68005033e 0x2e003854b0002)) (q (w 0x1f406284d50125 0x11641748049087a 0x542dd800b0916 0x42a380070a96) (w 0x16002819f042e 0x1a2003c0530089 0x12005c14b0e0a 0xd743074007800e)))) (q (q (q (w 0xb7400385530bda 0xbb2007c477000a 0x3c00085470f7a 0x115c1d384a0802b) (w 0x6630784870aa6 0xc7c2a9841901cd 0x6432b8287000e 0x54076854706ba)) (q (w 0x1416e800f0a96 0x9c0338214800f 0x3f4002c005000e 0x3e0028206800f) (w 0x3200ac0050dfd 0x66149800d833a 0x90c2a980030c65 0x8c4007854906be))) (q (q (w 0x88c2a385230a86 0x150a001c0070002 0x3400b401b881e 0x362a180050002) (w 0x1c7200ec0050045 0x15242a1852309e2 0x54001819f001e 0x45400c85528007)) (q (w 0x151c2f6854b0036 0x540048001000a 0x2600280fd0a86 0x115c18f83af0275) (w 0x4243867d0efa 0x151c2cf81d5000a 0x1437f854b022a 0xd742f680010a86))))) (q (q (q (q (w 0x26003800905ba 0x3e2f6800500d9 0x67402a848f0179 0x1654087811502fe) (w 0x154c0068017070e 0x17b42a185470002 0x1c00780090a9a 0x12c02782e0800f)) (q (w 0x241cb81790e72 0x1c076809d01e6 0x1c3c1ea80b4801b 0x151c2a78165034a) (w 0x153416e835d0912 0xc740238012801f 0x12441e782c5006a 0x404e802f051a))) (q (q (w 0x118c2308489000a 0x31a00ac35d090e 0x1e406181490142 0x43c18e8013043e) (w 0x3b2009c0050002 0x3c20d8547002a 0x150c2f6800d0aa6 0x1c16e80090002)) (q (w 0x87c03c8150801f 0x3c08a80390b3e 0x154c24384630026 0x151c2f6835d001a) (w 0x153416e80050a86 0x3f40048001000e 0x1e00e8001800a 0xe00080110005)))) (w 0x16003800505b5 0x14072800b01d5 0x10006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h55 h59 h60 h61 h79 h94 h95 h97 h103 h109 h112 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1290 18),(R Z2776 u50 50),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z440 65),Z1516,(R u60 Z3091 60),(R u65 Z440 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3810,(R (R Z827 u79 79) u112 112)⟩,⟨Z1132,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4161,Z1132⟩⟩,⟨⟨Z146,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2878,Z146⟩,⟨Z532,(R u34 Z1719 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z532⟩,⟨Z951,Z2067,Z3918,Z951⟩,⟨Z1187,(R u48 Z2448 48),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z233 65),(R u60 Z1414 60),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z233 65)⟩,⟨(R (R Z640 u15 15) u45 45),(R u34 Z1802 34),Z3489,(R (R Z640 u15 15) u45 45)⟩,⟨Z1027,(R u98 Z2148 98),(R (R Z3963 u15 15) u79 79),Z1027⟩,⟨Z1218,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1218,Z1218⟩⟩,⟨⟨Z353,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u60 Z2977 60),Z353⟩,⟨(R Z721 u94 94),(R (R Z1901 u97 97) u103 103),Z3633,(R Z721 u94 94)⟩,⟨(R Z1072 u81 81),(R u60 Z2233 60),Z4050,(R Z1072 u81 81)⟩,⟨Z1248,(R (R (R Z2721 u55 55) u61 61) u181 181),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),Z2783,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),Z1620,(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188),(R u65 Z449 65)⟩,⟨(R u82 Z910 82),(R u48 (R u39 Z2013 39) 48),Z3823,(R u82 Z910 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u48 Z2343 48),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z185,Z1394,(R (R (R Z2884 u55 55) u64 64) u184 184),Z185⟩,⟨Z542,(R u98 Z1739 98),Z3318,Z542⟩,⟨(R Z967 u81 81),(R (R Z2089 u33 33) u45 45),Z3936,(R Z967 u81 81)⟩,⟨Z1197,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z1197,Z1197⟩⟩,⟨⟨Z244,Z1426,(R u123 Z2942 123),Z244⟩,⟨(R u109 Z653 109),(R u98 Z1826 98),Z3496,(R u109 Z653 109)⟩,⟨Z1039,(R u98 Z2160 98),(R (R Z3970 u15 15) u79 79),Z1039⟩,⟨Z1225,Z2647,Z1225,Z1225⟩⟩,⟨⟨Z391,(R (R Z1499 u95 95) u125 125),Z3010,Z391⟩,⟨Z791,(R u34 Z1918 34),Z3644,Z791⟩,⟨(R u18 Z1081 18),(R u48 Z2241 48),Z4073,(R u18 Z1081 18)⟩,⟨(R Z1260 u17 17),Z2733,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1328 82),(R Z2800 u114 114),(R u1 Z101 1)⟩,⟨Z486,(R (R (R Z1630 u31 31) u64 64) u160 160),Z3196,Z486⟩,⟨Z926,(R u48 Z2025 48),Z3895,Z926⟩,⟨(R Z1176 u95 95),(R u109 Z2362 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),Z1400,(R Z2908 u119 119),(R u1 Z206 1)⟩,⟨Z565,(R u39 Z1765 39),Z3325,Z565⟩,⟨(R u18 Z983 18),(R u109 Z2103 109),Z3945,(R u18 Z983 18)⟩,⟨Z1210,Z2499,Z1210,Z1210⟩⟩,⟨⟨(R Z298 u66 66),(R Z1442 u124 124),(R u123 Z2954 123),(R Z298 u66 66)⟩,⟨Z671,(R u98 Z1837 98),Z3524,Z671⟩,⟨Z1057,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z3978 u15 15) u79 79),Z1057⟩,⟨Z1231,(R u60 Z2656 60),Z1231,Z1231⟩⟩,⟨⟨Z404,Z1504,(R u127 (R u123 Z3056 123) 127),Z404⟩,⟨(R u48 Z796 48),(R u98 Z1937 98),Z3704,(R u48 Z796 48)⟩,⟨(R u18 Z1089 18),(R u109 Z2309 109),Z4078,(R u18 Z1089 18)⟩,⟨Z1268,(R (R Z2752 u119 119) u125 125),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1343,(R Z2805 u114 114),(R u65 Z125 65)⟩,⟨(R Z510 u66 66),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z510 u66 66)⟩,⟨(R Z940 u17 17),Z2053,Z3903,(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2374,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1406,Z2920,(R u65 Z226 65)⟩,⟨Z615,Z1782,Z3424,Z615⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3956,(R u82 Z1009 82)⟩,⟨Z1214,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1214,Z1214⟩⟩,⟨⟨(R u39 Z316 39),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u60 Z2966 60),(R u39 Z316 39)⟩,⟨Z701,Z1852,Z3560,Z701⟩,⟨Z1065,(R Z2218 u111 111),Z4044,Z1065⟩,⟨Z1239,Z2679,Z1239,Z1239⟩⟩,⟨⟨(R u1 Z420 1),Z1512,(R u127 (R u123 Z3063 123) 127),(R u1 Z420 1)⟩,⟨Z817,(R u39 Z1959 39),Z3773,Z817⟩,⟨(R u82 Z1121 82),(R (R u109 Z2324 109) u111 111),Z4153,(R u82 Z1121 82)⟩,⟨Z1280,Z2761,Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1293 18),(R Z2778 u50 50),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z1521,(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188),(R u65 Z443 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3813,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1135,Z2329,Z4162,Z1135⟩⟩,⟨⟨Z172,Z1369,(R (R (R Z2880 u55 55) u64 64) u184 184),Z172⟩,⟨(R Z533 u15 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z533 u15 15)⟩,⟨Z960,Z2074,(R (R Z3919 u15 15) u79 79),Z960⟩,⟨Z1190,(R u48 Z2450 48),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z237 65),Z1421,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z237 65)⟩,⟨Z650,(R u34 Z1810 34),Z3491,Z650⟩,⟨Z1032,(R u98 Z2151 98),(R (R Z3964 u15 15) u79 79),Z1032⟩,⟨Z1222,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1222,Z1222⟩⟩,⟨⟨(R Z378 u136 136),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u60 Z2978 60),(R Z378 u136 136)⟩,⟨(R Z723 u94 94),(R u34 Z1910 34),Z3635,(R Z723 u94 94)⟩,⟨(R Z1074 u81 81),(R u60 (R u48 Z2235 48) 60),Z4059,(R Z1074 u81 81)⟩,⟨Z1251,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1251,Z1251⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),Z2788,Z88⟩,⟨(R u65 Z450 65),Z1623,Z3177,(R u65 Z450 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 (R u39 Z2016 39) 48),Z3854,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u48 Z2344 48),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z190 u66 66),Z1395,Z2898,(R Z190 u66 66)⟩,⟨Z546,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3319,Z546⟩,⟨Z970,Z2094,Z3939,Z970⟩,⟨Z1200,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z1200,Z1200⟩⟩,⟨⟨Z275,Z1428,Z2948,Z275⟩,⟨(R u109 Z654 109),(R u98 Z1827 98),Z3498,(R u109 Z654 109)⟩,⟨(R Z1048 u17 17),(R u98 Z2163 98),(R (R Z3975 u15 15) u79 79),(R Z1048 u17 17)⟩,⟨Z1226,(R u60 Z2652 60),Z1226,Z1226⟩⟩,⟨⟨Z400,Z1501,(R (R Z3013 u114 114) u124 124),Z400⟩,⟨(R u48 Z792 48),(R u34 Z1922 34),Z3661,(R u48 Z792 48)⟩,⟨(R u18 Z1083 18),(R u60 (R u48 Z2242 48) 60),Z4074,(R u18 Z1083 18)⟩,⟨Z1262,Z2736,Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),(R Z2801 u114 114),(R u1 Z102 1)⟩,⟨Z489,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z3198 u61 61) u64 64) u190 190),Z489⟩,⟨Z934,(R u48 Z2026 48),Z3896,Z934⟩,⟨(R (R Z1177 u95 95) u119 119),(R u109 Z2363 109),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R u60 Z1401 60),(R (R Z2909 u119 119) u128 128),(R u1 Z207 1)⟩,⟨Z612,Z1766,Z3327,Z612⟩,⟨(R u18 Z985 18),(R u109 Z2109 109),Z3946,(R u18 Z985 18)⟩,⟨Z1211,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1211,Z1211⟩⟩,⟨⟨Z300,(R Z1444 u124 124),Z2958,Z300⟩,⟨Z674,(R u98 Z1839 98),Z3546,Z674⟩,⟨Z1058,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R Z3980 u15 15) u79 79),Z1058⟩,⟨Z1234,(R u60 Z2664 60),Z1234,Z1234⟩⟩,⟨⟨Z405,Z1507,(R u127 (R u123 Z3057 123) 127),Z405⟩,⟨(R u48 Z797 48),(R u98 Z1942 98),Z3706,(R u48 Z797 48)⟩,⟨(R u82 Z1103 82),(R u109 Z2311 109),Z4118,(R u82 Z1103 82)⟩,⟨Z1273,Z2753,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2859,(R u65 Z126 65)⟩,⟨Z512,(R (R (R Z1655 u94 94) u95 95) u128 128),Z3220,Z512⟩,⟨Z948,Z2056,Z3907,Z948⟩,⟨Z1182,Z2375,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z227 65),(R u60 Z1407 60),Z2922,(R u65 Z227 65)⟩,⟨Z616,(R (R Z1794 u97 97) u103 103),Z3427,Z616⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3957,(R u82 Z1011 82)⟩,⟨Z1215,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1215,Z1215⟩⟩,⟨⟨(R u39 Z319 39),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u60 Z2968 60),(R u39 Z319 39)⟩,⟨(R Z718 u94 94),(R (R Z1877 u33 33) u45 45),Z3604,(R Z718 u94 94)⟩,⟨Z1069,Z2223,Z4045,Z1069⟩,⟨Z1242,Z2680,Z1242,Z1242⟩⟩,⟨⟨(R u1 Z421 1),Z1513,(R (R u123 Z3068 123) u124 124),(R u1 Z421 1)⟩,⟨Z820,(R u39 Z1965 39),Z3774,Z820⟩,⟨(R Z1126 u94 94),(R (R (R u109 Z2325 109) u111 111) u125 125),Z4154,(R Z1126 u94 94)⟩,⟨(R Z1285 u81 81),Z2762,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),(R Z2779 u50 50),(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z1606,(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188),(R u65 Z446 65)⟩,⟨(R u82 Z906 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3816,(R u82 Z906 82)⟩,⟨Z1141,(R u48 Z2341 48),Z4164,Z1141⟩⟩,⟨⟨Z176,(R u123 Z1382 123),(R (R (R Z2881 u55 55) u64 64) u184 184),Z176⟩,⟨(R Z534 u15 15),(R u98 Z1735 98),(R (R Z3228 u94 94) u125 125),(R Z534 u15 15)⟩,⟨Z961,Z2080,Z3923,Z961⟩,⟨Z1191,(R u48 Z2453 48),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z238 65),Z1423,(R u123 Z2940 123),(R u65 Z238 65)⟩,⟨(R u109 Z651 109),(R u34 Z1811 34),Z3493,(R u109 Z651 109)⟩,⟨Z1037,(R u98 Z2152 98),(R (R Z3965 u15 15) u79 79),Z1037⟩,⟨Z1223,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1223,Z1223⟩⟩,⟨⟨Z383,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2997,Z383⟩,⟨Z777,(R u34 Z1911 34),Z3639,Z777⟩,⟨Z1076,(R u48 Z2236 48),Z4064,Z1076⟩,⟨(R Z1256 u17 17),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1322 82),Z2793,(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R (R (R Z1628 u31 31) u64 64) u160 160),Z3194,(R u65 Z452 65)⟩,⟨Z917,(R u48 (R u39 Z2019 39) 48),Z3866,Z917⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u48 Z2345 48),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z194,(R u60 Z1398 60),(R (R Z2906 u119 119) u128 128),Z194⟩,⟨Z547,Z1746,Z3323,Z547⟩,⟨(R u18 Z971 18),(R u109 Z2096 109),(R (R Z3940 u15 15) u79 79),(R u18 Z971 18)⟩,⟨Z1202,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z1202,Z1202⟩⟩,⟨⟨Z287,Z1432,(R u123 Z2952 123),Z287⟩,⟨(R u109 Z663 109),(R u98 Z1829 98),Z3500,(R u109 Z663 109)⟩,⟨Z1051,Z2179,(R (R Z3976 u15 15) u79 79),Z1051⟩,⟨Z1227,Z2654,Z1227,Z1227⟩⟩,⟨⟨Z401,Z1502,(R (R Z3015 u114 114) u124 124),Z401⟩,⟨(R u48 Z793 48),(R u98 Z1932 98),Z3663,(R u48 Z793 48)⟩,⟨(R u18 Z1087 18),Z2253,Z4075,(R u18 Z1087 18)⟩,⟨Z1264,(R (R Z2747 u119 119) u125 125),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1334 82),(R Z2802 u114 114),(R u1 Z103 1)⟩,⟨Z497,Z1649,(R (R (R Z3199 u61 61) u64 64) u190 190),Z497⟩,⟨Z935,(R u48 Z2028 48),(R (R Z3897 u15 15) u79 79),Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R u109 Z2364 109),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R u60 Z1403 60),(R (R Z2910 u119 119) u128 128),(R u1 Z211 1)⟩,⟨Z613,(R Z1770 u33 33),Z3328,Z613⟩,⟨(R u82 Z998 82),(R Z2114 u97 97),Z3950,(R u82 Z998 82)⟩,⟨Z1212,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1212,Z1212⟩⟩,⟨⟨(R u39 Z307 39),Z1447,(R Z2963 u125 125),(R u39 Z307 39)⟩,⟨(R Z694 u142 142),(R u98 Z1840 98),Z3553,(R Z694 u142 142)⟩,⟨Z1063,(R u123 Z2199 123),Z4034,Z1063⟩,⟨Z1235,(R u60 Z2665 60),Z1235,Z1235⟩⟩,⟨⟨Z406,Z1509,(R u127 (R u123 Z3061 123) 127),Z406⟩,⟨Z814,(R u98 Z1943 98),Z3756,Z814⟩,⟨(R u82 Z1109 82),(R u109 Z2320 109),Z4120,(R u82 Z1109 82)⟩,⟨Z1274,Z2755,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2871,(R u65 Z127 65)⟩,⟨Z522,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z522⟩,⟨Z949,(R (R Z2059 u103 103) u112 112),Z3912,Z949⟩,⟨Z1184,(R Z2381 u112 112),Z1184,Z1184⟩⟩,⟨⟨(R u65 Z231 65),(R u60 Z1412 60),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u65 Z231 65)⟩,⟨Z617,(R (R Z1795 u97 97) u103 103),Z3445,Z617⟩,⟨Z1023,(R u34 Z2131 34),Z3958,Z1023⟩,⟨Z1216,Z2594,Z1216,Z1216⟩⟩,⟨⟨Z329,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u60 Z2969 60),Z329⟩,⟨Z719,(R u109 Z1887 109),Z3613,Z719⟩,⟨(R Z1070 u81 81),(R u60 (R u48 Z2229 48) 60),Z4046,(R Z1070 u81 81)⟩,⟨Z1245,(R (R Z2697 u114 114) u124 124),Z1245,Z1245⟩⟩,⟨⟨(R u1 Z426 1),Z1514,(R u60 Z3086 60),(R u1 Z426 1)⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z1971 39),Z3794,(R (R Z825 u79 79) u112 112)⟩,⟨Z1129,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4157,Z1129⟩,⟨(R Z1286 u81 81),Z2767,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1302 18),Z2781,(R u65 Z28 65)⟩,⟨(R u65 Z447 65),Z1618,(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188),(R u65 Z447 65)⟩,⟨(R u82 Z907 82),Z2011,Z3817,(R u82 Z907 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u48 Z2342 48),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z184,(R Z1388 u95 95),(R (R (R Z2883 u55 55) u64 64) u184 184),Z184⟩,⟨Z541,(R u98 Z1736 98),Z3317,Z541⟩,⟨Z962,(R (R Z2086 u33 33) u45 45),Z3929,Z962⟩,⟨Z1192,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z1192,Z1192⟩⟩,⟨⟨(R u65 Z239 65),Z1425,(R u123 Z2941 123),(R u65 Z239 65)⟩,⟨Z652,(R u34 Z1813 34),Z3495,Z652⟩,⟨Z1038,(R u98 Z2154 98),(R (R Z3966 u15 15) u79 79),Z1038⟩,⟨Z1224,(R Z2643 u119 119),Z1224,Z1224⟩⟩,⟨⟨Z388,(R (R Z1498 u94 94) u125 125),Z2998,Z388⟩,⟨(R u48 Z790 48),(R u34 Z1916 34),Z3641,(R u48 Z790 48)⟩,⟨(R u18 Z1077 18),(R u60 (R u48 Z2240 48) 60),Z4068,(R u18 Z1077 18)⟩,⟨(R Z1259 u17 17),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),Z2794,(R u1 Z100 1)⟩,⟨Z455,(R (R (R Z1629 u31 31) u64 64) u160 160),Z3195,Z455⟩,⟨Z922,(R u48 (R u39 Z2020 39) 48),Z3868,Z922⟩,⟨Z1156,(R u109 Z2361 109),Z1156,Z1156⟩⟩,⟨⟨(R u1 Z205 1),Z1399,(R (R Z2907 u119 119) u128 128),(R u1 Z205 1)⟩,⟨(R Z564 u79 79),(R u39 Z1763 39),Z3324,(R Z564 u79 79)⟩,⟨(R u18 Z981 18),(R u109 Z2102 109),Z3944,(R u18 Z981 18)⟩,⟨Z1205,Z2488,Z1205,Z1205⟩⟩,⟨⟨Z288,Z1437,(R u123 Z2953 123),Z288⟩,⟨(R u109 Z664 109),(R u98 Z1836 98),Z3517,(R u109 Z664 109)⟩,⟨Z1053,(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R Z3977 u15 15) u79 79),Z1053⟩,⟨Z1228,(R u60 Z2655 60),Z1228,Z1228⟩⟩,⟨⟨Z403,Z1503,(R u127 (R u123 Z3055 123) 127),Z403⟩,⟨(R u48 Z795 48),(R u98 Z1936 98),Z3697,(R u48 Z795 48)⟩,⟨(R u18 Z1088 18),Z2258,Z4076,(R u18 Z1088 18)⟩,⟨Z1267,(R (R Z2748 u119 119) u125 125),Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,(R Z2804 u114 114),(R u65 Z118 65)⟩,⟨Z498,(R (R Z1653 u94 94) u95 95),(R (R (R Z3200 u61 61) u64 64) u190 190),Z498⟩,⟨Z936,(R u48 Z2031 48),Z3901,Z936⟩,⟨(R (R Z1180 u95 95) u119 119),(R u109 Z2365 109),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u60 Z1404 60),Z2912,(R u1 Z212 1)⟩,⟨Z614,Z1781,Z3422,Z614⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3955,(R u82 Z1007 82)⟩,⟨Z1213,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1213,Z1213⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2965,(R u39 Z310 39)⟩,⟨(R Z695 u142 142),Z1850,Z3559,(R Z695 u142 142)⟩,⟨Z1064,(R u123 Z2212 123),Z4035,Z1064⟩,⟨Z1236,(R Z2670 u50 50),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z417 1),Z1510,(R u127 (R u123 Z3062 123) 127),(R u1 Z417 1)⟩,⟨Z815,(R u98 Z1948 98),Z3765,Z815⟩,⟨(R u82 Z1115 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4123,(R u82 Z1115 82)⟩,⟨Z1277,Z2757,Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2872,(R u65 Z128 65)⟩,⟨Z528,(R (R Z1657 u95 95) u128 128),(R (R (R Z3225 u94 94) u125 125) u128 128),Z528⟩,⟨Z950,Z2064,Z3917,Z950⟩,⟨Z1186,(R u48 Z2446 48),Z1186,Z1186⟩⟩,⟨⟨(R u65 Z232 65),(R u60 Z1413 60),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z232 65)⟩,⟨Z618,(R u34 Z1801 34),Z3488,Z618⟩,⟨Z1025,(R u34 Z2132 34),Z3960,Z1025⟩,⟨Z1217,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1217,Z1217⟩⟩,⟨⟨Z332,Z1490,Z2972,Z332⟩,⟨(R Z720 u94 94),(R u109 Z1898 109),Z3632,(R Z720 u94 94)⟩,⟨(R Z1071 u81 81),(R u48 Z2230 48),Z4049,(R Z1071 u81 81)⟩,⟨Z1247,Z2700,Z1247,Z1247⟩⟩,⟨⟨(R u65 Z437 65),Z1515,(R u60 Z3087 60),(R u65 Z437 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3800,(R (R Z826 u79 79) u112 112)⟩,⟨Z1130,(R (R u109 Z2327 109) u125 125),Z4158,Z1130⟩,⟨Z1288,Z2768,Z1288,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
