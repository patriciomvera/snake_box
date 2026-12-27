import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548875) (lf 97318524510351) (lf 104576584825608357357961242) (lf 3318163)) (node (lf 7674638256168252833928) (lf 1396146674501828630) (lf 1908841) (lf 9664200720)) (node (lf 103914654638235) (lf 35737953509409) (lf 16443662517) (lf 100067235512366)) (node (lf 11745435815) (lf 15906513101) (lf 3211559) (lf 15369715802))) (node (node (lf 13490266249) (lf 35737416572945) (lf 14832853197) (lf 3539303)) (node (lf 30238650327059) (lf 4362543157) (lf 58830516477995) (lf 1245251)) (node (lf 10551960965571011592206) (lf 1630279) (lf 2007229) (lf 14362787894)) (node (lf 12416524455) (lf 114363102445710) (lf 3309875) (lf 12416524455))) (node (node (lf 17043571204107) (lf 63225878437907) (lf 1859683) (lf 3424627)) (node (lf 828750302635278472) (lf 67623924949019) (lf 13429720636300764741676) (lf 119857237147676)) (node (lf 35736342732817) (lf 15638012041) (lf 3326211) (lf 133053390143546)) (node (lf 90068884478223274941366282) (lf 114912656949392) (lf 3408193) (lf 90068884478223274941366282))) (node (node (lf 11745353871) (lf 3825639445) (lf 1941733) (lf 3342715)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 13651140117479000129618) (lf 15369224222)) (node (lf 1417385) (lf 129207314800843) (lf 3244315) (lf 15704342595)) (node (lf 7315365933) (lf 1098999269653364884) (lf 3195211) (lf 7315365933)))) (node (node (node (lf 1630345) (lf 96768768688270) (lf 121510733439131) (lf 3490145)) (node (lf 3422740499) (lf 101717107859607) (lf 860201) (lf 119856431841296)) (node (lf 121506572230805) (lf 1441187618644951072) (lf 958521) (lf 113261375242286)) (node (lf 12282355879) (lf 1695823) (lf 3195179) (lf 15435874405))) (node (node (lf 2885804043) (lf 97318524493969) (lf 14832738461) (lf 3178861)) (node (lf 118208171548823) (lf 101717040857256) (lf 13355992207901063725098) (lf 1876120)) (node (lf 87421577519247) (lf 127007486189767) (lf 16443613373) (lf 126456051843126)) (node (lf 15637815465) (lf 5436465229) (lf 3424567) (lf 15637815465))) (node (node (lf 25840603750411) (lf 102816619602099) (lf 106994141370980030466244642) (lf 3342709)) (node (lf 32437673631771) (lf 11585104750433446281242) (lf 7315726385) (lf 128653330300956)) (node (lf 88521357631641) (lf 58829174317131) (lf 3482023) (lf 14630469696)) (node (lf 129205167038635) (lf 1522279351784587282) (lf 3522881) (lf 129205167038635))) (node (node (lf 1187857) (lf 12148170901) (lf 57731273482279) (lf 3408255)) (node (lf 120409073901723) (lf 33539064438813) (lf 134706483716307) (lf 11677319203)) (node (lf 1876141) (lf 1679437) (lf 3408159) (lf 13825253454)) (node (lf 11611234445) (lf 14430126230) (lf 3408207) (lf 11611234445)))) (node (node (node (lf 1368215) (lf 35737416622125) (lf 120960977551514) (lf 3228003)) (node (lf 5570453523) (lf 101167352135830) (lf 1925227) (lf 128652524994576)) (node (lf 8117414157133615939724) (lf 811075) (lf 8255332443) (lf 15369355310)) (node (lf 1384489) (lf 12322848423588720623686) (lf 3359023) (lf 16241279077))) (node (node (lf 5033517067) (lf 97318323159184) (lf 778271) (lf 3285391)) (node (lf 12282224791) (lf 1531963) (lf 129207851638955) (lf 86871887822876)) (node (lf 87971601760398) (lf 15503794375) (lf 25636585566) (lf 12482797626)) (node (lf 1400875) (lf 663629) (lf 3359035) (lf 1400875))) (node (node (lf 9961593097067841052682) (lf 102266796671155) (lf 133056612303075) (lf 3449251)) (node (lf 50031738724379) (lf 103916399648923) (lf 202317388120112) (lf 100066161770526)) (node (lf 88521290514584) (lf 58829174300683) (lf 3326217) (lf 15704342592)) (node (lf 128655344107691) (lf 133605361377491) (lf 3227973) (lf 128655344107691))) (node (node (lf 82209907429036952849055752) (lf 16443187381) (lf 1612345848116068390) (lf 3539327)) (node (lf 119859250970779) (lf 12685107381) (lf 134156727894226) (lf 548899)) (node (lf 30239724216359) (lf 6241787981) (lf 3522847) (lf 133054732320846)) (node (lf 1433647) (lf 1794139) (lf 3539279) (lf 1433647)))) (node (node (node (lf 17717067785) (lf 35737416622097) (lf 6241869853) (lf 3359079)) (node (lf 117110136348821) (lf 35737953558581) (lf 67627280851019) (lf 11678187566)) (node (lf 17044242358287) (lf 1745101) (lf 8255135803) (lf 102266795671606)) (node (lf 3825606697) (lf 114912858300615) (lf 3506479) (lf 133056611369066))) (node (node (lf 112710479126669) (lf 63225878454323) (lf 761937) (lf 3482023)) (node (lf 6789122479188201341064) (lf 67624059232299) (lf 129207784521898) (lf 10469507100)) (node (lf 2214846493) (lf 15503909063) (lf 3227907) (lf 12483076154)) (node (lf 58827831894059) (lf 114912858284177) (lf 3522875) (lf 58827831894059))) (node (node (lf 13892722831) (lf 3825639475) (lf 893029) (lf 3162491)) (node (lf 50029859659787) (lf 103366643826842) (lf 67627817787491) (lf 113260301500446)) (node (lf 417827) (lf 99740291233316286277107722) (lf 3490065) (lf 14630469699)) (node (lf 7315234859) (lf 14832804051) (lf 3211591) (lf 7315234859))) (node (node (lf 7674566190327676371080) (lf 31339772796951) (lf 127558852821190) (lf 9663963152)) (node (lf 85835946946058649289785356) (lf 12684992669) (lf 2007157) (lf 1876003)) (node (lf 10846928735012546469922) (lf 14027432139) (lf 3260709) (lf 15436791910)) (node (lf 1360113478899417102) (lf 51133398212635) (lf 3391835) (lf 1360113478899417102))))) (node (node (node (node (lf 1161964990027153418) (lf 97318524477583) (lf 104576584825608357357895706) (lf 3375457)) (node (lf 1543675923) (lf 1396146674501730326) (lf 860263) (lf 9664225296)) (node (lf 121506840682651) (lf 1441187618913452080) (lf 16443416757) (lf 102266258800686)) (node (lf 127005338443943) (lf 14027432077) (lf 3309863) (lf 126458467762266))) (node (node (lf 92919001391241) (lf 4362477609) (lf 121510733389981) (lf 3359083)) (node (lf 152835740327954) (lf 4362543145) (lf 67627146371115) (lf 13825671246)) (node (lf 88521357615255) (lf 179225630400578) (lf 1941725) (lf 119858981978166)) (node (lf 15637749927) (lf 113813011087502) (lf 3326259) (lf 15637749927))) (node (node (lf 25840603766799) (lf 92484965266054652776169490) (lf 63229100089443) (lf 3473779)) (node (lf 1269787) (lf 67623924883483) (lf 15906726093) (lf 10469810204)) (node (lf 2214830097) (lf 1044949476249747592) (lf 3350935) (lf 548928)) (node (lf 90068884532266470469812234) (lf 1728595) (lf 3440961) (lf 90068884532266470469812234))) (node (node (lf 13892837519) (lf 7852236853) (lf 2007269) (lf 3416479)) (node (lf 102815008792731) (lf 35738222026797) (lf 13651140117479000129586) (lf 126454441230366)) (node (lf 1482921) (lf 119860593524939) (lf 3391773) (lf 16241279043)) (node (lf 7315234829) (lf 118211661586583) (lf 3244363) (lf 7315234829)))) (node (node (node (lf 1237135) (lf 96768768655502) (lf 120410684874907) (lf 3514795)) (node (lf 5570224147) (lf 100617327796375) (lf 128108608430249) (lf 9664503824)) (node (lf 121506572230797) (lf 581699) (lf 860217) (lf 14362722350)) (node (lf 127005875364007) (lf 44535523139599) (lf 3244331) (lf 15436914790))) (node (node (lf 5033287691) (lf 97318457409704) (lf 995415378645057692) (lf 3244397)) (node (lf 12282175639) (lf 101717040857240) (lf 13355992207350703931434) (lf 15436284006)) (node (lf 720663361889681550) (lf 13893181639) (lf 16443482301) (lf 128655075131446)) (node (lf 15637881001) (lf 663631) (lf 3473719) (lf 15637881001))) (node (node (lf 43432789794827) (lf 133602945179827) (lf 133606435250403) (lf 3252619)) (node (lf 50029859676187) (lf 11585104750433446215706) (lf 7315529777) (lf 133051376877596)) (node (lf 88521357631633) (lf 43435877294091) (lf 3514795) (lf 827456)) (node (lf 129205167055019) (lf 120410953392339) (lf 3547567) (lf 129205167055019))) (node (node (lf 44532435656719) (lf 16443154611) (lf 57731273252903) (lf 3441023)) (node (lf 102265185861787) (lf 35738221977629) (lf 134706483716275) (lf 12214255651)) (node (lf 1876149) (lf 5436448843) (lf 3440927) (lf 15369617486)) (node (lf 15906218155) (lf 118211594469526) (lf 3440975) (lf 15906218155)))) (node (node (node (lf 1630359) (lf 3288719405) (lf 120410617757850) (lf 3260771)) (node (lf 151736094466066) (lf 101167352037526) (lf 67627280851043) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 178127595208770) (lf 8255332411) (lf 126455514972206)) (node (lf 3288670247) (lf 12322848423588720623630) (lf 3408175) (lf 16242221170))) (node (node (lf 1155085) (lf 1466419) (lf 6376087631) (lf 3375473)) (node (lf 14429708439) (lf 33539064487963) (lf 129758144512202) (lf 95667980976156)) (node (lf 87421510402190) (lf 127008023109831) (lf 3162371) (lf 113262180548666)) (node (lf 32438747504683) (lf 5436448785) (lf 3391803) (lf 32438747504683))) (node (node (lf 9961593105863934074890) (lf 133053122248883) (lf 1876069) (lf 3473785)) (node (lf 32437673615379) (lf 103916399583387) (lf 202317387923504) (lf 102265185058846)) (node (lf 88521156264080) (lf 58829979607051) (lf 3211535) (lf 16241279040)) (node (lf 1417261) (lf 119861130461395) (lf 3293509) (lf 1417261))) (node (node (lf 97317584773261) (lf 16443220149) (lf 1612345298024710182) (lf 10201726992)) (node (lf 1286173) (lf 12685107373) (lf 134156727894194) (lf 13825064995)) (node (lf 56628003282983) (lf 7315529805) (lf 3178789) (lf 14631485530)) (node (lf 26941189316623) (lf 51133398278219) (lf 3162451) (lf 26941189316623)))) (node (node (node (lf 10268844169) (lf 4362477615) (lf 6241755165) (lf 3424615)) (node (lf 116560313385109) (lf 35737953558569) (lf 67627280850987) (lf 12215058486)) (node (lf 10551960966121102983190) (lf 1876173) (lf 13946292525157864652858) (lf 12214337590)) (node (lf 7046832169) (lf 114363102478534) (lf 3522863) (lf 7046832169))) (node (node (lf 112161729937549) (lf 32439284424723) (lf 761889) (lf 3506545)) (node (lf 720660063086346376) (lf 67624059232283) (lf 1941613) (lf 10469531676)) (node (lf 35736342749201) (lf 14027399367) (lf 3260675) (lf 15369453626)) (node (lf 58827026554891) (lf 941365585509941392) (lf 3277117) (lf 58827026554891))) (node (node (lf 96217938927759) (lf 4094074931) (lf 958565) (lf 3187075)) (node (lf 50031738740763) (lf 103366643761306) (lf 67627817787443) (lf 14362591262)) (node (lf 811043) (lf 120410416455883) (lf 3522833) (lf 827459)) (node (lf 4094042157) (lf 16443416787) (lf 3293511) (lf 4094042157))) (node (node (lf 7674638247921714299016) (lf 31339772698647) (lf 127558852821158) (lf 95667175669776)) (node (lf 85837127663781805736280084) (lf 851282596235411612) (lf 7852679221) (lf 15435874339)) (node (lf 10847144907794660253730) (lf 14832738507) (lf 3309861) (lf 15705227370)) (node (lf 1360113478899384334) (lf 67626206978075) (lf 3473755) (lf 1360113478899384334))))) (node (node (node (node (lf 1171593) (lf 792729753094504590) (lf 104576584825607806998102042) (lf 3440993)) (node (lf 3422724115) (lf 1396146124410372118) (lf 7047274537) (lf 113259361976336)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 1103514964915290292) (lf 11677466670)) (node (lf 12282306727) (lf 15906611405) (lf 3326247) (lf 128657491050586))) (node (node (lf 110511187435657) (lf 4362477585) (lf 14832853149) (lf 3391851)) (node (lf 10671562903) (lf 101717107974297) (lf 13355992207901063921738) (lf 1753240)) (node (lf 88521357615247) (lf 179227241013314) (lf 1941693) (lf 12214640694)) (node (lf 12416589993) (lf 1712209) (lf 3359031) (lf 12416589993))) (node (node (lf 43432789811215) (lf 92487031301390908245950482) (lf 106993846205060452603936802) (lf 3178869)) (node (lf 17044376608787) (lf 11584825526706189451290) (lf 15906726061) (lf 15369207836)) (node (lf 4362346525) (lf 1663051) (lf 3416479) (lf 13825065024)) (node (lf 102816082665643) (lf 63228026183699) (lf 3473729) (lf 102816082665643))) (node (node (lf 13892968591) (lf 12416622771) (lf 1892455) (lf 3359103)) (node (lf 120407194837147) (lf 35738222026781) (lf 13651140117478999998514) (lf 128653464518686)) (node (lf 1876137) (lf 128656686547147) (lf 3490077) (lf 14362984526)) (node (lf 11879686315) (lf 14430126278) (lf 3342667) (lf 11879686315)))) (node (node (node (lf 1368207) (lf 96218677297294) (lf 120960977617098) (lf 3539297)) (node (lf 3422773267) (lf 828762948696850582) (lf 128108541542600) (lf 15369109520)) (node (lf 121506572181645) (lf 614467) (lf 206715971502136) (lf 119858445107246)) (node (lf 15503581351) (lf 44535523106831) (lf 3309867) (lf 15704342629))) (node (node (lf 2885902347) (lf 97318457409680) (lf 778331) (lf 3309933)) (node (lf 14429659287) (lf 101717040758936) (lf 130307900334251) (lf 15704719466)) (node (lf 87971601793174) (lf 127008023060679) (lf 134156258083004) (lf 133053121708086)) (node (lf 15637749897) (lf 5436465169) (lf 3506487) (lf 15637749897))) (node (node (lf 43433863536651) (lf 133603213615283) (lf 128658297356515) (lf 3375481)) (node (lf 32437539397651) (lf 11585104749883086422042) (lf 7047094321) (lf 10603487262)) (node (lf 88521357598865) (lf 58829979639883) (lf 3547567) (lf 1876032)) (node (lf 102266259734699) (lf 133605092925651) (lf 3178821) (lf 102266259734699))) (node (node (lf 82209907429036952849072140) (lf 12685090997) (lf 1612345848116297798) (lf 3473791)) (node (lf 119857371906203) (lf 35738221912093) (lf 134706483585203) (lf 12482723875)) (node (lf 125356406571176) (lf 6241755211) (lf 3473695) (lf 126457662455886)) (node (lf 12685025453) (lf 14430027926) (lf 3457359) (lf 12685025453)))) (node (node (node (lf 1630375) (lf 35737416622121) (lf 1810525) (lf 3309923)) (node (lf 99516339658901) (lf 100617260679318) (lf 59930565173323) (lf 10470227996)) (node (lf 8117414157133615890572) (lf 1679561) (lf 8255266907) (lf 128654538260526)) (node (lf 3825541159) (lf 12322848423588720590862) (lf 3440943) (lf 128658296356966))) (node (node (lf 42333143965709) (lf 32439284441139) (lf 6376087583) (lf 3441009)) (node (lf 118209782210711) (lf 67624059232307) (lf 129758144512170) (lf 100066027552796)) (node (lf 1318945) (lf 14430101703) (lf 3187075) (lf 14362820666)) (node (lf 58827026571307) (lf 663569) (lf 3440955) (lf 58827026571307))) (node (node (lf 10671497359) (lf 133053390684339) (lf 827491) (lf 3506553)) (node (lf 50029859659795) (lf 102816351084699) (lf 202317119488048) (lf 10603724830)) (node (lf 319523) (lf 99739700883462732043010058) (lf 3244303) (lf 13825065027)) (node (lf 3288703019) (lf 133055269994707) (lf 3342661) (lf 3288703019))) (node (node (lf 114910844690577) (lf 16443154581) (lf 128108608643271) (lf 85771570872336)) (node (lf 51129237069837) (lf 12685107357) (lf 134156727763122) (lf 1753123)) (node (lf 56628540153895) (lf 5436448781) (lf 3195173) (lf 1753189)) (node (lf 25841409253391) (lf 51133398278171) (lf 3277139) (lf 25841409253391)))) (node (node (node (lf 11342651529) (lf 3288719377) (lf 1567303803656044572) (lf 3457383)) (node (lf 116560313417877) (lf 4362543159) (lf 59930564976683) (lf 12483493946)) (node (lf 10551960966121102983182) (lf 1876181) (lf 2007277) (lf 12214362166)) (node (lf 7046897705) (lf 936862535504150670) (lf 3162419) (lf 7046897705))) (node (node (lf 112161730035853) (lf 63225878470707) (lf 663585) (lf 3539313)) (node (lf 828750302635278484) (lf 32439015923739) (lf 7315742797) (lf 113260167282716)) (node (lf 2214846481) (lf 15638012103) (lf 3285391) (lf 126456320278586)) (node (lf 58827831861259) (lf 114912791199888) (lf 3350935) (lf 58827831861259))) (node (node (lf 113810124972175) (lf 7852171315) (lf 1876195) (lf 3219847)) (node (lf 50031738707987) (lf 102816283967642) (lf 64329148555315) (lf 119857371365406)) (node (lf 434221) (lf 129206509478091) (lf 3326229) (lf 1876035)) (node (lf 3288702989) (lf 14295916693) (lf 3342663) (lf 3288702989))) (node (node (lf 7674638256168252850316) (lf 30239992635415) (lf 127558852591782) (lf 100065222246416)) (node (lf 85837127663781805736280076) (lf 35738222010417) (lf 1675403390463279156) (lf 15704342563)) (node (lf 10847144912192706764834) (lf 15906480331) (lf 3326245) (lf 16242098290)) (node (lf 1360112928808026126) (lf 67626072629275) (lf 3490139) (lf 1360112928808026126))))) (node (node (node (node (lf 1237129) (lf 96768768688294) (lf 121510733439179) (lf 3473761)) (node (lf 1812127763) (lf 101717107957927) (lf 7047274537) (lf 14362476560)) (node (lf 103914386186389) (lf 1441187618913386528) (lf 958569) (lf 11677491246)) (node (lf 127005875314855) (lf 14832738445) (lf 3162411) (lf 133055537627226))) (node (node (lf 1812062219) (lf 97318524526737) (lf 14832803997) (lf 3457387)) (node (lf 100615985504407) (lf 101717107875993) (lf 13355992207901063921706) (lf 14630977626)) (node (lf 88521357582479) (lf 118211393167559) (lf 1810621) (lf 15369420854)) (node (lf 11879653513) (lf 5436465229) (lf 3408183) (lf 11879653513))) (node (node (lf 43433863553039) (lf 92487031319405306755432466) (lf 106994141352965631956762658) (lf 3277173)) (node (lf 17044376608779) (lf 11585104750433446281258) (lf 1067481769849749676) (lf 126454307012636)) (node (lf 4362346513) (lf 50033081294923) (lf 3449251) (lf 1753152)) (node (lf 129204361732267) (lf 1522266157645053970) (lf 3506497) (lf 129204361732267))) (node (node (lf 113811198828687) (lf 12685058227) (lf 57731273482311) (lf 3383707)) (node (lf 120409073885339) (lf 33539064504349) (lf 13651140116928103333938) (lf 133051511095326)) (node (lf 1482925) (lf 128657491853515) (lf 3359007) (lf 119860592590926)) (node (lf 12684992683) (lf 118211594469526) (lf 3359055) (lf 12684992683)))) (node (node (node (lf 1630351) (lf 1450033) (lf 120960977617050) (lf 3162467)) (node (lf 5570256915) (lf 101167352135846) (lf 128108407095464) (lf 126453501706256)) (node (lf 8117414157133615939732) (lf 680003) (lf 8255332459) (lf 11677769774)) (node (lf 15503646887) (lf 43435743043599) (lf 3326251) (lf 15705350250))) (node (node (lf 5033385995) (lf 97318457376912) (lf 778319) (lf 3342701)) (node (lf 118209782161559) (lf 101716906541208) (lf 130307900137643) (lf 16241590386)) (node (lf 87971601793166) (lf 14430052551) (lf 1007711) (lf 12482773050)) (node (lf 8560118009301034123400) (lf 5436465169) (lf 3522871) (lf 8560118009301034123400))) (node (node (lf 43433863667727) (lf 133603213631667) (lf 133056343867619) (lf 3424633)) (node (lf 32437539397643) (lf 103916399648939) (lf 202317388120144) (lf 95668115193886)) (node (lf 88521223381137) (lf 50033081278475) (lf 3383707) (lf 15435874368)) (node (lf 128654538801323) (lf 133605361361107) (lf 3195205) (lf 128654538801323))) (node (node (lf 82209907429036952849072136) (lf 12416622741) (lf 1612345848116297766) (lf 3506559)) (node (lf 119859250954395) (lf 11658617006051033448476) (lf 133605898215603) (lf 524323)) (node (lf 1368103) (lf 7315497035) (lf 3490079) (lf 128656685744206)) (node (lf 15906250925) (lf 118211594469526) (lf 3490127) (lf 15906250925)))) (node (node (node (lf 891803995751956616) (lf 3288719401) (lf 6241869901) (lf 3342691)) (node (lf 117108525703317) (lf 1515577) (lf 59930565173291) (lf 10604445726)) (node (lf 1302559) (lf 1745097) (lf 8255266875) (lf 133052584837166)) (node (lf 2751782921) (lf 12322848423038629232654) (lf 3457327) (lf 133056342933606))) (node (node (lf 95118293082253) (lf 63225610018867) (lf 6375989279) (lf 3457393)) (node (lf 14429905047) (lf 33539064422427) (lf 129758144315562) (lf 102265050841116)) (node (lf 35736342749213) (lf 15503843527) (lf 3195139) (lf 119859250413626)) (node (lf 32438747488267) (lf 114912858316945) (lf 3473723) (lf 32438747488267))) (node (node (lf 11745239183) (lf 1482805) (lf 860261) (lf 3539321)) (node (lf 32437673615371) (lf 103366643826858) (lf 1990771) (lf 10603749406)) (node (lf 352291) (lf 99740291179273090748661770) (lf 3457297) (lf 1753155)) (node (lf 4094009387) (lf 133055538430163) (lf 3162439) (lf 4094009387))) (node (node (lf 6493974569610265067656) (lf 1499191) (lf 127008828350631) (lf 86871082516496)) (node (lf 51131384569883) (lf 12685058205) (lf 133605831098546) (lf 14630469667)) (node (lf 56628540203047) (lf 7315628109) (lf 3227941) (lf 1876182)) (node (lf 1360113478899417126) (lf 67626206978123) (lf 3293523) (lf 1360113478899417126)))) (node (node (node (lf 13490135177) (lf 4362477613) (lf 14832853205) (lf 3506535)) (node (lf 1237015) (lf 3825655849) (lf 67627146567723) (lf 1245248)) (node (lf 10551960966121102950414) (lf 125358554317000) (lf 2007261) (lf 113261912113206)) (node (lf 11879653543) (lf 114363102478478) (lf 3277107) (lf 11879653543))) (node (node (lf 1171471) (lf 63225610002451) (lf 1585318752055590944) (lf 3391859)) (node (lf 828746454143238280) (lf 67623924949035) (lf 7315742765) (lf 14362574876)) (node (lf 4362346527) (lf 15638077641) (lf 3293443) (lf 128655343566906)) (node (lf 90067113590792198824411146) (lf 114912791167120) (lf 3375425) (lf 90067113590792198824411146))) (node (node (lf 113811198713999) (lf 4094107701) (lf 1908965) (lf 3244411)) (node (lf 50031738707979) (lf 1548349) (lf 63228563054643) (lf 10604027934)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 3211543) (lf 15435874371)) (node (lf 7315267629) (lf 16443416725) (lf 3162443) (lf 7315267629))) (node (node (lf 7674638256168252850312) (lf 1396146674501828646) (lf 127008761233574) (lf 102264245534736)) (node (lf 88521223397525) (lf 35738221944865) (lf 16443662549) (lf 16241279011)) (node (lf 100617059377319) (lf 14832771277) (lf 3162407) (lf 14630559834)) (node (lf 97318524510375) (lf 104576584825608357357961290) (lf 3244381) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13023cdc3d107c9 0x894382479d88b2 0x86c340479f843a 0xe423cfc79f0cf6) (w 0x1e8e1d587a1885e 0x1e960aa815b08dd 0x1e9e1d1833b073d 0xc9c3d4c0ad07d9)) (q (w 0x13523d5c35d063e 0x10c0fc47ad8f3e 0x1ec633386188f5f 0x16fc2b3c6670acd) (w 0x186c32885948f67 0x1ede24186aa8f6b 0xe7a3dcc6670b7d 0x1ef602f87bb876e))) (q (q (w 0xc242e4c54d0b91 0xc242a585c68f7f 0x30c16c47c18ade 0x1f16328864e8f87) (w 0xc243e3c50d0b86 0x19cc09f829d044a 0x1f2624186970d36 0x1f2e32786510c69)) (q (w 0xe8435583b90f91 0x2dc00580b308fe 0xd743d5831f0022 0xf941f684e90966) (w 0x147427c8463066a 0x89418447c989fe 0x1f3e22584788f9b 0xe843e8c00b07d9)))) (q (q (q (w 0x1f5605683ee8fa7 0x1f5427487ab0965 0x1eae27f851d08c6 0x180a3ebc6670b21) (w 0x1f6e08f87d98ace 0x14c23eec5190a61 0x19323efc54f0cca 0x199c33247e18cce)) (q (w 0x16c23f1c5310c06 0x18042bd45b18cce 0xc4c3f2c15f0ba6 0x1fa62a4861c8fcf) (w 0x72c38547eb88e6 0x1fb6390825102ee 0xe823eec7dd0e69 0x11e419f87ef801a))) (q (q (w 0x16423f8c32908fe 0x13fc1e947f38f72 0x1f2425983610feb 0x1f842d247f78a3a) (w 0x1fb414e827f0a1a 0x1b6a3f0c2330e42 0x36c06086bf0292 0xb1c166829705ca)) (q (w 0x151432685b30a1a 0x14c433286690a9e 0x93c05587350a32 0x1de4241801f0fc2) (w 0x1fdc27b82330fe2 0x1dcc18f842d0d4a 0x12d41b0835d0362 0x13fc27c84630966))))) (q (q (q (q (w 0x7e28e87c90a02 0xa5c35280ab0521 0xe8a2a2c4830a1a 0x1fb625887e18016) (w 0xa543f682d70fb9 0x11b4237832102de 0x19342a786190cca 0x151624184410a8a)) (q (w 0xb5a3eec3610819 0x146438587350396 0x1994237853102ee 0x1434326854f0c32) (w 0x151439047ed853a 0x1f743b9842d0fda 0x13a427587790906 0x1f2400f84410896))) (q (q (w 0x7e290851f09f2 0xe8a2a2c0af0d59 0x5bc2388321001a 0x18642a28483052a) (w 0x143414b82908f93 0x1f242a7864d0a8a 0xcfc24745458906 0x11fc23c839b030e)) (q (w 0x118c2a287950666 0x68c247454589f2 0x11e41cd833f0f93 0x1eb23f6c33308fe) (w 0xe6c02c8065074a 0x151c31a83350746 0x1cac14e850d0c9e 0x1e5424184f90a8a)))) (q (q (q (w 0x7c231877b0fda 0x1ab4057872a8a8b 0x120c286829d07d2 0x1fc62e683128c9f) (w 0x11243fbc60f0a6a 0x19342a7861908da 0xc9c18f83690c9e 0x151427683e50642)) (q (w 0x1bf427f84d709f2 0x1e54241878d0ec2 0x7c231877b0fda 0x193e00583a08a8b) (w 0x1dec3f6c33507c9 0xde43e947f9803e 0x1ff633386328ff7 0x120c29884d50cca))) (q (q (w 0xcd43fd83668fff 0x1dec2a287f907a2 0xccc1f24545803e 0x151422684e90ff3) (w 0x7e231801f0ef6 0x15161db83b9063d 0x18aa3fdc54d0ae1 0x13042bb88018c96)) (q (w 0x20042e8480382be 0x1562260c3130982 0x72c10645598c16 0x20160bb81f69003) (w 0x18ca403c1890525 0x93c16b48098fae 0x203610d83089017 0x19c2337c66f0a61)))))) (q (q (q (q (q (w 0x15c62b885310a9a 0x203e2cb86390ad9 0x204618282e50d81 0x204e239816f0529) (w 0x1d1c19387ab0d3d 0x118c259835d063e 0x7c3a884ff0a3a 0x13a43f687468f57)) (q (w 0x1cda00fc01f0f56 0x1dca3d5c5150a2e 0x36c08e47ed885a 0x11f40d5828e902b) (w 0x120c3d64817830e 0x10b421886dc8f5b 0x206e0dc81f89033 0xc2440ec50b09a9))) (q (q (w 0x11f240fc5bf0c66 0xccc3c14821831a 0x196c2ce48238ee6 0x57c12285730b3b) (w 0x209605a8132848b 0xfb2413c29d04fd 0x1ff430c48298676 0x472415c4cf0c33)) (q (w 0xb7c3e1482d901e 0x15b4182811d105f 0x165c2a785490b7e 0x16c42df454f8b22) (w 0x20c60c5847a8b23 0xb62419c2f50e5d 0x19c097483585ea 0x20e605480ba906f)))) (q (q (q (w 0x171c41dc60b0c11 0x17b241fc43f107b 0x182c2f745ed8c72 0x16a2420c5990bdf) (w 0x1f6421f45478a8e 0x1f6641f83068b53 0xe6a41fc5430ba9 0x19ac29848438666)) (q (w 0x10841ad84108cd7 0x211e2a48596908b 0x1692424c5c503f6 0x212e2df85a58cce) (w 0x15bc141854b0b59 0x213e2a3856a909b 0x214626a854d0c79 0x165c429c6390cd9))) (q (q (w 0x21560fd85978a62 0x1c8242bc54d0b35 0xa5242cc747053a 0x108418f485b8316) (w 0x15be2a5856e90bb 0x152e2a58609087d 0x167a42fc0670411 0x14f62bc82470a7a)) (q (w 0x15f2430c77702d9 0x1f922a1c15f0a86 0x13ca130c31304c2 0x1f9622e857d88c6) (w 0x81a431c0e90265 0x72c25b48658396 0x21a6033813290cf 0xc1a435c44b0969))))) (q (q (q (q (w 0x199c2f3486d9092 0x17e2438c60310df 0xc9c1d048738cc6 0x21de2f6856c90eb) (w 0x14643c24879872a 0x17aa43dc7ab0e7e 0x62c23e487d8ca2 0x22060c5820c90ff)) (q (w 0x14c418387b90cc9 0x1b2c17287408ccb 0x220e24184708f73 0x1b6a442c7c1023d) (w 0x110c37248878862 0x222e134809c9113 0x13c2446c4310dc1 0x47a447c45d08c6))) (q (q (w 0x47a448c1fb101e 0x152431b48938ae2 0xc5c18c83c0912b 0x188e3338622912f) (w 0xaaa333c3370741 0xc22155c2ad02c6 0x194432042ad8432 0x226619a83a08c83)) (q (w 0x226e05481490259 0x22760b081670551 0x103c209837b06c9 0x228619a8016913f) (w 0x228e39181770f05 0x229631f86630b4d 0x6c4453c23305ad 0x22ae19a83a29153)))) (q (q (q (w 0xb621a1c1ab0685 0xb22456c26504da 0x22c618288af8b22 0x15cc459c65b0a65) (w 0x6ec45ac15f0006 0x120428641b5836a 0x18fe331863e916f 0xc1a45cc1b903f9)) (q (w 0x1fcc18348bb8b7e 0x14cc00148bd83f2 0x4c1d045338a6a 0x22fe0f281d08a6b) (w 0x16ce2d986630b25 0x1c12460c5910595 0x1dc2461c701053a 0x10bc38f48c5885e))) (q (q (w 0x2326074840e918f 0x232e216842f0ecd 0x233607380650399 0x233e297823d0599) (w 0x11ca2a6c54d0b71 0x117422745b982ee 0x23460318130889f 0xe8a469c5490b55)) (q (w 0xd843b248d586c2 0x236621787ed11af 0x236e184884b104d 0x135246ec29d0611) (w 0x179a46fc3b5043a 0x1ff626a85e78ffa 0x1b622a4c5490b89 0xd84470c42f0862))))))) (q (q (q (q (q (q (w 0x6c410648e39032 0x239e00a820a91cb 0x22c629782e51161 0x2282474c1cb0411) (w 0x18da450c19f034e 0x18de18485498a92 0x22c2475c3b509a9 0x10c434b48ed847a)) (q (w 0x23c614e86d491df 0x139a479c4310da1 0x107c42e48f5847a 0x1d9247bc40d10bb) (w 0x212c14048f9885e 0x18e431348fb860a 0x233c25585b70c4f 0x79c0f682088b6f))) (q (q (w 0x23fe0cf820891fb 0x11cc13f88d30c39 0x240611e82c891a7 0xb1a312c6630c49) (w 0x20240fc49038a9a 0x241607482dc9013 0x1db2483c0631195 0x10bc3a24909885e)) (q (w 0x196c2f9490b853a 0x177a486c5cd0be7 0x4409945df8cb6 0xc9c1f6490f80c6) (w 0x244e20581329223 0xe8a328c6510c35 0x541f749158666 0x19c1cf49178022)))) (q (q (q (w 0x246e00a83a29233 0x1d1a48ec1670461 0x110c2db491f87da 0x248619a83ee8b6f) (w 0xc7a491c161055d 0x584116492587b2 0xcd43a2422d845e 0x8be48f8747085e)) (q (w 0x8bc21880b30da9 0x247e11982dc845f 0x249e3a784430ea1 0x11c626a861908e1) (w 0x1d1a30cc6270951 0x2024269422f845e 0x24a603383a29013 0x13522cdc8510b35))) (q (q (w 0x22cc2e648518c6a 0x22d22e6c3130006 0x13ca459c2350476 0x93c14a492b8882) (w 0x24be14b828e925b 0xb722d9c5b3119d 0x11742264931849e 0x24ce217876e889b)) (q (w 0x18ea49ac42f0e11 0xf441f449378c16 0x10841af84109273 0xb9445783068843) (w 0x24ee1b0839a915f 0x212e140884b0611 0x24f638080430cf9 0x1ea29ec53d02bd))))) (q (q (q (q (w 0x13da1c3c37f070e 0x198c2b4493f849e 0x250e43986689283 0x17324a2c53107fe) (w 0x11f21a7c347069e 0x10324a3c33f0676 0x13b4282494986ca 0x3a416c494b84d6)) (q (w 0x12ac15e84e6929b 0x253e06d811a857b 0x100a2fcc9410bf1 0x250628a834d0196) (w 0x9ce135827305ad 0xd8a4a8c0c90235 0x13d24a9c31f0796 0x23fc1064955803e))) (q (q (w 0x255e26184b291ff 0x1741d0495986ba 0x25760a6813092b7 0x24dc304495f80ba) (w 0x24de052895e8c13 0x13ca4afc35b0f75 0xb643814961849e 0x259616f82da92c7)) (q (w 0x11b24b3c3ab099d 0x15c44a749698906 0x19a429845718a32 0x25ae17a86b28cd3) (w 0x25b60c282a70525 0x1ec03f814f0079 0x17562ea831292df 0x11b429888530c39)))) (q (q (q (w 0x2bc34c461d8906 0x20ae415846c90a7 0x20aa4b8c1350259 0x19c2415c4830756) (w 0x14c416689738a9a 0x16be2e585ae859b 0x25d629882810ce2 0x25de1f2801307d1)) (q (w 0xe6e1cf800f0735 0x134a4bcc9770e15 0x44148497b8756 0xc7a4bfc28f12fb) (w 0xf3438549818986 0x25e438884c3063e 0x26160d282929307 0xc4a4c3c18708f5))) (q (q (w 0x5423d45d18ba2 0xcdc23f498988f2 0x263624089889317 0x1f2623c87c908fd) (w 0xc4a4c7c0db0805 0x20fc2c245d38ba6 0x77c428483f8626 0x26460ef84c090a3)) (q (w 0x2cc4c9c0550261 0x51c367867b132b 0x10fa4cbc135027e 0x2666022839310e2) (w 0x36c065896b0e05 0x243648683128e07 0x14c22fec60b0bf9 0x1874389496b92e6)))))) (q (q (q (q (q (w 0x25ce04b83e08c3b 0xb224cdc3630965 0x25a4389496b92d6 0x214e42988c2933b) (w 0x1e8c30dc87d0c35 0x14c44a1840090fb 0x250e022811c9187 0x4724cfc3210729)) (q (w 0x141243cc04510f2 0x1184263450588c6 0x123622f848c898f 0x2062247c45f091d) (w 0x118c4a54907920e 0x7060ab81c09297 0xc9227ec45b09f9 0xc341ac43258616))) (q (q (w 0xd5e186835686b3 0x70a1aac30d06a9 0x56412341c382ae 0x90e0ac8242848f) (w 0xf1a0bcc15502f1 0xc3c1e443c7861e 0x6fe0ab81be8793 0x5ea0bec15502f9)) (q (w 0xc2c191417b82aa 0x111e0ad84468647 0x1122222c15b0889 0x10d44a7444982b6) (w 0x25b6055896c929f 0x6d2122c1590489 0xc341a741b582ae 0x21e621b8878869f)))) (q (q (q (w 0xa29fc53f0005 0x14dc00145418a82 0x14e629c80028a6f 0x57a001c53b0005) (w 0x15d40af453b8ae6 0x15d62bb815e8ae7 0x57a2bbc57902bd 0x173c189415f8af6)) (q (w 0x15e632f851a8627 0x146a2bdc6610a35 0x19c4298451b8cb2 0x14c633685308b9f) (w 0x155a2b1c6630ac5 0x182c2b245578c72 0x156e2e5855a8acb 0x175a2e5c65b0c1d))) (q (q (w 0x196c2bf45d78cb6 0x161e32d85868aff 0x162228dc65b0a35 0x19742f045898cba) (w 0x14de32e85368bc3 0xc4a2b9c65d0ae5 0x192c30843138cba 0x14e632585388c17)) (q (w 0x17422bac64b0ae9 0x18c430945d18c96 0xe31880028c1f 0x176a2bbc6310aed) (w 0x18042fb45db8c02 0x14fe300853e8bef 0x15422e9c6010ba5 0x16f42ae45518b7a))))) (q (q (q (q (w 0x16162de85848abb 0x168a2c7c5bd0b1d 0x16f42a045a38b7a 0x111e18884468a83) (w 0x1122222c3110889 0x115422344498622 0x111622a8444888f 0x1142224c4550891)) (q (w 0xf6c4a5445188ba 0x1806134809a8b7b 0x73a308c2e50609 0x184e16e82d903ce) (w 0x134a318c7df0b7d 0x14fc2d046398a92 0x13cc1ed84f68b43 0x196643b811c8c97))) (q (q (w 0x474367465b872e 0x197e07182d88cbb 0x134a330c8730cd1 0x18e41834663912a) (w 0x19c631883088cdb 0x1141d786590725 0x24ae119892a8cb3 0x252e06183c3081d)) (q (w 0x46a4d0c33907dd 0xe424d1c66f0ade 0x172418249a58642 0x26a62fe861e934f) (w 0xe424d5c6310609 0x1b3a4d6c4cf0bce 0x26941f249af8236 0xfb21f9c3c307e6)))) (q (q (q (w 0x3a420849a5813e 0x26ce4d186ce9363 0xe6a4dac3cb12ed 0x30c20849b78816) (w 0x26ee1e183e89373 0x26f6184854909a9 0xf224dfc00f07dd 0xd341ff43c9921a)) (q (w 0x112c19c87c8921b 0xd344a249c18e22 0x270e19287a2928b 0x2716240816f08f5) (w 0xc7a4e3c0a907d1 0x139a4e4c4270852 0x119c26749cb8882 0x18cc25289c30f46))) (q (q (w 0x19bc3ef86250bde 0x1c5428a834d0cd2 0x17c24c1c4bb1306 0xf344b949cd8b92) (w 0x1444337497389fe 0xe442ec8324939f 0x1c2a4e8c4390626 0x274e1d5843f132e)) (q (w 0xa84272825b0609 0x87c111815f09f6 0x10ec1f985d3103e 0x1c144e984170e16) (w 0x20ec2f787df0756 0x19042e785c9139e 0x1c3c38386e90cd6 0x1c143cf881e87e7)))))))) (q (q (q (q (q (q (q (w 0x10643598699029e 0x57a4e9c135087e 0xf5c1f249d58326 0x265e4cb870493af) (w 0x1f8e3f189d9887e 0xfb24edc70b0756 0xc941c849dd8152 0xd343e7871493bf)) (q (w 0x120c38989d1065a 0x17bc44a84cf0902 0x10e44c1866f0a62 0x1c1c38783130bb2) (w 0x26ca4c1c4bb082e 0xf0c1fa808b138e 0x4ae054812a87eb 0x1c544d9c44b0965))) (q (q (w 0x1c4c4e88345069a 0x278620b87070e1e 0x1c1c38783f50791 0x35409586ce87eb) (w 0x101406180270a82 0xd341c9803f07ea 0x133c26a81df0f3a 0x22544e989e10906)) (q (w 0x1f7c43985ef1076 0x1ba4334866f0a62 0x1a642ea84390876 0x1c1c38785d10c56) (w 0x1c2c38b8983082e 0x13c2095c9db07e6 0xfb21f9c4ff079a 0xcb423e43f5815e)))) (q (q (q (w 0x260e28084f28c57 0x274e1b8836d0721 0x10724edc37d06c9 0xf1a20ec5d10bfe) (w 0x24627184e10122 0xd622ffc3390fa9 0x1f561ca83910056 0x26824f0c0ad0d31)) (q (w 0xc943ea49e3816e 0xc4c2e885d90bc6 0xc843d445d18872 0x12442e889d313cb) (w 0x174634c87070e1e 0x26be04f80a9135d 0x26bc4f3c33907d9 0x27441a284110186))) (q (q (w 0x10ec20a87070e1e 0x17bc2e787fb0d32 0x6fa21dc7130cde 0x13942c4815f0472) (w 0x17642ed802903aa 0x12a41e185070912 0x133c269839313be 0xda41bb836d1292)) (q (w 0x1c3c2e887150876 0x190421c83890dd2 0x17bc33486250cd6 0x1c2c29888950cde) (w 0x8e6095870d082a 0x133c26a83771321 0x1c3c248843b8906 0xc841f645898e0e))))) (q (q (q (q (w 0xddc1b684a48ba3 0x135425f89d493a3 0x13ec283846f099e 0x174c3f885f30122) (w 0x162438a844313a2 0x190431288950472 0x19ac33485310ca2 0x4ac37487070e1e)) (q (w 0xf444bb42398872 0x17cc11c87168be7 0x4ae095870d0e16 0x1c2a11cc32d07c9) (w 0x19bc41d843f132e 0x1412095c3ab0256 0xcc423f49d584d6 0x13d429582d88663))) (q (q (w 0x27a629382d88a57 0x266a4f5c0e705b1 0x26ce22589b306f6 0xb6c4f6c26704a5) (w 0xcbc1f649ef85ba 0x1c44261831f13e3 0x27ce38b850f0e2a 0xd7c3d4832f063d)) (q (w 0x279c22789f30966 0x1a644bb83cb015a 0x1c4438b850f0e2a 0x1c2c2f9870b0256) (w 0x27d62d4811a93e7 0xa024fbc4db0501 0xcbc3d449f98466 0x1fda4fec69913f7)))) (q (q (q (w 0x20ac4d68449068e 0x21421a3c3ab0906 0xd1c4ce879d0ca2 0x112405683ed0642) (w 0x174c34c86150c5a 0xc7c38983690906 0x1c1c38787111382 0x1c2c4bc83ab079a)) (q (w 0x144438b85150e2a 0x4ae09589f30e1a 0xd1e280824d09e5 0x4ae38589fd0255) (w 0x11e2428c5bf0611 0x275a4cec4810642 0x275a4d6c3170676 0x26ea4e0c317065a))) (q (q (w 0xd9420849d7813e 0x27f628987de93e7 0x7024ffc24f051d 0x279a0e0c5750b16) (w 0x177c3f84a018166 0x90427247d58faa 0x152e2a5866e9407 0x179c2694a058756)) (q (w 0xa4c1328254940f 0xfc4cf4a09852a 0x279a505c13307da 0xf542064a0d816e) (w 0x255e1af8956941f 0xb5a508c58102f5 0x19042704a1384a6 0x120423c44e18cd6)))))) (q (q (q (q (q (w 0x285e1e189c6942b 0xc7a50cc609087d 0x10544dc4a1b86fe 0x287612782d89373) (w 0x112250fc0e905b5 0xf4c27847f78fee 0x288e127897e9443 0x289622485cb0a75)) (q (w 0x1972513c33308f1 0x283a32ec03f00c6 0xd7418f4a2986b6 0x28b60f581cc9457) (w 0x28a23e9c3350fa5 0x27841f64a298632 0x11b4517c32113c3 0x30c32e4a318e16))) (q (q (w 0x28ce2de852c8cbb 0x28d609587d30e11 0x20ec51a83a513b1 0x276638b870d139e) (w 0x19761b0865d0821 0x197442e800b1051 0x265c21f860d0ff6 0x210c1d289150e22)) (q (w 0x2764095870906c2 0x210e1b0839a8cbb 0x120c26789971431 0x210c1d284bb0e26) (w 0xd8432e844f0966 0x1976095870913b2 0xd843ee89b70821 0x197632e870a932f)))) (q (q (q (w 0x26de3e9833f0f91 0x1c2c3888333144e 0x1974228812b0e12 0xc4c2ec832293b3) (w 0x1c4c2418a30946b 0x1c4c221866b0ca2 0x197438a850f13b2 0x88c2a1465d8e2e)) (q (w 0x5d423749d9843e 0xd141cf4a31890e 0x28e60318132946f 0x1c4422589b70f9d) (w 0x16433349b78666 0x28ee1d287d28ccf 0x1641dc832b0741 0x1c5428a87e2947b))) (q (q (w 0x1e6c1d2870d136e 0x1c2438583330fa6 0xd743dd4a3f8256 0x28f402c831f0f77) (w 0x51c50c4a3d8e22 0x1c1451e867b0f5a 0x1c244bc83cd1476 0x2b41f447ad8256)) (q (w 0xffc02c8a3692f3 0xed433d89790786 0x19bc2fe87e3074a 0x4ac384870b0d32) (w 0x1c542f9870d0a2a 0x1c2c51f87130f5a 0x1efc30643ff8cba 0x1eb61a283a28cbb))))) (q (q (q (q (w 0x258a121c59f0485 0x167e061870301b6 0x11f2381c1bd0955 0x16444c47e3866e) (w 0x258e19989e09133 0x18cc4bcc4390875 0x12444b187130fbe 0x1c5c28887070e1e)) (q (w 0x4ac38483ff0e1a 0xccc4e087c892c7 0x110c30e49e18e22 0x1c3c51a85110e26) (w 0x4ac1ff84170e0e 0x258c38a845113c2 0x1c5c09587090e16 0x2c4f349638e1a))) (q (q (w 0x1c2419983610746 0x441f649e18256 0x2784228847f1433 0x4ac38489630666) (w 0xe0418f49e18e16 0x28f6191846c946f 0x30c41487fb135d 0x1624208831f0c7a)) (q (w 0x1c444cb836112ae 0x16260958709082a 0x143c2218a2f0c39 0x26d434c85890e2a) (w 0x1c4c4b187170e16 0xffc21c89e1089e 0x18cc3d88a3c8b13 0x187624189790892)))) (q (q (q (w 0x268c4ba82330b3d 0x214c05786cf0e02 0xfb434c809f0152 0xccc4db87150a2a) (w 0x1c342c4812b0e12 0x98c286459f8e16 0x150c15083050e23 0x16fc40f821f0446)) (q (w 0x145433587df0f8a 0x1fc42e585d70c3a 0x120c20b84390baa 0x1c34382859f0e26) (w 0x4ac37487070e1e 0xffe2c484d707fe 0xffe1ff85f30b11 0x1c2a2c4c60909a9))) (q (q (w 0x51c38243ff87fe 0x120c26a459f8cf6 0x1a6449b86ce8c3b 0x1c241ff8705027e) (w 0x4ae1ff859f0256 0xffe1e8832707c9 0x10022cfc54d0595 0xf7404e467b81a2)) (q (w 0x1a6622587c8813b 0x72c105818d0899 0x1c3e05987208dd3 0xcd41f647138266) (w 0x106417a86b48e2b 0x214e28a872a8f93 0x1c7a49bca170801 0xdd413049638756))))))) (q (q (q (q (q (q (w 0x3f407d819903ba 0x3c3e887208333 0x9860e582dc83bb 0x58c0d2809d017d) (w 0x83410581e50462 0x25dc1f680150012 0x267c1f6409d83ba 0x1c04023881f10de)) (q (w 0x1c6c0a98225013a 0x1a40ee8131026a 0x1a40a4869a80d3 0x82a034c1dd0262) (w 0x112c25c409d8022 0x4c40a6869a8e03 0x25e633e81dd0e1e 0x265e46387150e41))) (q (q (w 0x25e438a80690e3d 0x265c4bc83b50e42 0x1c3c09840698246 0x77438981dd00d2) (w 0x7763f981f880d3 0x1c3e06980d70a81 0x1c4e10882150a75 0x8323f9c519131d)) (q (w 0x25e60c6847f0962 0x846108821502bd 0xb7210ac35d0f79 0x150a133c2db04ce) (w 0x39c16d47bd8546 0x265e02b820a931f 0x8324cfc1cb05b5 0x11ea45fc20b117e)))) (q (q (q (w 0xde41b349af8306 0x12d41be8362936b 0x5b24f0c4b9136f 0x60c1034a178e4e) (w 0x32c21a811c945f 0x238438a8886947b 0xc7c1e588f6947f 0x290644688871032)) (q (w 0x2384520839907c9 0x221c446831f0796 0x23841db83b91032 0xede42e840e8733) (w 0x23841cc8899110d 0xe8c0058a3e8733 0x15d42f14a3f91c2 0x238419a8a3e8bc7))) (q (q (w 0x1ea44774a3f910e 0x28fc1ad831f064e 0x2384443888d0796 0xc842384a419032) (w 0x2bc14983ef02de 0xa5c14e88ef11e6 0x135431e85c90f9a 0xed42418147044a)) (q (w 0xe6433b8887045e 0x1fe437143999482 0x11c644388e10732 0x114418f80110661) (w 0xfb451f88e306b6 0x223423883d10796 0xe6437183331032 0xe66218888711c2))))) (q (q (q (q (w 0xe8a238c59b03f5 0x2304183459b80ca 0x6c411782e50f9b 0x14bc105820d041e) (w 0x22bc1174819826a 0x221e09a852f041e 0x16d42a3890b04fd 0x221c10481b1119e)) (q (w 0xf2c1db45b5847a 0x22be0598398911b 0x104c20883d91435 0x236445f433b8676) (w 0x2cc00980111252 0x5840e848c18732 0x13c41358250919f 0x26d41d048e189ee))) (q (q (w 0x23be059813091c7 0xe6403088f90732 0x26d61e884f691e7 0xf44278826b09ed) (w 0x286e0eb88b484d7 0xf44135825109ed 0xf442da88c484d7 0x23cc40c816f122e)) (q (w 0x1af407487330186 0x1d94059813301ca 0x10bc1cc88cb00c2 0x1af40c488188b6b) (w 0x3a407281250e66 0x232c21783990186 0x4962da88c711e6 0x231c09280611049)))) (q (q (q (w 0x10bc3b283990b6a 0x16d60c58292824b 0x1a92479c0b10265 0x4cc0598a3f814a) (w 0x4941cc80671483 0x13dc2db877c9487 0x6c40e8816704a2 0x7463bd87210a5e)) (q (w 0x8cc11e84f70ef9 0x11340e88209110e 0x1de41a283610816 0x540c687211252) (w 0x1cd435f88190312 0x230409880e50186 0x4940338a4301d2 0x102c49441d18732))) (q (q (w 0x23040e883351242 0x4940338a4301d2 0x2cc38a41d18732 0x4940e887730b6f) (w 0x4c2092c399085a 0x1fb41cc80b3120e 0xb940a0830683a3 0x8440db853e9033)) (q (w 0x17242a683030596 0x234c310823b046a 0x6de0bb852f08e6 0x8cc11e8295118d) (w 0x16ce2d981f88477 0x221e25c8a2d0965 0x190c240889511bd 0x110422784e708fa)))))) (q (q (q (q (q (w 0x6c40dc89330972 0x10bc09287090a5e 0x8641174643918a 0x282403486430b66) (w 0x102c1e888c50476 0x3c34283ef0786 0x4a43998055001a 0x7441cc80c301d2)) (q (w 0x4943848765007e 0x4b41cc4129885e 0x11fa094c00b0252 0x18c09441d18666) (w 0x109435f41298732 0x1dec0dc88bd05ca 0x864209840f06c2 0xce40db89088477))) (q (q (w 0x9ac1f784410642 0x231c47688c507a2 0x4c41cc41b785ca 0x28fc1cc41298252) (w 0xe8c19d839e8b67 0x16ce2d981288677 0x16ca321c32d063d 0x4a61cc81290166)) (q (w 0x8ba2d9c3610971 0xa4c11982971162 0x5cc45a48b1852a 0xe6409187149183) (w 0x12ec25b48c58252 0x23b60d8891e91a7 0x28d2483c5870a75 0x18fc27249098616)))) (q (q (q (w 0x28b642b81f6923f 0x4ca51ac23d04fd 0x22be4628399115e 0x117422f8a270f15) (w 0x290e19983ec918b 0x22d618884551169 0x9fa19ec33d07d9 0x22c2522c5bf0b4a)) (q (w 0x1f32458c129026a 0x6e411782e50436 0x4a409a852f1266 0x113c4438125126a) (w 0x22c40c7891707a2 0x494465842f0e66 0x30c45889170816 0x10bc35e80e90e66))) (q (q (w 0x22bc465813301ca 0x6dc11748b18732 0x24d409481351216 0x1bcc3aa8769024a) (w 0x1ccc06180e50d7a 0xe6409980e9085e 0x22bc45888c71196 0xfb20dbc3990166)) (q (w 0x4a41cc8127001e 0x3c23f4127836e 0xcb41f641b7801a 0x123619e848c915f) (w 0x49609381250e15 0x26a458c25b0fcd 0x14b408983db04ea 0x109425d80330476))))) (q (q (q (q (w 0x12a403680e50292 0xb9431285590d7e 0x22f42c9859905be 0xd843bd81b903f2) (w 0xce09a852f068a 0x26e07284250821 0x22543bd88d309a5 0x22f42e281b10372)) (q (w 0x26c35f82e51032 0xe6439a822f0066 0x1fb447c8129026a 0xed4092821d024e) (w 0x7e447682808067 0xc242df87d70b4a 0x8bc058872110b2 0x49410e8129026a))) (q (q (w 0xe640748133013e 0x11fa11dc1270fda 0x8ec01942758026 0x49c47c839900c6) (w 0x12ec1d284d28067 0x23e446c833a8477 0x1a1c0a686a48b27 0x49c09483990066)) (q (w 0x3a451f81328067 0x1fb41cc8033007e 0x86c11748c7824e 0x12dc11d839a9197) (w 0x6c40dc877b11b2 0x17142d888950596 0x1afc17283070b7e 0x4d429780c301ca)))) (q (q (q (w 0x231c39a87ed11f2 0xe6409481251196 0x1fb211dc22f024e 0x1a921cdc1270b26) (w 0x164e17286bf0292 0x23411a84bf1169 0x12a42558171004e 0x188c0fb82cb058e)) (q (w 0xc1c2df87d70b62 0xd1447987210b26 0x23e409a852f0676 0x6e411786f50fda) (w 0xfc11d839b0ef6 0x231c39a87770066 0xe6409481251196 0x2c41494033824e))) (q (q (w 0x49e1ec83d4824b 0x21e2094c16f03ed 0x1ccc33f86d3075e 0x11c0278676845f) (w 0x1b6402186848477 0xebc26a423b8476 0xb2e0278892858f 0xe6636a813d0d01)) (q (w 0x1ccc36c80c90d79 0x164e1d583928737 0x173a311c21b0e89 0x13c36a47ed9206) (w 0x281c3d148798e8a 0x12e425a83450976 0x14fc2c648b58756 0x1e4c0b648c7837e))))))))) (q (q (q (q (q (q (q (q (w 0x234e39d816c9197 0x236605280610261 0x23b6104800d040d 0x1b840b648f9838a) (w 0x242e0e2816c9207 0xa52499c74d02d9 0x4ca49ac1890156 0xa1c1544a0780c2)) (q (w 0x5a143c1a104ca 0x112c23f4a3f866e 0x2926225847a948f 0x81a525c26d05ad) (w 0x14b2526c1a50342 0x5344c94a4f8a0a 0x294e3d8846e94a3 0xf4a52ac2f31425))) (q (q (w 0x9941294a5787b2 0x22fa52dc2d914b3 0x12d252ec20d038e 0x29860e38a5f898a) (w 0x23f60e288fd05b5 0x832525c2651495 0x5450c4a638312 0x29c16a829514cb)) (q (w 0x111e30b844694cf 0x23ba1c8c34d0721 0x541f64a6980c2 0xa5416a820c94d7) (w 0x281e0598a0694db 0x281a537c1890529 0xeac21f4a7181c6 0x29d6221872894e7)))) (q (q (q (w 0x11ea53bc2f105ad 0x72c4f04a798902 0x29ee0e584b893c3 0x295a4c4c45f1311) (w 0x6341054a7d8812 0x265a540c1b714ff 0x15c1024a838302 0xc0a542c2290302)) (q (w 0x2c04e4a87948a 0xef418a83be813b 0xeee18c83ba877b 0x86c1dfc48309a1) (w 0x263e17a898e9513 0x2a2e37385110db9 0x19ea546c5d70a75 0xd3436e467b8a32))) (q (q (w 0x2a461a68402951f 0x129a549c0e7081d 0xce436d4a958372 0x9340c681cc952f) (w 0xc542474a9989e6 0x59c2808a989537 0x2a6654b844b08fe 0x7dc3eb863311d5)) (q (w 0x6dc03d8677043a 0x1b3c247833f0682 0x240c0f281e9038e 0x5bc24081b11532) (w 0x1f3c225847f0346 0x2fc34b41e9952e 0x994134847f0022 0x240c1a0850109e6))))) (q (q (q (q (w 0x11fc0d184c5091e 0x7a425a8a970f9e 0xd841cf41e98896 0x110c3f585308d9f) (w 0xcfc24747cf8a1e 0x95612a828e8fd7 0x302475c0af0db5 0x1b9a54bc01d015a)) (q (w 0x68c1054a9983d2 0xd9c3d34a9d8352 0x2c0964a9f862a 0x51c33b4aa1825e) (w 0x13c38f4aa3827e 0x17540248540954b 0xb940a287d8954f 0xe6655183988fb3))) (q (q (w 0x1fca0cbc1970031 0x29452847f3886a 0x29be05b8a6e94a3 0x250a4a0c4331281) (w 0x10d440a4943886e 0x2a8e218866e902b 0xf2254ac5171529 0x55c46343c9861e)) (q (w 0x251628a8944918f 0x230232cc4370cb1 0x144c15e48c182aa 0x25ce2138972857b) (w 0x29ca2c9c42f0b25 0x10cc4a24a73885e 0x2aa61728664928b 0x14a555c1eb098d)))) (q (q (q (w 0x26fa2aac5390aaa 0x6245044aad8016 0x2ac60f087e6955f 0xcea559c44308dd) (w 0x11844cd433b86c2 0x2ade0c4820a956b 0x2ae623d8331091d 0x12d255dc0a70259)) (q (w 0x16040bc4abd839a 0x2b060c48124957f 0x1e5a29ac0650a69 0xd342024ac38906) (w 0x2b1e1a684aa958b 0xfa2564c1cb11d9 0x2bc1484acb87b6 0x23ae4758696959b))) (q (q (w 0x5b2567c45d02d9 0x15dc2dd4ad18492 0x2b4e07682da8b77 0x13c256ac4830a19) (w 0x3142a04ad787a2 0x39c2084ad9818e 0x2b76440844e95b7 0x12da56fc0570419)) (q (w 0x2b444bf4ae1868a 0x2b8e009829292ff 0xa424bec97d13fd 0x2b96008818515a2) (w 0x11f2573c9d90ba9 0xa4a574c44d0672 0x1342575c00d0016 0x2bc34b4aed8976)))))) (q (q (q (q (q (w 0x2bc657588fe95df 0x104a55fc573157d 0x62c1474af3868a 0xa4c0c38ad095eb) (w 0x2dc1494af78522 0x1b9c0f486e495f3 0x2bee11e828083d3 0x2bf65258a4d159d)) (q (w 0x11fc0d5801315ed 0xb6257fc18708f6 0x1e3c0b64b0185e2 0x2c163b5816c9607) (w 0x2c1e3b681770e3d 0x1b023dac7b508dd 0x47440a8b098192 0x2c3622187829617))) (q (q (w 0x25da584c0db1611 0x11c3b84925924a 0x144c287873e961f 0x1c640dc872a9623) (w 0x34406d86b09627 0x2c5e0bb86aa962b 0x5b258cc8731281 0x21041c94b1b8f16)) (q (w 0xd142544b1d83f2 0x2c8651685ce963f 0x1f6e539804f0fb5 0x286a32dc4370cb5) (w 0x2c8e0fd81f70052 0x2a22592c0ab0525 0x11ba31bc21b0c6e 0x24aa593c50d09b2)))) (q (q (q (w 0x1434413846f09f2 0x24ae3e285470ca2 0x23b425a820f15d9 0x72452f4aed8396) (w 0x2ca60e4880a94bf 0xc1a595c321002d 0x2b941494b2d8436 0x864021888495cb)) (q (w 0x2cc60d2822a965f 0x1f403c81a70455 0x69e14e867080fb 0x19c64b084ad1015) (w 0x1d92491c1671245 0x60410549c39386 0x2cd654487469667 0x2cde05380670261))) (q (q (w 0x91c2d280890505 0x2a1e1818a870b7e 0x1a943b28b370db5 0xeac42c8135027e) (w 0x172426a8303060e 0x2cde29885cf112a 0x135426c83b10fed 0x17143e288950a1a)) (q (w 0x1cd23fbc3030b86 0x18540e5844913fa 0xec425d85d3096a 0x171444a84d509a2) (w 0x11043ba87570b7e 0x236436d4b398ef6 0xc1c59dc135027e 0x120c01986a51672))))) (q (q (q (q (w 0xec40f084c0967b 0x14c444a84d509a2 0x2cfe01987750eae 0x135426883b11561) (w 0x2d060e5898e9563 0x289628982e31449 0xb5c262896d15a1 0x289439a81cb096a)) (q (w 0xc2415188590542 0x1dd43528b391676 0x1dec22086f50eee 0x2cf459f82df0066) (w 0x2cec3524b398906 0x2cf601987de9677 0x29443434b438b7e 0x2d1609f81470db6))) (q (q (w 0x2d261838b478d4a 0x38c5504b4b9686 0x120c59f8b4a969b 0x112428887729697) (w 0x1d94259861506c2 0xec41d584bb0ba6 0x1dd43ab84d51512 0x2254241877b0882)) (q (w 0x2d141838b4f8b8a 0x2d2c59c870b0d4a 0x2d3c5a38308968b 0x2ce65a58b390e16) (w 0x7244bfc96d12fd 0x25fa5a7c777096a 0x1cd45a8cb4f098a 0x216415086a5144a)))) (q (q (q (w 0x2d1459c82970546 0x1bd43bb87751696 0x269a512c77b0882 0x269e01985cf1676) (w 0x2ce61d8843b087d 0x225441d8b458baa 0xcc298866f1697 0x269c150830113b2)) (q (w 0x1c2c37a87750eae 0x150a180ca250436 0x1f142868b4504c6 0x19bc33588951076) (w 0xbfc17e80330a62 0x1bd43ba87570602 0x2894111821f0906 0x185459c85d28603))) (q (q (w 0x20ec28684d90892 0x17142e387c5112a 0x14bc24183050b86 0x185c2a182a105c2) (w 0x2b2439a85130892 0x88c38583011676 0x2894107821b043e 0x1dec37a87750eae)) (q (w 0x239c1d043018e8e 0x6c458f452f80b2 0x269e02f8209073e 0xc2412f82a31561) (w 0x1dd43ab8b3b166e 0x120c2e785c90dea 0xc22512c531112a 0xa5c5714b1f887a))))))) (q (q (q (q (q (q (w 0xfc39083a1163e 0x7dc0fc816f02ee 0xeac3b28a250e16 0x134426a8497074a) (w 0x211c44a87470906 0xcc2e785c90a62 0x276432444978602 0x98c59bc4fd0c93)) (q (w 0x2d4e182850d1673 0x225426784bd0ba5 0x269c3b24b558a62 0x2d541d284cb0756) (w 0x2cec5a982a102be 0x87c111870b0d0e 0x125c107821b044a 0x19ac31385c90f8a))) (q (q (w 0x1dd43ab85310b9e 0x120c18084430dea 0x1afa24bc7470066 0x4fc0a286db169a) (w 0x2d661848b57826a 0x2d6e14b8a2310b1 0x1526268854916b1 0x259c1d2852f0ec9)) (q (w 0x1f145a94b5d899e 0x2d7431e86350b92 0x1c2c3438b3b16bb 0x1524107821b044a) (w 0x145c249873516b6 0x1dd42418747092e 0xc04221877d0dea 0x125e5ab83048603)))) (q (q (q (w 0x2d7e16c80e907a5 0x21825b0c0290385 0x269a5b1c2270452 0x7ea4d3c765074a) (w 0x2c925b0c1f716c2 0x6344c54b25831e 0x2ae446782069317 0x2ae40b08afe919f)) (q (w 0x2742da4aff8316 0x29cc4d3843e96cb 0x2d9e0be81f6934f 0x2ae40d481ab16c9) (w 0x11045b4c8310316 0x21825b5c3010ef2 0x8d44c1854303a6 0x5bc0c188270466))) (q (q (w 0x1df4240848908f6 0x1d5c59e85130fee 0x1de422086f50eea 0xc0422286170e42) (w 0x216418485bf0b4a 0x13f25b6cb3b16d6 0x2ae4286816f146a 0xb842a181910912)) (q (w 0x16943e28b6d05c6 0x1dd418485bf0b86 0x2cec3bc84410dea 0x185c5b588590e42) (w 0xc04222860f0c8e 0x16940bd88268c1f 0xb8411a83050b7e 0x1614307822313b2))))) (q (q (q (q (w 0x1bd43ba84450c2e 0x1c8459d81f10602 0x111a307cb6b10b2 0xb840b789d9146a) (w 0x16fc1078305119e 0x19ac3ef81a70a8e 0x216430784910a2e 0x1dd459d8b6b0e42)) (q (w 0xc043bc84410dea 0x235a223c7350066 0x7dc0d884b9116a 0x11ec23c816f0642) (w 0x183e18087790882 0x150a45ac1d90f39 0xa741518b670366 0x183c24087f70542))) (q (q (w 0x1f5c3ef85190ee6 0xcc37a87750eae 0x111c385821b0e6a 0x111430b85850ef6) (w 0x16fc5a441b38602 0x111c385821b0366 0x18cc58f84d48367 0xae40fb87d70b7e)) (q (w 0x122455c8b3f02de 0xb842a181910546 0x111430b81b305c6 0x1de422086f50eea) (w 0x1c2c10d87350602 0xcdc3b241b3888e 0x120426a83ab119f 0x7dc0b7847f08f6)))) (q (q (q (w 0x1f7c2e7863310ae 0x86c0d985170372 0x110439a84470e16 0x6ce01983010ef2) (w 0x209c0b781b71001 0x16fc16b85a50466 0x216425a83090a4a 0x1ddc57f81cb0e42)) (q (w 0x2d5c18087790882 0x149428e8670888f 0x1df454384b50e42 0x7dc288815d0362) (w 0x183c0b7877316c2 0x1d5c3fb848108f6 0xac43bc84410eea 0x111430b85a30b1e))) (q (q (w 0x1c2c3ef87d70602 0xcc0d9877b088e 0x5bc0c88ab88b47 0x183e2c78b610a86) (w 0x5bc13188b708f5 0x19c62c78b610c1e 0x75c2a489c503ed 0x1f142d1867103c2)) (q (w 0x1bd43ba83090b86 0x2d5c15887790882 0x1c2c18084450c2e 0x1f5c0d9877b088e) (w 0x74c0558af68b47 0x216415086a50c1e 0x1dd43eb85a3052e 0x1de422086f50eee)))))) (q (q (q (q (q (w 0xc0422286170562 0x6cc3bd84470e16 0x207c1d885d283a7 0x2d5c3ba875703a6) (w 0xc0422286150366 0x86c564870a83a7 0x6cc3bd81d3041e 0x111e0c6847a83a7)) (q (w 0x124c2a485a38902 0x2bfc3908859034e 0xc043bc84410eee 0x74c0d98b570066) (w 0x5bc53c85488c1f 0x127c3be81f716b6 0x1f5c3ef850f0926 0xcc18087790882))) (q (q (w 0x183c38581d30366 0x12040c7847a893f 0x216415082a31562 0x16fc3198b59060e) (w 0x1bd43ba8757093e 0x2d5c18087790882 0x11042d1449f8366 0x124c5ae83010ef2)) (q (w 0x1bd43ba87df0a1e 0x83c0e98b570066 0x2bfc42c82250d0e 0x6cc24f821b0e16) (w 0x1ddc22083010ef2 0x183e2bf817a8927 0x98c26e853b104e 0x86c10f8b530a1a)))) (q (q (q (w 0x22c441344dd8446 0x269c254816f06da 0x137424084c908f6 0x173c29885af0c4e) (w 0xcc37a87750eae 0x88c10f81d316ae 0x6c432686030e42 0x124c2df849711da)) (q (w 0xc043bc8aff10b2 0x89434387770882 0x86c38581b3041e 0x168c5a94497893e) (w 0x16fc32684970a1e 0x1c2c57f88590926 0x2d5c0e9849f0436 0x1bd43bb87750366))) (q (q (w 0x6ce18087790882 0x203417182e10f79 0x2ae20e9c21b060e 0x11fa180c47b153a) (w 0x13c36d449395c6 0x2ae40d58492892f 0x6cc3a3449388f6 0xb941bb841c8367)) (q (w 0x172441d830714e6 0xeac26a863d0c76 0x14643b983610eca 0x12d425981cb0e6a) (w 0x120c3ba87570976 0x2ac352449f9676 0xa5c0b7829309bb 0x17243d8830908de))))) (q (q (q (q (w 0x127c268863d0c66 0x289459d84830366 0x168e5b487790066 0x25845ac84f90f8d) (w 0x143c39a877d16b6 0x28942d1877b0a2e 0x2da43bc84830066 0x267426a45a38e8e)) (q (w 0xd843b283ab0f46 0x127c28c87790ee6 0x72c1a28735034e 0xcc25d84b50966) (w 0x171444a85bf10de 0x127e3bd8b3b0612 0x8cc288864b0ef9 0x1b3c13f831f0ee6))) (q (q (w 0x256402f816f0652 0x1d94343847b08f2 0xe941d583b50ef2 0x134426984810906) (w 0x1ddc3bd849f034e 0x22542df85a50066 0xca659d83090b8a 0x1d943438b630a5d)) (q (w 0x127e1d283ab076a 0x120424184470ef1 0x1df41a3849f09aa 0x69c28b850f0e6a) (w 0xc242e288950652 0x1c8442c80331676 0x1a92194c7470b46 0x1de2223c297169e)))) (q (q (q (w 0x1e8c24984d508d6 0x7dc3b2816f0756 0x12cc0d8834506c2 0x11ae43787d7096a) (w 0x92c249818710c1 0x147459a84f30ef2 0x1df423584bb098a 0x127e28c85130ee6)) (q (w 0x1df44b087f5127d 0x11ac3b985110a5f 0x11ae385849f0e6a 0x1dcc0fd803f0d9d) (w 0x124c3b2851102de 0x1de41d283ab0efa 0x147459a84d312c2 0x127c39a846b0976))) (q (q (w 0x2d1c18385c5112a 0x1de22d1c7d70e16 0x5840b781771572 0x12d40d881cd03ee) (w 0x26343bc463b8e16 0x12ec59a84d10ce3 0x1c84385863b0f7b 0x25644b786868feb)) (q (w 0x1d9435283a5076a 0xc8424087a309aa 0x11fc23d81a9035a 0x5dc01f87791572) (w 0xd140fb81f902de 0x12d425981b10392 0x1ef43fbc86f0fae 0xc0c2e288950fea)))))))) (q (q (q (q (q (q (q (w 0x1d1c2d1872110b2 0xca438587df0fae 0x46c36d45a38066 0x1a9404f80a70f7b) (w 0x172440682970526 0x127c0fb863d02de 0x159c01982bb0572 0x2d6224fcb470fae)) (q (w 0x11ac31e85c9088e 0x11ae0c78492888f 0x1a92249cb350ef2 0x17245ac829712fe) (w 0x12ec26284930c7a 0x1ddc24f8735088e 0xcc418f44478e16 0x5bc0bb83cf0ef2))) (q (q (w 0x1dcc3be882709e2 0x144c15a84c30a3a 0x1ddc39a863b0a32 0x18dc33844938e16) (w 0x22543fb84bb0a92 0x124c5ab8b590b8a 0x168c223872110b2 0x1d1c3eb85a50fbe)) (q (w 0x111e01983290e16 0x1d5c39a81d30ba9 0x2d4438586f50eea 0xc241d882970d4a) (w 0x16fc3bb8b47103e 0x21645a3880c8927 0x1d1c22385bf0926 0x111e3bd83290e16)))) (q (q (q (w 0x46c0b7809f1259 0x30c0d886db03ee 0x148416c82d716be 0x258449f824f079e) (w 0x145439a877d0ee6 0x159c01985170a1e 0x15fc5b344938fae 0x124c3ef449f8a76)) (q (w 0x124e019870b168e 0x1a1c4af83cf063d 0x13e41da876509e2 0xc8428684d50f46) (w 0x11ec198847f0902 0x7dc0fc816f007e 0x1df43bb84990936 0xf3e28a87730a1e))) (q (q (w 0x1c2c1e7898d0a91 0x171444a85c30f8a 0xf3e28b873516b2 0x1de4241817708dd) (w 0x21643ef83cf0a3b 0x21bc3d884930e42 0x1c2c3a381b30fae 0xf3e22380330652)) (q (w 0x1d5c223c50b1561 0xa8418386f50eea 0x16fc5a3880d0546 0xca438583cf0c66) (w 0x19440043298e8e 0x2204258839e879f 0xe941da868700be 0xeac49d87648927))))) (q (q (q (q (w 0xb8c55f4549874a 0xc2418382a10546 0x152426a863d0b92 0x120c4b4846f0642) (w 0x1dcc3be844b0ef2 0x1bd43ba85190a26 0x168e3858b3b0366 0x13140d48ad105ad)) (q (w 0xc84433887f0a4a 0xeac2c98395068a 0xf3c103803f0eca 0xcc3bb818b1102) (w 0x2bf44ff43cf8396 0x202c23782f302de 0xf3c3bc844f0906 0x1f7c2d187350396))) (q (q (w 0x21bc0d982770066 0xf3e385877b0f62 0xed41d0805f0d0d 0x17c36745a3874a) (w 0xed43b286870c6f 0x1de231dc3a50756 0x18ec22584d50906 0x146428987730efa)) (q (w 0xd141b089c28ce3 0x12ec3f888670bae 0x1afc269843f0836 0x11943b98b410c76) (w 0x1d5c3be844f0a22 0x19c439a80330eea 0x1afe1d589088ce3 0x120c4b484d50762)))) (q (q (q (w 0x20ec338844b0ef2 0xc242e285c7112a 0xcc42c87df1676 0x6cc3ba870b079e) (w 0x1ec443783290e8e 0x16436743cf8ef6 0xeac1da87650d0e 0x112c28e4671874a)) (q (w 0x18b445a8b668a3b 0xddc2ea85d30b0a 0x1354269843f0912 0x17142e388951076) (w 0xc2414b8b248feb 0x1dcc33886a50fea 0x1df4227851108ca 0xcc3bd87750eae))) (q (q (w 0x125a3fac277168e 0x7e41498323014e 0x74c15c82970bba 0x18f42e483070612) (w 0x1dcc2a486a509aa 0x2d1c37a87750a32 0x137449641d38642 0x5bc0e98735092f)) (q (w 0x1de4241896908de 0x1f5c0d987f50896 0xcc3ef877b0f62 0x11f43ea88ce83a7) (w 0x7640fb816f064a 0x1fc431685d70f3a 0x10fc24083770ba6 0x1dd43ab84d509a6)))))) (q (q (q (q (q (w 0x2d5c232886f0fae 0x171c44a883b0ce2 0x1cd43b98b590b8a 0x1df422785130a22) (w 0x216428e80330ef6 0xcc3ef81d30e42 0xca43a381b3079e 0x1d920e9c77b0f62)) (q (w 0x288a1e7c3ab0926 0x62c24b4493852e 0x125e194844d08a2 0x126c244883f16cd) (w 0x225426984d5097a 0x124c5ac44898b8a 0x11943ba87570912 0x145c39a8277089a))) (q (q (w 0xe82244c49108a2 0x5bc23b81fb007e 0x30c07487bc8927 0x124c496809f0c26) (w 0x12241d283ab0eca 0x159c12784970e16 0x124422684510fae 0x2d5c28a87730652)) (q (w 0xcc3ef85170e6a 0x1132244c74703a6 0x1d940c684938fc6 0x12043f885d713be) (w 0x134c26a84bd0932 0x113423287750eae 0x11d424944978922 0xeac3b285a308ee)))) (q (q (q (w 0xcc248844d092e 0x11f44ef88ce88ef 0x7dc3f8816f0bae 0x12f424c849b0902) (w 0x1dd43ab84d309aa 0xcc248844d08ca 0x1a1a23bc4770e16 0xeac1da87650cce)) (q (w 0x171444a8477074a 0x2d5c24488590612 0xcc3ef85170e6a 0x113443787d70e8e) (w 0x74e19481d30922 0xc2412f82a3088d 0x1dd43ab8b47060e 0x1d1c31985bf0dea))) (q (q (w 0x5e423741d383a6 0x183c29d43298906 0xc1451a844785c2 0x144c2e785c90b5e) (w 0x12261bb84c088ef 0x1d1c10d8a810e15 0x29ca249c1d3041e 0x17c3b289670912)) (q (w 0x1fa4237816f0416 0x27f429886030c66 0x6cc3ba87570a26 0x894343821f041e) (w 0x86c3858b3b0066 0x125e241874703a6 0x11bc24dc16f132d 0x83c0d985310fd2))))) (q (q (q (q (w 0x86c38582250d0e 0x1306241874703a6 0x20ec19485851689 0x17142e387b1112a) (w 0x15fc194451d8b7e 0xb84326853b0f62 0x87c28e830516a6 0x147624182230436)) (q (w 0x1ec441d86331689 0x14ec2bf83290c3e 0x87c28e82a113b2 0x10fa28ec2230436) (w 0x225441d84cf0912 0x1dd43ab85c50b8e 0x27645a545498906 0x2d4c17086530caa))) (q (q (w 0xa742a48585860a 0x14643b9863b0a3a 0x1de424184970982 0x1bd43ba87570926) (w 0xcc3bd821f0366 0x74c10d870b1676 0xdb42c945a38e8e 0xfc02f87650baa)) (q (w 0xf3c4ec820b0a96 0xc1439082e10316 0x1bd43ba875708ee 0x1a1c111821f041e) (w 0x86c3858b3b044a 0x1724232874703a6 0x144c29885ed0b9e 0x21621e7c44b0efa)))) (q (q (q (w 0x83c1e7829716ca 0x1d1c0e9821b0e16 0x18ec28c8772879f 0x87c2df85490fbe) (w 0x74c10d870b1676 0x168c1e787790e8e 0xc8a23bc77b0066 0x11dc2c245498756)) (q (w 0x2cec37a87750eae 0x1d1c0e9821b0e16 0xf3c3bc84970906 0x11de3bd80330b46) (w 0x16164ec83b10ba9 0x125c23b829d0a39 0x1d5c2d183cf0ef2 0x1dec0d986f50eea))) (q (q (w 0x86c3858b3b0066 0x1cd21e7c74703a6 0x1c2c10783cf1592 0x1dec3a381d30436) (w 0x176c2a48b54879f 0x1fa44b483290b06 0x1d5c28b80330a62 0xf3c11181b30eea)) (q (w 0x2da43bc848304ee 0x1d1c0e9821b0e16 0x11de01984c08653 0x1df41a38a8310c1) (w 0x23b40e284770a1e 0x2da43bc83290e6a 0x1a1c10d870b041e 0xf3c3a381d3044a))))))) (q (q (q (q (q (q (w 0x17541d88b548653 0x152a23bc9d902be 0x13ec23b44978832 0x17243e28b530a1a) (w 0x1dd43ab85cf0cd6 0xf3c111821f0dea 0x1de4241832910b2 0x1c2c59d80330926)) (q (w 0x11de3a381d30436 0x1ec42e4864d16a5 0x265c0b7846f0c42 0x120c59d84770a1e) (w 0xca442c84930ef2 0x83c0d986f50eea 0x894343821b0e16 0x6ce1e7874703a6))) (q (q (w 0x1134194c18d132d 0x86c385820f0366 0x1d1c0e982250d0e 0x129a0d9c3cf0922) (w 0xd142c941d38c4e 0x11de03288be879f 0x2ada249c065156d 0x16bc13f44c195d6)) (q (w 0x152603088f28a3b 0x173a2d1c0d70a65 0x4fc4d5459f8b3e 0xd7425b45db8862) (w 0x183e1af84b68bbb 0xf4a316c225058d 0x82a1e9c4f70c96 0x180c539463b807e)))) (q (q (q (w 0x34c2d1464b8ace 0x194e1e484008b47 0x14ea32ac4190cf5 0xcc33446678afe) (w 0x1a1e01985ce8ce3 0x25aa37ac5131201 0x2d0c182470b8066 0x1ef6174853a8eeb)) (q (w 0x125a3fac5130ef9 0x5c413f44978a32 0x28429947f7853e 0x2166224846e907f) (w 0xf1a3f6c1b90fd9 0x13ec27148b18bee 0x185630a815f088a 0x7e245ac0490a7d))) (q (q (w 0x7bc25b48b7901e 0xa8c40148cf83ca 0x23ce0d5898691af 0xe72480c4fd0a19) (w 0x22d4108495f868a 0x25be14e86b48423 0x23722d0c5a1048d 0x1584070497f8432)) (q (w 0x203c0fe40e18a72 0xe9403d4539823e 0x203e032820a8ac3 0x4aa00cc01900e1) (w 0xfc0b781f30416 0x2342d04071841e 0x19453f45a182b2 0x8861108308930f))))) (q (q (q (q (w 0x96c177c5bb05dd 0x265e14c853a8b77 0x224a4cec1cb15bd 0x269e36a812b10f2) (w 0x1a124e1c0650419 0x224a4e2c3b50756 0x2a943684a25808a 0x29fe14e869a94f3)) (q (w 0x47a543c29d0d3d 0x86c3324aa5809e 0x177626185dc9563 0x2ade28885150f31) (w 0x26064c08a2b0965 0x2a9a42ac17710a9 0x100c51e83c506d6 0x173c43987fb0802))) (q (q (w 0x32c20c86690a96 0x294c3014a2b8a22 0x1dbc287877094a7 0x2afe0e782d6954f) (w 0x2b7e3b385150edd 0x15b257bc29d0cf9 0x12bc4ed46638cc6 0x25ee10d897a93b7)) (q (w 0x2bfe3a280470d01 0x259a58fc50f0f1d 0x21e2304ca730c12 0x16245394b358436) (w 0x20f440645898756 0x14cc314483d94e6 0x75c0ca82ee8c53 0x1dfc20e4b3b84be)))) (q (q (q (w 0x2d0620d85d4967f 0x1d825a1c2eb0609 0x2d161878759128a 0xc142ea82eb0a85) (w 0x1d9c06886bc968f 0x9560c382549693 0xc240b782970525 0xa744d54b4b83f6)) (q (w 0xdac20149ab8da2 0x105c334854b10e6 0x1e142878786969f 0x63c51f4ab7956e) (w 0x28fe00d80ab00b2 0x28b2088c0370221 0x36c38c4a2d8436 0x44617c811096a3))) (q (q (w 0x2d4e04a82f7021d 0x2ca242cc5cb10b1 0x98c1774b2985e6 0x28e2af80a296ab) (w 0x69a2afc59703f9 0x8f44b545978436 0x8cc04f897496af 0x2d6e28786e696b3)) (q (w 0x2d760a281470ce9 0x209a5afc18f0899 0xa429f48a99152 0x2d9e14e871e96c7) (w 0x234a5b5c29d142d 0x1af217bc2f905ee 0x5145544b6d828a 0x1bdc3ac87e69553)))))) (q (q (q (q (q (w 0x37c29f4b6f8efe 0x28544b34b7181ba 0x20cc35c4a158642 0x2dce09c86b89067) (w 0x25025bac4190d71 0xd4c20249418832 0x1cba1a9c51501b2 0x7940b64b778a26)) (q (w 0x1cfc4a086b696f3 0x2dee0bb8ab29283 0x2c443a085170f31 0x1df4287877a96fb) (w 0x2e0656a879496ff 0x28f25c1cad50e79 0x1b4a5c2c4190b52 0x1e0a5c3c6e50a2e))) (q (q (w 0x2e2e3ca8b898a2a 0x2e3638c85170e55 0x2e3e399804f0da5 0x1b9a5abc51316ad) (w 0x4e44a84b918a26 0x1b4c28c86dc9727 0x6c425d8808972b 0x2e5e07682d89013)) (q (w 0x2e6628885190e81 0x1e1a5cdc13f0d3d 0x2e665cc87370a26 0x1a725cec13f0d2d) (w 0x1aba5cfc6a70a32 0x1c625d0c6a70a22 0x1a525d1c7230a32 0x1b925d2c6970272)))) (q (q (q (w 0x14545484b5b96b6 0x2e9e3c0816c9523 0x10fc35183ad0ce5 0x1a36346816c9753) (w 0x1a8a5d5c4830e9d 0x1a5a5d6c43f0756 0x1a225d7c673027a 0x7ea5d8c767008e)) (q (w 0x2ece3448bb1043a 0xe6a5dac00b1259 0x2ede08f811b009e 0x2ae23f5c7eb0741) (w 0x58c12a4bb98022 0x1ccc28c876684ab 0x2b2e56585049777 0x237a5dec0cb0e6d))) (q (q (w 0x253c36048df8906 0x1fd439a494f92a2 0x61c0d4847a8feb 0x20b641681f8977f) (w 0x2f061d283a11389 0x264a5e1c18f0249 0x2d409849938162 0x2c3c3494bc580aa)) (q (w 0x2f1e0f8879e961f 0xe4217bc2f505ed 0x10b432a43918866 0x2e4e2188b928cab) (w 0x1fb21a9c43506a5 0x116424444358a2e 0x1fb63ac8b3e8913 0x27d2597c13b165d))))) (q (w 0x10bc3ed44318862 0x1f6e0ac88b2885f 0x2e12165c4370595 0x10b45154437885a) (w 0x22ce22584f0885b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(12,673519173427036681638676406284),(15,134706483552362),(25,95),(52,12215115830),(56,51680335159311),(62,62870562861605474578579596),(72,111838108862849960249147482),(77,120410080534685),(78,11812593815),(81,215507903111186),(112,222849156487367541195838472202),(136,8117346603139205382289),(146,101167352037535),(147,133055739773139),(148,1360178899908419626),(149,11677712430),(175,14905419600110310195234),(188,1324087980348211239),(189,1324114368627277863),(190,1324114369164148775),(203,17717059593),(204,3166841946425881851614106844371096164492353562),(211,4501428928087922704416),(217,214),(218,264949393987766175309473579026),(219,15503999119),(223,10994520702001000833034),(224,2150183021712667094620374800023562),(225,10994736881380184383498),(232,1040455773166624934),(233,15680281961188467425322),(238,1445681871819456526),(244,1040418382992457758),(264,16616688747293212372292601788047179791),(266,1058459725644292241),(272,11806208971938969419793),(278,11879694480),(279,510087517066008437640422227994),(284,127008023134409),(285,927828394320977935),(289,14757656497436332810258),(290,282280554095039643588122443794),(291,11289920815357093109778),(298,8929264565456276480169),(304,1058448728716075162),(307,102816485294234),(309,8966135553749580988598),(313,134702725243050),(314,127008760971415),(323,12416606375),(341,12416630936),(342,11806208971939372072977),(350,7505387856700126030729720984199195),(355,1657381842778980369),(357,4501361364196363853846),(358,4501428924789052227610),(375,247606446115881701997610811420),(379,103915124400186),(384,1040455770481934478),(393,216060746367042),(401,21878128711),(402,21878325319),(404,127005405601937),(408,127008761258150),(413,8670996655768945770638),(414,128107534688406),(417,7674750867052342616200),(419,133605830910133),(423,3689758685743743778834),(425,12765628834200420605963),(426,12175256455500821782538),(427,12175328513094859710474),(428,12175328519691929477130),(451,8154384215269987958920),(456,12322906976431257542726),(460,10604380193),(461,7600896314770914394139),(475,1026941125658214554),(477,959381633421082768),(478,14027440272),(479,202317388111920),(483,185823505571858),(484,513465338672283666),(487,183632065585166),(489,1094498968896454834),(505,133605831139541),(506,118210789040281),(511,1094495120404373705),(526,3689767698990379843612),(528,129207314784410),(534,2332724719933296752947333439938589),(535,3394556719773790756886),(536,3394561215127013769238),(538,3948026603128125538351),(539,3357667726979594690574),(541,111225086578215253940240450),(546,194620672491619),(547,16949685348168685949337484048030031906),(548,194621209395299),(550,15705358563),(551,16242229475),(552,16242262243),(565,15503999159),(568,3837283081693209870350),(571,1053956124741853350),(580,490950639741321260),(582,128108541436054),(583,15638003880),(585,113811735838895),(587,3468397757407911215133),(589,96768768483367),(591,411078048925814595148352666896638757109794),(608,101167352119471),(611,130307833036972),(622,14362796183),(624,4501528034770401607762),(638,204517015437364),(642,134706416484532),(653,14352120894779474788410),(654,1950089428668399654),(661,8966113030801762697370),(663,8338910223695779127410),(664,28455157854),(665,1751936541212688394),(666,114363102257303),(667,1769950939722170378),(668,232746933813729620145547165710),(669,14315123789751604543522),(670,2312442300355490579888528234397714),(671,1823994135250616330),(672,1842008533760098314),(673,15089887040847405711394),(674,1026937277300465809),(675,3449143),(676,100617059295386),(677,549490837760376864),(678,3547451),(679,6146033153281816124180449334648846),(680,3350793),(682,193138595101796551330933891082),(683,3481873),(684,3514641),(685,3547409),(686,3350805),(687,4501428918191445557262),(688,6493907013966452818001),(689,3416349),(690,3514653),(691,3383583),(695,3514655),(696,3468397745861227175958),(697,14499591230488700059682),(698,14647165183078376472610),(699,14794739135668052885538),(700,14610375311811408511034),(701,15053097169580437749818),(702,133606032556210),(703,3186983),(706,30226134160178983339434018),(707,3186987),(708,468424944083402784),(711,3350827),(712,2629947),(713,183623744045070),(715,4501428928087922696224),(717,113813011087535),(718,3186995),(719,4501428925339412021274),(720,34456821090472030252523530),(721,14351864159359312584731),(722,3383607),(724,1292584776276508704),(727,3547447),(728,3383611),(729,1058470171944542378),(730,1040432681274695830),(731,14430101663),(732,13208332681418425950255),(733,247606446115877198397983440924),(734,16443400371),(740,3547457),(741,3187043),(742,3689691124599756046346),(743,28992028766),(744,14429634631),(745,222657816133698),(746,224307083575362),(747,3187015),(749,549474892694093855),(750,129206509478058),(751,3187019),(752,3219787),(753,12212194965348715659298),(755,3023183),(758,3481935),(759,3514703),(761,16309248215),(763,3318099),(764,2842911),(766,3514715),(767,127008023134361),(768,116560246276245),(772,486445940535320608),(773,3252579),(775,1062978719374221482),(776,11806208973589243494429),(777,1053945129088696474),(778,549957784213780339210772401837230210220066),(780,15680281961188467228714),(781,2941263),(782,202317052379184),(785,113254932553775),(786,3416427),(787,3481963),(788,1643850150155796490),(789,1044962121573015718),(790,1657381842779119633),(792,21542944862),(795,8670956117324985655441),(796,176478864670768),(797,96768768655375),(799,3416435),(800,3449203),(801,8523422700980582056135),(804,13761721474687680520226),(805,157786093248544),(807,114363102445719),(808,3449191),(809,57491585553949812577840712384143114258),(810,1558295504352665629),(812,2914918847612801204241),(813,23879015370781403396653070),(814,1589806406348177440),(815,846779546229530781),(816,23287775326),(817,157787166998576),(818,4501428928088258248736),(819,10884029392041627942946),(820,27918286942),(821,28186722398),(822,3984857043629607616544),(823,28723593310),(824,3407994),(829,104575551798932480008347677),(835,3539066),(838,810742502202146832),(844,8966176092744169619654),(863,54981017829447),(871,1058466322915647630),(884,8375664079363223412878),(890,11585073225236054728730),(896,1094503917571096746),(897,109412288162616966606446603),(901,549472143847866394),(903,15089733922307694649371),(904,1693410638590050357),(905,117269494144196338226946082),(906,14430101654),(954,549474892694093856),(973,133605361377478),(974,1639370194860736556),(975,11678122033),(976,1504246261309063238),(977,183623744045126),(978,196819561537571),(979,113813011112078),(980,14430027929),(981,119859250684011),(982,113812742193227),(983,11142049619144025038865),(984,3383655),(985,2629919),(986,1364647868610920486),(987,15436284009),(988,8929061886975671803965),(989,1058459725644046478),(990,960671695881713977011655163933),(991,1950094376537817120),(992,1292568830941724704),(993,103366643826715),(994,3449209),(995,176479401738296),(996,6973711533054328791094),(997,3088753),(998,302077016844076552413734240282),(999,4243233078744483151910),(1000,14430027919),(1001,14430109903),(1002,55497419007054645705410146614490218562),(1003,3383599),(1004,28413151322177056440451101),(1005,247607957310063223078939590666),(1006,1058466873409683663),(1007,27716960350),(1008,113813011087511),(1009,127558852665510),(1010,16309330098),(1011,30225949692731098881392674),(1012,3481959),(1013,1049452525919731854),(1014,981835852097880092),(1015,114363102445735),(1016,213311967297602),(1017,12765561280205473407007),(1018,133055269781627),(1019,1396146124410445865),(1020,127008023134415),(1021,3547423),(1022,184175177629744),(1023,549495785696919600),(1024,1058448728514674830),(1025,269902968788123804504984715298),(1026,11142297321521979711530),(1027,101167352111254),(1028,8744526850458294542350),(1029,1094478076094898346),(1030,1441187618644942880),(1031,113811266068646),(1032,792347517355601883927392223264),(1033,108205613165563492789141574),(1034,10551947470165694996494),(1035,1040440377856114857),(1036,11806208973588706598929),(1037,11142315338119512449038),(1038,202315508686896),(1039,1855527031304224800),(1040,127558852591791),(1041,981898531575742554),(1042,968374535870169230),(1043,1396151622304153638),(1044,118211527385238),(1045,486445391182159942),(1046,232747236229669978938445873166),(1047,102816283074587),(1048,1044962122311065775),(1049,103908144267292),(1050,102816283861146),(1051,932341340871843994),(1052,7932820615056929751176),(1053,3514721),(1054,3394556729671006150688),(1055,117570471175457090184601610),(1056,2744623),(1057,129207314809039),(1058,120410416455834),(1059,3481903),(1060,1445681871819423758),(1061,19647110851799450076315670),(1062,1292563883072208918),(1063,2547999),(1064,1855518784363036704),(1065,1053942376617959478),(1066,36876037950893978760372238),(1067,3547439),(1068,117581244339748101895807014),(1069,1040432131183337622),(1070,125359158419656),(1071,932341891634380959),(1072,117659825176744),(1073,986391133402873998),(1074,1058448728581857446),(1075,1062978718233223343),(1076,932341340804694166),(1077,1094504467595583658),(1078,19647258394225192422604814),(1079,3383631),(1080,2892111),(1081,3416411),(1082,968388282987126926),(1083,2744607),(1084,927828388952268815),(1085,128657491705979),(1086,197367639392326),(1087,1044962120432017583),(1088,1040432130981970062),(1089,196819494158374),(1090,232752374496471756036974493710),(1091,1058470170803519662),(1092,8633787858466026315806),(1093,116560246309013),(1094,8412701704141745488026),(1095,16309330130),(1096,232747236229651964539936358414),(1097,4501428909944370020366),(1098,3481969),(1099,14295900304),(1100,118211460325521),(1101,968361341596418201),(1102,12416630957),(1103,1053962723422486682),(1104,7933032294136094572686),(1105,8486484158686758821927),(1106,3039543),(1107,103366643761203),(1108,93698687838114343968661542),(1109,118211393175694),(1110,102816753819802),(1111,127008023060630),(1112,222657145102354),(1113,1099011915513651410),(1114,122406174417886809864421391),(1115,1292559484488859662),(1116,11142315338119445266446),(1117,1855518784631472160),(1118,19647258394225192691040270),(1119,1053944579131490446),(1120,2089335797133173826439968242941962),(1121,4501428942933745877018),(1122,125908511481958),(1123,19949416053143706691321866),(1124,990912328639144095),(1125,1089970077414260850),(1126,66196326350660617758793871),(1127,129206173704365),(1128,113810192195734),(1129,837768498281513018),(1130,1058466322848465038),(1131,2211045120312310265058777574506530),(1132,96218006151321),(1133,19647110851799450076364832),(1134,1441187618577842208),(1135,202317052108817),(1136,1094498968359354550),(1137,8634058125027915120782),(1138,96218408665131),(1139,109413219557518),(1140,1058448728581857422),(1141,100615918379038),(1142,11812593834),(1143,118208238706830),(1144,86865244250142),(1145,1040455771153162409),(1146,111830139837875022511693879),(1147,1026941125658230984),(1148,102816149790893),(1149,19647258430258388293386262),(1150,842269349196808334),(1151,96218677321870),(1152,13873626945170107203636),(1153,810742502202261534),(1154,986391134678106271),(1155,11031603344631304355874),(1156,54980816502855),(1157,8412557569709665771688),(1158,856691383371008017142481829967),(1159,113810661957786),(1160,118211393167510),(1161,8080624275417260540046),(1162,1040449725315760270),(1163,14430126247),(1164,936862535503962271),(1165,113813010833550),(1166,99517681959056),(1167,15385134060407697850418),(1168,118211594543254),(1169,12416557208),(1170,1026942225505419464),(1171,1053968764360220736),(1172,932356186829086879),(1173,1042418959159218454018518343718),(1174,1094477526070509718),(1175,100617260679225),(1176,1094477526070542490),(1177,98967590600768),(1178,100617260753049),(1179,7018246085140817263062858146209818),(1180,133605361377430),(1181,1058466322915647686),(1182,6715398548333900587023),(1183,1094498968359362743),(1184,856725236208822013031818412063),(1185,10551893412126692425745),(1186,481935743771099215),(1187,127007620407462),(1188,8634067138824709456076),(1189,120960976576539),(1190,986391685037965471),(1191,708167594684214036332414230550),(1192,86441664356061815668711446),(1193,68916704768358342830153928),(1194,1094490172064940138),(1195,129207784661197),(1196,129207784562893),(1197,936862535235395729),(1198,716156463458951310),(1199,936862535235256395),(1200,1099011914909311159),(1201,113261912137782),(1202,102815746965565),(1203,202317388120143),(1204,196819494387782),(1205,4501428925339412086810),(1206,12282306713),(1207,819740898450939932),(1208,87421510402081),(1209,1094492921246490777),(1210,4501428923140120395798),(1211,1761490),(1212,8671010157771131052174),(1213,1657384041802375215),(1214,1094477526137757874),(1215,11806208971389616259089),(1216,8670996659617572446408),(1217,133605830860978),(1218,824256049930616982),(1219,127007485984943),(1220,15504023778),(1221,127008761307311),(1222,15503999081),(1223,120409073991837),(1224,4021867644609865728049),(1225,100616052662417),(1226,118208238706833),(1227,960671696029278924051612762146),(1228,232760535631337505000222089233),(1229,8707921672962785788108),(1230,1058448728514674833),(1231,1058449279075868826),(1232,127008023134358),(1233,4501428909944370053142),(1234,14430027799),(1235,510083890288450527755638145046),(1236,2941275),(1237,450657931371182126003940229150),(1238,1089990971021205705),(1239,1044962122311000233),(1240,990912328102273183),(1241,73450951463264434129682638),(1242,1094498968963571890),(1243,8670987648019868508330),(1244,120410079993883),(1245,14429634643),(1246,3837283091039662768160),(1247,118211594076303),(1248,1089998118048161993),(1249,113811198918822),(1250,13825605713),(1251,118211594150041),(1252,125359158263965),(1253,13651612998738408783922),(1254,2744641),(1255,235303206633563),(1256,13355992207350704087117),(1257,12322848430735546228806),(1258,134706416484531),(1259,14429085719),(1260,15089887047994768236578),(1261,130305953980587),(1262,118210788843673),(1263,100957333674376439123271754),(1264,8670987648019868377263),(1265,127008023134391),(1266,14429659207),(1267,15503909014),(1268,121508585685146),(1269,986391685037965469),(1270,133053592027315),(1271,1089973926376063130),(1272,14430052502),(1273,8634067138824441004186),(1275,93696289446160275668918294),(1276,1396214294534086678),(1277,14430052505),(1278,227056869425211),(1279,1094477526137757862),(1280,15503909023),(1281,111830139842387967987900435),(1282,549490837760368672),(1283,118209245339802),(1284,1089973376687325334),(1285,827008931872196562202688880719),(1286,15503909047),(1287,8929215044004330766538),(1288,1765467132109586471),(1289,8929070911221921120426),(1290,13577844094016214917191),(1291,819754099772031030),(1292,14430027943),(1293,2028404386888390116774549011972106),(1294,1094478076094898330),(1295,986391685037899935),(1296,9003105606939157643476),(1297,133603213639863),(1298,36875705841934012053110801),(1299,1044962122311327951),(1300,8929215044004330725581),(1302,1950094375933788198),(1303,1040428282691272873),(1304,1612345298024587305),(1305,1062970472500002995),(1306,11437499272096421175334),(1307,1067478470241165512),(1308,113810125045910),(1309,14430101585),(1310,10551947455322220896270),(1311,1040445325658235025),(1312,10671571086),(1313,127008023109782),(1314,1445686270402904102),(1315,1094503917571063974),(1316,1094503917638443174),(1317,102816753819818),(1318,101716571013289),(1319,8929287102147990094004),(1320,10671562897),(1321,1589827849979445286),(1322,8929066404873380405418),(1323,121510666354899),(1324,133053323591859),(1325,8929070911222122463386),(1326,837765749569536142),(1327,129207784399021),(1328,129207784300717),(1329,100617059385486),(1330,1761447),(1331,64986662710822636237316249),(1332,118209245347999),(1333,14429773974),(1334,56524034363536096271450254),(1335,118209782366383),(1336,968376735967207581),(1337,193520221151264),(1338,8486321992267675230262),(1339,102816485359786),(1340,7600878300365559554063),(1341,1058470170803527855),(1342,121510397894811),(1343,100065759207481),(1344,127008761053359),(1345,96768768680081),(1346,96218677321873),(1347,10201014327),(1348,1657384043412987951),(1349,1089990967195295774),(1350,12064621012759039246370),(1351,8043492043707663343646),(1352,104576031423286146071388186),(1353,990912328639144093),(1354,13355929156955920621615),(1355,968375086297120921),(1356,1058472916629209118),(1357,15638044840),(1358,128104850071694),(1359,1053962173465305230),(1360,10738720922),(1361,28723593247),(1362,86441664446142054620454934),(1363,1089999766509543502),(1364,4501428928088191139869),(1365,130307833036971),(1366,14430126223),(1367,1089973376687399062),(1368,4501428928088258240544),(1369,13208386729564038815782),(1370,8671001163217602461900),(1371,133056612221051),(1372,127008760987814),(1373,824246703410593945),(1374,8707921672960638042284),(1375,8633923006042299809964),(1376,101167352111263),(1377,133056342933609),(1378,856691383371008016592122011674),(1379,109412288162616967747461162),(1380,129205167063215),(1381,1103514964042612886),(1382,968375087236792473),(1383,124806650757288),(1384,8412557571359201657000),(1385,8043627195683057156252),(1386,206715971493944),(1387,1099011914909573335),(1388,15089733908563597959195),(1389,990912328102273181),(1390,8929246549407895470222),(1391,1053962173397557326),(1392,129758144053323),(1393,109413756493990),(1394,8412557571909225906326),(1395,30225949692738246243917858),(1396,1053969871388991654),(1397,12349530255),(1398,13577862108420026785896),(1399,968374535803035678),(1400,828762948495556777),(1401,120410617364555),(1402,1040432681274720431),(1403,819734301381173264),(1404,118209849516198),(1405,11437499272096421175318),(1406,8375664084311025746090),(1407,927820692370874383),(1408,102816485359770),(1409,1053941280395296874),(1410,927840490828922958),(1411,8486430115490425069607),(1412,981870484633411611),(1413,708167594684214036332414230542),(1414,8486484121854260568154),(1415,8929151952371149299727),(1416,128655343706227),(1417,8633913996085943459883),(1418,711654509138894875),(1419,1035911480870297639),(1420,126034464712438064106168349),(1421,1035926881885814886),(1422,232756908816962640674497576974),(1423,128658229387379),(1424,4501428918741536948262),(1425,411077715929231053555777641852316439298066),(1426,127005942538393),(1427,931039112941878489306492239910),(1428,1094503914618151085),(1429,747680011046158407),(1430,1441187618913378336),(1431,28412155089900787583860753),(1432,101716705263788),(1433,96768768680078),(1434,927828387945635855),(1435,35365286531772409492938786),(1436,35365286531772410096918562),(1437,247606446115904219445924741148),(1438,3383418),(1440,1837523629790216221),(1441,11806208971939774726173),(1442,1053962165746786371),(1443,435578046550375102291354219771550274682909),(1444,8043708243427744768027),(1445,6491118844266153468700924303376398),(1446,102815075917981),(1447,4501428942383050129434),(1448,6863008500583537827867),(1449,8117382631936224346265),(1450,289708194589033360018655952924),(1451,4243174508307478405146),(1452,6604614489008270409783),(1453,1089999763288317982),(1454,85771571175457),(1455,128658095661223),(1456,747805852612901954708832616486),(1457,14942159960921925107727),(1458,1040432681274704047),(1459,927841584031473721),(1460,127008761110703),(1461,6715425585332478287929),(1462,927827290380312609),(1463,8043185781888759726120),(1464,14942272563558670942235),(1465,85766202204191),(1466,85768148836416),(1467,102262836715584),(1468,1026919682966642856),(1469,108203104088588605979025455),(1470,133056611958907),(1471,133056612188283),(1472,13873005512194010202168),(1473,13872987473606244515896),(1475,1053944577990287390),(1476,1035947769317908582),(1477,1053968771272630374),(1478,1053944579600900150),(1479,7600896314764337471503),(1480,1089957979497127966),(1481,1288061931101593622),(1482,981886983952359454),(1483,8043627195683594027164),(1484,133055538217083),(1485,10200817695),(1486,86871619674145),(1487,119859250921595),(1488,133055537938555),(1489,981886985562972214),(1490,86871888822305),(1491,981883686357368922),(1492,106393072869272050215911456),(1493,15435898944),(1494,12987435652983955357728),(1495,86871620321313),(1496,8043708236831480209423),(1497,91281943089141334170525734),(1498,1094477526070509711),(1499,47524079486250547640262190856686264342),(1500,127008760987799),(1501,981897980947685454),(1502,8043618117555973234715),(1503,1040455771018895529),(1504,108861315989585),(1505,127005942538399),(1506,968374535937319057),(1507,9664077871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da219c4331521 0x4e421644378272 0x10b61d683928273 0x27ca1ddc3170775) (w 0x227c1ea83d90632 0x27d605a8a6a93e7 0x28ae34985110d11 0x1a4c548c5130cfd)) (q (w 0x2e16289869c967f 0x145c34e4bc98d5e 0x14643444bcb8d5a 0x5fc4324bcd8cfe) (w 0x2f3e0c58ab890cb 0x2692121c0030485 0x68c5dc4bd18642 0x68e51381d11486))) (q (q (w 0x1e0a11cc239063d 0x1b4a513c73d0a32 0x144c4654b919722 0xc844b448d391a6) (w 0x2e6c5ce86d49773 0x7dc59a81fc9737 0x257602d895c966b 0x14543a44bd3938a)) (q (w 0x22ee16f88ba97ab 0xc7a5ebcaab0a59 0x22f25ecc327108a 0xb645edc1b105be) (w 0x14443b34bdd85ba 0x2c7c3c94bdf8ee2 0x221e1b08886963f 0x1b525f0c3e90365)))) (q (q (q (w 0x19244804b7396e6 0x27c4d188ea8c93 0x24061e684f491d7 0x2f8e3a8850f0ea5) (w 0x2f9639785190e91 0x1d225f3c5130e65 0x4fc3584b7596ea 0x1b625b9cb73028a)) (q (w 0x103a5f4c745027e 0x4fc3714beb884a 0x2b143a24bed8e9e 0x57a562c7510e92) (w 0xa8c0ea811d16c6 0x176c2cf856f0542 0x2d8e172866f1552 0x2d3c4b5825915cd))) (q (q (w 0xb9455480d1060a 0xf22573c7df0b7e 0x26ec2004bef8116 0x268c04f866f0bfa) (w 0x2aee0a48aba9377 0x139a318c6310559 0x1b525f8c15902b6 0x8825f9c72f0ae2)) (q (w 0x143c35742218546 0x143c3ca4bf58d5a 0x51c3394bf78f2e 0x1ae40a1868097f3) (w 0x4fc3a64bfb96ba 0x62423b4bfd8dc2 0x8340d2890a88ef 0x3a44124bff8416))))) (q (q (q (q (w 0x6240308a091803 0x13fc4804c03816e 0xc641be8a0e9203 0x203410d8848980b) (w 0x95647982549093 0x2a823f3c4bf0fcd 0x2a44ae48f381d2 0x302605288d0980f)) (q (w 0x1e6a605c8950c59 0x18b439946438c86 0x83c4de462d8cfe 0x303e112867e981b) (w 0x1c6a608c0b31471 0x3c3e84c13950e 0x1b644a286e48fa3 0x36c2004c158dba))) (q (q (w 0x1f444124c178066 0x26ee06d89ba9833 0x1d2260dc13f0ea1 0x51c3a44c1d827e) (w 0x51c3484c1f8d12 0x307660e86dc9843 0x1b02611cc1b0dc9 0x19fa612c6dd026e)) (q (w 0x1cbc34e814714a2 0x2ad622e8ab4984f 0x4c2614c3c31289 0x5dc2af4c2b8fa2) (w 0x16a44a1455f8066 0x8e22d4c033075a 0x30b61e18239911e 0x3052617c1031855)))) (q (q (q (w 0x30bc60c4c31982e 0x24343724c2f816a 0x16e02d88ee921b 0x1b22477c3ab0ecd) (w 0x30ce01989450cf6 0x30d61f480b511c1 0xcc33488731865 0xfa404f894e9867)) (q (w 0x30cc21983c30dca 0x15bc3348873162a 0xcc158887b0cde 0x304c4ba871a929f) (w 0x3bc60c4c378066 0x30e64a286ac9833 0x30e24c4c45d1311 0x272261cc6a7082a))) (q (q (w 0x10544a2878f065e 0x1af40a28ae69877 0x1d5437987670e8a 0xcc158887b0ed2) (w 0xac443d8a04987b 0x1e8a61fc033187a 0x17bc1e183e50642 0xcc1a6866f1866)) (q (w 0xf0c4e386ac9883 0x1b02619cc331882 0x30cc620c749028a 0xac443d8c3d187e) (w 0x1d9c32a86bc9867 0x30ce20a8c32987b 0x272419689dd0d45 0x27743564c3f8ed6)))))) (q (q (q (q (q (w 0x25143c789c9065a 0x109c11c83c3082a 0x1a9a61fcc3f0852 0x1e044e4832d13ba) (w 0x277261fcc33187e 0x27243518c43865e 0x30ec1f64c458ed6 0x30cc6228c390152)) (q (w 0x30fc2268c350786 0x310c4e44c358562 0x30cc61a87810d4e 0x253e5b9894e9867) (w 0x1d1435e8be915cd 0xcc3b487550de6 0x253e158887b129e 0x2dcc4a78a050ecd))) (q (q (w 0x30cc158887b082a 0x21ec618494f8066 0x2bc4704c318562 0x238261ac3c307d2) (w 0xfa411c80af089a 0x20ec5d68c310786 0x21ec334866f10e6 0x243261cc0330562)) (q (w 0x30e2486c033182e 0x305e2138429082a 0x8e41e186611219 0xcc2138429082a) (w 0x30c461a8b9a8473 0xac443d866910e6 0x2fa411c844d0066 0xac443d8415182e)))) (q (q (q (w 0x281211cc94f1866 0x30cc11c8767183a 0xcc158887b082a 0xcc426811a8473) (w 0x268c044896a8cc3 0x243601982e516c6 0x1a8a4a7c5231365 0xcc28c8b49126e)) (q (w 0xb9447589aa926f 0x27c5f985710d62 0x21cc20083c307d2 0x2c5428c82b10cd2) (w 0xfcc21544018066 0x23ae4d9844b070a 0x21cc41d8a73126d 0x146420a86690cde))) (q (q (w 0x20ec53949378066 0xb9414e83050b8e 0x1d9c3a486c10e46 0xac420a8c19126e) (w 0xfc00d8386926f 0x183410787fb1616 0x1a9c53984830b12 0x2c242d4890d179a)) (q (w 0x1d2436087830dba 0x1d643bf86f70ece 0xf6421589370802 0xac420a88eb12ee) (w 0x13ca200c0330472 0x5ac22e846304a2 0x202486cc2f1392 0x304086889d1662))))) (q (q (q (q (w 0x2f1441c805b0103 0x27140a480a9004a 0x19bc1d2883b175a 0x43601984150a96) (w 0x16a41cc3ab0e89 0x4ac3538bcd0292 0x120c2c4883d044a 0x14645dd8ba3053a)) (q (w 0x30bc0868a2717ca 0xac420a894f121a 0x43601984010472 0x227601985191375) (w 0x227449bc3ab0db1 0x227601985190a96 0x25ae01984151409 0x168c18282a10a75))) (q (q (w 0xfb404f84310576 0x266c22089690642 0x88c10f84cf0976 0x16242e487b1112a) (w 0x120c30686030c0e 0x1b744b583ab14e6 0x1bdc3b387490f06 0x105444e87590efe)) (q (w 0x1004086894f0852 0x2dc4f8410d8472 0x259c4c884d48803 0x1aec36383ab0906) (w 0x17f433d8c3d0d86 0x14643ef866f0c66 0x10ac1b48c410066 0x23ac4bb83c307b2)))) (q (q (q (w 0x8e40868491082a 0x27244868bfc8cf7 0x243610d8302913b 0xac444e80b313e1) (w 0x25a24b5c10d0cf6 0x266c328844113ca 0x2e6c5f685230cd6 0x253c214851912d6)) (q (w 0xcc11c810d0cf6 0x20a404080ba8473 0x2a4012805b185e 0x8e43538c1f183a) (w 0x4d4158867b113a 0x5bc00b4025821a 0x2065fc869e80b7 0x112c1968a190661))) (q (q (w 0x8e65b68744821b 0x1dac4478c290f1d 0x19ee05788068663 0x19a2447ca7f0611) (w 0x1d4435c86d51632 0x24b244ec0330e8a 0x5dc33e496b94d6 0x157c38d49918d1e)) (q (w 0x242a4ddc8790e9e 0xeb44cc490b849a 0x279604e89e69333 0x2662585c0ad13cd) (w 0x242c16c49998066 0x2dc496490b85b6 0x309c3694b19831e 0x226a5a4c72f027e))))))) (q (q (q (q (q (q (w 0xce44104b6381c6 0xce40c6847e96db 0xcc1d5839488ff 0x2fce10d8588978b) (w 0x23b24ccc13d1331 0xcc0d38c17841e 0xe141bd88669833 0x24ae14e892a983f)) (q (w 0x1ed21ecc3d912ed 0x4ec4a147b58882 0x10fc1d383c8984f 0x23c4e386d3027e) (w 0xf0c30185fd0866 0x25143ef866f0d3a 0x1ccc39f8739082a 0x1cdc26b80330e5e))) (q (q (w 0x2d1a047c87b004a 0x183410f82230b92 0xda42418a730b12 0x1ce439986ed082a) (w 0x1cf435b81450e62 0x10aa3efc02511d6 0x23c3ef8b4787b2 0x9438c872f053a)) (q (w 0x2d565aa8b828fbf 0x88c2e487c5060a 0x16243068605043e 0x1cf45a4848314e6) (w 0x1ccc3768415129e 0x1cbc14e808f0e72 0x1f7c07980250e32 0xcc619887808fbf)))) (q (q (q (w 0x2136019884d1549 0x22763a885151139 0x13dc2d7809f13f1 0x14541e185cf07d2) (w 0x13de0198415128a 0x2d3c43980a10ca5 0x173e01986691346 0x152c0548bd30e11)) (q (w 0x1d1435182390b2e 0x20f2329c03315be 0x6c45634709853a 0x13c431384411832) (w 0x251428a83c30a62 0xca4348494f8066 0x1724184820f044a 0x147c4a78a730c1a))) (q (q (w 0xa7420a87090256 0x2d64096494f8066 0x21cc21980c30a56 0x251428a83c30cd2) (w 0x1b22295c033082a 0x4d42958669828a 0x1a224a7c29d129e 0xc2410782250652)) (q (w 0x1c36306870d0b92 0xeac0a2843f107a 0x105414e894f0d82 0x271c34f494f8066) (w 0x1d243a889450786 0x10543298415129e 0x32c2e7494f8fbe 0x1da43b386bd0db2))))) (q (q (q (q (w 0x145450245cf95be 0x14ea4fcc033138f 0xc1410f822305d6 0x12c2e4883f0612) (w 0x29cc21884370c1a 0x1b2437280cb0756 0xa744fc86fd0f1a 0x22765a28b73113a)) (q (w 0xa7441e870d14e5 0x173c44e8b730e92 0x135c20a894f16e6 0x1c6c0a289c68e1b) (w 0x1c7c4a7c6b50e56 0xcc20a870d0e46 0x25141e189768e1b 0x2a44df813093f3))) (q (q (w 0x251429583c3150e 0x5143a8452b882a 0x194c2e749bf8d92 0x1a4211cc71f0472) (w 0x4ac11286ad180e 0x1e5424187090b12 0xcc44e89f90ea2 0xc141758b6e8b9f)) (q (w 0x183410f82230b92 0x120c14e8a730b12 0x173c36087490f06 0x4d429589be8b9f) (w 0xda42e78c4116e6 0x8e422683f30856 0x105426b87df0e1a 0x14ac4a787228a57)))) (q (q (q (w 0xcc26b84150472 0x203449585c28473 0x1db4241871f160e 0xebc02384708a57) (w 0x14aa238c681178e 0x1f441c3452b96ce 0x1c221c3c3ed0012 0x2fca2e7c52b082a)) (q (w 0x14ac2e787290906 0x173e60b83088a57 0x14aa329c4830b11 0x294434a470d882a) (w 0x1c345b9814516ba 0xf642158c1f0256 0xcc3ef823911d6 0x83c05983868e1b))) (q (q (w 0x188442b81f7166a 0x5dc241847108de 0x1c343a2874f0e36 0x12cc09581b10882) (w 0x10ac1bd8c1f096e 0x23ac3ef852307b2 0x1a8a11cc0330472 0x13dc353438793f6)) (q (w 0xf662268a870d5a 0x105409f8c2d1829 0x227609f86d08e1b 0x40c08580790461) (w 0x2794485820d03ca 0x251c24583410fa2 0x165a085c18d16da 0x4ac019870915be)))))) (q (q (q (q (q (w 0x105419889c90216 0xcc29189b305ea 0x1c7c4e3872a8217 0x10544d9810b0e46) (w 0xcc29182390fbe 0xe1c4fd83d88217 0x8e408583311392 0x251439543d9882a)) (q (w 0xf0c1c383d90e46 0x113419884f11392 0x42c28f8239082a 0x219c295812a8663) (w 0x1054085833106c6 0x148c11c87df0852 0x26cc386410b8066 0x2d3429184270852))) (q (q (w 0x8e408587df026a 0xf0c09f8c148663 0xe1e20a844d09e2 0x27241ecc9fb1735) (w 0x2d341988387156a 0x10a428f810b026a 0x2512085c2390fbe 0x4343a28751185a)) (q (w 0x27ec54343318e92 0x1d14226875109ee 0x148c1b18866870f 0x1104529448b8852) (w 0x148c4cd8a730906 0xe1c245812b02ee 0x10a420a83310e9e 0x1d143a487df084e)))) (q (q (q (w 0x42c3a689c90e36 0xf62198c0330472 0x27241988135169a 0x8e43ef810b0e9a) (w 0x1ab428a86a68217 0xcc642987228473 0x1b921c3c0331185 0xe1425943d9951e)) (q (w 0xe161f9842b06f6 0xcc3a288850db1 0x258458c844c884f 0x23e085808f0a3e) (w 0x11bc316849b0255 0x1ec444a820f0436 0x120c30186070b12 0x11040a2873d14e6))) (q (q (w 0x105435b838511d6 0x943978733011e 0x10044e4408f8066 0x9439d810b011e) (w 0x23e3d98b2c804b 0x42c01280b712d5 0x42e019811a804b 0x47208dc033023d)) (q (w 0xcc090411d8066 0x4860198402823f 0x10121c2c033087d 0xcc1c944018066) (w 0xe5601983948727 0x153a1cbc033072d 0xcc44944038066 0x10a60198890880b))))) (q (q (q (q (w 0x2542215c0331109 0xcc4ba443f8066 0x126e019866a8917 0x14c227bc0330cdd) (w 0xcc4ef451f8066 0xb3601982cc8a57 0x273a298c0331345 0xcc4e9454f8066)) (q (w 0x19ae0198a0a8c5b 0x27f2337c0330fa9 0xcc09547098066 0x1c3601987ce8257) (w 0x1f62270c03309c1 0xcc2a547cf8066 0x1f560198b1c8a97 0x10d20d3c033034d))) (q (q (w 0xcc33244358066 0x125e01984968ccb 0x26aa3ecc0331641 0xcc42a47df8066) (w 0x1c6019807090a7 0x2d3a42ac033134d 0xcc2cf48858066 0x22460198b2e8b3f)) (q (w 0x2ea2449c0331449 0xcc5d648c38066 0x25160198aa891d7 0x2ac22cbc0330b2d) (w 0xcc5ab494f8066 0x20b6019882c92a3 0x10b229cc0330a71 0xcc5db442d8066)))) (q (q (q (w 0x18c6019863092d7 0x1ffa4bac0331589 0xcc2b847ff8066 0x268e0198aa48ae3) (w 0x832019c03315cd 0x298a145c28b0016 0x30c20049a78016 0x26ce2fe84f69357)) (q (w 0x2b8a4e3c2090255 0x82c09549cf802a 0x277e190839493a7 0xa5c1078b650255) (w 0x27e61838b2d060a 0x134a3d9c7b30239 0x180c319838506ee 0x2dc38a49fd8762))) (q (q (w 0x282e0278394940b 0x28961d384170709 0x14b243bc8770b25 0x32408e4a53882a) (w 0x22de45b811a94c7 0x7da547c2ed093d 0x65450d4aa5832a 0x7ec0fc8087005a)) (q (w 0x1fec42b811b023a 0xb42a04a1b84be 0x268c08e81f9010e 0x2aa602785670fae) (w 0x1e72438c8710709 0x2a9424f4ab18372 0xc2450d8306893f 0x215c5a54a1b8b92)))))))) (q (q (q (q (q (q (q (w 0x29443494aa58b92 0x4fc37386af028e 0x1fec3434ab58ea6 0x232a08fc11f158b) (w 0x52c01d4ae3854a 0x27564ea852c95cf 0x2c660b384c5149d 0x2b9e0898ae7021d)) (q (w 0x7ec1848b3b060d 0x15b42b388470b7e 0x86c027811d105a 0x2c6617c8b18963b) (w 0x1aba590c1b90599 0x1aba597c77d180e 0x255c18f4b3b94a2 0x1e4c42e840d0796))) (q (q (w 0x38c58e86e6968b 0x30c37f879101e6 0x2aa445d4b498562 0x12ec1b785d50a5a) (w 0xf6c1d5839309a6 0x13c50d863d0be2 0x1d8c37f821b156a 0x10443c348bb8f22)) (q (w 0x6c441680c307fa 0x2ad424c8799096e 0x1e7224cc4bb068a 0x76424e80870c52) (w 0x15bc0fc811d0062 0xb2c28f84f7108e 0x1bfc3b1836f0932 0xb0c2bd4499956a)))) (q (q (q (w 0x7e408e84a307fa 0x215c3fd8b3d1552 0x1264269863d0c66 0xe4c55a86ff0ec6) (w 0x127625d8ae08933 0x1df2251c51b0fe1 0x2c9435746298fa6 0x8743d7479d852e)) (q (w 0x7e410d87528f5f 0xee419583a1007e 0x183442b87af0d26 0xee60d881cb0e2e) (w 0xed41d080590d25 0x2ad41dc8385074a 0x1e4c4e484150656 0x2b860e58af08773))) (q (q (w 0x1e4c4658ad114ed 0x4964fa812495e3 0xe4a471c8e30745 0xa9414845e78bce) (w 0x36c065883293eb 0x17e62fc84009067 0x4721bdc37b06c5 0x284a5a5c5f10ff6)) (q (w 0x29fc6094b4f9496 0x2d2e5a5839296af 0x17e606d85f91029 0x126a428cb3d10a1) (w 0x2d762718b598c82 0x42a5b2c4150709 0x2dbe09b8049107e 0x147a5d4c21b1379))))) (q (q (q (q (w 0x2d9c3a24bad912a 0x214444a881c976f 0x247c3384bd38a3e 0x2fce190847c923f) (w 0xbb40ca80351005 0x7ec03684d304be 0x156c319880d060e 0x17c443785c910ae)) (q (w 0x186428f40358282 0x18663e0811c8ab7 0x8ae0b181670455 0x7723e0c6270a3d) (w 0x77610d880d009e 0xfc4efc9df08f9 0x60c517820d0352 0x304e1da83848307))) (q (q (w 0x100260ac1cb0b9d 0x6344e14c1789be 0x30a641d8c129833 0x13da616c99d0461) (w 0x6c00b4c2f8bde 0x242c53e84f49863 0x156a619c163049a 0x4722adc515069a)) (q (w 0x15445a04ad995b2 0x30e61a68400986b 0x1d3a408c8110e91 0x14443a44c3b92d2) (w 0x4dc3084c3d8ea6 0x30fe0db8880826f 0x1d22621c1a50139 0x1f042554c25984a)))) (q (q (q (w 0x311614e872e8f83 0x2042623c8510da9 0x2032408c737184a 0x1cb43a98c25853a) (w 0x312e11e82cc9893 0x1dc2626c21b03ed 0x313e1d283ab0c52 0x2df2628c2e113b1)) (q (w 0x18a2367cb990d9e 0x18a655a8385074a 0x314e04f8a430ef9 0x20fc16482e10a75) (w 0x168c4cb41198232 0x1f6c08c85310916 0x22f208cc6870a9a 0xc1a164c82d0576))) (q (q (w 0xb2415c82c30f66 0x42a161c21b009e 0x179c26942c9813e 0x1f6e2128ada8bcf) (w 0x1dc410682c30e2d 0x1f4419c89151432 0x12e43a9844f0efa 0x1b9c5be8741156a)) (q (w 0x1aba48acb990136 0x23341d1499793f6 0x113c4cb8b44919b 0x28665be8b990efa) (w 0x83c3b883ab1379 0x2b43a98b570902 0x28345b689e5119a 0x73450c833913ce)))))) (q (q (q (q (q (w 0x24543be83cb1632 0x2ad45be8411081a 0x25da466cb99084a 0x265c4a949158816) (w 0xd7c3c9891517d6 0x2e645be88cd06c2 0x2c7409548cd8efa 0x140c04c83e0922b)) (q (w 0x2cfc095822911a6 0xeac2f38045009e 0x23dc3ee83450e66 0x83c39d8b99084a) (w 0x2665be84c50976 0x264281c3cb0fe9 0x2665cc80e51722 0x44c08780730075))) (q (q (w 0x131404c8beb07ba 0x144c5cc842516fa 0x1fd201dc319119a 0x14b41ed807392ee) (w 0x2e64212803b0133 0x113c2478b6c8077 0x14140e6895702c6 0xd7c2968a0f096e)) (q (w 0x109458c831f0986 0x109404c41138e76 0x23b448a40999732 0x1ce41b084af0e66) (w 0x103248ac0c30dda 0x2e4409f89150a06 0x2e645be80f301ca 0x24542818bea922b)))) (q (q (q (w 0x44c01d80990e5e 0x144c5cc842516fa 0x140c5cc403b919a 0x2b405c407380e6) (w 0x11f45e481ad0356 0x6044ab844f0672 0x40450784b7039a 0x130c210835f020e)) (q (w 0xbe417b8073063e 0x2e642128b7d0076 0xee46685130e76 0xec3fa89fb1791) (w 0x1ce1d587328077 0x28aa04cc3610f4d 0xfc023812f0296 0x25ec31e885703f2))) (q (q (w 0x12bc095809b0436 0xbd416d81b1133e 0x1f6a05cc4bb01c6 0x4065f18c3d095e) (w 0x276c04d80b9156d 0xbd416d81010712 0x1a9a04dc03b01c6 0x2e60718aa10292)) (q (w 0x2e42888c110ef9 0x26c01d80e317be 0x5241ee86008137 0x2a4c1be8aa115ce) (w 0x7ac04d842515b6 0xbd407182d905b6 0xf6c296409b8076 0xbd42128a9313aa))))) (q (q (q (q (w 0xc641ef8ae68173 0x2f02080c9d50a5a 0x230c1c2803f0656 0x27243eb883b03f2) (w 0x223c0b585bf0b8e 0x23aa083c41504a6 0xfc0318aa50c1a 0x1e7c08380b10266)) (q (w 0x4d40a58149187a 0x4ac08084151542 0x2e455b899f0392 0xb6c16c81b10136) (w 0x26e01d82f501c6 0x2e64658511174d 0x4061c283f70725 0x1832083c1b10fa9))) (q (q (w 0x13c10d8a731436 0x4741fe85928227 0x183430187fb10de 0x7365ef804f14e6) (w 0x13c50d85f10931 0x2ad43c887630dfe 0x8240cf880085ef 0x2b2455b432b8396)) (q (w 0x2b8450943df9732 0xed421b86cb05ea 0x232c52682290d26 0x2e6455b81cb0f0e) (w 0xc640328362886f 0xb5c22789d51102 0x298452a81ef119e 0x72c1ef843705e6)))) (q (q (q (w 0x18621efcb99156e 0x1cb4061820f053a 0xbc457882db1592 0x72c1ef816302ce) (w 0xf7e09f8b99156e 0x8cc21bc29d11b5 0xbc457882d70e5a 0x83c195813f02ce)) (q (w 0x20040b781cb0412 0x2e6455b83df007e 0x298456e8a548933 0xfc195849902da) (w 0x2adc0e5879307be 0x18444043df9732 0x72c5308a55089e 0x2adc030832a8933))) (q (q (w 0x126405c44af9732 0x8c224ccab71732 0x12640b38ac9165e 0x2e641ef86e7095e) (w 0x30a42e343df956e 0x2cec40684190d26 0x38c14e86cb156a 0x1e1c57882db0e5a)) (q (w 0x59c0b183df0256 0x2a3a24ccb9905e2 0xc1c4bf822111be 0x183430385c9112a) (w 0x26c36584191826 0x51c1da881f0fae 0x1b9c3c886ff0d26 0x12640d88b3b0137))))))) (q (q (q (q (q (q (w 0x4ac10d878704ae 0xe12110c6e707be 0x225441d84d30912 0xa8440685c50b8e) (w 0x26c0a383b502ba 0x1d8c2488b3b0d26 0xf7c095821b0f0e 0x26e55b81b10dce)) (q (w 0x57626a8bc31585 0x12661da8b3b0d25 0xb7c14b8a1302ba 0x172444a83070612) (w 0x4ac10d860d0c0e 0x26c5cc86e707be 0x1264373415d8442 0xbd407182da8443))) (q (q (w 0x57411083848933 0x12643658419028a 0x1e1c5cc86e70136 0x57625d84d28137) (w 0xc1c16f8ad31731 0x86c1c2860d0b92 0x4ac20c80f3022e 0x26c09f878707be)) (q (w 0xdd404185cc8443 0x42c07e80fb0092 0x17042b38563147a 0x106409f83070b7e) (w 0xb7c56940838196 0x2e6407982210106 0x1e1c3c887630dfe 0x45c1ef812b0436)))) (q (q (q (w 0xcd43be40838136 0x3f601f83a101f7 0x7ea110c567023a 0x15b41778847032a) (w 0x3f4416811d03ae 0x8842df830904be 0x1e4437f8b990562 0x1e1c09f81cd0436)) (q (w 0x2e6417a82db0186 0xf7c09583a50d96 0x284a07ec0830136 0x12d4139844f0f3a) (w 0x2254184815d0a5a 0xe1430686070b92 0x4ac10d8ab701fa 0xbd404d813f07be))) (q (q (w 0x3f65cc80830d96 0x42c04f87150ef9 0x2d2440f8bdf0ace 0xf7c095821b05b6) (w 0x1b2c17a809b027e 0xfec21c8b990106 0x313c1c240838f0e 0xc1c0aec5c71076)) (q (w 0x4ac10d808301fa 0x20e04d813f07be 0x1724624896d0d5d 0x3124568892e81fb) (w 0x1e4c2e480fd0612 0x12043f18ac281fb 0x5bc07e863d09aa 0x2f7c40f87d703ee))))) (q (q (q (q (w 0xf7c095821b05ee 0x7240d8809b027e 0x313c55b8b990106 0x86c61e4083987a) (w 0x2e641078ac90256 0x6c0a8409b956e 0x1eec01e807d00f6 0x1b2c065882d007e)) (q (w 0x2f7c59d8a8b0772 0xe941da83ab0d26 0x2b24095809b0f0e 0x2e640e481b10106) (w 0x4a407e407b956e 0xe1440f860d0fae 0x4ac04d841500f6 0x7240d880831592))) (q (q (w 0x135203dcab71732 0x1ec61e407d9586 0xc243ce8c4880f7 0xdec314860d0b92) (w 0x148c25b84b5089e 0x2b24095809b082a 0x1ec5cc8ab70106 0x30641bd407b987a)) (q (w 0x72c25a8867089e 0x12d451f844e81fb 0x7244b6816c8253 0x2cec54581cd0252) (w 0x3f4095822b045a 0xc2414e872d0d5e 0x1ec2918c3d02ba 0x1e4c55b8b990136)))) (q (q (q (w 0x2ad404184150f0e 0x1b7424c86c080f7 0x3072041c13b0282 0x1444041868914a2) (w 0x2e6455b81cb00f6 0x80c6164083987a 0x13142278ac90306 0x164c1a288670972)) (q (w 0x72c1d5881f10de 0x2e6455b8083187a 0x1945ef409b807e 0xbcc05c409b8136) (w 0x201a07ecb9905e2 0xa1c21b87230516 0x5bc07e82d70466 0x72c04d832b1002))) (q (q (w 0x2e6455b8083187a 0x2b22041c07b0a22 0x2adc5cc8083041e 0xc644ea40839742) (w 0x12dc031837b06c6 0x3f405c81c9098a 0x26e5cc8265156e 0x296404d82a71741)) (q (w 0x30743d9880c8137 0x2e40e482db0186 0x2a2c5d082a701fa 0xa5c1328a590136) (w 0x1ec2888ab71732 0x30f401f80830256 0x2e8205ccaeb0137 0x94c134809b017e)))))) (q (q (q (q (q (w 0x26e002800b0172 0x2e603d85111839 0xb5c06181b11059 0xfc5cc812997ba) (w 0x30f410d8a8b0136 0x54605c80830256 0x2f720aec3a906b1 0x16fc2b3811d0186)) (q (w 0x2e40a882df165a 0x20c0958b990436 0x2a2c04d8c3d007e 0xb7c047811c8173) (w 0x86c5ee81290186 0x4a614e8c3c811f 0x1bc1c28c35032d 0x1f5c2ab883b03f6))) (q (q (w 0xeb42df85c50b8e 0x4a4146872280df 0x1dfc0378309052e 0x18c5ef800d0eb2) (w 0x8645ee80e30d82 0x4ac05280550d12 0x30f404d803f0106 0x1ec2888b990172)) (q (w 0x50407186c08137 0x154344809b12e2 0x30f403d8511014a 0x197a04dcb990172) (w 0x127426940b985ea 0x26c5d041298726 0x4a60948ab68137 0x2d040f185510031)))) (q (q (q (w 0xed41c284d30912 0x171c44a85571076 0x4d434483070b8a 0x2e84052813114a2) (w 0x1dfc55b84910436 0x26c041812b0eb2 0x144417a86c105be 0x6445cc8c3d00f6)) (q (w 0x294099401981fa 0xa5c03782ac81fb 0x1c540928bdf1762 0x1b043ac877f0ee6) (w 0x86409a80fd01c6 0x4ac0528131187a 0x2e6404d8a510d12 0x50603d85110106))) (q (q (w 0x240a8c3ed0ee5 0x94c5a78269017e 0x6405282d70282 0x2603d85111732) (w 0x1dcc2418a010f05 0x4d41da829d137a 0x2940988c3d0432 0x26c52886890256)) (q (w 0x6603d85110106 0x50615382a5174d 0xb5400c87230522 0x3f405280090392) (w 0x2adc04d807b0a22 0x4a2004cba11732 0xeac50d85f10c7a 0x1bdc3ac877f009e))))) (q (q (q (q (w 0x20c095807b0a22 0x6661e80091516 0x10a2094c04f072d 0x203409541838086) (w 0x16fc60e8c3d0106 0x5dc00482830b4a 0x30f414e80830256 0x65603d85110e46)) (q (w 0x14440ca809f02a1 0xe845ef415180f6 0x26e04d83a50756 0x76423e816f1899) (w 0x134c26a84890902 0x225441d809b070a 0x16fc2e285c70fae 0x124460e829d101a))) (q (q (w 0x2403d85110eb2 0x4ac61e821b156e 0x1c8c0a887830106 0x1efa04dc07b0a22) (w 0xa744418621183a 0x5dc10d809b0642 0x30f400480830256 0x1e0c03d85110e46)) (q (w 0x282a0a8c07b0a22 0x21bc4118bdf0756 0x307414e83090b7e 0xc8439180091516) (w 0x1ec288821b0136 0x1194041812b187a 0x18f426a409b82a2 0x1a2451f809a82a3)))) (q (q (q (w 0x2f7c03d85110086 0x2a2c041812b009e 0x50457241958012 0x2e640ca844f14be) (w 0x144404d8781156e 0xb3c296419580f6 0x44c00c84bb082a 0x2b2c38a8bdf12f6)) (q (w 0x23c50d82490c7a 0x1dcc5d080af032a 0x30f404d821b183a 0x20c09580091516) (w 0x14443bf87590dee 0x26e2004cb9900f6 0x164c539811d068a 0x207c2f8860d0ace))) (q (q (w 0x86c02783ab154a 0x1ee0e5812a8033 0x83c10d88e70255 0x1cb4221872a8107) (w 0x26f43d8829d12d2 0x274a04dc483103e 0x26c0cac20f0436 0xc844f3801517ee)) (q (w 0x2f8c55383ab07da 0x1184296409b8fa2 0x195c593419788c6 0x110c5ae41c98c42) (w 0x88610d86d4839b 0x12d2115c04f0dc5 0x2b1440a42738396 0xb262b382c8855b))))))))) (q (q (q (q (q (q (q (q (w 0x5b21acc3af0729 0x14c21bac1a1115a 0xde41d0437b8b46 0x17c1d043798746) (w 0x54009892c8753 0x11f44a3848e875b 0x148450e43b9902e 0x113449f84f30816)) (q (w 0x3b21b3c24f06ce 0x12c440582dd05ea 0xee41b388d507a6 0x2c1d083790746) (w 0x93c00880b70162 0x2ca456743b9875a 0x61451184b11496 0x13ca1efc24f052a))) (q (q (w 0xd9c24883df003e 0x340c783790746 0xeb412783b9052a 0x360068bb486cf) (w 0xee649680ab0d45 0x6c44b087b51899 0x2c121efca4b04e2 0x1db424183df1652)) (q (w 0x6140b78a230e8a 0xee40c781890256 0x28b432b43df86ce 0x202c241850d0362) (w 0x113427984f90a42 0x63c095876d07be 0x1d141dc816f0312 0x93c511829706ce)))) (q (q (q (w 0xee6567857c86cf 0x93c49881e706ea 0x13ca136c26d0342 0x9b450e43758a42) (w 0x9b61278291052a 0x1d3c3a98be30399 0x1f1c40641cd8ea2 0x12660b38a5487bf)) (q (w 0xb5a24ec9fb17e9 0x126426344af8a52 0x12740d944999556 0x73c0b382528a07) (w 0x2a1446545298c26 0x27ba2a8c2f305a6 0x3122294c0e90a52 0xf9a2abc5670b7e))) (q (q (w 0x312419a85bf0592 0x2ad418f83cb1292 0x2dfc58f850310ba 0x2df42948b5b0256) (w 0xd6c1ce42c9956e 0x2a9c3498545066a 0x2adc01f804f0086 0x4721cec319163e)) (q (w 0x2ad4164839d0aae 0x14a45ad812b16fe 0xb260618ab716fa 0x2f8c10d83ab05ed) (w 0xf2c18f8845154e 0x14a45ad82c9076e 0x140c42e8b7d0256 0xb265bf8ab7163e))))) (q (q (q (q (w 0x26a1cec551149d 0x2dfc55a86af015a 0xcd41ad83a28aa3 0x2adc2a8835b80ca) (w 0x1c522a8c2c916fe 0xe944de820f013a 0x68c14e83a11586 0x25245f18065066a)) (q (w 0xb242a8831f0796 0x2ad4228872d16fe 0x2adc58f850310ba 0x2dc1e589208593) (w 0x2c7c18f855196fe 0xd6c5144557956e 0x2c7c281885d0aae 0x2ffa2abc2c9156e))) (q (q (w 0x29bc12481890fa2 0xb2458f80b7100e 0x9c4147457d96fa 0xe7417882490a5a) (w 0xd145ad86590d26 0x301450780c301d2 0x2ad418c857d13e6 0x2adc58f850310ba)) (q (w 0x2a9c164818916fa 0xf2c5bf439d8aae 0x140c42e831f1292 0xe742ab8ab7163e) (w 0x155e027808e873b 0x27ca2beca051451 0x3a405881330fa2 0x2a9c1d582f70dce)))) (q (q (q (w 0x21745f1821b0afa 0xb2455b8b1f0a06 0x15f61ce812b16fa 0x25244d888bb16b5) (w 0x4ac5be8aa706ca 0x15f45f1831f073a 0x2c7c55b850310ba 0xb242be831f0aa2)) (q (w 0xb2658f8ab70a06 0x2fda1b2ca451019 0x58c0b781771572 0x11441198253086e) (w 0x140e4028bf6873b 0x2fd22a8c04f1435 0xbc41798b0312da 0x15f65be82c90a1e))) (q (q (w 0xe12300c3171119 0xece5a085d50766 0x171c2b3883b15b2 0x18a614e83050b7e) (w 0x2d042ea83b10709 0x171c2b3883b15b2 0x1e3414e83050b7e 0x2f8c16f87610dfa)) (q (w 0x15f439582f50d92 0x19665be82c90a1e 0x136c2368bd111f5 0x2fdc5c0848309b2) (w 0x170c3d887c5135e 0xa7418281b30b7e 0x2f8c16f8451153a 0x1cac17882f31606)))))) (q (q (q (q (q (w 0x2df4164850f0afa 0x3f232cc659007e 0x2d6c07480fd80c2 0x143c3568ab70cb2) (w 0x18a232ccb7d0592 0x15841c246298086 0xda420d88a1007a 0x13c04f87f10ede)) (q (w 0x4740858b6f007e 0x1d8437e878d0186 0x4ac2be872b0d92 0xbd45f186690cb2) (w 0xbc41798b030046 0xb2428786ad16fa 0x8c12986128047 0x18a42b3883b0d22))) (q (q (w 0x2d6c2df85c70366 0x19640958529165a 0x1b242be872b0cd2 0xb7c17882f517c6) (w 0x1bf43c68b7d156e 0x8e164850f0ec2 0x1dbc3eb81a30a05 0x20340ee81b30b7e)) (q (w 0xa740d88b5b1836 0x11443958a130a52 0x86c0118b7d156e 0xb242878be30256) (w 0x6404f89a2807b 0x140e2b3881e8033 0x6610d83ab0032 0x643b78a0516fd)))) (q (q (q (w 0x143c5f18ab71836 0x7ac29640198592 0x232416c85bd039e 0x645ad80e9143e) (w 0x2df455b812b007a 0x3a42a440198046 0x14b41be84c6807b 0x103c20881c50b7a)) (q (w 0xa521bec2db05b2 0xb54581828f1886 0x26f2294c189038a 0x2bac1d58549852e) (w 0x270c106820f154e 0x2d6c60d852911da 0x2fdc2418189007a 0x143c5f1845116d2))) (q (q (w 0x8c00c837d0592 0x26a01ecab716fa 0x2b2c296849906b6 0x3a40738b730366) (w 0x8c00c837d007a 0x1ab200ccab716fa 0x143c0d98019015a 0x127442e40198592)) (q (w 0x2adc00c81b3163e 0x4fc4798b5a8033 0x2f8c5be8ab7026a 0x86c1ce8abe807b) (w 0x59c0118b7d03e2 0xd6e164850f0e56 0x26f41b986bf08d9 0x2e0424183bf09b2))))) (q (q (q (q (w 0x10dc0b78ab917ee 0x16fc3d8878d08a2 0x171444a85c30f8a 0xb24287829d0612) (w 0x2e040c68ab8873b 0x170c3e2839d09b6 0xa740b184510612 0x4ac164850f0e56)) (q (w 0x26a164cbe306b6 0x83c04e81b30e2a 0xf41ad812b0592 0x2dfa01ecbe30032) (w 0xf41248abf14de 0x8c5be801902ce 0x614153828c8033 0x198c4a140238156))) (q (q (w 0xa94356403d844a 0x1ab204dc01912fa 0x11341ba428d854e 0x2c0c14689ff030e) (w 0xb2604d801905e6 0x7144be828d1605 0x64164880b0136 0xd6e05582ae851b)) (q (w 0x13c0fe8c1b0805 0xa5c0d8875106ce 0x202c1ad892d02de 0xa340958abf02c2) (w 0xe7600c809b0592 0x11341e98a67055d 0xe7437280e9031e 0x287404d835b125a)))) (q (q (q (w 0x202c1468abf02c2 0x6451180190592 0xa3651180188137 0x159c2df83050d3d) (w 0x2e9434b82970216 0x2c417a828d05be 0x202c49880c30156 0x131a164c09f0032)) (q (w 0x30cc43f852d1536 0x14044c181cf089a 0xeb40b1816702d6 0xee45ff435b8032) (w 0x73c1cec20b034a 0x64006828d0512 0xb2405b82d306b6 0xd6e055828d1246))) (q (q (w 0x22b430981e70739 0x64006835b143a 0x79e164828d0512 0xaba144c3b902d9) (w 0x100c0fe42c9868e 0x26d40d9435b809e 0x640f3892d16be 0x292c1798ba6873b)) (q (w 0xd6c1b343b99016 0x1b740b782970256 0x24b40d083b90362 0x1d2400c81e7051a) (w 0xd6e1ce809b0a2a 0x62c144844d1305 0x79c49681a1038a 0xd6a201c28d0032))))))) (q (q (q (q (q (q (w 0x100c36e8749027e 0x24b40d0839d0772 0x26c28a828d03ce 0x299c164435b8032) (w 0x3a41dc8b5f07a6 0x24b413681a106b6 0x26c28a828d03ce 0x145c3a8409b8032)) (q (w 0x17cc0d941e78e5e 0x21ec164c019051b 0x10945b9409b8136 0xe7609f81e686b7) (w 0x294433f85170d21 0xe740a38b871796 0xbd44f5439d83ce 0xee44798b728773))) (q (q (w 0x26fa201c39d026a 0x308a24ecc410a2a 0x127405c8c1d0a2a 0x2b1a1cec403073a) (w 0x14642fc44038a2a 0x136618e8600898f 0x16a226dc11712d5 0x55c0e04529827a)) (q (w 0xa2e16a828a8383 0x2ac201ec3af0079 0x4fc089456183b2 0x15f61618b1c8227) (w 0xca037c04700dd 0x4ec01e4033828a 0x1be0a1806e807b 0x26d41f783390899)))) (q (q (q (w 0x42c0d9809f07a2 0x1d421f7c39d0032 0x6ac23e45a997aa 0x180642f812a8bf3) (w 0x18a63b085170e61 0x196617982f1159d 0x261c0d480650fd5 0x46a19bc3371042)) (q (w 0x23c4368465f90ee 0x13c10d842a8cc7 0x1b9428a86dc8cd3 0x1e544da8b888d7f) (w 0x1e760d98019089a 0x15cc2c0880d02f5 0x115c0cd82eb05da 0x16fc28683050612))) (q (q (w 0x19842b585670f8a 0x83c31d47b38216 0x1ed604f89e68c77 0x1efe0d9839d0216) (w 0x15cc4068a1104fd 0x28422b819b0a7a 0xbac18487b30a1a 0x91a29ec30505da)) (q (w 0x64c33088270142 0x1914323859d0aee 0xbb429e845b09fa 0x16fc182830905d6) (w 0x15ac2b387c50a8e 0x6426b84650f7e 0xac404d8331073a 0x2e5a123c2c910f6))))) (q (q (q (q (w 0x21ec08b80f305be 0x170c3e28ad489fb 0x1e741ce84fd060a 0x6422684f309f2) (w 0xfba123c2470592 0x14542d686f70ade 0x55437586fd104e 0x91e04d824702b2)) (q (w 0xf444da85ff0899 0x6cc5ab829d0662 0x26821f7c0190136 0x280422644fd87a2) (w 0x83c599453d8366 0x714030830902da 0xf7c32b812b0b92 0x28043ce84830a1a))) (q (q (w 0x1f941ce852105ae 0x13e44c1887b07de 0x14f40d9801909e6 0xfbc12382c90d7e) (w 0x1b2428a86c0848f 0x2e643d80b907bf 0x113429ec0b309f9 0x640d980b9136a)) (q (w 0x7c2be8ade8173 0x4ac0e781eb0a5a 0x21ec1ef82f50032 0x2fa0f5c78d0dfa) (w 0x2b400e8a9701fe 0x6043e8823917fe 0x21ec00c850102da 0xfb40568238803b)))) (q (q (q (w 0x6cc279844d0672 0x6cc3f2801d0032 0xbd416c81c50032 0x14541ce81eb10f6) (w 0x91c05c86bf07be 0x151444c401d8592 0xbd400e82d681ff 0xb2412383df10f6)) (q (w 0x27244fd8238803b 0x640d987e5003a 0x7612382c907be 0x8e40f5c0ad0e29) (w 0x2de2280c1b30592 0x1dc08a8229012a 0x41405d4095829e 0x6c16b82d9012a))) (q (q (w 0x13c344812b029e 0x2b408e8943007e 0x13e456a879c812b 0x6cc37484f308fe) (w 0x1fb2082c87b0032 0x1a24294842d0692 0xb5c082803f00ae 0x17b42b587c50f0a)) (q (w 0x16fc184820f0ada 0x2b7c01280950ace 0xbd400e82390a02 0x91c05c86bf07be) (w 0x643f282c910f6 0x2561f7839d0366 0x2b7c04a857d0255 0x7437b877f0a02)))))) (q (q (q (q (q (w 0xe7412380b90d7e 0x7616485a90592 0x2563d38a37073d 0x2e643d87c30039) (w 0x21ec00e80c30c25 0x6a45748374822b 0xa243e88181020a 0xc142e187c505e2)) (q (w 0x7406182dd07de 0x16a416f82f3022a 0x641ce887b0172 0x21ea00ec2c90366) (w 0x2ef204dc09b049e 0x2cf430140b99612 0x6a4517410591d6 0x36c3994115935e))) (q (q (w 0x30e211cc6d90ece 0x71c476424781b6 0xa260cf8984838f 0x1c62164c22517a5) (w 0x14641564375988a 0xe762b7811c855b 0x27fa1f7c2250ced 0x5fe0bf8865034a)) (q (w 0x2e2a078c0f1021d 0x43e0b7817703a2 0x10b63c085150f1d 0x1274280cb4d0d7d) (w 0x21bc1848a0b026a 0x25ec31e86330b92 0x86c43d852d0976 0x1b722bbc3ab0b52)))) (q (q (q (w 0x21bc20c8a0b0cd6 0x12741ef85bf107a 0xb7c16882f50606 0xfb427683210aee) (w 0x93c198829d07d2 0x86c43d8009003a 0x1402168c3ab0b52 0xf7e09a849d027e)) (q (w 0x27c14085a5103e 0xa7411983ab05a2 0x2400e824f0662 0xb462d4821b10f6) (w 0xf7e2d483df10f5 0x43c22684ef0ff1 0x8cc168836515be 0x93c19885a9053a))) (q (q (w 0x2443d801d07be 0x19419a88e2821f 0xc2425d863885a3 0x82c167820f0a5a) (w 0x25dc3e884ed041a 0x5bc1688adf0756 0x93c19885a9053a 0x2443d801d07be)) (q (w 0x2cca168c10f0256 0x173c0e2816d0fa2 0x10dc2d2820f0b7e 0x43c09582d1104e) (w 0x8cc2d4829d07be 0x741278331049a 0x43e216887b0012 0x1f4c54f837f1249))))) (q (q (q (q (w 0x43c012842d0fa2 0x52c4c9410f8012 0x1044093841285a3 0xe5430d8882824f) (w 0xe7c29a8912893b 0xbd41be450180ce 0x24a403a840702a6 0x243c009809d117e)) (q (w 0x101e033850110d2 0x3a4205891b117d 0x54a203c067080e 0x14d404e807517d6) (w 0x15de434883701fa 0x22fc00a83e70e8d 0x15dc09180e900ce 0xd843d388f687cf))) (q (q (w 0xf9e033874d07ce 0x4400988d5117d 0x3a41f388d10afb 0x101a1f3c0670aee) (w 0x21a407e801311aa 0x14b207ec3e700ce 0x58c25982fb09d2 0xf041188a290702)) (q (w 0x82c45f8a5d00ea 0x1e9c1d18335002a 0xf9c20584090a02 0x3f403380e901ca) (w 0x4c4074857c81fb 0x3f603380fd025e 0x19c09880b30e8d 0x101e144823087cf)))) (q (q (q (w 0x102638c85130e59 0x5ac0b2816911a5 0x1e0428c873a89d3 0xeac1df876c8a03) (w 0x1e7c332457789a6 0x2b3405a86968afb 0x2bba2cec2970522 0x237439545ad816a)) (q (w 0x18743a745ff8ea2 0x186e1a683928c27 0x9be060826f0175 0x1cdc0658b150d6d) (w 0xb943a2461d9612 0x6e42cf46398d7a 0x191e5a887228c8b 0x61e0c385f913fd))) (q (q (w 0x11b22fcc21b09a5 0x6641c246579212 0x16fc3018307060a 0xb942b485670ac6) (w 0xdac1b984a48ad3 0x304c07a806c86d7 0x1b61da85591076 0x1a7a07ac3cd07d1)) (q (w 0x1cf22acc695028a 0x1caa330c73f0886 0x54471466b94ea 0x1b26033820d0d7f) (w 0x1d1a374c1b91009 0xa9449947858fa2 0x1e7e2418b7a8f3b 0x1e9e25988090971)))))))) (q (q (q (q (q (q (w 0x1ece02b88e70f51 0x1efe28f87e912d1 0x139a3e1c0db0801 0x2eb426a47c796b2) (w 0x7842f183548fab 0x286a1aac45906de 0xf021b7c2190086 0x5a443043c18132)) (q (w 0x222f1c16b02ca 0x6ac568409b8136 0x1f8e22f8293052a 0x4aa3f5c36f0d0d) (w 0x28140d9480991fe 0x124e249812a902b 0x6ca40bc0b71241 0x258428048239132))) (q (q (w 0x29442ac48378012 0x21422accbfb16e6 0x58c48e485f8436 0x21de10d8bd290cb) (w 0x9d2446c9770365 0x8944de42758022 0x6dc0c683009143 0x11ec0d58ab88603)) (q (w 0xd040d6848e8357 0xa5c149896e835b 0x22ee3e881b28683 0x2ea43598c0d0415) (w 0x120c1d586b90682 0xcd436386bd015a 0xfb43e889e7002a 0x156434a81b3015a)))) (q (q (q (w 0x62453681328683 0x2ac557455980c2 0xa241328b788d67 0x7fe0ff8ac1052a) (w 0x230e01f820313bd 0x55c0ad84030df9 0x55c0ad84a69193 0x20b4036859882b7)) (q (w 0x1666021821d0f5e 0x1a1a02dc32100b5 0x210c3b848cd8032 0x44c20a82f691a3) (w 0x1e443b186ff0756 0xbde38b87530436 0x6400480fb11a9 0x1dc402c82f70ee2))) (q (q (w 0xe9443b40fb85ee 0x13c3b8882305ef 0x1d8c07d86871436 0x1e4437f8ab50436) (w 0xbda07dc7170ea6 0xbde3a98717156a 0x354298808b0801 0xe4a411c4f70bfa)) (q (w 0x103c1a2841510e2 0x2d9420644138826 0x2d2c2b383450c06 0x21c620980c3023a) (w 0x12443c887630945 0x128e00483f10032 0x1d8c37f80190fd5 0x1d4c55a87170f22))))) (q (q (q (q (w 0x1662469c0fb0d26 0xddc244841d03b2 0x18f41da8c130bf2 0x1d8c37f836f0c1a) (w 0x1d4c55a87170f22 0xfc424880fb0d26 0x243f5436f91a6 0x1bfc07d869306de)) (q (w 0x2ad438b87910ec6 0x6743f340fb8ea6 0x147c44a87d50bf2 0xfc400482f686df) (w 0x3ec59d86e68b33 0x104c05483d48fcf 0x1bc40c43d5825a 0x3a407287410d96))) (q (q (w 0x1dc458783bb07aa 0x2ad43c887631812 0xe9407d86e70d5e 0x1e1c3f386930432) (w 0xeee38b87530b32 0x28e21dec7e70779 0x1d4c3dc80e9014a 0xf5607d86e70d5e)) (q (w 0x104450781231485 0x12cc1c2844f082a 0x19b42e384bb1076 0xd8444b83d5165a) (w 0x2ad41de82f70032 0x1f9c3498219074a 0x1c5c3a985990f0e 0x3ec37383bb0292)))) (q (q (q (w 0x244a741238d5e 0xbde3a98ab50e2e 0xddc20e806f11a1 0x23341da866d1826) (w 0xc1c2e385c91076 0xfc43f386930432 0x1c5c3c8876305ee 0x1be0918753156a)) (q (w 0x17e4091c1e10911 0xed4306863d1826 0xeee01d87b885ef 0x7842a1857b0562) (w 0x48e3b18122877b 0x29c40a8b0f1549 0x1b9c55a86af1892 0x1d4c349821901f6))) (q (q (w 0x124417b85c90e2e 0x1a4c0378ab50ec6 0x3ee38b87530fce 0x8641da89fd06dd) (w 0x18c412f8b3d0c62 0x1a4c07d80190f32 0x1e443b186ff0fce 0x1bc3a98ab50e2e)) (q (w 0x3ee1da82c880df 0xa743968c030ef9 0x1724184800900de 0x124409184d30c7a) (w 0x3ec11283b5156a 0x6741de4123956a 0xc2426984d504be 0x183430385c9112a)))))) (q (q (q (q (q (w 0x241f88123070a 0x12443c886ff01f6 0x1d4c11283b5156a 0x2944ae41238d26) (w 0x48e357806f0246 0x1df20cec99f0e81 0x147210cc6af1616 0x1cb431e816f0536)) (q (w 0x1a4c56884d1133a 0x14ec01e8191090a 0xd8417582ed0ee2 0x30c36582330976) (w 0x9cc53d851b041e 0x2b244cf898f05ae 0x1bfc1dd82b10396 0xb7c24887930f22))) (q (q (w 0x241f8806f14c2 0x1e5c09186e70ea6 0x69a01ec219089e 0x1bfc241829d0c92) (w 0x2cf432687530f22 0x1bfc17e86488247 0xdcc401425f8f22 0x134426a82a305ef)) (q (w 0xb8c170825f0612 0x1d021b7c7910dfe 0x1bc241836f15da 0x16fc319864d0922) (w 0xf455a8753167a 0xdbe10c844f0f2e 0xdce037814911b1 0x1d4a1ddc0b30ef9)))) (q (q (q (w 0x29cc3b843bd860e 0x1bc2a583a50a6a 0xf5659e8603156a 0x1d4c18382df06f9) (w 0x16fc06183d5082a 0x6404f8b3d0a62 0x83c55a83bb0dce 0x17321bec06f013a)) (q (w 0x1bfc3c380d5082e 0x9c1be87910ec6 0x27c298840507aa 0x2ad41dd86e70032) (w 0x44005880086fb 0xdf6037837d0777 0x27c052811b0dcd 0x34419d878687ab))) (q (q (w 0x1cb2209c7930186 0x1724182829d0312 0x185c224846f0c42 0x1bc3c886ff13b2) (w 0x474373448582de 0x146e037803f00ce 0x1b3a28ecc530215 0xe941d587710a36)) (q (w 0x109436585690f9e 0x1e443b186ff082a 0x14d600487530562 0x24a2b4c05f0d9d) (w 0x78c2ae80f9010a 0x17042b184891682 0x1f3c183866d058a 0x16c401d86cb0f72))))) (q (q (q (w 0x1d4c3c88763103e 0x216158849104ae 0x1bc2b487710756 0xe9404240938562) (w 0xdbc3e640858126 0x2163a980850127 0x1cb43578acd0ef9 0x21441198297053a)) (q (w 0x232c0428019059a 0x2163a9820f0462 0x6407cc0fb0ea5 0x1bc113869301f7) (w 0x1d4c107809283c7 0xc844bc455d83c6 0x21bc24787a11186 0x2714282881f062e))) (q (q (w 0x14d41b0852d0ee2 0x113c1a2855d0012 0x7bc0f18a61096e 0x59c0f281ed044e) (w 0x1d4c107806f010a 0x2f8405686ae810b 0x14b428283db0fea 0xec33682fb0976)) (q (w 0x1d4c0b0816306de 0x8a4349820f076a 0x83c29a82b100de 0x1d4c1078093010a) (w 0x214114869301f6 0x8580de 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134346),(4,16242131067),(6,133603213631631),(12,16242262139),(14,15704932475),(15,134706483552362),(17,100617260703897),(18,1094496220117393614),(25,302087596088727847533386416157),(26,455995985973440741594506320497503442706446),(29,133053390495867),(30,1090000310695247933),(45,675618018558533671),(52,12215115830),(54,129659065185231187910729742),(55,16241770610),(56,3288653839),(57,113262180573242),(61,129205167022126),(62,13577893635811541909552),(64,10201727009),(65,109410936954929),(66,73146542747529954183086106),(71,56523849400633970967961614),(72,111838108862849960249147482),(74,8744783628215493673102),(76,1058466322848489614),(77,128657491681403),(78,11812593815),(81,215507903111186),(92,8043618171432042995739),(112,222849156487367541195838472202),(120,544759510679549847462653173908),(122,133605092925590),(124,1089938187683627025),(126,986402129592967232),(127,1026938926769234065),(128,871610737501154448749478805518),(130,927825094310068256),(131,51684530623402246461054990),(133,1288047087694594070),(134,1094503917571203273),(135,128657491943547),(136,8117346603139205382289),(137,247615816065810028409640992799),(138,1040455770481967273),(140,11145065111753407323852033750603385507229382860810),(141,1288047087694561294),(142,1288047087694594062),(143,549456198714441742),(144,12765696388745191309338),(145,73144513605706036260798496),(146,118209849516191),(147,1089991520709853338),(148,12322780866295170981919),(149,1425454),(155,11806208973589243486237),(156,284756435538732513787516280861),(160,8043613682685285965914),(168,237501491576880),(173,1630370142566047779),(174,99740291233319035324686346),(175,14905419600110310195234),(188,1324087980348211239),(189,1324114368627277863),(190,1324114369164148775),(191,8966176068551893704873),(193,14508844000472858901004305),(195,8966158060200966676649),(202,91268995096625),(203,15369732284),(204,3166841946425881851614106844371096164492353562),(206,73148682903172656107765818),(209,127008761372879),(211,549474892358484000),(213,127008761127078),(214,1908873),(217,214),(218,264949393987766175309473579026),(219,15503999119),(223,10994520702001000833034),(224,262473513392659557448776220682),(225,10994736881380184383498),(227,129204428857517),(228,130568526935393222082887718),(230,8929278100439850025010),(232,1040455773166624934),(233,15680281961188467425322),(238,23878683266345928916992031),(243,128655343706176),(244,1040418382992457758),(245,14430101657),(255,68915524023598193443070102),(264,16616688747293212372292601788047179791),(266,1058459725644292241),(268,16242237554),(272,86864707313694),(277,8486213898727913283599),(278,11879694480),(279,510087517066008437640422227994),(284,8043708259925788049435),(285,927828394320977935),(289,163425616602537183590800834570),(290,282280554095039643588122443794),(291,856691383370994500845236084767),(298,8929264587446643253417),(303,931004053761018710694457409585),(304,1058448728716075162),(307,102816485294234),(309,8966135553749580988598),(310,1094477526070411414),(311,815239503753166984),(313,1062978719843836079),(314,15503999127),(323,12416606375),(324,100617193595030),(325,6899906540717217112215),(326,1990875),(341,12416630936),(342,409860003831472142),(350,7505387856700126030729720984199195),(353,37177383831479907757850655),(355,1657381842778980369),(356,549483139366649873),(357,4501361364196363853846),(358,549471593488007194),(360,100615985537169),(375,247606446115881701997610811420),(379,269902968788146322503121567778),(384,15503999151),(393,216060746367042),(401,21878128711),(402,21878325319),(404,127005405601937),(405,1058448728514699406),(408,1053962171786944566),(411,15503843503),(413,8670996655768945770638),(414,128107534688406),(416,1277980),(417,7674750867052342616200),(419,133605830910133),(423,3689758685743743778834),(425,12765628834200420605963),(426,2211005499581924213504224828604426),(427,12175328513094859710474),(428,1504245710948802574),(429,121510733004833),(434,19647110851799450009255968),(435,133603213631566),(437,13355992207350703988813),(439,133056678477885),(441,1089958531535413362),(442,102266795671609),(444,113813212414094),(445,963154225236760048862868267030),(446,133053457555570),(450,193520221159456),(451,549489738181656602),(456,12322906976431257542726),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(460,10604380193),(461,7600896314770914394139),(462,1932061834408574990),(468,936862535235526801),(470,133604018970807),(473,123323420558916316112855057),(475,1026941125658214554),(476,120409074057373),(477,129205167054999),(478,11807006140960126402592),(479,202317388111920),(480,71032472517629884062892174),(483,185823505571858),(484,513465338672283666),(487,183632065585166),(489,1094498968896454834),(490,86447125015711425180729358),(492,8634058098081557733406),(495,128657491189793),(499,932341340871843904),(503,711647910324215838),(505,133605831139541),(506,118210789040281),(511,1094495120404373705),(512,12765696388194831515674),(513,13355924648408021327914),(514,549456748805799950),(515,824256050131812496),(516,1089973376619864118),(521,599234011043618032854153535515),(526,3689767698990379843612),(528,129207314784410),(531,510079051633395754579089604622),(532,14508844000472858901004302),(533,19647110820264355939139598),(534,128658230165627),(535,3394556719773790756886),(536,3394561215127013769238),(537,12765628834750780792858),(538,481918149437308975),(539,2398324455052759318560),(541,111225086578215253940240450),(543,10551803340134145040406),(546,194620672491619),(547,16949685348168685949337484048030031906),(548,194621209395299),(550,15705358563),(551,16242229475),(552,16242262243),(565,15503999159),(568,5313130711024602046502),(571,1053956124741918895),(575,127008761372847),(578,329421081126337612291884047941107569795104),(580,490950639741321260),(581,549469944556175382),(582,128108541436054),(583,15638003880),(585,113811735838766),(587,409871550515511325),(588,8929291613443661979830),(589,3440762),(590,3800389610589764501518),(591,411078048925822023393198867443441444667426),(593,1089938737439801402),(599,1103512213384478890),(608,101167352119471),(611,27506087995559712257204238),(620,120410953392282),(621,708163969013839053447290413078),(622,14362796183),(624,549502933931933778),(628,133056276414587),(635,3506298),(638,1094501717742641302),(640,125908712636539),(641,1292577077882912800),(642,134706416484532),(653,86447125258901407012225050),(654,708174851006652272158357839898),(655,3473530),(660,414374598507970577),(661,12323893270796965634122),(663,8338910223695779127410),(664,549456748805832726),(665,1751936541212688394),(667,1769950939722170378),(668,14206428078128464511811598),(669,14315123789751604543522),(670,1094501717742641311),(671,1823994135250616330),(672,1842008533760098314),(673,15089887040847405711394),(674,1026937277300465809),(675,3449143),(676,6825763725618608209952),(677,67076383965216),(678,3547451),(679,28723535963),(680,71946493708433412669367604883407241247),(682,193138595101796551330933891082),(683,56523849463694262362439711),(684,842273747377578134),(685,486447589735653418),(687,4501469454986473979918),(688,13429720619805338624043),(690,3514653),(691,3383583),(695,3514655),(696,409860003831472150),(697,14499591230488700059682),(698,14647165183078376472610),(699,1657451120534847536),(700,14610375311811408511034),(702,6420115523071837175840),(703,3186983),(706,30226134160178983339434018),(707,3186987),(708,468424944083402784),(711,3350827),(712,2629947),(713,183623744045070),(715,549474892358475808),(717,113813011087535),(718,968374537144442910),(719,549472143847800858),(720,34456821090472030252523530),(721,14351864159359312584731),(722,3383607),(724,128657491189824),(726,118209782145054),(727,3547447),(728,3383611),(729,1058470171944542378),(730,1040432681274695830),(731,14430101663),(732,13208332681418425950255),(733,247606446115877198397983440924),(734,16443400371),(740,3547457),(741,3187043),(743,11806704430571753766944),(744,14429634631),(745,222657816133698),(746,224307083575362),(747,3187015),(749,549474892694093855),(750,129206509478058),(751,3187019),(752,3219787),(753,1876182),(755,3984857051327128535054),(758,3481935),(759,3514703),(761,16309248215),(763,3318099),(766,3514715),(767,11806970149549589790752),(768,932341891298746414),(772,486445940535320608),(773,3252579),(775,1062978719374221482),(776,11806208973589243494429),(777,1657451112078770224),(778,549957784213780339210772401837230210220066),(780,19647110820264355939172366),(781,12322906976431257542670),(782,8043618172539943247899),(785,113254932553775),(786,3416427),(787,3481963),(788,128655343706179),(789,1044962121573015718),(790,1504253408134668358),(795,8670956117324985655441),(796,927827290380279867),(797,96218407903247),(799,3416435),(800,3449203),(801,73450766964291902170104012),(802,4501487472134567878682),(803,8043618185727237677083),(805,157786093248544),(807,114363102445719),(808,3449191),(809,463921344456032288),(810,1558295504352665629),(811,108202698242202386500796492),(812,124807254859944),(813,23879015370781403396653070),(814,1589806406348177440),(815,2914918847612801171470),(816,8634112156672665083962),(817,100066161795102),(818,549474892694028320),(819,10884029392041627942946),(820,23878683266345928245895190),(821,8634112154473641828406),(822,3984857043629607616544),(823,6774587281134452686847063630594114),(824,3407994),(829,968375087236767897),(835,3539066),(838,810742502202146832),(844,8966176092744169619654),(857,1089973376687399065),(863,1053962173465026702),(868,8634058125026035843231),(884,91277847448039477437923375),(890,11585073225236054728730),(896,1094503917571096746),(897,109412288162616966606446603),(900,27716902971),(901,549472143847866394),(902,517972787932479526),(903,15089733922307694649371),(904,1693410638590050357),(905,117269494144196338226946082),(906,14430101654),(954,549474892694093856),(962,1171520),(973,133605361377478),(974,6826119560573618430016),(975,13208386729563971313711),(977,183623744045126),(978,196819561537571),(979,71032730740451889146880014),(980,14430027929),(981,119859250684011),(982,113812742193227),(983,1360112928807968785),(984,3383655),(985,968370688653205649),(986,15503908887),(987,15436284009),(988,8929061886975671803965),(989,1058459725644046478),(990,960671695881713977011655163933),(991,67077122310214),(992,549497984988561450),(993,104576584812092059776671775),(994,3449209),(995,549502383035138098),(996,6973711533054328791094),(997,3088753),(1000,1761423),(1001,14430109903),(1002,67077189271600),(1003,3383599),(1004,549465545972727846),(1005,120410080764061),(1006,1058466873409683663),(1007,55011954513067812361338910),(1008,113813011087511),(1009,8597025012095827361942),(1010,16309330098),(1012,3481959),(1014,981835852097880092),(1015,114363102445735),(1016,213311967297602),(1017,12765561280205473407007),(1019,1396146124410445865),(1020,127008023134415),(1021,3547423),(1022,184175177629744),(1023,67077122162736),(1024,1058448728514674830),(1026,11142297321521979711530),(1027,101167352111254),(1028,93469830922286),(1029,1094478076094898346),(1030,1441187618644942880),(1031,113811266068646),(1032,96722109187342873920225336),(1033,108205613165563492789141574),(1034,1695927),(1035,118211594543287),(1037,11142315338119512449038),(1038,202315508686896),(1039,1855527031304224800),(1040,127558852591791),(1041,4501415422235299274771),(1042,968374535870169230),(1043,1396151622304153638),(1044,118211527385238),(1045,486445391182159942),(1046,14508844018487257410519054),(1047,102816283074587),(1048,1044962122311065775),(1049,851230361647308827),(1050,102816283861146),(1051,9003042556544374202491),(1052,13825089600),(1053,3514721),(1054,3394556729671006150688),(1055,117570471175457090184601610),(1056,2744623),(1057,129207314809039),(1058,120410416455834),(1059,3481903),(1060,2398328957002448109582),(1061,19647110851799450076315670),(1062,195611453197918226425913270294),(1063,2547999),(1064,549474892425592864),(1065,4501469454986541129742),(1066,62266099888726869050392598),(1067,3547439),(1068,117581244339748101895807014),(1069,1040432131183337622),(1070,125359158419656),(1071,549474892425584672),(1072,117659825176744),(1073,986391133402873998),(1074,12148154512),(1075,1062978718233223343),(1076,932341340804694166),(1077,1094504467595583658),(1078,19647258394225192422604814),(1079,3383631),(1080,66196436616743308373516302),(1081,3416411),(1082,968388282987126926),(1083,549483139366772768),(1084,927828388952268815),(1085,128657491705979),(1086,197367639392326),(1087,1044962120432017583),(1088,1040432130981970062),(1089,196819494158374),(1090,549489187485909018),(1091,8670987648569691291822),(1092,8633787858466026315806),(1093,116560246309013),(1094,210),(1095,11806735945873540644896),(1096,2398328957001978265617),(1097,4501361355949959462929),(1098,3481969),(1100,118211460325521),(1101,968361341596418201),(1102,819741997962543137),(1103,1053962723422486682),(1104,3837283091039662637073),(1105,8486484158686758821927),(1106,3039543),(1107,103366643761203),(1108,93698687838114343968661542),(1109,118211393175694),(1110,102816753819802),(1111,127008023060630),(1112,222657145102354),(1113,1099011915513651410),(1114,122406174417886809864421391),(1115,14508844018487257410486286),(1116,11142315338119445266446),(1117,143),(1118,19647258394225192691040270),(1119,1053944579131490446),(1120,2089335797133173826439968242941962),(1122,125908511481958),(1123,19949416053143706691321866),(1124,1630431714076123171),(1125,1089970077414260850),(1127,129206173704365),(1130,1058466322848465038),(1131,2211045120312310265058777574506530),(1132,96218006151321),(1135,202317052108817),(1136,1094498968359354550),(1137,1053962173465280654),(1138,96218408665131),(1140,1058448728581857422),(1142,11812593834),(1143,119860592590929),(1145,120409073909919),(1146,111830139837875022511693879),(1147,1026941125658230984),(1148,102816149790893),(1149,19647258430258388293386262),(1150,842269349196808334),(1152,133605092925618),(1153,810742502202261534),(1154,986391134678106271),(1155,11031603344631304355874),(1156,54980816502855),(1157,73450656103665879947215002),(1158,1441187618913452079),(1160,118211393167510),(1163,14430126247),(1164,936862535503962271),(1167,549502933931802674),(1168,118211594543254),(1171,1053968764360220736),(1172,932356186829086879),(1173,127248408100490533937799206),(1174,1094477526070509718),(1176,1094477526070542490),(1177,98967590600768),(1178,100617260753049),(1179,113260301525022),(1180,133605361377430),(1181,1058466322915647686),(1182,6715398548333900587023),(1184,856725236208822013031818412063),(1185,10551893412126692425745),(1186,549474892626919453),(1189,120960976576539),(1190,986391685037965471),(1191,549474892694020128),(1192,517946946456313882),(1193,68916704768358342830153928),(1194,1094490172064940138),(1195,129207784661197),(1196,129207784562893),(1197,936862535235395729),(1198,788217356233130129),(1199,936862535235256395),(1201,113261912137782),(1202,102815746965565),(1203,202317388120143),(1204,196819494387782),(1206,12282306713),(1207,819740898450939932),(1209,1094492921246490777),(1210,856725237389638830773229846554),(1211,1761490),(1213,1657384041802375215),(1216,8670996659617572446408),(1219,127007485984943),(1220,1892581),(1221,127008761307311),(1222,15503999081),(1223,120409073991837),(1224,8486322008206566809616),(1225,100616052662417),(1226,118208238706833),(1228,414374601393692689),(1229,8707921672962785788108),(1230,1058448728514674833),(1231,1058449279075868826),(1233,10551893420373096783894),(1234,14430027799),(1235,100617059385495),(1236,2941275),(1237,12765845024025569017930),(1238,1089990971021205705),(1240,990912328102273183),(1241,2842746),(1242,1094498968963571890),(1243,8670987648019868508330),(1245,569514684466311558502000484394),(1246,3837283091039662768160),(1248,1089998118048161993),(1249,113811198918822),(1250,13825605713),(1251,96768432914478),(1252,125359158263965),(1253,13651612998738408783922),(1254,2744641),(1255,13356171447),(1256,13355992207350704087117),(1257,96768164479022),(1258,8929287102147990094003),(1259,14429085719),(1260,15089887047994768236578),(1261,130305953980587),(1262,118210788843673),(1264,8670987648019868377263),(1265,127008023134391),(1266,127008022855855),(1267,15503909014),(1268,121508585685146),(1270,133053592027315),(1271,1089973926376063130),(1272,14430052502),(1273,8929278094399113904282),(1274,824258249557745814),(1275,93696289446160275668918294),(1276,11806956639297712128032),(1277,14430052505),(1278,226504563097632),(1279,1094477526137757862),(1280,15503909023),(1281,111830139842387967987900435),(1282,14430101687),(1283,118209245339802),(1284,1089973376687325334),(1285,12322785372643577421855),(1286,15503909047),(1290,13577844094016214917191),(1291,819754099772031030),(1293,71946493676246668789299004826024402958),(1295,986391685037899935),(1296,9003105606939157643476),(1297,133603213639863),(1298,1585317101915709472),(1299,1035947773545898086),(1303,1040428282691272873),(1304,1612345298024587305),(1305,1062970472500002995),(1306,11437499272096421175334),(1308,113810125045910),(1309,14430101585),(1310,10551947455322220896270),(1312,10671571086),(1313,127008023109782),(1315,1094503917571063974),(1316,1094503917638443174),(1320,10671562897),(1321,134156257820765),(1323,121510666354899),(1325,8929070911222122463386),(1327,129207784399021),(1328,129207784300717),(1329,10551803340134145040398),(1330,1761447),(1332,118209245347999),(1333,14429773974),(1335,118209782366383),(1336,968376735967207581),(1337,193520221151264),(1339,102816485359786),(1340,7600878300365559554063),(1341,1058470170803527855),(1342,121510397894811),(1343,100065759207481),(1344,127008761053359),(1345,96768768680081),(1347,10201014327),(1348,1657384043412987951),(1350,12064621012759039246370),(1352,837748703783444496),(1354,13355929156955920621615),(1356,1058472916629209118),(1358,128104850071694),(1360,10738720922),(1361,28723593247),(1362,1072111387911702669827462397966),(1364,8377647825138995449960361045000223),(1366,14430126223),(1367,1089973376687399062),(1369,13208386729564038815782),(1370,16241279009),(1372,127008760987814),(1373,824246153520562329),(1374,8707921672960638042284),(1376,101167352111263),(1377,133056342933609),(1378,2351226),(1380,129205167063215),(1384,8412557571359201657000),(1386,206715971493944),(1387,1099011914909573335),(1388,1012721392766666868564733173774),(1393,73146838206245638688153714),(1394,8412557571909225906326),(1397,12349530255),(1401,120410617364555),(1402,1040432681274720431),(1403,819734301381173264),(1404,118209849516198),(1405,11437499272096421175318),(1406,8375664084311025746090),(1407,927820692370874383),(1408,102816485359770),(1410,927840490828922958),(1411,8486430115490425069607),(1413,15503909017),(1414,8486484121854260568154),(1416,128655343706227),(1417,8633913996085943459883),(1419,1035911480870297639),(1421,1035926881885814886),(1424,4501487471584208085018),(1425,411077715929231053555777641852316439298066),(1426,127005942538393),(1428,1094503914618151085),(1429,747680011046158407),(1430,1441187618913378336),(1432,101716705263788),(1434,11142761248908380553254),(1435,35365286531772409492938786),(1436,35365286531772410096918562),(1438,3383418),(1440,1837523629790216221),(1441,11806208971939774726173),(1442,599234011744941140361359196274),(1443,995415378846384284),(1445,24181431311140196295327758),(1446,102815075917981),(1449,8117382631936224346265),(1450,511822898926746058105587992600947309428764),(1451,12215058489),(1452,3039354),(1456,747805852612901954708832616486),(1457,968376734893449369),(1459,927841584031473721),(1460,127008761110703),(1461,6715425585332478287929),(1462,127558852731055),(1464,14942272563558670942235),(1465,10604478497),(1466,119857237172288),(1467,102262836715584),(1468,1026919682966642856),(1469,108203104088588605979025455),(1473,13872987473606244515896),(1474,102264782938227),(1475,1053944577990287390),(1478,1053944579600900150),(1479,7600896314764337471503),(1480,1089973375009251358),(1481,1288061931101593622),(1482,981886983952359454),(1485,10604445729),(1486,86871619674145),(1487,119859250921595),(1489,981886985562972214),(1490,86871888822305),(1491,981883686357368922),(1492,3837283091039662759968),(1493,15435898944),(1494,3022970),(1495,86871620321313),(1497,91281943089141334170525734),(1499,113261912113209),(1500,196825936879714),(1501,981897980947685454),(1503,1040455771018895529),(1506,183623744012302),(1507,9664077871),(1510,981886983012835344),(1511,1040455771018879144),(1512,14428987415),(1513,549483139366780960),(1515,9003065071243036688555),(1516,68916852360328629752225946),(1517,57128054056024804384047118),(1522,119859250683968),(1523,927843786075037774),(1524,113260301500449),(1525,120410617389210),(1526,126454441230369),(1527,513465338672283671),(1528,1666398940054568995),(1529,127558852329543),(1532,83572547919905),(1533,10470162465),(1534,15369224225),(1536,8080642281021287686286),(1539,968370137823649937),(1540,113810192195737),(1541,1914087021539237905),(1543,837748699890663473),(1544,118211392823450),(1545,193520220766225),(1546,96722736381154319414001696),(1547,856691383666178439769074589722),(1548,127007485976746),(1550,119857371365409),(1551,1058467422225785007),(1552,1053921484755968033),(1553,128653464518689),(1554,1441187618577834016),(1555,10551893430268634284049),(1557,118208238706838),(1559,2744442),(1560,7305658334849832984718),(1563,6715299457048141774870),(1564,104576584884154602153959450),(1565,1612415117013073984),(1567,1040455771018879146),(1571,5829720597236304576542),(1573,4501523500381562552346),(1574,1360122824748253222),(1576,123616354697178089867583522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97c12282a310a1 0x42c0448ac30246 0x15bc35783730dce 0xb8c17087b90f8a) (w 0x167c24d82cd09ee 0x1d4c3cb82b10f22 0x82c11a84848127 0x225428d82c509a2)) (q (w 0x16fc2e285670b62 0x12cc14e84bb060a 0xd84561872d007a 0x640048517102a) (w 0x113c04287530126 0x2b8a01ec06f0f2e 0xaec0ce4093854e 0xb7c061806f0032))) (q (q (w 0x89c11488ca81f7 0x99442d412380de 0x52c4ca877c82c3 0x12c411854082cf) (w 0x147c2f6834d0c36 0x220c3cb419d8baa 0x126c328877d0666 0x152c20b819d0ee2)) (q (w 0x1bfc3b18791156a 0x82c0b788e30642 0x1e640ce877107e2 0x106436581670dce) (w 0x1e4455a854b082e 0x17c03786ff0ec6 0x1bfc3cc819d0ee2 0x105c03787910ec6)))) (q (q (q (w 0x106436581670dce 0xf20cecab50a96 0x6c43a080db0432 0x2ad402f820911d2) (w 0xdbc2cf403d80de 0x6c40e5874101b6 0xfe42c941e380de 0x78c104803f023a)) (q (w 0x1b9c0ce803d0ee2 0x147c2f6806f02ce 0x106436584f70ade 0x3e201ecab50a96) (w 0xf601e8693156a 0x259a07cc1b10409 0x12f431689d108ce 0xe3c1ea83ec82cf))) (q (q (w 0x2ad424a846d0642 0x1d041bd86e6833b 0xfb404f837d0152 0x1fc40ce87a30642) (w 0x1e5c561816712ce 0x19443c887630dfe 0x17b459e86330936 0x13dc2b7851f0c4e)) (q (w 0x2ad4357877d0a96 0x1df43cc806f13ca 0x57c1508b4282cf 0x88c25e85d3083a) (w 0x2b0c3a984cf043e 0x59c3b881a300fa 0x1e443b186ff0efa 0x152c59e86330b7e))))) (q (q (q (q (w 0x1e64228803d156a 0x10ec10c8796807b 0x2cf431987910ec6 0x2ad42a5803d0922) (w 0xfb400a8292807b 0x1cb414b80af00fb 0xf410781a710a2 0x1d4c55a86af0efa)) (q (w 0x69c403872c807b 0x2ad4428829700de 0x1acc357416786fa 0x59c0d3872d033b) (w 0x1aba0b3cab500de 0xfb44e788f90126 0xdf40b3820f00de 0x67403740938efa))) (q (q (w 0x133412f40938126 0xa7418284cd0e22 0x1f1455a80930e5a 0xf459e85bf0936) (w 0xc9201ec75302ce 0x10ec3f8866f0bae 0x225441d83850836 0x16fc2e285c710de)) (q (w 0x19ec39640938756 0x184414b829d0d5e 0x1ba0b3cab500de 0x24445a2419d930e) (w 0x241b0819d089e 0x1dc4037809d0032 0xec36581670126 0x2ad43c887630e82)))) (q (q (q (w 0x241f880190922 0x645648753007a 0x59e3be806f007a 0x6760b382f10245) (w 0x58e0f681630461 0x12ec43783cf10cd 0x1d4c01f866d103e 0x1bc0b188cb0656)) (q (w 0x83c01e8019156a 0xeac0ce81ed05be 0x3064227416382ce 0x58c3b8836114f6) (w 0xf400c81cb0012 0x106c251416380de 0x1b9c06182b10a52 0x39c36581cb143e))) (q (q (w 0x1bc00c8163133e 0x10da0cec03d0012 0x1a4c3a9899d02de 0x83c00c8ab500de) (w 0xd8419a859a83c7 0x9240f1872c840b 0x1dc40ce86930246 0xb5c119877d040a)) (q (w 0x6403781cb02c6 0x48e0b3803d0012 0x59c1078ab50779 0x1d8c07d809302c7) (w 0x642488ab50f22 0xec365800907e2 0x24a07dc03d0246 0x124455a87910ec6)))))) (q (q (q (q (q (w 0x1b2c00483f10032 0x67601e81230076 0x3ec0b182b90109 0x1d040b3803d156a) (w 0xef207dc19d0246 0x113c28e85670b7e 0x2140d882b90972 0x59c1078ab50192)) (q (w 0x48c01d86cb0e82 0x1dc4004801906c2 0x270a0b1c03d01f6 0x104c04281b1002a) (w 0x58c37380671252 0x1b2c07d877106c2 0x59c09187410076 0x1bc01e80190012))) (q (q (w 0x67c23e403d956a 0x7b457e406f8352 0x1dd4159848a810b 0x21416b40fb8a62) (w 0x2160c5820715ea 0x11f41c984810ff9 0xd14340800f075e 0x69456888cf044e)) (q (w 0x83c400803f0e9a 0x62c4e18745040e 0x62c4008aeb0396 0x48c4d3885a8247) (w 0x2ac34f41238396 0x30bc1ac416390b6 0x48c359869e82cf 0x7bc43541238e0a)))) (q (q (q (w 0x2a040d48b791266 0x1d34524844b0496 0xfaa0b1c1630316 0x58c091419d88ea) (w 0x95455c41238e0a 0x1c1409184510316 0x1f8c5df809c82c7 0x1d340b181c515a2)) (q (w 0x48c22888310316 0x6ac57a41638e0a 0x62c091845102c6 0x114461f41638e0a) (w 0x58e38281630246 0x1d1a0cfc0650e09 0x216c43f84ef033a 0x1c1404e8a81001e))) (q (q (w 0x2eb4163419d82c6 0x59a0f1c6810902 0x78c43f81678642 0x8c40f6880b03ce) (w 0x48c1078201034a 0x67c3a2870502c6 0x224a0cec19d0d02 0x27fc04f81e70732)) (q (w 0x18436a819d0b6a 0x1c140c5819f0e8a 0x67634081630246 0x59c3a283330e8d) (w 0x69443f89ff03ce 0x58c09182310352 0x82c44081e50d02 0x48e382818b033a))))) (q (q (q (q (w 0x1e720b3c0450e89 0xccc0b3419d834a 0x6a405a887f0daa 0x62c01f820b0512) (w 0x24cc1258a6e82cf 0x82c0f2874702ce 0x1a04091803f1102 0x48e0b187050316)) (q (w 0x92c57a819d0d3d 0x1c1411382291266 0x48c194812302c6 0x34435c41238e0a) (w 0x59e1a282bc81a3 0x1fa455984c90fb1 0x30bc1c8419d8a3e 0x78e523803c833f))) (q (q (w 0x2e720f2c4170fe1 0x1a9409a8bf9132a 0x7be4da803c83cf 0x8f4625894b123d) (w 0x19f4022871e840b 0x8262f88394808b 0x8665828403174d 0x12cc25a8345020d)) (q (w 0xd3446387c0820f 0x8d61ce84f68463 0x91636a83ef188d 0x13c11a425f8cc6) (w 0xa260f3869e846b 0xf215cc9690e79 0xf4401e42c590d6 0x92e125803c858f)))) (q (q (q (w 0xf2126c24d0079 0x13c401e42f189e6 0xc5e27a803c85f7 0x1412199c44b0079) (w 0x135c228435989ae 0xdce275803c86df 0x94a1bdc4ef0079 0x135c1eb425389ae)) (q (w 0xe7627f803c86fb 0xf200fc01f0079 0x13b401e43bd879a 0x93e127803c879b) (w 0xf21e7c4d7089d 0x255401e43d1925a 0xf5e1f9803c87ab 0x27021edc9730079))) (q (q (w 0x1e6c01e43ef89ae 0xfe626b89ac87e7 0xf2209ca210079 0xffc01e441b8d32) (w 0x9ae135803c87ff 0x296a225c4d71411 0x17cc01e444f89ae 0x119e56b803c88a3)) (q (w 0xf223aca230079 0x27fc01e44859016 0x128e470803c892b 0xf2275c9390079) (w 0xf4c01e4347868e 0x13b6380803c87a7 0xf2277c8b30079 0x135c5c844f19202))))))) (q (q (q (q (q (q (w 0x95626b825489e7 0xf2012c0250079 0x2ca401e44f59216 0x141626b89ec89ff) (w 0xf228bc6430079 0x24c401e451b9256 0x14a626b89f28a3b 0xf229ac4d713a9)) (q (w 0x135c24c455d9492 0xd9e1b3803c8933 0xf20e6c4d70399 0x135c4f7426d84da) (w 0x2626b80088ac7 0xf200cc4d70031 0x3401e44fd89fa 0x15a63f2803c801b))) (q (q (w 0x49a1d6c3ad0079 0x61c01e412789ae 0x102626b8408830f 0xf201dc4d70075) (w 0x135c274428d851a 0x5fe0bf803c89d3 0x2aba086c10d0079 0x3d401e457b89ae)) (q (w 0xf629e803c81eb 0x1a020b1c4d702c5 0xa745d144d795ee 0x156605985588a7b) (w 0x148632c852105e1 0x22322ccc1a716e9 0x1d241c3859b8786 0x167c08781a68b3f)))) (q (q (q (w 0x83c08780c30b32 0x1a4532820b1002 0x4d450380e914e2 0x156403080b30262) (w 0x166622184028ab3 0x167e3a787490e8a 0x21422d8c2c7113d 0x110c0e945c194fe)) (q (w 0x1db43b781d38a3e 0x156c58684a68b9b 0x2aca253c51f0c4e 0x79c499455b8906) (w 0x1d445bd871a8be7 0x8f459045f98e9e 0x183e261860e8c0f 0xc1c26982ed0911))) (q (q (w 0x18c610d871a8c37 0x190e034889d0e35 0x192639781450d6d 0x1d22336c04310a5) (w 0x5ec13f40d181a2 0x1c8c15686d08cdf 0x27c552467b8e32 0x1a6614e83048d27)) (q (w 0xc0a357c2df1299 0x20da359c6870b92 0x12ca365c46308ba 0x1b3e230845d06c2) (w 0x118c373c46710c1 0x11740b4816b02ca 0x13c60086e08dff 0x4ac10d8107007e))))) (q (q (q (q (w 0x24cc230845d04e6 0xeac0b4816b02ca 0x722083c6cf0ed6 0x6c4241880510ae) (w 0x2c6c0bb84b516d6 0x178c08387271312 0x9cc095821b0dfe 0x594499846108ba)) (q (w 0x1b9a083c16902d6 0x118c22e810709d2 0x41e0b4816b02ca 0xb5409a8aa117f9) (w 0x86c0bb84b5086e 0x2624119812b1636 0x1b2c2b482730e4e 0x117408380090a02))) (q (q (w 0x5ac0b2893308c2 0x119c2f1410782d2 0x11742318019085a 0x9442b44107820e) (w 0x2aec35441c982d6 0x8f40618bfd0e4e 0x10d432286650d8a 0x5ac0b28933128a)) (q (w 0x10b6095810702d2 0x117423d816f0fb1 0x24cc10d810708be 0x10de0b4816b02ca) (w 0x10940af8b710f01 0xb8c36281730a5a 0x2c843ec82df05c2 0x10dc58d8435128a)))) (q (q (q (w 0x117455e878f0372 0x1be4230845308c6 0x8cc39d81070eba 0x24cc095821b0ad2) (w 0x10de0b4816b02ca 0x28143e8899b117d 0xc6c23184130312 0x72422e8461063a)) (q (w 0x11740b584370dce 0x7260b4846302ca 0x24ca18dc0b70af5 0x5a40b581650eea) (w 0x16142a5431d820e 0x14b420a81a70827 0x118c18e82df05c2 0x1d7437c846108a6))) (q (q (w 0x5ac4998b6b020e 0xc760b4827702ca 0x2ff42f98c070d19 0x5ac0b28933028e) (w 0xc6c393443782d2 0x1cec3bb8437063a 0x2814393431d8392 0x1f6431281770432)) (q (w 0x86c08384430ce2 0x5a40b581651266 0x8663bb812b0372 0xeac62688410721) (w 0x11e43b5816f0642 0x8643c588c508f6 0x24cc22f845d0f02 0x6e40b4816b02ca)))))) (q (q (q (q (q (w 0x14b210cc7770256 0x10b436282df084a 0x86c3c78219128a 0x117418e812b157a) (w 0x594499846108c6 0x1cec083816902d6 0x2d8c36241c98392 0x24cc0a28bfd0d52)) (q (w 0x7240b4816b02ca 0xe1451d876a8433 0x240c551883b14e6 0x5ac0b281070ab2) (w 0x72610c81c902d2 0x83c14b84c116d5 0x65c16f83070eea 0x24cc10c81c9082a))) (q (q (w 0x16fc0b4816b02ca 0x2daa0cbc107167a 0x217c539876b140a 0x5a40b581651266) (w 0x4ac59e86030432 0xb7c5298107032e 0x8640cb812b129e 0x594499846108c6)) (q (w 0x2184083816902d6 0x41e0b2816b02d2 0x10120b2c21d0cd9 0x217c39740438086) (w 0x5ae31984d482d3 0x3fa0c1c21d0305 0x65e08381b3077a 0x1a24451813d0305)))) (q (q (q (w 0x7c17841838dba 0x86605681b28393 0x2ebc34e85710305 0x297c0b641838d2e) (w 0xd1c11682ab035e 0xb5a18ec1070306 0x8b415581af0cb2 0xc740c184b106f6)) (q (w 0x1c0cb809f0256 0xcfc1d1801103c6 0xf8c0058379063e 0x205410c87d3077a) (w 0x270a003c1070366 0x9440e441838962 0x60c407849110ca 0x2c1d18011032e))) (q (q (w 0x1c1dd81b307c6 0x2bec3684007902a 0xeec34e8b570ae2 0x217c34f4183813e) (w 0x16bc0c1812b16ae 0x86400486a70d0e 0x2e6a003c007102a 0x1e0d98007015a)) (q (w 0xf8c003800b11a9 0xf8c3f040078366 0x156c34841838366 0x6424d865102ca) (w 0x4f4021416582ee 0x24f420240438d1e 0x10c0568165175e 0x10e00c809f0256))))) (q (q (q (q (w 0x9c12e808d0485 0x14c427084e7057a 0x190c395866b080a 0x126c32086eb0e3a) (w 0x23600c86710c4a 0xeca09ec8e50955 0x1d8434880e10a82 0x56411f823d027a)) (q (w 0x180c27084e708b6 0x189424d8641167a 0x1aaa09ec0190ce2 0x4f435681598886) (w 0x2ebc2028531004e 0xdbc0e8809f015a 0x2c021808d0032 0xd141f883c3013e))) (q (q (w 0xdbc0c1801103a2 0x6cc1638815000e 0x10c2a2864e8087 0x41c0d983cb07c6) (w 0x6c42b186d28087 0x189427384ab047a 0x126c33888890c82 0x10c36886e50dc6)) (q (w 0xd14205801103a2 0xb1c00c836f0306 0x1c0d988150786 0xf8c00588e28023) (w 0x1e00381b30022 0x1cba005c03f11c5 0x198c42f40118eea 0x2cc00340438daa)))) (q (q (q (w 0x8cc17840078366 0x4f61f181b2811b 0xc64211837d0049 0x60e083831e82cb) (w 0x254a0cbc10710b9 0x41c0b641c9820e 0x746083841a82db 0x23da10cc1071391)) (q (w 0x41c1db4243820e 0xaf60838ad084bb 0x2f6218cc10715c9 0x41c27a431d820e) (w 0xcfe0838516863f 0x15121bcc10716f1 0x41c4c043a3820e 0x3fe08380fe8767))) (q (q (w 0xcea04ac1070129 0x41c0ff433b820e 0x14cc17387bc820f 0x8f406780cd086a) (w 0x2142067c1710c0e 0x6e43e041ff84f6 0x18a4188830d0256 0x290a1dbc7310922)) (q (w 0x23d2205c7f9000e 0x106e18783110a26 0x1464187830d0f85 0x10b609f86d68847) (w 0x1d0c406813511e6 0x1d545218756886f 0x27c186830b0f46 0x8cc2d2886f0502)))))))) (q (q (q (q (q (q (q (w 0x114c2df843688a7 0x10de00e8743053a 0x11cc31085af104d 0xc2c21b875f02ee) (w 0x7411987430622 0x10de28a87590922 0x1176188830b0b71 0x1d6222fc8a7104d)) (q (w 0xc3450f8aa11356 0x1acc16f842d061e 0x6c42cb829d026a 0xc3427b87c10bfa) (w 0x10dc3a1821b0622 0x10de2058754885b 0x1a8436b8c090ea9 0xc34185813f0f46))) (q (q (w 0x147c2cb85ed026a 0xfc19d875488c3 0x1f5c43781f90f46 0x6c409a83090b7e) (w 0xc2c50f88f301d2 0x1d7a231c21b061a 0x1d5c22e87550816 0x16fc43787b10252)) (q (w 0x118c36b813f0612 0xc3418584610012 0x1d5a230c29d0436 0xc341858129086e) (w 0x1ec422e875f10de 0x1b5c5008756886f 0x1ec422e875f086e 0x118416f83030b7e)))) (q (q (q (w 0x1d843a1821b053a 0x22a221bc707085a 0x16bc486880505be 0x25a431085c910ae) (w 0x86c188830b02ee 0x1f2c2864461853a 0x14ec240826309a2 0x1d6c0b781710aba)) (q (w 0x263426841718de2 0x86c22f85ab112a 0x1d7c16284bb0666 0x161c0b8870708c2) (w 0x75c16281c30976 0x86c15880010362 0x1d84230875f053a 0x1432000c2df0e0e))) (q (q (w 0x8cc17884f9131a 0x151c3e2833304fe 0x120421e84d482e3 0x18cc0b8816f0aba) (w 0x1a8221ec5950fae 0x13e4277813d0182 0x4f609a87c50a1a 0xe94035807f0d05)) (q (w 0x6a409e863509aa 0x2ae40d58481035a 0x5bc01f81e30aba 0x421e81f703f2) (w 0x1d7c199829d0436 0x4d43b0870708c2 0x12040d6813c8003 0x5bc0f1855d0356))))) (q (q (q (q (w 0x418185c302e2 0x1d7c199829d0436 0x63b0870708c2 0x143427c845305e1) (w 0x12bc178406b8666 0x9fc0d88233058a 0x12042ae816f189a 0x1f5c2d287c500d6)) (q (w 0x418485bf0b86 0xa74230875f0666 0x10b43b087430436 0x1172000c4370e0e) (w 0x17b43d1406b90fa 0x1d6428c851f027b 0x1d7a0b8c30d0616 0x5c4135833300d6))) (q (q (w 0x1c1c13b830d0616 0x41db87610e62 0x106c2898b5880d7 0x4398806b02e3) (w 0x5c60b8873080d7 0x1ac3ab41a98002 0x26604c824280d7 0x1d6402e82c706c2)) (q (w 0x147c46f85190d06 0x11743d887e90c66 0x1d843ab8a010ebe 0x1cc438383b70352) (w 0x17603587550002 0xb1c1b083ff0485 0x17f421187590357 0x102c3af845d0c3e)))) (q (q (q (w 0xedc0d487610eae 0x1ac3aa805d0dae 0x638380010e62 0x1d6428c89b30845) (w 0x1c5202ec7310356 0x176000805d0776 0x1f4419a845111c5 0x16dc36b405d80ba)) (q (w 0x29ea02ec75700ba 0x1efc00c800906c2 0x5c400083110616 0x1763af805d079e) (w 0xc2c035c87d12d1 0x1d543af8311061a 0x273460a405d80ba 0x1d0c09f829d0f46))) (q (q (w 0xc2c3ab85590dae 0x144c3988019061a 0x30643aa41a98002 0x1cc40e581a903c7) (w 0x17400085130032 0x297c08a816c8353 0x45619981cb068e 0x14643ac826b0ead)) (q (w 0x9dc19981150e62 0xe6432d41158002 0x1b5c106803f00ae 0x227c06180e905aa) (w 0xc2c0c6830106f6 0x419b8755061a 0x18a400e85150eb2 0x1740d481150ec2)))))) (q (q (q (q (q (w 0x6a63d181e2822b 0x30620f1c11509ed 0x6c460c41f78396 0xc340fb87610f82) (w 0x408a805d0622 0x1e8c3aa417182e2 0xc34185817103ef 0x20b8c1e30bde)) (q (w 0x1740b883331316 0x17bc186830b03ee 0x6c40d4417183c6 0x17bc0b887610f82) (w 0xc2c02e811503c6 0x60008311061a 0x19444b489e30ebd 0xc3418587a30bd6))) (q (q (w 0xb1c000871d0622 0x205c3aa405d8eae 0x1c743ab82c700ba 0x2dc38e405d8002) (w 0xf4208ac7570002 0x438e8115031e 0x5c4035875e82e3 0xd9c188830d0616)) (q (w 0x131a035c0010e3a 0x1d0c187830d027e 0x1ac398805d0eb2 0x5c403186d682e3) (w 0x25a2031c755007e 0x30c3af84011352 0xc2c05a88251486 0x1c741878311061a)))) (q (q (q (w 0x1ac39885190002 0x1d5c3aa805d0eb2 0x2dc521406380c6 0x17ec3f489690ebe) (w 0x1d5c03186d70846 0x1c74188830b0eaa 0x1cc402e87590002 0x4f42fd406380d6)) (q (w 0x1d64186830b0846 0x18c035873100ba 0x30c4128756827b 0x1e8c2f488730802) (w 0x1464187830d0616 0x1743ac806b0e62 0x1c7409e86d700c6 0x1464617413d8002))) (q (q (w 0x1743ac806b0e62 0x18c09e803f072e 0x112a02ec30d0616 0x2d402e80e314d6) (w 0x1a82031c0010e3a 0x18e3ab80631136 0x17418783110f8d 0xeac01a868280d7)) (q (w 0xfc02a821b0f46 0x3a42ac88250e0e 0x143c00487550e62 0xc3418588150a26) (w 0x1743a186f10eb6 0x1ac3ab80010e3a 0xd603186bb0466 0xc1400486af0e61))))) (q (q (q (q (w 0x1fa42e4851f0c22 0xc4418584730c42 0x5b209ec05d0e86 0x3a44a68b0105e6) (w 0x17428980090e62 0x5c442f874282e3 0x4f43af885b0e0e 0xa5414b81a102de)) (q (w 0x1d5c05a80350522 0x1d0c03186bb028a 0x20aa01ac0010e3a 0xc4418582730976) (w 0x1c7440a87550032 0x17428987310002 0x17c410d8aa480c7 0x18c383804f0252))) (q (q (w 0xc3418588150eaa 0x1d0c01a86d7027e 0x1d7c1e780010e3a 0x204a01ac11500ba) (w 0x1ac24d82330ca2 0xc2c3af8115006a 0xd6000871d0622 0x1c7402eca0d0365)) (q (w 0x46a000c0350002 0x17243fd83090c76 0x12c06c811c806b 0x124449387c080c7) (w 0x89409d885080d7 0xc841e183ea822b 0x81a09dc46d09ce 0x640e58a61080e)))) (q (q (q (w 0xa2c4b2413d879e 0x16fc1478293060e 0x47430c8567052e 0x2004103803f041e) (w 0x62c0f881230396 0x15b42408c0a828b 0x2a441908c2708fa 0x62c0a2822f17ce)) (q (w 0x205428981170246 0x140a0a2c01903e2 0x2a441128c27075e 0x5c640a8b7717ce) (w 0x5c40c483bb0279 0x6244ce8019028a 0x2dc0d9413d8032 0x4f609e81458af6))) (q (q (w 0x186a0b8c0af0895 0x1adc08983ab0436 0x1ce4376850f0076 0x22542df80010a26) (w 0x2e3c08e856d0ace 0x144c08b8b7717ce 0x4f609e812b102a 0x1f142a389f70a19)) (q (w 0x6a61d383848343 0x60a0e5c9fb0391 0x15409941e38796 0x20320fbc0b300ab) (w 0x3ac208422f8126 0x8ae1158b0681d7 0xd7c4f881c907d1 0x72600c800906c2))))))) (q (q (q (q (q (q (w 0x1b7c36c8663045d 0x6b400b422f8002 0x1032121c33908fa 0xfb4291832f03c6) (w 0x90c1e789570966 0xfc0e4800914d6 0x13c35141c98032 0x2e941a08879045e)) (q (w 0x8be287851103c7 0x23541dd812b01ce 0x2cc056803f0026 0x2400c81c9016e) (w 0x6430780088487 0x2b405b822e851f 0x235405983bb0256 0x8be01f81c90026))) (q (q (w 0x62162c53505b1 0x8be17a8009045e 0x8bc16289db0ac5 0x4c46a80b70822) (w 0x136401f80190392 0x78a117c0090486 0xeec095822f084a 0x2cc05b850f0a22)) (q (w 0x72400988d5015a 0x2e1401f80090032 0x304a0e4c1c9015a 0x104a0a3c1470cba) (w 0x10640f1c00105fe 0x8be10f822305de 0x60a121c4fd021d 0xce40e842c5915e)))) (q (q (q (w 0xccc1eb82c5062a 0x4340e842438486 0x2edc42f410d8672 0x1ca41d587fe83a3) (w 0xb160e885970436 0x136000804d0a65 0x60a178c2f305b5 0x40f242ff86d2)) (q (w 0xa04427810a83cb 0x5b415e8a768607 0xc3619e862a8617 0x81a187cc2f1415) (w 0x8443ec43118962 0x428f88471172 0xcf61e189ca8423 0xa0dac0010369))) (q (q (w 0x429f40038002 0xe16000843a868f 0x174a1cbc0010839 0x43f843af8002) (w 0xfae00085d4876f 0x14ca189c0010625 0x429b44078002 0x104e000870e881b)) (q (w 0x230220dc001118d 0x4591441d8002 0x10b600088b48847 0x168a21bc001107d) (w 0x4244443b8002 0x114e0008b40887b 0x4e2070c00101c1 0x42d041398002))))) (q (q (q (q (w 0xce000803288bb 0x2aa222fc0011435 0x408c44618002 0x118e0008ad88233) (w 0x1552089c0010225 0x42a844678002 0x11e6000858488e7 0x24a0ccc0010331)) (q (w 0x411840938002 0x600080ce8463 0x33e095820f0415 0x2e223dc82f0ee9) (w 0x45c30e40b981e6 0x1b60a1806c8913 0x47418382b703f1 0x1a1c2b785c910ae))) (q (q (w 0x89457b414389ee 0x1a1c2e48665060a 0xc16163840e856f 0x1602183c3510e05) (w 0x14c20bcc1790626 0x14ea13cc70b04f2 0x4fc3694351880e 0xeac43844ab8e5e)) (q (w 0x12c604f8284895f 0x21420cec19d03a5 0x5842da41d3852e 0x1bd42c8869882c3) (w 0x131e21b81e48983 0x176c33285650331 0x32c0cccaa30a96 0x9ec23d811c8197)))) (q (q (q (w 0x13dc2b781ff00e2 0xe4c1b6854a88f7 0xdb627b85ef074e 0xe9e3a480db0e5d) (w 0x354270c40703c9 0x103405140d580c6 0x18c21b83b68147 0x4aa274c4f70ade)) (q (w 0x117c34344ef846a 0x2b400d826e89eb 0x9c4132831684df 0xc5e19b812a84cb) (w 0x60a19bc40d0bb1 0x228c5d9432d865a 0x1fc1c180768a03 0x2cc09a8c2a80ef))) (q (q (w 0xe0e45f812a80ff 0x60c0b6832f0685 0x1e201bc039006e 0xe6409a801b0fa2) (w 0xe603f8b9b00fe 0xda03cc07f1735 0x9bc06080bb012e 0x1e405683990036)) (q (w 0x2dcc03f81350072 0x1fc1cc403780fe 0xe400d8b9a8073 0x6941bc403980fe) (w 0xaa203cc20b041a 0x14b41ac83cd052a 0x69459881ed0417 0x541c0807700f2)))))) (q (q (q (q (q (w 0x1f441f6818302ca 0x25c1d189fb12ee 0x4d413780c10176 0xe645b98039006e) (w 0xde03f8b9b015a 0xf9201cc3a3073d 0x17c0954077800e 0x25e0618c4a80ff)) (q (w 0x265205dc54307d5 0x13429d40c18296 0x20e42e88394809b 0x52e27b85ef0e8a) (w 0xe8c0c183f90049 0x86c27a416586fe 0x1ab45288c20834b 0x4c2137c7511846))) (q (q (w 0xe1a154c067000e 0x2482197c53113ae 0xe145394343815a 0xde651284e886b3) (w 0xdfe59e86030ae2 0x3541c0c4e90a61 0x13dc2a5856f082e 0x1e3437e876f0756)) (q (w 0x27c121438784de 0x141c21e84ce873f 0x10e400c8b3d0c66 0x28d42348444879b) (w 0x114c20b82ef0122 0x150c2fb83af0c2e 0x275c272409182be 0x66c04882370502)))) (q (q (q (w 0x1e3437e83cd0a1a 0x19c431f8b3d0c9a 0x1dec00c86870b5e 0x1334286419b83b6) (w 0xbbc27d81e285df 0x17fc3ba819b0a96 0x9dc3c686fd0ea2 0x6459e864d0b7e)) (q (w 0xb401787c08337 0x7160e2812a85df 0x4aa1e6c8fd0255 0xc04095432b8656) (w 0xfe62e7812a8603 0x160a21ccc150255 0x35c08f4347868e 0x5ec2c0840d0096))) (q (q (w 0x8f457d8285053e 0x2f3a08fc6870b5e 0x5540fe417b84aa 0x1e42da425582ae) (w 0x71e11381c6853f 0x2f608481030179 0xa7a081c6670cdd 0x482084c18b02c2)) (q (w 0x4220b0c54b0716 0x14c408e809f007e 0x1c62084c4f70ade 0x20ec512873909d2) (w 0x208c203429f89ee 0x1c9439583b7069a 0x18e27b856f00c6 0x4621c5c10d0365))))) (q (q (q (q (w 0x28d41718193037a 0xab426081a71896 0x8e43b7871f176e 0x1d143b486f30e66) (w 0x2434385af022e 0x133620581b288d3 0x4220b8c1710d45 0x152c2b7812b01aa)) (q (w 0x1ccc1d5854f10ee 0x2439b87390dda 0x140e06d810889eb 0x4aa277c0db09de) (w 0x2dc22541098212 0xd5c41145158316 0x127c05185df0372 0xa8c17188570a76))) (q (q (w 0x1a1c44280490542 0x69442f894f0ae2 0x1bcc281812b0436 0x9dc23284ef0ed2) (w 0x8d408444ef81b6 0x2bc0c5844a8213 0x21dc353812b0366 0x13bc00487670756)) (q (w 0x8ba225c00909ea 0xa7c3ba848b046e 0x1ccc38c8375034e 0x14ea277c7390dda) (w 0xf7407844f5886e 0x3c60a783e906fa 0x115c2838a03069d 0x1e8c5f8843d12ce)))) (q (q (q (w 0xfa419083c3033e 0x27c0d9821f07da 0x2f4c2f786330c7e 0x2cf433885710a96) (w 0x67e00483ab0a9e 0x18640a38041098d 0x8640788685044a 0x18e40d9809f07de)) (q (w 0x130418186a305be 0x1bcc38f8bb7047a 0x36c08b819f0ed2 0x106004844b09de) (w 0x105404f82df01e1 0x1dd440881b30d12 0x8942a586a70916 0xeac11e829d0b92))) (q (q (w 0x1cdc3918687034e 0x45c22580410ece 0xed440f40418012 0x102c39a40f1844a) (w 0x4fc2668040833f 0x8661bf871a8083 0x1bbc00487450212 0x1cbc1d387490e96)) (q (w 0xdc0d9434f899a 0x106020834f06fb 0x2d2a1a7cc5107d5 0x96c11743dd87ee) (w 0xa7c0d387750916 0xfbe38c86ed0e72 0x21ea06ac0d514e5 0xdd41f7844b8716))))))))) (q (q (q (q (q (q (q (q (w 0x91c1c343ef8082 0xfa446483c300c6 0x36c44281b3021a 0x13dc2fe8571013e) (w 0x146433886250a32 0x18e020805d07de 0x17f43b7835308cd 0x4541c580a10792)) (q (w 0xab42b8888509ee 0x2edc39986f30ed2 0x8e45dd871f03a2 0x10402e811700c6) (w 0x1fb4190862c80c7 0x6cc04f82e507da 0x152c07d87750bde 0x45614e873709ee))) (q (q (w 0x1d9c39188ef0896 0x106020805d00c6 0x18e22b845909a1 0x6ca1c3c1b9093d) (w 0x1334020438b8346 0x2f941d381088083 0x1d2c37787450432 0x1043978be50e92)) (q (w 0x26dc2764041899a 0x1061be80408433 0x160c30a88a50cdd 0x1cd428a812a8793) (w 0xfbe39983ab10ee 0xc2414b8b250d39 0x112c11183508897 0x3dc539860d0b92)))) (q (q (q (w 0x31406382ed05d6 0x1bb409e803b0d6e 0x24c4fc40f78e72 0xfbc01d86b701ee) (w 0x1ccc39c849107e2 0xf2404588b081ef 0x24412d84e50502 0x88c21e89670a0e)) (q (w 0x18cc2d7863f043e 0x19c42a581a70eea 0x1ce42cb8b3d0d0e 0xdd438c83ab0dda) (w 0x31c06284068123 0x4f62298430818b 0x12c5a5834b07d5 0x14ec062813d086e))) (q (q (w 0xbb4175822313b2 0x24c062c6990612 0xdd4048803b0d6e 0xfc423280f70e32) (w 0x1bb439c84910082 0x1042048c7330756 0x83c0bd818b0622 0x2f4c09584150186)) (q (w 0xeac43b854b0212 0x3de04885130082 0x176410286eb0ae5 0x18b402583250382) (w 0x4dc170839706da 0x115c28585070eea 0x87c111843d12ce 0x10542df86330bde))))) (q (q (q (q (w 0x152c38484f717a6 0x119407b83ab10ee 0x144c020849107e2 0x5c40d940f78122) (w 0xb8c05d413d8316 0x253c15082a30762 0x5c6289885f10ee 0x7062d287b515f5)) (q (w 0x18fc102c59b09cd 0x15fc222866f0b4e 0x88c170853b0b96 0x16fc1848699043e) (w 0x2edc11e81b30382 0x5c4095813d0e3e 0x119407b87690de6 0x24604885130922))) (q (q (w 0x40a07bc3ab10ed 0x4f617182e10446 0x117c1a285f10b25 0x45c5c7821b0f4e) (w 0x7061d586ed0e72 0x255c0d983d7067d 0x24604880410666 0x24212dc26b0365)) (q (w 0x2c2c34f4091899a 0x24604881b30623 0x24208fc0d3023d 0xeac2a5409186fa) (w 0x18e40cc43258e66 0x1da437986bd0736 0x45c384860314e6 0x10540488019064a)))) (q (q (q (w 0x1af408f86b48333 0x2e4c29884db17e2 0xfb41f2809f0786 0x126c32084f70ade) (w 0x1042128198823f 0x666020811706b6 0x5f60c9834702f9 0x50a19fc0f70e65)) (q (w 0xd1e00c804f0436 0x5c63b486f302e1 0x5ec095833f068e 0x5ee048801906de) (w 0xd1e22982eb13b1 0xcfc39a847f0255 0x3aa1a5c01906de 0x47c19087a3068a))) (q (q (w 0x13dc2f78465022e 0xddc50a862c823f 0x115c22c896686b7 0x47c07983968737) (w 0xe6c3018a7307e2 0x6cc1ad8b3d0c66 0x180c1b7804114e6 0x13dc2f78b3d0c66)) (q (w 0x4f208fc0910032 0x7442ed8309047a 0x1da43798bb70e3e 0x151c59e85bf023e) (w 0x119404880190936 0x4f609e8698823f 0x2440bd811f0695 0x22e208fc13f0332)))))) (q (q (q (q (q (w 0x35c069881b02fa 0x9dc0b1810910f2 0x1d143778465022e 0x10da069c68710ae) (w 0xedc531843f0096 0x29cc1ad80d7872e 0x1041f880d30e36 0x1cbc3a586ef06de)) (q (w 0x18cc30187450ea2 0x13dc2f7856f167a 0xdf40488019023e 0x4261b7838a81a7) (w 0x4da069c0d30122 0x16fc06482e504f2 0xa34020411f967a 0x554626404181a6))) (q (q (w 0xf84134825081a7 0x4fe2098530826f 0x6920b1c04f0349 0x45c39c86ed171e) (w 0x1cdc4a0873282f7 0x66625385cc82fb 0x55c36086c306fd 0x1bd4625811f0c72)) (q (w 0x13dc2fe848902fa 0x47e00c86870a9a 0x28c424581d50b75 0xa7c0d386990b32) (w 0x1cfc1ba873d0cc2 0x1cdc39c86ed0e66 0x194459e85bf04ee 0x6433886250936)))) (q (q (q (w 0x3ce08f80f30082 0x6a208fc4690ecd 0x57c2a183af08a6 0x3e4095417d85d6) (w 0x59e1e181668353 0xeac5e981df0879 0x18cc399832512ce 0x13ec1174269967a)) (q (w 0xdd40d386991706 0x6cc50282798e32 0x2cf42df864d04d2 0x1bb439e87370906) (w 0x2424880410e72 0x45c07b823884d3 0xa7c11a8170853f 0xeac1c2429f8012))) (q (q (w 0x1c7c39282eb94e6 0x4ac0d9831b0e52 0x2cf43198603053e 0x14ea1a5c0090082) (w 0x45c11c843b0736 0x312c01f80f886b7 0x5540c9835b023a 0x83c17082e302de)) (q (w 0x4ac0d38699104e 0xd2c13b823d058a 0x15bc59e86330b7e 0x2424d854709ee) (w 0x137c32b40f98082 0xac0148401059a 0x126c32884f70bfa 0x154c2f083568697))))) (q (q (q (q (w 0x14e23380531046 0x2a2417082e311ad 0xd2c029894f10be 0x120c156888501e2) (w 0x1c9437587230c8e 0x10459e86330e52 0x1dfc29d40538012 0x6a21a5c0db0876)) (q (w 0x474625803f03e6 0x5bc0aa81930696 0x209c10782e105c6 0x14c11e81a70d32) (w 0x15bc59e85bf102a 0x2424d854709ee 0x9a424880f90712 0x6a6319838480a7))) (q (q (w 0xeac39c8b3d064a 0x70409542698e66 0x70639983cf028a 0x70438c83750189) (w 0x9a401d86b70126 0xfc424887330756 0x1cf4376873900a6 0xe9431b40c58082)) (q (w 0x18cc07884cf0cfe 0x51e11281468383 0x107c04a805f0cfe 0x20540758375082a) (w 0x12ec0e08b3d0076 0x31444383610966 0x45c1e7873d0906 0x5c204ac04100a6)))) (q (q (q (w 0x31628988770756 0x209c10f8223088d 0x1ca411e81a70d32 0x1c242df87890df6) (w 0x3ae289849b0a8e 0xe120b8c39b05d5 0x1a6417081e308f2 0x5c43b4871f034e)) (q (w 0x51407584830f4a 0x16fc24880c50256 0x194438486330c06 0x10404a85130936) (w 0xf3c0a288868383 0x17c061833a828b 0x144c394868f1896 0x133c1d2884284d3))) (q (q (w 0x3c40a282690906 0x12cc25c84bb0362 0x18cc0e0888706c2 0x14c1e780950e12) (w 0xa7c19f40538082 0x640d9831b0256 0x3cc38c409580a6 0x10dc09f40f380a6)) (q (w 0x27441db83eb02f2 0x110c0aa8223060e 0x29cc075855b17a6 0x3cc07c839b0756) (w 0x180c04a82c5023e 0x126c3288b3d0c66 0x14c00c86710c4a 0x3ce40a80958082))))))) (q (q (q (q (q (q (w 0x1ce437682790e6d 0x3e659e864d0b7e 0x19ec4b483210015 0x194408b87290cd6) (w 0x6404a80f30936 0x119a005c04100a6 0xd2c625811d037a 0xb840aa80a10336)) (q (w 0x209c140821f0446 0x69c14e85970d32 0x3e4078800b047a 0x16fc04a838901e6) (w 0x151c27b856f167a 0x10402980190936 0x6cc18d812a8017 0x252079c33f012b))) (q (q (w 0x14c00c80f3018a 0x87c0be8396818b 0x27440d386991462 0x198439983250e32) (w 0x1ce4376873f0e7a 0x194459e86030b7e 0x5e2079c0190936 0x29cc3ea89d10446)) (q (w 0x1c94335855b0756 0x2cf4301872b0e3e 0x126c32884830c4a 0x110c09d411f8032) (w 0x4fe0d9809f0336 0x47c11e829d0502 0xb1407980eb0906 0x19043288547018a)))) (q (q (q (w 0x6433886250936 0x2c1f8804100a6 0x7d41aa87c0818b 0x253c15082a30092) (w 0x5a40d28a890ab6 0x1bb439f873d0cc2 0x194459e86330e72 0x3ae02080190936)) (q (w 0x1e543c486fb070d 0x158412082cc81e7 0x14ec317843b080e 0x2a243d284590a86) (w 0xa8c02480f30906 0xb84171814313fa 0x3ac4a7821b10be 0x18cc13b84770256))) (q (q (w 0x215c24d8651167a 0xfc402080190d0e 0x2a3419140eb8712 0x1a645c1821f04c6) (w 0xdd415c8a31034e 0x1bb439e86610e32 0x2cf432685bf0e72 0x3ce00c849b0ca2)) (q (w 0x69c14e85970279 0x1e2437d8729047a 0x126c2a38b3d0b7e 0x152c4e88908823f) (w 0x4f61c48019074a 0x1f04170804906a9 0x253c0d28a8902e6 0x4f41d4812b1626))))) (q (q (q (q (w 0x19ac2ad89690642 0x18cc39587250cfa 0x3c41c486710c4a 0x47c24187a5167a) (w 0x10400c849b0ca2 0xa7409f80fa827b 0x47c241813d047a 0x3141c480eb01e6)) (q (w 0x6424d86410ca2 0x2c1f8804100a6 0x14e20e82108017 0xefc26a81e105ed) (w 0x120c15082a305fa 0xdac25e84ce818b 0x30c20883a681d7 0xfc156874881e7))) (q (q (w 0x242207dc3a11276 0xe942a584cf06ee 0x1d2c61d832101f6 0x2cf4319874f0906) (w 0x4f63a2849b0ca2 0xe9c19d805f110d 0x305c166413f8186 0xd840d88749074e)) (q (w 0x1cbc25984b5068a 0x50e5bb84f70bfa 0x4fc44180710239 0xed407d86810642) (w 0x12ec1df84cf074a 0x5c43a2813d0286 0x1d3c241872f079e 0x15bc59e86330c06)))) (q (q (q (w 0x2ddc24d865109ee 0x1c600584910082 0x10945f5816701e5 0x30c1d380c90d72) (w 0x189424d86410e5e 0x1c6a079cb770ce2 0x1d1c274812b0636 0x1bbc08b874510f2)) (q (w 0x138207dcb770e96 0x1ac41187f3037a 0x13dc2fe874b0dde 0x3ac39780fb0f5a) (w 0x18cc33886250ea2 0x120c4938321167a 0x3ee01f8b770e9e 0x4ac18d80d70e35))) (q (q (w 0x1d1443c874714e6 0x1cbc3a586ef022e 0xfc3d6806a81af 0x4fc0dc8382827f) (w 0x180c39780fb01ae 0x18cc338862501d6 0x5bc61d8321167a 0x19443a7848308de)) (q (w 0x47401f85310936 0x15bc493875101e6 0x2c0388b7709ee 0x98c117400b8082) (w 0xdd40d386991706 0x3543998a050e32 0x1cdc37687390e6a 0x2cf432686030b7e)))))) (q (q (q (q (q (w 0x1c602084f70ade 0xacc1a58175104d 0x69c34c81db05c2 0x2cf42df80db0dee) (w 0xbfa06bc49b0a8e 0x2ac1db80f513f6 0x1bdc21d86a70366 0x1e0c06b86470efe)) (q (w 0x31442f40d781b6 0x35c03840db929e 0x1cca038c00b0082 0x136420a831d14e6) (w 0x180c39a830507e6 0x1af206bc00b167a 0x97420a8a7307fe 0x180c163830517d6))) (q (q (w 0x35c06481b3167a 0x1c600580710186 0x6244038b5300f1 0x4ac34e814f00ae) (w 0x2dc4cc8113179a 0x1ce440a8733004a 0x59444c40c98dda 0x1a6206bc3db004a)) (q (w 0x87c2e487c516aa 0x29cc2c4860d0c0a 0x1cca079c6ed0e72 0x5b40c880f301fe) (w 0x53c06b8b530222 0x51c34e8bcd07b6 0x2c064871906ea 0xff424180b90186)))) (q (q (q (w 0x289c244873707f6 0x2e60d9804100e2 0x2ab426282f90415 0x1e40a083db054e) (w 0x29bc149824b173e 0xb0c0958189016e 0x45c40a8239004a 0x1464005848910f6)) (q (w 0x11245dc83ec804b 0x27c3d884130c2e 0x14f434c88fb0b7e 0x1eac00580250c8e) (w 0xaec1608041144e 0x2e40d985190dee 0x2c146402580e2 0x2cac1c84025804a))) (q (q (w 0x1a740b881890036 0x4ac33f873d0756 0x180c399817b1286 0x27c2f78b3d0c66) (w 0x15bc08e803f0a62 0x6cc502873709ee 0x4459c8b8280e3 0x1c438c8375034e)) (q (w 0x940058b3d0c9a 0x4602086ed0e72 0x45c5c783dd0225 0x1ccc1d586ed0e72) (w 0x26f402b8c0e80e3 0x62414b82a500f2 0x2ac038812b100e 0x205439983ab0d3a))))) (q (q (q (q (w 0x2e639b873d0906 0x171c44a883b06b1 0x3261d586990b8a 0x8945e687b30365) (w 0x1a744de812b041e 0x120c39b83ab00e2 0x2282038c7330e7a 0x35c5a340f3876a)) (q (w 0xe8c43a818281af 0xe7409b84f081f7 0x17c06b80fb077a 0x170a02fc87b042a) (w 0x3ee40680d78a36 0x2f3402f812b02ee 0x6cc02fc48301e6 0xdd403887190d3a))) (q (q (w 0x2c012873d0172 0x14a008c0410022 0x12417082e30112 0x4740dc86451642) (w 0x1db43b787690de6 0x13dc29882350ade 0x1cac61c871e80a7 0x1bcc06240718e46)) (q (w 0x2cb4406876d0ed2 0x2cf431985bf046a 0x201c0c480788173 0x44412582948223) (w 0x4de09581118312 0x14c404f84910172 0x13dc2b7811d007e 0x2e402981368173)))) (q (q (q (w 0x15bc04f811d007e 0x2c02084f70a62 0x1e0a029c0250022 0xe6c37d872906fe) (w 0x2cf4319860302e2 0x1dd41a788508173 0x2edc3b486f3110a 0x45205cc0b90ece)) (q (w 0x13dc2fe82470756 0x88c1a98118822b 0x4543b387690de6 0x1c40d3869903b6) (w 0x2cf42df84a30786 0x13dc2b7811d0bfa 0x14c05c8491089a 0x94008800b0082))) (q (q (w 0x14c404f871480a7 0x9402980b98366 0x45612589f480a7 0x4ac05b87d10221) (w 0x6cc40a8bbb0586 0x14341708b368223 0x16fc24186990233 0x18642b585670f8a)) (q (w 0x14643bf86f7023a 0x88c27a8302826f 0x26f415a82e105c6 0x1dfc37b88ef0192) (w 0x2eec02584830a32 0x2e8c29e81370f56 0x14c0208a270222 0x9600580250022)))))))) (q (q (q (q (q (q (w 0x2e8c28c805f0d4d 0x1dcc0888a270a7a 0x440298519004a 0x2c146800b0082) (w 0x96226825a8023 0x60a029c0570255 0xfc19d40579222 0x13dc2fe816080bf)) (q (w 0x792064c745055a 0x6cc224832f0b96 0x1d2c0058171027a 0xe9c3a4874f0e5e) (w 0x2cf431986030922 0x4460088be50082 0x324025808b09c1 0x1d2c377874512ea))) (q (q (w 0x17f43a48571055a 0xd4c21b40c989ee 0x128c1db871b0786 0x221406481b3140a) (w 0xe9c3a586ef0016 0x1d242b88751089a 0x44427b85fd0e5e 0x46020801117ca)) (q (w 0x32659e81a90a95 0x6cc00584510021 0x461b883848017 0x117a005c37d0015) (w 0xc22088c85704aa 0xcb209bc29b0446 0x4f61f483ed0796 0x152a09fc3c709cd)))) (q (q (q (w 0xc8a008c3b10022 0x6d20a0c0a1066e 0x151c142823f046e 0x96422e41438936) (w 0x9c0bb82850506 0x2cf43198010804f 0x47401785928023 0x1dc02b402f8096)) (q (w 0xf5c025c183064e 0x9c08d405792b2 0x9e3fd85af0216 0x146028840d0aa5) (w 0xd8415480670131 0x152c60389c480ef 0x6c404b4099820a 0x120c20b8656812f))) (q (q (w 0x1db43b487670886 0x14aa082c49b0ca2 0xf6408dc1e50bae 0x1b7c27b85ef0dba) (w 0x33402688b8828b 0x181c00082e705d2 0x1a1c42b823d086a 0x1b8c36f80c88003)) (q (w 0xeda026c49103d2 0xf422640cd8022 0xf0448c403d84d6 0x4aa0a3c36100ce) (w 0x2c2c371414f9232 0x24dc36f80c90366 0x7ea0b0c49109e6 0x1b1c023821d02ee))))) (q (q (q (q (w 0x1f02023c6bd0cea 0x190427383c315e6 0x27c09d41658936 0x16bc444823d15f6) (w 0x126c32086510d0e 0x5a60c4812a82cf 0x4aa032c0650255 0x6040954175831a)) (q (w 0x5ee410812a82f3 0x4aa030c0610255 0x7c40e7417d840e 0x626106812a8303) (w 0x4aa0c5c18b0255 0x19c095418d8406 0x646100812a80cf 0x4aa0cdc2290255))) (q (q (w 0x7c411641a9844e 0x6f6494812a8373 0x4aa0e0c8670255 0x28bc09541cf842a) (w 0x78646c812a83b7 0x4aa0f2c8ed0255 0x24d409541e993c2 0x80e400812a8403)) (q (w 0x4aa103ca6f0255 0x2b04095420b90d2 0x27604e812a841b 0x4aa108ca9d0255) (w 0x2da4095421595fa 0x88e4e1812a843b 0x221a113c1f110a9 0xc7c095422983e2)))) (q (q (q (w 0x8be60f812a845b 0x4aa11cc3290255 0x267c095423f96da 0x91e130812a8483) (w 0x4aa12cca610255 0x2b24095425d84e6 0x9a6603812a84c3 0x4aa139c28b0255)) (q (w 0x3f4095427992ba 0x7c60f8857c81fb 0x4aa145c3e70255 0x5fc095429f9506) (w 0xa96364812a82ff 0x4aa083c1070255 0xeec09542a9901e 0x216042812a855b))) (q (q (w 0x4aa159c5590255 0x1e40954035806a 0xad6534812a80f3 0x4aa03bc0770255) (w 0x71c09540998132 0x4ae0a3812a838f 0x51e114833d0fb9 0x57a15cc1351541)) (q (w 0x441d7821f04c6 0xc2409b850d0d32 0x1c242df864d06fa 0x1b7c36686d309e6) (w 0x6ca008c4830daa 0x73c025415f8356 0x1ac42cb824507b6 0xcc1be86db0d2e)))))) (q (q (q (q (w 0x1b4c0af8b950dba 0x4436a86df0d9a 0x2c37182770cc6 0xdf406440338922) (w 0x2e5422886da82bf 0xcc49b815f0357 0x1b8c36f84910022 0x4613b800b0cc6)) (q (w 0x1dc03a80150551 0x8a4095814f037a 0xce1e7895906c2 0x256c0bb83211105) (w 0xed410786810c02 0x12ec26784d1074a 0x30da03ac483096a 0xa2c1058149013e))) (q (q (w 0x237c028855e80ef 0x37c06e80d100ee 0x1d40d88c4b0186 0x1c2424d86330ca2) (w 0x1bbc3a78749047a 0x4400582770e5e 0x1460048389079e 0x274a03ac00901f1)) (q (w 0x209c0b7817700ce 0x69c08f85af041e 0x1d411e82770d0e 0xdf4004801104ee) (w 0xce008803300a2 0x28d4428816f019d 0x57a028c6870b5e 0x1d2c3a78b771072)))) (q (q (q (w 0x2e145288a9080eb 0x57c01d864901e6 0x1ce439e80730906 0x14203bc075053a) (w 0xa7413b82c500c2 0x1d403b837d0a26 0xce01980110922 0x165c028c2690cfd)) (q (w 0xdf40d980f10d3a 0x1a7203ac72f167a 0x1de33f81b304d2 0x9dc1ba80fb0e5d) (w 0x2162067c1770906 0x120c24d80cd0ca2 0x3462db81b2819b 0x193408c40dd8022))) (q (q (w 0xa7459e81a70eea 0x3e61468be481bf 0x1d2c3a788390192 0x18404140c98922) (w 0x69c0d980b307da 0x3ee17283408107 0x2f3208cc0330519 0x2e7c07980a504f2)) (w 0x20c08c8a270906 0xcc06e80c9053a 0x118022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,166076904880322817812847512983974770393117),(1,220454363217930),(3,14161666199),(4,14630740083),(5,1523743),(6,102816619290738),(8,8671005644816057221152),(12,15704481907),(14,15704932475),(15,134704066871402),(17,100617260703897),(18,8634112174819372351602),(19,8782565639842110285384908540207126),(23,12323713114164265476107),(25,1058472368752451639),(26,1072106246840982281625681518614),(27,1761313),(28,954876934013198478),(29,102265118482547),(30,70730241089736278185074802),(32,15503671327),(33,6715326478644764999710),(34,7600878292668978028559),(35,747785304563758726295350272028),(37,118211728761036),(38,71030221622988588303253534),(40,64986625709238195377782800),(41,9731956782),(42,87421510402193),(43,1058470171676106866),(45,675618018558533671),(46,1892535),(47,1058466322848104463),(48,10671480878),(49,24696889392),(50,13892706350),(51,113810124955694),(52,12215115830),(53,69517736151367948662472746),(54,15827522603969639751694),(55,127006882013353),(56,7018293144695921571932267985944602),(57,113262180573242),(58,837756950053077047),(59,837756945758011408),(60,833264898251276334),(61,129205167022126),(62,118209849516182),(63,113809185431598),(64,10201727009),(66,69823841746828046554710062),(70,134155586125875),(71,56523849400633970967961614),(72,129208119935007),(73,97020208184227063757275165),(74,102266863247406),(75,6309484598228836376631),(76,64987363578984103611318304),(77,128657491681403),(78,11812397102),(81,243213073119330314),(92,932312195222724634),(93,3689691116903845920802),(94,8154289629233123893398),(96,118208171581585),(98,911155909248739344884011835426),(100,71032878332477155878371360),(101,20272755404488804918078620043296628765),(102,36876443833333187667607584),(103,56219256933631713549344800),(104,1695903),(105,1360122824748253219),(106,7140116312414362380336883665461275),(107,97020503350153787505827878),(109,7464228823553735048262221176258592),(110,1058472370162319415),(111,2474736253410221809985757173268512),(112,27202970916779489044348938),(117,111234531396753235179749453),(120,226503757660177),(121,468410099132792849),(122,118211795402866),(123,549482589610958880),(124,102262836707392),(125,85766269542459),(126,986402128518447150),(127,118211728760977),(128,871610737501154448749478805518),(129,421967084667289578646179748031015021772834),(130,569518312129051984495593103438),(131,6752305562130656182318),(132,128658364293235),(133,1288047087694594070),(134,129208120172658),(135,128657491943547),(136,1072086299564922611997035716622),(137,30226540047095399769718815),(138,824258247879999602),(141,826974777540801896216974188618),(142,1288047087694594062),(143,569507428697590916102780051488),(144,12765696388745191309338),(145,127005874454574),(146,118209849516191),(147,986405979695562867),(148,12322780866295170981919),(155,1441187618577784864),(156,34760307072588737579048989),(157,61484056440050022532285441578397089842),(158,1040451924875903126),(159,916177787804462361415002767378),(160,23576673167860408946712586),(161,20273059677773780585797097093675139094),(162,4746623636868690644753645002416158),(163,61481561716069030876331709169320476719),(165,7933027775689905405966),(168,237501491576880),(172,1035911484897321059),(173,1630370142566047779),(174,99740291233319035324686346),(176,581894085006739330886520799262),(177,302087595646001476267447418911),(178,542264285352575250401769963562),(179,318540021645307930922807182732742499950622),(180,12282290222),(181,226506375299120),(182,12081004712),(184,13578388963600093536288),(186,15503515694),(188,11342766126),(189,127558852591662),(190,96768433111086),(191,8670811988390463815726),(192,128654404575279),(193,14228750536),(195,8523287577596651708530),(196,93469629595694),(197,127005875298350),(198,97317987409966),(200,97318255845422),(202,91268995096625),(203,14832853192),(204,4746653365566619931188152461254698),(205,97318121644078),(206,36876480731324931157344294),(207,127007486066746),(208,127243980931452988698320918),(209,127008761372879),(210,302087595129411570263327498254),(211,549474892358484000),(212,97318390079534),(213,837756400364830750),(214,1908873),(217,214),(218,32342455257719094366240786),(219,15503999119),(220,11879448623),(223,10994520702001000833034),(224,1062978718233223214),(225,10994736881380184383498),(226,102815948431406),(227,129204227285038),(228,118205755318287),(229,7933050324479871901849),(230,8634112118189757825074),(232,62266394874478272629301280),(233,833233005635305504),(237,1040428282355720238),(238,23878683266345928916992031),(240,87971601784878),(241,302087596125616829881685254178),(242,11812552750),(243,10201079841),(244,8670987648019868377134),(245,14430101657),(247,1017933926738837618),(248,5313211768121044885536),(251,118208171557009),(255,36874635822700142472200215),(256,100617260572718),(257,1058448727910498350),(258,1666398940054700082),(259,118209782366254),(260,1945599024791339022),(261,932332544376094766),(262,101167351980078),(264,128104447197230),(266,8375664084310824402990),(268,71032915316054894205812850),(270,127008761110574),(272,86864707313694),(273,113810863341614),(275,62265509430755036781346838),(277,569514684466311547505743290383),(278,6936818037214422122542),(279,1058467422225784878),(280,20272897396211311467695984435332792330),(282,4501361364196363853850),(284,127005405356078),(285,927828394320977935),(287,127558852730926),(288,1058449279075696686),(289,1040449721489907826),(290,5829819712712527314974),(291,1058448728715903022),(293,100617462112370),(294,102816485367922),(295,102816619585650),(297,100067639189619),(298,166029410197518),(300,129207784284206),(301,1017933924792713330),(302,1062978719843835950),(303,6715326490744426070046),(304,129205167063086),(306,115461137539186),(307,102816485294234),(308,968361341327908910),(309,8338914727845095194738),(310,842273745968218226),(311,15704342561),(313,6899906540715874902062),(314,15503999127),(323,12416606375),(324,1245217),(326,1794162),(327,112711351361651),(335,96768365830190),(338,8634058125025700208686),(340,113811265994798),(341,12416630936),(342,129205166858286),(345,118210050646062),(346,118208238706734),(347,6715263428251190001696),(348,10671570977),(350,842273747646120104),(354,69520835506121752634056736),(355,120410953375858),(356,549483139366649873),(357,4501361364196363853846),(360,100615985537169),(375,549497984988176395),(376,102815948423322),(381,134155586912370),(384,15503999022),(387,109412288162616966941990923),(389,842273747176341672),(390,1040449724912812182),(391,4501365885390727536671),(392,15503908928),(393,26374602828),(395,15503843374),(396,842274297670369430),(398,8080642294766793973914),(405,1058448728111824942),(408,1053962171786944566),(409,129208120270962),(413,1058466322848104590),(416,1277980),(417,118211594543257),(419,30226576877530953516597277),(424,30225064149929771279728650),(434,19647110851799450009255968),(435,102816619053134),(438,549482590416142350),(439,15705333875),(441,134705409581170),(442,102266795671609),(444,58488506516123457745864800330001408023),(445,124808731189362),(446,33),(448,20272755402009298467854867229447544858),(449,1053944578527313966),(456,12322906976431257542726),(457,1504246261309063182),(458,1504246261309030414),(460,10604380193),(461,24696889423),(463,1040449719677894679),(465,116562259992721),(470,109413957820530),(473,1058470171474780360),(475,26039058508),(476,120409074057373),(479,202317388111920),(486,842268248410013742),(487,15436898419),(488,842273746773524594),(489,1017933376915914866),(490,945869733147590762),(491,124259244089458),(495,128657491189793),(501,27381235788),(506,118210789040281),(508,11806681854848652394528),(513,13355924648408021327914),(514,549456748805799950),(516,837769594504372278),(517,15503909071),(525,2140029502325308669962),(526,255045873156951779398740230154),(528,129207314784410),(529,50180385232885341968731617219062284306),(531,510079051633395754579089604622),(532,14508844000472858901004302),(533,19647110820264355939139598),(534,14942074387581001416719),(535,3394556719773790756886),(537,12765628834750780792858),(539,14351814606019314769930),(540,96722736381093845670412320),(548,194621209395299),(550,15705358563),(551,6936818046562150334579),(552,14698602610),(553,224307083714589),(560,1022662088029581465168818470943),(561,123623216746345976574484494),(563,23575750736072334194630666),(565,15503999159),(568,5313130711024602046502),(569,8782530970267713599941270992846879),(570,102816686727282),(572,3689713642049345298466),(573,3793251339411483787351194278813719),(578,846779546565165170),(581,549469944556175382),(582,128108541436054),(583,15638003880),(585,113811735838766),(586,842274297670320242),(587,409871550515511325),(588,8744810645413869043827),(589,3440762),(590,3800389610589764501518),(593,1017928976990388338),(597,102265185058849),(599,8080619703639388446734),(600,1396198901304148006),(614,1892559),(619,100065222270992),(620,120410953392282),(622,14362796183),(628,20272755402009298467854867229447544855),(629,120410952876146),(632,118211795632242),(633,837756400364838942),(635,3506298),(638,1040451924875460722),(639,1058448729051603058),(640,747785305006705784942442004527),(642,103916064104563),(654,842273747041992818),(655,3473530),(656,851283145856974962),(660,8634062632476034154611),(661,12323893270796965634122),(663,8338910223695779127410),(664,549456748805832726),(668,14206428078128464511811598),(673,15089887040847405711394),(675,3449143),(676,6825763725618608209952),(677,67076383965216),(683,56523849463694262362439711),(685,1612351895698726950),(687,4501469454986473979918),(689,842273197286178931),(691,3383583),(695,3514655),(698,14647165183078376472610),(699,1657451120534847536),(700,14610375311811408511034),(711,3350827),(713,183623744045070),(715,549474892358475808),(716,109412029908202684592807978),(718,968374537144442910),(719,896338109720951381094214139946),(722,3383607),(724,128657491189824),(726,118209782145054),(727,3547447),(728,8634062633025789968498),(729,1058470171944542378),(734,16443400371),(736,6715299457048208867360),(740,3547457),(744,14429634631),(750,129206509478058),(755,3984857051327128535054),(758,3481935),(759,3514703),(764,886435798775101724901966872623),(766,3514715),(767,11806970149549589790752),(771,36876480731300742438445082),(772,486445940535320608),(773,3252579),(776,11806208973589243494429),(777,1657451112078770224),(780,19647110820264355939172366),(785,113254932553775),(786,3416427),(787,3481963),(792,100059182407727),(800,3449203),(801,12214255649),(804,102265050841121),(805,157786093248544),(808,3449191),(809,463921344456032288),(810,1558295504352665629),(811,108202698242202386500796492),(812,124807254859944),(815,2914918847612801171470),(817,100066161795102),(818,549474892694028320),(820,23878683266345928245895190),(821,8634112154473641828406),(824,3407994),(835,3539066),(841,1072111384775679615552410804238),(844,1441187618913443872),(863,1053962173465026702),(884,91277847448039477437923375),(900,27716902971),(902,517972787932479526),(905,117269494144196338226946082),(906,14430101654),(954,549474892694093856),(962,1171520),(975,13208386729563971313711),(980,14430027929),(981,119859250684011),(983,1360112928807968785),(984,3383655),(987,15436284009),(989,1058459725644046478),(992,549497984988561450),(994,3449209),(996,6973711533054328791094),(1000,1761423),(1002,67077189271600),(1003,3383599),(1004,549465545972727846),(1005,120410080764061),(1007,55011954513067812361338910),(1012,3481959),(1015,114363102445735),(1019,1396146124410445865),(1021,3547423),(1023,67077122162736),(1026,11142297321521979711530),(1028,93469830922286),(1030,1441187618644942880),(1034,1695927),(1037,11142315338119512449038),(1038,202315508686896),(1039,1855527031304224800),(1041,4501415422235299274771),(1044,118211527385238),(1046,14508844018487257410519054),(1049,851230361647308827),(1050,102816283861146),(1052,13825089600),(1053,3514721),(1054,3394556729671006150688),(1058,120410416455834),(1059,3481903),(1060,2398328957002448109582),(1061,19647110851799450076315670),(1062,195611453197918226425913270294),(1064,549474892425592864),(1067,3547439),(1071,549474892425584672),(1073,986391133402873998),(1078,19647258394225192422604814),(1079,3383631),(1083,549483139366772768),(1084,927828388952268815),(1085,128657491705979),(1089,196819494158374),(1090,549489187485909018),(1092,8633787858466026315806),(1093,116560246309013),(1094,210),(1095,11806735945873540644896),(1096,2398328957001978265617),(1098,3481969),(1103,1053962723422486682),(1109,118211393175694),(1110,102816753819802),(1115,14508844018487257410486286),(1117,143),(1118,19647258394225192691040270),(1130,1058466322848465038),(1135,202317052108817),(1137,1053962173465280654),(1154,986391134678106271),(1155,11031603344631304355874),(1156,54980816502855),(1163,14430126247),(1171,1053968764360220736),(1179,113260301525022),(1181,1058466322915647686),(1191,549474892694020128),(1192,517946946456313882),(1195,129207784661197),(1199,936862535235256395),(1201,113261912137782),(1203,202317388120143),(1204,196819494387782),(1206,12282306713),(1207,819740898450939932),(1211,1761490),(1213,1657384041802375215),(1223,120409073991837),(1224,8486322008206566809616),(1225,100616052662417),(1233,10551893420373096783894),(1234,14430027799),(1240,990912328102273183),(1245,569514684466311558502000484394),(1246,3837283091039662768160),(1250,13825605713),(1251,96768432914478),(1257,96768164479022),(1260,15089887047994768236578),(1261,130305953980587),(1262,118210788843673),(1267,15503909014),(1268,121508585685146),(1277,14430052505),(1280,15503909023),(1291,819754099772031030),(1295,986391685037899935),(1298,1585317101915709472),(1299,1035947773545898086),(1305,1062970472500002995),(1306,11437499272096421175334),(1308,113810125045910),(1310,10551947455322220896270),(1312,10671571086),(1313,127008023109782),(1320,10671562897),(1321,134156257820765),(1323,121510666354899),(1327,129207784399021),(1330,1761447),(1337,193520221151264),(1340,7600878300365559554063),(1342,121510397894811),(1343,100065759207481),(1347,10201014327),(1348,1657384043412987951),(1354,13355929156955920621615),(1356,1058472916629209118),(1362,1072111387911702669827462397966),(1378,2351226),(1386,206715971493944),(1397,12349530255),(1403,819734301381173264),(1404,118209849516198),(1405,11437499272096421175318),(1407,927820692370874383),(1408,102816485359770),(1411,8486430115490425069607),(1413,15503909017),(1416,128655343706227),(1417,8633913996085943459883),(1419,1035911480870297639),(1426,127005942538393),(1430,1441187618913378336),(1434,11142761248908380553254),(1438,3383418),(1445,24181431311140196295327758),(1446,102815075917981),(1449,8117382631936224346265),(1451,12215058489),(1456,747805852612901954708832616486),(1457,968376734893449369),(1459,927841584031473721),(1465,10604478497),(1466,119857237172288),(1467,102262836715584),(1475,1053944577990287390),(1478,1053944579600900150),(1485,10604445729),(1489,981886985562972214),(1492,3837283091039662759968),(1493,15435898944),(1499,113261912113209),(1501,981897980947685454),(1506,183623744012302),(1507,9664077871),(1512,14428987415),(1513,549483139366780960),(1515,9003065071243036688555),(1517,57128054056024804384047118),(1523,927843786075037774),(1524,113260301500449),(1525,120410617389210),(1526,126454441230369),(1527,513465338672283671),(1528,1666398940054568995),(1529,127558852329543),(1533,10470162465),(1544,118211392823450),(1545,193520220766225),(1550,119857371365409),(1554,1441187618577834016),(1560,7305658334849832984718),(1565,1612415117013073984),(1573,4501523500381562552346),(1574,1360122824748253222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e09880a50511 0xd92008c37d0021 0x5dc0678805057e 0x20342df87d70436) (w 0x289c2288778814b 0x3741628033014a 0x32414e82770022 0x461be80dd0066)) (q (w 0x12a019c2df0cc9 0x5bc0c440a581ea 0x9fc27c808c8193 0x2cf43268ad5146a) (w 0x11bc22086870b5e 0x126c328848302ee 0x37600586d2811b 0x46622d845509c5))) (q (q (w 0x4ae36a80b31485 0x1420a7c3170021 0x1cbc34e87350592 0x58434b405180e6) (w 0x7820afc0110122 0x1ae434f81618292 0x6f641c8749092e 0x440a78a0102bd)) (q (w 0x57e0a482b4829f 0x40a0a7c14f0365 0xb8c170819302aa 0x16bc3ba8851146a) (w 0x126c32081190d0e 0x53a081c513047a 0xdf442f414f86fa 0x9dc33186d509e6)))) (q (q (q (w 0x24c0cf87328327 0x144435b87390922 0xdd42cb880d0076 0x440a782770e5e) (w 0x1a7c054814a833f 0x73e06084cd15fe 0xfc57f83391861 0x19040cb81470296)) (q (w 0x20e20a3c30d0936 0x1ae43a48497099a 0x5bc0a3869e832f 0x8f42458a35013e) (w 0x73c0cb86870b5e 0x12da0a3c0110a26 0x130c210835f012e 0x51c5ab80a9027a))) (q (q (w 0x9dc0d981cf032e 0x44048814f0326 0x53a048c19f0a26 0x2440cf85130b2e) (w 0x6cc008810d06fa 0x24610d84d08023 0x59a04bc16f17e5 0x1b4c33181b30906)) (q (w 0x2c4413b800b0dc6 0x2c4403a81478022 0x3ec4a8414f8022 0x82c07dc0c301ca) (w 0xe0c0b78285013e 0x2c4434385af01fa 0x3f6033823d0022 0x312c06180130415))))) (q (q (q (q (w 0x3f415281b111c6 0x4e0088b1100ce 0x126c32089270409 0x1dbc0b8879480cf) (w 0x3f659e86330c06 0x6ca07dc0fb081d 0xf0c07d40998132 0x8f424d864109ce)) (q (w 0x3ec20a809881f7 0x9dc07e811f0886 0x53c11e801300ce 0x19e0088b11028e) (w 0x22c10f82e106a1 0x2bec428877502aa 0x46434385af146a 0x4dc24d8641047a))) (q (q (w 0xc1c2848b3d0b7e 0x190427184e7020a 0x19c4312823d0936 0x26413b811f0886) (w 0x4c03381bd01fa 0x53c0a380111622 0x19e52882888027 0x4c09a80610105)) (q (w 0xcc2964013828e 0x10cc1c984150996 0x13e411882ef0052 0x17bc27384e3078a) (w 0x126c32084f70bfa 0x129425f84bb0b32 0xce3388625069a 0x17e437484c91529)))) (q (q (q (w 0x9dc3a78751124e 0x1894009814f0b2e 0x215c24d86510ce2 0xdf40088b110d0e) (w 0x1b5450081b28027 0x142041c0130082 0x10436981b30346 0x4c008836f1622)) (q (w 0x119414e810280a3 0xdf4009808300a2 0x144020804280a3 0x9dc0088b110026) (w 0x20e0ab80d28083 0x2cf42df83751019 0x2c4402882770e5e 0x73c35c40998022))) (q (q (w 0x13343a280010366 0x1a1c2d780130fee 0x126c32081190082 0x443a88b110dde) (w 0x60288099047a 0x4ba009c21b0bfd 0x223c4b7803f0292 0x16fc10d880d1036)) (q (w 0xb943438857167a 0x181c0618277129e 0x2cf42df82770026 0x4458880510002) (w 0x61be80990082 0x2c36980f100ed 0x92020cb3d0e5e 0x4439f87ab0002)))))) (q (q (q (q (q (w 0x2cc121402584ee 0x9439a80518002 0x96020800b0da6 0x1cf4020c0510365) (w 0x2c06786d3034e 0x439780250436 0x3945a98250804b 0x9dc1ef801d084a)) (q (w 0x192403a81350022 0x9601284ab0d3a 0x1b7c028c48301bd 0x1d636a86e30d9a) (w 0xf0c0b086550d71 0x9ac251869f0e92 0x19e402840778366 0x69c112868f0d16))) (q (q (w 0x9a4060869480a3 0x16fc14e861100a2 0x1d403b81b3167a 0x9dc22684f70bfa) (w 0x4400080250016 0x6cc19089dc80a3 0x5dc046888316ae 0x126c32882770e9e)) (q (w 0x14402180250b2e 0x1461be800b04ee 0x1134028825b10f5 0x146000801104ee) (w 0x24dc0f1828d0289 0x133417088510db2 0x1f7c33186cd0dbe 0x2c01280110daa)))) (q (q (q (w 0x413b805108ca 0x4ac01e81bc80eb 0x4028802504ee 0x1de0d9800b0022) (w 0x6cc0af80c10ce5 0x69c30882250682 0x1dc59e85bf053a 0x65a03bc075004a)) (q (w 0x413b81cf007a 0x1dc03a8051004a 0x1dc2cb81b30022 0x1045c3400186fa) (w 0x4400580510002 0x404a86d08003 0x205436840118016 0x88a012c00b0002))) (q (q (w 0x2c40b48493020e 0x96000802500d2 0x31201ec00100d1 0x253c42f80418c66) (w 0x1c9437584090e12 0x438c871b0c86 0x217c59e804080a3 0x11443904041929e)) (q (w 0x1045d1800100eb 0x1c94321872900a2 0x94000871b0dd6 0x10437140518922) (w 0x2c36686df0daa 0x15416880ee8083 0x1d3c46f86810162 0x14640a805080ef))))) (q (q (q (q (w 0x2442a184bd07d5 0x5cc17082e30c66 0x86c3ec8b3d0906 0x1ca45c6872b129e) (w 0x1bac39286431626 0x94000871b0e32 0x96266881500a2 0x132028c00b0da1)) (q (w 0x2c36c83ab0356 0x142026c011004a 0x2c36a40518002 0x7ec04b8394811b) (w 0x144c07b86d8812f 0x134046800b01ba 0x6ac0204099804a 0x13404c800b1532))) (q (q (w 0x21dc00840418922 0x23400586d90756 0x4601280411622 0x13ac19083910db9) (w 0x17bc34b85ad07ea 0x6cc026c3ab09ee 0x14436c8b870dca 0x2c01280410022)) (q (w 0x404a871a8017 0x19f4134869a8023 0x10243908b3d01e2 0x254008800b0002) (w 0x444b188768023 0x4204871b004a 0x4c40a6869e8083 0x2ddc0a5803f15fe)))) (q (q (q (w 0x2c05a80250022 0xa5c03e40518082 0x23605a885f00fb 0x44028800b0082) (w 0x18f440e880c812b 0x1cc35b8aa50126 0x143c5f381c90e72 0x254289803b0a22)) (q (w 0x9400880510436 0x46020800b016a 0x6ca01dcaa50411 0xf400540118022) (w 0xa541258078807b 0x5a40588061041a 0xf6008803d0016 0x1c6c2288ba30589))) (q (q (w 0x1da000c0250002 0x3e459e84eb0c66 0x2d42754041816a 0xf4046800a80a3) (w 0x120c03e8ba880c3 0x945dd8a270756 0x2d4020805100c2 0xf400580110002)) (q (w 0x280400540018366 0x61be81b30002 0x2e09a89930101 0xefa008c2b10001) (w 0x12ec03d81e5041e 0x1d3c00083cf04ba 0x118a012cb3d0c66 0x1d1c22987fb0392))))))) (q (q (q (q (q (q (w 0x1bbc4b386090c7a 0x1ae45d587450e96 0xd8401286d516e6 0x97425c84bb131e) (w 0x96000807b079e 0x6240b780cd0e9d 0x263c3a5878516e6 0x94000807b0922)) (q (w 0x1ec441c816a807b 0x54107846f11aa 0x6244e3844902de 0x1d3c3c2860b0906) (w 0x1ec24883f10af2 0x9401e80110002 0x2edc2858966804b 0x2cf42df86330872))) (q (q (w 0x13ec23c403d8002 0x225456a8577099e 0x120c2e185c50f8a 0x2d9c37987690872) (w 0x41e7825d0976 0x6cc0e485928083 0x120c4b3863310de 0xd141b0803d0082)) (q (w 0x2dcc12e84bb0972 0x9403d83cf131e 0x24c21c403d8002 0x1e243b686c7053a) (w 0xd845b9803d0e52 0xfc41e784b9131e 0x4012807b0922 0xa5c18c403d851a)))) (q (q (q (w 0x18f42e48439055a 0x97425d8259077e 0x179a020c001079e 0x2dcc020876d0756) (w 0xd141b0803f041e 0x12ec101817d131e 0xf3c12e81690972 0x401e802500f6)) (q (w 0x5fc1278520804b 0x1ec01e8025090a 0x3ac32b40258002 0x1d2c3a789270906) (w 0x1fa459e86330ea2 0xe2400c851f0c4e 0x16f424c852c807b 0xee42128beb108a))) (q (q (w 0x10600080e705ea 0x7ac04e820f0b81 0x6401e81b30e2a 0x118c229403d804a) (w 0x1ae461d8a73071e 0x1b54493806b0e8a 0x2cf430186ef0e96 0x147c3f486870ff6)) (q (w 0xd1c53940518032 0x1863b681a70d32 0x1ac02883450fb5 0x1ae000801901fa) (w 0x10945f589db1465 0x39c17a87db0772 0x27a420840738002 0x1f040b283450466))))) (q (q (q (q (w 0x110c03040778002 0x2fc403b84550cd6 0x180c2df889f0786 0x6424d8641167a) (w 0x1b6423d853080ef 0x65203ec0010e3e 0x1f41d587d50fa2 0x1fa4241855b02de)) (q (w 0x18203ec1b30a3e 0x1f439486fb0f12 0x16fc03b80c305aa 0x6c400c8b3d0c06) (w 0x1ac00080730682 0x9400c803d01fa 0x104039403d8362 0xf6012803d16e6))) (q (q (w 0x19f42ad807f0191 0xa7407887290e56 0x47403686808083 0x5f401f807f041e) (w 0x1d3c2ad816f0312 0xfe2030c7510daa 0x13dc1a080610082 0x147c3f48b3d0b7e)) (q (w 0x6434387fb16e6 0x77c2c781be8083 0x29cc30984cf08a6 0x14435c802f0906) (w 0x1b543a787451072 0x2cf431986030e96 0x147c2f686870ff6 0x1460088b730032)))) (q (q (q (w 0x207c22986eb13b1 0xeac59e829d0542 0xfe45b38a730736 0x10407e80510682) (w 0x16fc01e898f16e6 0x6459e86330c06 0x201ec001004a 0x93400040518492)) (q (w 0x1ae03d800080c3 0x2036c0e70001 0xb54000407781d2 0x1f6071800080f7) (w 0x2040c2d70001 0xb64000408d85b6 0x26617a8000812b 0x70a060c2dd0001))) (q (q (w 0x93c00040c98022 0x3760e28000819f 0x206fc2cf0001 0xb4c00040e385e6) (w 0x39e1e8800081cb 0x2074c1c10001 0x4420d40eb8f92 0x3e650f800081df)) (q (w 0x207dc44f0001 0x80c000410383d2 0x41e1e68000820b 0x208fc98f0001) (w 0xaf4000412b915a 0x4c62428000825f 0x2d820a2c4950001 0x2c0400041478022)))))) (q (q (q (q (q (w 0x52e10a80008293 0x2070c01101c1 0x8bc000414d845a 0x57e5b18000829f) (w 0x20b0c51d0001 0x91c00041658482 0x5ae4d8800082cf 0x20b9c25d0001)) (q (w 0xcac000419384c2 0x65e21c8000832b 0x20cfc2730001 0x196400041ab86ce) (w 0x6fe52f8000837b 0x20e0c26d0001 0x23c00041c38ac6 0x7162ab8000811f))) (q (q (w 0x2006c00d0001 0x61c00041cf875a 0x77e23a8000830f 0x20bfc17f0001) (w 0x21400041e18a5e 0x78e1338000810b 0x20f4c4ff0001 0x24140004203969a)) (q (w 0x8261598000840b 0x2105c8630001 0xbc4000420d8fb6 0x8961858000842b) (w 0x9a000c8350001 0x4401940278022 0xce404816c8023 0x75c26986651071)))) (q (q (q (w 0x2cf431984bf03aa 0x22c33584e683ab 0x22600c80a10112 0xca045c1d501dd) (w 0x3ba083c1e3020e 0x1ec2d840298052 0x66c14f40ef83de 0xf601e828c83ab)) (q (w 0x4bc27382a702b1 0x2dc1e182930466 0x374294889f040e 0x56624d864102d2) (w 0x1ec10384dd0529 0x5660b480fd02b2 0x3bc100c2010d49 0x20542268159019e))) (q (q (w 0x72077c03d004a 0x1a920acc019019e 0x892011c2070046 0x8e040802301c6) (w 0x139c14b8775124d 0xb7c05b83c30526 0x19040468529113e 0x912114c1590936)) (q (w 0x1fec01f8053023a 0x622029c1890d0e 0x30c029829715d6 0x5a401182330452) (w 0x7bc100402382b2 0x3bc40a8023019e 0x9401e8159089a 0x14940b9402386fa))))) (q (q (q (q (w 0xaa2012c3cf02ca 0x8c01280650d7e 0x238c19a81b2807b 0x9401e819100a7) (w 0x264020403d8046 0x96012803d011a 0x6cc3e88a6513a5 0x2edc1d5881e807b)) (q (w 0x167c01e820f0612 0x189c59e85c901fa 0x40c00486870a3e 0x6c401183cf004a) (w 0x2fb42cc8c1c807b 0x6c401e826f17d2 0x40c004851f0c4e 0x70c01183cf004a))) (q (q (w 0xf60048198804b 0x14c401580a108cd 0x20cc6098a3d0242 0x1bbc36a8b750d72) (w 0x1a1c3fd871b0e92 0x13dc2fe8b3d0c06 0x1ad407580ca8083 0x1f7c37587250e46)) (q (w 0xb7c04c80410d32 0x14a020c6870b92 0x43c0d9405380ca 0x8c03580528197) (w 0x38c0bc816c80a7 0x14c0f1808d0446 0x1a64075872280a7 0x2640208a7316ea)))) (q (q (q (w 0x180c34385c905be 0x28941c04041967a 0x1d2437786d501aa 0x1fec38d874b0e8a) (w 0x3ae59e86030d0e 0x1a2c34283790069 0x2bdc33c867d0d12 0x180c34381d504be)) (q (w 0x3ac0788179167a 0x8c59e8041029a 0x8c0658053004a 0x223201ac37d00d6) (w 0x104065810306f6 0x2645b980c100a6 0x9401a808d0046 0xd61cd8768804b))) (q (q (w 0x2e434b81eb0365 0x9403d801d0186 0x1afa029c37d00d6 0x2e60f28223031a) (w 0xe841d28bd30c25 0x83c1118065002a 0x14c59e86330326 0x3be02980230172)) (q (w 0x1c5429680bd0d49 0x5b40df84c506e6 0x2640408061050e 0x27c082819501da) (w 0x30c08e810b007e 0x20404c80ec817b 0xe9440f861281db 0x19400a820f0742)))))))) (q (q (q (q (q (q (q (w 0x159c44a822303ca 0x18401940158ada 0x19dc03f81c701da 0x198c36a848301e6) (w 0x14c00a80bd0dc6 0x8c01280ef0012 0xdf402980230172 0x1c8c2cc871e802b)) (q (w 0x13e452940338e52 0x1324265850d0a96 0xa7425d8b3d0c9a 0x167c0198053834e) (w 0x1ac07280fd007a 0x147c31380250362 0xce00a80230012 0x6cc01f8a650311))) (q (q (w 0x2434387fb023a 0x1b440d386d4807b 0x794107803d00cb 0x9401980c30012) (w 0x5c439440338046 0x3ac0cb8bb7053a 0x180c34385c90922 0x540118b3d0c66)) (q (w 0x6f41bd8080807b 0x6cc0828195122e 0x1fe035811d007e 0x2e65ba8a730e89) (w 0x2f616f80990d32 0x3a4296814f06c5 0x83c1b985770976 0x180c05e81930102)))) (q (q (q (w 0x15b42b388950b7e 0x40c03580c300fe 0x285c030808080ff 0x1140ca81c7037a) (w 0x192a022c06b007e 0x1145a5811d07ee 0x1fc4b187230e3e 0x64a022c1030186)) (q (w 0x1b5424189bd041e 0x11437189370cc6 0x540128023007a 0xd241db403d8066) (w 0x12a4015843708ce 0x189c02980a102b6 0xae59e80f10a3e 0x284015821f0051))) (q (q (w 0x22145f74029834e 0x474014872300e2 0x17f434387fb0a62 0x2cf4319803509ee) (w 0x14c24184ce8053 0xa436886e3126e 0x18cc07e804101d6 0x32c0198015167a)) (q (w 0x8c01280c3007a 0x9640a801586fa 0xa601183cf0206 0x4c41c481bd0205) (w 0x1ac01481ab02fe 0x4ea014c0150046 0x120c05b82070466 0x1fa43c187730886))))) (q (q (q (q (w 0x26c24d86410a3e 0xce05b83ec8057 0x166401788230115 0xc840198765069a) (w 0x1a1c3fd844312d2 0x189c3f484f70bde 0xeac08d402f8a3e 0xbc3b6834d14e6)) (q (w 0xd427b85ef0c06 0xac04d8b3d0c66 0x1b6c1198206805f 0x1b6444486d50022) (w 0x3f4015802f0dc6 0x54011837d0136 0x782008c0250052 0x113400880cf040e))) (q (q (w 0x4600a80230052 0x4400ac2090365 0x3740ea816c8023 0x960d8808c8047) (w 0xa60cd81a9025d 0x2dca015c3170021 0x1e1410840018002 0x8c19c817b056e)) (q (w 0xb7c0b3801d0366 0x3740a4816d012a 0x83c11c40238022 0x3040008022805f) (w 0xdbc18080108003 0x1bc04e402380d6 0x5340d989e70672 0x400880df0046)))) (q (q (q (w 0x85201ec1c30067 0x3c03740418066 0x1040b6810703b6 0x4401e800100c2) (w 0xbc03240018066 0x1b45b9402f84be 0x47401f80168067 0x13dc298856f013e)) (q (w 0x8fc19c81ad005e 0x1ec00e80c302ea 0x6cc008806b0002 0x100c22083d2802f) (w 0xdc1378c1d17d2 0x6c4015851f0c4e 0x4019807b003a 0x60358023002e))) (q (q (w 0x40ba88bb0311 0x52c57540018022 0x1ac0be808d03da 0x62c10e836f020a) (w 0x26f200bc0110002 0xe644e2847d0902 0x67c149800f052e 0x83c0148223002e)) (q (w 0x1ac082817d010a 0x8740c5812306de 0x1e2007c0110002 0x62c0a2812b001a) (w 0x29f418a8bd6802f 0x11f41328271091e 0x340e78079030e 0x214103801701ca)))))) (q (q (q (q (q (w 0x3c19980cf028a 0x44000818b043a 0x17c2af4001802a 0x43a7871b1376) (w 0x22f2006c001129e 0x7240e5869f0436 0x12cc20783610366 0x10841e785250a4e)) (q (w 0x2dcc00681b105be 0x40d882df0132 0x3e1298094801b 0x4e435c400d801a) (w 0x253c377874b0e92 0xb7c04c8b730086 0x3400780010012 0x3c0718180801b))) (q (q (w 0x8aa006c001001a 0x86c62681f9100a 0x4616289ba801f 0x194400ac5d11105) (w 0x5e04f85950366 0x21e40bb8539166a 0x436a874f0e36 0xc841d5849c8047)) (q (w 0x21340d9809f07da 0xa6000871b02ee 0xae018802d1695 0x3600682530181) (w 0xb407087890125 0x186458381770142 0xa7440688490856 0xbe000821b02ae)))) (q (q (q (w 0x51a018c96309a9 0x4a2019c1d7120e 0x1794190839502ba 0x27c016846107da) (w 0x203421586190b7e 0xa6413f402d8436 0x13ec0e6403d846e 0x50c04481b5046e)) (q (w 0x17e40bb8487033a 0x1d3c38d874b0ea2 0x190428f87e90daa 0x10dc14140418936) (w 0x1bcc01e81a70e26 0x151c43c8bb70ed2 0x116024804f0936 0x4413f81eb16ad))) (q (q (w 0x78c0a481b10466 0x5dc24d8547001a 0x1d3a008c1b30002 0x4600080110b2e) (w 0x14e39286eb0189 0x1ca438d894f101a 0x18cc2df84910022 0x502008c001167a)) (q (w 0x18c0a1870d0376 0x4c62682fd0712 0xb1440680830536 0x18cc2df8041129e) (w 0x5dc28f8847167a 0x4c612874e8027 0x1b92009cb3d0b7e 0x1fa400986e30f3e))))) (q (q (q (q (w 0x257c3e040138a3e 0x1ffc0fa8321074a 0x147c3f4855b12d2 0x86c53c8041807e) (w 0x19ac395871b034a 0x1bac39287290da2 0x4600080110026 0x17e28f884703f1)) (q (w 0x7e40d885b3005d 0xa7440685bf0fae 0x1db2032c0010e9e 0x401f804f0676) (w 0x1d3a032c6e300ca 0x19600080650436 0x5dc0fd80170851 0x7240d940178002))) (q (q (w 0x212200bc01700d7 0x40bb86d50cc6 0x19400b806d80d6 0x2428880190a1e) (w 0x6ca00bc3cf0022 0x107c1d1893b063a 0xaa032c3610822 0x1d1401180c91072)) (q (w 0x84c2ba858b00ca 0x95c377874b042e 0x410d8001178e 0x13c19d86228047) (w 0x642878023007e 0x400680110012 0x400b8221002e 0x31c176841c802f)))) (q (q (q (w 0x22f445b86b5010e 0xd840d8820d105a 0xc2011c7250b66 0x14c424402b8906) (w 0x18f4015802310da 0x8e39282570222 0x401f833b14f1 0x4011871a8057)) (q (w 0x18c428780190012 0x5c39486d10056 0xf3c00880090032 0x361be8001001a) (w 0x4dc14c827b0845 0x1d3c4068b2d0436 0x22aa008c6fb0f12 0x5dc00a401786c2))) (q (q (w 0x211c59e85bf0022 0x28404f851f0fd2 0x30c00085310366 0x5dc3bc4011801a) (w 0x211c02c81fd002e 0x474416856d178e 0x42d981b10186 0x5600483cf00d6)) (q (w 0x43a7802f001d 0x5e2b688470922 0x86c01487a9150d 0xd1431181290642) (w 0x7ec0fe81b10972 0x211c2f6801702ee 0x6cc0e4811d0ada 0x5428880c30002))))))) (q (q (q (q (q (q (w 0x461e7800d0022 0x4dc62680331659 0x211c2a3803d0436 0x2cf428f849b0b7e) (w 0x1b436f86cd0922 0x4437181770daa 0x36c38d40118002 0x1bac2488b3d0c66)) (q (w 0x4400087290e4a 0x8c129808e802b 0x243948491079e 0x1c6c03580010436) (w 0x4600886d1002a 0x560ab80d30ddd 0x4400c80130001 0x1c6c10d80408027))) (q (q (w 0x1c7c39587290cd6 0x34061811d046a 0x6400086870ff6 0x3600986d10022) (w 0x7443a240118212 0x40088019009e 0x1140f981a68023 0x4fa009c04f0e8a)) (q (w 0x164c06a82370942 0x180c3a58217036a 0x190427b85ef167a 0x17d43fd811d0936) (w 0x95405081bb0006 0x1014000868710ae 0x7f40fd86230436 0xe000868710ae)))) (q (q (q (w 0xd1420a84110e91 0x1d142c98a7301aa 0x13dc2f78b3d0c06 0x30c000885704aa) (w 0x46434387fb023a 0x1904202800304fa 0xc845e240178936 0x5c088862307da)) (q (w 0x17bc001827d0232 0x27c24d864109ee 0x10140d981a30d0e 0xe1b780190002) (w 0xc3c681a50ea1 0x64343885704aa 0x7fc0fd40038002 0x340088002802f))) (q (q (w 0xe00c80010086 0x1c6a008c0430001 0x439286eb034a 0x8e00186d10032) (w 0xc01184cd14f1 0x25da001c00d0002 0x684240847d07c6 0x170c004813d013e)) (q (w 0x1b6c00086d5101a 0x1f5c0fc81b1051e 0x203442485bf02de 0x1b542cb821b0cc6) (w 0x25a011c001001a 0x16fc24087d710de 0xa610d880d1752 0x8c00881c90db5))))) (q (q (q (q (w 0x8e210813c8023 0x101442b821b002d 0xa200bc0010d0e 0x712014c0010756) (w 0x24210828f00f6 0xa614e80288057 0x109c061809f0045 0xa43118bb70c32)) (q (w 0x4400b80090002 0xc440d9800d0006 0x4a00bc1b3001a 0x4008801700d6) (w 0x44205800c8023 0x2c2c53f40118366 0xac09e809f0856 0x40d280090436))) (q (q (w 0x1c6c39286eb0366 0x1b440008a790e3e 0x1334008800d0006 0x16340644003801a) (w 0xa5c59286a2801b 0x4e039811e8023 0x217a00bc05d0005 0x2f4418740118022)) (q (w 0xb2a011c3ab0596 0xa602786870d26 0x1a7a015c0230e89 0x12bc1e5818313f6) (w 0x55401640318e8a 0x17c414b884903ba 0x2dc0c28aa515f2 0x1a8a016c0010436)))) (q (q (q (w 0x23c097802d12da 0x7244ab81bf0062 0xf3c24885110012 0xb60018001002e) (w 0x5403180c50ed9 0x86c42b86330052 0x1a1c59e885f129e 0x1244000802d0056)) (q (w 0x28a016c0170006 0x1a92018c08701b2 0x714028816d12da 0x1d9400083cf037e) (w 0xb400b80030e8e 0x2dc2e8803a805b 0x1b6c36a821b0392 0x24dc36c80010006))) (q (q (w 0x5c37187ff005a 0x24dc00086d50436 0x8c3a3402d805a 0xa2011c0190e8a) (w 0x64008821b0032 0x6c02d846c8023 0x110c2ad84830156 0x1db4351803f0476)) (q (w 0xd400a8163034a 0x126c42b86330ca2 0x4407e8687167a 0x6400080030046) (w 0x2bc5524011805a 0x25a43ff86db071a 0x1a1c24d86510d2e 0x86c00b86e30886)))))) (q (q (q (q (q (w 0x4436c86d50dca 0xc000802d0032 0x115c22c80908023 0x4440a8002802f) (w 0x2f6c04a400386fa 0xae40014011840a 0x1f40338bfa8033 0x2e40af869e8037)) (q (w 0xa607b81d08047 0x2fa016c7851481 0x54c282888b01f6 0x4c26c8011000a) (w 0x7dc0e48133025a 0x6cc00180010166 0xb400080290436 0x2401440058006))) (q (q (w 0xc000802d000a 0x1460881b2800b 0xa405c40058006 0x4600484f71076) (w 0x170452883b509ad 0x4e43b821b10be 0x1dc03e80d10021 0x160018001000a)) (q (w 0x462f883930ec9 0x7e416f81b101f1 0x442e48857165a 0x243e88127068a) (w 0x2c4099803f1472 0x17c16f80248023 0x2f1c01f801103e2 0x1e1451c8055138a)))) (q (q (q (w 0xc00080b10266 0x2dd42a54011800a 0x492012c0091072 0xb603b800903a6) (w 0x1a9452889c510ed 0x24000821b005a 0x1dc03e8025000a 0x1440a80030022)) (q (w 0x1400d8018800b 0x13c08040038006 0x1a8c1d586970d4e 0x260018450800b) (w 0x171c437883b000a 0x1a7c162880d0b7e 0x2e6c5ab8001021a 0x11aa002c1b30006))) (q (q (w 0x77a008c0030666 0x30c0b04019852e 0x13c0ee86190362 0x86c00181ab0d2e) (w 0x1a7c00180190002 0x30c0e0401b9736 0x44d1811d013e 0x402780030356)) (q (w 0x12012c0030356 0x19a400040058036 0x6c1cf80288037 0x1a8c5ab80030002) (w 0x6e34f8b9b0d4a 0x13c00d8b171091 0x2e6c34f8b570002 0x6e34b86a30d36))))) (q (q (q (q (w 0x13dc2b780250d2d 0x6c5cd800502b2 0xa5c0b78144800b 0x410d880d03f6) (w 0x159c42385bf0006 0x4012804f0ada 0x12c200dc0030356 0xb60f784eb0466)) (q (w 0xc03b80b10381 0xee05984ea8067 0x26f201ec0030219 0x1a8c10d83ab0f6e) (w 0x401b803d0083 0x862022cb570d3e 0x82c09983d300f6 0xc19981b704ea))) (q (q (w 0x79c020800080a3 0x2d5c34f800500a2 0x43c43b4041808a 0x1764295834502d6) (w 0x25ec20a83770626 0x16fc43783ab107a 0x20342e28895002e 0x11943518017806e)) (q (w 0x104000869f000a 0x5dc00b404596ae 0x43c3518069005a 0x1694022844d058a) (w 0xc01b880d0b7e 0x104000869f000a 0x217a00bc1b316ae 0xcc002402d8662)))) (q (q (q (w 0x6c46264033802e 0x6142df82250fae 0x1674073880d02de 0x33c08b8001016a) (w 0x14b201bc00303d2 0x9c413284ad14ae 0x6141578225037a 0x78405880e70522)) (q (w 0x1a7c00281e9006e 0xcc0018017019e 0x56400c885e8067 0x5c34f80010066) (w 0x5c002800b0006 0xf540038714800b 0x25da005c0030922 0x6ba00bc00306f6))) (q (q (w 0x3fc24687ef0372 0x1c19388290042 0x6fc17d83b302da 0x2c030801707ae) (w 0x42058491003e 0x141c481ab0556 0x1a1a003c1b30006 0x1144087400b804e)) (q (w 0x2d5c000869f10be 0xc00283890356 0x3445cd81b3000e 0x13c2574005800a) (w 0x5e1b684e8800f 0x2e001800b0001 0x197a004c0090365 0x6ca00cc42f07ee))))))))) (q (q (q (q (q (w 0x269400c401f807a 0x1d1441c849d0642 0x1eec340401990f2 0x18cc04f88df014a) (w 0x11bc31087b1004e 0x6402b87850882 0x12440bb80cd0906 0x4001874f0e96)) (q (w 0x2438d87490366 0x2c1c1414019803e 0x10ac2df804f0b4a 0x8610d829d101a) (w 0x8cc3dd84f10095 0x169414182811322 0x224421585bf007e 0x86c010829d101a))) (q (q (w 0xba010c0030002 0x9e0008767009e 0x186458383fb0225 0x225401a821b1092) (w 0x32017c80d0b8a 0x9c0178049085a 0x54007857703b2 0x16fc2e287d7112a)) (q (w 0x86c014829d101a 0xe44c8400d8002 0x31340fc87af007e 0xa7440685bf0fae) (w 0x2942ee835d0362 0x27c05080f5001a 0x2424880030042 0x400c821b003e)))) (q (q (q (w 0x11cc0a840098366 0x1bac10d871f12c6 0x7ac002400d8e4a 0x1ca4241800d0366) (w 0x7c00080190012 0x5dc24180d68013 0x1b4433186e3101a 0x7c00180090daa)) (q (w 0x5c43a740098002 0x225400181ab0036 0x942b386030ada 0x120c2a481de801b) (w 0x1b5437189370436 0xe242488011001a 0x400180090356 0x3624184708013))) (q (q (w 0x2004c37d0011 0x2b41214007800e 0x3e0d980050006 0x6cc000840b0055) (w 0x102c0144011801e 0x4400781b30002 0x32c2cb80008023 0x6610d884a802b)) (q (w 0x21e43a28017044d 0x1a00bc74b0dde 0x1d1200dc003058e 0xb1c002801b0686) (w 0x2c1c1b2401b8006 0xb1c0008007176e 0xc0f7801b0466 0xd0c0088009089a))))) (q (q (q (q (w 0x6cc0028003058e 0x220a003c00300ea 0x6cc05283691212 0x2c1c48651013e) (w 0x16a40bb80170936 0xc3a5874f0e92 0x1c00880090002 0x2e0038009002a)) (q (w 0x29e408e80310809 0x12fc05d40158dd6 0xda415182a11512 0xf5c00a804b005a) (w 0x1c94375844d0006 0x18cc39487230e56 0x6cc0008331167a 0x1c6c19884f70ade))) (q (q (w 0x1c00880090016 0x90c04f8018800f 0x6cc36880030002 0x5dc1b2400b8466) (w 0x74119800b0dc6 0x2402186d10002 0x1c33186d50002 0x5645628024800f)) (q (w 0x6aa005c009000e 0x1b9436d8003009a 0x2400381590016 0x2a427e400786fa) (w 0x1c0d980050006 0x1c20580228013 0x6cc0078b3d0c06 0x294400240098012)))) (q (q (q (w 0x4c004400b800e 0x26000800f000e 0x4d41018a5117f5 0x2600380050012) (w 0x1d3c3a281770019 0x29cc3b6400d8e36 0x171c24184191076 0xa7440689bd008e)) (q (w 0x194a007c81f0fae 0x1c7c35a87290832 0x207c3eb8501001e 0x14001815f0076) (w 0x344e28bc7000e 0x2c0d980010012 0x61be800701a2 0xfd40f081e90899))) (q (w 0xa9c0b681cf031e 0x704148811500ee 0x406780a701ce 0x28003000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h31 h44 h48 h55 h56 h59 h60 h67 h95 h97 h112 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1158,Z2299,Z3756⟩,⟨Z405,(R (R Z1364 u31 31) u59 59),Z2647,(R Z3903 u96 96)⟩,⟨Z700,Z1623,(R u126 Z2998 126),Z4017⟩,⟨(R u67 Z949 67),(R u98 Z1943 98),Z3500,Z4126⟩⟩,⟨⟨(R u67 Z177 67),Z1199,(R u126 Z2363 126),Z3792⟩,⟨Z524,(R u60 Z1407 60),Z2719,(R Z3926 u12 12)⟩,⟨(R Z750 u31 31),Z1746,(R u128 (R u126 Z3216 126) 128),(R Z4039 u43 43)⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),Z3560,(R u82 Z998 82)⟩⟩,⟨⟨Z302,Z1254,Z2488,Z3837⟩,⟨(R Z616 u108 108),Z1466,(R Z2778 u62 62),Z3951⟩,⟨Z791,(R u98 Z1841 98),Z3327,Z4062⟩,⟨Z1046,(R (R Z2063 u112 112) u120 120),Z3615,Z1046⟩⟩,⟨⟨(R u67 Z343 67),(R u18 Z1302 18),(R u98 (R u82 Z2586 82) 98),Z3872⟩,⟨Z643,Z1501,(R Z2933 u59 59),Z3974⟩,⟨(R u82 Z906 82),Z1892,Z3445,Z4093⟩,⟨(R u18 Z1094 18),(R Z2166 u108 108),Z3663,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1179 u95 95) u119 119),Z2309,Z3762⟩,⟨(R u1 Z420 1),Z1375,(R u60 (R u56 Z2665 56) 60),Z3908⟩,⟨Z704,(R (R Z1631 u31 31) u64 64),(R u60 (R u44 Z3087 44) 60),Z4022⟩,⟨(R u67 Z960 67),Z1958,Z3519,Z4141⟩⟩,⟨⟨(R u1 Z206 1),Z1214,(R u126 Z2375 126),Z3810⟩,⟨Z545,(R (R Z1442 u96 96) u124 124),(R Z2724 u55 55),(R Z3933 u12 12)⟩,⟨Z761,Z1778,(R u126 Z3221 126),Z4044⟩,⟨(R u82 Z1009 82),(R u56 Z2014 56),Z3575,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,Z1262,Z2513,Z3849⟩,⟨Z621,(R Z1470 u31 31),(R u56 Z2872 56),Z3956⟩,⟨Z804,Z1855,Z3335,(R Z4069 u96 96)⟩,⟨Z1058,(R (R Z2088 u42 42) u43 43),Z3619,Z1058⟩⟩,⟨⟨Z353,(R u82 Z1322 82),Z2598,Z3882⟩,⟨Z660,Z1508,Z2946,Z3981⟩,⟨(R u82 Z912 82),Z1905,Z3462,Z4106⟩,⟨(R u82 Z1108 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3682,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1184,(R (R Z2326 u111 111) u125 125),Z3769⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2700,Z3913⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R u63 Z3136 63),Z4027⟩,⟨Z970,(R Z1979 u55 55),Z3536,Z4147⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1234 u96 96) u120 120),(R u63 (R u48 Z2392 48) 63),Z3823⟩,⟨(R u67 Z555 67),Z1447,Z2745,Z3940⟩,⟨(R (R Z775 u95 95) u111 111),(R u67 Z1782 67),(R (R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63) u64 64),Z4051⟩,⟨Z1023,(R u56 (R u48 Z2025 48) 56),Z3589,Z1023⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z1282 u73 73) u81 81),(R (R Z2539 u81 81) u97 97),Z3861⟩,⟨Z628,Z1479,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3964⟩,⟨(R (R Z826 u96 96) u112 112),Z1868,Z3359,(R Z4074 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2102,Z3635,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z379,(R u82 Z1329 82),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R (R Z670 u69 69) u73 73),(R u126 Z1533 126),(R (R Z2959 u123 123) u125 125),Z3989⟩,⟨Z922,(R u34 Z1916 34),Z3467,Z4111⟩,⟨Z1129,Z2276,Z3688,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R Z165 u2 2) u3 3) u12 12) u36 36),Z1190,(R u48 Z2333 48),Z3784⟩,⟨Z504,Z1395,Z2708,(R Z3922 u12 12)⟩,⟨Z735,(R u98 Z1739 98),(R u63 Z3140 63),Z4034⟩,⟨(R u18 Z981 18),Z1985,Z3542,Z4159⟩⟩,⟨⟨Z288,Z1242,(R u48 (R u44 Z2446 44) 48),Z3830⟩,⟨Z612,Z1456,(R (R Z2752 u119 119) u125 125),(R Z3946 u96 96)⟩,⟨(R u48 Z781 48),(R u67 Z1792 67),Z3321,Z4057⟩,⟨Z1038,Z2044,Z3596,Z1038⟩⟩,⟨⟨(R u67 Z333 67),(R u18 Z1290 18),(R u34 (R u18 Z2560 18) 34),Z3865⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),Z2917,Z3969⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z3397,Z4083⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3644,(R u18 Z1083 18)⟩⟩,⟨⟨Z401,Z1344,(R (R Z2641 u119 119) u123 123),Z3898⟩,⟨Z692,(R u126 Z1546 126),Z2965,Z4002⟩,⟨(R Z938 u3 3),(R u98 Z1932 98),Z3493,(R Z4118 u43 43)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2285,Z3735,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1161,Z2300,Z3758⟩,⟨(R u1 Z408 1),(R (R Z1366 u31 31) u59 59),(R u60 (R u56 Z2652 56) 60),Z3904⟩,⟨Z701,(R (R Z1628 u31 31) u64 64),(R u126 Z3010 126),Z4018⟩,⟨Z950,(R u98 Z1944 98),Z3505,Z4127⟩⟩,⟨⟨Z184,(R u56 Z1200 56),Z2364,Z3801⟩,⟨(R (R (R Z536 u3 3) u12 12) u43 43),(R u60 Z1412 60),Z2720,(R Z3928 u12 12)⟩,⟨Z751,(R (R (R Z1768 u3 3) u36 36) u43 43),(R u128 (R u126 Z3217 126) 128),Z4040⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3561,(R u82 Z1000 82)⟩⟩,⟨⟨Z308,Z1256,Z2499,Z3839⟩,⟨Z618,Z1467,(R u126 Z2787 126),Z3953⟩,⟨(R u48 Z792 48),(R Z1850 u108 108),Z3328,(R Z4065 u96 96)⟩,⟨Z1048,Z2064,Z3616,Z1048⟩⟩,⟨⟨(R u67 Z344 67),(R u18 Z1306 18),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z647,Z1502,(R Z2934 u59 59),Z3975⟩,⟨(R u82 Z907 82),(R (R Z1900 u69 69) u97 97),Z3452,Z4097⟩,⟨(R u18 Z1095 18),Z2211,Z3665,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1180 u95 95) u119 119),Z2320,Z3763⟩,⟨(R u1 Z421 1),Z1381,Z2683,Z3910⟩,⟨Z706,(R u34 (R u1 Z1663 1) 34),(R u60 (R u44 Z3091 44) 60),(R Z4023 u43 43)⟩,⟨Z961,Z1962,Z3521,Z4142⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1230 u96 96) u120 120),(R Z2377 u112 112),Z3813⟩,⟨(R u67 Z546 67),(R (R Z1443 u96 96) u124 124),(R Z2726 u55 55),(R Z3934 u12 12)⟩,⟨(R Z772 u111 111),(R u67 Z1779 67),(R u126 Z3222 126),Z4045⟩,⟨(R u82 Z1011 82),(R u56 (R u48 Z2019 48) 56),Z3577,(R u82 Z1011 82)⟩⟩,⟨⟨Z315,Z1265,Z2525,Z3854⟩,⟨Z622,(R Z1471 u31 31),(R u56 Z2875 56),Z3958⟩,⟨Z805,Z1856,Z3337,(R Z4071 u96 96)⟩,⟨Z1064,Z2091,Z3620,Z1064⟩⟩,⟨⟨Z362,(R u82 Z1323 82),Z2604,Z3883⟩,⟨(R (R Z665 u69 69) u73 73),Z1512,Z2947,Z3983⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),Z3463,Z4107⟩,⟨(R u82 Z1109 82),(R (R Z2220 u108 108) u123 123),Z3683,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u56 Z1186 56),(R (R Z2328 u111 111) u125 125),Z3771⟩,⟨(R (R (R Z483 u2 2) u12 12) u42 42),(R (R Z1392 u95 95) u123 123),Z2705,Z3915⟩,⟨Z722,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u42 42),(R u63 Z3137 63),Z4028⟩,⟨(R u18 Z971 18),(R Z1982 u55 55),Z3538,Z4148⟩⟩,⟨⟨Z247,Z1235,(R u63 Z2396 63),Z3826⟩,⟨(R u67 Z556 67),Z1453,(R (R Z2747 u119 119) u125 125),Z3943⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,Z3317,Z4053⟩,⟨Z1025,(R u48 Z2026 48),Z3591,Z1025⟩⟩,⟨⟨(R Z323 u3 3),(R (R Z1285 u73 73) u81 81),Z2541,Z3862⟩,⟨Z630,Z1481,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3965⟩,⟨(R (R Z829 u96 96) u112 112),Z1872,Z3384,(R Z4076 u96 96)⟩,⟨Z1076,(R (R Z2112 u73 73) u97 97),Z3639,Z1076⟩⟩,⟨⟨Z393,(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),(R Z3895 u12 12)⟩,⟨Z671,(R u126 Z1535 126),(R (R Z2960 u123 123) u125 125),Z3993⟩,⟨Z924,(R u34 Z1917 34),Z3488,(R Z4114 u43 43)⟩,⟨Z1135,Z2281,Z3697,Z1135⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u56 Z1191 56),(R u48 Z2344 48),Z3787⟩,⟨(R (R Z509 u66 66) u73 73),Z1399,Z2709,(R Z3923 u12 12)⟩,⟨(R Z747 u31 31),(R u98 Z1740 98),(R Z3149 u62 62),(R Z4035 u96 96)⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z3543,(R u18 Z983 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1247,(R u48 (R u44 Z2448 44) 48),Z3831⟩,⟨(R Z613 u108 108),Z1457,Z2753,Z3947⟩,⟨Z785,(R u98 Z1826 98),Z3323,Z4058⟩,⟨Z1039,(R Z2059 u112 112),Z3602,Z1039⟩⟩,⟨⟨Z334,(R u18 Z1293 18),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),Z2919,(R Z3970 u43 43)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z3399,Z4087⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3649,(R u18 Z1087 18)⟩⟩,⟨⟨Z402,Z1349,(R (R Z2642 u119 119) u123 123),Z3900⟩,⟨Z694,(R Z1547 u96 96),(R u60 Z2969 60),Z4005⟩,⟨(R Z940 u3 3),(R u98 Z1936 98),Z3495,(R Z4119 u43 43)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2286,Z3738,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z1176 u95 95),Z2302,Z3760⟩,⟨(R u1 Z414 1),(R (R Z1367 u31 31) u59 59),(R u56 Z2654 56),Z3906⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),(R Z3015 u124 124),(R Z4019 u96 96)⟩,⟨(R u67 Z951 67),(R u98 Z1948 98),Z3506,Z4128⟩⟩,⟨⟨Z185,(R u56 Z1202 56),(R u126 Z2365 126),Z3803⟩,⟨(R u67 Z543 67),Z1423,(R Z2721 u55 55),(R (R Z3929 u12 12) u43 43)⟩,⟨Z752,(R (R (R Z1770 u3 3) u36 36) u43 43),(R u128 (R u126 Z3218 126) 128),Z4042⟩,⟨(R u82 Z1007 82),Z2011,Z3572,(R u82 Z1007 82)⟩⟩,⟨⟨Z309,Z1259,Z2511,Z3842⟩,⟨Z619,(R Z1468 u31 31),(R u126 Z2788 126),Z3954⟩,⟨(R u48 Z793 48),Z1852,Z3331,(R Z4067 u96 96)⟩,⟨Z1051,Z2083,Z3617,Z1051⟩⟩,⟨⟨(R u67 Z345 67),(R u82 Z1316 82),Z2594,Z3880⟩,⟨Z648,Z1503,(R Z2935 u59 59),Z3976⟩,⟨(R u82 Z909 82),(R (R Z1901 u69 69) u97 97),Z3456,(R Z4103 u43 43)⟩,⟨(R u82 Z1103 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3670,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1181 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨(R u1 Z423 1),(R Z1388 u95 95),(R (R Z2694 u120 120) u124 124),Z3911⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4024⟩,⟨(R u67 Z962 67),Z1965,Z3524,Z4143⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1232 u96 96) u120 120),(R u63 (R u48 Z2385 48) 63),Z3816⟩,⟨(R u67 Z547 67),(R (R Z1445 u96 96) u124 124),Z2733,(R Z3935 u12 12)⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,(R u126 (R Z3228 u125 125) 126),Z4047⟩,⟨(R u82 Z1012 82),(R u48 Z2020 48),Z3578,(R u82 Z1012 82)⟩⟩,⟨⟨Z316,Z1268,(R (R Z2537 u81 81) u97 97),Z3858⟩,⟨Z624,(R Z1473 u31 31),(R u56 Z2878 56),Z3961⟩,⟨Z808,Z1866,Z3339,(R Z4072 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2093,Z3632,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z377,(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R (R Z666 u69 69) u73 73),Z1514,Z2948,Z3985⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1910 34),Z3464,Z4108⟩,⟨(R u82 Z1113 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3684,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1187,Z2329,Z3773⟩,⟨Z497,(R (R Z1393 u95 95) u123 123),Z2706,(R Z3918 u12 12)⟩,⟨Z723,(R u98 Z1735 98),(R u63 Z3138 63),Z4029⟩,⟨(R u18 Z972 18),(R Z1983 u55 55),Z3539,Z4153⟩⟩,⟨⟨Z262,Z1236,(R u63 Z2398 63),Z3828⟩,⟨Z557,Z1454,(R (R Z2748 u119 119) u125 125),Z3944⟩,⟨Z777,(R u67 Z1790 67),Z3318,(R Z4054 u43 43)⟩,⟨Z1027,(R u56 (R u48 Z2031 48) 56),Z3593,Z1027⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1286 u73 73) u81 81),(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z631,Z1490,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3966 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1874,Z3385,Z4079⟩,⟨(R u18 Z1077 18),(R (R Z2114 u73 73) u97 97),Z3641,(R u18 Z1077 18)⟩⟩,⟨⟨Z399,(R u82 Z1334 82),Z2623,Z3896⟩,⟨Z680,(R u126 Z1536 126),(R (R Z2961 u123 123) u125 125),(R Z3995 u43 43)⟩,⟨Z926,(R u34 Z1918 34),Z3489,(R Z4116 u43 43)⟩,⟨Z1141,Z2283,Z3703,Z1141⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u56 Z1192 56),(R (R Z2354 u42 42) u62 62),Z3789⟩,⟨(R (R Z510 u66 66) u73 73),(R u60 Z1401 60),Z2710,(R Z3924 u12 12)⟩,⟨(R Z748 u31 31),(R u98 Z1742 98),(R u128 (R u126 Z3214 126) 128),Z4036⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),Z3553,(R u18 Z985 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1248,(R u48 (R u44 Z2453 44) 48),Z3832⟩,⟨(R Z614 u108 108),Z1464,(R u56 Z2756 56),Z3949⟩,⟨(R u48 Z786 48),(R u98 Z1828 98),Z3324,Z4059⟩,⟨Z1043,(R (R Z2061 u112 112) u120 120),Z3613,Z1043⟩⟩,⟨⟨Z335,(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),Z2921,Z3971⟩,⟨(R u18 Z894 18),Z1881,Z3420,Z4088⟩,⟨(R u18 Z1088 18),(R u98 Z2152 98),Z3651,(R u18 Z1088 18)⟩⟩,⟨⟨Z403,Z1355,(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨Z695,Z1617,(R (R Z2990 u42 42) u62 62),Z4007⟩,⟨(R Z941 u3 3),(R u98 Z1937 98),Z3496,(R Z4121 u43 43)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2296,Z3739,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1177 u95 95) u119 119),Z2307,Z3761⟩,⟨(R u1 Z417 1),Z1369,(R u60 Z2656 60),(R Z3907 u43 43)⟩,⟨Z703,(R (R Z1630 u31 31) u64 64),(R u60 (R u44 Z3085 44) 60),Z4020⟩,⟨Z952,(R u98 Z1949 98),Z3517,Z4130⟩⟩,⟨⟨(R u1 Z205 1),Z1211,(R u126 Z2374 126),Z3806⟩,⟨Z544,Z1428,(R Z2722 u55 55),(R Z3930 u12 12)⟩,⟨Z755,Z1777,(R u128 (R u126 Z3219 126) 128),Z4043⟩,⟨(R u82 Z1008 82),(R u48 Z2013 48),Z3574,(R u82 Z1008 82)⟩⟩,⟨⟨Z310,Z1260,Z2512,Z3847⟩,⟨Z620,(R Z1469 u31 31),(R Z2802 u120 120),Z3955⟩,⟨(R u48 Z797 48),Z1854,Z3333,(R (R Z4068 u43 43) u96 96)⟩,⟨Z1053,(R (R Z2086 u42 42) u43 43),Z3618,Z1053⟩⟩,⟨⟨Z346,(R u82 Z1319 82),Z2597,Z3881⟩,⟨Z654,Z1506,(R Z2938 u59 59),Z3978⟩,⟨(R u82 Z910 82),(R (R Z1903 u69 69) u97 97),Z3460,Z4104⟩,⟨(R u82 Z1107 82),(R (R Z2218 u108 108) u111 111),Z3680,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1182,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),(R (R Z2699 u120 120) u124 124),Z3912⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R u63 Z3135 63),Z4026⟩,⟨(R u67 Z963 67),Z1971,Z3525,Z4144⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1233 u96 96) u120 120),(R u63 (R u48 Z2390 48) 63),Z3817⟩,⟨Z548,(R (R Z1446 u96 96) u124 124),Z2736,(R Z3937 u12 12)⟩,⟨(R (R Z774 u95 95) u111 111),(R u67 Z1781 67),(R u63 Z3239 63),(R Z4050 u96 96)⟩,⟨Z1021,(R u56 Z2021 56),Z3579,Z1021⟩⟩,⟨⟨Z320,Z1274,(R (R Z2538 u81 81) u97 97),Z3860⟩,⟨Z626,Z1478,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3963⟩,⟨Z814,Z1867,Z3341,(R Z4073 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2096,Z3633,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z378,(R u82 Z1328 82),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1525 u62 62),Z2958,(R Z3987 u96 96)⟩,⟨Z917,(R u34 Z1911 34),Z3465,Z4109⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3686,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u56 Z1189 56),(R u48 Z2331 48),Z3774⟩,⟨Z498,Z1394,Z2707,(R Z3919 u12 12)⟩,⟨Z724,(R u98 Z1736 98),(R u63 Z3139 63),Z4031⟩,⟨(R u18 Z973 18),(R Z1984 u55 55),Z3540,Z4155⟩⟩,⟨⟨Z287,Z1239,(R u63 Z2402 63),Z3829⟩,⟨(R u67 Z558 67),Z1455,(R (R Z2750 u119 119) u125 125),Z3945⟩,⟨Z780,(R u67 Z1791 67),Z3319,Z4055⟩,⟨Z1037,Z2041,Z3594,Z1037⟩⟩,⟨⟨(R u67 Z332 67),Z1288,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),Z2912,Z3967⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z3395,(R Z4081 u43 43)⟩,⟨(R u18 Z1081 18),(R (R Z2115 u73 73) u97 97),Z3642,(R u18 Z1081 18)⟩⟩,⟨⟨Z400,Z1341,Z2636,Z3897⟩,⟨Z681,(R u126 Z1545 126),(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨Z935,(R u34 Z1922 34),Z3491,(R Z4117 u43 43)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2284,Z3704,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u56 Z1197 56),(R u126 Z2361 126),Z3791⟩,⟨Z512,(R u60 Z1403 60),Z2718,(R (R Z3925 u12 12) u96 96)⟩,⟨(R Z749 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 (R u126 Z3215 126) 128),Z4038⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z3559,(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1251,(R (R u48 Z2459 48) u64 64),Z3835⟩,⟨(R Z615 u108 108),Z1465,(R u56 Z2757 56),(R Z3950 u43 43)⟩,⟨(R u48 Z787 48),(R u98 Z1837 98),Z3325,Z4060⟩,⟨Z1044,(R (R Z2062 u112 112) u120 120),Z3614,Z1044⟩⟩,⟨⟨Z336,(R u18 Z1299 18),(R u98 (R u82 Z2583 82) 98),Z3869⟩,⟨Z638,Z1500,Z2932,Z3973⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,Z3424,Z4091⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z3661,(R u18 Z1089 18)⟩⟩,⟨⟨Z404,(R (R Z1363 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨Z698,Z1620,(R u126 Z2997 126),Z4011⟩,⟨Z948,(R u98 Z1942 98),Z3498,Z4125⟩,⟨Z1156,Z2297,Z3745,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
