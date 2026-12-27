import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10201096216) (lf 90119) (lf 90119)) (lf 88858040197222780681601030) (lf 13893197963) (lf 16175194343)) (node (node (lf 113811198697611) (lf 16644333688) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 118211795902611) (lf 136905641238713)) (node (node (lf 47830836371463) (lf 136353804124246) (lf 47830836371463) (lf 47830836371463)) (lf 12685058227) (lf 119311441666201) (lf 3162407)) (node (lf 88521357582479) (lf 8389107757) (lf 1908965) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (lf 3288670217) (lf 15906611405) (lf 141303419347121)) (node (node (lf 97316511015049) (lf 102266795671606) (lf 97316511015049) (lf 97316511015049)) (lf 3288719405) (lf 14832804051) (lf 8389501021)) (node (node (lf 963870386419851410) (lf 1876092) (lf 963870386419851410) (lf 963870386419851410)) (lf 828762948696850582) (lf 1802442) (lf 3424565)) (node (lf 2214830105) (lf 811075) (lf 1071983720075411622) (lf 3244397))) (node (node (node (lf 9597722763) (lf 113260301500446) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 53331750412361) (lf 134706483716275)) (node (node (lf 3422773267) (lf 12483076154) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 119311441748119) (lf 3227907)) (node (lf 6789122479188201341064) (lf 8120639513) (lf 123709890863261) (lf 3178821)) (node (lf 123705863905425) (lf 127008023060679) (lf 136904835915945) (lf 3162491))) (node (node (node (lf 25840603750411) (lf 548899) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 132506252353741) (lf 136905641320661)) (node (node (lf 99516339658901) (lf 1015875) (lf 99516339658901) (lf 99516339658901)) (lf 133603213631667) (lf 66526426882073) (lf 3522841)) (node (lf 85837127663781805736280076) (lf 3959840811) (lf 141302345441441) (lf 3277139)) (node (lf 1417379) (lf 13490512009) (lf 15235375275) (lf 113259361976336)))) (node (node (node (node (lf 9518817198302440800262) (lf 10201374744) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 6241755211) (lf 1958095)) (node (node (lf 927837190414786698) (lf 102266258800686) (lf 927837190414786698) (lf 927837190414786698)) (lf 1360113478899384334) (lf 16309215443) (lf 1153058410180968664)) (node (node (lf 100615582834835) (lf 131956428636256) (lf 100615582834835) (lf 100615582834835)) (lf 12416622741) (lf 136903762026649) (lf 3309867)) (node (lf 87971601760398) (lf 103916399599773) (lf 1612345848116297798) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 15369207836) (lf 92919001391241) (lf 92919001391241)) (lf 7046766601) (lf 1504246261309063238) (lf 9445818464107210014896)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 16443449557) (lf 68727329235005)) (node (node (lf 84626873552489231146975240) (lf 15436054630) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 100617260679318) (lf 68725987057749) (lf 3506487)) (node (lf 2214797329) (lf 1745097) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 13624500363) (lf 15369224222) (lf 13624500363) (lf 13624500363)) (lf 96218878664843) (lf 62128917192781) (lf 134156727894194)) (node (node (lf 12013707411) (lf 133053390143546) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 972895731106496662) (lf 3350935)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 53332555800609) (lf 3342661)) (node (lf 319523) (lf 126458200129735) (lf 136904835670185) (lf 3375485))) (node (node (node (lf 43432789794823) (lf 14362001443) (lf 43432789794823) (lf 43432789794823)) (lf 4094009357) (lf 123709085524113) (lf 1103514964915290292)) (node (node (lf 1237015) (lf 15369617486) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3522845)) (node (lf 121508719730837) (lf 12617998514) (lf 1153045214430691488) (lf 3424599)) (node (lf 1876137) (lf 15638143177) (lf 129757540335786) (lf 126453501706256)))) (node (node (node (node (lf 10872832138) (lf 133051108442136) (lf 10872832138) (lf 10872832138)) (lf 1035927981128999074) (lf 7315529805) (lf 16040714415)) (node (node (lf 44532435656719) (lf 123156980039726) (lf 44532435656719) (lf 44532435656719)) (lf 96218744414351) (lf 1089988771796639890) (lf 1153058409375531192)) (node (node (lf 118209782161559) (lf 15435874405) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 136903761928345) (lf 3457327)) (node (lf 18144022470673) (lf 175925887434800) (lf 128108608643271) (lf 3457383))) (node (node (node (lf 1138699) (lf 136349911810076) (lf 1138699) (lf 1138699)) (lf 15637749927) (lf 1071971074416656582) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850312) (lf 131953610063926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288670225) (lf 1761367) (lf 2097390)) (node (node (lf 101715094462613) (lf 136355683172466) (lf 101715094462613) (lf 101715094462613)) (lf 3825655849) (lf 68725987057693) (lf 3350935)) (node (lf 88521357631633) (lf 1876181) (lf 66528037642281) (lf 3178869))) (node (node (node (lf 86321394720907) (lf 136350046027806) (lf 86321394720907) (lf 86321394720907)) (lf 11611234443) (lf 132505178595533) (lf 2007157)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (lf 32439150206995) (lf 1777753) (lf 3547567)) (node (lf 32437673631771) (lf 136901614182553) (lf 1585320401323032608) (lf 3293515)) (node (lf 1368227) (lf 5973352521) (lf 16040960203) (lf 83572547584016))) (node (node (node (lf 87420906365067) (lf 1876131) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 8855378520966094717072) (lf 66527500640313)) (node (node (lf 47830836387863) (lf 136353267253326) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 103972048137830297449857048) (lf 3490079)) (node (lf 990895282853224596) (lf 1548349) (lf 13060808269526108487714) (lf 3293529)) (node (lf 1026919682631073954) (lf 1663051) (lf 68727060930605) (lf 9664692240)))) (node (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 15906480331) (lf 1657386792527921200)) (node (node (lf 82209907429036952849072136) (lf 131953073193006) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1071953480082866318) (lf 7852433491) (lf 207816020082746)) (node (node (lf 118209782210711) (lf 16241279077) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3277107)) (node (lf 53328528793625) (lf 1441184869865881632) (lf 1071984270166999206) (lf 3211625))) (node (node (node (lf 5033287691) (lf 95668115193886) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 1071970524325265550) (lf 64329148424243)) (node (node (lf 1812111379) (lf 12482797626) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 1540279456911474710) (lf 141303889133792)) (node (lf 119309428007063) (lf 3825639449) (lf 15101304989) (lf 3473729)) (node (lf 123705863954577) (lf 56630687948871) (lf 136905372803303) (lf 3424633))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 12550758539) (lf 114912858284177) (lf 68727597867061)) (node (node (lf 46731190542357) (lf 15435874371) (lf 46731190542357) (lf 46731190542357)) (lf 102816485367955) (lf 53332287348809) (lf 3457297)) (node (lf 1286173) (lf 1531963) (lf 141302345474257) (lf 3457359)) (node (lf 368681) (lf 7047028745) (lf 15906463915) (lf 95667175669776))) (node (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 30238650327059) (lf 15369683030) (lf 30238650327059) (lf 30238650327059)) (lf 4094074901) (lf 123709622509769) (lf 3227941)) (node (lf 1288047087694594070) (lf 8389107771) (lf 860261) (lf 3408225)) (node (lf 56628540153895) (lf 1679563) (lf 15906480301) (lf 10939990040))))) (node (node (node (node (node (lf 155659) (lf 113259898847256) (lf 155659) (lf 155659)) (lf 88859811120682653817520134) (lf 1663115) (lf 16175194319)) (node (node (lf 113811198828687) (lf 1015843) (lf 113811198828687) (lf 113811198828687)) (lf 26941189316623) (lf 16309199059) (lf 141303956185305)) (node (node (lf 47832447049751) (lf 14362312790) (lf 47832447049751) (lf 47832447049751)) (lf 12148170901) (lf 136903762043033) (lf 3227943)) (node (lf 87971601760398) (lf 8389107741) (lf 1941733) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 113260167282716) (lf 40133852274697) (lf 40133852274697)) (lf 7046832169) (lf 14832738445) (lf 141303419314353)) (node (node (lf 114908697059465) (lf 12214362166) (lf 114908697059465) (lf 114908697059465)) (lf 62125695688749) (lf 16443416787) (lf 8389500989)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 101167352135846) (lf 14765670602) (lf 3359031)) (node (lf 2214830097) (lf 696397) (lf 1908841) (lf 3285391))) (node (node (node (lf 11476770955) (lf 117658348077086) (lf 11476770955) (lf 11476770955)) (lf 25841543503883) (lf 62128917192783) (lf 134706483585203)) (node (node (lf 5570256915) (lf 15369453626) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 119311441649815) (lf 3285391)) (node (lf 7969714099905612644488) (lf 94300641405253634983526424) (lf 1008927826794610844) (lf 3227973)) (node (lf 1008894837821505688) (lf 127008023109831) (lf 136905372803273) (lf 3187075))) (node (node (node (lf 43432789794827) (lf 1335363) (lf 43432789794827) (lf 43432789794827)) (lf 3020251149) (lf 123709085556881) (lf 136905641320629)) (node (node (lf 117108525703317) (lf 117661569302606) (lf 117108525703317) (lf 117108525703317)) (lf 133602945163411) (lf 66526963769429) (lf 3244315)) (node (lf 121506840682645) (lf 3959840795) (lf 141302345375905) (lf 3293523)) (node (lf 1482915) (lf 14564335817) (lf 130857723248842) (lf 117657408552976)))) (node (node (node (node (lf 1204363) (lf 15369175064) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 7315497035) (lf 1958063)) (node (node (lf 927837191354318991) (lf 11677491246) (lf 927837191354318991) (lf 927837191354318991)) (lf 1360112928808026126) (lf 14430134419) (lf 1153058410180968632)) (node (node (lf 118207768879251) (lf 133055940280416) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 136904298930377) (lf 3326251)) (node (lf 10671538318) (lf 103916332548268) (lf 1612345848116297766) (lf 3342691))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 11879653543) (lf 1504246261309063182) (lf 8892402629997261095088)) (node (node (lf 7674566190327676371080) (lf 12214640694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703087) (lf 16443482325) (lf 68726792364093)) (node (node (lf 84628054252200188107210772) (lf 133057014022256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 53332555767837) (lf 3522871)) (node (lf 6509830169) (lf 1876169) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 909820592747806859) (lf 126454441230366) (lf 909820592747806859) (lf 909820592747806859)) (lf 11745468587) (lf 62128917192777) (lf 134156727763122)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 32439284441139) (lf 118761685926038) (lf 3449251)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 53332287299617) (lf 3211591)) (node (lf 352291) (lf 1646665) (lf 8855486620552901755048) (lf 3391869))) (node (node (node (lf 43433863536647) (lf 14362632278) (lf 43433863536647) (lf 43433863536647)) (lf 7315365933) (lf 132505178546321) (lf 1117027413064843444)) (node (node (lf 17044108140563) (lf 126457662455886) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 53332287234073) (lf 3359007)) (node (lf 121508719730829) (lf 12617998506) (lf 1153045214430625952) (lf 3473751)) (node (lf 1482925) (lf 14564270217) (lf 130857051963562) (lf 131951059927056)))) (node (node (node (node (lf 1006706695) (lf 136349643374616) (lf 1006706695) (lf 1006706695)) (lf 1035927981531652258) (lf 7315628109) (lf 1974385)) (node (node (lf 44533509529617) (lf 11677769774) (lf 44533509529617) (lf 44533509529617)) (lf 131403384971407) (lf 1744981) (lf 1024115)) (node (node (lf 100615985488019) (lf 15436914790) (lf 100615985488019) (lf 100615985488019)) (lf 31339772698647) (lf 9150593986187843240136) (lf 3506479)) (node (lf 2214846493) (lf 175925887434784) (lf 128108608643239) (lf 3506535))) (node (node (node (lf 1812045835) (lf 10469998620) (lf 1812045835) (lf 1812045835)) (lf 12416589993) (lf 936862535504150670) (lf 1990771)) (node (node (lf 7674638256168252833928) (lf 133053121708086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703081) (lf 48934106587159) (lf 17249018097)) (node (node (lf 119307280507029) (lf 16241361010) (lf 119307280507029) (lf 119307280507029)) (lf 3825655833) (lf 12839492372788570325020) (lf 3375425)) (node (lf 123705863954589) (lf 125358554317000) (lf 108807456308923179341512744) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 10604216350) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649227) (lf 114912858316945) (lf 68727597867123)) (node (node (lf 945853788350218387) (lf 15033172035) (lf 945853788350218387) (lf 945853788350218387)) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3211529)) (node (lf 32437673615379) (lf 833265998702641304) (lf 1585320401054597152) (lf 3342667)) (node (lf 1400995) (lf 7047094345) (lf 16040960171) (lf 85771570872336))) (node (node (node (lf 96216999387275) (lf 15435874339) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 1728595) (lf 1693419988130267224)) (node (node (lf 30238247673863) (lf 13825441870) (lf 30238247673863) (lf 30238247673863)) (lf 4094107701) (lf 123709622509781) (lf 3522847)) (node (lf 990895282853224588) (lf 4094124085) (lf 16309346531) (lf 3244381)) (node (lf 1368103) (lf 1486229663507824650) (lf 13429788191944442740780) (lf 85772107743256)))) (node (node (node (node (lf 2617368583) (lf 95667980976156) (lf 2617368583) (lf 2617368583)) (lf 2751782921) (lf 14832771277) (lf 1657386792527724592)) (node (node (lf 79724190736521) (lf 133052584837166) (lf 79724190736521) (lf 79724190736521)) (lf 1071953480082833550) (lf 6241853525) (lf 8389566573)) (node (node (lf 819742003801809042) (lf 16242221170) (lf 819742003801809042) (lf 819742003801809042)) (lf 1396146124410372118) (lf 14832787659) (lf 3309875)) (node (lf 2214846481) (lf 581699) (lf 8781695141208057757862) (lf 3228009))) (node (node (node (lf 2885902347) (lf 100066161770526) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 1712209) (lf 7718199347)) (node (node (lf 1812127763) (lf 113262180548666) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 1540279456911376406) (lf 3162371)) (node (lf 119307280490633) (lf 8120639541) (lf 14832803997) (lf 3506497)) (node (lf 88521223381137) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 12215148598) (lf 25840603766799) (lf 25840603766799)) (lf 6862972516324592599178) (lf 132506252353743) (lf 66528305913909)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 133603213615283) (lf 66526963769431) (lf 3490065)) (node (lf 33537051025429) (lf 4094124083) (lf 123709890896033) (lf 3490127)) (node (lf 434221) (lf 14027399367) (lf 16040878283) (lf 100065222246416))) (node (node (node (lf 113811198713999) (lf 16241279011) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 12470512450370236071954) (lf 141303956283625)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 7852236853) (lf 136904298930391) (lf 3260709)) (node (lf 1288047087694594062) (lf 4094074909) (lf 893029) (lf 3440993)) (node (lf 56628540203047) (lf 13758980235) (lf 132507057627309) (lf 95667712540696))))) (node (node (node (node (node (lf 548875) (lf 117657945423896) (lf 548875) (lf 548875)) (lf 100617059377319) (lf 1679437) (lf 16175194287)) (node (node (lf 783713206245908618) (lf 1335420) (lf 783713206245908618) (lf 783713206245908618)) (lf 1360113478899417126) (lf 14295916691) (lf 141303956185273)) (node (node (lf 47832446984199) (lf 15369764960) (lf 47832446984199) (lf 47832446984199)) (lf 16443154611) (lf 136904298930389) (lf 3162411)) (node (lf 10738720918) (lf 95509714816837451367415836) (lf 2007269) (lf 3162467))) (node (node (node (lf 9740205152083120300038) (lf 117658213859356) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825541129) (lf 15906480269) (lf 132506789224625)) (node (node (lf 114910844559503) (lf 113261912113206) (lf 114910844559503) (lf 114910844559503)) (lf 3288719401) (lf 14295916693) (lf 8389369917)) (node (node (lf 48930482233367) (lf 133056342933606) (lf 48930482233367) (lf 48930482233367)) (lf 101167352135830) (lf 1720522) (lf 3424567)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 66528037642343) (lf 3375473))) (node (node (node (lf 11476787339) (lf 123155906297886) (lf 11476787339) (lf 11476787339)) (lf 10994520700901422022666) (lf 53331750412305) (lf 133605898215603)) (node (node (lf 5570453523) (lf 126456320278586) (lf 5570453523) (lf 5570453523)) (lf 1080961229026328744) (lf 118211661586583) (lf 3293443)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 1843297) (lf 3260741)) (node (lf 1008894837821505680) (lf 117661570236615) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 43433863536651) (lf 13825064995) (lf 43433863536651) (lf 43433863536651)) (lf 7315234859) (lf 132505178579089) (lf 134706483601589)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 53332287332377) (lf 3326235)) (node (lf 121508719763613) (lf 3959775259) (lf 1153045214430691536) (lf 3342675)) (node (lf 1417385) (lf 15638077641) (lf 130857723248810) (lf 123154966773776)))) (node (node (node (node (lf 1335435) (lf 126454038577176) (lf 1335435) (lf 1335435)) (lf 819750800968704162) (lf 5167996941) (lf 16040911055)) (node (node (lf 927837191354310794) (lf 113261375242286) (lf 927837191354310794) (lf 927837191354310794)) (lf 97318524510351) (lf 133605092909203) (lf 1153058410180837560)) (node (node (lf 100615985504407) (lf 136354475212896) (lf 100615985504407) (lf 100615985504407)) (lf 12685058197) (lf 123709622395033) (lf 3359023)) (node (lf 1318945) (lf 103915929829532) (lf 1612345848116068390) (lf 3359079))) (node (node (node (lf 109962438246537) (lf 131951865233436) (lf 109962438246537) (lf 109962438246537)) (lf 12416524455) (lf 1504246261309030414) (lf 9445818464107209818288)) (node (node (lf 7674638247921714299016) (lf 15369420854) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688721) (lf 14832803989) (lf 14020088509751603462204)) (node (node (lf 84628054252200188107210760) (lf 136355548954736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655861) (lf 68725987057741) (lf 3211577)) (node (lf 6509830161) (lf 1745101) (lf 66527500754985) (lf 3506545))) (node (node (node (lf 15944059559947) (lf 131951999451166) (lf 15944059559947) (lf 15944059559947)) (lf 102815948431499) (lf 62128917192721) (lf 1099011914909499570)) (node (node (lf 12013723795) (lf 12483264570) (lf 12013723795) (lf 12013723795)) (lf 30240126951443) (lf 118761685827734) (lf 3482023)) (node (lf 17044376608787) (lf 136901614297241) (lf 1585320401323098192) (lf 3162443)) (node (lf 417827) (lf 7047028807) (lf 9150634525732254580904) (lf 3416479))) (node (node (node (lf 43433863667727) (lf 15033720928) (lf 43433863667727) (lf 43433863667727)) (lf 7315234829) (lf 132506252353681) (lf 2039929)) (node (node (lf 30238247673875) (lf 131955220676686) (lf 30238247673875) (lf 30238247673875)) (lf 3825639475) (lf 66526963769369) (lf 3440927)) (node (lf 846764701413179532) (lf 103366643826858) (lf 1153045214162190496) (lf 3490135)) (node (lf 1876141) (lf 15638012041) (lf 1941613) (lf 133050571571216)))) (node (node (node (node (lf 1543577607) (lf 10201563160) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 14027432139) (lf 62129722695761)) (node (node (lf 82208726765350394861289480) (lf 15369355310) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 792729753094504590) (lf 5973385299) (lf 1024059)) (node (node (lf 118208171532435) (lf 16107044965) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828646) (lf 8265118743802991411352) (lf 3522863)) (node (lf 18144022437905) (lf 175925887369248) (lf 127008828350631) (lf 3539303))) (node (node (node (lf 1812062219) (lf 10603487262) (lf 1812062219) (lf 1812062219)) (lf 11879653513) (lf 1071971074416656526) (lf 7852679251)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 7583703057) (lf 48934106488855) (lf 17249018081)) (node (node (lf 88520954929289) (lf 16644014200) (lf 88520954929289) (lf 88520954929289)) (lf 8120639543) (lf 15101305045) (lf 3408193)) (node (lf 88521357598865) (lf 1630279) (lf 108807751456828358694338600) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 11677319203) (lf 112710479126669) (lf 112710479126669)) (lf 12550791339) (lf 123709085573321) (lf 66528306159669)) (node (node (lf 15944596496403) (lf 827459) (lf 15944596496403) (lf 15944596496403)) (lf 102816619602099) (lf 66526426882133) (lf 3326217)) (node (lf 32437673615371) (lf 1116994424628740264) (lf 141302345474265) (lf 3359055)) (node (lf 1466531) (lf 7047159881) (lf 15906660555) (lf 86871082516496))) (node (node (node (lf 113809185431691) (lf 15436374118) (lf 113809185431691) (lf 113809185431691)) (lf 12685025453) (lf 63227757764691) (lf 1693419988130267192)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 3825639445) (lf 136903762043093) (lf 3178789)) (node (lf 1302559) (lf 4094124077) (lf 1089997568963535010) (lf 3318163)) (node (lf 30239724216359) (lf 13893214411) (lf 16175177933) (lf 86871619387416)))) (node (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 15906513101) (lf 1657386792259289136)) (node (node (lf 97316511015053) (lf 136351119769646) (lf 97316511015053) (lf 97316511015053)) (lf 1071952929991475342) (lf 7852499029) (lf 8389566557)) (node (node (lf 963857191877664914) (lf 16644874360) (lf 963857191877664914) (lf 963857191877664914)) (lf 101717107957911) (lf 14765670602) (lf 3326259)) (node (lf 6509830175) (lf 614467) (lf 1044962122311188646) (lf 3309929))) (node (node (node (lf 5033385995) (lf 102265185058846) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 53331750412365) (lf 63228563054643)) (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 132503030849705) (lf 1540278906820018198) (lf 3187075)) (node (lf 119309428007061) (lf 3825541145) (lf 14832738461) (lf 3522881)) (node (lf 123705863938201) (lf 118211393167559) (lf 132506789404841) (lf 3506553))) (node (node (node (lf 43432789811215) (lf 12482723875) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 123709085573265) (lf 112434528969722038816768052)) (node (node (lf 86321931657363) (lf 16241279043) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 53332287348761) (lf 3522833)) (node (lf 51129237069837) (lf 4094124075) (lf 141302345474209) (lf 3539279)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 16040878251) (lf 102264245534736))) (node (node (node (lf 96217938911371) (lf 16241680498) (lf 96217938911371) (lf 96217938911371)) (lf 15906218125) (lf 14430150867) (lf 141303956283577)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025198314593337364) (lf 123709622509721) (lf 3309861)) (node (lf 1288047087694561294) (lf 8389107765) (lf 958565) (lf 3473761)) (node (lf 56628003266567) (lf 1695947) (lf 1080994217999302828) (lf 100065759117336))))) (node (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 5436448843) (lf 1958119)) (node (node (lf 927828394321764490) (lf 100067235512366) (lf 927828394321764490) (lf 927828394321764490)) (lf 1360113478899417102) (lf 133604958691475) (lf 141303956054201)) (node (node (lf 87421443301523) (lf 126458870415456) (lf 87421443301523) (lf 87421443301523)) (lf 12685090997) (lf 123709622493337) (lf 3244331)) (node (lf 10738720910) (lf 103916399665309) (lf 1892455) (lf 3228003))) (node (node (node (lf 9740205152083657170950) (lf 123155772080156) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046897705) (lf 1695823) (lf 9445818464107210014928)) (node (node (lf 114908697043081) (lf 117659958689846) (lf 114908697043081) (lf 114908697043081)) (lf 62125695688745) (lf 14832836821) (lf 68727329366077)) (node (node (lf 48929945346057) (lf 136354877866086) (lf 48929945346057) (lf 48929945346057)) (lf 101167352037526) (lf 1810525) (lf 3473719)) (node (lf 6509830173) (lf 1679561) (lf 62129454243913) (lf 3441009))) (node (node (node (lf 13624270987) (lf 10604027934) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 62127843434513) (lf 134156727894226)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 1080961228892078224) (lf 118761685926086) (lf 3326211)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 53332555800657) (lf 3293509)) (node (lf 1008894837687255184) (lf 126457663258823) (lf 132506789159081) (lf 3342715))) (node (node (node (lf 25840603750407) (lf 13825761358) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 132506252353737) (lf 1117027414004498612)) (node (node (lf 954862087519248530) (lf 13825253454) (lf 954862087519248530) (lf 954862087519248530)) (lf 6863008549520194945170) (lf 66526426865689) (lf 3391773)) (node (lf 121506572181645) (lf 103366643826858) (lf 1013430876934635680) (lf 3359063)) (node (lf 1482921) (lf 14027399305) (lf 130857723052202) (lf 15369109520)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 1035923583082487970) (lf 6241787981) (lf 16040911023)) (node (node (lf 1187857) (lf 117659421818926) (lf 1187857) (lf 1187857)) (lf 97318524477583) (lf 16309182611) (lf 1121530463204868280)) (node (node (lf 118208171548823) (lf 15033401440) (lf 118208171548823) (lf 118208171548823)) (lf 16443220149) (lf 136904298930329) (lf 3440943)) (node (lf 18144022470681) (lf 4094107697) (lf 1612345298024710182) (lf 3424615))) (node (node (node (lf 109962438312073) (lf 133051376877596) (lf 109962438312073) (lf 109962438312073)) (lf 11342766217) (lf 1504245711217672206) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703085) (lf 9003002018649834406036) (lf 2105583)) (node (node (lf 84122774184073) (lf 16107143280) (lf 84122774184073) (lf 84122774184073)) (lf 31339772813337) (lf 53332555702301) (lf 3277117)) (node (lf 88521357631641) (lf 1876173) (lf 66528037642313) (lf 3539313))) (node (node (node (lf 42333143965709) (lf 133051511095326) (lf 42333143965709) (lf 42333143965709)) (lf 12550774955) (lf 123709085573325) (lf 133605831098546)) (node (node (lf 14161207443) (lf 13825065027) (lf 14161207443) (lf 14161207443)) (lf 63225610018867) (lf 118211594469526) (lf 3514795)) (node (lf 17044376608779) (lf 136901614280857) (lf 1585320401323098144) (lf 3244363)) (node (lf 811043) (lf 4899528713) (lf 9150666052578913616040) (lf 3383707))) (node (node (node (lf 81604190059559036492267526) (lf 1876003) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 11879686315) (lf 8855446076609906966728) (lf 66528306077785)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 66526426767385) (lf 3473695)) (node (lf 990879889489035404) (lf 12550815914) (lf 1859683) (lf 3539287)) (node (lf 1876149) (lf 8560262142083443769480) (lf 68727060930637) (lf 136349106503696)))) (node (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (lf 3288670247) (lf 14832738507) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072140) (lf 126455514972206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1071953480082866342) (lf 6241820755) (lf 942139)) (node (node (lf 118209782145171) (lf 16108003440) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501828630) (lf 9150562459341049888920) (lf 3162419)) (node (lf 2214846489) (lf 175925618933792) (lf 1071984270166999238) (lf 3178857))) (node (node (node (lf 2885804043) (lf 10940039198) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 1071971074416623758) (lf 7852679219)) (node (node (lf 1543675923) (lf 12214829110) (lf 1543675923) (lf 1543675923)) (lf 97318524526737) (lf 1540279456911474758) (lf 17248952545)) (node (lf 101715631349911) (lf 66524279136281) (lf 15101305037) (lf 3440961)) (node (lf 123705863954585) (lf 47834058006599) (lf 108807751488355205353373736) (lf 3375481))) (node (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745452171) (lf 132505178595529) (lf 68727597867093)) (node (node (lf 29139004497941) (lf 1876035) (lf 29139004497941) (lf 29139004497941)) (lf 133602945179827) (lf 48934106603545) (lf 3293455)) (node (lf 10404224881745549475850) (lf 1116994424494424216) (lf 123709890961569) (lf 3440975)) (node (lf 1859747) (lf 5973286921) (lf 15906660523) (lf 10939924496))) (node (node (node (lf 96217938927759) (lf 16107044899) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 47834460741651) (lf 1693419988130136120)) (node (node (lf 47832447000599) (lf 14362124374) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 119311441764505) (lf 3195173)) (node (lf 17044242358287) (lf 4094124061) (lf 827491) (lf 3375457)) (node (lf 56628003282983) (lf 13893214411) (lf 16175177901) (lf 10200834072)))) (node (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 3825606697) (lf 14027432077) (lf 132507057856689)) (node (node (lf 114908697059469) (lf 11677958190) (lf 114908697059469) (lf 114908697059469)) (lf 1450033) (lf 14564368595) (lf 8389566525)) (node (node (lf 963870386017198226) (lf 1015909) (lf 963870386017198226) (lf 963870386017198226)) (lf 100617327796375) (lf 1802450) (lf 3391797)) (node (lf 18143888220177) (lf 680003) (lf 1071984270166769830) (lf 3342697))) (node (node (node (lf 5033517067) (lf 10603749406) (lf 5033517067) (lf 5033517067)) (lf 8560118009301034123400) (lf 62127843434573) (lf 134706483716307)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 132503030849681) (lf 119311441748167) (lf 3195139)) (node (lf 119309428072601) (lf 8120639529) (lf 123709890928797) (lf 3547567)) (node (lf 123705863938193) (lf 127007486189767) (lf 136904835915977) (lf 3539321))) (node (node (node (lf 43433863553039) (lf 12483584058) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 132505178595473) (lf 112434676543674628493180980)) (node (node (lf 99516071190675) (lf 16643981379) (lf 99516071190675) (lf 99516071190675)) (lf 102816619585683) (lf 66526426882121) (lf 3424537)) (node (lf 85837127663781805736280084) (lf 4094124059) (lf 141302345441489) (lf 3162451)) (node (lf 1384611) (lf 15638012103) (lf 16040681643) (lf 9664225296))) (node (node (node (lf 113810124955787) (lf 16643981347) (lf 113810124955787) (lf 113810124955787)) (lf 8707709976289488486540) (lf 133605092925651) (lf 136905641238745)) (node (node (lf 30238650327047) (lf 133055269191766) (lf 30238650327047) (lf 30238650327047)) (lf 12416622771) (lf 136903762043081) (lf 3326245)) (node (lf 1288046537603203086) (lf 4094009373) (lf 1876195) (lf 3490145)) (node (lf 56628540137479) (lf 13893197963) (lf 1974511) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224249bc489098d 0x17ca49cc7e5055a 0xaac3ec493b8af6 0x110c214493d856a) (w 0xe6c1d08588927f 0x7240e7858a9283 0x25161f183b29287 0x251e21c83db0869)) (q (w 0xa1a4a4c93d0c39 0x1f3c3c6494b80b6 0x1baa4a7c733129b 0x254639986eb8f9e) (w 0x1eec387495382f2 0x1cca4abc78f12ab 0x11404249598f9e 0x1cf6368873c92b7))) (q (q (w 0x1eec376495d872e 0x1b3c39d495f8f1e 0x1ee24b0c6f1072e 0x259639b89638f76) (w 0x1e9a4b3c3970cea 0x165a4b4c7b90f76 0x14041d9496b8ae6 0x25b63e7870c8a03)) (q (w 0x5f44b7c6eb0f6d 0x25ce3dd877a92e3 0x25d62a987b98f72 0x6742a949778cee) (w 0x25ee2d2867292f3 0x5f44bec6eb0eed 0x26064a687b692ff 0x260e2d2897b0b12)))) (q (q (q (w 0x7743a387750df9 0x1eec39b4985874a 0x26263668790930f 0x1472386c9590e19) (w 0x8c42e7495987fa 0x2636244851c9317 0x1e924c7c4151289 0x11641d949918f9e)) (q (w 0xb8c192499388a6 0x1b4437949958212 0x265e3da87a08de7 0x26660ee85f30df2) (w 0xe942f989970e85 0x1b6e3c086da8be7 0x95414e49978f5a 0x26760fd82849337))) (q (q (w 0xe5a4cfc96d0f49 0x1eac37749a18556 0x95441e49a38e22 0x3a419249a59072) (w 0x163c0f98328934f 0x26ae1ff85209353 0x1f924a4c5a51291 0x424d6c19d0336)) (q (w 0x6224d7c1d505ca 0x1f0c38b49b18372 0x26ce08c818a8e2f 0xe424dac3350629) (w 0xc2c33549b786f2 0xa9c2d886189373 0x185c4c8878c854f 0x26ee4b486188f1b))))) (q (q (q (q (w 0xb9a4dec9a302f5 0xff441149bf85fe 0x270e24f898e9383 0x148428f85690ad6) (w 0x271e1058598938b 0x5f24e4c5030d21 0x15b24e5c39512a2 0x116c2b649cd8a1a)) (q (w 0x27460878188939f 0x229a4e9c10f0309 0x27560c2810d021e 0x1f44ebc86b0021) (w 0x216c03e801093b3 0x1e043bf49db910e 0x15444efc73b13bb 0x278e3d5875893c3))) (q (q (w 0x1d6a4f2c4670ad9 0x279e389875b8f02 0x15424f4c6cb0e49 0x27841ca49eb92fa) (w 0x27be442801093db 0x42436c86d0021 0x11541d9485f90be 0x27ce1e1843093e3)) (q (w 0x14024f8c53713e1 0x1b34388450189ee 0x27d639c82890e23 0x424fbc44f0765) (w 0x1c8a438c3b310e2 0x259433b47238f9e 0x27ee391873293f3 0x1b3c39449fd8632)))) (q (q (q (w 0x2806378831913ff 0x1bb4501c7bb0ed1 0x1d9a503c4bb140b 0x28263db87678f9e) (w 0x1eba505c9e90dd9 0xc6a506c61d0da2 0x1dba507c6f113fe 0x216c0084a118da2)) (q (w 0x1b4636887149427 0x12ec50aca030ead 0xcd44804a17885a 0x82c1944a19914e) (w 0x229c26d88b49437 0x1d9c3bb4a1d9152 0x1f2e3e687ca943f 0x2432378c6cf0de1))) (q (q (w 0x1bda510c8a9066a 0x1cb60ee872d0f8a 0x1b3e367877f0aa1 0x1c62511c07f030d) (w 0x1b0e37d82d30d86 0x1c6647c886b03e1 0x7c2435c7410749 0x1bfa442c921110a)) (q (w 0x61a364c1dd0d92 0x41c0c246ff80fa 0x289e2c28648944b 0x25b43bb4a298afe) (w 0x28940084a2b8512 0x277c1ca485b90b6 0x28be24584ca945b 0x28c60e881d50651)))))) (q (q (q (q (q (w 0x62a519c255052d 0x9542f34a3580fa 0x28e6041818a946f 0xe5251dc5730bc9) (w 0x1f3c3aa4a3d93ea 0x10b4520c777147f 0x29162b9864e9487 0x12ea523c9e30ddd)) (q (w 0x1daa508c72b1422 0x25543924a499312 0x12b40b480e692ab 0x11c04244ad861a) (w 0x5f2525c4370862 0x1eec3ab4a4d940e 0x210c50b8840949f 0x2946105829c942f))) (q (q (w 0x294e1bc83771065 0x295640d8383113d 0x5f252bc5a50b19 0x10b4471496192c2) (w 0x1b343b487590976 0x5f437686ef0d96 0x1cb41a146cb942e 0x1cb6129836a8687)) (q (w 0x4242bc8570021 0x219c0084a179462 0xc0e18180e690cf 0x28c62bf85850c8d) (w 0x5f252cc2530531 0x18aa52dc2891346 0x132a52ec4510bf6 0x83a52fc4f70902)))) (q (q (q (w 0xf942e6420f83a2 0x1a2a530c62d0c52 0xc92531c5810b0a 0x18ba532c10905be) (w 0x1ea2533c3e307d2 0x29ae30e8a698d9a 0x29b644784db1139 0x29be138827b0bcd)) (q (w 0x29c62c1841d0bf9 0x1492539c2a9072d 0x267c30c4a7588e6 0x10c02280a894ef) (w 0x29ee0d7818494f3 0x7ac1aa4a7d821e 0x11f41d94a7f83ca 0x2a0e16483669503))) (q (q (w 0x2a1617f830706d1 0x1aea543c9550515 0x2437a8a898f86 0x168c33a4a8b83ba) (w 0x2a3e2768676951b 0x163a548c65310a1 0xfac0164a9383e6 0x2a465488852952b)) (q (w 0x2a5e143870d0729 0x1aee35e86bb0011 0x10e421a83db0791 0x2a6625085428d7b) (w 0x204a54dc3710725 0x221a54ec333066a 0x115c1d94a9f866a 0x2a3e19b8a8e9543))))) (q (q (q (q (w 0x15d2551c1fb0b1d 0x1c9a2bac1d70afe 0xff421c4aa58d9a 0x11402385ea954f) (w 0xe5c4fd89b49553 0x2ab62d286789557 0x18744c8c9910ea9 0x1ea43668738955f)) (q (w 0x14923d4c3970d9b 0x33c0c24ab18916 0x2ad64fd83169567 0x9d414c4ab78726) (w 0x8ac14c4ab984e2 0x1e4655287909577 0xa1a552c4830a39 0x261c1c9499f933e))) (q (q (w 0x7ec18a47258e4a 0x2af614f862e930f 0x1d323afc7c30ebd 0x194c479474d8f86) (w 0x27c629a89f0957f 0x1482560c45b0ac9 0xaa43f54ac38ab6 0xa041558ac59132)) (q (w 0x2b1649e8ac4958f 0xf1a564c3bf0b2d 0x2b2e26784cb07ba 0x2b3627c83bd0999) (w 0x132a567c4890a49 0x7941c64ad18aae 0x2b563dd878e95a7 0x10e253bca770511)))) (q (q (q (w 0x27ca56bc60d0786 0x14dc1d949f38c1a 0x2b6e25383b295b3 0x147a56ec3bd0861) (w 0x7ac1634ad195a2 0x270e4e184cc95bf 0x2b8627984f90765 0x612571c50b0765)) (q (w 0x181c2ba45618ac2 0xc2c3344ae58bd2 0x2b62573c6890d22 0x138433b4ae98a6a) (w 0x2bb60f2835295d7 0x1e462c687910631 0x2bbe19585a30d21 0x1a24346823b0b95))) (q (q (w 0x2bce201852495e3 0x186a22ac45513ed 0x283438a499f933e 0x27de116820e8e2b) (w 0x2bd61948a0d864a 0x4257bc1130309 0x27a418b47f98ff2 0x24544874095f3)) (q (w 0x8c0108a89874a 0x4ac09680d901aa 0xc3c3354023833e 0x3660ef801081ab) (w 0x2b9a0efc4670765 0x2bee35786890b0a 0x192257ec071030d 0xb841944aff8ade))))))) (q (q (q (q (q (q (w 0x15b420d85689603 0xe9c1d685171607 0x2c162d1868a8a2f 0x15a2583c2e106dd) (w 0x1fea584c56b07c6 0x61a585c8870666 0xf12586c0710372 0x28b42a74b0f87ba)) (q (w 0x2c4e22685529623 0x132a58ac7810f59 0x12ac3234b178912 0x2c6e241851f1633) (w 0x10c258ec1b71449 0x2c863048b1f87fa 0x153a591c5390a3d 0x8ec3464b2589ba))) (q (q (w 0xf742654b278d12 0x16c3ed4b29899e 0x1b0e36181dc9657 0x28ea178c2f10c6e) (w 0x281425c4a3b8c0e 0x9b44c24b2d82f2 0x149420b851e84db 0x2cc60788178965f)) (q (w 0x15d2599c2e10c9d 0xf6c2cf4b358b2a 0x15cc3234b3787ca 0xc5c505817c9673) (w 0x2cf61c183929677 0x11c24fcc9f90725 0xea42b28569037e 0x17841b74b3f875a)))) (q (q (q (w 0x15325a1c5251683 0x110c2158b459482 0x2d261f0802e968f 0x154a5a5c5b90c5d) (w 0xeca5a6c4bb143e 0x18ba5a7c50d0a0e 0xe5c33c829f0b46 0x14145714b518682)) (q (w 0x77e23081de95c7 0x5ec230c97d0aa5 0x2d4e0a8817892fb 0x169427689750cf1) (w 0xbe01780b292eb 0xa725aac3c3099d 0x2d5e3088abb9576 0x6225acc93d072d))) (q (q (w 0x2c543bf4b5b836a 0x2d761708648962b 0x112e2d3844b0c2d 0x2d7e34984891135) (w 0x10a25b0c4030bd5 0x2d962a98b639482 0xc5c4ffc9ff0ed9 0x2da6505831696cf)) (q (w 0x1da63b489730a9d 0x25ce25c8a0502f9 0x185a5b5c46102f1 0x281c0bc4b6d8886) (w 0x2dbe12c8b06940f 0x2dc610485bd0b31 0x227a5b9c4410aa5 0x11143ec4b758d2a))))) (q (q (q (q (w 0x2de634a888896ef 0x19da3a4c7490749 0x1adc5604b7b953e 0x1e363c685889583) (w 0x26ba3b6c7810ed9 0x1cf459e4b7d84b2 0x1cfc3954b7f8f06 0x2e0602381868e57)) (q (w 0x2c6a5c1cb7f0a9d 0x15325c2c5250baa 0x131a5c3c617162a 0x1e441c4b89878e) (w 0xf242184b8b8fb2 0x2e3e221861a971b 0xc8a5c8c19d0a9d 0x79c1074b93841e))) (q (q (w 0x10642914b958646 0x22545c283b30842 0x2e1608181788a47 0xecc21084190a41) (w 0x148e44a85230906 0x1fea5cbc6091719 0x1f0c3a04b998382 0xeca3a0c3a50f0a)) (q (w 0x16942c44b9b8906 0x2e7e1f88428973b 0x12e25d0c233064d 0x1a425d1c77b1406) (w 0x2e962e08599045a 0x2e9e2e082090b31 0x2ea633182d70c91 0x165a3a1c7430749)))) (q (q (q (w 0x262c2d04bab878a 0x1acc344498b8b2e 0x179a5d7c5b9175b 0x2cbc1d94bb187e2) (w 0xfdc5c64bb3912a 0xfe429b851c976b 0x2ee611885ca976f 0x2eee33182d70c95)) (q (w 0x15325dec56f0b11 0x2f0625d8bbf943e 0x1fea3a3c7470749 0xc143354bc38682) (w 0xe4a5e2c6470c9e 0x16da5e3c3410342 0x8762c4858f043a 0x2e2e0ce81ad1715))) (q (q (w 0x2f262158a410aa1 0x1d643d586ef02f5 0x2f2e02e842d0eb3 0x24fa521ca430aa5) (w 0x1a323aac7cf0eaa 0x2d1449f47cf8a12 0x2f360818316968b 0x12ba5e7c6090bc5)) (q (w 0x7cc1914bd181c6 0x225c5ce889897a7 0x2f5e1fe852497ab 0x100c34a89af1111) (w 0x2f66325889f0a4a 0x2f665ec84ab0a3d 0x293c3c74bb39766 0x293e253851e8f1f)))))) (q (q (q (q (q (w 0x22341dc84431689 0x147c1f883fd0a4e 0x1a6c4bd4b458a4a 0x15343bf87810f7a) (w 0xee449f477f970e 0x2f6e1fe888c8f03 0x131a5eec3f90765 0x1acc3584bdf8786)) (q (w 0x2f8e2dc862697c3 0x27e25f2c5370a41 0x1740bd4be78682 0x2fae1da842c97d3) (w 0xc0a5f6c333072d 0x74410643038192 0x84e0e88212841b 0xba2334c5850cd1))) (q (q (w 0x74c12d42e983aa 0x8460e8821084b7 0xb9a333c5850ccd 0x16144dc42e783aa) (w 0x19ae2c2866a9373 0x173a2e5c5810b95 0x160c2fe45cf8b02 0x17362c085cc8bfb)) (q (w 0x3524dfc1d5137d 0x15e42d940d58956 0x197e2be865e8b67 0x9121f9c39d07e5) (w 0x15e42da42458396 0x16de2bc85b68b6b 0xb4a32ec57d0cb9 0x72410042d3839a)))) (q (q (q (w 0x11ee1cf847a8403 0xeea101c1c90405 0x73c2b843bb8736 0x297e0858a5e8ae3) (w 0x2cfa52ec60314b9 0x15f41784b3f8a7e 0x15f6362800885e3 0x22362c6c70011)) (q (w 0x1b0400446bf8d7e 0x1b0637a81dc8013 0x772363c6f703b9 0x1bec0ee46f58df2) (w 0x77637e81dc8def 0xbf237cc71f05f9 0x1d141d242fd8e42 0x1bee3e38698874b))) (q (q (w 0x1b9a34cc7c10d31 0x1f3437c46e78f9a 0x1b7e3dd86de8df3 0x1b6217ec7bb05f9) (w 0x1cfc36e46d98f56 0x1b8639f86e08dbb 0x1e12374c73f0dd1 0x1f0c38046fd8f86)) (q (w 0x1c163e187048e03 0x1afa34cc7c30d31 0x1f1436346bf8f8a 0x1c7e3da87868d8f) (w 0x1e6a381c7b50e05 0x1ed400447218f6a 0x1bd63da86f48013 0x1bda39fc7b50e85))))) (q (q (q (q (w 0x1e8c1d246f78f46 0x1b5e3ba86d6874b 0x1d8a3a1c7750ea1 0x1dd43b847458eea) (w 0x15f63ba857c8ea3 0x1b523a3c7750e8d 0x1cc437246d58e62 0x1c2e398870a8dcb)) (q (w 0x1b1238ec7310e39 0x74400846c58e62 0x78e0f1801083a3 0x420ebc1d70021) (w 0x75400841d383a6 0x7860f0801083ab 0x42398c8630021 0x21d40084763906e))) (q (q (w 0x1dd643e80108ee3 0x423c2c8790021 0x220400847879032 0x463eb80108f37) (w 0x7c2006c00d03e1 0xe842b8400f801e 0x161406a41f18aee 0xbc60e682f081ab)) (q (w 0x2e6a2b8ca490b11 0x1d1a3d1cbb3112a 0x215a3d5c4df09aa 0x7c23dac435008a) (w 0xfe45f247bb8f12 0x178a3e1c7a30f83 0xfe45cd47c587f2 0x26fa3e3cbb3112a)))) (q (q (q (w 0x340ea47cd863a 0x20661bb83928faf 0x261241bc341072d 0x2bd22d5c5ab0b5a) (w 0x9c41c645ad819e 0x21d639e839490c7 0xe5443cc6cd0c35 0x22062be871a90fb)) (q (w 0x292633b8a090971 0x16425d8a15085d 0x128458c4b9b81d2 0x1924251864e9633) (w 0x2fbe3ac842e97cb 0x186a5f8c6010d61 0x3ec3624bf3927a 0x1b225fac17d0202))) (q (q (w 0x29541ca4bf78702 0x19845d74bf9927a 0x61c020816e97f7 0x31c18680e497fb) (w 0x2ffe0c2816f02e6 0x15aa600c6c50f15 0x15042318c03837e 0xe5c4b28678980b)) (q (w 0x34007885692cb 0x1d663ac842a980f 0x2bfa604c05d088e 0x44c1924aff8592) (w 0x14145fd4c0b85c6 0x30361da842897f7 0x2922607c0e90979 0x30342634a4981ee)))))))) (q (q (q (q (q (q (q (w 0x304613985fc981b 0x30562f18c138bd6 0x215a60bc0e90999 0x3dc25c4c1980e2) (w 0x30762f686169837 0x1e72524c3371491 0x6544b94c1f8e8e 0x16ca0cac4e101e2)) (q (w 0x215a610c6c70f32 0xff42904c23808e 0x309e349889e984b 0x30ae3e18c299136) (w 0x258c18b86370ce9 0xb40a34c2d93d2 0x27460db89d0985f 0x2612618c0e90311))) (q (q (w 0x1ac24c2c5f10bde 0xfc42904c338c12 0x11cc1f8851c986b 0x30561fe8c14986f) (w 0x187261cc5b91755 0x16b261dc3970d9a 0x20dc3fd45ad81a2 0x6fc0c681bd127a)) (q (w 0x614099816e906f 0x301e44a8c06987b 0x16ca61fca1f096d 0x1cf43ae4c41844e) (w 0x6ac1c94c438726 0x18042dd8596988b 0x1e22623c5730782 0x181c4b54c498e8a)))) (q (q (q (w 0x312e2b98bc492d7 0x181c626c5730bc5 0x19e417b865e989f 0x44426642f78ce6) (w 0x103c20484288cbf 0xe400c86c4881f 0x11ea628c42d0852 0x314e25b84bb017e)) (q (w 0x2fc23d8c510ec9 0xe9262ac4b70976 0x11cc3b08bb30796 0x222c44984b718a6) (w 0x123c42b4c579136 0x19cc620867698b3 0x1cfc3b985329883 0x1dce2fa87c48a67))) (q (q (w 0x10b4214803907e5 0x316e244851e8f8b 0x153a62ec6c90f3d 0x31861c98c5f93be) (w 0x2f6644a8bd91895 0x2c5a631c403159d 0x100c2904c658222 0x8fe014823e98cf)) (q (w 0x1f14628cc510ea5 0x31ae1f8842a98d3 0x31b60c5852100b2 0x215a637c4730a3d) (w 0x181c2b985eb04b2 0x31c4201885698e3 0x2f6434a848f1112 0x1a7c1c94c71913e))))) (q (q (q (q (w 0x9cc1d385fc98e7 0x15cc62685eb0a46 0x31c46144c758c0e 0x31de30386b098e3) (w 0x31e62d083df0b31 0x153a63dc64306d1 0x26e45ca4c7d9746 0x17fc3584b958cd6)) (q (w 0x192c06a836898ff 0x227c34a888905c2 0x61c5cd81849903 0x6c45bb8b649737) (w 0x2e425bbcb9b031a 0x40c25d8a030ef6 0x221c1dc8b771072 0x31c444b85271902))) (q (q (w 0x14941f8888f14da 0x2ecc1d383a90a86 0x2dde2a2851f1852 0x215a5c8c30f0cd5) (w 0x2ddc614848f18ce 0x32065b788569737 0x67441c8c19030d 0x1dec293854f031a)) (q (w 0x153422287d91406 0x280c3bd8b9b0a4e 0x2ddc239848f096e 0x30a463888970772) (w 0xba25bbca6d111e 0x30661b58b9b8602 0x316c6144c7186de 0x32164f581789907)))) (q (q (q (w 0x321e2f089af06dd 0x318c1d48bc5159e 0x30a424488951766 0x2dd65bb8b751112) (w 0x34a5bbc25906d5 0xfe42904c8981ba 0x1adc0ef856a9917 0x323e1dc84b6991b)) (q (w 0x2f1a648c473096d 0x2fe25e3c81b14aa 0x2fe63ec881b0346 0x2e665fc8bc71731) (w 0x2524649c96b112d 0x10ec23483e507b6 0x93c2fe4c958f86 0x20de41b8b98992f))) (q (q (w 0x22445ccc6b718fd 0x146c6254c9996ea 0x2f1a64dc89518ea 0x19e43fd87bf0e7a) (w 0x252264ec4d10a1a 0x10ec2348bf90d9a 0x14345e18c9c9293 0x225c2d289490ada)) (q (w 0x227458485391936 0x252644c87c30752 0xea444a8c591895 0x147c3b38c909787) (w 0x1fec1a086790f6e 0x2e7a62cc4d10a1a 0x32543d28521147e 0x169462c85670876)))))) (q (q (q (q (q (w 0x319c5e188970772 0x22643e1888f113a 0x227c349889b1932 0xda25cfcb751122) (w 0x29940a582e1095a 0x215a62cc32b153e 0x64c41c8b1d161a 0x1fec0158c59167a)) (q (w 0x1f0c44f8bc717f2 0x2f1e29c881b0aaa 0x31662f58c970bc5 0x2f542b78bc50a36) (w 0xee45e38733129a 0x1abc5cf8c9b112e 0x223c44e88951292 0xea41d386951112))) (q (q (w 0x227c349889b0f86 0x326444c8b751122 0x2e7e6338bc29293 0x2f0e21f85ef0c2d) (w 0x1e2423984b70f56 0x2f542b781f1178a 0x2e7c44b83b90b4a 0x223c4458893112a)) (q (w 0x1a4c44d87c30752 0x1ccc4a68767113e 0x252441b873914d2 0x2dd44488c991132) (w 0x195c4bd4b9f913a 0x1e245e187ab18ae 0xee42d28bd503e2 0x29a45cf8c9b112e)))) (q (q (q (w 0x1ce43b3894d12c6 0x224c41b87330e6e 0xea4447889d1116 0x227c349889b0f86) (w 0x326444c8b751122 0x2e7e64189499292 0x131a4f2c6b713c9 0x1f0c27c83db16be)) (q (w 0x222439e8bc69907 0x15bc5ea86950f2a 0x24dc5e283b50782 0x227c44e88950912) (w 0x13e44f288990752 0x13e4641856d0f86 0x25246148b9f0f86 0x2e7e44f8b751122))) (q (q (w 0x15bc1da83c117a9 0x22542448bc5098e 0x1ccc4a683a9113a 0x2e7c64c8899106e) (w 0x227461487c309f2 0x20de5ba88911292 0xc8a4a4ca6917e5 0x31c0734b7585c2)) (q (w 0x303a5cfc1490296 0x14ec1d94bf388e6 0x10846084c0f8a7a 0x21aa608c5e30bd6) (w 0x32463e28c838e9a 0x1e0426c83b90812 0x16d264ac49b0886 0x13743fd4c97983e))))) (q (q (q (q (w 0x215c08a8107111e 0x32660c2818700e2 0x2fc264dc20d0b31 0x1645f54c9d8d66) (w 0x178a64fc18b099a 0x170c1d94ca18bea 0x13fc27a83b29947 0x14a4269854c994b)) (q (w 0x165c1ee8baa994f 0x144428483b29953 0x32b63598c7e9957 0x2b9a657c75307e5) (w 0x16e43598baf0956 0x129c20d89449963 0xea42e18ae6928b 0x146c6064ae78d66))) (q (q (w 0x8cc6034c0d87e2 0x32d61bc83929967 0x186c1ea8223192d 0xde41ca4c978c2e) (w 0x170c30b8898996f 0x1b143a94cb98b46 0x32f602e89609977 0x19a265fc2df0651)) (q (w 0xd2c3484cc1861e 0xd4401481489987 0x30ae1d48c2a998b 0xd443fd80f7110d) (w 0x10ec3174cc78696 0x32a425f8bb29993 0x25ac2b9860707ba 0x2ecc1ef84c69997)))) (q (q (q (w 0x333e5d28c9a999b 0x31d2666c4891999 0x193a3e3c5bf0f8e 0x277c2a94cd1891e) (w 0x335620d83b299a7 0x2eca66bc2e106d1 0x30a441b848909fe 0x226422187c499b3)) (q (w 0x178c3c485ff0e86 0x26242c4856f03e2 0xee425b876b13c6 0x10141fc8c4f112e) (w 0x2ecc29187a308e6 0x168c1f487438c66 0x223c61484d11122 0x13445a24cdb99b2))) (q (q (w 0x1f142258c8299bb 0x153465384090d42 0x278c534877b0f02 0x11cc25b876b1406) (w 0x222c449844319ba 0x225c1dc84d11122 0x109c6148cdb1996 0x30d2641ccd9111e)) (q (w 0x32b444c4ccb8a4e 0x3152641c8371906 0x320c44f4cd9994e 0x336e1a78c069907) (w 0x324e1da83b91925 0x315c3a784d90e7d 0x222c4498c930f8a 0x151c62b473f8c66))))))) (q (q (q (q (q (q (w 0x151e3198c930e7e 0x1f1425b847718a1 0x17bc51f876718ae 0x15345e08b870eee) (w 0x1cfe22188551116 0x6c0d6819d00dd 0x1e242c685510dae 0x1eb40f8894d13ba)) (q (w 0x17bc5e1878d0f4a 0x1e0421680391922 0x1364221888b1126 0x1be1dc873f09a6) (w 0x16245e1874103e1 0x1d5c51f8ad50f4a 0x1cfc26c84d300de 0x184c3e388970772))) (q (q (w 0x227c319888b1126 0x1be666888f0b46 0x1fec1278cdb0d19 0xfe426e85e70c7e) (w 0x1d0c5d985230ee6 0x17142e185ff0f46 0x333444785a30d66 0x277464a8cd88daf)) (q (w 0x1e943d68a3f0ece 0x225c35083b90c2e 0x22643e3844300de 0x168c666888f0dae) (w 0x18cc42a888b1126 0x1be44f86951112 0x26bc5678c870c9d 0xfca36bc48918c6)))) (q (q (q (w 0x641d184771976 0x10b462a84b70072 0x1ddc51f8767127e 0x1cfe221854d1782) (w 0x93c3a0ca6f06d5 0x1abc1a78351180e 0x2a23a1c6890d1e 0xac0dd878d80a6)) (q (w 0xd4449e8c0714aa 0x18fc60847ad853e 0x1abc29087c78a4a 0x198c35687ad0d22) (w 0x1f2c30d87430ca2 0x227c3be877914d2 0x61c41c47ad8c26 0x1542628c18d033a))) (q (q (w 0x17bc62887a30f5a 0x32441f88059080a 0x110c449893f085a 0x13743fd84d309b2) (w 0x21543198c930e7e 0x222436b888f1116 0x2244037889f0d2a 0x1eb641b8c291906)) (q (w 0x6743ec8c991071 0x1df42a8818d035a 0x110c39f87ad13c6 0x324c31988551116) (w 0x1a5444486d7111e 0x2244641806f113e 0x2ec23d6cc29106e 0x301c21485f7049e))))) (q (q (q (q (w 0x2f043bb8cc7147e 0x32ca5d8c5ff0a9a 0x17fc313862f0bee 0x190413a8366990f) (w 0x17dc12785e50c52 0x13743fd8351180e 0x198c643843b1762 0x1acc2ff86890d22)) (q (w 0x223c64987ad1132 0x227c34a88890dae 0x30a44488c8300de 0x31d444b46d7906e) (w 0x24fc64883f10896 0x222c44989e314d2 0x221a3d6c4430c26 0x1b24195832d16ea))) (q (q (w 0x163c157839303e6 0x186c64b81f10b52 0x2b543d287890c2e 0x1d5c51f87490e8e) (w 0x315c2a384d90a92 0x110c3d687390ed6 0x19b442a888b1126 0x1a9434a88890c66)) (q (w 0x324c29685290d42 0x1b5c2938c5b111e 0x2244641806f113e 0x10a22a3cc29106e) (w 0x315c3b589e3186a 0x15246218c908f5b 0x321c21d87ad09b2 0x1a2434886630656)))) (q (q (q (w 0x324c2a388990d66 0x14a42968c5b111e 0x1bc36b85270d4a 0x18cc4458893113e) (w 0x320c44888371852 0x93c17f8c0680df 0xfc42b785e90c92 0x28fc4a684290b12)) (q (w 0x151c5348c1c8a8f 0xcac59e87330e72 0x1f0c28586b50d1a 0x63441b806f1852) (w 0xfc42b785e88a8f 0x28fc4a684290b12 0x1b5e1708b928a93 0x2fe459e81c11615))) (q (q (w 0x206c0c6889f0e66 0x1ebc39e8bf88f5b 0x9f402c8cb9015a 0x152421685ed04ee) (w 0x93c36b87ad147e 0x151c3318681180e 0x17241f685a3113e 0x333444783b90ada)) (q (w 0x14e440d85bf112e 0x142c1f286b50aca 0x1bc41b8c290f86 0x6c26b8a888a8f) (w 0x12ec2c68035029a 0x1d9c4a68b3102fa 0x2c2a2a4c0f10dd6 0x1ccc59e832b0dae)))))) (q (q (q (q (q (w 0x70441c87fb0a92 0x10fc22387d90372 0x14e41dc881b0a8e 0x15b42b2888f031a) (w 0x225c34a8889199a 0x168c2df85c907ca 0x1ad442a888b1126 0x30a43e1850b0796)) (q (w 0x151e44f883700de 0x1ccc51f8c0d159d 0x206c2b6818d167a 0x316c49b853907b6) (w 0xcac3e1850b0d6a 0x36c16682fc8daf 0x6c37a82010d8a 0x7c42c4858f0b52))) (q (q (w 0x1d3c3a9871f0e06 0x17bc2f887c51922 0x1cd439b87cb0d5a 0x14e440d8a55167a) (w 0x224c2b68565031a 0xf2c31988551116 0x225c19586890ca2 0x10b401c894d18ee)) (q (w 0x223c6498a3f0852 0x1f0c28586910dae 0x227c41b806f0d6a 0x61a01ccc290a8e) (w 0x1f6402e88391586 0xfc402c803908d2 0x324c51f8429085a 0x142c34886d7111e)))) (q (q (q (w 0x20dc03786b50f86 0xe66148547113e 0x63429c8b3d1035 0xcac35a856d0aca) (w 0x8060c68b5881b7 0x11a45fc85390ad2 0xcac01c873301b6 0x1f0c28585470d22)) (q (w 0x227c41b8c290d6a 0x534600403980de 0x5e400d81f1006a 0x3a42c6858902fa) (w 0x122449b84cb076a 0x324c2a440db8c66 0x1ab430a80db111e 0x1cd4375894d0f96))) (q (q (w 0x1fec52a8b3d0e66 0x6e40e0881b1072 0x15943ec818d0a72 0x10ec21f84470ada) (w 0xcac63b88970072 0x151c34486910ca2 0x1ad442a888b1126 0x30a43e1850b0796)) (q (w 0xe644f883700de 0x1a243488663190d 0xb360ef85c301b7 0x1ad444a80391132) (w 0x30a43e1850b1856 0x80201cc83700de 0x8062b2856908d2 0x80423489490e71))))) (q (q (q (q (w 0x225416642018aca 0x1f0c2858c2b0d6a 0x227c3508200859b 0xf94348832b0876) (w 0x149c16688990aca 0x1ad43e1850b0072 0xe641b8c2900de 0x61a037c6fd0d81)) (q (w 0xb3603c82018362 0x2e3217ecc110a41 0x25622a3c43107ba 0xfd42904549893e) (w 0xed453a84b68c2b 0x9cc12d46d78862 0x1c7e03a88568e07 0x1eb625584a312b1))) (q (q (w 0x2fd23e2c4dd1835 0xbf240dc17b029e 0x2e2c628483787fa 0x295658a861a9293) (w 0x10d2544cc0f0a41 0x10042f58ac3808a 0x129c2a44b0b8c12 0x2e2e1df84308a93)) (q (w 0x32825d8c0e902f9 0x153a5fcc60907ee 0x18e418b47b98f72 0x3006081817c8c73) (w 0x18fc347832b16b1 0x1e8c1f28459168a 0x1b5c608841b128a 0x22644488895184a)))) (q (q (q (w 0xff463a88970c12 0x223c4a48039111a 0x1cf43b383fd159e 0x223444887830eee) (w 0x2eca36bcc290072 0x121c1d94b45877a 0x1b5c4a4854e96b3 0x22744488039111a)) (q (w 0x301e24486468daf 0x31d2606c41715b5 0xe44468c1b87fa 0x2f5a621cc29183b) (w 0xe44468c518912 0xed462b4c759852 0x2e1c21d84490862 0x258c4bd869b0cae))) (q (q (w 0x16943bb877b0ece 0x1c7a32bc3fd0c12 0x149421a87d9091e 0x195c2a6843b089a) (w 0xe4446860907fa 0x223c44b88990c66 0x224444f8c4318ea 0x2dea32bc6d71852)) (q (w 0x299464046d78ca2 0xcc40ee4897869a 0x17bc1c98747065a 0x14925bdc6a30be2) (w 0x1944356837118f6 0xf7c2184b87913e 0x168c30b843b171a 0x221c5bd8b870e86))))))))) (q (q (q (q (q (q (q (q (w 0x13743fd8949112e 0xff444784d909a6 0x1a54444860918a2 0x1de439e8a690f96) (w 0x222c44987830efa 0x226401c888d10aa 0x307444f889d09a2 0x1d0e4488c290cae)) (q (w 0x215c3bcc4010869 0x132a42ac6090e3e 0x191a449c48d022e 0x2d1426348978cc2) (w 0x2234628888e968b 0x21525bdcc290072 0x114c3d1485588b2 0x182438f8855086a))) (q (q (w 0x123c292471f87fa 0x11340d6855090ab 0xff442a871f0fb2 0x224461487431132) (w 0x2dea38fc039111a 0x224432b871f09b6 0x2ecc25f84308caf 0x329427f845107ee)) (q (w 0xe44468603112a 0x1d0e24f8bb28e3f 0x25ac5fc83bf0766 0x16e43ecc8950ae6) (w 0x195c6148039111a 0x2e1e1fb843096f7 0x151c550c4511541 0x1c7c5bd83fd0a92)))) (q (q (q (w 0x195c3018c29112a 0x1ed238fc039111a 0x148c1d985e708a2 0x123423f8603112a) (w 0x115c56e4523968a 0x227c5af8b448f6b 0x2d7e24684ca95bb 0xe44468add1851)) (q (w 0xfdc5cb4add8e3e 0x1acc06d4b7b874e 0x36c2e187a281b7 0x1e8a06dcc9d16f6) (w 0x223406d845108ae 0x120c32340db8072 0x1c7c56e80da971b 0x1aea06dc6571852))) (q (q (w 0x227238fc6c10182 0x25743c140db81b6 0x2b76119862e92bb 0x22541d9847f1765) (w 0xe9c1d68512983b 0x19b424f8bd89887 0x144c2dd87d897b3 0x223432b8c2917b2)) (q (w 0x36c3368c750072 0x151c01c8bda8fb3 0x223432b86030fb2 0x144a2a3cc750072) (w 0x31d42a384570e86 0xe444686571852 0x30722a3c0db0cda 0x10c2291c52307ee))))) (q (q (q (q (w 0x115c1de84371846 0x180c5a2848d0a46 0x215a291c039111a 0x2fe458583b3090e) (w 0x1d0e5d988950ae6 0x1d0c3ecc3fd172d 0x1d0c22887a28e87 0x1b5a3a1c039111a)) (q (w 0x2b2236bc64b0652 0x1e8e30185730b76 0x223242bc2e506dd 0xc92564c039163e) (w 0x2c7e170864b1372 0x1b5c1b88b77135d 0x2c7c54f82130726 0x3a42398b790cda))) (q (q (w 0x2b241da84bb096e 0xea444f86030f46 0x1d9c01c888d08ae 0x1ddc3bd873d12c6) (w 0x29b4447854f0f06 0x252429187430cda 0x195c61488910a8e 0x36e06d8039111a)) (q (w 0x147a109c4db0aa5 0x30944464523891e 0x36e06d85270072 0xf0c26680cf17bd) (w 0x2c4c58a861c8a8f 0xefc2ba4657889a 0xed44a78bd48daf 0x1574218856f178e)))) (q (q (q (w 0x222461283fd182a 0x226444e86951836 0xe9c35886b70d6a 0x1154613889b0f86) (w 0xe444680db1856 0x131a06dc89f112a 0x36a3a1c489077a 0xe601c888d0c12)) (q (w 0xc6206dc4ab0765 0x108431347a38e56 0x223625486689113 0x4340c448958d16) (w 0xfa411b85ce9133 0x25262b9898a913f 0x9124c5c0cf03a1 0x284a536c6c10e0a))) (q (q (w 0x61c0838a9f80e2 0x6ac3ed883b0ffa 0x2b260c681ad033a 0x193a58fc3f10a49) (w 0x22844598b439686 0x33445b86950d26 0x2d160388a13019e 0x22da5bcc52718cd)) (q (w 0x12244598b978d26 0x149423984b9114e 0x1d9c0c580e90806 0x2ece5bc854f0eee) (w 0xdc45e3c36b1141 0xa1c1ca835d17ab 0x276c02287db0552 0x1b445d9805900e2)))))) (q (q (q (q (q (w 0x2de42a787830e7a 0x276c14c4bb39426 0x1abc14f82ab110e 0x25764ae855297b3) (w 0x67441d8ac90309 0x17b42f34ac9831a 0x32dc5ea4bdb8d5e 0x28745d94bd5872a)) (q (w 0x306e56485450962 0x22dc5ed887917a9 0xaa460d86b31162 0x319a43cc4451592) (w 0x229443c88a90a72 0x284c03f8047008a 0x27540c2810713b6 0xfc45ed4c1b835e))) (q (q (w 0x29a44f1861b0856 0x308e1208286983b 0x1d72613c4fd0999 0x2074636838310ea) (w 0x6140c681b30aba 0x22dc4588ac7088e 0x30a63ed88870d6e 0x1cf43688c2317a9)) (q (w 0x314629385209857 0x2f5262bcccb0aa1 0x306c39c881d0346 0x22c408f8447183a) (w 0x22a435b8c29116e 0x2c023804510f2 0x12c402c84270112 0x21e6154808f0502)))) (q (q (q (w 0x1a4c45983fd10a9 0x14942ae8ab297ab 0x2f5445b4c1b8a42 0x21e4452807f1426) (w 0x2e0e2988b8290f3 0x6c43fe881d0682 0x2b245a28185036a 0x22a450e88b7116a)) (q (w 0x307625886b70d66 0xddc5e3c241178d 0x1b441ca828706e2 0x13742a987830e7a) (w 0x6d40d887fd103a 0x2b245a28443030a 0x229460e88b10556 0x21e43ed805900f2))) (q (q (w 0x194432588b2968b 0x1efc614c6770d26 0xa1c1b88bc698db 0x1cf43688391136e) (w 0x1ff4270834118da 0x61408380cf019a 0x1ad40dc88b7116a 0x22c41558b451152)) (q (w 0x1f6c0388a13183a 0x2c4243cc05910f2 0x215a4dbc3830a62 0x1a4c45088b304aa) (w 0x276c45b8b458d2a 0x21e643c89db910e 0xdc41bc83691141 0x23c5ea8088978f))))) (q (q (q (q (w 0x61260ec00b0502 0xd0445a4c6d831a 0x22c459e86b318eb 0x2c443c182ab0e7a) (w 0x20741c185310a9e 0x6140da81b10ffa 0x45460e87db1592 0x307645b8879114e)) (q (w 0x229c08a84d1145d 0x28ba60ecc1d10f2 0x307445481150ac2 0x186a2b0c879114e) (w 0x11c4528bdb088e 0x27543fe4bdb80fe 0x1ebc615818d0352 0x2c343ed804517b6))) (q (q (w 0x22dc45882ab1426 0x158443c80590d6e 0x1e0c628855090f3 0x1ff24eacac91856) (w 0x275445b4bdb821e 0x1114154804700b2 0x21e4454807f114a 0x158450980710fb6)) (q (w 0x13441da8a428ac3 0xdba43cc4cb099e 0x15844ed4a4384aa 0x28742768bda8ac3) (w 0x17aa4edc545116a 0x16c44c24bdb8ae6 0xe0c1ca45af8b5e 0x33c0668c288b63)))) (q (q (q (w 0x62c453811f09c2 0xd041cc873712c6 0x6dc3fe86b5116a 0x1f6c35b88b1056a) (w 0x22dc1c1818d0372 0x15840c381b3103a 0x30a62f7861a983b 0x2284615c25906dd)) (q (w 0x8416486c505a2 0x16bc06b81290df2 0x1d2430d861d0cde 0x30a401184ef09ce) (w 0x3a445588591146 0x29a439b86df0e6a 0x22d41a083990e72 0xad40db87fd0d6a))) (q (q (w 0x6e43ed86b71162 0x207445b8383031a 0x284c01881870366 0x15840c58c1d022a) (w 0x111c3bc88a48043 0x307408a8a130042 0x6e42b188b10fb6 0x61c0c586af0d6e)) (q (w 0x149c28f40218ac2 0x15840c580cf0047 0x1ddc011854e81af 0x229c26e84bb0ece) (w 0x41c06781150ffa 0x62c07483ff1426 0x844548187031a 0x1abc21a8437076a))))))) (q (q (q (q (q (q (w 0xff421a41298ac2 0x6345ea8bb285a3 0x844548561030e 0x1ff426e88a68733) (w 0x2282273c107022a 0x221c12984ef8d2a 0x1cf41ca82ab17b2 0x284c0c685510f06)) (q (w 0x15840c380211152 0x16be29389aa8ac7 0x276c35985631161 0x62c01088a909ce) (w 0x2ddc45045638ac2 0x16bc2b1837106f2 0x62c1cc84e71426 0x10ec01088a90ac2))) (q (q (w 0x221a094c8b70252 0x2f1c58882ab168a 0x139c45b80d7019a 0x15840c3818d0316) (w 0xe4a1ccc0211152 0x22c435988b50682 0x153c3c1873d0732 0x1ff445b80d7178e)) (q (w 0x62c08380cd09ce 0x22a42b08187031a 0x276c5d940d78042 0x15840c3818d0316) (w 0xe6606b80211152 0x2ecc5098b790ac5 0x15840c3818d01ae 0xe6435988b10886)))) (q (q (q (w 0x844548129114a 0x17c4ea4399916e 0x94c22288870552 0x6c41b587db0092) (w 0xe0c1bc881d1142 0x284c1cc8371116e 0x22a409488a501ae 0x862b081870042)) (q (w 0x35e276834118c1 0xe4a094c70d050d 0x1b021ccc33b06fa 0xeca273c2a1054a) (w 0x15942b0c5410a7e 0xa8415281dc8ac7 0x1be6180836e8b5f 0x3450949d586d6))) (q (q (w 0x191a4edc8ad001e 0xdaa5a2c4a9093e 0x15d42f54b7984aa 0x2f1e2b98b449767) (w 0x62a5eac2b90531 0x20421c4bd9820e 0x2d5c108829c983b 0x2b662538ad89853)) (q (w 0x29325f1c6b317c5 0x6cc0c34a4d81e2 0x3206520842a98f7 0xda2641c45d0ad5) (w 0x8d45a44c8785ca 0x25925a4c0ab015e 0x16324b2c2ab0b4a 0x1dfa4c0c6791302))))) (q (q (q (q (w 0x15cc609477f8b4a 0xfa41d94c13989a 0x15cc3038bc71952 0x325610382969927) (w 0x10fc214840b0c2d 0x25343d287930eb6 0x288428188068c2f 0x115c2184c978666)) (q (w 0x131c4c584cc9933 0x32ce06681d49943 0x29860f282b914c1 0xeca38ac7150511) (w 0x4540c54a4f949e 0x32ee180838c9973 0xc7c1b74cc784ea 0x27f64fe8396999b))) (q (q (w 0x149429084a119a9 0x191c18282e699ab 0x270c21b4cd98c9e 0x336e08a81849387) (w 0x193a66ec48b1595 0xc143274cdf8912 0x2a2a670c4890c8e 0xb9c3274ce384c2)) (q (w 0x31c2670c48919c2 0x2cbc5274ce584a6 0x339e1058326949f 0x33a60e981d10539) (w 0x8324fec33313f9 0x165e2cb85a10462 0x33ae1bb81a30729 0x17f264bcc971151)))) (q (q (q (w 0x1c0c2f14ced8842 0x4543fc47038bd6 0x33c61e185a099df 0x10e421a83db19a9) (w 0x33ce1e083b28873 0x1b0267ac3fd0bd5 0xaac5f64cf78e0a 0x2b5c4e18b5497db)) (q (w 0x1c3414249c38786 0xfa41ef84cc8e1b 0x1ccc391831495af 0x9cc13e804a99f3) (w 0x148421085e899f7 0x9ec2fe4cfd87f2 0x132c1e08a4e99ff 0xdc454b4a4f899e))) (q (q (w 0x120425384ca9a03 0x340e21d80988903 0x275a682c0cf0315 0x12842904d078226) (w 0x47a684c5250922 0x13844bd4d0b8016 0x343e65983229a1b 0x12842484d11864e)) (q (w 0x344e0fd89068923 0x166268ac0cf0c95 0xf7c1e44d178b72 0xf261ee83c89a33) (w 0x180c68dc5c30c4d 0x17462e886b09a3b 0x10662f284190bd5 0x347e4638695125d)))))) (q (q (q (q (q (w 0x2f2a690c69511e5 0x12fc1e24bcb888e 0x348e12b8b0b0b2e 0x1f52692c6950fe1) (w 0x1f82693c05f00da 0x34a6693884100b6 0x1872695c3b90859 0x2df41734d2d888e)) (q (w 0x3441f485cb03ce 0x22a2697c6490c8e 0x32042a94d139a26 0xfa467e83b29903) (w 0x12e2698c581168a 0x2fb44024d338206 0x34be6978d309a6b 0xee407b8a110635))) (q (q (w 0x23a440588f903f6 0x2b8a508c8ad1226 0x1f0c5088d318f82 0x30cc28786b10c16) (w 0x192426882c90a16 0x17a23e1c6470912 0xd443eb85f9049e 0xe9c1d783f90a2a)) (q (w 0x149c39f4a1185fe 0x182447485210772 0x235c43785830bc6 0x40c0ce86ca90df) (w 0x21241dc844300da 0x614474860b0072 0x241443783fd0d62 0x22b448b891311f2)))) (q (q (q (w 0x14541d9813f0272 0x3444df8a1109a2 0x3dc5b387c4827f 0x241c457880d0d97) (w 0x100c0ea486f91f6 0x1b2c40148d781a2 0x22944718c3311ca 0x261e4c380388d97)) (q (w 0x1cfc653852d1921 0x22c445488b70886 0x261c42c88a31156 0x1d9c39589e30eee) (w 0xee425b876f0ed6 0x31442a64b6789a2 0x261c221872913ba 0x2d9c45388fd11ea))) (q (q (w 0x182c304886f0d96 0xf2c28888d718b2 0x12243e18a11027e 0x134423982c90c66) (w 0x1a2c4df832b168a 0x192432380d11a5e 0x21040a88822827f 0x1a5448746cb9176)) (q (w 0x1482437c8bf0f87 0x31dc09f4987931e 0x263e0778960827f 0x179209fccad027d) (w 0x2cea508c5ff0bee 0x17442f24b458206 0x1f5c4df824f0bd6 0x1604593868d05fe))))) (q (q (q (q (w 0x191c068813f0d12 0x110c21545d18c92 0x329e13d836a96cf 0x1f5c12788d70bd2) (w 0x1a244df82ff0b02 0x34409f868d164e 0xdaa09fc6490c8e 0x10642f288d799fe)) (q (w 0x34be02482fc964f 0x1dd269bc57d0e11 0x217a69cc91b001a 0x84269dc8c3001a) (w 0xa5614c82950c1e 0x340e981d1052d 0x34ee0078d3a9a7b 0xdaa69ec00f1a79))) (q (q (w 0x212469e8d3f848e 0x212400687629a83 0x26e26a1c849001e 0xa5a6a2c64917ca) (w 0x1ee433b4d478c0a 0x352606885248f73 0x16826a5cc790789 0x15cc2cc4d4d8ae6)) (q (w 0x354618383669a9f 0x354e119822d052d 0xdaa530c60514c1 0x167a6aac2471572) (w 0xbfc6a84d578c0e 0x111422688ec9aa3 0x356e0ef862e9ab3 0x2b2a6aec60f1595)))) (q (q (q (w 0x1f40084d5f891a 0x46450b4d6180ee 0x4640388a169ac7 0x359e044818a9acb) (w 0xdaa55fcabf11dd 0x35ae0c38d69808a 0x22926b6ccb306d1 0xee44574d6f8772)) (q (w 0x35b66b58d6c9ae3 0xa6a6b9c047159d 0x182c4cd4d75845a 0x35de12a85ea9337) (w 0x35e61d585811755 0x132a5e0c4dd1781 0x94c0e94d7b8236 0xa5c03981d09afb))) (q (q (w 0xeca6bfcd7d0532 0x350a6c0c46308d2 0x93c41e4d8384e6 0x7ac6a04d858d2a) (w 0x9ec13b860b03ca 0x361e1258a109a83 0x1a2c34683e91771 0xea45dc86909b13)) (q (w 0x2ee66c486690952 0x1abc2f280490bc5 0xf5c00b80269b17 0x363603a8762802f) (w 0x2ba26c7c4430aa1 0x169430c4d919092 0x50a6cac2ab1b27 0x28542144d978056)))))))) (q (q (q (q (q (q (q (w 0x2f941d94d99896e 0x213c41e877305b6 0x214c42486930d2a 0x366e0ef856485b7) (w 0xeca6cec6d10edd 0x1a5441e4d9f88d6 0xfa41ee896a9b43 0xb9c00587029b47)) (q (w 0x2df46a18209040e 0x181c323864f0cc6 0x34bc3b14da58ae6 0x348c3b14d2f81a2) (w 0x350c104848f0c0e 0x369469786490cc6 0x10742b986070832 0xecc1fb8c4f0bf2))) (q (q (w 0x1922691c849178e 0x1662697c6471a5e 0x2fe4697867f1a46 0x181c4248bc70766) (w 0x340233fc3bf0ae6 0x2cc64382ab031a 0x2143b187031072 0x8ac103822f00b2)) (q (w 0x107421284351616 0x17044268c4f0b32 0xecc6a18bf907ee 0x181c42486610cc6) (w 0x107458540858ae6 0x304c2008c4f0ae6 0x2ebc06887630802 0x181c33f80850c92)))) (q (q (q (w 0x21612083bf0ae6 0x31343b183f716b1 0x2124042827304a2 0x1d8a042c3bf0c0e) (w 0x106420083b3090e 0x181c42480850bd6 0x1662042c3bf0ae6 0x17e46d28d430b82)) (q (w 0xecc20c83f7189e 0x21432386610cc6 0xefc2b986071092 0x123c5858762810b) (w 0xfdc627841d178a 0x10762b98849075a 0xecc58c848312b1 0x21241df8085083a))) (q (q (w 0x293c1e240858ae6 0x96c1038c79083b 0x15cc30388491a86 0x1072243c049010a) (w 0x7941258c9b07be 0xb7417180cd090e 0x15cc303884901a2 0x26bc0248763010a)) (q (w 0x12343b144878092 0x193c24787628bf3 0x121e2b98049090e 0x19fe24784030ec5) (w 0x2f12585c9e70511 0x15cc42483a90cfe 0x1d8c066841c96b3 0x2f9404284030906))))) (q (q (q (q (w 0x121c20c8b590766 0x10762b988490c0e 0x107456780850789 0x34a414f80ac890f) (w 0x18ba5acc28b050a 0x111442688450d6e 0x1f54693842d088e 0x1a544294c4d815a)) (q (w 0x17ac12c8c87907a 0x10762b98607083a 0x2922691c48f1789 0x348c3b14a4989c2) (w 0x212424383a9083a 0x2e946a1441d8ae6 0x17ac60982730d66 0xe9c1ee867f189e))) (q (q (w 0x107433185730c0e 0x313c2e08d82890f 0xecc5ee8bab0832 0x181c42485f9090e) (w 0x198c33080850ae6 0x26bc6d04487883a 0x214c2b984870c9e 0x19240688762890f)) (q (w 0x15cc24385f98c8e 0x9443038b60890f 0x350c5d5c573090e 0x181c20e82d7174e) (w 0x1acc5934ba78ae6 0x333c6a08d4297bb 0xf742df8bdd174a 0x2df42f284190766)))) (q (q (q (w 0x2124330866305ce 0x121c00585730c0e 0x36825eecba7083a 0x362c2fe841916fa) (w 0x2f745d585d10d66 0x214c2b98607174e 0x2d622e8c41d090e 0x8ac1178c4d13ce)) (q (w 0x10c6a18a711072 0x2104120827304ae 0x19fc2f54b5983e6 0x15cc2e8864f0c0e) (w 0x2141da8b588cff 0x16640248c4f1552 0x19fc1288d430b82 0x17443248663090e))) (q (q (w 0x2163038573083a 0x1acc1d98a671749 0x166411580850bea 0x9446278d430b82) (w 0x2f94331867f0092 0x107424385d10c92 0x2162b986071092 0x10762fa85bb0765)) (q (w 0x10742e783a71825 0xb5c3248be50cc6 0x94462785971a86 0x8c4424804904ae) (w 0x25ac2b986070b42 0x198c2fc4251810a 0x1c5c2738284890f 0xc6418a80bd05a6)))))) (q (q (q (q (q (w 0x19d43df86d10e56 0xd644238835066a 0x168c319883904b6 0xbac12081f312d6) (w 0xc9441d88510ca2 0x21243328bc51316 0x121c2fc83050616 0x2142d0825103d6)) (q (w 0x2692128c5730c0e 0x214c12882810d2a 0x9446c28d4284a3 0x15cc30385a10462) (w 0x165a128c08512d6 0x214a243c76305c6 0x3504173425184a2 0x29da2e8c1eb0416))) (q (q (w 0x2b43ea8d29055a 0x168c2438aa90802 0x2142d081f312d6 0x9442f285ed0bd6) (w 0x174441c86070ae6 0xf941f6866b0c92 0x168411885cf0752 0x7ac426808512d6)) (q (w 0x10642fe827d04ee 0x181c2b982510bca 0xecc3308b8c890f 0x1064042896b0b7e) (w 0x21242b9860704a2 0xb6c6a14487890e 0x8c424385bb1422 0x944042896b0b42)))) (q (q (q (w 0x2f9216dc6070ae6 0x284420e8d4305ba 0x25ac2d082311092 0x15cc12885e5010a) (w 0x2522118c2db0c0e 0xb7630383a90cc2 0xb745e285bf0765 0x25ac42480d10c8e)) (q (w 0x181c1288419010a 0xb6e11882db0ae6 0x16fc33581eb0bf9 0xb6c3248be50766) (w 0x9442f284190462 0x181c2b9808512d6 0x1ec21a40859092 0x180c317423188ba))) (q (q (w 0x232c27087fe84a3 0x22d427087fc85b7 0x1fe4270879a85bb 0x136c2708806883b) (w 0x204c26e890c890f 0x13b440245d1890e 0xf9406d45f991ea 0x36e2b68b030ad2)) (q (w 0x11c61d483ad08e1 0x17462e885f91201 0x199640184dd11c5 0x19fe26383df1711) (w 0x20e640884dd1215 0x1ac253bc045052d 0xf9c0164b038c16 0x29de53b829a87cf))))) (q (q (q (q (w 0x2d661d38b4f13c9 0xda25bec085109d 0x94c65942d985b2 0x1ac25c6c36906d6) (w 0xf840164ba78c1e 0x1f540d68844805b 0x110c45249ad935a 0x14e44e24bab9162)) (q (w 0x2f76570856c938b 0x2292626c0e10295 0x110c2a94ccf80da 0xddc0d389ec9a47) (w 0x32ac1a78c4c86ef 0x34be27c8ad893db 0x33026a0c1071425 0x17fc3b94cc18956))) (q (q (w 0x28de3058a368ee7 0x341a5f1c60117c5 0x121c2fc4d078232 0x5e10d8016890f) (w 0x8c210dc0791b19 0x4346a042318c22 0x2e1e3048b868bf3 0x34723ebc00f0fad)) (q (w 0x183c64a445788ae 0x33c63068cf0992b 0x2f12573c3ab15cd 0x18446144bc59462) (w 0x36e2c080da9853 0x362268ec6b71b35 0x69c4db4d4194c6 0x356e35b8d5a936f)))) (q (q (q (w 0x2ed24f6c1ef13d9 0x15ec4c24bb5874e 0x20de3048836930b 0x1ed22d5c5790b55) (w 0x1acc22b47b58c06 0x35763088d5c88af 0x270a60ac6091829 0x181c60949c38c1a)) (q (w 0x29860f68a609827 0x35a672c00b19c9 0x181c4a440d78356 0x111402f842c9293) (w 0x230c69d4d838772 0x2f9433586489a77 0x29463078a5097cb 0x8c26c2c2bf1ab5))) (q (q (w 0xf144b54d8987fa 0x36361fe84389b17 0x366e47984450fe1 0x36863e984451045) (w 0x18a26d2c3b90b19 0x24a26d3c5810b06 0xc926d4c8f30772 0x31e42e74dab8602)) (q (w 0x169449a4dad8b32 0x19142ba4daf9252 0x36ce08681849b63 0x344262ecc5d0b69) (w 0x111c4724db583a2 0x1dc4d84db78fca 0x179420c85fc9b73 0x36ee0078ce88833))))))) (q (q (q (q (q (q (w 0x2474006800f0f35 0x352e6a585a09b7b 0x351a6dfc4010d79 0x109402b4dc18496) (w 0x37161708d449b87 0x24826e3c54115c1 0x372648e891b0ca6 0x1e6c4f786531a71)) (q (w 0x37266e4800d001e 0x75a4cbc9970131 0x372e2bf800d001e 0x7426e6c2d50fad) (w 0x128c3344dcf801e 0x1fb422388ee8947 0x1bde37b872e9ba3 0x19d216ec2dd114d))) (q (q (w 0x35241b4472f8b4a 0x53c0a686c49a93 0xf402681609ba7 0x5863b684bc809b) (w 0x375630282bf0531 0xdbc1b583891b99 0x2b9657285e69baf 0x2b6a6ecc12306ad)) (q (w 0x376e26584cf07ba 0x19a26eec3b90979 0x2aa26efc2e105aa 0x17926f0c99b0c16) (w 0xc926f1c41904ee 0x82c1914de5822e 0x37a623980229bcf 0xc9419382091b99)))) (q (q (q (w 0x37b62d2858a9bd7 0x31526f7c3b91081 0x1a4c5be4c558772 0x35446a98dca9be3) (w 0xd1c1a58dca9be7 0x37de0248ace9beb 0xe426fcc1130ff1 0x3c3fc4dfb93ea)) (q (w 0x74a6fec80b001a 0x7ec4524dff801e 0x255c1444e0191d6 0x307e60f85b692af) (w 0x326a701c4650765 0x17c4774e058c02 0x40c07788049c0f 0x1e460fd87909c13))) (q (q (w 0x382e006800f10d9 0x1ffc41e80f11179 0x1ff407888a69c1b 0x340084e099c12) (w 0x382e4828e0a9c1f 0x244c006800f0ee1 0x34e60078d389c23 0x10aa709c1fb14b5)) (q (w 0x249a4f3c28713ce 0x94270ac8b503f6 0x376c28f4e1788be 0x24da70cc489165e) (w 0x24da70dc3df07d2 0x19fa70ec3db07c6 0x164406681d507fe 0x12ac58c89370c96))))) (q (q (q (q (w 0x2b3c70d83b3181a 0x122428f8b2f1c32 0x363c036897e8cff 0x387e15483949633) (w 0xee4710c06d085d 0x389608183189c47 0x9642f58db106dd 0x161c6d8c5250d5e)) (q (w 0x389e20187c3117e 0x26d42c5865115fd 0x258c4f48ad50cea 0x1ea63d48d2c95ff) (w 0x123c1b785e11665 0x19f45ae4e2990aa 0x9d414b467d9b8a 0xaac1ca4e2b9be6))) (q (q (w 0x215c2f0864e9c5b 0x26bc717c855091e 0x243c349890b10da 0x1f0e3e188bf1c4e) (w 0x389e19981970725 0x1abc2f286211bc5 0xb8c68a83248c43 0x109621285fc9a2b)) (q (w 0x23926f1c10b03a5 0x1b452d4e3180da 0x243c349890a9c67 0xaa402d89609c6b) (w 0x1a3406d86909c6f 0x160434440db8a1e 0x8cc1624e398b0a 0x20942a08b4e9c77)))) (q (q (q (w 0x212a71ec4fd11f2 0x192a71fc80d032e 0x2ad45f64e4185c2 0x3342654ab58666) (w 0x2732722c0d11c87 0x182416849cd836e 0x391e02d884285a3 0x10d2724c6951179)) (q (w 0x1a4c47f4e4b80ea 0x393e29487469c9b 0x61a5fbc37d17ed 0x35b40c24e5180ee) (w 0x26ee4dd86749adb 0x3342729cd6d1085 0xdc1224e5585ca 0x396672689029caf))) (q (q (w 0x14a629685290e91 0x395e1428e570511 0x393a274c4e916e5 0x1dc63d4b738a5a) (w 0x396e129836e9c9f 0x343e53b8d0f19cd 0x82c6d682370476 0x18624e3c6af138e)) (q (w 0x3092353c6750d4e 0x1a842a84e5d8a4e 0x277439c8a690c36 0xdc41b54e5f8e76) (w 0x39244814e61872a 0x17ce20985f29c93 0x2aa4731c2570531 0x1cc52c4e658d5e)))))) (q (q (q (q (q (w 0xa62733c6af14b3 0xfc45b34e698102 0x36c62018db09cd7 0x39244d78e2f13ad) (w 0xdbc32285ea9c5f 0x38bc12c8af30806 0x240c7268e490d5e 0x3936247864a9c5f)) (q (w 0x1a2a736c1550d75 0xfdc2f34e6f8b72 0xfe42f34e718bea 0x11742b64e738bea) (w 0x39de241851e9ceb 0x15b42b4853f1b01 0x39ee6028b4f1cf3 0x64c47a87e3104a))) (q (q (w 0x23e40c6819d0336 0x39f60cb88051c5e 0xc6a73fc2b51a59 0x2fec0ef4e8183e6) (w 0x185629b86149d07 0x15b2742c1f31369 0x3fc35d4e879b02 0x3a2e2278b4e9d13)) (q (w 0x482546c6511519 0xd8c0bc4e8d81ba 0xd6c57c4e8f8dd6 0xc5a57cc1790dda) (w 0x41c4ec4e919d1e 0x27660d78185030e 0x15a42b585071b01 0x3a5630286b09d27)))) (q (q (q (w 0x2f8a4bac44312e9 0xf342db4e978876 0xeca74cc58b0b1e 0x299e3168a670842) (w 0x3a22736c1531cd9 0x7c474c4e8981f2 0x1154571856c9d33 0x2b8a74dc53f0a82)) (q (w 0x3a762b5856d0a82 0x3a7e03380610af9 0x3a860dc846d0ad5 0x210a751c46d1805) (w 0x129c5334ea59c12 0x3a9e4d1828694cf 0x10e2754c5731a95 0x92c2f34eab9552))) (q (q (w 0x9bc13b85e69d5b 0x18bc2fd8ca29d5f 0x11946cf45fb8c5a 0xc922fdc5fb1947) (w 0xb0438c4d9f85ae 0x82c6874eb18586 0x35041828bb89a1f 0x2ee614f8cc8860b)) (q (w 0x1ac2664c1f30b19 0x14443484d419c5e 0x300a759c34d0b7e 0xb8c6684c038a72) (w 0x3ad6571856899a3 0x3aba749c1c11d25 0xcd41c94eb7808e 0x3aee19a881c9d73))))) (q (q (q (q (w 0x27e2440c88105a5 0x1aa433b4ebd8d3a 0x276a354c7b70726 0x2de275fc3870712) (w 0x272a760c39306e2 0x282c7124ec380b2 0x136c22288f09417 0xdba762c54f0aa2)) (q (w 0x51a431c36910c6 0x1b8c0ab4ec78192 0x3b2606086e38012 0x104435686930cb9) (w 0x16bc36487470f66 0x19761508331065a 0xb843d9c693105d 0x5f44d1828a9d97))) (q (q (w 0x3b3634989309347 0x5ea767c24f06d5 0x1a4c1694ed192a2 0x55c37287649da7) (w 0x12f20abc0c308f6 0xe2372c39b073e 0xa6c01c4ed584aa 0xa7c02c81f30506)) (q (w 0x73406088808507 0x3b5e4cd80389103 0xe5a767c3891d9d 0x2e12158c3310562) (w 0x3b225b4c10316d2 0x1bdc1c24ec9806a 0x1bde0408b56870b 0x208a5abc05b1395)))) (q (q (q (w 0xee45514ed98706 0x3b766aa80389db7 0x3b7e03180690dc5 0x9541b58cbb06dd) (w 0x13642208b4c9dc3 0xec14543b7876e 0x2d5e1548b569dc7 0xdbc14b82c91d01)) (q (w 0x3b9626d854e9d03 0x3b142a784db0fdd 0x20c46d082129d8b 0x24d46cd82129b43) (w 0x36867628da10a62 0x3b1645785b91161 0x35643f084430fd5 0x12d625a842c9ab3))) (q (q (w 0x167a773c6930ee9 0x9ec65d4ee98b82 0x3bb634988529dd7 0x12ac6ef4eef909e) (w 0x3b3676689349de3 0x3bce3ed83330fa1 0x18ba77ac5c90765 0x117c2e28ef78586)) (q (w 0x3bee15b82989df3 0x3dc55a4efd848e 0x333e667883a9dff 0x2a7654e8c750ff9) (w 0x12c470480f70fe9 0x3c061278a1098eb 0x2042781c6931029 0x1b40be4f058d26)))))))))) (q (q (q (q (q (w 0x2052784c0f11e0f 0x81414d4f0b9e0a 0x1a4c4424f0d8576 0x37fe0068dfe9e1f) (w 0x1f5a788c6cd0c31 0x246a789c2c10586 0x246c69c4f159462 0xaa402f8a969a73)) (q (w 0x1fbc19a87da9e2f 0x2e3e1558b8e9e33 0x2e8a78dc4030bcd 0x2c546c74ba388e6) (w 0xe0c4974b15971e 0x277c4d04f1d905a 0x1d2278fcd8f13bf 0x26d2295c52f0a56))) (q (q (w 0x243a297c28b12aa 0x255c2c64f218d26 0x7ec5858d2a92af 0x136c19a8c609617) (w 0x3c9606282f09e47 0x34de01d8d370489 0x24d2793c06d1a41 0xcac1934f298d2a)) (q (w 0xa241cb81f31e57 0x3cbe2dc86909e5b 0x89635d82250d81 0x2582798c9fb1c49) (w 0x1540554f338656 0xe5a229ccab08a6 0x3af279ac19d1e62 0x268478e4ebd8d4a)))) (q (q (q (w 0x3b9c4f74f378726 0x3cee349892a9e73 0x383a79ec2a90fe1 0x14c44f04e0f801e) (w 0x3d06298882e9e7f 0x5ba7a1cd211175 0x38c0b74f4580aa 0x1f727a4c53b1e8f)) (q (w 0x34943ee4f4b8d2a 0x3d3634988c89a4b 0x1b443798bb11e59 0x3840a24bb18e7a) (w 0xc5c4fd83909e9f 0x2a1e543831a9ea3 0x179a7a9c0510155 0x9fa7aaca6f0bfa))) (q (q (w 0x9fe029824f0bee 0x1f4a7abcddf0d19 0x1d8a7acc1a7035a 0x198c3464f5b8212) (w 0x1d9c62a4f5d869e 0x7ec6d24f5f947e 0xcd426d86789b4b 0x3d8e37e84e69ec3)) (q (w 0x350a5c1c1a71705 0x5ba7b2c389070e 0xe1c38c4f67928a 0x3aee75d88309ed3) (w 0x3dae452833511e1 0x3db64ed83351b79 0x31827b7c0e30295 0xcac78f4f7189b6))))) (q (q (q (w 0xd3c1a88d429ee7 0x3d7c24b84b69eeb 0x1cfc30e87a50ece 0xee426d84430b4a) (w 0xe2c13c816e8e7f 0x3de611781489eef 0x2d820b0c1610e51 0x9bc6ff4f7b84b2)) (q (w 0x231c39788ca84df 0x1b441e4f7d918a 0x1a544424f7f9176 0x1a544994f819a76) (w 0x3d344664f838d2e 0x17b44cf4f4d9f06 0x100c06c499f8482 0x3e1e0d5880e9f0b))) (q (q (w 0x3e260ce81ab0fe9 0x248a230c44308c1 0x13b44654f8b8772 0x383e3f38e0e9f1b) (w 0x3e3e40a84ed1269 0x214a7c6cf8d0ffd 0x1ffa7c8c8151e12 0x3e4434a883d1e12)) (w 0x23ca7c9c7830de6 0x7cac8230a62 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634576),(11,1188999232510689289),(16,141299459285046),(17,1720413),(22,109412682432649),(23,515043509127709532471063355532),(28,1425454),(38,703177750375228977241928114187),(55,13097638680886774136866),(66,133606166216734),(106,136355885326525),(107,544988887400284185),(108,11342594186),(109,9445854485753913147545),(148,1445681871819456526),(159,9445854496203233575094),(171,34457485285851971472023562),(176,1400667318371532822),(202,36573216146123571549315086),(232,11208376458),(233,11476811914),(234,12013682826),(235,15234908298),(238,14905419600110310195234),(239,1085492869623087313),(240,11611029642),(241,12147900554),(248,23757471843),(256,87421711687822),(257,10847144912192706764806),(262,100067236446375),(263,126455515512999),(264,126456052383911),(265,12987052816778589241376),(269,932325396946477086),(270,7302553858654636807934968194465862),(274,16616688727486171559200521059907477510),(280,1013423729169260689),(287,70124486732194071539032209),(290,1342104577746755594),(296,9445818460806795878576),(301,837765199746654346),(310,18112759891526742782501742838389424141),(311,1026919682966642856),(319,72844717449823021520101521),(321,130845172359183),(330,6715407572583371309198),(339,13577348635934796931113),(344,1441182120080048145),(358,113810125070481),(360,13960339598),(361,11289920815357093109778),(364,103366643851411),(365,9150422813659485626426),(366,9150548930945954291766),(371,837769598330101906),(372,1089971177462849682),(376,4316799350066922192914),(379,931043344219167655751412547668),(382,131957369094346),(385,116560246309013),(386,5192913425823259307701112717861031),(417,2434136757675242939008448914014232),(443,3579082725449796026397),(450,2515266397298923014271456770277404),(460,1441220608355901472),(466,14794739153262386675778),(475,3579060206902842753046),(477,12027664488512367419398),(484,126458401571015),(499,114910240571529),(505,181424519471114),(519,1504253408134668358),(524,1080994767620636842),(526,9150269687976908496983),(530,131957301543053),(540,1071982069532934286),(549,13577312604388663763017),(553,41376846295523683989673003941455052936),(554,1026944424327389391),(555,1121528814205788361),(560,10588940058399395668000),(568,1080981022584717456),(573,1522279351851835410),(576,995413729444282515),(579,1008923974476701785),(584,1089992620221554834),(593,134706416476340),(598,121508719665298),(602,100948589850123809736286222),(627,14315123789751940145186),(628,12987052816778052313120),(631,102266796220470),(640,1026940026482163865),(651,77380403053824404779958424),(657,16309256339),(660,123315045737123898500644930),(661,123314123386407213708361757),(663,36572035410396463296200718),(665,307039356319737415769300418588),(675,1040450275608486035),(676,14564368591),(688,1026944424931295389),(689,77379665184062556111175837),(696,1544791853705740358),(698,16242229475),(702,14942159955973048975366),(715,8781690634857772138670),(725,2454431560583041301546289728946210),(726,1035943925054292115),(727,14905419600110645796898),(728,1441220603456782365),(729,13282160193960348811304),(730,13282196222757367775272),(731,13282196226605859799080),(741,1080992019110232232),(742,1117020816129196200),(743,1117024664621220008),(744,1117015867252736089),(761,307042076661126502511570075692),(764,716156463526002742),(765,5192913425520954056805164701294737),(766,131957301805228),(778,15101190349),(779,13245271208861257801798),(784,141302412222634),(796,93696068076206599713513494),(811,34155991763778151360233489),(814,2329486769183317684971020498697034214619130784878239801378),(815,972895730301067417),(818,7896134288640320413774),(819,136355885498548),(820,134706416484532),(821,136355885252788),(830,9482720952853525373111),(831,133606301008087),(844,213863334035514),(851,7627097172625338603273428251639856),(852,1020159311048953521966351319072),(861,14351864145614343323654),(862,8781686124661679145102),(863,14499438098204019736582),(864,14315123789751604543522),(865,2312442300355490579888528234397714),(866,15089733908562725388294),(867,14499591230488700059682),(868,15089887040847405711394),(869,7600896314770914394139),(870,3023169),(871,1932097572630560800),(872,3547439),(874,3350793),(875,1089995918286594247),(876,3481873),(877,3514641),(878,3547409),(879,3449113),(880,3547417),(881,163425615864559321056148537350),(882,188022327369750),(883,3416349),(884,3547421),(885,3383583),(888,3514655),(889,3547423),(890,14647165183078376472610),(891,932341341543014539),(892,103916399665322),(893,224308694499386),(894,3187043),(895,96218006151307),(896,3186983),(897,8781668103664690380938),(898,3186987),(901,3350827),(902,1445681871819456550),(904,3481903),(906,34155991687194967395319822),(907,3186995),(908,963869287847886934),(910,3350835),(911,16616688715106468934918845048620662790),(912,3252585),(913,3383607),(914,170978085109792),(917,3547447),(918,103366643802251),(919,13872496542763753201720),(920,9799024707),(926,3547457),(927,20106885910747251165509637504210698274),(928,1071967774539358378),(929,1094493471136932041),(930,3318099),(931,14942313105852063088706),(932,15052993570294320398402),(934,3187019),(936,3318105),(938,15237519564973598654534),(940,24181431311140196295327758),(941,3514703),(943,3187027),(945,86871217618974),(947,3383639),(948,1544788004676763680),(950,3514711),(952,126453636218982),(953,16175087821),(954,133050705985650),(956,1071971074416165003),(959,309521583996816496009782427728),(960,100949475365906288218857546),(962,131951194357872),(963,85771705991196),(966,53199119357155448965939336),(967,2941263),(968,31435871654542306642878486),(973,136349240868984),(977,1950089428668301334),(980,34155991682695765881520145),(981,122408203798455938494070850),(982,16443416783),(985,133051376967708),(986,1085485721589465289),(988,36574286124867380446691360),(989,27112915043),(992,1843405),(993,141302277398624),(994,12618009843415447429145),(995,9039999102784500375754),(997,3416445),(998,837771247530205330),(999,9445854496201219965081),(1003,1026919683100868776),(1004,1035945575999725768),(1020,83572682735640),(1036,1441184320109936669),(1037,8296213655892576140887563882962958),(1051,16107978959),(1052,8929233021562488823895),(1066,16309108883),(1067,133603213525139),(1069,6715335506192099262518),(1071,102264380407866),(1073,102816418250908),(1075,113259496685646),(1077,14315123807345938333762),(1078,123155101335648),(1079,15033909344),(1080,954875284611547274),(1082,238048294338592),(1084,532377691032703401500782886926),(1086,4169450593402606714912),(1088,282270278373146871828672757766),(1090,98967590600828),(1092,77380144857964064680837325),(1094,134706416525492),(1097,1094493471136735379),(1098,77380440023883642274513076),(1099,1121529913046376658),(1100,824246703410585742),(1103,1117024664621359281),(1131,1080994216388550826),(1179,133605160050886),(1180,8264925050529462878257),(1181,1639378441399271468),(1182,95667176218673),(1183,12322934001327489499206),(1184,196819561537603),(1185,196819561537571),(1186,125359158403281),(1187,1071970524325290126),(1188,74962367014717751138255046),(1189,11142049619144025038865),(1190,3383655),(1191,2941249),(1192,2629919),(1193,1445673074652561430),(1194,2548015),(1195,31435871654537908059422734),(1196,14765670607),(1197,783720354011021455),(1198,3579064711051085217824),(1199,2941215),(1200,2066251526631850164238),(1201,3449209),(1202,36574175471422334782791712),(1203,4464634540572849602592),(1204,3088753),(1205,133606233923782),(1206,3383599),(1207,3088671),(1208,1697874653785276430),(1209,26599578134303431016497166),(1210,299615645461932311582263738393),(1211,36574286124865180886564896),(1212,1585320401054597151),(1213,13872496542763753201752),(1214,29319698112917294823981070),(1215,1589788262728384526),(1216,36573843430029008950460454),(1217,36574286196931022469922886),(1218,2535581007851665260734022372622370),(1219,1026941675883888849),(1220,3481959),(1221,116009685147786),(1222,133605428486346),(1223,16926990832643292876972046),(1224,3023183),(1225,1026937277300465809),(1226,1094475876802961555),(1227,111526358554691710335696904),(1228,307042076661049923723839471650),(1229,102816082608270),(1230,11142297321521979711530),(1231,71635164107590728847581198),(1232,1441214006924009504),(1233,14206428078128464511811598),(1234,770202401591640094),(1235,101167352135703),(1236,108205613165563492789141574),(1237,14765645963),(1238,123155906691105),(1239,133603213598858),(1240,1013397337400287374),(1241,118209782210702),(1242,1396182408629731366),(1243,563003285641232413),(1244,136355885252793),(1245,36574286196933771651383344),(1246,1364608281359892494),(1247,837771247731761298),(1248,111610899841052),(1249,8523422700980246069390),(1250,1153046864033218717),(1251,77682634576291403742503087),(1252,9445854489604284416153),(1253,2213825479221526577166),(1254,9445746390018148262041),(1255,9445818456959042052256),(1256,1013428124329910414),(1257,118208238706841),(1258,12550840490),(1259,117657543196758),(1260,7895994680904189681750),(1261,819754099772031030),(1262,3514721),(1263,1589832794627235872),(1264,1445708812874547232),(1265,3481935),(1266,1085491219751575712),(1267,24181431311148993462222862),(1268,3449143),(1269,1292586425543950368),(1270,75263159357832243644145800),(1271,9799024764),(1272,1026944424931369167),(1273,1040449725382910154),(1274,1445681871819423758),(1275,126456253759655),(1276,4464634531777025081376),(1277,2629943),(1278,2029358041783033077782),(1279,2810167),(1280,1292563883072208918),(1281,3449175),(1282,2810143),(1283,26599578080260235488083990),(1284,3088727),(1285,10588822942266880737311),(1286,8486326530506415726742),(1287,1292563332980850710),(1288,132506319167658),(1289,100065357152310),(1290,2810191),(1291,100615381467274),(1292,1117010367546572857),(1293,1040432131183337622),(1294,9150593984536427307062),(1295,2892119),(1296,1117015865104793657),(1297,113810192195723),(1298,87971601784979),(1299,133606032556210),(1300,16309330098),(1301,1589797059895279630),(1302,194067829227552),(1303,118761685434515),(1304,16309330130),(1305,1071959527463968934),(1306,96217938968715),(1307,129755929600175),(1308,113811198828694),(1309,133606502359210),(1310,2213825487468333629454),(1311,3383631),(1312,2892111),(1313,12550815919),(1314,133606166642866),(1315,2744607),(1316,4464634531228745654297),(1317,71938761044959085263569040),(1318,26599578080260235488075790),(1319,1040456872678277270),(1320,1040432130981970062),(1321,10469482555),(1322,1589832798117167152),(1323,13208413754460270542886),(1324,8781492448984833335435),(1325,14508844000472858901004302),(1326,8892375592454766067885),(1327,118211795427475),(1328,77380403125894095123636397),(1329,140754200338616),(1330,842274297670213779),(1331,633898146676423603467513888944),(1332,3481969),(1333,1914091971019407408),(1334,247605539200120032794440384522),(1335,130855441244333),(1336,131957301846188),(1337,1441182670238515217),(1338,1654867),(1339,1071953480082833547),(1340,6494024117452704669832),(1341,87421711753366),(1342,118208171581593),(1343,136351858475181),(1344,1026938926702100680),(1345,103366643761203),(1346,12550873269),(1347,16624574905800796888285198),(1348,125357883195549),(1349,2028404384168011861222355525255174),(1350,1693488165703065656),(1351,13872496542762679066649),(1352,1116979576859156510),(1353,1612380482732572742),(1354,119308287082633),(1355,2213825487468602064910),(1356,1008927826727501980),(1357,175934544478240),(1358,136351656902713),(1359,6715330995445109481526),(1360,1085492868750647503),(1361,13208332681418425950255),(1362,133605428469962),(1363,130855776862350),(1364,130857051480203),(1365,36572072326404258522251296),(1366,13872496541113814548536),(1367,1508768004556062768),(1368,14430060691),(1369,116009215451283),(1370,34154183771167204275593238),(1371,2213861520664204410902),(1372,1071960626908471438),(1373,1071952929991499918),(1374,9445818464106941382705),(1375,1089984367642452046),(1376,1085491220020134095),(1377,8781587041621250498699),(1378,131953073455153),(1379,131951059410991),(1380,100062068129825),(1381,1035946125889749142),(1382,1013428127551529110),(1383,16309215434),(1384,1013428127752528022),(1385,103915929804956),(1386,3449191),(1387,128107534688406),(1388,1026944424931434696),(1389,1026942225639637192),(1390,77380144857964063808233641),(1391,1080963428250878096),(1392,1026944424662982860),(1393,1121521666642092236),(1394,133056746307754),(1395,1121529364297220297),(1396,125359426871496),(1397,13872496542762007986201),(1398,833265998702682264),(1399,1153058408300879929),(1400,633900564749477809754446954696),(1401,1720459),(1402,1035928531555958934),(1403,100616052662419),(1404,151046518514938761147261861910),(1405,9187568551224390910164),(1406,87971601719435),(1407,1042418959786412277014991396902),(1408,1094477526070509718),(1409,2097327),(1410,1153058410180575337),(1411,133603213631658),(1412,1153045214430568608),(1413,255041945181199821217651351566),(1414,123705729622155),(1415,119311374598343),(1416,3579082729847909646368),(1417,12987016787981636993041),(1418,34156139337732942140399648),(1419,133605160050838),(1420,279803768724178316658479456278),(1421,16309305557),(1422,123705729687699),(1423,1720395),(1424,13960339654),(1425,15101214877),(1426,12986944727638752886809),(1427,1080994767620759722),(1428,118211594494102),(1429,6715263390866586460175),(1430,26599578134303431016529942),(1431,1720525),(1432,10551929440923711389721),(1433,1094498968359362743),(1434,133056142303399),(1435,1071983718934585510),(1436,134156727935186),(1437,16926990841650492131688462),(1438,1441220603993653277),(1439,77380107905920325476008093),(1440,124808194384050),(1441,133604757168306),(1442,26296202859679909463449614),(1443,34155733486843123370377230),(1444,62871485144761566481203340),(1445,77380440019383342121746608),(1446,29319698144468883111936022),(1447,1026944424662892697),(1448,62480206806862361237348071444314325017),(1449,10551803340134145040406),(1450,1040449725517127830),(1451,2213820975621899206673),(1452,8892357587951592669337),(1453,716156463458951310),(1454,1099011914909311159),(1455,1094493471136465043),(1456,130857051701387),(1457,1589814654229102662),(1458,29319698112943136233275424),(1459,12322934001327489499150),(1460,26296202859679909463449626),(1461,29319698112917294823981078),(1462,13577312604388730871887),(1463,133603213631627),(1464,8892402627248079167657),(1465,122408351372412926619615298),(1466,1094477526137757862),(1467,12617998475),(1468,12617998511),(1469,1035945575999725773),(1470,127004197142558),(1471,1589839391696879645),(1472,111611168940171),(1473,563003285641297949),(1474,10551929453568162258970),(1475,114363102503110),(1476,8486475169637500305608),(1477,8781690624962771632329),(1478,103366643802263),(1479,13577312604388260962351),(1480,136355885252797),(1481,8486331036855090659496),(1482,74962440756647601322213550),(1483,12214755382),(1484,1974497),(1485,1089975025887764626),(1486,13208413754460270772294),(1487,534854176828936409132123234440),(1488,824256049930616982),(1489,1589886672844808214),(1490,77380440005868694613459113),(1491,17181761711),(1492,1121529913046130869),(1493,8855364996965891448886),(1494,1121530463808979160),(1495,1121530463808970968),(1496,130872971697813208642609166),(1497,1090001967144059050),(1498,8781686124661746294989),(1499,15101214925),(1500,9445818464106940342321),(1501,1121529911972389045),(1502,1612413468148555846),(1503,1544788004676763728),(1504,29319845718421472788291606),(1505,13577366650333038239821),(1506,1117026313418997970),(1507,133606166700245),(1508,29319845686895725909377038),(1509,34155069304946488477171729),(1510,11437373169657520209951),(1511,129757540376778),(1512,73752592536779443454320793),(1513,101167352135719),(1514,8892402596458196713614),(1515,1720527),(1516,87421443268750),(1517,1094505566838538410),(1518,77379665184062006355394720),(1519,1040450275608510671),(1520,16712081646),(1521,1121528814205984976),(1522,1117026313418735794),(1523,4464634531777024884761),(1524,10551893412126692425745),(1525,1504311682318065678),(1526,11806425144171730042905),(1527,23879015370781403396653070),(1528,17181843687),(1529,1540347081171591238),(1530,8296213655892576140887563882840074),(1531,15089999657227509891106),(1532,132506319446221),(1533,9187573055923462873301),(1534,8117288055794293702795),(1535,66498742218955219549749388),(1536,10551929453568162258958),(1537,1153045213624901777),(1538,1153045213423575185),(1539,134156727894231),(1540,34155069322960886986653713),(1541,1094475876803010707),(1542,1026942225639629000),(1543,125359158263965),(1544,1080994767621038282),(1545,1094506666350182602),(1546,131956563632332),(1547,118761685827607),(1548,8929066404873313271954),(1549,1157548812849635475),(1550,8781582535272575656075),(1551,2434166482744992868098160277864488),(1552,2271889873848535090615370251567138),(1553,1360181098931675150),(1554,1802447),(1555,1013428126947156118),(1556,8486434619096563007630),(1557,12550815883),(1558,127243907144476693860114454),(1559,534850550051423518200377278608),(1560,87971601694743),(1561,2097359),(1562,1802315),(1563,14764630091),(1564,616566986126441793166385987784),(1565,4169432579003828797472),(1566,66498926686395956645273740),(1567,1589819052812550214),(1568,931039717331005828323848421448),(1569,1117015867454570701),(1570,1441205211099496473),(1571,1094507216106086601),(1572,2908499),(1573,9150679562278284198098),(1574,65288783476248604570755208),(1575,133606502359242),(1576,1654877),(1577,103375628089503363965288518),(1578,465561775529117575319551556915063255744546),(1579,1585320400517685280),(1580,8855509136350404755643),(1581,16309256407),(1582,2434149150677748454006948261855266),(1583,1445708812874612768),(1584,3579082729847909711904),(1585,16309215371),(1586,1094493471136735385),(1587,1802379),(1588,6774522901905032740218755923238930),(1589,1504313881341321230),(1590,10671538209),(1591,1802323),(1592,1089973926376063122),(1593,1441220608087490592),(1594,6715326495140123959319),(1595,2097383),(1596,1071983720075436198),(1597,123705729720462),(1598,29319845722928921511723030),(1599,2097393),(1600,29319698112943136232964110),(1601,9445746396615620690065),(1602,29319845686869884500394006),(1603,12483543070),(1604,7748434238013615292563),(1605,1802445),(1606,8892357587952868163744),(1607,12618036865563303231567),(1608,6774572421017909044438524787998786),(1609,73450766964290802591318220),(1610,1040428282691272873),(1611,8265118744350733107257),(1612,8892402614052329169094),(1613,71939646596776408078729384),(1614,16712081639),(1615,100953275899622719740313679),(1616,972895730300936330),(1617,1085492868750647441),(1618,1121521666105204940),(1619,130304678666410),(1620,71939646596776410427867342),(1621,1121521666105114777),(1622,2040049),(1623,224305472954378),(1624,75264561580636860640370904),(1625,12013723786),(1626,1441220604195176480),(1627,1441220604195110944),(1628,118208171499662),(1629,103915862720668),(1630,23878351188915558050611217),(1631,842273746773524627),(1632,134706416558269),(1633,9445854489604351516841),(1634,75263602025646816876478609),(1635,103915862761628),(1636,1612380482799722566),(1637,761931),(1638,842273747042099351),(1639,7600878300365559554063),(1640,133605830877331),(1641,1445708812606111776),(1642,125358352974024),(1643,133603280773303),(1644,8966135548799832473746),(1645,118208238706835),(1646,1035946125620854931),(1647,133605831139506),(1648,8966135551548611543186),(1649,16616688737389691836617105506075492358),(1650,1089973926376104075),(1651,1040432681274695830),(1652,1071952928380665994),(1653,1441184319573041169),(1654,131957301944492),(1655,7932816107608877383704),(1656,1040455773166624934),(1657,8523422700980582056135),(1658,130857052004522),(1659,11031603344631304355874),(1660,1445686270402904102),(1661,1067464173972209803),(1662,15168282794),(1663,131957301805245),(1664,6973085458485666381838),(1665,82214666689007969913389064),(1666,116009148244110),(1667,824246153117778006),(1668,133055269912722),(1669,963870386017198219),(1670,113643491678320666228744217),(1671,8781690611767021273263),(1672,101167352037514),(1673,8486511180284925698087),(1674,1099011912090706067),(1675,9187564047074940698790),(1676,128108541427911),(1677,77380440019383342457290953),(1678,8892357587952868196564),(1679,16107651184),(1680,13825065019),(1681,12987016787981637378080),(1682,12483428368),(1683,711647911263723535),(1684,927828394320977935),(1685,12322888959833724805134),(1686,13577312602188029493265),(1687,1026944424931434711),(1688,136904500322521),(1689,12617969311018801094687),(1690,792346308282311911044574208032),(1691,163425616233561760373644869638),(1692,1089970077414260850),(1693,837768498281513018),(1694,71939498793112749145948328),(1695,103366643802285),(1696,15973662806),(1697,810742502202261534),(1698,1117026313418776754),(1699,1085464278964977830),(1700,111063292403859),(1701,8781690634858846077094),(1702,1094505566838505638),(1703,1094505566905884838),(1704,102816753819818),(1705,1071958427885191337),(1706,1071959527396843662),(1707,127558852591782),(1708,1080977169931051089),(1709,72846562326920966499369136),(1710,1076478522535829654),(1711,8966153565948462940307),(1712,788217355763310608),(1713,968374535870103690),(1714,7932924197847889485967),(1715,7600842272124739649674),(1716,103366643540107),(1717,846779545021571211),(1718,103366643679391),(1719,7600878270131204579382),(1720,8486321976872633163830),(1721,133605092352139),(1722,8781483441785578791054),(1723,1071980969685639343),(1724,8781690636508918890702),(1725,65289927304997658451706002),(1726,102816082649234),(1727,8781492448984833343633),(1728,1026944424327389329),(1729,100949106403997718168330257),(1730,596759038582136557562831954065),(1731,132506319184045),(1732,123708951093393),(1733,8966162581944348033224),(1734,130857186222222),(1735,12987016787981905813536),(1736,1013431425616298014),(1737,13577348635934797389872),(1738,13577348635934797389871),(1739,65289410570967669760229521),(1740,26599578134329822517215302),(1741,927820696397815889),(1742,2810159),(1743,1094475876803190934),(1744,871584748658485019619367772192),(1745,133606166700233),(1746,108202698242195238399959087),(1747,1153054011731779760),(1748,1035941172315086919),(1749,851281496925184150),(1750,74962256325246109491724454),(1751,1117019159747502185),(1752,141302680739979),(1753,100616052662425),(1754,101167351873674),(1755,8265069165717538734161),(1756,1013406134097330321),(1757,589328374113175135754445242506),(1758,1116991675178483832),(1759,8781686124661678653579),(1760,1085464278965002406),(1761,1067447680156934282),(1762,9150679559526753444023),(1763,8412728729038313152669),(1764,9150675030637351862389),(1765,124806650757288),(1766,8412557571359201657000),(1767,8412526040113757872266),(1768,8929151952371149840465),(1769,123615100178952994481725446),(1770,1085463728873414798),(1771,8412557571358597644445),(1772,1116994424494424089),(1773,8412710711340798935190),(1774,12618036865013211848726),(1775,1103498469489172659),(1776,1017916331868340363),(1777,968367938397724810),(1778,968375087236792467),(1779,1040432681274720431),(1780,761939),(1781,69823878640316744065187990),(1782,13208413754460270772262),(1783,7600770183740147687454),(1784,127004197232670),(1785,71939461931154746920763562),(1786,1121521114201645228),(1787,133605092581515),(1788,6752224486891466080280),(1789,2213861516815712436238),(1790,810742502202212376),(1791,1026919682631098536),(1792,8486430115490425069607),(1793,8892357580805304287377),(1794,72846340961487379959759016),(1795,8929151935873978343439),(1796,963870386016215063),(1797,1008905284121591904),(1798,7896044219949998620695),(1799,810742502202146832),(1800,1035926881885814886),(1801,255032272593907155633241767950),(1802,9150620988537844391975),(1803,9445818460806728515729),(1804,133605965357206),(1805,133606300901577),(1806,133605092892873),(1807,1441184869261770769),(1808,12322780866295170981919),(1809,100949106358957323512569887),(1810,11437373169657520111647),(1811,1441184869798633497),(1812,1094477526070608019),(1813,589328072213815675766747512998),(1814,1441214007192444960),(1815,17248731222),(1816,8265069139324829949967),(1817,23878056036510077672480790),(1818,16242180192),(1819,2066247023032222793745),(1820,140754200338648),(1821,1080965627274182828),(1822,8302030247994227081244),(1823,1035914785915191329),(1824,1099011913835569335),(1825,972895731106341011),(1826,118761685672083),(1827,7895918079570966880271),(1828,14362820694),(1829,8781587041621250285707),(1830,134156727500947),(1831,1013406134097387665),(1832,96218006151313),(1833,7896053243092709064734),(1834,133605830910099),(1835,91284893901607603404111910),(1836,16242098262),(1837,102816284008587),(1838,1695837),(1839,97020909219052508233990176),(1840,1441254696504655904),(1841,1071953480082636939),(1842,1157549360860749963),(1843,9482468723785796296843),(1844,8781582520977380950155),(1845,12323339334091253866510),(1846,117570471193471488694116358),(1847,9445854496203099398328),(1848,1085498365973209258),(1849,132507124736170),(1850,9445746394416597434513),(1851,16309256405),(1852,77379665184062552889598097),(1853,77379665184031766362661009),(1854,117653515804703),(1855,1657386792259280913),(1856,767594762343077854193817935894),(1857,75264598474125008059506897),(1858,1396207701826396210),(1859,77379665184062556379283601),(1860,117570471175457090184601610),(1861,8412728726838752960665),(1862,64684246675880554179780757),(1863,15237276345301798739990),(1864,1022632166377712273343293677590),(1865,9445759910164154228881),(1866,17181843631),(1867,1121528814205984849),(1868,7302553929377092452842147573727270),(1869,633900564159114440452118675613),(1870,77380439960829398596452509),(1871,122406174417886809864421391),(1872,9445818456959310094481),(1873,9445818456959310078097),(1874,7896026205551489368087),(1875,1292559484488859662),(1876,8966189603542112256166),(1877,8781677124059494170763),(1878,1071986467243679917),(1879,130855441146029),(1880,8892294512816187121750),(1881,9445854489053589069977),(1882,77380439960829399402119328),(1883,1071954029704241291),(1884,1441218405239021600),(1885,1116992773615460380),(1886,4612231005115496464416),(1887,6973711533059362496566),(1888,1441254696840265760),(1889,5276039047449000796182),(1890,9187527987483609186358),(1891,65288783467237556555505800),(1892,163425616491775641710397349894),(1893,6899906540715941797916),(1894,16644980856),(1895,12550774941),(1896,1445673074652561422),(1897,11289970354952994185234),(1898,12550758446),(1899,102815478431790),(1900,927827293534535741),(1901,108202661326189092844003375),(1902,1071959527262371886),(1903,1602473784304346536324238242103311),(1904,102816082657436),(1905,11142045110595588571147),(1906,12987052816778924843040),(1907,133050705985661),(1908,9187550532425552830630),(1909,130304812933276),(1910,10604142622),(1911,16241639454),(1912,1103503417291497651),(1913,819738704729284624),(1914,9187528012779088347305),(1915,77380144857964063808102545),(1916,77380440019383340510814353),(1917,8781438404139701903502),(1918,8781492448434943303822),(1919,34155364385307570097881113),(1920,132506319282349),(1921,10201489432),(1922,133051108532248),(1923,10551893420373096783894),(1924,86441406191725022686732313),(1925,16241590296),(1926,8781474434036165386382),(1927,98967590600819),(1928,1445717610041507888),(1929,8892357563211104788625),(1930,15369650290),(1931,2914855805465093472273),(1932,1116992772810154000),(1933,130857722790027),(1934,131951865233469),(1935,34155733486838174024327200),(1936,15033327712),(1937,36573585126071830688751648),(1938,4316911943906366947368),(1939,927773961985712143),(1940,16643981371),(1941,100616455241785),(1942,792372905794208177751364730894),(1943,9445854494553160745144),(1944,11843201539279130247199),(1945,6825511497648914481166),(1946,29319661111355401872654367),(1947,11806997156850347401248),(1948,16241541258),(1949,133057014112368),(1950,79173159100463),(1951,11843372698606636367901),(1952,8928926761944420720733),(1953,13825949774),(1954,8117490718327281189009),(1955,8117526747124300193932),(1956,959354692097482892),(1957,102264246083600),(1958,1982650),(1959,65288783476248604570755222),(1960,2213861520664204541974),(1961,62870046285209169762017416),(1962,8855509124255642525866),(1963,633900563716334017194692632755),(1964,85771571437601),(1965,6752219983841594523678),(1966,9445854495651665453209),(1967,68623707732133345900019043124610875426),(1968,13872496536165609562167),(1969,13097638680887109738530),(1970,6973711525362110013470),(1971,68916778546302146491613324),(1972,64684505060910222651138134),(1973,1117005969499996217),(1974,9150404814659709632569),(1975,65289853400915678606860424),(1976,36573585126071830688759840),(1977,55916988558237004380626976),(1978,9187311809207024689182),(1979,66497893785832964295467156),(1980,65288783422209257534333078),(1981,130857051840651),(1982,931005871798895159290219675704),(1983,7600896314764337471503),(1984,102266662387880),(1985,1982523),(1986,13624483986),(1987,1080947480969617441),(1988,86871619936289),(1989,8855473044873370263623),(1990,9150422813660022513722),(1991,1116976278793887833),(1992,708149460649480987690255376416),(1993,874041888615946276605041958944),(1994,927827291655610446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e5e40a84dd1205 0x3e464818f9111e5 0x30427cccaa91b7d 0x3e6e29085250c8a) (w 0x5f40bc806d0d95 0x1eb63d689b88d97 0x3e7647784450fd9 0x24ba7cfcf291195)) (q (w 0x110c7ca4f3b9e76 0x23ca7cac54f0aa6 0x3e8e4778fa18d26 0x3cea7d2c37102e1) (w 0x13327d1cfa30886 0x9642f54fa78786 0x373e0068dce9f53 0x132c26783dd0a31))) (q (q (w 0x3eae2618b0e8a33 0x24d4479873f1251 0x1a5444188e1125e 0x3ebe15686569f5b) (w 0x3ec610482370b31 0x1246633849115e5 0x240a4dec9bd050d 0xfe417e4fb38d26)) (q (w 0xec05d86e29f6b 0x1f4c226882c9f6f 0x1ffc26e88bc9f73 0x1fcc26e88249f77) (w 0x1fc47d7892e9f7b 0x6227d7c92f1b5e 0x38627dfcd650232 0x23c2518c4891462)))) (q (q (q (w 0x1fb27e0c7ef00be 0x1fc0c54e079c0e 0x370e13e8dc29f87 0x33ba13ec27d0849) (w 0x4346fc4425821e 0x19fe2c0867e99df 0x39ba6fcc38705b1 0x18045b84e6f8d66)) (q (w 0x273e35b89ce96e3 0x28925edc60717b5 0xc4463a4fc5835e 0x39c63048e7098eb) (w 0x2bf277cc6031df1 0x3341b44fc78362 0x36fe3048dbe9f93 0x38a26f9c60b1be5))) (q (q (w 0x183c6874e2985ca 0x9fe160827e9a1f 0x36aa7e5c00b0921 0x15e462e4dab860e) (w 0x17ce2bd85f298bb 0x39ea74ec6b51d39 0x66c5ab4e7b8376 0x38de0cd8e3696af)) (q (w 0xc122fdc1ed0bf5 0xcd432e430594c6 0x2a9e3048aa68cbb 0x3be2750c6b71d41) (w 0xeac5ac4ef98d66 0x9fe1c4827e96b3 0x299a74dc6b51d35 0xb042fd4a679b4e))))) (q (q (q (q (w 0x3ed63b98fb48bf7 0x74a7e6c0471a11 0x2afc4bd4fcf8226 0xdba55fc8ed11d6) (w 0x3f347e78fd183aa 0x3f4e0c3818515ee 0x195a139c2731bfd 0x232c3ee82ad0b4a)) (q (w 0xfba32bc8c7118a 0x2c7e643ef876a 0x37be6f7884a9f9b 0x3f5646283b91175) (w 0x21b27ebc9e31a55 0xb6c45e4fd99f8e 0x214c0c788329fb7 0x63e0c78b529fbb))) (q (q (w 0x2d4e2b485071919 0x2342646c4471a55 0x343440146e58dca 0x343647688f111d6) (w 0x3f063f78fc11919 0x25a66c9896912f5 0x25ee102860b1465 0x36b26c9c2df03a9)) (q (w 0x22fa7efc20b0c1e 0x36fa7f0c8bd09b6 0xf9c0a54fe38102 0x182c2f243e78ada) (w 0x243c26d89028bcb 0x22f470684b89fcb 0x3f9e349892e917b 0x305a7f4c6931269)))) (q (q (q (w 0xa3421a4feb876a 0x2e22146c60b0bce 0x3fb62448bb715c2 0x1c646de84db1c15) (w 0x34ee7868d3a9c17 0x3fbe49886971195 0x232a7f8c4431699 0xb7c6f24ff39fc2)) (q (w 0x3fde1238dfe9feb 0xa626f2c2e31bc9 0x398a6b9cdf71ae6 0x74c20c4e6380e6) (w 0x192c25485189ff3 0x123444982e3022e 0x3fee08b8a2e8a33 0x1e143fc834112c9))) (q (q (w 0x3ffe7e58ffd8ee2 0xe2773cfcb1dcd 0x3ffe2a285d11ffe 0x3f4e0c68fd31f11) (w 0x1cfc47f4fff9ffe 0x21ec46e88ef124a 0x2b1c41b8f3b0d26 0x1cfe01c85751f5e)) (q (w 0x83c1b481e715a5 0x44c57b83210362 0x2c64427420f85be 0x258c7c88abf0d26) (w 0x153c3c1877b0de6 0x3a4067851f0a4e 0x2b4e2ba88371e76 0x2afa800c2ab0509)))))) (q (q (q (q (q (w 0x1c4c4b189dd1a46 0xc840f990010e1e 0x20dc1b7824115a6 0x15d439f820f1e76) (w 0x17447ff803905be 0x2bdc7c4420f8a8a 0x83e7ff820f031a 0x3e8c7e989df0aa5)) (q (w 0xcac01c8f3b106e 0x15142e88f4d041e 0x6b46b0420f8aea 0x3e240c681870643) (w 0x1cfe0c68f8915ee 0x277e7e58ee713dd 0x277c55fc2df1485 0x6ac3ff420f841e))) (q (q (w 0x83e1078f4c93bf 0x28361708a0d1601 0x2c1a569cb6f1ff9 0x2b4c2d68b330bba) (w 0x1ae4358860b0072 0x2c0610785450ba2 0xe47d786950cad 0x3e545d185248caf)) (q (w 0x62c619840301d2 0x1ae432b80711f8e 0x2e8e68f8e490a8a 0x1d9c6198d211179) (w 0x149c2a787771f26 0x100c292852108e6 0x15142e88e490d72 0x17445808ba30072)))) (q (q (q (w 0x3e4c68648bd8a8a 0x26e43bd8c0b12c6 0x149c25583fd0a9e 0x192c328851f0a4a) (w 0x22f47fe82e3091e 0x83c5808e490072 0x2bda45ec5450ba2 0x2c0c45e4b018362)) (q (w 0x33ba45ec5450d72 0x1cfc5068b6f0356 0x2efc25c473f9f12 0x1fc23985271ab2) (w 0x61c292852101d2 0x174457e8403030a 0x27ba506ce490a8a 0x6345068af70d2a))) (q (q (w 0x83c39f89df1f12 0x33f446b420f917a 0x15d4201825915ca 0xb7c08b8af4917b) (w 0xe445e8ffc91af 0x13b47828f8e941b 0x283610788d7141a 0x6347c481190309)) (q (w 0x1ae45818a0d15eb 0x1fe2506c20f0a8a 0xe456984ed16de 0x1ac439f860b0a32) (w 0x83c2a286b9141a 0x14646318ffc8e7f 0xe41078f4d0a8a 0x2c0c1078af50e7e))))) (q (q (q (q (w 0x3e3a107c5450d72 0x1cfc1078f8d0d2a 0x29944fb8cbe841f 0x1cfe45e8f388a33) (w 0x1cfc28cc1090a31 0x6d4512473f841e 0x151435c8b02917b 0x44450b473f8e7e)) (q (w 0x6745b7876293ef 0x1a7c34e8b10941b 0x75c6e28db495a7 0x182c28c8af596de) (w 0x151435c873f0d62 0x2e8e7a6873f841e 0x25a435186a11621 0x25a634a8ad3118a))) (q (q (w 0x3eb45dfc0751b7d 0x4440848e4913de 0x12245654cef919a 0x1ae46198fad1c92) (w 0x233467786330a8a 0xaac319865712d2 0x1cfc1078ba30072 0x25a66d9883c8caf)) (q (w 0x25a434a8db310a5 0x1cfc32b818d033a 0x151435c8b03041e 0x392232bc73f1a3e) (w 0x195c26884db18ca 0x83e107873f1746 0x340232bc077038d 0xdbc1b4873f8482)))) (q (q (q (w 0xda416f81d292d3 0x4347ad4ba386d6 0x1c36386839498cb 0x1484239852718f9) (w 0x182421a4c7d8a4a 0x1c0a677c0750802 0x612680c3fd0c12 0x31963fc876318ca)) (q (w 0x134426d84cb1c91 0x2d8612b8b609a1b 0x27dc3fc4d618c16 0x37160dd816c93ef) (w 0xdba79cc2df06dd 0x376279dc1d503a6 0x27dc6da80d903c6 0x69c0ce881693ef))) (q (q (w 0x3d6e0ce88409bb3 0x31927c9c19d1095 0x2a540a04c658356 0x6743b14a95828a) (w 0x3e8e03e89b29f2b 0x814184813d06ad 0x3794449832901a6 0x3eb608b82e3091a)) (q (w 0x12460058b6f0921 0x3e7a731c60b1cc5 0x182435e44918922 0x103c65746bd87fa) (w 0xee46c787810d8a 0x277435e88f100ca 0x7f4399873b147e 0x25a4386839500b2))))))) (q (q (q (q (q (q (w 0x237c43f889d0556 0x1e6c05a8901124e 0xdc455f836f0482 0x12443cd8ba305be) (w 0x1e020fec20f125a 0xff44788d8f1482 0x147c292852707e2 0x1e6c0fe8fef091e)) (q (w 0x249c49689010922 0x36c461941fd841e 0x22747338b02881f 0xa7c15a82ab0fde) (w 0x363c3c1873d072a 0x2ddc1b88c670a4e 0x3fba207c40f11e2 0x235a207c40f18c6))) (q (q (w 0x38647f74491957e 0x103c3cd81170922 0x83c496891d03fa 0x2bdc7e3879a83fb) (w 0x67441887ef10a2 0x7f40c681a7035a 0x6bc6d941fd841e 0x103e1dc88ee841f)) (q (w 0x3752248c0491585 0x235c4fb46bd80e6 0x2afc12a8fd090ff 0x103e2078924913b) (w 0x235e12b86211cc9 0x75c0f181d517c9 0x27de7d689f69483 0x181415e8205052d)))) (q (q (q (w 0x29862fb8a609587 0x2e8a6eac00b1a11 0x36c4358472d8e5a 0x3eb61f083c69ccb) (w 0x149408884030ff1 0x39247fd84ed1a1a 0x51a686c4d109b6 0x39027d7c3dd07c2)) (q (w 0x2bd41b4848f01aa 0x12ac4dc4e4185c2 0x3f461718c0b0c96 0x147c63385ad1e75) (w 0x35c4084fd39e9a 0x3f3c0848f910d26 0x36ac0b4838c9f23 0xb7c1b7827101a6))) (q (q (w 0x1e0c3798f909fdf 0x3fbc08485d10a9e 0xff41b882df06de 0x14945d1887f1e76) (w 0x149c01c8f4d15e6 0x103a79dc5451fa6 0xed464c8da90d26 0x136c3b485ff096e)) (q (w 0x964544887f1cb2 0x178c2f585430b06 0x3cec239851b0942 0x3d342a28fd30a4e) (w 0x15d40fe87730bfe 0x103c5b0889c881f 0x15d40fe8f4d0bfe 0x2bd47208522881f))))) (q (q (q (q (w 0x192c2558b948ed3 0x14942018a4105c6 0x10c243fc40f0a3e 0x1a547ea4b619542) (w 0x15fc5b04b959b52 0x12dc1da8b951f32 0x149c2a787770ece 0x392420184db0a42)) (q (w 0x123c24484831482 0x269a720c5ff08e6 0x192c25d84ab1372 0x1ddc1718b950ece) (w 0x153c4fb8a411c5e 0x149c20183fd1606 0x147c2928d0d10fe 0x103c0fe87691c82))) (q (q (w 0x321c7938f7e881f 0x6b40d587d08ed3 0x6340868afd10ff 0x5d457b818518ca) (w 0x146450649a7831a 0x117c67745199f12 0x269c0ce8eee93ef 0x6746434a0d881e)) (q (w 0x103c4d38a0d0a32 0x31960ce88488a33 0x3d24057802b1c05 0x1af4028807314f2) (w 0xb8c0694a79857e 0x42406e8a0d091e 0x6340fe8a791f2a 0x15144d68f890a32)))) (q (q (q (w 0x103c4d38c651bb2 0x146608b8e18881f 0x3fda4d3c1971005 0x283614d829d0466) (w 0x1e943db86a70721 0x29e63ca894d0e7a 0x36d4194810d06ad 0x78c06c81d103aa)) (q (w 0x319608b8cdc86af 0x27d21fdc3fb0a41 0x1de24fac9a10556 0x75c678477980fe) (w 0x151e1e185471942 0x3752650c48b0a3d 0xad461d4cdd87fe 0x31d663a8ea49877))) (q (q (w 0x151e4f984010a8d 0x1f4a678c1a30fa1 0x2d7a686c1a10352 0x33c43f94b5f822a) (w 0x1fac0d4880e99e3 0x39060f08ff89c07 0x39660e880d91b59 0x390240cc73d1031)) (q (w 0x3a962018e4183ae 0x24da777c1a90021 0xd4c5314cf399e6 0x22c2793c1ef03d2) (w 0x3cee45287db1cfe 0x15a27a4c5b91951 0x94c6144f91836e 0x3e661ed84c69853)))))) (q (q (q (q (q (w 0x61a7e9c2b50fb9 0x9f42f34aa99552 0x15fc2c185e284fb 0x52418480e69fab) (w 0x3441b74fef8286 0x33c66868cf09fef 0x3fe60cd81930fa5 0x32f27ffc05d0fe1)) (q (w 0x1f7415a80ef0666 0x6340de81bf0ffe 0x3d6e7ad88e4997b 0x400e47281ad0fc1) (w 0x3f4a802c1970fe5 0x3bc4a94fd38362 0x198c5d74e279c4e 0x201c0d487e4a00f))) (q (q (w 0x6ac436487f90fe 0x17142fb8d42a013 0x402e2ff862f0c5a 0x1f32806c5c51985) (w 0x38e457847cd819a 0x6640778b1895e3 0x40160c99004a01f 0x3612808c5a51cfd)) (q (w 0x7042b64d858c0a 0x66c3f0501388d2 0x64c42250159082 0xa6a6eccdd9104e) (w 0x28040bc5017857e 0x3740858142a033 0x2104221884ca037 0x407e1558390a03b)))) (q (q (q (w 0x26fe17389bf1899 0x3e1a626ca9d072d 0x2c343e84f878886 0x40860d081a30ff2) (w 0x1fcc3c38b0d1a19 0x68440b4d0da042 0x336c68650218fea 0x401680290209a1b)) (q (w 0x20ca76cced911e5 0xccc45850218326 0x7ec3ed5023901e 0x390c6bd50258fd2) (w 0x390e359900c9af7 0x1fe2806ca9d1bf5 0x81c77450279f8e 0x317c5f64ee98c1e))) (q (q (w 0x23b445288030356 0x3bc783502991ca 0x40b64ee8d8ea057 0x2bfa817c19b1095) (w 0x129c5c44aff866a 0x34a414350318942 0x248c0fd88b0a067 0x6ac1998f1ea06b)) (q (w 0x28065008f06a06f 0x40e623481b90ad9 0x25823d4c2b50f51 0x1f5281dc05d056a) (w 0x2d6a81ec8170346 0x6744284b5b821e 0x67441d503f921a 0x195c0c550419152))))) (q (q (q (q (w 0x3fe481e4657830a 0x410e14c8038a07b 0x31d67048c751075 0x29322b8c571096d) (w 0x3abc316504580da 0x6e43f850478bee 0x412e50284bca093 0x38ca3d1c7a30edd)) (q (w 0x384c47d504d83f6 0x1f8a709c843114e 0x1740be4e479c8e 0x3cbe3598f2ea09f) (w 0x10b2828c6f3209d 0xc2c2514feb9fd6 0x5ba5d7cbaf1e5e 0xad44e5505380a2))) (q (q (w 0x13ac3a4505580ba 0xc2c1a9505789ca 0x4166687803886a7 0x183c15b824b052d) (w 0x5447688ceaa0b7 0x417603a843699d7 0x186a82fca670ad9 0x1ddc3d285510826)) (q (w 0x1b421650618892 0x41962268098a0c7 0x2d9a20ac41508dd 0x5440bd5067948e) (w 0x2f563028bd4a0d3 0x16c753cea702f9 0x11862308f06a0d7 0xcc13480150449)))) (q (q (q (w 0x25c04c817b0176 0xce179805b02fa 0xec00e821919c5 0x5ec14482870176) (w 0xbcc37986d102fa 0x1acc3008b4a844b 0x7401d86c484d3 0x5ec14482870176)) (q (w 0x1b4375896d1e0e 0x16f41a4823e9697 0x9dc134423f8412 0x16b456545bd97c6) (w 0x41b60d8818499c7 0x24ca62ec22718b9 0x8941ca46ab8d56 0x5e2112c73d072e))) (q (q (w 0x2e6075812b0172 0x3cb639e86d11e59 0x31b60ce8c6d109d 0x1dd2837c0710ee9) (w 0x1fb463681071f8e 0x6b44278811105e 0x31b60ce81ab034e 0x2f52838c1070ee9)) (q (w 0x14e44174bd580fa 0x31b448581a320e7 0x41d60c68afd0fda 0x41d4838d0710309) (w 0x1d47a95075831a 0x213c0c99072a0ef 0x41ce636890b20ea 0x159c83ac7c1169d)))))))) (q (q (q (q (q (q (q (w 0x242c48d9073031a 0x1447a3507998da 0x2c344278193105e 0x41cc83c8d81031a) (w 0x3d1e636890b1236 0x226c1b7806d1845 0x266c4b680cf1736 0x1ccc2578349045a)) (q (w 0xe443338d390716 0x52c0a1832b060e 0xdc413c809f014e 0x20bc071817102de) (w 0x3d1c838884f0326 0x157c6c0845d11de 0x3a4c35a818d20f2 0x31b4485891b20e6))) (q (q (w 0x5bc09d80b28693 0x2d3c257c0550717 0x27c6ba4c238ace 0x14c0a583071a72) (w 0x38c0b78171014e 0x20bc611855f1b02 0xe4728884f0326 0x24ac1a4829f0556)) (q (w 0x246c74986af0d6e 0x41cc636890b031a 0x308e77389328693 0x66c4278fc514fa) (w 0xd243f681a3105e 0x147c067906e8693 0x213c63d906d0a72 0x20bc0d487ed032e)))) (q (q (q (w 0x242c1a488110342 0x40e42b0434998da 0x95455d4c6d8ad2 0x110c6694d758c16) (w 0x3d1e61a842a99a7 0x3042839c3831c59 0x1a6443550798a36 0xf8c1ee8b208d33)) (q (w 0x252e156894aa0f7 0x61283ec29f1d85 0x3adc14e507f8366 0x94c18f8dcd052e) (w 0x2aec0064eb78c16 0x10aa840c2531aaa 0xd2c19250839322 0x421e10585a0a10b))) (q (q (w 0x32ec66381e50529 0x42261a28324852b 0x12f2845c15116d1 0x346dd4d9d9b3a) (w 0xecc5f18b7a801b 0xb1a22bc4571542 0x61463a4be383ce 0x6e46c0856a9b77)) (q (w 0x3c260cb8f08a11b 0x522828d0510eb9 0x2724746c14b1d1a 0x171472183510052) (w 0x1a063408b929393 0x390e077819713f9 0x23b2713c1971c4d 0xad430d508f8556))))) (q (q (q (q (w 0x92e1258efaa123 0x5fa77dc1971661 0x13c4cc509380da 0x186c179837f0432) (w 0x26841ca8289012e 0x1b4436e87a520e6 0x68c3ae8a3f0e7a 0x210c723817a809f)) (q (w 0x63473e8e529333 0xb6616c89d69ca7 0x11b475085ff20bd 0x6ac0cb88f51086) (w 0x275a750c18d1c5e 0x210a84acfc7117a 0x425e84a8e7d9cfa 0x210c58e8b0d13ad))) (q (q (w 0x42660d3819311ea 0x201484c90971049 0xe1c7294ea19d42 0x394e7248ea11d62) (w 0x67440290951085 0x2012750c8f50356 0x209484bc1a12132 0x324c47f4e539ca6)) (q (w 0x240c0fd869311f6 0x223c47c8371201a 0xaac4eb8fc9114e 0x223c02c8d0715c6) (w 0xb348368c0518da 0x393c73d8c7b161a 0x23f40c688f91c5e 0x425c4128e491ca6)))) (q (q (q (w 0x15062a08f4498db 0x20947508c6d1cf9 0x6b447a4c6da12e 0x2d4a683cc6d0fc6) (w 0x2ff2727cb590ac2 0x15a2099ce3d0266 0x275c0998bfd8a72 0x20944218a25030a)) (q (w 0x6a40d1819b100a 0x63463687e31a0e 0x6bc5fe41339c5e 0x6bc61e4c6d9c5e) (w 0x2d3c71e856b083e 0x56447c8e2f18da 0x1cf4730441f835e 0x4cc2a887830552))) (q (q (w 0x11c471844518a2 0x1f8c4eb807f008a 0x39245129095030e 0x23d44ec888f035e) (w 0xe247b4441f883e 0x23e47178e7a93b3 0x27e04f8f66987b 0xe1436087171da5)) (q (w 0x1ccc1c982ef04ce 0x258409086eb016a 0xcac074817d1676 0x21a447b814b0286) (w 0x5641ac88a70266 0x1644218e49042a 0x23f46288f1e98db 0x2cc471888f1946)))))) (q (q (q (q (q (w 0x1cc023832b0466 0x3640a4805100ea 0x38c09988f90242 0x23d40148c6d01ba) (w 0x1d22636c1bb187a 0x19dc399849d1696 0x32ac4808a19072e 0x149c47e8eb1095e)) (q (w 0x10ec2208443087a 0x1e0c3df85530a9e 0x234443488f7044a 0x23d40dd813311f2) (w 0x12be26881e7187a 0xfa40a080e30a25 0x119405945138476 0x1814046446580aa))) (q (q (w 0x385c059862f0082 0x27c0718ca2811b 0x3a44b84d078376 0x2342d185130cf2) (w 0x32ac4808a191a0e 0x6ec09988f908ca 0x1647178029187a 0x2364218c6d09a2)) (q (w 0x240a289ce2f174d 0x144c44782ab15a6 0x19dc33c85a511f6 0x149c0b845138266) (w 0x27741c9854f06e2 0x144c3df87bd0e7a 0x32ac06e89011432 0x23e4020805501b2)))) (q (q (q (w 0x30f447a81bb0266 0x23447e8c6d09a2 0x1cc716888e8a27 0x1e0c1b880d90e7a) (w 0x27c4bc817301ba 0x144c059843b128a 0x4cc47c808d11fa 0xa461e88f50376)) (q (w 0x2364218c6d09a2 0x149c06c80dd02dd 0x1e0c471854f20ee 0x2944478225095e) (w 0x23414f82bb013a 0x23dc02c8c6d09a2 0x6ec09988d110d2 0x210c0148c3d11ea))) (q (q (w 0x19dc34e8902811b 0x28641cb873712c6 0x2ac02a8cab1202 0x23e42a9854f0876) (w 0x30f447a81bb0266 0x27614f808d0052 0x1b450c845311c5 0x1e0c39e82251342)) (q (w 0x234443488f7013a 0xa40dd813311f2 0x223c14f808d1086 0x6ec1198e8d0576) (w 0x37406c409d8052 0xbec31b8880813f 0xc5c18c80350036 0x24045b5817d12ee))))) (q (q (q (q (w 0xcac1a880e90726 0x234404f814b0286 0x1cf41ac88a70266 0x25e43c1872b0de6) (w 0xe4a04fce490876 0xecc50c80e31f4a 0x27c4a283e31956 0x1544bc87830e7a)) (q (w 0x2c4054843b00a2 0x6ec09988f9013a 0x210c0148c3d11ea 0x286454d409d811a) (w 0x23e44a28cab02e2 0x1814506409f8266 0x8b40748f070072 0x1bcc04f814b0286))) (q (q (w 0x38c47187830e7a 0x10ec651845f12f2 0x23f475884650162 0x6ec09988f9013a) (w 0xa40f38c3d11ea 0x27604688431c92 0x6c01a82ef0e3d 0x1cac0be83170632)) (q (w 0x154464287830de6 0xdc413381710a4e 0x3b2204fc3970726 0x5e418b83190036) (w 0x1ccc375872302fa 0x3a4058843b013e 0x52c0a1832b0466 0x4cc468886911ee)))) (q (q (q (w 0x6ec0ac8359114e 0xa410a8c3d11ea 0x134404688431c92 0x14406c409f813a) (w 0xa40dd82330152 0x4840a440a581ba 0x23401481bb014a 0x27c06e809d09a2)) (q (w 0x27645bc4029883e 0x522046ce490052 0x251447e88e31ee6 0xac0558ca31326) (w 0x93402584170766 0x37429389d70242 0x14c0b6817301c6 0x425447a813311f2))) (q (q (w 0x223c724802913b2 0x2360dd8c3d011a 0x3840b6805105b1 0xa44ec81bb0e32) (w 0xb4a046c08d1c92 0x85c36087171f66 0xe4c18b831904ce 0xbac4f68a19072e)) (q (w 0x108c029809b0e32 0x27a4399817102da 0x1bb437580b501ba 0x23dc074817d0242) (w 0xd64453813310d2 0x276484a88430376 0x23402c8e490052 0x88c34f8384813b))))))) (q (q (q (q (q (q (w 0xe5c1c9867904ce 0x1e0c3bd873d12c6 0xcac480854f0f72 0x50417589ed09a2) (w 0x14c04d87190286 0x5c40b685270846 0xd64099886911ee 0x30f447a81bb02b2)) (q (w 0x234724802913b2 0x35a44eb409d813a 0x2764046809d01ba 0x362a014ce490052) (w 0x7ac162408d9b46 0xd4c348409d83ce 0x38bc63b409f8d12 0x26840368128814b))) (q (q (w 0x2fac2cf40e18556 0x325414e823700b2 0x25a2094c2070c1e 0xdc402c8ab70592) (w 0x6146b6818701d2 0x85e13d8b78842b 0x390a162c211052d 0x3a40c542d98556)) (q (w 0x4cc40289fd05d7 0x61a1a9c2ab00b2 0x36fc4eb4385836a 0xe143f1805f11c6) (w 0x7ec2c3835317b2 0xd4e02c888f114e 0x395c18a81db05a5 0x2684399896d0e46)))) (q (q (q (w 0x112c1dd41db8556 0x18cc5d943bb8b1e 0x1c6c0ed860907fa 0x90407c8e9f0e12) (w 0x25b439182850632 0x234443489a10e66 0x238c0fd85870266 0xeea1f1c2ab00da)) (q (w 0x9944a68a6903e2 0x38b438687330e72 0x1e240ee874b06fe 0x1840368e9f0d7e) (w 0x240a1ddc2ab00ce 0x5e4375873320e6 0x3ecc1dd814d01f2 0x20941f18331065a))) (q (q (w 0x23dc16c88050052 0xd6409988d110d2 0x210c72388a703f6 0x3e6724888f06a6) (w 0x20121a9ce2f1865 0x61c07481b713fa 0x76a1ddc1330316 0x76e2be87090e36)) (q (w 0xaac02c83bb1c8d 0x201407489fc8777 0x4cc0dc83850312 0x240450c8964870b) (w 0x7042b684d10a1e 0xb64471880508ba 0xeec1c2884300da 0x16407c88f50556))))) (q (q (q (q (w 0x229c0fd8e2f0266 0x53c74440f9911e 0x21a44218e1302f6 0xe16453813311a2) (w 0x6d45128d6b13ad 0x20941bf86c1070a 0xdc440286f10052 0xccc198832d0e26)) (q (w 0xaac4fa8289147a 0x4cc43488f71c92 0x223c45381fb0b0e 0xf64013402981f2) (w 0x113483287150452 0xab414487130db6 0x77419689f4870b 0x23dc51e82b106fe))) (q (q (w 0x25b4399813310d2 0x53c2be82ad0512 0x266405d88d110d2 0x7ec14487130de2) (w 0xab407c8e1301fe 0x161c44780290fc6 0xac642188a70266 0x113447a81bd1d39)) (q (w 0x28f450c80330876 0x31d4158882513ea 0x21a447b88431c26 0x161c47c813311a2) (w 0xa2438986f10db6 0x7ec01487e3055a 0xce07c888f114e 0x4cc69a81b70309)))) (q (q (q (w 0x1d22158c0e9111e 0x49c24d83850daa 0x1c542a8801507b2 0x113483090651626) (w 0x234447b82b111ea 0x1c4c4ee86db0266 0xab4144896d0e66 0x5644781fb0fc6)) (q (w 0x8a41ec849b04d9 0x1c5430d8551012e 0x113483090651626 0x1e9438989dd0db6) (w 0x8a6156828912da 0x16944808d310d21 0x23e471787150b46 0x8a447a82ad03f6))) (q (q (w 0x21a4468813303f6 0xd4c471422991ee 0xc6c1768229088e 0x27a401980150632) (w 0x1f8c15682890e1e 0x229c0fd80f90052 0x29447d4015911e 0xba200ac0150053)) (q (w 0x11342a8403381a2 0x3e62869012814b 0x223c45381fb0051 0x2f400c81da8053) (w 0xa1418a8319006e 0x25b4391802913ea 0xaac4d087330d26 0x223c00a832b1206)))))) (q (q (q (q (q (w 0x229c09988d110d2 0x1b0a00ace4906b2 0x38bc581402985de 0x27740524015802a) (w 0x8a61118c2083b7 0x393a136c2c91d09 0x168c4b342b1837a 0xd4e3168627053e)) (q (w 0xdfe737888d1e5d 0x14aa1c2cc0f1849 0x17fc6a043bb8daa 0xe200ac01511fa) (w 0xe1c69e43e396f2 0x2ba42b4441f8712 0x114e0be883a8897 0x119626984d90e91))) (q (q (w 0x12be45a8aad115d 0x144e39987b716a1 0x842295c4dd0aa5 0x20643c146279576) (w 0xe8c23b8c688e2f 0x28fc3b38f5f096e 0xe8e1dc85530eee 0x4c13382f91515)) (q (w 0xe5c05c812b0442 0x2ba2110c17d025a 0x31d44b0426788ce 0xf7460642f9953a) (w 0x2bea1eec435086e 0x242221bcad71c32 0x8841c94477833a 0xa7403982c68443)))) (q (q (q (w 0xe4a38fc25314ee 0x2254348474b92a6 0xffc02b80aa8fc7 0x232a40cc4170056) (w 0x20645744825866a 0xfd45a785670a72 0x8c403d82b708ba 0x7842d685248463)) (q (w 0x2e7c1df8e3b14fe 0x1ad42aa853515d2 0x28429086b7013a 0x1abc21a843100ea) (w 0x2761fe823108ba 0x39d474980f915b1 0xfd629c85208463 0x2761fe8231013a))) (q (q (w 0x3002118c1931061 0x16b6459884f0692 0x1a4c4838a451215 0x33c066890f0f86) (w 0x30ac12c8c189033 0x223615e8c9490d3 0x12ec25e849508f5 0x115e2fa8456911f)) (q (w 0x2a5a366c6cd171d 0xe5244ac9bd06be 0xd741b288a79da2 0x3a2247ac06d112a) (w 0xaac47a48f780c6 0x23f61fe8eaa91f3 0x38b24a9d0830c35 0x6ec6cb46cd8d9a))))) (q (q (q (q (w 0x11be59f846e92cf 0xe24b8c29d0071 0x6f458449779606 0xff430489469327) (w 0x275e12089e69333 0x363c4ecc2250f05 0x263a4f3c06d0556 0x20c2d6498f8666)) (q (w 0x8943ae8f4693db 0x246446e887b00da 0xcd45554a0d8692 0x5141f58ada9433) (w 0x2a8404543eb8282 0xaac4b44a459946 0xf3c1dd80169517 0x10b404c85510aa6))) (q (q (w 0x28fc36c89dd0512 0x1ccc39c873b12da 0x18ec5244017888a 0x16943c843bb8c6e) (w 0x1d4c01f83f2879f 0x2d2c710843f01c2 0x10fe199831881c3 0x1ccc51f80e120c5)) (q (w 0x29b2070c2ab072e 0x258410c826105e6 0x18ee7538a5b1396 0xd161a282d50649) (w 0x2926081904b1801 0x29b62908a990a49 0x299a54ccd2b11e5 0x66c82a4a67928a)))) (q (q (q (w 0xb842ba8de09537 0xeb42fe4aab863e 0x3eac3478ae51bbe 0x2b0c5558ee90b82) (w 0x94c18e82e103ca 0x2e32555c081008e 0x343c1bf871f04ea 0xfa47ab4aad8c1e)) (q (w 0xb843f185cb0752 0x9d438f45cb85aa 0x172c357872d14ee 0x1f5a2e5c31f063a) (w 0x351c35982b914c6 0xb845558aad0b96 0x94c18f831d05aa 0x1c7e15c87d68b97))) (q (q (w 0x1cb616a8ac31a8e 0x40ca53bc60b1aed 0x6648224aab958e 0x65c42241998772) (w 0x1192556cf89100e 0x6fc75a4abb8d8a 0x2b4e35a8561180a 0x47256bc6011a2d)) (q (w 0x2d5a08ecca51956 0x24a441587e90706 0x1f5c1268a1095b3 0x1f8c1bf85c50aea) (w 0x1acc53182d505c2 0x3f2a126cd93063a 0xdfe6c9811905c2 0x272a3f1c4c10a49))))))))) (q (q (q (q (q (q (q (q (w 0x364a508c8411db2 0x3c741ca4adb96ee 0x208c83988f295f7 0x24ba59fc8ed1613) (w 0x1f8c6ea4b518556 0x3304346811d082e 0x128c34647e394c6 0x298c1fd851f023a)) (q (w 0x364c1bf8adb0fc6 0xc7417082df05aa 0x128e251851e823b 0x1f8e7838a471c41) (w 0xb8477882d50945 0x94c2e5829c8947 0x172e3578d93063e 0x1a3c2c08ef51bad))) (q (q (w 0x14946ea853b0982 0x130602385210a7a 0x106c08881c3005d 0x14845368dd5074e) (w 0x13046638cbb03ca 0x1ad418e82e10946 0x172c0458041008e 0x4746c9836b06fe)) (q (w 0x22e2ba8b26805f 0x22a260c06d1095 0x22e7d58d570d5e 0x14411e82370151) (w 0x6346ec89ad1bae 0x17046d84a478b02 0x242256dc5811bae 0x10ac5b5cd591b6e)))) (q (q (q (w 0x34a450888750eba 0xf9420a4875958e 0x2b409a81c2882b 0xfc443a8415015e) (w 0x331c65d82790096 0x3a41b5837115b6 0x291c2e58039049a 0xdfc08e86b5005e)) (q (w 0x22c347402f9b26 0xc7c18e82e1005e 0x964251811d049a 0x9646c9402f9b26) (w 0x170465387d68117 0x10045728fa90aea 0xb5417085810116 0x22e357802f1b26))) (q (q (w 0x15d46ab83c31f95 0xc7c17084011f52 0x22c357802f1b26 0x1792045c11d005f) (w 0xb5c844411d84aa 0x20cc8348852826b 0x1a5449441c3919a 0x3a1a13cc8c5049b)) (q (w 0xe216ac6b51c72 0x3a0c2de431d856e 0x111c216437f83da 0xf4e1e98c5c882b) (w 0xc3c4168e6f1061 0x37fc1558307070e 0xdc40f982090e1a 0x2a146ff430f8482))))) (q (q (q (q (w 0x3dc25d44a3845a 0x32fa418c4dd0b97 0x130c1e448758412 0x24e452d88448793) (w 0x22c19344c39212 0x28463e189069273 0x3f22523c73d1c3d 0x210256dcf3904e2)) (q (w 0x372c51349a7934e 0xb8458382710946 0xca41928307045a 0x2dd2138ccd705c2) (w 0xca6599867d1316 0x9c41948e2903ad 0x1774599432996de 0x128e1388f39019e))) (q (q (w 0x128c5838b6f03a5 0x1a02194c3290d62 0x1b454545dd8b92 0x1a0667c89a08cfb) (w 0xc8a513c06d0449 0x6d40c243239272 0x180c5b04939821e 0x2d8639983929667)) (q (w 0x1b8a139c58304e5 0x4c0ad885d1172 0x4b4095835f006a 0x1b841c9817d0172) (w 0x12e43b7873d0de6 0x4e0788197165a 0x28f2095d05d1495 0x56e01c8ff9158a)))) (q (q (q (w 0x353a525c19d121d 0x180c64c4ac58c0e 0x2dd63088c1c965b 0x346a3bcc6090ef1) (w 0xb0c11f4b9f8d66 0x9261248bd4847f 0x39ca5d9c1b120a5 0x6fc2a04bd58bfe)) (q (w 0x17ee35985fa8a83 0xac25f5c5ff208d 0x70404e42b18d6e 0x263e0cb898e813b) (w 0x299a10bc2170239 0x5d43654a679b4e 0x30660c68d0c8d97 0x402a60ec3a92061))) (q (q (w 0x64c6754c218d66 0x8a62bc8228987b 0x177247ec60911f9 0x6ec4e445dd8b7e) (w 0x11be1d4846e9393 0x279a434c00b10d1 0x13fc21b49e7833a 0x5e02f8016886f)) (q (w 0x39d21c7c38f0cb9 0x62430686af0792 0x1e421981b9086a 0x1abc661418988ba) (w 0xd2c193859d1f56 0x170410485990c1a 0x95430582988793 0x103e336840e8867)))))) (q (q (q (q (q (w 0x27222cec19b2075 0x45c671465d8d66 0x31a603e90809393 0x5a237c3ad08dd) (w 0xaa44534017834a 0x3c9433b41a580b6 0xfc449f48a78972 0x3266036803898db)) (q (w 0x1ee2653c2a920d5 0x13840094cc389b6 0x335e833817c8027 0x8a2671c3351075) (w 0x33e619d8ceb8542 0x3772683cf711089 0x6c4404d0d8206 0x38945e6837b006a))) (q (q (w 0x1cac1c98c01170a 0x389200dc73d0de6 0xcdc3dc437b8506 0x212c6f78a569a2f) (w 0x295e4218851109a 0x1f8a68dcfff10a5 0x11c66a4d358772 0x25345ca85889a7b)) (q (w 0x353e26e8b649a83 0x39a24efc9df117d 0x3e4c4834d598c22 0x5c67bb81709ad3) (w 0x35ae3ff83411195 0x193a6bbcefd0071 0x2e826cbc48d05ca 0x2c0434ba18456)))) (q (q (q (w 0x375617688809b4f 0x336223bc4771099 0x338c4284ddd816a 0x209641288a099c7) (w 0x378645883351259 0x1cbe425872f10a1 0x36da254c4a90cd5 0x76a335c42b16ce)) (q (w 0xe5443e873b0d42 0x38c442241db856a 0x213403688ec9b6f 0x207c1c188cc9c27) (w 0xaf438f4a5394a6 0x385e1728e4c8e3f 0xff422a89f11549 0x9cc2f54aa59642))) (q (q (w 0x3d545bb42738bc6 0x387e304840104b2 0x23b20b0c1610635 0x40c4254e319f16) (w 0x3dc5e04e3d915e 0x174e2e986b09783 0x25da277c4ef116d 0x3bdc7c04e4780be)) (q (w 0xea435985fb08d6 0x150a2fdc5ff0b86 0x303c4a284a71112 0x2e542b8488995d2) (w 0x182c01c457184f2 0x153c7c3854c9c9b 0x22bc07b880c9c9f 0x376a729cc8f0972))))) (q (q (q (q (w 0x68c3f24e618912 0x191a734cf59104e 0x5246dd4647a0f2 0x6c463a4dbb81d2) (w 0x58c2a8814716d6 0x3a41928dbb031a 0x149c2398645097a 0x205434a8fba82c7)) (q (w 0x2c942a78b6b0376 0x36ee724818d0aa2 0x39ce40a86950ffd 0x26fa73ec1ab1649) (w 0x39f4739814b0192 0x34547528f9a937f 0x58c3258dbb137e 0x35043c987770eda))) (q (q (w 0x150c323856f0b12 0x1a3435786b50f86 0xea41d38cad0a4e 0x9e41f683e90b46) (w 0xf7c1f28b21172a 0x16fc7a68e1b1c92 0x22c449f88a482c7 0xc42928d1107e2)) (q (w 0x11cc0f987890afa 0x16340f880bf01ea 0x12ec25b89411286 0x1d9c4a68d411062) (w 0x137473e8777147e 0x168c65685270c66 0xf945908b9504f2 0x16fc70d8e4907be)))) (q (q (q (w 0x377205fce731e9a 0x18cc25e888f08e6 0x185c5de40f59e9a 0x3d63a2874701ea) (w 0x40e40618b85190d 0x111c3af87dd111e 0x1bcc3ad8c9110d6 0x16243ca87930c2e)) (q (w 0x22ec07a878903e2 0x3d3431988c1118e 0x191e25e84ef0796 0x63c2239049190d) (w 0x185c379875b1922 0x7c42c487950f26 0x23cc41980f50f12 0x191c34a891f125e))) (q (q (w 0x18cc37284bb09ae 0x3dc0c683cb1e9a 0x193a0c7ce4909de 0xc5c60882c90a36) (w 0x1b2401c832f0c16 0x7c40fc81fb0f16 0x16242c6856f0aee 0x1dac39589891286)) (q (w 0x13bc07b818f0ede 0x39246568f4d0c66 0x190c292418f8a72 0x7cc68885dd0806) (w 0x168c3b589890b1a 0xf945908b9504f2 0x16fc70d8e4907be 0xcbe7a6867b1606))))))) (q (q (q (q (q (q (w 0x16340f98af31a21 0x349226bc4bd08e6 0x2b1c2eecafb1a5a 0x2cfc3658c870372) (w 0x253439e86f30f4a 0x168c19784d70f2a 0xf7c5908b9504f2 0x6342df8e1b1c92)) (q (w 0xe41f283e90ada 0x135e7a6867b1606 0x1cf43d285dd167d 0x7cc2c68795129a) (w 0x321c0dc8ac7064e 0xe426b80e901e2 0x15b40c6818f1606 0x39cc05f886f0a72))) (q (q (w 0x9e41f485a3195a 0xf7c1f28b21172a 0x19ec2df8e1b1c92 0x58c3318f8104ba) (w 0x1f7205fc5c91e9a 0x2aac0bd841506ca 0x1bcc3ad8b3f15f6 0x1e543c9873d0da2)) (q (w 0x63e6948c87158e 0x12f425d849509e1 0x1d440a380e9065e 0x7c4668878901ce) (w 0x6340c785890ade 0x14e42b680f9036e 0x32b4319866d0a8a 0xfa42d183cb0752)))) (q (q (q (w 0x2c845ca827907da 0x386c72483df07ca 0x2fc09186630b7e 0x58c33d8b030072) (w 0x27642a840e79e9a 0x51e5b589ad158e 0x9bc0f084030bd1 0x6ec02980b304ee)) (q (w 0x15bc2bb8cd1028e 0xeac4a089430b12 0x152c6958f5a828f 0x524074817d0976) (w 0x1d6c3b689dd1b76 0x51c3ca87930de6 0x3e047248c870ed2 0x39c2a1820f10de))) (q (q (w 0x32b42938b030072 0xfa42d183a9074e 0x2e5413c85c907da 0x39241ef83e51642) (w 0x3d3433185bf1c36 0x39e05f81630cf6 0x100c0a3ca750979 0x3a43c981e10eda)) (q (w 0x52c0a4858d018e 0x150c01c81af03f6 0xea41d389cd1606 0xbb446086c2818f) (w 0x12f40e583650186 0x1db4145817f0636 0x87c36886f30e56 0x16344ab87950f26))))) (q (q (q (q (w 0x40c0fd87690f22 0x185c1d240c3990e 0x1a5448f892f11e6 0x1d843b2871d05a6) (w 0xc6c17680c5111e 0x12543ca872b1c4a 0x1e4c3b684bd0976 0xb2c18b40c58206)) (q (w 0x23cc07a81dd065a 0x12542778695125e 0x21ba0bfc4bd0976 0x32443ee844301f2) (w 0x231c45d8bc31cfe 0x12541e5817f119a 0x23020bfc4bd0976 0x5fa0c7c91f0d2a))) (q (q (w 0x1e94395875b03f2 0x35043ca8793018a 0x3d43c481f10b12 0x220c49788f3018b) (w 0xf2c0c78f4d0c66 0x12f425d849504f2 0x3d62778103172a 0x217446380c51175)) (q (w 0x12ec24a80f50d2a 0x3d3431984bd0dca 0x2e5413c83cb031e 0x31672484ef0206) (w 0x336432780cd1d8d 0x16242b782730a36 0x182c062876b1312 0x31c64380c30072)))) (q (q (q (w 0x97405f80e709de 0x58c331867b1f02 0x9e45908e49172a 0xf7c1f685c91c36) (w 0x168c1f485bf07ca 0x2fe6568f4d0c66 0x15bc2b9858904f1 0x3160d58e728187)) (q (w 0x2e5472484ff126d 0x31e7a683b512d6 0x3902073c6270539 0x1fc407acfc515fa) (w 0x3140ce81ad190e 0x28fc3bb8551031a 0x1abc4978443085a 0x3d43ee416390de))) (q (q (w 0x277c0ce81ad190e 0x28fc3bb8551031a 0x1a544638443085a 0x3d643786af02c6) (w 0x6340ce8187190d 0xe54351861a82c7 0x30442b7858f0506 0x2534534893f07e2)) (q (w 0x1ddc3be873d147e 0x110c0b18d8f0f06 0x16429388cd118e 0x24fc1f887c682ff) (w 0x58c6c78777147e 0x149c0bf8695125e 0x287c592427780b2 0x3ebc73980c51062)))))) (q (q (q (q (q (w 0x39043278cb30192 0x304c72484030a36 0x9e44b58cf30ae6 0x21bc2a180f504ee) (w 0x1a4434786af0d6a 0xe9c65685271e9a 0x2fc06383ab0752 0x110c68f42779e86)) (q (w 0x21bc7248bc10507 0x144428584ff1ce6 0x31c656852704ee 0x10ba13bcf43017e) (w 0x14940c583f100b2 0x3a40788473190e 0x28fc3b384bb096e 0x393c7398e490eee))) (q (q (w 0xb2e268851109fe 0x15bc3208bd30b1d 0x253449f83f11822 0x58c2a88777147e) (w 0x5fc34a892f0886 0x16465685271e9a 0x33442018db482c7 0x58c13c85731826)) (q (w 0x1a4434786af01ea 0x3d3443785430596 0xea41d38cad0a4e 0x13bc7a180bf018e) (w 0x1ad434840f584ee 0x18fc5eb416395c6 0x3d483d8c150d1e 0xe9c1d580bf02c6)))) (q (q (q (w 0x29b205fccad1e9a 0xff4608857f181e 0x2b3c5bd40f58c12 0x30442b980f50836) (w 0x32b47a6860907fa 0x2d441bb40f5817e 0x110c305803902ff 0x9de34a88331a3e)) (q (w 0x2dc35d82f50d81 0x5e4031806902be 0x63c64381c302a2 0x1a54419888311c2) (w 0x57e5ec8e40816f 0xccc2778c0b1b69 0x57e03b815f1ce6 0x1ba47318393016e))) (q (q (w 0x1e0c3f8873d0de6 0xa7c15a82b3055e 0x294c1bb80391b1e 0x20cc13b817f034e) (w 0x3d3434a8921181e 0x347c22180bf0a4e 0x3d47a1886f195a 0x1f74731815e816f)) (q (w 0x41cc0ed829f0072 0x347c7a686af072a 0xa8c30d415f919a 0x41cc01c417f8be2) (w 0x2334221815f1606 0x363c3c1873d103e 0x207c4668b3d1a3e 0x347c6c787830e7a))))) (q (q (q (q (w 0x1a40be415f94a6 0x53c0a68e890afa 0x321447b817a8387 0xcb40ee86c10386) (w 0x63c4f389768387 0x3d0c43788b910ba 0x2e545a64277990e 0x26547248fbb1c1a)) (q (w 0x13bc6878e411bca 0xe43ee8e630386 0x76c14f82b3055e 0x294c1ca89e70726) (w 0x57c64382770d5e 0x363c3c1873d0de6 0x347c221818f1e9a 0x22e442e8f4310de))) (q (q (w 0x207c0d3881f119a 0x3d405b88c3181e 0x2fc656852710de 0x23cc21d87d8816f) (w 0x1cec4ee8d8f0aa2 0x376c0d38a530726 0x12ac59c864b0f9a 0x149c7a685430906)) (q (w 0x303c4198cad1a3e 0x2ba405b832b10de 0x2b3c3ec40f59242 0x1c5c6c7415f989e) (w 0x57c7a181a70656 0x3d41fc84210836 0x2ba4419886f016e 0x347c2938f4d181e)))) (q (q (q (w 0x3d634a8921195a 0x1e320afc13114f5 0xdc413a8dfb00b2 0xaac0fd815f02da) (w 0xac0298e510072 0x321c3f8888509de 0x6b41a8834d069e 0x347c0c680c5033a)) (q (w 0x321a0e1c86f0656 0x9de02c807702f6 0x13bc075834d1ce5 0x18c0348e890afa) (w 0x321a075c17b190a 0x1fc413b80eb0402 0xad415981dd0d82 0xe41af837306ea))) (q (q (w 0x63c78f8393072e 0xcac34a888311c2 0x1e0c379873d0886 0x1a5468f81c31b1e) (w 0xc5427740eb90de 0x1d7466882c90e56 0x7cc49f81d10c9e 0x2b141f884030a36)) (q (w 0x16fc2b98c13018e 0x21bc2a180eb04f2 0x32b468f85271e9a 0x2fc19583a9074e) (w 0x31da075cf4301ea 0x77607581d18d6a 0xe472384471615 0x40e458187f1127a)))))))) (q (q (q (q (q (q (w 0x64416a87f08403 0x321c8458191831a 0x347c6ed8e490402 0xea41d38921195a) (w 0x1ad47a180bf0656 0x14e441980f50a16 0x77413c869501d6 0x176c35842018a36)) (q (w 0x3d3410087cd0c9e 0x3ac07a86b5017e 0x3a3c5b042018a36 0x3e4739427786b6) (w 0x302413b87f101de 0x1ad41d486950322 0x3c5a13bc3630a16 0x2c0c3f880390346))) (q (q (w 0xd6c13b8c872072 0x347c1f8820106c2 0x3d0c05f832b195a 0x20cc07a850b0d6a) (w 0x80634a80eb0a72 0x111c5858acf1c91 0x1fc401c82ad1c8e 0x347c7a690391606)) (q (w 0x1ad47a18695195a 0x9e407a80eb0a16 0x3922100c20103ba 0x9de1da8b95126e) (w 0x3e47398a531c4d 0x5440c88bcb0fe2 0x32b468f8201190e 0x20cc35a8f430752)))) (q (q (q (w 0x77413b86950a72 0x3d3407a80eb0a16 0x1fc472384148323 0x321c3999039147e) (w 0xe40d088f91e6e 0x13bc1a68b031ce6 0x20cc0ee82770322 0x3ac29c86b50a16)) (q (w 0x32b468f8f4d1e86 0x3d405f832b0d2a 0x64635a8c3281d7 0x112455d41dd81d6) (w 0x153c0a981550202 0x27740bd817d0aa2 0x54e399873b0dd6 0xe415a807b0fe1))) (q (q (w 0x63c0a989a1072e 0xcac34a888311c2 0x27ba0a9ce4900b2 0x321c03f8bd7091e) (w 0x21bc2a181c302a6 0x304c3a1827903ba 0xff4304907b128e 0xe9c1d480bf01d6)) (q (w 0x149c7a6869501ea 0x3902075ccad1a3e 0x182403f8bd7091e 0x392427f827681eb) (w 0x1ddc51f8d2b085a 0x3d47a184431b1e 0x161c68f8f4d00b2 0xe5c7e9818682a7))))) (q (q (q (q (w 0x5566c787830e7a 0x5560aa89991175 0x1ddc06383f10ea9 0x9e46c785bf1826) (w 0x55407a81531e86 0x149c7a6853d181e 0x3ac4618cad1a3e 0x54e05b832b10de)) (q (w 0x23347a18b7f1b1d 0x347c7a680f502ab 0x10ec5bf855081eb 0x3ac466852705a2) (w 0x55405b832b10de 0x149c0a9881f01ea 0x21bc0758cad1a3e 0x1e3207ac0b70656))) (q (q (w 0x41c13a885f00e2 0x57c029814302da 0xd3c3ee8f810056 0x3140d6851106a2) (w 0x6340d3881f181e 0x21bc07588c301ea 0x25fc5924053816e 0x335a07ace491c1a)) (q (w 0x12243a18f43163e 0x376c07484ff1e9a 0x149c7a680f50912 0x321c0ce8cad1a3e) (w 0x303c29e886f00a6 0x3d673980eb1186 0x1a405a86e31909 0x217c074844300c6)))) (q (q (q (w 0x1d0c6318ddb1e86 0x149c7a684ff0912 0x22e442e8cad1a3e 0x21bc0298c87033a) (w 0x230c607853d02b2 0xd4110406381d6 0x1cf437986e11662 0x38347dd8b250f06)) (q (w 0x39cc07a80631c92 0xcac45c885d031e 0x14c4378c87033a 0x3d60758527016e) (w 0xdf415980c10d85 0x1cac1c98397062e 0x10ec16840c18e7a 0x54e6c785511176))) (q (q (w 0x1e0c37980c102f1 0x18c724810302a6 0x63c7a6863300b2 0x67419588cd10ba) (w 0x347c029886f190e 0x13bc0758527195a 0xd447c0825d069a 0x18e05b80f5069e)) (q (w 0x5f472480e91cc1 0x1ec3ee40c19802 0x2940a980391176 0x1ccc3bb89a11b1e) (w 0x13bc03180c10dd6 0x3d3429e80f5069a 0x230c6568d1f0a4e 0x14c643819d0656)))))) (q (q (q (q (q (w 0x18e075886f016e 0x233407ac7331679 0x14c643819d0656 0x18c40f886f016e) (w 0xfe4567415581d6 0x57e60080c11c92 0x3864277834d1c19 0x5f4074815f02db)) (q (w 0x321c0ce88c31e9a 0x3ac43780b700a6 0x54a0aac1550dd6 0x207c0aa805916fe) (w 0x14c643819d00c6 0x149c43780b70656 0x3ac4668cad1a3e 0x26643b4897680a7))) (q (q (w 0x5b2031c6b500b2 0x3d340be80c101d2 0x14dc05f8063190e 0x3ac02988c315d2) (w 0x34b42d180c680c7 0x3d205bcf43082a 0x207c46680630dd6 0x2ba405f832b0a72)) (q (w 0x18e07588c300a6 0xf94063804f0829 0x1ad442e818f0ada 0x111c01c82ad103e) (w 0x29a405b40c19e86 0x63c59e804f0e72 0xab440f88cd10ba 0x3d0c2238b030072)))) (q (q (q (w 0x391c35a90390fba 0x40e43ee8c331e86 0x14e46568d1f00c6 0xcac29b8ae30d6a) (w 0x230c0298ae9017e 0x68c3ee406381d6 0x207c031818d05aa 0x14e429b853515c6)) (q (w 0x14e07588c300a6 0x170c2fd86630d11 0x7b47c040639e9a 0x366a05bc1ef03d2) (w 0x2c142b840bf9e96 0xfe4029852081d7 0x2f6a07ac0b71956 0x2ed435a8c4f0ba6))) (q (q (w 0x15241d98515089e 0x54e1fe860920f6 0x4fe3318ba9027d 0x26242778edb12ed) (w 0x323c345876b1bea 0x15cc2b882790b46 0x2edc239813f0ade 0xe9c1d685150d6a)) (q (w 0x54c7a1866309a2 0x2dc07a84b103d6 0x1b543cf41559e9a 0xedc2228025043a) (w 0x3146918553025a 0x7e40ff868b0656 0x1ddc061858f0b46 0x1dac3b386e11312))))) (q (q (q (q (w 0x19b407b88310ede 0x198c73984d1031e 0x324c5ca82791e86 0x21bc07a84b102a6) (w 0x15bc05b815515c6 0x3aa012cf4d027e 0x13bc5dd8df508e6 0x134409f856f004a)) (q (w 0x54c0aa8c930cc6 0x2dc7a680f503d6 0x367c27740258962 0x110c5a680e901ee) (w 0x1acc3438d1f018a 0x2b8c5ca886f004a 0x54c7a181551926 0x39cc26880b71e9a))) (q (q (w 0x323a012c4b101ea 0x9e2075c781186e 0x28fc3b380eb011a 0x3d347a18d230eee) (w 0x1a0c25884d100a6 0x21bc06286b31a3e 0x1452046c0f50d6a 0x1ad4046907b0a92)) (q (w 0x38b2046c4b101ea 0x2dc69840eb94a6 0x4b473b8514825b 0x3d3402980f50962) (w 0x17fc1418b64825b 0x23426886b1018a 0x31c285886f1e86 0x3d4258815307d2)))) (w 0xfc40968f4d016e 0xaac0530a3a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(6,71939498793112199188775054),(7,1026919682631073939),(8,80274013634576),(9,56219515116004345651650585),(10,14362787926),(11,53337301812014360908795231627752177681),(13,71946777681974904163101240706308759581),(16,141299459285046),(17,1720413),(18,1121515616710598743),(20,2312442301262406305528384630046738),(22,109412682432649),(23,9482747953010544369815),(25,1089987120515678387),(28,1425454),(38,703177750375228977241928114187),(39,55663714483390752961172293204201054222),(41,16711917754),(49,77380440019371245480394897),(55,13097638680886774136866),(66,133606166216734),(69,1121499123834839191),(70,1157562007996022871),(78,8412728721339046895761),(79,77380439978838847558844568),(82,12987016787981905428497),(91,1876154),(92,708186330525489717430808944659),(95,7600896307070373601296),(96,22747128358835208077455458616312491926199134724110),(97,13208963256292542840902),(98,102264782725153),(99,9187523497084094726215),(106,136355885326525),(107,544988887400284185),(108,11342594186),(109,9445854485753913147545),(112,2292107900897482913690633613082655),(115,8781686107067345354894),(117,11806753962474294599712),(122,136903761805465),(124,1153045213155106961),(142,129757540212911),(148,100953829121806994521063503),(149,71938761044959085263569035),(150,1121515617650163799),(153,14362001441),(154,1094475326912929942),(159,1153058410113810613),(163,1540342129074159638),(169,75264598415570515382624408),(170,1121515618321252439),(171,34457485285851971472023562),(173,594263812886168470652300025870),(176,26297162157928486757777430),(177,9187523509180333392056),(184,8117405160929678827668),(191,13577366650331427364909),(196,1013423729169129617),(199,1523813),(200,16711950543),(202,36573216146123571549315086),(204,255044967790932804961032200217),(210,2213820975621899239441),(232,16711999713),(233,11476811914),(234,12013682826),(235,15234908298),(237,37783101264010968415076369),(239,1085492869623087313),(240,11611029642),(241,12147900554),(248,23757471843),(254,1117024664419754081),(257,10847144912192706764806),(262,100067236446375),(263,100615985537177),(264,126456052383911),(265,12987052816778589241376),(266,463037937591833655237822242848),(267,124257364730029),(269,932325396946477086),(272,29233222134314316329596796922178171858345584148490),(274,8782530966338077492384473463119886),(276,277330306866150144393750085666),(280,1116978477548183583),(287,8892371075658583056529),(290,1342104577746755594),(292,1085463729074856075),(293,1071952930192629902),(294,15435874363),(296,9445818460806795878576),(301,837765199746654346),(307,1085492869623161041),(308,1121528813870252208),(310,1396214301983711287),(311,1026919682966642856),(312,133603213631638),(313,1071980969685581992),(316,15436562534),(318,1080994766010007693),(319,1085470326144606353),(321,1080966171660525647),(326,8707800065326412341423),(330,57128460397874610758189198),(339,13577348635934796931113),(344,1085492869622636697),(354,71939572589096243238879400),(358,113810125070481),(360,13960339598),(361,11289920815357093109778),(364,4169211884478937686041),(365,9150422813659485626426),(366,9150548930945954291766),(371,837769598330101906),(372,1089971177462849682),(373,10671472663),(376,4316799350066922192914),(379,931043344219167655751412547668),(380,5030567475054383056063028598661134),(382,131957369094346),(385,116560246309013),(386,633900564675690833456655655079),(391,2576046439355723532878618916085833449544613916),(398,97318390079534),(400,6457076578413041164321),(401,1121499123901980838),(404,16308986039),(417,2434136757675242939008448914014232),(418,842273747780182166),(420,16241279009),(425,5192893617573557248911475242106912),(427,1116993323573330058),(445,767594758653188541517805117455),(447,9187573055923462873261),(450,125358218739869),(453,4462667441651053942844626660630668),(455,34712057819312087065533747433496526225899220492322),(460,1441220608355901472),(465,155185875094005305429377127046687840534551),(475,3579060206902842753046),(477,4464630027627306311705),(484,1121523315976364201),(487,299615645461810701747874029590),(489,297137347494756763937762803746),(494,71939498977782876071387278),(497,12617998382),(499,5192853996841289467356010081583248),(501,564567458592767445992035500180),(503,8560262142083443261511),(505,181424519471114),(506,15101149341),(509,14765629579),(519,126456119107681),(522,12322933991431280402446),(524,1080994767620636842),(526,9150269687976908496983),(527,589328374445270574476238848157),(530,968361341193633816),(537,102816149790862),(539,75264450841616826060316822),(540,1071982069532934286),(543,1396146123604959254),(549,9445759910163886178464),(553,86444911428887246354432014),(554,1026944424327389391),(555,75264524628592571142758605),(560,279803768576604364068803043350),(562,123314123386405015691821122),(567,77380107865386279293796509),(568,1080981022584717456),(571,1080987066475348001),(573,1522279351851835410),(576,995413729444282515),(579,1008923974476701785),(584,1071971074416402571),(593,1094506113641406611),(596,136355885293748),(598,121508719665298),(599,931005871429744064899861381174),(602,100948589850123809736286222),(608,8486213898727913283599),(609,326708294157513406181957256344753058005006),(627,14315123789751940145186),(628,12987052816778052313120),(631,12483739702),(640,1026940026482163865),(649,8356986654851164548142758256443417),(651,77380403053824404779958424),(652,1094500068206502035),(657,16309256339),(660,123315045737123898500644930),(661,12986944724889504055321),(663,36572035410396463296200718),(665,307039356319737415769300418588),(672,1013422626637512849),(675,1040450275608494287),(676,14564368591),(688,1026944424931295389),(689,77379665184062556111175837),(698,16242229475),(702,14942159955973048975366),(715,8781690634857772138670),(718,4169319975817327067153),(725,2454431560583041301546289728946210),(726,86447125146319662665621518),(727,14905419600110645796898),(728,1441220603456782365),(729,13282160193960348811304),(730,13282196222757367775272),(731,13282196226605859799080),(734,1121528813870252205),(741,12617969311017995788313),(742,1117020816129196200),(743,1117024664621220008),(744,1117015867252736089),(754,129757540114602),(761,37480722217142522764345388),(764,716156463526002742),(765,9187564026730955309201),(766,131957301805228),(778,15101190349),(779,13245271208861257801798),(784,141302412222634),(796,93696068076206599713513494),(797,16616526445924910112481884721429725194),(811,8264929562378313597078),(814,616566985314505793359047762065),(815,972895730301067417),(818,7896134288640320413774),(819,136355885498548),(820,134706416484532),(821,827011653689239581708784320526),(830,56523849616824346274431007),(831,16309362903),(832,34154220687175000105730080),(844,307043587818360484003345612858),(851,7627097172625338603273428251639856),(852,1020159311048953521966351319072),(853,1089933789302071357),(861,14351864145614343323654),(862,1085463728873414795),(863,14499438098204019736582),(864,14315123789751604543522),(866,15089733908562725388294),(867,14499591230488700059682),(868,15089887040847405711394),(870,34156139337725794039750688),(871,1932097572630560800),(872,3547439),(875,1089995918286594247),(876,3481873),(877,3514641),(878,3547409),(879,3449113),(880,3547417),(881,163425615864559321056148537350),(882,188030850195478),(883,3416349),(885,3383583),(888,3514655),(889,3547423),(890,14647165183078376472610),(891,932341341543014539),(892,103916399665322),(893,224308694499386),(894,3187043),(895,96218006151307),(896,3186983),(897,8781668103664690380938),(898,3186987),(901,3350827),(902,2213825487468602114080),(904,3481903),(906,34155991687194967395319822),(907,1589803107813163037),(908,963869287847886934),(911,8892357563211104788655),(912,3252585),(913,3383607),(914,170978085109792),(917,3547447),(918,596756014607177867081553363110),(919,931005871429635980159749652510),(920,9799024707),(926,3547457),(927,6973639401789924311054),(928,1071967774539358378),(931,14942313105852063088706),(932,15052993570294320398402),(933,2213861508018545573910),(934,3187019),(940,24181431311140196295327758),(941,3514703),(943,3187027),(945,86871217618974),(947,3383639),(948,927843788423290895),(950,3514711),(952,126453636218982),(953,16175087821),(954,133050705985650),(956,114363102126219),(959,309521583996816496009782427728),(960,100949475365906288218857546),(962,131951194357872),(963,85771705991196),(967,2941263),(968,31435871654542306642878486),(973,136349240868984),(977,1544765462204956694),(980,4169432578454072852497),(981,122408203798455938494070850),(982,136355885211833),(985,133051376967708),(986,1085485721589465289),(988,36574286124867380446691360),(989,27112915043),(992,1843405),(994,12618009843415447429145),(997,3416445),(998,102266997989527),(999,9445854496201219965081),(1003,1026919683100868776),(1009,23879015370789649801011222),(1020,83572682735640),(1036,1157548259671171168),(1037,8296213655892576140887563882962958),(1042,1116994974383554617),(1051,16107978959),(1052,8929233021562488823895),(1066,16309108883),(1067,133603213525139),(1069,6715335506192099262518),(1071,102264380407866),(1073,102816418250908),(1075,113259496685646),(1076,133053457809547),(1077,14315123807345938333762),(1078,123155101335648),(1079,15033909344),(1080,954875284611547274),(1082,8523238035800787697811),(1084,532377691032703401500782886926),(1086,4169450593402606714912),(1087,123155504037921),(1088,282270278373146871828672757766),(1090,98967590600828),(1092,633898146676441621714582577352),(1094,1085494515534741673),(1095,103375628089502813068115986),(1097,1094493471136735379),(1098,17833426938439130822205454),(1099,1121529913046376658),(1100,824246703410585742),(1102,102816619552906),(1103,1117024664621359281),(1107,511841506800300719987525046715560516452374),(1118,87421443268753),(1131,141302412206219),(1146,2914851302415557459999),(1148,4169319977467668332575),(1150,125359493865611),(1179,133605160050886),(1180,118208171548817),(1181,1639378441399271468),(1183,12322934001327489499206),(1186,125359158403281),(1188,74962367014717751138255046),(1189,11142342353119804121105),(1190,3383655),(1191,2941249),(1192,2629919),(1193,34156139261164601313984526),(1194,2548015),(1195,31435871654537908059422734),(1196,14765670607),(1197,783720354011021455),(1198,3579064711051085217824),(1199,2941215),(1200,2066251526631850164238),(1201,3449209),(1202,36574175471422334782791712),(1203,65289410557456870878118033),(1204,6899883950692477698062),(1205,133606233923782),(1206,3383599),(1207,3088671),(1208,1071950180943773742),(1209,26599578134303431016497166),(1210,299615645461932311582263738393),(1211,2097198),(1212,1585320401054597151),(1213,842273747444818089),(1214,29319698112917294823981070),(1216,36573843430029008950460454),(1217,36574286196931022469922886),(1218,2535581007851665260734022372622370),(1219,1026941675883888849),(1220,3481959),(1221,116009685147786),(1222,133605428486346),(1223,247724369865023502),(1224,3023183),(1225,9445746396615218012313),(1226,1094475876802961555),(1227,111526358554691710335696904),(1229,102816082608270),(1230,11142297321521979711530),(1231,71635164107590728847581198),(1232,1441214006924009504),(1233,14206428078128464511811598),(1234,770202401591640094),(1235,927828394858102817),(1236,108205613165563492789141574),(1237,14765645963),(1238,123155906691105),(1239,133603213598858),(1240,1013397337400287374),(1241,118209782210702),(1242,1396182408629731366),(1243,563003285641232413),(1244,136355885252793),(1245,36574286196933771651383344),(1246,14508844018487257410519054),(1248,111610899841052),(1249,8523422700980246069390),(1250,1153046864033218717),(1251,77682634576291403742503087),(1252,8486470661088258408595),(1253,2213825479221526577166),(1255,1085491219751624864),(1256,1013428124329910414),(1257,118208238706841),(1258,12550840490),(1259,51684530623402246461054990),(1261,819754099772031030),(1262,3514721),(1263,1008908581313396769),(1264,1445708812874547232),(1265,3481935),(1266,1085491219751575712),(1267,2292159902540341516345996864667679),(1268,3449143),(1269,1292586425543950368),(1270,5801368372192018433410412634103822),(1271,9799024764),(1272,1026944424931369167),(1273,1040449725382910154),(1274,4169216388078565064718),(1275,132505043869835),(1276,4464634531777025081376),(1277,2629943),(1278,2029358041783033077782),(1279,2810167),(1280,195611453197918226425913270294),(1281,3449175),(1282,2810143),(1283,26599578080260235488083990),(1284,3088727),(1285,10588822942266880737311),(1286,599229474140420837865683279903),(1287,1292563332980850710),(1288,141302681043040),(1289,100065357152310),(1290,2810191),(1291,100615381467274),(1292,4464359791308229099552),(1293,1040432131183337622),(1294,9150593984536427307062),(1295,2892119),(1296,1117015865104793657),(1297,113810192195723),(1298,87971601784979),(1299,8782530970267750493429418411950111),(1300,16309330098),(1301,1589797059895279630),(1302,194067829227552),(1303,118761685434515),(1304,16309215382),(1305,1071959527463968934),(1306,96217938968715),(1307,129755929600175),(1308,113811198828694),(1309,133606502359210),(1310,2213825487468333629454),(1311,3383631),(1312,136355750494346),(1313,12550815919),(1314,72846193301957050977468559),(1315,1950091627154636817),(1316,26297162157928485549760526),(1317,123153624080415),(1318,26599578080260235488075790),(1319,1040456872678277270),(1320,1040432130981970062),(1321,12483526717),(1322,1589832798117167152),(1323,7261716728910819203424703360581662),(1324,8781492448984833335435),(1325,14508844000472858901004302),(1326,8892375592454766067885),(1327,118211795427475),(1328,9445849990953465929901),(1329,140754200338616),(1330,842274297670213779),(1331,9445818464106203259056),(1332,3481969),(1333,1914091971019407408),(1334,123158994174108),(1335,130855441244333),(1336,131957301846188),(1337,1441182670238515217),(1338,1654867),(1339,124258371461295),(1340,108505704541429080116363312),(1341,87421711753366),(1342,118208171581593),(1343,136351858475181),(1344,1026938926702100680),(1345,103366643761203),(1346,12550873269),(1347,16624574905800796888285198),(1348,125357883195549),(1349,6899883986426605600782),(1350,1693488165703065656),(1351,13872496542762679066649),(1352,1116979576859156510),(1353,1612380482732572742),(1354,55616786528941771532173456),(1355,2213825487468602064910),(1356,100952906554882888905129998),(1357,4169319978016350322705),(1358,136351656902713),(1359,6715330995445109481526),(1360,1085492868750647503),(1361,13208332681418425950255),(1362,1094500068877787334),(1363,13893157006),(1364,1071980966866837643),(1366,123155906756641),(1367,1508768004556062768),(1368,14430060691),(1369,116009215451283),(1370,34154183771167204275593238),(1371,2213861520664204410902),(1372,1071960626908471438),(1374,9445818464106941382705),(1375,102816619552915),(1376,1085491220020134095),(1377,1085468127255675049),(1378,133606233923750),(1379,131951059410991),(1380,100062068129825),(1381,1035946125889749142),(1382,1013428127551529110),(1383,16309215434),(1384,1013428127752528022),(1385,9187505493130878361745),(1386,3449191),(1387,1121528813870399654),(1388,69518990660566599514447894),(1389,842273747243294867),(1390,77380144857964063808233641),(1391,1080963428250878096),(1392,1026944424662982860),(1393,1121521666642092236),(1394,133056746307754),(1395,1121529364297220297),(1396,125359426871496),(1397,13872496542762007986201),(1398,833265998702682264),(1399,1153058408300879929),(1400,77380440032895240448442568),(1401,1720459),(1402,1117026310801514642),(1403,100616052662419),(1404,151046518514938761147261861910),(1405,11806997156854105505824),(1406,87971601719435),(1407,127248408177052279909048358),(1408,824246153520504977),(1409,2097327),(1411,133603213631658),(1412,96721666330352371823403040),(1413,255041945181199821217651351566),(1414,123705729622155),(1415,119311374598343),(1416,3579082729847909646368),(1417,12987016787981636993041),(1418,34156139337732942140399648),(1419,133605160050838),(1420,279803768724178316658479456278),(1421,16309305557),(1422,123705729687699),(1424,13960339654),(1425,15101214877),(1426,12986944727638752886809),(1427,1080994767620759722),(1428,118211594494102),(1429,6715263390866586460175),(1430,1085481323207401670),(1431,1720525),(1432,10551929440923711389721),(1433,8892357580805170086086),(1434,133056142303399),(1435,1071983718934585510),(1436,134156727935186),(1437,16926990841650492131688462),(1438,1441220603993653277),(1440,124808194384050),(1441,133604757168306),(1442,26296202859679909463449614),(1443,34155733486843123370377230),(1444,62871485144761566481203340),(1445,8377647825138995449960361045000223),(1446,29319698144468883111936022),(1447,1026944424662892697),(1448,131949717233711),(1449,77380144812924220048933017),(1450,1040449725517127830),(1451,270241818246037521),(1452,1085491218744606873),(1453,968361341327909006),(1454,1099011914909311159),(1455,1094493471136538771),(1457,1589814654229102662),(1459,12322934001327489499150),(1460,26296202859679909463449626),(1461,1080987069696835665),(1462,13577312604388730871887),(1463,133603213631627),(1464,1085494518957400233),(1465,122408351372412926619615298),(1466,932356186829086859),(1467,12617998475),(1468,12617998511),(1470,127004197142558),(1472,111611168940171),(1473,563003285641297949),(1474,10551929453568162258970),(1475,114363102503110),(1476,8486475169637500305608),(1477,8781690624962771632329),(1478,103366643802263),(1479,13577312604388260962351),(1480,136355885252797),(1481,8486331036855090659496),(1482,1035941176475836487),(1483,12214755382),(1484,1974497),(1485,1089975025887764626),(1486,13208413754460270772294),(1487,9187564047075276095689),(1488,100617193595030),(1489,103366643867786),(1490,77380440005868694613459113),(1491,17181761711),(1493,8855364996965891448886),(1494,1121530463808979160),(1495,9187568552323835429075),(1496,130872971697813208642609166),(1497,8117283551094550700171),(1498,8781686124661746294989),(1499,15101214925),(1500,9445818464106940342321),(1501,1121529911972389045),(1503,1035945575932108939),(1505,13577366650333038239821),(1506,1117026313418997970),(1507,133606166700245),(1508,29319845686895725909377038),(1510,11437373169657520209951),(1511,129757540376778),(1512,73752592536779443454320793),(1514,16174915754),(1515,1720527),(1516,87421443268750),(1517,133606166577322),(1518,77379665184062006355394720),(1519,1040450275608510671),(1520,16712081646),(1521,1080963428250910864),(1522,1117026313418735794),(1523,4464634531777024884761),(1524,10551893412126692425745),(1525,1153054009718292653),(1526,11806425144171730042905),(1527,23879015370781403396653070),(1528,17181843687),(1529,1540347081171591238),(1530,8296213655892576140887563882840074),(1531,15089999657227509891106),(1532,132506319446221),(1533,9187573055923462873301),(1534,1153045214161797277),(1535,66498742218955219549749388),(1536,10551929453568162258958),(1537,1153045213624901777),(1538,1153045213423575185),(1539,134156727894231),(1542,1026942225639629000),(1543,125359158263965),(1544,1080994767621038282),(1546,131956563632332),(1547,118761685827607),(1548,8302003194510827520033),(1549,1157548812849635475),(1550,1035949424760234190),(1551,2434166482744992868098160277864488),(1552,75264524538501884481355806),(1553,133055269453938),(1554,1802447),(1555,1013428126947156118),(1556,69520872422160890921599115),(1557,12550815883),(1558,127243907144476693860114454),(1559,534850550051423518200377278608),(1560,87971601694743),(1561,2097359),(1562,1802315),(1564,616566986126441793166385987784),(1565,4169432579003828666385),(1566,2176931990524217401358),(1567,1589819052812550214),(1568,931039717331005828323848421448),(1569,1117015867454570701),(1570,1441205211099496473),(1571,1094507216106086601),(1572,2908499),(1573,9150679562278284198098),(1574,11807033199947459985440),(1576,1654877),(1577,103375628089503363965288518),(1578,465561775529117575319551556915063255744546),(1579,1585320400517685280),(1580,8855509136350404755643),(1581,16309256407),(1582,297137347494716231541116469282),(1583,1445708812874612768),(1584,3579082729847909711904),(1585,16309215371),(1586,1035946125621125267),(1587,1802379),(1588,71939498824640145560690827),(1589,1504313881341321230),(1590,12323339334091253866566),(1591,1802323),(1592,1089973926376063122),(1593,1441220608087490592),(1594,963870386419859479),(1595,2097383),(1596,1071983720075436198),(1597,123705729720462),(1598,7452921503326864146454),(1599,2097393),(1600,29319698112943136232964110),(1601,9445746396615620690065),(1603,12483543070),(1604,7748434238013615292563),(1605,1802445),(1606,100949475365900790123339790),(1607,12618036865563303231567),(1608,6774572421017909044438524787998786),(1609,73450766964290802591318220),(1610,1040428282691272873),(1611,8265118744350733107257),(1612,95662813470735),(1613,71939646596776408078729384),(1614,16712081639),(1615,100953275899622719740313679),(1616,14765711507),(1617,1085492868750647441),(1618,1121521666105204940),(1619,1734183111707314012177),(1620,71939646596776410427867342),(1621,1121521666105114777),(1622,2040049),(1623,224305472954378),(1624,75264561580636860640370904),(1625,12013723786),(1626,1441220604195176480),(1627,1441220604195110944),(1628,118208171499662),(1629,103915862720668),(1630,4564002723181297032928555589623839),(1631,842273746773524627),(1632,134706416558269),(1633,36574286124867380379582496),(1634,75263602025646816876478609),(1635,103915862761628),(1636,1612380482799722566),(1637,761931),(1638,842273747042099351),(1639,7600878300365559554063),(1640,133605830877331),(1641,11843318655411645177888),(1642,125358352974024),(1643,279803768244540444497489870862),(1644,8966135548799832473746),(1645,118208238706835),(1646,133055269953675),(1647,133605831139506),(1648,8966135551548611543186),(1649,1116992773749678110),(1650,1089973926376104075),(1651,1040432681274695830),(1652,1071952928380665994),(1653,277330306866150144393750110242),(1654,131957301944492),(1655,114363102011531),(1656,85772108693537),(1658,130857052004522),(1659,11031603344631304355874),(1660,2454448892348718271444759934787618),(1661,1067464173972209803),(1662,15168282794),(1663,131957301805245),(1664,1017927327722881162),(1665,82214666689007969913389064),(1666,116009148244110),(1667,4543650976843788991229304192106526),(1668,133055269912722),(1669,963870386017198219),(1670,103366957998188231465033759),(1671,1040432681274704047),(1673,8486511180284925698087),(1675,299616551934913580619228512281),(1676,128108541427911),(1677,711647914283884559),(1678,8892357587952868196564),(1679,16107651184),(1680,13825065019),(1681,12987016787981637378080),(1682,12483428368),(1683,711647911263723535),(1684,927828394320977935),(1685,12322888959833724805134),(1686,13577312602188029493265),(1687,1026944424931434711),(1689,12617969311018801094687),(1690,255041945144283810672975011862),(1691,163425616233561760373644869638),(1692,1089970077414260850),(1693,4827674054678709585822030983446586),(1694,1026935627428520075),(1695,103366643802285),(1697,810742502202261534),(1698,1117026313418776754),(1699,1085464278964977830),(1700,111063292403859),(1701,8781690634858846077094),(1702,1094505566838505638),(1703,240186664709775268365698596889),(1704,102816753819818),(1705,1071958427885191337),(1706,1071959527396843662),(1707,127558852591782),(1708,932341891634380939),(1709,72846562326920966499369136),(1710,1076478522535829654),(1711,8966153565948462940307),(1712,15168037003),(1713,968374535870103690),(1714,7932924197847889485967),(1715,7600842272124739649674),(1716,1035951070201561121),(1717,1116994972370288697),(1718,103366643679391),(1719,7600878270131204579382),(1720,8486321976872633163830),(1721,8966189594743468843147),(1722,102816082632846),(1723,8781492447333552603182),(1724,8781690636508918890702),(1725,65289927304997659861041304),(1726,102816082649234),(1727,8781492448984833343633),(1728,1026944424327389329),(1729,100949106403997718168330257),(1730,72846340947976033335107729),(1731,132506319184045),(1732,123708951093393),(1733,8966162581944348033224),(1734,130857186222222),(1735,12987016787981905813536),(1736,1013431425616298014),(1737,102816619585674),(1738,13577348635934797389871),(1739,1094498968694907027),(1740,26599578134329822517215302),(1741,927820696397815889),(1742,1364638521352568854),(1744,871584748658485019619367772192),(1745,133606166700233),(1746,108202698242195238399959087),(1747,927828394523099279),(1748,1035941172315086919),(1749,103916131229846),(1750,74962256325246109491724454),(1751,1117019159747502185),(1752,141302680739979),(1753,100616052662425),(1754,101167351873674),(1755,8265069173412978876431),(1756,1013406134097330321),(1758,1116991675178483832),(1759,1035945575932084363),(1760,1085464278965002406),(1761,130302598029450),(1762,6936682920978861400204),(1763,8412728729038313152669),(1764,9150675030637351862389),(1765,124806650757288),(1766,8412557571359201657000),(1767,1026919682631073959),(1768,8929151952371149840465),(1769,123615100178952994481725446),(1770,282270278373169389826809610246),(1771,8412557571358597644445),(1772,123155906789409),(1773,8412710711340798935190),(1775,1103498469489172659),(1776,1117024661197946937),(1777,968367938397724810),(1779,1040432681274720431),(1780,761939),(1781,69823878640316744065187990),(1782,13208413754460270772262),(1783,8486430102296889712670),(1784,127004197232670),(1785,8375664084311025746090),(1787,133605092581515),(1788,102816485187731),(1790,810742502202212376),(1791,1026919682631098536),(1792,8486430115490425069607),(1793,1080947483117223969),(1794,72846340961487379959759016),(1795,8929151952371149299727),(1796,963870386016215063),(1797,74961665921321318558793817),(1798,7896044219949998620695),(1799,810742502202146832),(1800,1035926881885814886),(1801,8855364983772758269967),(1802,9150620988537844391975),(1803,134156727574675),(1804,133605965357206),(1805,133606300901577),(1806,133605092892873),(1807,1080977723714134155),(1808,12322780866295170981919),(1809,100949106358957323512569887),(1810,11437373169657520111647),(1812,133603213631635),(1813,589328072213815675766747512998),(1814,1441214007192444960),(1815,17248731222),(1816,8855473096552094556231),(1817,23878056036510077672480790),(1818,16242180192),(1819,252227419736555537),(1820,140754200338648),(1821,1080965627274182828),(1822,8486322015906839584791),(1823,1035914785915191329),(1824,131957368438922),(1825,247724370334834713),(1826,118761685672083),(1827,140742790094863),(1828,14362820694),(1829,8781587041621250285707),(1830,1957934),(1833,846820506821127387566534443087),(1834,133605830910099),(1835,91284893901607603404111910),(1836,74962256325246109491544202),(1837,102816284008587),(1838,1695837),(1839,97020909219052508233990176),(1842,130857320276107),(1843,9482468723785796296843),(1844,123155772473377),(1845,12323339334091253866510),(1846,117570471193471488694116358),(1847,1121530463808970936),(1848,132505044361386),(1849,12483493912),(1850,9445746394416597434513),(1851,16309256405),(1852,77379665184062552889598097),(1853,9445759910159926370449),(1855,1657386792259280913),(1856,767594762343077854193817935894),(1861,8412728726838752960665),(1864,1022632166377712273343293677590),(1865,9445759910164154228881),(1866,17181843631),(1867,1121528814205984849),(1868,7302553929377092452842147573727270),(1869,75264044999739703767072925),(1870,9187505493131415257245),(1873,9445818456959310078097),(1875,14508844018487257410486286),(1876,8966189603542112256166),(1878,1071986467243679917),(1879,130855441146029),(1881,9445854489053589069977),(1883,564557181948514960797456326795),(1884,1441218405239021600),(1885,1116992773615460380),(1886,4612231005115496464416),(1887,6973711533059362496566),(1888,1441254696840265760),(1889,5276039047449000796182),(1890,9187527987483609186358),(1893,6899906540715941797916),(1894,16644980856),(1895,12550774941),(1898,12550758446),(1899,102815478431790),(1900,113260167282749),(1901,108202661326189092844003375),(1902,1071959527262371886),(1903,1602473784304346536324238242103311),(1904,102816082657436),(1905,11142045110595588571147),(1906,12987052816778924843040),(1907,133055269453949),(1909,130304812933276),(1910,10604142622),(1911,657604719694585881),(1913,819738704729284624),(1916,1121528812259319953),(1917,1288077324264357913),(1919,34155364385307570097881113),(1920,132506319282349),(1921,10201489432),(1922,133051108532248),(1923,10551893420373096783894),(1924,10551929466763308425241),(1925,16241590296),(1926,8781474434036165386382),(1927,98967590600819),(1928,1445717610041507888),(1929,8892357563211104788625),(1930,15369650290),(1931,2914855805465093472273),(1932,1116992772810154000),(1933,130857722790027),(1935,34155733486838174024327200),(1936,15033327712),(1937,36573585126071830688751648),(1939,1153058409173926040),(1940,16643981371),(1941,100616455241785),(1942,130872972157180921396854798),(1943,1121528813870317752),(1944,11843201539279130247199),(1945,6825511497648914481166),(1946,29319661111355401872654367),(1947,11806997156850347401248),(1948,102816619511955),(1949,111230030769542853118722102),(1950,79173159100463),(1951,11843372698606636367901),(1952,8928926761944420720733),(1953,13825949774),(1955,1504323227190157326),(1956,616566986126441793166587379918),(1958,1982650),(1959,65288783476248604570755222),(1960,2213861520664204541974),(1961,62870046285209169762017416),(1965,1008919576832491553),(1966,9445854495651665453209),(1968,13872496536165609562167),(1969,13097638680887109738530),(1970,6973711525362110013470),(1973,1117005969499996217),(1974,9150404814659709632569),(1975,65289853400915678606860424),(1977,55916988558237004380626976),(1978,9187311809207024689182),(1980,65288783422209257534333078),(1981,130857051840651),(1982,931005871798895159290219675704),(1983,7600896314764337471503),(1984,102266662387880),(1985,1982523),(1986,13624483986),(1988,86871619936289),(1990,9150422813660022513722),(1991,1116976278793887833),(1992,9445746396616224661657),(1994,711649014735183905),(1995,963853891463290969),(1996,972895731106586825),(1997,1094506666819928243),(1998,8929151952371149709393),(1999,16644522104),(2000,13825368142),(2001,968374536943952011),(2003,1040450275608486038),(2004,1071980969685639307),(2006,126457663250569),(2008,8781690634856765464745),(2009,14362239062),(2010,15973761229),(2011,163425616196627736531044589574),(2012,8855139796093801996316),(2014,7895909108658951888924),(2015,7932924198398517723281),(2016,55500299371676765250809424672625123375),(2017,113810125013131),(2018,87421711753363),(2019,87421711687819),(2020,103366643605651),(2021,16242098315),(2022,133055269429387),(2023,824252750724522122),(2024,74962366929137810325889171),(2026,15973785802),(2027,15680196381248863199246),(2028,8264857503684092895328),(2029,9150548933144977547322),(2030,711654511353274393),(2031,74962256293718160435437736),(2032,8265105217604838694970),(2033,1035945575932354699),(2034,1008923972597653593),(2035,16107069552),(2036,16643981427),(2037,100953275899579284265820174),(2038,73450730070807053285834952),(2039,534854175943384603354314457224),(2040,279803768576640410460558196758),(2041,9150593984536695742522),(2042,968376736571383955),(2043,116011027480723),(2045,118761685704851),(2046,4868347803239040392862500670267424),(2048,1360149213027319846),(2049,1008919575892967457),(2050,86871888822305),(2051,9187573055923462799541),(2052,1008886590141112345),(2055,279803768724178321057532600345),(2056,13577348635934461648913),(2058,927828394321231905),(2059,8892402596457726746766),(2060,16926990787607296603275286),(2061,65289927079803932852248712),(2062,8855364983771751915550),(2063,1441214007192518703),(2064,85770228736031),(2065,1080963976328511545),(2066,8486322008206566809616),(2067,5866771764153817374744),(2068,4868332964280395761704454691864623),(2069,86441110935733452277014553),(2070,15827815375333176762400),(2071,1035914782559182865),(2074,8855473083357954695207),(2075,34155733486838173957218329),(2076,9445746394416194773137),(2078,86871888756769),(2079,1117015863494377505),(2080,1008906382692761633),(2081,1071953479747092526),(2086,255039526407083772286255489046),(2087,10551893412126692392977),(2088,12359674331350228451345),(2089,8117288054694178070667),(2091,123314123386405014953541657),(2092,1040432681274703918),(2093,1040427732801208465),(2095,633898146676410092668027535520),(2096,15200626076826045120544),(2097,12322785372643577421855),(2102,87421711728785),(2103,8928940284290255675506),(2104,8928944795037245456498),(2105,11806479219253095694365),(2106,125359426838681),(2109,14564319433),(2110,6530791449827391823894),(2111,123705729720470),(2114,1121496924475957398),(2115,8781690634857772146863),(2118,77379665184064755402530961),(2119,1080977165501472815),(2120,1657386792527724561),(2121,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0468f85fb017d 0x323c3b589e31b32 0x278c6c18c351e86 0x5542398c8f0ed6) (w 0x21bc7a1802509a2 0x54c1f480c70a16 0x14c05b80f50962 0x3d340968da304f2)) (q (w 0xe40468b02804b 0xfe46524025804a 0x3d340128e49131a 0x353a012c0b700a6) (w 0xa0a046ce73018a 0x1594692886f00c6 0x10a4217843b1c8e 0x3d0c1f8802500a6))) (q (q (w 0xfc4046406387fa 0x23643783fd1e86 0x39245ca85bf018d 0x2fe7a6805318b6) (w 0x347c43784430119 0x147a046c6b30d6a 0x16468140c580a6 0x347401c8ac71a4a)) (q (w 0x2c0c81c818b0aca 0x13740938c8710de 0x12dc07480f1024a 0x1d5c36e8a03097a) (w 0x316c72480630eba 0x2fc2398053004a 0x3d3406284830766 0x2341fe80b707f2)))) (q (q (q (w 0x14c62d8e491ce6 0x120c1d980bf1e86 0x2dc1fc8f4d018a 0x1acc720408d87fa) (w 0x31424784030d5e 0x168c66440c79e9a 0x3acc348832704f2 0xa22012c025069a)) (q (w 0x88c2db81fb0556 0x15f43cb80650512 0xe840f887890dfa 0x3b6c6d281fb039e) (w 0x2c0c01c8c7704f2 0x9427780fd020a 0x280c56a84bd01d2 0x18c3ae87570da2))) (q (q (w 0xf2c05f808d018e 0x31423984830766 0x392405b86330cda 0xfe47a6805318b6) (w 0x14c29083fd1e86 0x14e34a8832804b 0x1ad47c84063903e 0x10241ce8c90811b)) (q (w 0x1abc2f540bf8852 0x31e09f8272818b 0x3d64768b0b1245 0x12dc6998d6f1c79) (w 0x49e25b8def0972 0x14a2096c1af030d 0x4fe2a785530882 0x54e1ca8b4b0e65))))) (q (q (q (q (w 0x55615b82bb1a85 0x35fa0afc0d11485 0x2694305884f10ae 0x55414088530d26) (w 0x11a4569415586b2 0xc04521416d9d3a 0x15aa0aacb7902aa 0x3a4a0e1c0f915d2)) (q (w 0x11b423741dd9b22 0x2f74570845d1b02 0x22246584201980a 0x39d210ec5b90c02) (w 0x2abc69542238a1e 0x1ad435842778b4a 0x21240c988288507 0xee408187908547))) (q (q (w 0x1fa458587e0855f 0xab458542b38fb6 0x17c64642cb80be 0xb5645788b10fb6) (w 0x10542d1801f07dd 0x1b644f18e7f0132 0x7e15a844714d2 0xbd60a483090285)) (q (w 0x1f6a184c4e10a25 0x64c416432f8336 0x64c6714351909a 0x111c84843739d76) (w 0xdde155861a86eb 0x2b9a1d2ce5f072d 0x18246c643df8c66 0xfbe1d6845687d3)))) (q (q (q (w 0xf541eb89970c39 0x2940ae809687af 0x57622686db13ba 0x10263f981a7100d) (w 0x1bba216c1a1104d 0x413c222805d1fae 0x152483d83b28893 0x13dc1fb8b32889f)) (q (w 0x115e7d383c30a02 0x3532237c9af1685 0x12cc2a744958c0e 0x28fc379877702fa) (w 0xfc4293842f0eba 0x12ce23985250a3e 0x2ba226bc9af1485 0x175c3a044f181f2))) (q (q (w 0x13de60884210bfa 0x1fa210ec6b30439 0x6840d1880d09e2 0x16d2288c6b51226) (w 0xfcc30e874f0e42 0x17bc3738a69009a 0x1ce4027842b03ea 0x17c51e887d0e6a)) (q (w 0xf2c3f4838320e6 0x2ba46c0892911d6 0x10ec288853513e2 0x22bc43989131222) (w 0x13633682ab0a4e 0x17c42590390fd1 0x10dc358451380da 0x3c2478388fb01d2)))))) (q (q (q (q (q (w 0x7040dc880d1096 0x1ce4375801f0fd2 0x15b40c690730e66 0x2b8c289882b1252) (w 0xdba21bc6b51226 0x90434a80c11bbe 0xf9454b87e90d12 0x156c288804d1b02)) (q (w 0x14d414082ab086e 0x14e441589290706 0x2b8c0c888eb0a26 0x1ad44898ae90a6e) (w 0x17fc2f68b9e809b 0xe4c39a87cb0d5a 0x1a44344832b0ca2 0x99c4f285c3031a))) (q (q (w 0x2b8c1c1804d1246 0x14dc57489291056 0x1ad429389130a72 0x178c4cf85ea809b) (w 0x1fac0cd884c8183 0xcbe197883a8323 0x66c3e887e70561 0x10045ba4437832e)) (q (w 0x2f1c6d183b28a23 0x1214607851e8a27 0x39418681728a2b 0x8920b9c00b00a2) (w 0x213c3f6830d80b6 0xaa4186452991ba 0x152e24f8142861b 0x15c649483831055)))) (q (q (q (w 0x21422bbc4db096d 0x76a2c6c813032e 0x22e411241db889a 0xa1c1af81cb1182) (w 0x1bcc0bd86d11622 0x6922dac54f0f06 0x152a2dbc36506ba 0x2254428454b894a)) (q (w 0x1c4c4ee8ee51196 0x16dc42845b9850e 0x20f22e4c7ef1196 0x136c58885b506ba) (w 0x2f9a2dac5b90b92 0x2ccc27b4487890e 0x964262847d15ca 0x3f5466e852518ce))) (q (q (w 0x75a2dcc60907fa 0x74a2e4c5eb1e72 0x16e42e48525019e 0x16e619483fd0c12) (w 0x27cc0408a451c3d 0x2b942ba83e90842 0x9647d48fc308fa 0x3f5466e852518ce)) (q (w 0x15d22e9c60907fa 0x103c71a45d790ea 0xe347668b710a72 0x42142eb8fb518b2) (w 0x74c0688dab001e 0x3f5429285211746 0x16e42e985c9049e 0x16e6194860907fa))))) (q (q (q (q (w 0x1eb419245c99e9a 0x174e012848f0c96 0x74c2e482e30b72 0x176e3048cf48baf) (w 0xb8c2e945dd83ae 0x3d342dc85d70bba 0x19bc35645d38b72 0x25343e584b70186)) (q (w 0x233439987350ece 0x294c61e83951196 0x2a9429c83b500c6 0xaa40cd85b510de) (w 0x39242f68c871a4a 0x149470c85e708e6 0x1fc04080450072 0xffc012805900ea))) (q (q (w 0xfa447e86090a4e 0x17242e985b91356 0x15fc2c18bce8187 0x30e2e983ff0186) (w 0x182420084910bcd 0x12460678bd68803 0x12442dac1d30bb9 0x16dc31d45c98186)) (q (w 0x321c0cd8ca70396 0x349402c807f0552 0x3f8c5df8dbf0072 0x3f5447e85730062) (w 0x2b3c0c783fd0c12 0xff406180e90b72 0xc62dc8f4d0b92 0x18aa061c0811851)))) (q (q (q (w 0x10842dbc6310d5e 0x118c540441b8836 0x444265903d08d2 0xa8c8028dd909fa) (w 0xa8c574856688c7 0x63480284fd08c6 0x31947f744699bb2 0x11a41de83e10782)) (q (w 0x13f42b384cb0942 0x6342318111184e 0x1e1a231d0051bb2 0x265457a44698326) (w 0x1ad4802832b06e6 0x3e422543739bb2 0x16e676588328897 0x6346ec8afd1cd1))) (q (q (w 0xe45c9830f0b93 0xdbc0f381eb04a6 0x1ad4336882910c6 0xc3e2dc83690646) (w 0x3f241c68bbb0f65 0xc3c3c3898b15b6 0x20cc19185b9064a 0x1f401c430f80c6)) (q (w 0x6ac51284088b73 0x8c62f45d3831a 0x3ef406785d78726 0x35b466d818506e2) (w 0x177635a88270ba6 0x3f2406783710bad 0xaac22183a48baf 0x195c03c80391046))))))) (q (q (q (q (q (q (w 0x20b47de85d70316 0x209c2e988330d66 0x1fcc19985dd038e 0x175e35a830f103a) (w 0x110c4b480d110f1 0x1e401c88230556 0x4540c5865700b2 0xccc2ee81c70bae)) (q (w 0x2074359882d0fe6 0x1ad441385d3061e 0xda41b881da861f 0x17764d787b28baf) (w 0xc3c45e87d30bae 0x20b435a88270ba6 0x14c40f88330d66 0x149c29187b2861f))) (q (q (w 0x290c01c45d79066 0xda41b88e2d0bc7 0x1cf42ee86b3105a 0x209c2eb85510f06) (w 0xc3c35a8dd91066 0x2152029c053103e 0x110c349882f1382 0x20b435a882700a6)) (q (w 0xf8a029c8330d66 0x14c3c3430f86e2 0x9645ed8db080a7 0x20cc3498063105e) (w 0x172635a85c88baf 0x14c2eb840300a5 0x207c73387d280a7 0x32d414f82b50072)))) (q (q (q (w 0x1acc41683971e6e 0x1776029832b1066 0x208c21d8e4b1f71 0x1cec4ee8d8f0aa2) (w 0x209c35785c90bba 0x1776359882d0d6a 0x17be02982551aa1 0x17c63578a6f1a7d)) (q (w 0x1e1c2f8838d1a91 0xe322f7c5dd0bde 0xa1c120836b14de 0x154421d843500b2) (w 0x1ccc39d896d13ba 0x1abc78f89a11046 0x14c19586b5104e 0x20b42f780390556))) (q (q (w 0x174c6ec44358d66 0x1e1c35a8827086a 0xf0c6ab44358bba 0x153c0f9882b1f7a) (w 0x25b44ee9001133a 0x40dc399873b1046 0x20743f981ab17da 0x35441a3834f0482)) (q (w 0x17bc01c82ab086a 0x1acc41686b5104e 0x314403180530d0a 0x177622189c0886b) (w 0x37642e485d30f0d 0xe922e4c6b5104e 0x174e01c82ab0bba 0x218c41982e50f65))))) (q (q (q (q (w 0x2bb22eec053150a 0x62c1c6802f026e 0x124023836b030e 0x218c21a85dd0f0e) (w 0x174a017c053150a 0x11c1b5838d1aaa 0x1ad441386af0092 0xcac41986b3105a)) (q (w 0x14c2e48a85086a 0x218c16f8786826f 0x10d609b8053150a 0x2f347178e450f0d) (w 0x1a1c19587330e46 0x14c54288630592 0x207409b802f102e 0xc3c1c9402f886a))) (q (q (w 0x1acc2e4802f1e6e 0xbe03180530656 0x2b7a029c4030bad 0x17dc572413783ce) (w 0xed402c8a48861f 0x123c58d8bc4886b 0x6340c28dd88b93 0x1e1c01785c88ba7)) (q (w 0xa7c51945d780a6 0x166411d8dac8bbb 0xfb411e85ce8477 0x8bc2078210847b) (w 0xe5c1bd8c0087db 0x1abc39e86f30e56 0x3542f0836a86f7 0x18c2918e1710aa)))) (q (q (q (w 0x14c3c3802f0bae 0x14e3b78d32805f 0x3563c1873d18e5 0x1aa22e7c54f0f72) (w 0x175e3b787670e7a 0x20bc2f7c6931065 0x2a140a2402f805e 0x218a2f8c0cb10c6)) (q (w 0x34e2f880d301be 0x2ba206fccd31341 0x85c20c45f1877e 0x15ac74585688bf7) (w 0x18c603881828c4f 0x18ee2cb84c519b1 0x2e3463482530df1 0x373c6e58ad68c83))) (q (q (w 0x18b4146825a8c87 0x39c41fb85f517d6 0x1a42146c4510c06 0x191e35985c515ba) (w 0xea427a847f1711 0x195e7cc8b8889eb 0x421a318c1b10c61 0x6cc57b466f8c1e)) (q (w 0x1a0e0db8db28cf7 0x3a52342c9911a59 0x6fc10046878d6e 0x166e2ea859a8403) (w 0x17ee12a860b0bf5 0x1c4a344c07d0ee9 0xab44a589bd02ba 0x41bc0c3415d80b6)))))) (q (q (q (q (q (w 0x292346ca250d17 0x2d4a354c2ad1456 0x3402356cb5915d2 0x288c3ba46c391fa) (w 0x309447746cb944a 0x1b6e75e89328dab 0x35c36ec69f1265 0xd0427686db0f72)) (q (w 0x1bea36dc8110356 0x1a8c13586e78d92 0x22cc01888ef162a 0x2fb4716833d0672) (w 0x32b4495826b9342 0x21ec2a787830e7a 0xd640d5889b1232 0x21ec13546e9804a))) (q (q (w 0x9ae0d5889b1232 0x9ac37dccad1255 0x9ae01283590e7a 0x23bc2a38575106d) (w 0x10ec656892b1b1e 0x23fc13587830aa2 0x151437484d11072 0x1b6c49888110356)) (q (w 0x151e352893284d7 0x1b3435082650dcd 0xc8c0f985470e1a 0x21ec195833d0672) (w 0x941ac81ab1232 0xc4477889b0556 0xaac1d28932867b 0x6ac19e84431136)))) (q (q (q (w 0xcf637d803111de 0x1b6c2a3ccad1261 0x139427586988dcf 0x2e3c69183a50826) (w 0x6ac48c88dd0886 0x277436a889b0556 0x2fb439c873b14d2 0x22cc19986e71256)) (q (w 0x149c0128359067a 0x226c36d893104d6 0x2cca135c8110356 0x18241d483bf0b36) (w 0x242c35b8c32867b 0xc445943a584d6 0x1641f444eb8666 0x17b45728241050e))) (q (q (w 0x25b453483fd06ee 0x13ac53987330e72 0xaa448d83a51256 0x20443f681a91136) (w 0x1c2c7c18244874b 0x103413183f30ea6 0xa1c2158097007e 0x1ce44b68a3f0db2)) (q (w 0x226c1548a730e66 0x168c3e08162812f 0xc8c49581f30e2a 0x226c48d802518fe) (w 0xd0445989310d6a 0x381c04b832b0666 0x9ac48583a511de 0x1fb40d4889b0552))))) (q (q (q (q (w 0x31fc49540979022 0x24c435a80971ba2 0x9ac48588110682 0x30920b1c81109d6) (w 0xa240fd89250be2 0xb4459088b300b2 0x9ac485891b0062 0x25b404b843b0552)) (q (w 0x6a40b18a730e66 0x58e3f6889b1022 0x58c6e88b991255 0x25e135890b012e) (w 0x242a0b1c6b70d61 0x15aa1d2c26b1732 0x1f04570440da0be 0x38447f83b5182e))) (q (q (w 0x237443d8f091e0e 0x268439986eb1236 0xd2444d83a51256 0x386408826b1216) (w 0x2bdc45982151e99 0x1a2c1a4889b0556 0x25c070884f0372 0x9ac48583a51256)) (q (w 0x1644c7884e81c3 0xff416888b30312 0x384477845d0062 0x226c1d2892b0556) (w 0x25c408826b1216 0x1b41828a8a81c3 0x32b447783231256 0x226c018802518ee)))) (q (q (q (w 0x242c35a832b0692 0x22cc1a0893104d6 0x85640880e10666 0x213c0dc8af70d15) (w 0x38419988b3042a 0x2044135890b012e 0x11b40e081c2812f 0xaa449587ed0d6e)) (q (w 0x25c44d891b0556 0x39d404e8a6681c3 0x27635b81c11d26 0x119c21583f119a9) (w 0x2b042b288ef0876 0xc343ae805b20ea 0x237448c81b7109e 0x1ab40e087ed10f6))) (q (q (w 0x226c1a480971236 0x98c0138094842b 0x1c1c369824503b2 0x1b64013c0090d7e) (w 0x1ce400e80bb029e 0x272c54b81a5147a 0xf2c4998383072a 0xaa461e821515d2)) (q (w 0x20bc42787ed00b6 0x1ab415881b70382 0x226c48d88dd10f6 0x2561a480970246) (w 0x7405d814f004d 0x252c4e581a502b6 0x25a2013c2ab00b6 0x35b470386831736)))))))) (q (q (q (q (q (q (q (w 0x213c0db86cb163a 0x1ce44b686d9004e 0x1fb483983830e66 0x14e41e580f9105e) (w 0x246c46e887b15d2 0xaac1a480970246 0x24cc44d80951256 0x26207ccf831e9a)) (q (w 0x25b436c802707b2 0xe0c30e87330e72 0x20bc02d87af20e6 0x6f421d884f0a52) (w 0x15a42b287ed036e 0x24cc7c180f91d26 0x48c48c88dd10f6 0x246c04b90750692))) (q (q (w 0x226c04a892b0556 0x7405d8d36812b 0x272c0d28a97147a 0x16c0bf83770d46) (w 0x2646128dd08133 0x21ec3f685290f5e 0xd2444d891911ba 0x1adc4958f831266)) (q (w 0x2660ba809501c2 0x102c35181530e91 0x10ac1bb861d079a 0x289c3ae87af20c6) (w 0x3604477849300da 0x7042b3843b08ba 0x246446e887b0132 0x25c83a83491136)))) (q (q (q (w 0x1adc49589331236 0x41c204cc09501c2 0x319c04c884f036e 0x381c00f4099812e) (w 0x1a3436587ed11de 0x15742ac809720ea 0x41cc39c891b15d2 0x24cc04c8539105e)) (q (w 0x25435b892b1136 0x9c3f640e18692 0x25c09188dd10f6 0x246c57483cb1f06) (w 0x1b64399896d0706 0x14e441790730e72 0x24ac44d89330132 0x213c1a480950d6e))) (q (q (w 0x3a40a1402781c2 0x3e633e8f070606 0x23bc59086d71829 0x213c013802b01f2) (w 0x41cc39986eb01c2 0x14d429c8537105e 0x2642ac855d15d2 0x1adc4998f4d1256)) (q (w 0x246c1a49075012a 0x2832013c0971136 0x21ec22189e70a4e 0x9c485891911ba) (w 0x41ca04ac89b0556 0x15443c189330e7a 0xd24485889b0876 0x23fa04cc527004e))))) (q (q (q (q (w 0x2f5c24584731492 0x33bc02c8775076a 0x309404c82d11642 0x23bc01888b30692) (w 0x1b5c62c4095812a 0xe141d384591642 0x3d3448d860907fa 0x149c61a8b668133)) (q (w 0x1b451389e70eba 0x254417809911de 0x242c48c88dd10f6 0xaac30980270692) (w 0x59c0a540959136 0x386607816e8133 0x3740a189670136 0x6ec1c540f98376))) (q (q (w 0x54e0858456829f 0xd240adce5d1dc9 0x37aa0b3c0271216 0xcd446488b304fe) (w 0x1cf41cb8cb70656 0x26dc41781670f06 0x23fc1a4890b09b6 0x9c4fb877502a6)) (q (w 0x24c4499891b012e 0x330c7c182f082a7 0x23fc15082a5168a 0x242c44d89f302a6) (w 0x1641fe866d0692 0xcd4612852705a2 0x124405a80311166 0x24ac01389f70eea)))) (q (q (q (w 0x3e45364153812a 0x54c2ba8bf9089e 0xb441fe87750922 0x25c013891b13ee) (w 0x268a07cc0951256 0x122c0fd88ff0206 0x226c20785251166 0x249401383491216)) (q (w 0x17fc2ba85eb0482 0x3ea43ba80951256 0x3e4477806d0bfe 0x25449585751136) (w 0x285464741539e9a 0xee426d84b31c46 0x16ac2c4417f80da 0x15440f884e3087a))) (q (q (w 0x1b245b986fd027e 0xa942d784e709d2 0x289c3bb83990542 0x10bc3ae8a3f0e7a) (w 0x242c48c88dd10f6 0x226c03680270692 0x856245877483b3 0xed4217878f03b1)) (q (w 0x23fc28082150992 0x54c1f8840302fe 0xd24485891b1266 0x23bc0368097004e) (w 0x1dcc492889b01f2 0x54e04a892b0aea 0x5fe1dc84db0975 0x23fc0858f7b0ee9)))))) (q (q (q (q (q (w 0x1bb45018f4d02fe 0x15d40a980e91e0e 0xd244858097124a 0x25449585ff004e) (w 0x54e44d80f911de 0xbbc15082290ce9 0x2cec1c983970dba 0x1b404a887b066a)) (q (w 0x1bb44b181530b0e 0x1bac3bb84e90e66 0x23bc485889b1e0e 0x766013834901f2) (w 0x22cc08481111845 0x85604b80e903b2 0x20bc2c98f2b1679 0xb0413f8f010b6e))) (q (q (w 0x3d341a28d390bee 0x22cc399823f1266 0x226c78381d90dd6 0x25449580970692) (w 0x8540a980f911de 0x32fc201877481f3 0x93c2db859315ca 0x34e42fb82c11e02)) (q (w 0x25c11f8f4d068a 0xcd475e85ce83b3 0xecc12c8bd484c7 0x122c23e83c10eea) (w 0x98c26884cb099a 0x242c48d89331e9a 0x40c47f80270692 0x24ac10a81d91166)))) (q (q (q (w 0x3e60a980f9012a 0x1ddc51f8c6b1a11 0x121447f84db0aa6 0x9c1a4890b08fa) (w 0x1b448d8ca30876 0x24ac07c845f11de 0x2f220a9c89b012a 0x149428f83f10a4e)) (q (w 0x23bc036815303b3 0x226c07c843b08be 0x24ac01383491216 0x2544958547012a) (w 0x2a5c00e8fb6812b 0x1a9451e89cb034a 0xc343c185510a62 0x24cc00ec05b0552))) (q (q (w 0x246446e887b06b2 0x9c1a4890b1136 0x3d3421d80950fda 0x14cc132815c81f3) (w 0x126c35084130be6 0x2c4c052837707ae 0x54e02d82a9089a 0x21ec4998f830039)) (q (w 0x242c1a480950fda 0x237448c889b004e 0xcf45448a6c803b 0x2b942ba8591166a) (w 0x2c844ad8bd50bd6 0x747ce82d107fa 0x1ebc0a9892b0bfe 0x237443d830d0f06))))) (q (q (q (q (w 0x242c44d891b1232 0x1fb40ba80270692 0x1a3200ec0f9012a 0x744278097036a) (w 0x20bc0d78d6c812b 0xdc41bc83831192 0x3e600e884f012e 0x6bc53e8a251dcd)) (q (w 0x24cc00e884f012e 0x1e0c52387ec812f 0x20bc2988551012a 0xd24485889b012e) (w 0x3e4499843b004e 0x59c49841539266 0x29b424583ef11fe 0x1de41fe877517ae))) (q (q (w 0x15440528f9d1256 0xaa41ca873b13ba 0x226c48d80950fda 0x54c00e884f0692) (w 0x25c417853101f2 0x7649980271216 0x89c1ea8671183d 0x1e94355861a804f)) (q (w 0x25e6598a42812b 0x181480b40f9803a 0x74305864082a7 0x25ea07cc0f91236) (w 0xdc475b8d7520fa 0x246c5bc8a4318e2 0x74129800b01d2 0x3e607c884f0692)))) (q (q (q (w 0x25a0aec2bf1255 0xc6204bc01d01f2 0x3e0c46440f9866e 0xe5210ac09702cf) (w 0x13842e54227853e 0x9ae1a6832484c7 0x1ddc1ca80950aa1 0x2de47a640958e66)) (q (w 0xadc15d8d3885df 0xbfc50d42b7803a 0x3b0465a88c885e3 0xbfe19a8349003a) (w 0x103a182c20b197d 0x1644f643378416 0xcc5eb433d803a 0x82c73243778062))) (q (q (w 0x76406880330eea 0xc041bb88ef0886 0x95402c82971486 0xd247a68b790866) (w 0x1c921bcc01d0c16 0x22cc1c2c9b5066a 0x290c0f983370592 0x2de412a83711a8e)) (q (w 0x24c47a6801d0692 0xde61bc892b195a 0x747ce844302b9 0x1a84367415d884e) (w 0xe5443e89330e76 0xd2400e82bf1256 0xe2e1b88379053e 0x28da1d2c27517c5))))))) (q (q (q (q (q (q (w 0x2542f68a3f1cd6 0x34e46ba805910fa 0xd2400e8613074a 0xe2c13a8371053e) (w 0x154204ac37902ba 0x27741c389331e82 0x89c15e873b1a72 0x740ae80951256)) (q (w 0xde413a83710692 0x290c1808376812b 0x2de400e809511de 0x2cb204acf4d003a) (w 0x1adc5d3415d877e 0x2544858227803a 0x8dc1158d56857b 0x9544ea82b68603))) (q (q (w 0x4a416342b7803a 0x1ccc51f82b71ba2 0x2de41b88275072a 0xd2400e88ef04aa) (w 0xaf40b3892b053e 0x13ec44f859e8253 0xf0c4e18fa7051e 0x246c0b380970252)) (q (w 0x7430780951216 0xa5a094c2bd11fe 0x13342fd8255166a 0x15540b3c2151e9a) (w 0x183c04a890b174e 0xaf409488ff003a 0x743078166842b 0x4a615e812911fe)))) (q (q (q (w 0x85465083fb0ee9 0x242c094891b15c2 0x2baa094c8ff012a 0x1fb440883750d36) (w 0x23bc3448db9163a 0x720b3c33d0b5a 0x1640b34215974e 0x25c04a890b003a)) (q (w 0x213a0b3c8b3066a 0x7cc1638e251b72 0x10cc4cd8d751572 0x1c8c4b18a6902ce) (w 0x1ccc39b87390dd6 0x1ad449882ff066a 0x25448588b3042a 0x25c49581290c1e))) (q (q (w 0x4a67a6801d1266 0x339a0b3c2751be5 0x183c094820b1c56 0x3d342fd8255012e) (w 0x747a68b79003a 0x25e04a890b044e 0x183c31485930bc9 0x17ec7a641298d6e)) (q (w 0x58c04b8575003a 0x7430580951216 0x379c0b38366803b 0x256307820b052e) (w 0x1c7a04bc6850829 0x59e6f38d0f05ae 0x2eda10ac6071d51 0x202c5708b87097e))))) (q (q (q (q (w 0x202c40184551006 0x3fb4785422789e6 0x89c213880b09f2 0xa3e35b8c76844f) (w 0x12fc62542b7844e 0x13ec4058f051292 0xadc11384f309f2 0x181401c4227902a)) (q (w 0x347423f8656856f 0xaf635b8ac10aca 0xb1e25584a10c95 0x200a17fc3050ff1) (w 0x169402c8083012e 0x2c0c35a88131366 0x1f4415a82ff101a 0x133451a8db9076a))) (q (q (w 0x203c11387fd0232 0xa541b742ff9732 0x1f41298c7b171a 0x2d7c7854305946a) (w 0xc1419ec2270ff2 0x31c217fc2ff0622 0x11408c8305959e 0x2c0c38185008e)) (q (w 0x1d7464f4349867a 0x200c22383051e5a 0x11c0c0807f008a 0x63400582ab00b2) (w 0xdd600583048303 0x111c02f804f0855 0xdd41f883ff1006 0x203c15588090fee)))) (q (q (q (w 0x26cc12c87f31732 0x1f441a481b30302 0xbfc3fd833d161a 0x39cc5cc880f044e) (w 0x60670e8ae8809f 0x327c0c68f2d0eb9 0x1fe217fc119030a 0xcf644982e11cb6)) (q (w 0xe419e8d7b1485 0x3a41f888030fc6 0x2ba456783b5077a 0x401449b8489162e) (w 0x39cc02787f51016 0x13e7858539044e 0x13e0278c5b1e15 0x89e02e8feb209d))) (q (q (w 0xcf62b987731925 0x15321a4c4950039 0x336c3fc437596c6 0x342c31843799f8e) (w 0xe9657b90268717 0x1a4c00e846f1ce5 0xe2c3fc80cf102a 0x6340c2887f074a)) (q (w 0xde420488071f12 0x63443f8f890812 0x337c00e4379900e 0x1f6c02e88a4874b) (w 0x242416588e4877b 0x224448388a90fca 0x3dc45843cd96d6 0x11145a643d5901e)))))) (q (q (q (q (q (w 0x16c26143d78772 0x22a468987e50206 0x389410f828887b3 0x1c4437689e903ea) (w 0x17c07a421f8dde 0x3d621388b10fd6 0x102663a80ef009d 0x3672205c64f0039)) (q (w 0x171c2db441388e6 0x15bc31e840a88af 0x386c574445d88e6 0x3d607a88ec88bf) (w 0x2142165c4470595 0x119e02c808302fa 0x184455c86f91b79 0x27a414f8e8088df))) (q (q (w 0x119c42886ed1396 0x22d423780590106 0xdac01883710c22 0x79c1bb836e88cf) (w 0x11be37b879b10ae 0x2d5423381031201 0xe2442882c50462 0x36f445a8a3904ea)) (q (w 0x275416f8cb301a2 0x1844005836b06de 0x35640f0423188de 0x27541b58dbd04ea) (w 0x2402118c23108de 0x2a6c16fc103159e 0x11c38f87ef125a 0x23c414e829700e6)))) (q (q (q (w 0xdac1b8836f0462 0x24744ea8c6910a2 0x413a233cb07116a 0x23c40cd82df141e) (w 0x31a4428836f0592 0x7cc45a891d13aa 0x29643f78299008e 0x119c58382110456)) (q (w 0xdbc4d7860b0462 0x15cc76642119d9a 0x36f410b82550422 0x3b32118c25513aa) (w 0x32541038237158a 0x84612a82310422 0x72118c8570039 0x143c22542999abe))) (q (q (w 0x401c32142df8d6a 0xa8c16f44678b7a 0x6346ec903d200a 0x40142258dd885bf) (w 0x112e0c682a3207a 0xa8c0c68d810385 0x37642258507207a 0x64c01741c3a00a)) (q (w 0x1a6c6ca444b8386 0x1ce44b18a690e5e 0xe415583910e6e 0x212c643815506e6) (w 0x2144426903d010a 0x112c429838305be 0x772042c1c3005e 0x1ab20e1c6b716b2))))) (q (q (q (q (w 0x1adc80282a3031a 0x1fa2042cdd9010a 0x65c3e841dd8336 0x66c3fa42a38faa) (w 0x2a1a151c2a30352 0x7360e581cd0392 0xdce4638b9d1189 0x72225c2b91b81)) (q (w 0x122400e446f9476 0xb5e16b801c88ff 0x72244c6630039 0x192c00e44958c92) (w 0x12ce326801c8937 0x19a225fc5730039 0x26bc00e44c38c66 0x13ae322801c8993))) (q (q (w 0xba227cc63f0039 0x120c00e42e98c66 0x123e247801c8907 0x72246c48d0039) (w 0x18cc33342e185c2 0x14ce330801c8a53 0x72172c2e50039 0x2b3c00e42e385c6)) (q (w 0x15ce31985748a8f 0x722bacb1b0039 0x2dbc00e4589978a 0x166e5dd801c8b23) (w 0x722d5cc4b0039 0x311c00e45ad97f6 0x171e4b5801c8b7b 0x722e5c6331961)))) (q (q (q (w 0x215400e45cf926e 0x148e291801c8bcb 0x33922f8cce10039 0x18cc66045f38c66) (w 0x18f6649801c8c53 0x7231fcd450039 0x362c00e464197ca 0x1916603801c8c87)) (q (w 0x72324c6331b91 0x37dc00e464b96ba 0x193e33f801c8c9b 0x7232bce1d0039) (w 0x38a400e46619c32 0x199e72a801c8cc7 0x72334c63315c9 0x265400e467197b6))) (q (q (w 0x1a1659c801c8cff 0x72344c6331e99 0x3e6c00e468b9fda 0x1a663198fca8d1b) (w 0x3f32355ca310039 0x3f4400e46bf8c66 0x1b3e668801c8d97 0x72369ca410039)) (q (w 0x146400e46d59ae6 0x1b5e73b801c8a33 0x7236cc98d0039 0x18cc5d746db95fe) (w 0x1b9e583801c8dbb 0x21a2374cac50039 0xca400e46f78c66 0xdfe1bf801c8653))))))))) (q (q (q (q (q (q (q (q (w 0x31c2138c2710039 0x128c00e46fb8c66 0x1bf6514801c8947 0x3422383c8970039) (w 0x316c00e47138c66 0x1c76631801c8e2b 0x72390cd970039 0x31c00e47259c2e)) (q (w 0x876319821c818f 0x72289c5130039 0x135c00e463b8c76 0x1cbe58b801c89af) (w 0xca187c633061d 0x13d400e40338c66 0x17262e4801c89eb 0xdda177c63305dd))) (q (q (w 0x59c00e43778c66 0x85610a801c82cf 0x7215ec2bd0039 0x60400e42c7858e) (w 0xcf619e801c8303 0x7222fc45f0039 0x3d7400e446788ce 0x4d609a801c8c67)) (q (w 0x3a4a00ec0850039 0x3e3c487408589e2 0x95437d84d689e3 0x2b4424085428e6b) (w 0x12066508165165e 0xa4e1498ff71ab9 0x1ac23a0cd631425 0x8408a818b0526)))) (q (q (q (w 0x1202149c741157e 0x336c5218b7901a2 0xa4c1888735022a 0x147c0b282948527) (w 0x17cc37f807d08fe 0x94c1b5836f1f46 0x122c52742538526 0x1f412b80e68527)) (q (w 0xf4c30c40e78c16 0x6cc4e242958c36 0x2ac02885f887a7 0x65c41d44818306) (w 0x68404287fc8e6b 0x1f6c0c9883b0042 0x20740d388a90346 0x2642b34741915a))) (q (q (w 0x12048204099969e 0x22b405580550132 0x3dba04cc741031a 0x120673d8d810abe) (w 0x26424081872081 0x2663a0818d115a 0x17e48208541169d 0x5040a58741115a)) (q (w 0x2e5c2a34481831a 0x2c03880470242 0x2640c681410902 0x157e34985468903) (w 0x22dc0908a13008e 0x1d0424080dd153e 0x41d482047438132 0x2a7c3a18149115a))))) (q (q (q (q (w 0x63404c848101ba 0x328c71d40998e82 0x41b2240c0a90156 0x150482047438272) (w 0x26409e87410e86 0x8cc18389da827b 0x2d3c83690408e87 0x4e43a088ad027a)) (q (w 0x37450941398132 0x4e40c685f90286 0x159a09ec74100a2 0x14e42b347459b02) (w 0x22b43a08d810ea3 0x22b428a4753831a 0x1d4c50983a90e82 0x1d04028813d2082))) (q (q (w 0x14fc0b7413d8272 0x17e228ac741031a 0x1d0428a90411f8e 0x145604c8131027a) (w 0x371453f87430165 0x17e4820816d1b02 0x4c43a0818d115a 0x1d0e04c813d0a2a)) (q (w 0x1c4023855f0241 0x157e45b87430016 0x1bfc6e282750901 0x2ac6c090410bf2) (w 0x4c428a855f0152 0x2643a0818d115a 0x60c82040a9827a 0x4f445680ab1b02)))) (q (q (q (w 0x634054814301c6 0x2ca055c7410272 0x5b46c083550466 0x22b40558a9f2082) (w 0x38c17a813d0132 0x634054814301ba 0x38204cc7410272 0x22b48208a9f01ba)) (q (w 0x26c0158741031a 0x53c2b340a98132 0x28404d80a90ac2 0x1d040c688ad0146) (w 0xd5204dc0990056 0x4ec3a240a1860e 0x28e015856101c6 0x1540538b4f0acd))) (q (q (w 0x28c0b7802b0ac2 0x1d040c688ad0ac2 0x2eca02ac0990056 0x60c09785f9181e) (w 0x1d040c688ad2082 0x15404d80990056 0x15ac283898680ab 0x6b401088a91f22)) (q (w 0x1f6c0c688ad065e 0x14e4454409980aa 0x1543ed8741035a 0x8439a40558132) (w 0x22a202ac0550ffa 0x22b44e240999592 0x1543a0818d0137 0x2a7411040558132)))))) (q (q (q (q (q (w 0x28e0df8e788133 0x360424f89450a3d 0x15aa051c8ad0146 0x28e0df80a30a72) (w 0x1c52054c5391849 0x3865cb80ab8a72 0x38400a8c6f0329 0x20ec29c88b50ffa)) (q (w 0x28c3ed88ad07a6 0x1741e9883a81c3 0x28c3ed88ad01c2 0xf4a070c0a9114a) (w 0x3d1a097c8ad0042 0x2294097883b077a 0x89a098c75b0a72 0x39ba09cc6eb147e))) (q (q (w 0x143c2448c751e66 0xa7c115846713b6 0xdfc2cf81df1ab6 0x22bc76286010b5a) (w 0x15445683b50772 0x4ee00a86131076 0x14e468e85ad0579 0x170c04f413d89f6)) (q (w 0xac435a85630c8e 0x26c0de80e0813f 0x10bc1f883f481c3 0x31d482786ef13c6) (w 0x22941de813d0276 0x4bc41d8055115a 0x26c0de80a30fb6 0x2b8a09dcb9701c2)))) (q (q (q (w 0x180c04f84fb07de 0x22b4070813b08b6 0x10ac63a9050813f 0x148428f83f108fe) (w 0xe5c5778f3a8277 0x13ec09c87330f4a 0x4bc41d805501c2 0x2a44528447056a)) (q (w 0x28c3ed809f1162 0x2e5c02a813a81c3 0x2294223883b077a 0x1f6c04f88b10152) (w 0x26c0de812f0146 0x155c2ad801e8273 0x413c09c86ef0ac2 0x22941de80e118ea))) (q (q (w 0x6f404f88b10152 0x22b405187db0136 0x7e097883b00aa 0x1cec4a986a30729) (w 0x154290813107e2 0x20ec02e8427011e 0x22dc09782b5088e 0x14e400f86b71162)) (q (w 0x26e25f85fa80bb 0x14e402e8c251149 0x394c50484ae80bb 0x1344286863d153a) (w 0x546c083b30ace 0x11cc23f8483114a 0x148428f83f907fa 0x1743ed81bf0a72))))) (q (q (q (q (w 0x7c35b86b51162 0x2c2a00fc8ad172e 0x68c008405d8552 0x181412382c4813f) (w 0x6ac21640a383ca 0xaac78840a986f2 0x33433040e19c5a 0x284a097c5f1074a)) (q (w 0xe94172847f15e6 0x151a098c8ad025e 0x4e64568715181a 0x22dc289877f115d) (w 0x34bc45484430a4e 0x1c541d384d1114a 0x4e427f88b5115a 0x8435841399162))) (q (q (w 0x5f401a80988277 0x140407487fd02f2 0x22ac20b8661194a 0x1bcc39e88a310b2) (w 0x22a42a787830dc2 0x134402a88ad1a5e 0x4ec41d87150a4e 0x2662a381390bfe)) (q (w 0x75c074811508a5 0x1bcc09883ff0cc2 0x34bc454854f0f06 0x149c2688055115a) (w 0x151c02c80990e2a 0x1c54456894507ba 0x26604c86090132 0x13ba09cc47f17ad)))) (q (q (q (w 0x20ec3f1888709ae 0xfc420181d7022a 0xed409880550a8e 0x26439780e90b9e) (w 0x323a04cc139114a 0x1e746204131892e 0x1f4190886c827b 0x440d6886c829f)) (q (w 0x6562bf8d788307 0x372a0efc66511c9 0x10cc6ba862113aa 0x8860418c3304aa) (w 0x1ae41d484c30d1d 0xc040d98b0f078a 0x372c38f8185046e 0x290c4ea8ee11966))) (q (q (w 0x6546a58b031be6 0x183c14b807d0442 0x1be45bc422784aa 0x81c14881951b9e) (w 0x81e110860f044e 0x202a113c3871dc1 0x19246de800d090e 0xe3463d81af1aea)) (q (w 0xdc40c3818d044e 0x89e10382ef0c1e 0xad661c8f4907bd 0x266c6ba89d51b9d) (w 0x884307819504aa 0xe20cac039040e 0x1a7c791420784a6 0x16dc2368e0e8443))))))) (q (q (q (q (q (q (w 0x7a40f7829f0552 0x245c2c1858103da 0x99412242bd8556 0x3db435a8a62858b) (w 0x7b40f481ef0656 0x3c9c2878e3885cb 0x29e46d242ef8d6a 0x23a43218e110b4a)) (q (w 0xaf45cc8917182a 0xbbc08e891d0072 0x192c38c88ad05ca 0x221478780b70c8a) (w 0xebc2c283ab0afe 0x7bc0f485830b02 0xbac42442bd83da 0xee402c806d02c2))) (q (q (w 0x38441558b0b03f6 0x11cc45680390886 0x23a432187190592 0x1bf478a864b023a) (w 0x3c3c05b8c150c8a 0xebc2c283ab0afe 0x7bc0f485830b02 0x245c15e890503da)) (q (w 0x15fc1fe8bce85cb 0x358470242eb8b06 0x34443880b70c96 0x7a41d586fd1e2a) (w 0x16041d883af0b0a 0x7a40f78f0f0afe 0x7bc78742ef83da 0x12da180c1ed03d2)))) (q (q (q (w 0x247470589b513fe 0x23a465681fb0772 0x47417587190072 0x2dc32588ad0c8a) (w 0x1bf478a82c908e6 0xb941778e110602 0x7a42c185850afe 0x2de15e81ed03de)) (q (w 0x2ff208ec0e91b71 0x1fc2da41e9837e 0x3e5443641ed819e 0xaf64d6807503df) (w 0x12e4172ca090cf1 0xbbe29c89aa85d7 0x24d20ddc1bb20a5 0x33c09043019fca))) (q (q (w 0x79453843078062 0x15cc2f38b37041a 0x23f428880451a7a 0x2c8455383fd0c12) (w 0x75c2f5420d816e 0xff4599820d03a6 0x33c304847f08fa 0x2dc18384c50062)) (q (w 0xc1e35b8e40841b 0x7b4190c0b707d1 0x12f400a41ed841a 0x11cc07483b5098a) (w 0x10e021827c841b 0x19d433c86530601 0xcbe05b83b284fb 0x11521aac0b70a01))))) (q (q (q (q (w 0x2dc570437f816e 0xeae05b8a80872b 0x2d3a1d7c0b715c5 0x2dc2d543b1816e) (w 0x3e05b800e8767 0x25121dec0b70b95 0x2dc60743dd816e 0xfa605b8caa87bf)) (q (w 0x1f5a1fac0b70871 0x2dc5274417816e 0x10ce05b863c885b 0x27c221cc0b71b01) (w 0x2dc5504453816e 0x116e05b8d5a88ab 0x375a233c0b71b99 0x2dc6ed4481816e))) (q (q (w 0x122605b8e9a890f 0x39ea24bc0b71d39 0x2dc6ff449f816e 0x130e05b868a895f) (w 0x2cca27fc0b71511 0x2dc28c4501816e 0x144605b8f128a0f 0x2ba228ac0b71b09)) (q (w 0x2dc6e34519816e 0x156e05b85608aaf 0x322afc0b71945 0x2dc846400d816e) (w 0x158e05b8c688ac3 0xac220fc0b7083d 0x2dc13742b1816e 0xfae05b83ea84df)))) (q (q (q (w 0x23f2133c0b704cd 0x2dc6e7456b816e 0x160605b872c8aff 0x34722c1c0b71389) (w 0x2dc0b64585816e 0x167e05b871e82db 0x8021f7c0b707dd 0x2dc10e4201816e)) (q (w 0x144e05b8512843b 0x2722d5c0b720e9 0x2dc313409d816e 0x172e05b86ac8b5b) (w 0x113a2f8c0b70d85 0x2dc042444f816e 0x117e05b845e810b 0x6020e1c0b70385))) (q (q (w 0x2dc0b34181816e 0xcf605b833c82cf 0xf4a149c0b70525 0x2dc09743d3816e) (w 0x2de05b8d2e825f 0xe4a07cc0f701f1 0x11fc5c445f98d4a 0xf2c26880151e5e)) (q (w 0x1b245b9813f08ca 0xcac1968ce30b5e 0x20d418884270bf2 0x1ddc399883f108e) (w 0xaac42682a1054a 0x148c3b145f98a5a 0x149c2fc884113ee 0xaa43ea82ab109a)))))) (q (q (q (q (q (w 0xcbc1ef86d68bf3 0x9445da88170b86 0xe3c3598269167a 0x210c77284d310a2) (w 0xa7c41f8847106a 0xf4421d87c90e66 0x180c3bb854f0aa2 0x210409c82ab109a)) (q (w 0x1fd43198c2084a3 0x214435984d109ca 0x13965fb839284d3 0x1f24399838f0e92) (w 0x138c134438f854a 0xf44128843d071e 0x17e42a8854f0876 0xa7c41f8847106a))) (q (q (w 0x946155884d0eee 0x9a646881030dc9 0xe3e5ef81ed1f4d 0x144a1e8c6951171) (w 0x14022fcc4bf17f2 0x1a5447045498a92 0xcbc25587148c0b 0x12fc2de87730c8a)) (q (w 0xe3c1e185488957 0x1a4c47043c387fa 0x1ba413684948a93 0x3d8433b85a30ca2) (w 0x1dbc3b3872b0f6e 0x234c19a84db096e 0x2fc465686b711be 0x234425f839f0736)))) (q (q (q (w 0x1cc2136c5490956 0x11fc397810b15e6 0x237c26884ed1002 0x13b635b88d30d66) (w 0xdd428884450fbd 0x233c1b789d50b6e 0x195c2c485e10baa 0x14ec327854717ae)) (q (w 0xe6c28f852707be 0x20841e8847f073a 0x1acc27688e11706 0x222a1bac6b711a6) (w 0x7ec45c83910bba 0x163c34a869f03e6 0x1edc33b83a10736 0x1dac3b3873d1312))) (q (q (w 0x234426d84b70ede 0x238419a869306ea 0x1acc35b88df11a6 0x23641cf839b0d5e) (w 0x9b62ff86b104da 0x22e21bac0590641 0x9446f44ed8c0a 0x16f634b88b88a23)) (q (w 0x1b922eec321119d 0x18165ad81b51862 0x18861d0839b1545 0x234a313ca831369) (w 0x66c0ce87df02da 0xb7e0c6883f05be 0xa0c469893f0bb9 0x1b443ad828900b2))))) (q (q (q (q (w 0x7ec31087950f26 0x236c445839d0736 0x96439845dd84da 0x236425f8b270cce) (w 0xaac2a4826d0bba 0x177613688db1116 0x26741b882410c4d 0x1cf4368872b203e)) (q (w 0xe6c0fd8b9d0f2a 0x9b446d82ab0742 0xbec4dd463d866a 0x7d437486c10b46) (w 0x236c43088d503e6 0x8bc05841f584da 0x1f7c3748c9b0456 0x186421d80910b46))) (q (q (w 0x1c9c02c8a690c36 0xaac18886270512 0x63425f826d11b6 0x18f446c846f0bda) (w 0xa9c014461b9116 0x25b44f487a5062a 0x1c140fa861b0e1e 0x98423782450bda)) (q (w 0x1443088d50482 0x236c1558359000e 0x18f446c833504da 0x3de2002c3711116) (w 0x1ba464d8801045a 0x19dc2d184d1024a 0xb2424a86510cea 0xc4418c831501d2)))) (q (q (q (w 0x27a44b1818d097e 0x168c35388e0800f 0x1e9400381f30dd2 0x236c387896d12c6) (w 0x494400402984da 0x8341648149062e 0x19442688685092a 0x27a450186750cf2)) (q (w 0x63425f831112c6 0x24405887de824b 0x4943d3861d0876 0x8ec2d1823d046e) (w 0x1641a486e91b5a 0xa4142828703e6 0x9b446d82ab000a 0x18f446c84bf066a))) (q (q (w 0x160c6888b11be 0x8ec2d1823d0249 0x1c0f983490dd2 0xaac00283910e6e) (w 0x12fc19a826d11b6 0x222c46f863d11b2 0x186434d88e0800b 0x237c13688db0cea)) (q (w 0x40041208418800f 0x1ba464d81f303ca 0x258c53480070b46 0x1ccc39b873912da) (w 0x236425f8005072e 0x177446f83350c7a 0x9b446d82ab0622 0x2fb2002c5491116)))))))) (q (q (q (q (q (q (w 0x31ec40088210342 0x20fc46987df0c0a 0x388449f805900be 0x1b443ad876d0512) (w 0x18843ca87930e7a 0x182446c88cf03f6 0xaac1ce839b0c0e 0x1413688db1116)) (q (w 0xe6c2bb400589da 0x30c26b4007873e 0xa6002831109da 0x16f400283fd14ed) (w 0x20fa014c0290ae6 0x1413486e5023a 0x1cf400e8ec0823b 0x2e743ca847f1646))) (q (q (w 0x182c14188df066a 0x9b446d83a10736 0x49646c800504a6 0x9b409285730bf5) (w 0xc4c7604125800a 0x266c02c82df19ae 0x1d7439e883f000a 0x9b446d839d127e)) (q (w 0x163c46f81f30736 0x24fc3ab8ad5173a 0xe6c129812511a6 0x236400283a1073a) (w 0xa4467826d11b6 0x4743ef412589da 0x24fc21488d3088e 0xe741cd875b0eda)))) (q (q (q (w 0xa4467826d11b6 0x39c26b411d824a 0x1d5c5018269107e 0xe744cd8059085e) (w 0xa446780050622 0x163c0f9812509da 0xe6c1d0811d0f26 0xa6470869311b2)) (q (w 0x13b208ec48f17ad 0x1524002826d0136 0x26c09740058052 0x1b3c3984029897e) (w 0x49600288a3097e 0x2384092859107a1 0x1b9a092c0051146 0x238434a88b904aa))) (q (q (w 0x1cc20fac0051146 0x20fc0dc8afd15ee 0x233c2238e210fbe 0x1d6c3d280310c3a) (w 0x2e742d28793129a 0x23641d0839d0736 0x222c00288a30556 0x16442518730841b)) (q (w 0x237c35a80250d62 0x228c09281f5041a 0x2e6446d4125800a 0xca44514125824a) (w 0x136c28841f5800a 0xe741cd84431b32 0xc4467420d873e 0x1445181f5041a))))) (q (q (q (q (w 0x236c468812511a6 0x1cc4201827283eb 0x181c25f86cf0792 0x14451847f0b36) (w 0x8de38e8730841b 0x7d400288a318ca 0x8360fa820d084e 0x1cc432684030ce1)) (q (w 0x2e7446c84bf0d9e 0x1d5c56a820d11be 0xe841ce839b127e 0x49446980051146) (w 0x7d2106c1f511b6 0x7d610688cf0272 0x228a106c1190d55 0x8de11b80050a0e))) (q (q (w 0x32b42918c6706ad 0x9a60fa80051146 0x6ac410820f1001 0x9b600288a3034e) (w 0x9ce0038a1f1dc9 0x9b41398cad11bd 0x49446982690a4e 0x9a611b88d103ea)) (q (w 0x3ab2136ccad03e9 0x2b0c6e542838bee 0x2382141c2830bd6 0x1c13984db0bae) (w 0x1420788a2850b 0x7d4142832b02ce 0x20fc11b88d1033a 0x228c09288d304d2)))) (q (q (q (w 0x30944674005800a 0x278c002888b1c42 0x9cc00385270ed6 0x8dc468839d0736) (w 0x234c134883f033a 0x9b446f4005824a 0x17e419e4005800a 0x49602c8186800f)) (q (w 0x27ca002c5490009 0x2b020fac38f07ba 0x358444e42378a32 0x9b62af862c84d3) (w 0x9ce4018efb11c5 0x19e433b86550451 0xf0428c84f0850b 0x122c21684c70216))) (q (q (w 0x27ba153c4d11942 0x13dc34442df8d26 0x96437d43138bce 0x16ec6ab8ccd0d12) (w 0xcbc1e084cd0626 0x319c2f3847d0842 0xb7c12c840315e6 0xc4e26886070d12)) (q (w 0x146401c900f121d 0x3f9c78188531486 0x42c08a8cb30782 0x149c26388b7077a) (w 0x122c7fd82a7085a 0x23cc189800b1942 0x13443498689071e 0x13145eb83c6854f)))))) (q (q (q (q (w 0xcf624589ee8627 0x134418984c70d26 0x2c8c7ee4313854e 0xed41f8890f0fc6) (w 0x14947818853201e 0x42c08a8527098e 0x23cc16f8ca10916 0x3a418983a7182a)) (q (w 0x17ec01c8fe709a2 0x22dc15386890ae6 0x134426543138d26 0xc4e3498313067a) (w 0x214c0cb83331401 0x3a408581151e06 0x1a4c2458bd711e6 0x1a4c49481fb090e))) (q (q (w 0x328415385730ee6 0x3914521433d8916 0xc4c16f833d0072 0x1a4c45b84d10d12) (w 0x17a216fc6890dee 0x31fc67e836b19fe 0xc4e6d882590806 0xa9c2b9869313de)) (q (w 0x134416f8ffb0d12 0xb7e15286c8854f 0xd041b7808b1fd1 0x4444f78f0304b2) (w 0x1a241958ff50d26 0xcf612c81d28117 0x19a41a4c40313dd 0xdac1928cbb04f6)))) (w 0xcac7fa808b067a 0x192c6890d26 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,1085494518353674354),(4,14647012050793696149510),(6,8781460923237484789902),(7,98967590600851),(8,80274013634576),(9,56219515116004345651650585),(10,14362787926),(11,53337301812014360908795231627752177681),(13,71946777681974904163101240706308759581),(14,86871888511009),(15,123707273224246),(16,141299459285046),(17,1720413),(18,2039994),(19,277330306792439746886575341625),(20,8855477605104222593138),(22,109412682432649),(23,17248256028),(24,1695927),(25,950359589014364275),(28,1425454),(33,1080994766009770123),(38,9187514500331541938223),(39,123709487775768),(41,15938383244286520385567),(42,12214255649),(46,255041945181199821217583996942),(49,12483526684),(55,13097638680886774136866),(66,140752589103249),(69,968374535332978745),(70,9187491979584290939033),(74,69823841746828046554751146),(75,34155991682703462462791694),(76,118209714733110),(77,1080990916712718450),(78,8892402623948268970129),(79,657604719694585885),(80,1116996623853338792),(81,72846266976328511858794669),(82,12987016787981905428497),(84,123155772538913),(85,123709487816818),(91,123709890961623),(92,708186330525489717430808944659),(95,826974172819597133426425659462),(96,589327770461642793920592470030),(97,8486434621845811880075),(98,141302412427434),(99,77380440005865944223383666),(105,534846620821112814623494684819),(106,1589839395790716960),(107,544988887400284185),(108,11342594186),(109,9445854485753913147545),(111,34155733468823775514845216),(112,4169450606596746240032),(115,1035927981598695563),(117,11806753962474294599712),(122,39881505337842623694847602782835703855),(124,11437526309087280939033),(142,13892739186),(146,10738720783),(147,846820507706706249576388157522),(148,596758434082319724361425436839),(149,71938761044959085263569035),(150,87421711753358),(151,1017931725769457778),(152,103366958025213128301256783),(153,14362001441),(154,824258247879999602),(155,131953543487632),(156,14430101618),(157,130854098821174),(158,1000369195234265582234898202696),(159,8276094665860160089353458796740640),(163,1540342129074159638),(167,8264929562377642434593),(169,1085463728604979342),(170,842269348190101534),(171,34457485285851971472023562),(173,12987440139541353783328),(174,1085494517682487497),(175,116011027521683),(176,26297162157928486757777430),(177,16175186145),(179,8892371076209278574706),(182,1121520013012082833),(184,8117405160929678827668),(185,544757696257672148603311890571),(191,103367622153040725921095702),(192,1013431426623348850),(193,1008886590544625697),(196,1013423729169129617),(199,1523813),(200,1080950781652107297),(202,69823362131476081516896302),(204,255044967790932804961032200217),(210,2213820975621899239441),(221,8117274541696272703627),(225,72846082387277389140992030),(230,247723820377620494),(232,16711999713),(233,11476811914),(234,12013682826),(235,15234908298),(236,7748069404107633590286),(237,4612194978515621511185),(238,1035907085977788447),(239,8265105228602035347534),(240,11611029642),(241,12147900554),(244,1153045214161772689),(246,14161666199),(247,1008893187748610081),(248,23757471843),(250,1040453024387555530),(254,1117024664419754081),(256,1153045214094663825),(257,10847144912192706764806),(259,118210050646062),(262,118209782210674),(263,100615985537177),(264,136351992635512),(265,12987052816778589241376),(266,1040449175492542578),(267,124257364730029),(269,932325396946477086),(270,9187564043225978699891),(271,86743637538542289527496718),(272,309521584144363424252579733536),(273,77380439947308700888408209),(274,8782530966338077492384473463119886),(275,614088082847680094081622728819),(276,277330306866150144393750085666),(280,102815746908274),(283,1085491219751624904),(285,74962256325246109491863718),(286,136355549880457),(287,8892371075658583056529),(290,1342104577746755594),(292,1085463729074856075),(293,1071952930192629902),(294,15435874363),(296,68458446713160012204593208146748768286),(297,118210050777247),(301,837765199746654346),(305,12618117929805699014681),(307,132506252452049),(308,124257364795567),(309,1121496924475826326),(310,77380144857966263099850897),(311,98967926169768),(312,102816619348082),(313,86446092236734625036361754),(315,299615645461887276137289482254),(316,15436562534),(318,931005871208527255603281461304),(319,1085470326144606353),(321,72846562191788235646427306),(322,511804786755282129721090455014657052999714),(326,9445818447062699032714),(327,16175128801),(329,127008022642835),(330,61146921975065661993044060364001869858),(332,8486470661086043594866),(337,86871620321313),(339,14429347929),(343,257522661221303457866307723295),(344,132506251927705),(345,38219483505848382429570116017480400910),(346,616566986126441793166385987699),(347,16175194158),(350,8265073677015962476577),(354,1342132616232787978),(355,121510330515570),(357,34155954825249060334985233),(358,113810125070481),(360,13960339598),(361,11289920815357093109778),(362,6774919088358464795380521730752559),(363,100617462112370),(364,4169211884478937686041),(365,9150422813659485626426),(366,9150548930945954291766),(367,123616354638624696836653090),(368,102816619585650),(369,100617327632498),(370,1544801199621603384),(371,837769598330101906),(372,819754100241612915),(373,36573843362474465589395478),(375,123708950945931),(376,8523229028602338467990),(378,7969808679346279465096),(379,931043344219167655751412547668),(380,5030567475054383056063028598661134),(382,131957369094346),(383,4381532843919876197406941401964558),(384,1117015867252506713),(385,116560246309013),(386,7933009781636388438162),(387,1157555961218613386),(388,8356986654851164548142758189334553),(390,1072086299601811589398001868817),(391,1085478572481921139),(393,126459005329547),(398,97318390079534),(400,1695886),(401,1121499123901980838),(402,968374535668523065),(404,12550856818),(407,14228750536),(411,824254950284402785),(414,12550758546),(417,2434136757675242939008448914014232),(418,842273747780182166),(420,13624295548),(424,1080950782457413665),(425,5192893617573557248911475242106912),(426,119311441690777),(427,1116993323573330058),(441,886437612163849164542370693178),(442,1695759),(443,113811534536819),(444,123155503128600),(445,130875701991581452469534751),(447,123709286916303),(450,4464382312055279239200),(453,64684246680384153739993227),(458,123709622509772),(460,1441220608355901472),(465,155185875094005305429377127046687840534551),(466,124259243802738),(469,118211661627592),(471,136904298930380),(472,123709622419609),(473,1117019715409690738),(475,3579060206902842753046),(477,4464630027627306311705),(478,9187564043225978830963),(481,132506655056079),(486,4868347825001918953402195382108247),(487,299615645461810701747874029590),(489,140752589152413),(490,8855256894083166822423),(491,255044967790932804960025493521),(492,2676402520823317751747073096962196836840636447),(495,14832697501),(497,12617998382),(499,5192853996841289467356010081583248),(500,136903761952921),(501,66800678634040638034854036),(502,1035919732711039073),(503,1121528812729393357),(505,181424519471114),(506,130855776895118),(509,14765629579),(512,129756332417163),(516,68008792679818029053501463),(517,124258908258418),(518,77380144857960215517462688),(519,126456119107681),(521,1364706691409035286),(522,12322933991431280402446),(523,98968060395688),(524,1080994767620636842),(525,1085495068377850032),(526,9150269687976908496983),(527,71938059978600197192482973),(530,968361341193633816),(534,127008023134358),(537,8523373160834522513522),(538,60149335686491133622616095),(539,8892344039765488967711),(540,123709286916241),(543,1396146123604959254),(548,255044967754003262176997064721),(549,132502896615590),(551,14564319436),(553,123709890896079),(554,132505379938511),(555,8892393607402762928297),(557,8892402627797768110256),(558,97863179329587),(559,1049462423068270706),(560,279803768576604364068803043350),(561,968374535803076641),(562,123314123386405015691821122),(563,842273747646120104),(564,702641815479918623),(567,129757875617906),(568,1080981022584717456),(571,1080987066475348001),(573,1522279351851835410),(575,14430134386),(576,842273747042107549),(577,14295916658),(579,995413729243398294),(580,9187491980133442781341),(582,118211661160562),(583,14161174642),(584,13892771987),(586,134155586650226),(587,1121520016233332893),(589,134154512908402),(591,1153045210202316945),(593,1076463127560872050),(596,136355885293748),(597,132506655055986),(598,121508719665298),(599,98967590625448),(601,1099002567986659442),(602,100948589850123809736286222),(607,15504007282),(608,8486213898727913283599),(609,8486515702033878155378),(612,102816350814322),(619,102816082378866),(626,1012731670813146644380595273760),(627,14315123789751940145186),(628,12987052816778052313120),(629,124808731189362),(631,12483739702),(634,9187514494833447780466),(636,134705409843314),(639,13557629085),(640,1085484072322023622),(649,127008157302898),(650,8892375602350840471697),(651,77380403053824404779958424),(652,15101305032),(657,14765154418),(660,136355884990579),(661,12986944724889504055321),(663,36572035410396463296200718),(665,136905641074802),(672,1013422626637512849),(675,14430060658),(677,7859263322892843270280),(683,1013431426757615773),(685,123709890822301),(687,132505379938449),(688,9445746396615956226193),(689,8781492451183856705675),(693,15168299147),(696,126454307012669),(697,15436898419),(698,15168348274),(702,14942159955973048975366),(703,98967590600871),(704,72844680538322124993282214),(705,140752589160605),(706,1085491220020134100),(708,1117016966630621298),(710,1116979579208007713),(712,102816619257970),(715,8781690634857772138670),(718,4169319975817327067153),(719,1085466478256726191),(725,15101272217),(726,9445746396615620690073),(727,14905419600110645796898),(728,1441220603456782365),(729,13282160193960348811304),(730,13892731018),(731,1085497268139327664),(732,87420772114478),(739,127558852591730),(740,136354609651826),(741,1153054010858799257),(742,1117020816129196200),(743,118761685827698),(744,1117015867252736089),(745,123155772522529),(749,15168299178),(753,12550815790),(754,13557194866),(759,10469924892),(760,124258706997422),(761,842273197621600371),(765,131956563468463),(766,131957301805228),(778,15101190349),(779,13245271208861257801798),(788,134705007009907),(792,716158662482206859),(793,9445854480805909438578),(796,93696068076206599713513494),(797,39549218670833575137560908650712809586),(799,1117016964818419826),(800,1117016964482875506),(807,15638126706),(811,118211527385202),(814,616566985314505793359047762065),(815,972895730301067417),(817,102816619323506),(819,124257364500594),(820,129755929460851),(821,827011653689239581708784320526),(823,1040455772025577647),(824,127007150391410),(829,1013410532143898771),(830,56523849616824346274431007),(831,828762947018973298),(832,34154220687175000105730080),(833,123707340349593),(835,16175079599),(836,1523827),(838,1080994766010081394),(844,14362435699),(852,279803768724034196522601160718),(853,14429634674),(861,14351864145614343323654),(862,1085463728873414795),(863,117657341878387),(864,14315123789751604543522),(866,15089733908562725388294),(867,14499591230488700059682),(868,15089887040847405711394),(869,74961555222844126186856562),(870,34156139337725794039750688),(871,124257096065138),(872,3547439),(873,136349240868978),(874,8781618549774399660146),(875,14765695090),(876,120960709116018),(877,127243907139973097386860582),(878,9187564043225643245683),(879,3449113),(881,163425615864559321056148537350),(883,102816619511922),(884,127558852329586),(885,3383583),(888,3514655),(889,3547423),(890,14647165183078376472610),(891,102816552149107),(893,842273197286113395),(895,96218006151307),(896,3186983),(897,8781668103664690380938),(898,3186987),(899,1121520566325100658),(901,3350827),(902,2213825487468602114080),(904,3481903),(905,117661301358707),(906,14765711474),(907,1589803107813163037),(910,14429544562),(912,1017931725836279922),(913,3383607),(914,134152969150578),(917,3547447),(919,118761685434482),(926,3547457),(927,6973639401789924311054),(931,14942313105852063088706),(932,15052993570294320398402),(933,2213861508018545573910),(934,3187019),(936,1013428677374115997),(940,24181431311140196295327758),(941,3514703),(943,3187027),(945,86871217618974),(947,3383639),(948,927843788423290895),(950,3514711),(952,126453636218982),(953,16175087821),(962,131951194357872),(963,85771705991196),(968,31435871654542306642878486),(973,136349240868984),(977,1544765462204956694),(980,4169432578454072852497),(981,122408203798455938494070850),(986,1085485721589465289),(988,36574286124867380446691360),(989,27112915043),(992,1843405),(994,12618009843415447429145),(998,102266997989527),(999,9445854496201219965081),(1009,23879015370789649801011222),(1036,1157548259671171168),(1037,8296213655892576140887563882962958),(1042,1116994974383554617),(1051,16107978959),(1069,6715335506192099262518),(1071,102264380407866),(1073,102816418250908),(1075,113259496685646),(1077,14315123807345938333762),(1078,123155101335648),(1079,15033909344),(1087,123155504037921),(1088,282270278373146871828672757766),(1090,98967590600828),(1094,1085494515534741673),(1095,103375628089502813068115986),(1100,824246703410585742),(1107,511841506800300719987525046715560516452374),(1118,87421443268753),(1131,141302412206219),(1146,2914851302415557459999),(1148,4169319977467668332575),(1180,118208171548817),(1181,1639378441399271468),(1190,3383655),(1191,2941249),(1192,2629919),(1194,2548015),(1195,31435871654537908059422734),(1196,14765670607),(1198,3579064711051085217824),(1199,2941215),(1200,2066251526631850164238),(1201,3449209),(1202,36574175471422334782791712),(1203,65289410557456870878118033),(1206,3383599),(1207,3088671),(1208,1071950180943773742),(1209,26599578134303431016497166),(1210,299615645461932311582263738393),(1211,2097198),(1212,1585320401054597151),(1214,29319698112917294823981070),(1216,36573843430029008950460454),(1217,36574286196931022469922886),(1218,2535581007851665260734022372622370),(1220,3481959),(1225,9445746396615218012313),(1230,11142297321521979711530),(1232,1441214006924009504),(1233,14206428078128464511811598),(1235,927828394858102817),(1236,108205613165563492789141574),(1237,14765645963),(1238,123155906691105),(1240,1013397337400287374),(1241,118209782210702),(1242,1396182408629731366),(1243,563003285641232413),(1244,136355885252793),(1251,77682634576291403742503087),(1252,8486470661088258408595),(1253,2213825479221526577166),(1255,1085491219751624864),(1256,1013428124329910414),(1257,118208238706841),(1258,12550840490),(1259,51684530623402246461054990),(1262,3514721),(1263,1008908581313396769),(1264,1445708812874547232),(1265,3481935),(1267,2292159902540341516345996864667679),(1268,3449143),(1269,1292586425543950368),(1271,9799024764),(1273,1040449725382910154),(1274,4169216388078565064718),(1276,4464634531777025081376),(1277,2629943),(1278,2029358041783033077782),(1279,2810167),(1280,195611453197918226425913270294),(1281,3449175),(1282,2810143),(1283,26599578080260235488083990),(1284,3088727),(1285,10588822942266880737311),(1288,141302681043040),(1289,100065357152310),(1291,100615381467274),(1292,4464359791308229099552),(1293,1040432131183337622),(1294,9150593984536427307062),(1296,1117015865104793657),(1297,113810192195723),(1298,87971601784979),(1299,8782530970267750493429418411950111),(1302,194067829227552),(1303,118761685434515),(1307,129755929600175),(1310,2213825487468333629454),(1311,3383631),(1317,123153624080415),(1318,26599578080260235488075790),(1320,1040432130981970062),(1321,12483526717),(1322,1589832798117167152),(1323,7261716728910819203424703360581662),(1325,14508844000472858901004302),(1326,8892375592454766067885),(1327,118211795427475),(1328,9445849990953465929901),(1330,842274297670213779),(1332,3481969),(1333,1914091971019407408),(1334,123158994174108),(1335,130855441244333),(1337,1441182670238515217),(1338,1654867),(1339,124258371461295),(1340,108505704541429080116363312),(1341,87421711753366),(1342,118208171581593),(1343,136351858475181),(1346,12550873269),(1349,6899883986426605600782),(1350,1693488165703065656),(1351,13872496542762679066649),(1352,1116979576859156510),(1353,1612380482732572742),(1354,55616786528941771532173456),(1355,2213825487468602064910),(1356,100952906554882888905129998),(1358,136351656902713),(1361,13208332681418425950255),(1364,1071980966866837643),(1366,123155906756641),(1368,14430060691),(1369,116009215451283),(1370,34154183771167204275593238),(1371,2213861520664204410902),(1372,1071960626908471438),(1374,9445818464106941382705),(1375,102816619552915),(1379,131951059410991),(1381,1035946125889749142),(1382,1013428127551529110),(1386,3449191),(1388,69518990660566599514447894),(1400,77380440032895240448442568),(1401,1720459),(1403,100616052662419),(1404,151046518514938761147261861910),(1405,11806997156854105505824),(1406,87971601719435),(1408,824246153520504977),(1409,2097327),(1412,96721666330352371823403040),(1413,255041945181199821217651351566),(1414,123705729622155),(1418,34156139337732942140399648),(1420,279803768724178316658479456278),(1422,123705729687699),(1424,13960339654),(1425,15101214877),(1426,12986944727638752886809),(1427,1080994767620759722),(1428,118211594494102),(1429,6715263390866586460175),(1431,1720525),(1432,10551929440923711389721),(1438,1441220603993653277),(1440,124808194384050),(1442,26296202859679909463449614),(1443,34155733486843123370377230),(1444,62871485144761566481203340),(1446,29319698144468883111936022),(1448,131949717233711),(1451,270241818246037521),(1453,968361341327909006),(1459,12322934001327489499150),(1460,26296202859679909463449626),(1461,1080987069696835665),(1462,13577312604388730871887),(1465,122408351372412926619615298),(1467,12617998475),(1468,12617998511),(1470,127004197142558),(1472,111611168940171),(1473,563003285641297949),(1474,10551929453568162258970),(1477,8781690624962771632329),(1480,136355885252797),(1482,1035941176475836487),(1483,12214755382),(1484,1974497),(1486,13208413754460270772294),(1488,100617193595030),(1489,103366643867786),(1490,77380440005868694613459113),(1491,17181761711),(1493,8855364996965891448886),(1494,1121530463808979160),(1496,130872971697813208642609166),(1499,15101214925),(1500,9445818464106940342321),(1505,13577366650333038239821),(1512,73752592536779443454320793),(1514,16174915754),(1515,1720527),(1516,87421443268750),(1520,16712081646),(1524,10551893412126692425745),(1526,11806425144171730042905),(1527,23879015370781403396653070),(1529,1540347081171591238),(1530,8296213655892576140887563882840074),(1531,15089999657227509891106),(1535,66498742218955219549749388),(1536,10551929453568162258958),(1537,1153045213624901777),(1544,1080994767621038282),(1548,8302003194510827520033),(1549,1157548812849635475),(1550,1035949424760234190),(1554,1802447),(1555,1013428126947156118),(1557,12550815883),(1558,127243907144476693860114454),(1559,534850550051423518200377278608),(1561,2097359),(1565,4169432579003828666385),(1567,1589819052812550214),(1568,931039717331005828323848421448),(1569,1117015867454570701),(1570,1441205211099496473),(1572,2908499),(1574,11807033199947459985440),(1577,103375628089503363965288518),(1578,465561775529117575319551556915063255744546),(1579,1585320400517685280),(1582,297137347494716231541116469282),(1584,3579082729847909711904),(1586,1035946125621125267),(1587,1802379),(1590,12323339334091253866566),(1594,963870386419859479),(1595,2097383),(1596,1071983720075436198),(1598,7452921503326864146454),(1599,2097393),(1600,29319698112943136232964110),(1601,9445746396615620690065),(1603,12483543070),(1604,7748434238013615292563),(1605,1802445),(1610,1040428282691272873),(1611,8265118744350733107257),(1612,95662813470735),(1613,71939646596776408078729384),(1614,16712081639),(1616,14765711507),(1620,71939646596776410427867342),(1622,2040049),(1623,224305472954378),(1625,12013723786),(1628,118208171499662),(1629,103915862720668),(1630,4564002723181297032928555589623839),(1633,36574286124867380379582496),(1634,75263602025646816876478609),(1635,103915862761628),(1637,761931),(1639,7600878300365559554063),(1645,118208238706835),(1649,1116992773749678110),(1651,1040432681274695830),(1652,1071952928380665994),(1653,277330306866150144393750110242),(1654,131957301944492),(1656,85772108693537),(1659,11031603344631304355874),(1660,2454448892348718271444759934787618),(1661,1067464173972209803),(1663,131957301805245),(1666,116009148244110),(1667,4543650976843788991229304192106526),(1669,963870386017198219),(1670,103366957998188231465033759),(1673,8486511180284925698087),(1675,299616551934913580619228512281),(1676,128108541427911),(1677,711647914283884559),(1679,16107651184),(1680,13825065019),(1681,12987016787981637378080),(1682,12483428368),(1683,711647911263723535),(1684,927828394320977935),(1685,12322888959833724805134),(1690,255041945144283810672975011862),(1693,4827674054678709585822030983446586),(1697,810742502202261534),(1699,1085464278964977830),(1700,111063292403859),(1705,1071958427885191337),(1706,1071959527396843662),(1712,15168037003),(1714,7932924197847889485967),(1715,7600842272124739649674),(1716,1035951070201561121),(1717,1116994972370288697),(1718,103366643679391),(1720,8486321976872633163830),(1722,102816082632846),(1723,8781492447333552603182),(1726,102816082649234),(1731,132506319184045),(1732,123708951093393),(1735,12987016787981905813536),(1737,102816619585674),(1738,13577348635934797389871),(1741,927820696397815889),(1744,871584748658485019619367772192),(1746,108202698242195238399959087),(1747,927828394523099279),(1748,1035941172315086919),(1749,103916131229846),(1750,74962256325246109491724454),(1751,1117019159747502185),(1752,141302680739979),(1753,100616052662425),(1754,101167351873674),(1755,8265069173412978876431),(1759,1035945575932084363),(1761,130302598029450),(1765,124806650757288),(1769,123615100178952994481725446),(1770,282270278373169389826809610246),(1772,123155906789409),(1776,1117024661197946937),(1777,968367938397724810),(1779,1040432681274720431),(1780,761939),(1782,13208413754460270772262),(1783,8486430102296889712670),(1784,127004197232670),(1785,8375664084311025746090),(1788,102816485187731),(1790,810742502202212376),(1792,8486430115490425069607),(1793,1080947483117223969),(1794,72846340961487379959759016),(1796,963870386016215063),(1798,7896044219949998620695),(1801,8855364983772758269967),(1802,9150620988537844391975),(1809,100949106358957323512569887),(1810,11437373169657520111647),(1814,1441214007192444960),(1815,17248731222),(1816,8855473096552094556231),(1817,23878056036510077672480790),(1819,252227419736555537),(1822,8486322015906839584791),(1823,1035914785915191329),(1824,131957368438922),(1825,247724370334834713),(1828,14362820694),(1830,1957934),(1833,846820506821127387566534443087),(1835,91284893901607603404111910),(1836,74962256325246109491544202),(1844,123155772473377),(1846,117570471193471488694116358),(1848,132505044361386),(1849,12483493912),(1855,1657386792259280913),(1864,1022632166377712273343293677590),(1866,17181843631),(1867,1121528814205984849),(1868,7302553929377092452842147573727270),(1873,9445818456959310078097),(1875,14508844018487257410486286),(1879,130855441146029),(1884,1441218405239021600),(1886,4612231005115496464416),(1887,6973711533059362496566),(1889,5276039047449000796182),(1895,12550774941),(1898,12550758446),(1899,102815478431790),(1900,113260167282749),(1901,108202661326189092844003375),(1902,1071959527262371886),(1903,1602473784304346536324238242103311),(1904,102816082657436),(1905,11142045110595588571147),(1906,12987052816778924843040),(1909,130304812933276),(1910,10604142622),(1911,657604719694585881),(1913,819738704729284624),(1916,1121528812259319953),(1919,34155364385307570097881113),(1920,132506319282349),(1921,10201489432),(1923,10551893420373096783894),(1926,8781474434036165386382),(1931,2914855805465093472273),(1932,1116992772810154000),(1933,130857722790027),(1936,15033327712),(1937,36573585126071830688751648),(1940,16643981371),(1941,100616455241785),(1942,130872972157180921396854798),(1944,11843201539279130247199),(1946,29319661111355401872654367),(1947,11806997156850347401248),(1950,79173159100463),(1951,11843372698606636367901),(1953,13825949774),(1959,65288783476248604570755222),(1960,2213861520664204541974),(1961,62870046285209169762017416),(1965,1008919576832491553),(1968,13872496536165609562167),(1969,13097638680887109738530),(1970,6973711525362110013470),(1973,1117005969499996217),(1977,55916988558237004380626976),(1978,9187311809207024689182),(1982,931005871798895159290219675704),(1983,7600896314764337471503),(1984,102266662387880),(1986,13624483986),(1990,9150422813660022513722),(1995,963853891463290969),(1999,16644522104),(2000,13825368142),(2004,1071980969685639307),(2006,126457663250569),(2008,8781690634856765464745),(2009,14362239062),(2015,7932924198398517723281),(2016,55500299371676765250809424672625123375),(2017,113810125013131),(2018,87421711753363),(2019,87421711687819),(2023,824252750724522122),(2028,8264857503684092895328),(2029,9150548933144977547322),(2031,74962256293718160435437736),(2032,8265105217604838694970),(2034,1008923972597653593),(2035,16107069552),(2036,16643981427),(2039,534854175943384603354314457224),(2040,279803768576640410460558196758),(2041,9150593984536695742522),(2042,968376736571383955),(2045,118761685704851),(2046,4868347803239040392862500670267424),(2048,1360149213027319846),(2049,1008919575892967457),(2050,86871888822305),(2052,1008886590141112345),(2056,13577348635934461648913),(2058,927828394321231905),(2060,16926990787607296603275286),(2061,65289927079803932852248712),(2062,8855364983771751915550),(2063,1441214007192518703),(2064,85770228736031),(2065,1080963976328511545),(2066,8486322008206566809616),(2068,4868332964280395761704454691864623),(2069,86441110935733452277014553),(2070,15827815375333176762400),(2071,1035914782559182865),(2074,8855473083357954695207),(2076,9445746394416194773137),(2078,86871888756769),(2079,1117015863494377505),(2081,1071953479747092526),(2086,255039526407083772286255489046),(2087,10551893412126692392977),(2091,123314123386405014953541657),(2092,1040432681274703918),(2093,1040427732801208465),(2096,15200626076826045120544),(2102,87421711728785),(2105,11806479219253095694365),(2111,123705729720470),(2119,1080977165501472815),(2121,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8244f785730625 0xc9c19e83250902 0x1a4c1958ff50116 0x3184487408b8d12) (w 0x2ddc293853906e2 0x45c216420998ce 0xcba08bc9c90916 0x307428f431387f2)) (q (w 0x45c4f7432588fa 0xa9c3498209067b 0x22c14086890062 0xdac77586688413) (w 0x964201836f0d12 0xa043448209067a 0x159a153c6930062 0x14e423e833d8872))) (q (q (w 0x1fc448784fd1646 0x65c0cd819d102a 0x5d4153818d08c6 0x111c17f42a78d26) (w 0x3f9c5a883950fe2 0x23cc5cc87c10372 0x16408c81850062 0x1a4c15388531366)) (q (w 0x29cc091801685ff 0x247c3f881c70552 0x20cc0c6803111e6 0x359200bc005121e) (w 0x82417f8017022e 0x26cc0c2818d0116 0xa0415388530232 0x33b200bc0310d26)))) (q (q (q (w 0x28dc290828314de 0x9544ea8b790c16 0x5c01c8abf0692 0x328200bc6930d12) (w 0x1bec0668033090e 0x5c344836f13aa 0x5c37d408b87f2 0x22e344808b1562)) (q (w 0x22c12c8ab103a5 0x168449441178d12 0x1f8c1da81f303f6 0x3bc0cb806d1346) (w 0x20546f184868413 0x27bc650848b0412 0x9641208017116e 0xfc434482550072))) (q (q (w 0x22c2ef85e107f2 0x1a4c08b83fd11e6 0x122c1498aca802f 0xff4045825913de) (w 0x45e3498689022e 0x45c104c11513dd 0x22c12c801710a6 0x326200bc6930d12)) (q (w 0x164433876319d2 0x45e2608e008117 0x35d46aa89d50019 0xa8a12ac60b04aa) (w 0x80655690050402 0xa0e0d88cdb1f7d 0x3752149c3ab090d 0x300418d8e25006a))))) (q (q (q (q (w 0x14379872b170a 0xbfe0d5890e854f 0x359a15dc2bb0071 0xd26089800b1602) (w 0x214a1c7c4bf0c81 0x2acc4f74391832e 0x214c29c838b0a3e 0x65c419890f0fe2)) (q (w 0x48c0d081ab0352 0x20ca1c5c311031a 0xbfc23f81a11646 0x125217fc38b002e) (w 0x7cc25f86e9151a 0x258c18b83190592 0x169404b438b93d2 0x42c2818a2e812f))) (q (q (w 0x300402c82548737 0x8a617d8228873b 0x8e40a242fb8542 0x37427e81bd2036) (w 0x181c25f8b2681bb 0x286c01c423984b2 0x13245a0840a873f 0x2c24785251a3e)) (q (w 0x67442643a19fce 0xc8421a8b208757 0xf1e08584868783 0x147c6458485065d) (w 0x14342ad43c987be 0xf7608a86aa87a3 0x3002205c1fb01f1 0x16b221aceb912a2)))) (q (q (q (w 0x14fc1bf43d187a2 0x1ac2223c56d0ad2 0xf4422344638946 0x42c26543d1837a) (w 0x125600287aa888f 0x15f2004c0050011 0x1436244a3800a 0x13160028bf48983)) (q (w 0x21aa263c0050e8d 0x143a444ed800a 0x13de00286ba89e3 0x374a283c0051309) (w 0x145b9450d800a 0x15260028c548a23 0x1b8a2bbc0051cd9 0x14440457d800a))) (q (q (w 0x1686002881a8b37 0x8922d6c0051dbd 0x1482b4225800a 0x175e00289e68b7b) (w 0xe8a232c00508c9 0x1400d43a3800a 0x17760028a268037 0x9a09fc005027d)) (q (w 0x141864027800a 0x11fc5798784800b 0x182c125430d8742 0x276301809c8497) (w 0x9a2e5c6b70b95 0x5d420440278af2 0xc1e35783068813 0x662213c4270cd5)))))) (q (q (q (q (q (w 0x1adc206419989ba 0x89e1298226881b 0x10de4d684372079 0x14622e6c5cd14b9) (w 0x341c42845e9959a 0x18441fa45eb99c6 0x205a040c3ff0102 0x1f6a1fac85320e6)) (q (w 0x29645888a9014a 0xf6601c83d91089 0xc8403f800b0579 0x1fc03a903d05de) (w 0x33fc1b642ef8642 0xdb664385e70d1a 0x2b1c1f08fef05f1 0x1574389812b06da))) (q (q (w 0x1abc35b86b50aaa 0xffc00581211866 0x16404080390062 0x14e4177804500ea) (w 0x14dc29a84530a32 0x4ae190807f1356 0x4ac29281ed0bd1 0x15aa095c3ff1356)) (q (w 0x151c29081f50ae6 0x7ec35441f587fe 0x20ec42687d51096 0x1b44128828885f3) (w 0xed42c78795129a 0xbe40fd850110a6 0xe441d88451096 0x287461f8ee484a3)))) (q (q (q (w 0xed468c8bad116a 0x5422a85010782 0x13e4210844f04a2 0x179c338856b0ade) (w 0x149c2508609008a 0x1c4c29284730a42 0xbbc09581f50016 0xc8402c807500fe)) (q (w 0xbe61ff80310102 0xf04600843b13d5 0x11341568a5486db 0xdb43ed88b1014a) (w 0x17b400a803905f2 0x19c42b5856f04a2 0x128430480450bce 0x149423985210a4e))) (q (q (w 0x4ac0fa800b0e26 0x16403a807f05de 0xffc01880810642 0xf6422a83c0814b) (w 0x15bc12880a51152 0x149c250856b0ce2 0x1494290871308e6 0xbbc09581f5002a)) (q (w 0x16403a804500fe 0xc41ff800b0642 0xe8c1eb40758102 0x243c0ce88528103) (w 0x156c19e87f0814b 0x205427e90210336 0xe9c429818d0722 0x4ae4298a4b075a))))) (q (q (q (q (w 0x27ba0fac0cb13dd 0x7d44b3832f14be 0xd5442990210996 0x4ae0958391102a) (w 0x4ac0fac19b0fe1 0x1d44810412b90a6 0x66c3f882518872 0x5ba156c3b1031a)) (q (w 0x40840cd87f1014e 0x12842a584a50ace 0xec4429818d055a 0x14a429189ee814f) (w 0x14fc5e881450616 0x634810816d01c6 0x7d405383b110a6 0x7d442940a790a6))) (q (q (w 0xec4429818d04a2 0x38c29f81ba828b 0x51405388532042 0x2052053c85303ea) (w 0x29e42980a7032e 0x11442fa84010519 0x79475785cc81c7 0x1004071825b0d66)) (q (w 0x11442fa8e7113e6 0x38e1fb83a70c12 0x5164818f9707ad 0x6ee481881501ee) (w 0x7d651286ff13dd 0x4940fa805d0071 0x7d649481bb1206 0xc0202ec05f00b9)))) (q (q (q (w 0x1ddc2a98251804a 0x7d212dc545147e 0x12a0fac587088a 0x29b421189ef1afa) (w 0x942025cbd90a42 0x233434b80810a8a 0x220c21483f10096 0xe40d783b90a8a)) (q (w 0x11140dd81f500ba 0x2fcc28f404b9206 0x1ddc2a885270316 0x12c3ab8a3f1406) (w 0x12e48183b9088a 0x1ddc2a8815f0045 0x34ac4f78a3f04b6 0xe4025805900fa))) (q (q (w 0x12e481844500ba 0x12c42981030891 0x2f84180404b9206 0xe44bc85fb0c16) (w 0x9c400287770ae6 0x3a43ae8a3f04b6 0x214c68d84491a56 0x23c2a28883123e)) (q (w 0x22dc4818587088a 0x29940ea405d8096 0xc0434c834d04d6 0x1ddc2958553102a) (w 0xca42a28903147e 0x34ac02c818a8103 0x240c222808102bf 0x20602e804b116e))))))) (q (q (q (q (q (q (w 0x3a4040825b02bd 0x57e02e8903088a 0x43418080810049 0x1740af814507ae) (w 0x1514481804b116e 0xcd431c86768097 0x153c2938c8a80bb 0x2060ce86eb0eee)) (q (w 0x1a42bb850d0b59 0x13b4040817d02f2 0x10140ce83b709e2 0x247c28783e9121e) (w 0x11e423a84d11106 0xe412a86888103 0x24ba0a2c05900da 0x36a43bb8d23193a))) (q (q (w 0x5140be8a4d0dd6 0x57e0cb88f309a2 0x57c48787c1075d 0x5144b9415f902a) (w 0x143c040890f033a 0x20626888f302be 0x23c6cd81ad12b9 0x5160db85ca811f)) (q (w 0x260c4dc867f1fb5 0x54428f88cb0a6a 0x19442e4856f091e 0xb8c2b789a882bf) (w 0x2a4c14e41bb8d9e 0x182c12b88d70ade 0x242424f880e83eb 0xd440c8819d032e)))) (q (q (q (w 0x37a42a74191909a 0x1cec3b389dd0972 0x67441e42518e66 0x9ae22181d884b7) (w 0xa364078e3104c5 0x33b212bc2571e35 0x95c201807d19f6 0xbc4673407d98ce)) (q (w 0x3e3468b87fe855b 0x16bc82c42e39196 0x17d419742ef853e 0xbe6085886c85e3) (w 0x20ca185ccdb1fb1 0xc620cfc7f1033e 0x12fc64d435192aa 0x6b448343af8c0e))) (q (q (w 0x5c35543c18fd2 0x96e12d88be87af 0xa6c14e823304dd 0x2c085812a8467) (w 0x1a4c0cf412b955a 0x15b429a81810872 0x67e027818d0ad2 0x13cc05b856119e1)) (q (w 0x6140878b23033e 0x684017419f831a 0x43c0278b23033e 0x6120cfc18d030a) (w 0x336c3c381a1084a 0x2bf4678426f831a 0x9be0c6826f13a6 0xa6e29c8b810a41))))) (q (q (q (q (w 0x29f429c80e502e1 0x11f4137829b03c6 0x3960c68cdb033e 0x420b8d02110a5) (w 0xe20cfc7630336 0x5cc0b7426f80f6 0xa66085829882e7 0xe214dc6bd0071)) (q (w 0x1a24055429d857e 0x39415fcaad200a 0x1a5417f805481cb 0x21fc05489df0506) (w 0x39615f80e506f2 0x1a24072810f0d55 0x394055801c81cb 0x4ac38e81ee857f))) (q (q (w 0x1a2415f825b0d2a 0x11c7a940e581ca 0xf7c0f7802b0cae 0x1c542a38b2f078e) (w 0x3764556818d08fe 0x156a095c017135a 0x159c0a180d30056 0x132c21c80d10196)) (q (w 0x3940c6810b14be 0xc1c0f440d389fa 0x13f4069876308d2 0xb461340d38256) (w 0x67c085901b01ba 0x63427e80d3207a 0x1a4c246402d8256 0x33c59140d38996)))) (q (q (q (w 0x13c802839101a6 0x1d8a069c12b005a 0x5c24d40dd832e 0x12a42a080cb0192) (w 0x3746fc80d3072a 0x4014151804f02da 0x4ac072818d005a 0x13cc2ab8172805b)) (q (w 0x129421c40d380a2 0x2c8c29c856702de 0x34e02880d301bb 0xb40c6805101b9) (w 0xb2028c12b09fa 0x1443f840dd80ea 0x214c1c8819b009e 0x602085c12b02e2))) (q (q (w 0x13f42b4856d002e 0x50e095818d0402 0x2c37d80490a41 0x3941ed865f0e2a) (w 0x156415184fd005a 0xcba024c12b0286 0x1adc238804907f6 0x50c095855901ba)) (q (w 0xa8c27e8751005a 0x34a024c12b031a 0xb40c6804900a2 0x1a4c00e402d8256) (w 0xc12016c10b005a 0x3940c2811919b6 0x11c022802d031a 0x126016818d030e)))))) (q (q (q (q (q (w 0x7840d489d11bf9 0x4404481e301b2 0x3940168cdb04a6 0x24e40164011831a) (w 0x306400b80aa80a3 0xb4024801100a2 0xb3477784248023 0x336c0088a2320fe)) (q (w 0x27a024c18d005a 0x12460c878700a2 0xb466d80111446 0x274c0544011831a) (w 0x126008802d031a 0xde443f81ab0615 0xb4008804914fa 0x32cc1b74011831a))) (q (q (w 0x6c466d81d3005b 0x4ba024cfc720da 0x3f1c028c1d70d12 0x12414181b119b6) (w 0x243a783f28093 0x27e15c80388013 0x1172055c2470071 0x7ec76d831b0592)) (q (w 0x366783803881a7 0x2d3206ec2110071 0x1a7c66140e58746 0x42e1a08ebd01ae) (w 0x1dea095c2550071 0x1cac74841438716 0x3620b7c7830eee 0x17425c40d9873a)))) (q (q (q (w 0x1764b189e91406 0x1c1a04dc09b0071 0x11cc4b941738906 0x314c3af84ec833f) (w 0x78e53b80388353 0x28a100c34f1e9d 0x72414540a38572 0x8cc67341cb8396)) (q (w 0x91e3bd8ee48423 0x13ba0e2c1c51529 0x282c60042538206 0x7c4260878a84ab) (w 0x82c156821084b7 0x1aac3e6863e8423 0x19bc63c83c5097e 0x12fc300820b02ce))) (q (q (w 0x40c3558e4882cf 0x183c108428381d2 0x12fc4e38b028423 0x10f42968550855b) (w 0xafe2de813e8573 0xb3615c83390d92 0x3b9434e85110279 0x4f63c187bf09d2)) (q (w 0x1c0427b82031dc5 0xa94273810101f6 0x17741cc8f0702f6 0x4f439e86d10de6) (w 0xc440b380391efe 0x2174460858702ea 0x4f646686131196 0x94c75e838b048d))))) (q (q (q (q (w 0x233409e88a1104a 0x1a242558e491fe6 0x2d9a09ec8bf1196 0x30411283f10eba) (w 0x23040ba8f7f0556 0x84a060c44310ba 0x209472482830286 0xe415680291142)) (q (w 0x4f446384430182 0x12fc30388cb117e 0x67c1d940298d12 0x12fc2bb85750202) (w 0x310424e8ee48183 0x10f44b18777098e 0x25f437686eb0882 0x1b1c3cc80c102f6))) (q (q (w 0xcac19d82ef09ce 0xa9426d806d0b0e 0x16cc17b413d8542 0x1cdc32d83cb12c6) (w 0x1e5c3d886c1065e 0x3042ba839313f2 0x220c25f858706be 0x8a41c940c18d2a)) (q (w 0x258c39986770cf2 0x25f437686eb0882 0xa8409e80c102f6 0x1a5447a8883054a) (w 0xe403684db031e 0xa42c38f2902ce 0x392425f87730c26 0x2e12060c6890956)))) (q (q (q (w 0x1cdc3768eb906be 0x13bc09ec3350716 0x392406082531e52 0x30601486890956) (w 0xab401c88f91a3d 0x50e06080290d12 0x347c19a816f1a45 0x94c79484db09de)) (q (w 0x3040a1812f1c92 0x21bc0148689097e 0x3060b380388053 0xe9418f864f0dd1) (w 0x3d0a0a1c4bf0d56 0x40c02e40298052 0x19c408e81d280bb 0xa41fe80750d12))) (q (q (w 0x7cc14f8a3c8053 0x16ec63c8a5308b6 0x47628c85350a72 0x1b408e85750b09) (w 0xe47a184bf0c0e 0x1a240a180070d0e 0x146c1d940078052 0x12fc30385351822)) (q (w 0x1b3c3038e40823b 0x4746338143897e 0x1e3448029000e 0x1cda0b3c4bf0ae9) (w 0x67e75c816f8716 0x159c1bd84d100a5 0x67c5298cbd1806 0x20942ce87dd0872)))))))) (q (q (q (q (q (q (q (w 0x22ec46588c71142 0x13bc19a819e80a7 0x7a0cfcf2914a6 0x14c794819f027a) (w 0xa3c1d98473023a 0x4bc724825302ce 0xa43448007097e 0x14e0ae8236800f)) (q (w 0x309428c84531715 0xa4303800707fa 0xefc22c8430800f 0x4f60ce886e8053) (w 0xbc042419f800e 0x3492114d03d200a 0x10ca11bc0070336 0x8dc21c85670f82))) (q (q (w 0x14e4008818d02ce 0x1c0c9819f0452 0x14e4612868902ea 0x5d40c9819f0452) (w 0x15ec5b64007800e 0x138c09f419f8af2 0x4fe15c84e909e2 0x892114c60f0071)) (q (w 0x5f211bc06d0556 0x320c15140ff81fe 0x1fc2123c18d07a2 0x1adc75142538096) (w 0xbbe78b87f0855b 0x14e434382ad0072 0x20cc7a1840f121e 0xd941af8151126a)))) (q (q (q (w 0x319c4f742ad8062 0x2c0c35c85390a46 0x24bc7a188f90072 0x1c01882ad1066) (w 0x54646681510d12 0x13bc19a8283156d 0xd8c1af8151126a 0x30ea0a8c689119a)) (q (w 0x2be43a54283889a 0x117c55e88f4855b 0x1a1c38a803904ce 0x2334207890f0d6e) (w 0x99e2ff80311e86 0x205447a80851e79 0x1adc34383090072 0x34ac21d840f121e))) (q (q (w 0x1bac4f182671c92 0x24a4466817b0dde 0x99e2ff80311e86 0x1a1c0a983371421) (w 0x346c3b480391d2a 0x3d0c0ba826700b2 0x2d242e742678062 0x44420180730086)) (q (w 0xc1c05b855d0ab2 0x11fc63287151596 0x74a021c60b1606 0x15bc06286cf1ac2) (w 0xee45f78b9d07e2 0x39fc69280431c92 0x1bb43778ad514d2 0x2c0c0188f4302f6))))) (q (q (q (q (w 0x15bc36789ee80e7 0x3165818b9d03ea 0x2cc407481351029 0x3143ca86f302f2) (w 0x10c7c08e490772 0x16468d824b1e1a 0x2c0c30586b900e6 0x24bc6d788f90072)) (q (w 0x24a449a8f4304ce 0x1c0ba8031119a 0x1c52021c1510d12 0x18a039cd8f0a4e) (w 0x149c29e854f0e2e 0xd5448783f90db2 0x205439784d109fa 0x3a408180ef1c92))) (q (q (w 0x24d445b8335055a 0x1a240a88043119a 0x3194201885e8087 0x103c43740c58a8e) (w 0x1eea0fac8cb02a3 0x12ec1b98bc3092a 0x1bbc5018ad514d2 0x23142d288c10dda)) (q (w 0x16b40af849a84cf 0x95c04580b5091e 0x92c7c085fd05ae 0x413c02c8d251e1a) (w 0x1a1c68f826702fa 0x232c42e81750c16 0x39245ca88bb118a 0x22e3e08031018a)))) (q (q (q (w 0x1bb41f88a03028d 0x22c01c8f071a6a 0x39245ca88bb118a 0x3582045c031018a) (w 0x6ec1b9885f0ade 0x131465740b5918a 0x1bcc3ad842f007a 0x2d43ca87930c2e)) (q (w 0x21743438d1f0b4a 0x39245ca88bb118a 0x220a3c031018a 0x34ac2178407007a) (w 0x21435b88c68013 0x142ee8d250556 0x51c01c80090eba 0x2ec0bb8e0d0202))) (q (q (w 0x2e540fa808b01d2 0x23040ba80c51c92 0x22ec46288cb10ba 0x103c465403d8062) (w 0x294c6b5874a8117 0x121c29c80e90222 0x22c4378715176e 0x1a24021803d08fe)) (q (w 0xc447408b800e 0x13b43a6875f07e6 0x280c5f78d2b080e 0x5e437789e30dda) (w 0x1a1c1338d1e8007 0x135400187690072 0x5d40bc8a0709be 0x2e5445d88c51182)))))) (q (q (q (q (q (w 0x1a1c05a40038062 0x294c0d287dc816b 0x3162e582b10382 0x347c71686a31b29) (w 0x1ccc05a8039018a 0x1bbc3758ad514d2 0x34ea05ac8c50dda 0xe430581350496)) (q (w 0x2fa402c87691a4a 0x3a470680b502f6 0x39245ca81f50006 0xc445d803d0116) (w 0x1a2402180071196 0x404004400382ea 0x10c34a80028013 0xf614c80508007))) (q (q (w 0x39cc171869f01ad 0x228446588bf007a 0x14543ee403d8a4e 0x253401c904f06e6) (w 0xed439987e30dd6 0x2dc52985cf1d72 0x22ec192803d0a72 0x3a41f884030272)) (q (w 0x193c2a387150ade 0x10c003812f0d56 0xc45088cb0d12 0x3af411087b8807b) (w 0x232c45f8ff300a3 0xdec3b7408b9c92 0x2e5473984bd1326 0x120c1fe8013065e)))) (q (q (q (w 0x14e428f852108e6 0x1d92009c7c10206 0x2e540ff888f0a1a 0x1dbc39183211c4a) (w 0x53400d873300b2 0x294c40f8eb9086a 0x3924081808b0026 0x21743448043007a)) (q (w 0x228400388c51196 0xb6a009c003104a 0x280c4538f7d0562 0xe0434f81f912c6) (w 0x1d2c80c86ed14a6 0x22c0818b8516d2 0x2094009803d1c92 0x10c46588c51142))) (q (q (w 0x10c34a80070006 0x11fc59484c28007 0x5d404e84368027 0xf609e80028037) (w 0x39cc6338307093d 0x7429c85231a4a 0x65c0ba803d0d12 0x3fa001c0030336)) (q (w 0x94001403d80d2 0x1a63598e948087 0x31f2045c5330f9d 0x144a04ec3fd09b6) (w 0x1b744ac40b59886 0x5741f7821d089e 0xcba05bc3fd0786 0x31625f81670ee6))))) (q (q (q (q (w 0x96a04ec1030139 0x149c1b640d7839e 0x170c17840ff88e6 0xc64176859a8223) (w 0xd40fd80670636 0x4d62b985f0806b 0x1cac0bc803502f9 0x15cc381413d8de6)) (q (w 0xc8410d807b091e 0x182403a83fd17ae 0xee40cf80be80f7 0x136426984431b1e) (w 0x182c66d8e40817f 0x5362458446828f 0x57620589ff04c5 0x200a072c3b901c9))) (q (q (w 0x51a0afc7c51ca6 0x289472041478dfe 0x5de37f860b02eb 0x5e620585a5101d) (w 0xe20cfc1d71cb1 0xa0404441bb840a 0x73e14b80388113 0xe20fac20b0071)) (q (w 0xa4401c407780ee 0x20e041803883f3 0x326a0ffcab90071 0x28dc01c42058502) (w 0x86e67480388417 0x165a10ec5f30071 0x325401c42218502 0x95e6a980388497)))) (q (q (q (w 0xe212dcd470071 0x294401c42679b0e 0xa5e1408e048523 0xe2156cdf30071) (w 0x3f7c01c42d79b12 0xb8e14085f085b7 0xe2176c6ff0071 0x298401c42f18daa)) (q (w 0xc1646b803885ef 0xe2006c00d0071 0x158c01c4217842e 0x92612480388613) (w 0xe2185d05b0071 0x223401c431f883e 0xcde5d38038864b 0xe219ccde70071))) (q (q (w 0x55401c434f8b02 0xd7e2cf803882ab 0xe21b1c2810c75 0x135c01c415382a6) (w 0x30e061803886cb 0xe21b6c5fb0071 0xa041e643739dc2 0x25604a803886f7)) (q (w 0xe21c8c44b0071 0x28c01c41298252 0x39e07380388147 0xe2113c2270071) (w 0x9a401c414f829e 0xd26140834884d3 0xe2071c28101c5 0x8cc01c407d80fa))))))) (q (q (q (q (q (q (w 0xe7614083ae8467 0x4d20a3c1470071 0x1a401c41358502 0x846108803880d3) (w 0x4ca01cc1770071 0x24414441338022 0x170c19740918126 0x1fe03f8dbe8127)) (q (w 0x440c6811f0309 0x4cc0988548823f 0x1d9c4ee8d230a9a 0x19e43db87bd147e) (w 0xc64341318b4a 0x268436d873682ef 0x232c2d28311104a 0x53c10d428183f6))) (q (q (w 0x6340d58379144a 0x26741b086808437 0x25b415581fb0502 0xa32140c9a10e66) (w 0x5e6491817913fe 0x22ec80f835b1369 0x1efc1dc873d0e56 0x16940fd8f611302)) (q (w 0x133a146c4db066a 0x25da1d1c3b501d2 0xa0413c43af8d72 0xcd41d781351a3e) (w 0x34940da8038826b 0x16944ba82831ce6 0x347c7a182790502 0x4d419a868910de)))) (q (q (q (w 0x1ec692413582ee 0x4d4001886f035a 0x86e073821a8503 0x347c13c828d1c9a) (w 0x4d4099828110de 0x4d67cf81770622 0x142140c0830641 0x4e4141c0151fc2)) (q (w 0x1a2419a8311119a 0x1ed414986d88273 0x1d41fe820901c6 0x1cf45398d2481c7) (w 0x540ad878300f6 0xa0409c869501c6 0x5dc00183110d12 0x1b4a071c335026a))) (q (q (w 0x45634486ab022a 0x4e619a83110505 0x2a8a08ac0e70229 0x1c8c4a683190746) (w 0xe0416f415b83f6 0x3ae41cb8399027e 0x4540ad87330eee 0x4e4097847f0ade)) (q (w 0x5dc188885d119a 0x3d0c0c78689066a 0x2b2a08ac27901c6 0x4e6344820908fe) (w 0x168c0d88dc30c55 0xfb44c080b1015a 0xa7403b815303e6 0x36a40728d250876))))) (q (q (q (q (w 0x4e400a83010096 0x3d0c34485ff01ce 0x2b634a888304f2 0x29cc52980491a49) (w 0x15bc0ad87331d72 0xcd4188812f08fe 0x1d9c0d440498d12 0x3c8c4fc8733093a)) (q (w 0x14ba058c3351d72 0xd6c1ae81b1024a 0x10f422080b114a6 0x12c6d480e51a4a) (w 0x7ec02480150602 0x45434a8883015a 0x1a240c78f4304f2 0x4d40bb831101c6))) (q (q (w 0x86a024c86f066a 0x123c644404b8bfe 0x3a431889ef015b 0xcd44da83190592) (w 0x1264624847a8163 0x12dc33b81f101fa 0x1db43db8edb0976 0x1c9c39487231312)) (q (w 0x18c4056885e81c7 0x2c416480e90d2a 0x2e5407189b50632 0x34940fd807b1e86) (w 0x12c344827900c6 0x69c0d681ab06f2 0xc18884db066a 0x124099813502ee)))) (q (q (q (w 0xe2024cf9f10de 0x1384172404b836e 0x16943d4407b84c6 0x231446388bb0fba) (w 0x231c06b8dec815b 0xd8400c8037017a 0x267450c82890632 0x2534391896d03f6)) (q (w 0x6619a83970e66 0xb44692843b1875 0x1ea01bc08305ae 0x157438a407b8772) (w 0x1ec00a81470d62 0x169473980371e86 0x1a241888d1f0096 0x39340b18e4d066a))) (q (q (w 0x347c1558018806f 0x17a400940198d12 0xc6400a80e90e2a 0x3ae4399872301f2) (w 0x5141e98e7314a6 0xdc0fd80190d6e 0xc443448279066a 0x3d0a00cc1770092)) (q (w 0x1694739828100f6 0x9e468f8039066a 0x5dc00c8133031a 0xa7403b80ae806f) (w 0xf4c678805708da 0x440c681450a2e 0xdc35b82f701ce 0x640bb80490622)))))) (q (q (q (q (q (w 0x1e94048861c806f 0x34943ca894d0da2 0xff42b781890b16 0x26c201cc2ab05c6) (w 0x255c69280e900b2 0x3d0c5ca82cb079e 0xcd415585a50072 0x12413c8d1f03f6)) (q (w 0xdc00c813302ee 0x103423687e8806f 0x18a01cc29f0552 0x5141e98e730342) (w 0x5dc00c80370d6e 0x350a00ccf9f0092 0x91a01bc201198a 0x1260c686b50912))) (q (q (w 0x2f5c290805901fd 0x1a42025c3fd0642 0xfa4359808b0126 0x9e269802680af) (w 0x120c28482c717a1 0x44431740638a66 0x6203dc55f04da 0x2acc1834019804a)) (q (w 0x6cc29c851f0b06 0xff422780528117 0x6d468540538f82 0x1aac1ee83628123) (w 0x882049c4bf0c0e 0x2be07484bb076a 0x2c625f85c90da5 0x2c2072c5c9033d)))) (q (q (q (w 0x2c625f8977060a 0x136c68f80df1e85 0xcd44378311002a 0x2c404984bf05c6) (w 0x1c3448b7d0622 0xe3a003cf9f0032 0x123c14b81e705ce 0x59c06283b30b76)) (q (w 0x1c049c0b1097e 0x1e18880190d12 0x123c08e8c670da5 0x3160b380930766) (w 0x1a241888019000e 0x1ba41178204800f 0x37e25f8607047a 0xbd453f822d0afd))) (q (q (w 0x1e8c05740f98292 0xc440f980f901d2 0x3d8450480ae81f3 0x1ba411d85a30292) (w 0x6ac26d837901f2 0x4cc0c684bf0c0e 0x21bc19a831101be 0x2c40038011016a)) (q (w 0x24c7cf80190d12 0x31418880190d12 0x1e00c83110d12 0x662e08ca91749) (w 0x1472003c025000d 0xa52049c6dd077a 0x100c17e40af8bda 0x53c512887e816b))))) (q (q (q (q (w 0x1fc2062c077031a 0x214c0b8819b02da 0x1ad406d40df831a 0x11b414e840c81b7) (w 0xac481e40f9856e 0x446010897681ff 0xc408ac00709dd 0x4be0868f2c823b)) (q (w 0x21fc4368fc7104d 0x123c3658522826b 0x51e44c80a88273 0x2f62021c043190d) (w 0x1c08841498112 0xe7c2dc81d48223 0x7f408a414f8422 0x1c40c54153804a))) (q (q (w 0x62635c8c7682cf 0x54e437802502a6 0x22ec46290110fb9 0x1b4a0c7c11d1196) (w 0x1f6726807d0272 0x4420cdc2ed06ad 0x1f6021868900fa 0x19ec0cd4111804a)) (q (w 0x2bf41ab419b8366 0x4ba0d3c1b915ee 0x1f743d78d6b00be 0x232c45d818f015a) (w 0x454021811d118e 0x3482056c111158e 0x10c0d380ad023a 0x4a097c153022a)))) (q (q (q (w 0x11c044418f8232 0x6cc29c81870a42 0x169473f87f08353 0x1ce451f8a691f82) (w 0x1a54075811d0e66 0x2b4097824d0222 0x69c0d4818f1c92 0x44402181150d12)) (q (w 0x1a54497811d02a6 0x10c0a981a7015a 0x50a056c025022a 0x2b430384bf016a) (w 0x15a2056c1150d12 0x2d60dc90390a32 0x141428585190ac1 0x51a05ac6b5016a))) (q (q (w 0x2bdc1ab80711f8e 0x2b402a8177031a 0x83c43f40eb800e 0x1c05680551cd2) (w 0x69c075c17701d6 0x1c056805502ee 0x2e5404b8f9e8223 0x16413c8d251e86)) (q (w 0x634099811d1132 0x33c204bc00700aa 0x47404b812f8352 0x1f40888ac7015a) (w 0xd5a03ec17701d6 0xd5a04bcb011f8e 0x4340a7414395ee 0x6340cd8af719e2))))))))) (q (q (q (q (q (q (q (q (w 0x5dc34180ea828f 0x4bc056800700aa 0x1f408880eb028e 0x2b402a811d02ee) (w 0x2bf43c2407d800e 0xc42683a1031a 0x29ec41640eb815a 0x380c3f5810d0346)) (q (w 0x154001884d01d6 0x9403e8007015a 0xeac35a89088007 0x6ac09a407d8322) (w 0x3ae0e081c2815b 0x21b2088c2b9057d 0x59c0a1412f881e 0xde209ac10d036a))) (q (q (w 0x2b60ac820f015a 0x21fc1bc8fc72011 0x51e0a28cf08287 0x2e6408a81511f3d) (w 0x474060414f8006 0x1a240a781150006 0x3494154808e8183 0x3e7c1a0810b012e)) (q (w 0x1744060886f1ce6 0x834724811d041e 0x23e0218689022a 0x1dcc1ab840314d9) (w 0x1a2409c808f097e 0x10c08a8003029e 0x53c001860102c6 0x63457b80ac811f)))) (q (q (q (w 0x23c00380550086 0x39a409a80a8812f 0x23c02a8043012e 0x69c0a34097800e) (w 0xc04b86b707a6 0x1c04780550086 0x94c4944003804a 0x961ac8002800f)) (q (w 0x10e001857306d9 0xff42f281d703c5 0x15cc19480030186 0x23e00183fd03c6) (w 0x36c404bc3650005 0x10e001804312ee 0xa056c3870005 0x96400140c1849e))) (q (q (w 0x45676a80028187 0xa08ec4c90005 0xdac001413586ce 0x51e1b480028273) (w 0x9120a7c36f0005 0x941694151804a 0x59e170800282a7 0xa055c0ab0005)) (q (w 0x164400141778712 0x6461058002831f 0xa0cdc2310005 0x87400141a3964e) (w 0x6b66b68002834f 0xa0d9ced70005 0x2a1400141c19dba 0x75623380028387))))) (q (q (q (q (w 0xa0ebc4810005 0x9472b41e39a92 0x8066d8800283fb 0xa102c2ad0005) (w 0x199c00142098cc6 0x836012857c8417 0xa0abc02502ad 0x9fc001420f9aee)) (q (w 0x86e7b280028423 0xa10ecba30005 0x3ea4001422d90c6 0x8f637380028463) (w 0xa122c3e30005 0x178c00142479856 0x85e10b8002849b 0xa127c3090005))) (q (q (w 0x3afc0014253863e 0x98e37b800284b3 0xa136cb770005 0xc8c00142798652) (w 0xa061a7800284ff 0xa138c2710005 0x3c0400142838df6 0xa4e1a28002851b)) (q (w 0xa14bca8b0005 0x55400142ad8cfa 0xade390800282ab 0xa15cc7250005) (w 0xdcc00142bf86da 0x37606e8002858f 0xa04ac0950005 0x9416242d393aa)))) (q (q (q (w 0x28e0518002858b 0xa103c2070005 0x6540014227844e 0x26e04d8002832b) (w 0xa134c2690005 0x37e400142d79b26 0x4ae095800285bf 0xa153c025054d)) (q (w 0x8e400142e19d9e 0xb8e23180028473 0xa06cc0d90005 0x9401a4003805a) (w 0x96012813c805b 0x407467184db0261 0x20d4420884b10a2 0x6ec13f4035909a))) (q (q (w 0x343447841318696 0x287426d8851124e 0x2ca09ec015024e 0x2ce1c6816b02ca) (w 0x2cc2af853b058d 0x3c28f825b045e 0xb4c6d380d106be 0x53c09582450506)) (q (w 0x23c08a80430146 0x25c10089768087 0x1c47940438086 0x23e3498007921e) (w 0x45411e857304d1 0x1e6a021c0430147 0x2fc69140b3825e 0x12bc1a3827e817f)))))) (q (q (q (q (q (w 0x4be09880ab03f2 0x147c0c28165058d 0xa0c1698033019a 0x45410b824d048a) (w 0x25a0b5c0430ae6 0x28c0b5804301ce 0x9342dc82d68087 0x50c05440978256)) (q (w 0x39e7e7818a8147 0x320a1c5350dad 0x70482189710456 0x16c445b400d85a6) (w 0x3daa0b5c01f103a 0x1cac71282a7007a 0x8bc0e7403d8206 0x169453c41bb846a))) (q (q (w 0x29c0f68b228383 0x3fc15141f982e2 0x1cba07cc18d01f2 0x3fe0748c7509f6) (w 0x75210bc53315e1 0x15fa0eac2bb063a 0xa8a056c177015a 0xb4c1bb41418282)) (q (w 0x22dc12a88528457 0x15741f58a9d0d26 0x1ae400a87c10a3e 0x7cc2ca86b1099e) (w 0x2840078275039e 0x91409580590452 0x33406482d30066 0x93408a82bf0506)))) (q (q (q (w 0xaec125422f8086 0x8ac043822f046b 0x934021812b034e 0x5dc81e422b822a) (w 0x34141800f04de 0x10c114813905a6 0x17ba007c1150456 0x372c0aa82e10326)) (q (w 0xafc16982831b4e 0x8ac08a800f0256 0x3240668140801f 0x95c0dd82e90576) (w 0x63400781e70496 0x93402182290456 0x3e021809b022a 0x17aa064cf310725))) (q (q (w 0x8c5cb8015086a 0x4a42ca84cf1bb2 0xb841c882670bee 0x3341b8841706be) (w 0xb4c141805901a2 0x374095824d048a 0x454021800f064a 0xa7c76189708047)) (q (w 0x94c056821b0206 0x952056c37104b2 0x17441754129866a 0x7142d18a9d18ea) (w 0x48423984ad0836 0x14942908a6d002a 0xa6c02380a105e2 0xd7c06e8177023a))))) (q (q (q (q (w 0xb4c0a7800d082e 0x454192819b0272 0x3c01183370d6e 0x214a007c0430452) (w 0x3e44d640239be2 0x8ec7d890588143 0x3e60fa822905b6 0x64435c87c10bf9)) (q (w 0x372c5d08cb3008e 0x4dc358813904ea 0x25411481cf03aa 0x7d407c81b3022a) (w 0xd4a04ac043001e 0x2a4431186250c3e 0xcac10289610b32 0xe7c19c80a101d2))) (q (q (w 0x37414f829d013e 0xa440e7828100b2 0x2540fa8229022a 0x3c13c8043001e) (w 0x22dc5a28852801f 0x129c347832b0d26 0x2b418585430b26 0x21c15f8235082e)) (q (w 0x10b4314801506ee 0xcc02c851f165e 0x3435a80cd0592 0xa0c0a781a70272) (w 0x3c114833705a6 0x105a006c1150086 0x174c4d682e1046a 0x31dc14180cd0d6a)))) (q (q (q (w 0x3c08a800d049a 0x454169400d8086 0x187457d400d801a 0x1bbc3758a690e66) (w 0x10c006809a810f 0x331a006c00f00d2 0x73c126824503ae 0xd1c119812f0262)) (q (w 0x8a400781f504fe 0x4e2006c00d0086 0xe12007c08303fe 0x9d416481cf03e6) (w 0x4e4126813b06e2 0x8a4103819501ba 0x20e021800d022a 0x6141768cb30499))) (q (q (w 0x20e0068083031a 0x20c0cd824f033d 0x340218229022a 0x7ac113809a8107) (w 0x20e00680430106 0x1a4c48781d911e5 0xcc02c807716d6 0x31dc126812b0d6a)) (q (w 0x6540f580ab001e 0x83a007c229040e 0x3c041403380ee 0x33c2007c043001a) (w 0x7840628177163a 0x63417681870272 0x6540558033001e 0x3410380430452))))))) (q (q (q (q (q (q (w 0xe12007c0430136 0x93409d83710592 0x96c0f982290272 0x81c0ca80ab013e) (w 0x5dc678407781ba 0x1dc0c68a250272 0x924019806903c2 0x10c11481950156)) (q (w 0xce007800d040e 0x3c01980690161 0x25c006400f8086 0xcd4157400d801e) (w 0x214c4948daf11e6 0x3ecc3498fe7116e 0x45a007c0171fd2 0xaac8008287133a))) (q (q (w 0x3e41b800e8067 0xee01f803b0eb1 0x34007c573001d 0x99467b82c48087) (w 0x23cc081904c80d3 0x22dc5a888531252 0x5c7d98693106e 0x29203bc00d0ae6)) (q (w 0x1dc349808381be 0x3be43f840438086 0x2a6203bc88511e6 0x1bbc12089e30bb6) (w 0x40c0fd8c011346 0x3ecc0948fe8812b 0xc844794097802e 0x25c04dc05900da)))) (q (q (q (w 0x296a04bc693001a 0x40c04a85c51772 0x1a4c00b8fb3110a 0x340fd85ff051a) (w 0x16c03b40958d66 0x7ec04b809500da 0x15cc1468693001a 0x2e5c42986931252)) (q (w 0x3c0a02dc0430d26 0xbfc05281710562 0x25602a80778d26 0xb4a021c04300b6) (w 0x40c00689a30482 0x3404d80171f66 0x1a4c49481fb0d26 0x1a4c429800d0086))) (q (q (w 0x254021c693116e 0x1a4c041800e80b7 0x3e006805b0086 0x2fa021c0d30979) (w 0x20e3ad89dd0f4a 0x25620180c30cd1 0x19dc33a84df19d5 0x268431b82cf125a)) (q (w 0x258c0818b4512c2 0x300437587330dda 0x80c0008150812f 0x98436087010e0a) (w 0x272c75382190676 0xea000ce3312c2 0x1e84034893b0822 0xcb413086f5052a))))) (q (q (q (q (w 0x2d444d08e2d050e 0x1c44399891f11e6 0x87c3498fe714d2 0x30040e686ef0dd6) (w 0x5c00a403b8206 0x161c336803b0137 0xcd404b403b801a 0x5c7f488831206)) (q (w 0x161c006803b0d26 0xee0078023001e 0xfc42ea8e970855 0x1a4c47980810126) (w 0x40c60086ef13c6 0x181c00b8015056a 0x137c1678cea8103 0x1745a28961185a))) (q (q (w 0x7343768fe9066a 0x5c00a81031802 0x2043098587001a 0x3c011803b001e) (w 0xec0368fa08077 0xee0078023001a 0x90413080af0cd1 0x26841438335065a)) (q (w 0x1ccc4418b511c5a 0x1bbc3758a690e22 0x3f9c2c3800d1802 0x5c349890307fa) (w 0x176007803b06ea 0x54487809d1fd1 0x1a4c00b8053016e 0x8c007803b00ba)))) (q (q (q (w 0x332c6c7400f801e 0x8e3c1875d16ce 0x33b2007c00f172d 0x30c04a813904f6) (w 0xb5c156403b98ce 0x3c006869311e6 0x14e776803b1fce 0xa8415282cd09c9)) (q (w 0x1ccc3bb805d8222 0x24e65680528103 0x258c3398cf90ced 0x5f44b986ed0c6a) (w 0x168204ac06d076e 0xcac278827d12de 0x164c19783270926 0x10f431585a30b76))) (q (q (w 0xfc4640843b0882 0x8441878bd51066 0x2214060828d0bee 0x3c4781823f0526) (w 0xaa43f8809501d2 0x1b43008587053e 0x220c63f8e2f0c26 0x1a4c7f2890f123e)) (q (w 0x2567f4800d002e 0x168c2c98f2b04f9 0xa342fb82c10c56 0x366c11f8293110a) (w 0x3c41098f030876 0x43c187bf01d2 0x247c48780951762 0xc443498fe91106)))))) (q (q (q (q (q (w 0x38bc03686010b0e 0x24c63f800d002e 0x14c5cc800f00a6 0x28140bf40019f42) (w 0x103c49a40959e0e 0x3c2ff8163121e 0x6000809300a6 0x2605d83b90011)) (q (w 0x677686930001 0x2029c4d103d1 0x1fba000c00f0062 0xa0a007c813010a) (w 0x1d44067843b13ae 0x16ac03680a707e2 0x1f0459185390a42 0x29478188f316a2))) (q (q (w 0x40c6800d0d26 0x40cb81930bde 0x24c03b80008127 0x29203bc00100aa) (w 0x4244f740938d26 0x1a6478187c1014e 0x65c04980110d26 0x13fa03bc0770002)) (q (w 0x1dc1fe860d0052 0xa60008dd9135a 0x1dc0148573106d 0x185434981f88127) (w 0x24e03b80010126 0x25e06081770269 0x12480282232079 0x16da024c18d0d6a)))) (q (q (q (w 0xa402d409d8586 0xa603b80310126 0x273c0248517089d 0x63401486b70036) (w 0x1dc04980010022 0x74c14140019dda 0xa604481868037 0x340448cb30315)) (q (w 0x344c8168e0080b7 0x1cfc0a340778e76 0x1dc3864093829e 0x2fb203bc2ab1c5a) (w 0x3e5c07b809f84a2 0x12c4349890f102a 0x3400d83a1117a 0x31dc13180010042))) (q (q (w 0x2440c3409b8136 0x6a048c0710316 0x98c00680891972 0x59428f40a18002) (w 0x2f640c581c7019e 0x16c044801b028e 0x98c000800d0052 0x3dc7f8409b8136)) (q (w 0x243c6d488b71f2e 0x543498f0311e6 0x6c1d088bd002e 0x29e04d800104c6) (w 0x29c04d8017011d 0x26e34c801a811f 0x344053c0590125 0x41cc3f940ab8642))))) (q (q (q (q (w 0x3cdc1998815101e 0x26e00b809a815b 0x40a2058c1ed17ad 0x1ac440c84dd168e) (w 0x147c1f885df0a4e 0x33c0a783790a4a 0x32cc01483a1117a 0x4400686bf0036)) (q (w 0x6140c380590266 0x60a05bc001031a 0x288c03c887f020e 0x2c45e81488177) (w 0x340558bd68017 0x1d400d83a10556 0x39a00dc08f001a 0xb5c049814f00b2))) (q (q (w 0x400680170d32 0x6c006869316a2 0xdc412081388037 0x1cf43688e2d050e) (w 0x2ae05b801a811f 0x63457b8db30145 0x28c05d80aa8147 0x6340008185030e)) (q (w 0x10fc401401b8036 0x32b400d40a39c02 0xa843db82848157 0x94418b8c4d0e46) (w 0x220c07b83bb076e 0x3fa478188b711e6 0x184c05bca9d0d26 0x6c00b85d1002a)))) (q (q (q (w 0x404d800b0156 0x57205dc587001a 0x3fa478180b71b52 0x17fc35880210d26) (w 0x174400a80bb0c26 0x2c055801b002e 0x3c8400680010136 0xd246d5822c8157)) (q (w 0xd5c16b821d0226 0x1a642ff8be1001a 0x5e00d8001002e 0x70c61740ab8156) (w 0xe9c1f78c4303ce 0x5940e38543071a 0x1214065818514de 0x30940f180790916))) (q (q (w 0xc845eb849107fa 0x6c000809b0c06 0x2ae05580310156 0x12ba05bc3b90085) (w 0xb7c23585bb013a 0x149406085d90792 0x2c067814f0152 0x1a6404d80291966)) (q (w 0x4400d800d002e 0x4055818d030a 0x17642358456802f 0x12bc16185250792) (w 0x2c06780a905be 0xa4659814f03a6 0x5c2b9828d1552 0x61400d800d0bfe)))))))) (q (q (q (q (q (q (w 0x2e00080ab031a 0x39a443f8fc50305 0x634511818700f2 0x4055800b002f) (w 0x6e1fe8ab08017 0x26c05081b919b5 0x285a03cc00b0002 0x4647fd8b990076)) (q (w 0x1f04000839500f2 0x6e40c2403b8016 0x341406780798112 0x1adc14b83a0813b) (w 0x1640a785df0d62 0x6e40c281871966 0x1a6404d809d0a4a 0x4006800b0076))) (q (q (w 0x1a4c17788f2813b 0x51c0a783710482 0x1a64006809d00b6 0x62a02dc0010076) (w 0xb5c0a78fcf00f2 0x3401d869900b6 0x53a01dc00b0002 0x2c340c282d71f9e)) (q (w 0x16e00580010372 0x30ca03cc1d3029d 0x2c00083fd1836 0xec018803b0136) (w 0x2b1c056816a8063 0x1a0c58e809a8077 0x3c0a04dc0010016 0x177c358802f0342)))) (q (q (q (w 0x32cc0a7808b0a4a 0x47c067800b161a 0xc40c6818500b6 0x2ffa02dc09b0002) (w 0x33c467685fd075a 0x36cc3348b9904f6 0x98c0618041008e 0x61c005800d0112)) (q (w 0x63400081ad00b6 0x6340c280b10062 0x46a000c0010062 0x2e25f86ab056e) (w 0x1bcc01e8ccf02f9 0x7cc1da84bb0ede 0x12fc5be82150442 0x54000800d0c0e))) (q (q (w 0x40ac70082d88063 0x10747fe879a807b 0x333c03680a28083 0xaac39989610e46) (w 0x413c405b9342 0x2e45c1820c8117 0x200c0ef88f304e6 0x36dc37586df10ca)) (q (w 0x1cdc030806700da 0xaac4d089610e66 0x1bac040406798ea 0x24bc4588c0112c2) (w 0x23b4407891510ee 0x540338e131212 0x2bc237406798ea 0x90413082f314d2))))) (q (q (q (q (w 0x3a9c4e586ef0392 0x40368f071c66 0x26e00682ab0b0e 0x27640183331149) (w 0x19c04e809b2045 0x2c63a8b7d001a 0x19b464e8aad0002 0x19c2e8803080cf)) (q (w 0x40058c75155a 0x31c2df83128063 0x1ad40b98019073a 0x425f8607001a) (w 0x24b41c588b08033 0x3c1c4b086ed0556 0x19e000800d00da 0x2294478816f1341))) (q (q (w 0x2df4006806711da 0x144c19e40678002 0xa8c29c8c8b0aea 0x425f818d003a) (w 0x28414780668143 0x31d40188019153a 0x344a005c0010016 0x1cf403689f50046)) (q (w 0xf445240199342 0x1ccc37580191006 0x1cc42240199342 0x1cec4ee80191082) (w 0x2ab4006800b1342 0x1ca00cc001061a 0x38cc3758d130eee 0xc6000800d1e0e)))) (q (q (q (w 0x11fc397826b192d 0xaac000803101d2 0x4186800d00da 0xccc41d4031813a) (w 0x64018803d8fea 0x24a200ccaad0016 0x7ec406891100ba 0x1b44b08a011a26)) (q (w 0x3c1c37587770e66 0x1ff402e88b68063 0x72c01888ab1152 0x1bac38887330eee) (w 0x1b44b08f070dde 0xc407483d68063 0x1ec3ed405d801a 0x17fc006829f0552))) (q (q (w 0x2a3c74c40738d66 0x2fdc34f878b0f3e 0x1e543df87330726 0x390c0128723054a) (w 0x23ac47980ef0632 0x239440188a51c02 0x402e88e710ca 0x20202ec613001a)) (q (w 0x1ee4fe83190e46 0xb240ad856f0749 0x204391831508fe 0x214c42388350002) (w 0x1302040c00d03f6 0x2774144811100ca 0xe5c399873b12da 0x1ec07680f30102)))))) (q (q (q (q (q (w 0x20ec425885303f6 0x211c3fa8841108a 0x176006805d106a 0x6402e8cad1539) (w 0x2c9200cc00b155a 0x9406487830d4a 0x229470088eb11e6 0x401888e51006)) (q (w 0x7ec03d4031801a 0x211441d884b10a6 0x20d442387f51082 0x2032018c00d0062) (w 0x27a40068333016e 0x22ba02ecad51406 0x17445487fd0332 0xf40068f070dda))) (q (q (w 0x5463a8031013a 0x660058aad0032 0x22dc00f8b3d1039 0x15c40df80388063) (w 0x40d40fd90250bfe 0x1ccc1c980311402 0x16c71b89610dd6 0x3822018c06d1e0e)) (q (w 0x3401884090132 0x300c76c40318002 0x1adc399846d0726 0x38dc84787230fc2) (w 0x38042048e430632 0x340188803114a 0x205a018c00b0032 0x1adc2368b3d1806)))) (q (q (q (w 0x1c8c42687d50e66 0x27f418c82ab0552 0x31d201cc853001a 0x7ec01c80e90026) (w 0xc43fa883b1096 0x2c00c800d0002 0x17402788048027 0x14d42b240318666)) (q (w 0x3bcc039846d0a0a 0x5ac15582a91162 0x1bb437587330062 0x2a7435a800d1e0e) (w 0x27454e800101fe 0xf400c800b0026 0x14c25d40138026 0x1ca40bc876d0d6e))) (q (q (w 0xee418c8791079e 0x2a742c68e3f03f6 0xa8c4d38c7502da 0x44099801d00aa) (w 0x2c00c8013031a 0x2e0458001001a 0x9c2009c06501ad 0x40b3814f1f9e)) (q (w 0x660b3800b048e 0x1aac57981d30005 0xe623f83dd0007 0xf600680a70315) (w 0x13e00080390015 0x8e40d1820b03a5 0x14e0008607097e 0x1b3412886a11f2d))))) (w 0x5400680771c5a 0xb7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,118211594043506),(2,130869909533786226404089873),(3,69521499733069779044368416),(4,6774579849564802025256273381089294),(5,13825720472),(6,46),(7,9445849982149989695504),(8,1761313),(9,34458038670153736263950342),(10,14362787926),(11,123159195148321),(12,113261979828338),(13,14430101651),(14,86871888511009),(15,123707273224246),(16,141299459285046),(17,15938495839774561271822),(18,1072090532207275337998464704534),(19,33853797202363193859080249),(20,7600779221729553760303),(22,6287829258592844106737360927113231),(23,17248256028),(24,1042415034614637456389801697302),(25,6125857214987270779585623482556458),(26,41210936217151952927231320315168219166),(27,41376602795179631681776243646213005342),(28,14429708402),(29,6490965352396184189005907762733088),(30,801728154913079328),(32,5030631862443314343311872885121056),(33,59489890163013391590610494728813535254),(36,1121520016166207521),(37,7637388943512056365087),(38,9187514500331541938223),(39,14430093464),(40,309521583406453126156691890208),(41,1966311),(42,12214255649),(43,9187564028380088311922),(45,21011584011409902275959523571399243060340144209942),(46,1042415031921120087652428079126),(49,9187437913295058837618),(51,5030631862747538208716070431490070),(52,32946918167524209728962570),(55,13097638680886774136866),(58,1695883),(59,38219848648653855799907080865816330272),(60,11946573962),(61,1393932703973424219648070046953038088396546070),(62,1121528259214704673),(63,1035945575932223627),(65,1062277077235704667420574212128),(66,140752589103249),(67,86749282697123745713487904),(68,927820697673220143),(69,183),(70,9187491979584290939033),(71,15975389300981798010894),(72,963870386486911115),(73,801667125105393678),(74,2454426607009606124568040807063574),(75,11946795165),(76,118209714733110),(77,571964570093754102245786640406),(79,2292152472179838134393857307254806),(81,6288116491816484115936362275135510),(82,123155906527265),(86,96722920708970823006150688),(89,9150621011631817244810),(90,136904298455185),(106,1589839395790716960),(107,513464784553852934),(108,86441406191729420733243414),(109,1121520014622720153),(112,4169450606596746240032),(113,423331371335533432464977019207046794764335),(114,74962256325246109491478642),(117,8892344040315849678878),(122,39881505337842623694847602782835703855),(133,37783396411920547626352665),(142,12013617266),(143,819742553557581857),(146,10738720783),(147,846820507706706249576388157522),(148,36573216024530230370885646),(150,87421711753358),(153,704545),(156,1540266),(158,56829527426906984994210541569772888146),(159,1010265462141227400649450840096),(161,15101239410),(162,132506251944089),(163,1540274),(166,118761685459091),(167,1458346),(169,1378164161628233746),(171,4206235996806088712202),(175,56829162284100301369451494536578220087),(176,26297162157928486757777430),(182,1121520013012082833),(186,8855509100063500738698),(192,1013431426623348850),(196,136355549864160),(199,12282060914),(210,2213820975621899239441),(212,8301962662114248228911),(214,12617777311),(224,108505704541429080049254448),(230,247723820377620494),(232,16711999713),(233,11476811914),(236,7748069404107633590286),(237,4612194978515621511185),(238,1035907085977788447),(239,8265105228602035347534),(247,1008893187748610081),(248,23757471843),(254,11143175519600959127590),(256,17248862347),(260,12282126450),(261,15167807602),(264,132502762266769),(267,633900564601858813470908678258),(271,86743637538542289527496718),(274,1072086298937728802744458010638),(280,130857051963531),(283,1072090229865248056290104836127),(284,131956898619506),(291,1458315),(296,11843246592869737431062),(298,26296202859673312393682958),(310,1540235),(312,12282151026),(315,299615645461887276137289482254),(327,16175128801),(332,8486470661086244921458),(344,132506251927705),(345,38219483505848382429570116017480400910),(348,16375767154),(350,8265073677015962476577),(354,163834547757066),(357,34155954825249060334985233),(360,13960339598),(362,6774919088358464795380521730752559),(366,9150548930945954291766),(369,140749770481778),(380,8265109703064537874528),(381,2373319253934111589751169952899106),(385,116560246309013),(390,131955824672880),(400,1695886),(407,14228750536),(417,2434136757675242939008448914014232),(424,1364621477110136854),(426,119311441690777),(444,123155503128600),(445,4868347825001918953385699486392367),(447,123709286916303),(461,136903627317395),(462,8560329681781987885103),(464,16107331696),(466,124259243802738),(472,123709622419609),(475,3579060206902842753046),(480,1035951069262037025),(489,140752589152413),(490,8855256894083166822423),(494,118208171499634),(499,5192853996841289467356010081583248),(500,136903761952921),(506,96719895442921293625950238),(517,93696215596118192817561625),(521,1364706691409035286),(522,12322933991431280402446),(524,1080994767620636842),(531,100953570727747032017616910),(538,36573216047057574356574222),(540,123709286916241),(560,279803768576604364068803043350),(562,15052993577442018517068),(571,1080987066475348001),(575,14430134386),(587,1121520016233332893),(593,1823976541990764550),(601,1099002567986659442),(602,100948589850123809736286222),(607,15504007282),(608,1841990940500246534),(629,124808731189362),(634,9187514494833447780466),(643,309519165997517732022256468002),(648,14942425704640249831496),(698,15168348274),(708,1117016966630621298),(730,13892731018),(739,127558852591730),(740,136354609651826),(744,1117015867252736089),(747,279804675603069032755804520479),(754,13557194866),(793,9445854480805909438578),(814,616566985314505793359047762065),(832,34154220687175000105730080),(868,15089887040847405711394),(872,3547439),(873,136349240868978),(885,3383583),(888,3514655),(889,3547423),(901,3350827),(902,2213825487468602114080),(904,3481903),(906,14765711474),(913,3383607),(919,118761685434482),(936,1013428677374115997),(945,86871217618974),(950,3514711),(952,126453636218982),(953,16175087821),(962,131951194357872),(992,1843405),(1051,16107978959),(1069,6715335506192099262518),(1075,113259496685646),(1078,123155101335648),(1118,87421443268753),(1190,3383655),(1191,2941249),(1199,2941215),(1200,2066251526631850164238),(1201,3449209),(1202,36574175471422334782791712),(1232,1441214006924009504),(1233,14206428078128464511811598),(1238,123155906691105),(1242,1396182408629731366),(1243,563003285641232413),(1253,2213825479221526577166),(1264,1445708812874547232),(1265,3481935),(1268,3449143),(1274,4169216388078565064718),(1277,2629943),(1280,195611453197918226425913270294),(1281,3449175),(1288,141302681043040),(1289,100065357152310),(1296,1117015865104793657),(1297,113810192195723),(1298,87971601784979),(1302,194067829227552),(1310,2213825487468333629454),(1311,3383631),(1323,7261716728910819203424703360581662),(1325,14508844000472858901004302),(1333,1914091971019407408),(1338,1654867),(1340,108505704541429080116363312),(1342,118208171581593),(1343,136351858475181),(1355,2213825487468602064910),(1358,136351656902713),(1361,13208332681418425950255),(1370,34154183771167204275593238),(1379,131951059410991),(1386,3449191),(1388,69518990660566599514447894),(1401,1720459),(1406,87971601719435),(1412,96721666330352371823403040),(1413,255041945181199821217651351566),(1414,123705729622155),(1418,34156139337732942140399648),(1420,279803768724178316658479456278),(1422,123705729687699),(1429,6715263390866586460175),(1431,1720525),(1446,29319698144468883111936022),(1451,270241818246037521),(1453,968361341327909006),(1461,1080987069696835665),(1470,127004197142558),(1474,10551929453568162258970),(1480,136355885252797),(1484,1974497),(1493,8855364996965891448886),(1514,16174915754),(1520,16712081646),(1531,15089999657227509891106),(1536,10551929453568162258958),(1561,2097359),(1570,1441205211099496473),(1574,11807033199947459985440),(1579,1585320400517685280),(1582,297137347494716231541116469282),(1590,12323339334091253866566),(1595,2097383),(1598,7452921503326864146454),(1599,2097393),(1605,1802445),(1614,16712081639),(1622,2040049),(1629,103915862720668),(1633,36574286124867380379582496),(1639,7600878300365559554063),(1649,1116992773749678110),(1656,85772108693537),(1669,963870386017198219),(1673,8486511180284925698087),(1681,12987016787981637378080),(1683,711647911263723535),(1684,927828394320977935),(1697,810742502202261534),(1716,1035951070201561121),(1720,8486321976872633163830),(1744,871584748658485019619367772192),(1746,108202698242195238399959087),(1750,74962256325246109491724454),(1754,101167351873674),(1755,8265069173412978876431),(1776,1117024661197946937),(1783,8486430102296889712670),(1792,8486430115490425069607),(1801,8855364983772758269967),(1802,9150620988537844391975),(1809,100949106358957323512569887),(1810,11437373169657520111647),(1814,1441214007192444960),(1816,8855473096552094556231),(1817,23878056036510077672480790),(1822,8486322015906839584791),(1824,131957368438922),(1875,14508844018487257410486286),(1886,4612231005115496464416),(1900,113260167282749),(1901,108202661326189092844003375),(1919,34155364385307570097881113),(1923,10551893420373096783894),(1932,1116992772810154000),(1946,29319661111355401872654367),(1951,11843372698606636367901),(1960,2213861520664204541974),(1965,1008919576832491553),(1968,13872496536165609562167),(1969,13097638680887109738530),(1973,1117005969499996217),(1977,55916988558237004380626976),(1978,9187311809207024689182),(1986,13624483986),(2006,126457663250569),(2017,113810125013131),(2039,534854175943384603354314457224),(2048,1360149213027319846),(2049,1008919575892967457),(2058,927828394321231905),(2062,8855364983771751915550),(2066,8486322008206566809616),(2071,1035914782559182865),(2074,8855473083357954695207),(2079,1117015863494377505),(2096,15200626076826045120544),(2105,11806479219253095694365),(2121,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x16c039c1ab06f1 0x51c1b8814f0482 0xccc1a8900080b7 0x16c40388a91a26) (w 0x16e006814f0482 0x137455a8d711699 0x1cdc05640818886 0x1f4434081b100ba)) (q (w 0x1ff440682cb03f6 0x17600a800d0102 0x3a4000811d00b5 0xccc03d405b9a16) (w 0x40d4497811f00f7 0x2424407891510ee 0x3a402d83a11162 0x348a02dc00b001a))) (q (q (w 0x54221805d096a 0xaac04787830eba 0x22a202ec00d031a 0xb2402e88071dfe) (w 0x5400682ab007a 0x6140c6818b00b2 0x40d403d892e80bb 0x203c48a887707aa)) (q (w 0x63402e88b11212 0x54006805b030a 0x6ac04f405b8016 0x22940ef88ed01ee) (w 0x14c02d88e51006 0x16e0278015001a 0x16a02ec0010071 0x3e14118407b995a)))) (q (q (q (w 0xcbc2dd839d0da6 0x17fc00685750ee6 0x20600084bf0b92 0x14640a80511025) (w 0x1ca4239876d02bd 0xb242ba83170b12 0xdc409c81470bc2 0x3dc1288c7d188a)) (q (w 0xee4071405180a2 0x239448689070816 0x276000800d100e 0x404e807300a1) (w 0x2042e88015153a 0x14602d807b009e 0x22a445a810b116d 0x5402880550ffa))) (q (q (w 0x13e03d804f0ba2 0xb24812805f0125 0x3418b80a30632 0x203416587d080a3) (w 0x16e1ea80f71006 0x16c051803100a1 0x2292018c0b5001a 0x1c8c51f803105aa)) (q (w 0x5401d87330e6e 0xf4c01c8cf1158e 0x74435a800d016a 0x2c0008cad009e) (w 0x20411c80e48063 0xee0008607097e 0x16c62689fb00a1 0x1460068a9d158e))))) (q (q (q (q (w 0x10402dcb910571 0x1440dc8b0d035a 0xe400a8143001a 0x13c018803b0002) (w 0xee0278b990016 0x6b40a1805b023d 0x2c01d818d0002 0x22c201dc031009e)) (q (w 0xe416e896518fe 0x22bc45a8055001a 0xec000802118ee 0x640058031153a) (w 0x180c358400b8002 0x8625f88368033 0x18241fe85e51c81 0xe603a80010063))) (q (q (w 0x1acc00c403b8016 0xee005803b0033 0xff4020c5e50da5 0x2c01d80750002) (w 0xc603a80308017 0x41ee8fc30da5 0x13e2f285b48077 0x14603f800107fa)) (q (w 0x182403a801b1c81 0xe94579811c8037 0x16e00084bf08fe 0x149c3b18b1910cd) (w 0x2bcc039c0e905f2 0xe6c186801b0e2a 0x34281847f0e5e 0x85a03dc0010016)))) (q (q (q (w 0x253c551407f8752 0x38f46f7884d07ea 0xaac52d40938206 0x21146898db71212) (w 0x25840368e00813b 0x257c551409f9e6a 0x384c71889231802 0x26dc47940a1909a)) (q (w 0x28e23082ab1046 0x21c39984431611 0x382043c2ab0dd6 0x21944798ed90a0e) (w 0x1a442d180871e0e 0x27c1958331065a 0x28c15584d909a6 0xfd480e8f3e810f))) (q (q (w 0x21e0438853102e 0x296c0f8832d1ec5 0x40d448a80a104aa 0x21c4268e1310ee) (w 0x21e0068001013a 0x35c15580651615 0x21144268841203a 0x38f407e81050126)) (q (w 0x24e000800d0206 0x13441f483f918f9 0x34049809d010e 0x31dc03d80150016) (w 0x229429885d6810f 0x207445488b71162 0x21c41d88591156 0x29ac3774087801a)))))) (q (q (q (q (q (w 0x1da049c0d90886 0x186435086a300d2 0x296c01280610f5e 0x23ac473886511e6) (w 0x1a442d180931c02 0x27c1958331065a 0x54000800d0556 0x2534041406198ee)) (q (w 0x14447b940698f26 0x7c42d187890d22 0xedc0348edb1b4a 0x211c429884b1082) (w 0x34000809d00c2 0x18663b807b002a 0x1a458580131db5 0x2114420901d0556))) (q (q (w 0x40c71e80fd020a 0x31dc006800100c2 0x1ba009c07b002a 0x28040f8825f065a) (w 0x300410f89a31c66 0x40d448a80a10206 0x2134709887711da 0x322a030c00d0002)) (q (w 0x4c030406f8a7a 0xfa463b807b002a 0x4e005808700de 0x333c45282370045) (w 0x216445588a91162 0x34009883b0047 0xb8c6da40139866 0x4005834d031e)))) (q (q (q (w 0x11fc1cd800280ef 0x4a001c0010016 0x1c52009c077195a 0x2c006872f00e6) (w 0x1ce000847f15e6 0xa640398b2f06a9 0x2c000847f061a 0x3854719407398ee)) (q (w 0xaac04f8f6b066a 0x540068103013a 0x1dc01a884480ef 0x4039801500c2) (w 0x5201ac01318ee 0x333c1558bab04ee 0x22d445888a5115e 0x3401a88a90132))) (q (q (w 0xd60098c770002 0x179403a804b10d9 0x6c00a800107fa 0x214426d89648097) (w 0x338c422884b109a 0x1cc0258a1280e7 0x1d42f2801b002a 0x4006803507fa)) (q (w 0x19da00dc01318ee 0x10d47b0809f05f6 0xedc493833509b6 0x1bb44b1806d039a) (w 0x12ea01ac1031e0e 0xee46d28a01004e 0x76421e803503f6 0x280c56a813d08e6))))) (q (q (q (q (w 0x340368f070dda 0x6a013c0150206 0x354661401b98fe 0x5ea01acebd0a9e) (w 0x1bcc51f804b8012 0x2a5a039c7830eee 0x136c01a40778486 0x63c17180b2806b)) (q (w 0x463b80130036 0x2c2c1308c5c8027 0x24c0e689cb1d4e 0x40c0368443076e) (w 0x2e1200dc32d0556 0x343758723005a 0x153a016c1030002 0x38b43528bf708ca))) (q (q (w 0x1e0c016873320c2 0x21944798a5b004a 0x6c70088eb11ce 0x274155809f0662) (w 0x34000810300c2 0x3401180150cda 0x1c3200dc0530006 0x1c2c5fb8b15058a)) (q (w 0x1e243c580650a22 0x7c458585a70b52 0x1a476d82ab1b4a 0x210480e885303f6) (w 0x20ec422884b109a 0x14c00d8835108e 0x340008003002a 0x41ca00dc0130d72)))) (q (q (q (w 0x3902011c53113c2 0x1d400980258d5e 0x400d83fd0bca 0xb620182308037) (w 0x425f820b0da6 0x4c00d86b30d5e 0x1ee14c86d280d3 0x804359800b0002)) (q (w 0xd447840838026 0x284401388f31ed6 0xa8403b4027802a 0xcec5fb84c10d92) (w 0x1cc01a813f067e 0x22dc04a80fb0202 0x22d445288af199e 0x9c42c88ab1152))) (q (q (w 0x343098083002a 0x4c00d86b300d2 0xd403d8014804f 0x338c422885110a6) (w 0x40348201004e 0x4c00d86b30016 0xff403a8040804f 0x400d86b3004e)) (q (w 0x2f84369401b8026 0x6c104818f004a 0x4e00080130d5e 0x7dc1be83810685) (w 0x3452d89cb12c2 0x23c200dc00b0246 0xc62012ce151c66 0x1ccc03687231c02))))))) (q (q (q (q (q (q (w 0x9419a89a112c2 0x6f42b440258556 0x143c006804d15b2 0x9e35a800b010a) (w 0x164694837f05a1 0x3403f8ac714b6 0x2140e8850f0002 0x10600986b50016)) (q (w 0xcac1208bd500ad 0x6469482551346 0x40c01381fb0082 0x2140e88001001a) (w 0x9e00986b50016 0x2445280190061 0xe0c00d875d034a 0x2cac40e82a9000a))) (q (q (w 0x22dc00f88af0fb6 0x3401388591156 0x2140e8866d0002 0x5400986b50016) (w 0x9403040198006 0x378200dc103001a 0x19c19a8f6b0136 0x1062012c0190206)) (q (w 0x7cc1208dad03ca 0xaac1c18a3d152e 0x7c4588ccf103a 0xa3c0108025116e) (w 0x12fc303805b002a 0x640098001001a 0x53457986d28043 0x2c00084fd08fe)))) (q (q (q (w 0x296c154800e804b 0x34a456c81fb0252 0x6c15886b7010a 0x3400581230206) (w 0x1d74375804a801f 0x41cc4e582250e66 0x2200dc3830556 0x145ab81a50eba)) (q (w 0x22c435b80850fb6 0x229440e83830036 0x22dc00f88af199e 0x3400788591156) (w 0x1d402740058016 0x9400a800507fa 0x6400980010042 0xe0c1588816800b))) (q (q (w 0x34a41658a3d109a 0xaa40fd800b1082 0x1d8a004c00d0faa 0x41fe80750bca) (w 0x2140048014801f 0x20ec00586b50006 0x3c0008b7d1096 0x295c15581c08007)) (q (w 0x5400480eb00c2 0xc6718851004a 0x4c005800f10a6 0x45be884b03f6) (w 0x22c00680051076 0x1664e80528007 0x12fc01685c903dd 0x1400080030c0e))))) (q (q (q (q (w 0x280c56a80428013 0x6665684768027 0xa2438789e90025 0x4cc7ad8db70772) (w 0x179415e4013801a 0xc00083fd0642 0x40c15580130037 0x67468980550266)) (q (w 0x3400180091ad2 0x55a009c0030032 0x12ec25e803f09aa 0xee471190930516) (w 0x1db400d8f5b1b6e 0x1ca438889e30de2 0x40fc5108e250e4e 0x246b48d130026))) (q (q (w 0x5640068103033a 0x4cc02a8001003a 0x104c01940098006 0x53c0b482410a3e) (w 0xcbc015814b028e 0x1bc1f4800d00c6 0x45be8def0016 0x278c63685248027)) (q (w 0xc6c0b0872708e6 0x25c7ba80128033 0x7ec00580190592 0x2df46f7800d1096) (w 0x1b440fe40138002 0x97476d87090f2a 0x3f401b80d70946 0x194035801301d2)))) (q (q (q (w 0x1f480e82ab1616 0x7ec41a8133031a 0x3402a8b7d1096 0xc00e806f07d2) (w 0x350a009c00b0002 0x1acc108865d0c66 0x6c1f48f5b0026 0x400e800b00de)) (q (w 0x244228003135a 0xa2c120814e8027 0x66164800d03f6 0x1944239856f0965) (w 0x2b5433b81271db6 0x400689631406 0x1edc32c8676803f 0x3b6c38d894d02a6))) (q (q (w 0x400680d70946 0x8403280188043 0x2f4082801f0e1e 0x38c4da83190592) (w 0x29400d8f5b1bde 0x2df442581fb106a 0x338c00680550002 0x4cc009903f09b6)) (q (w 0x2600488450006 0x10ec1598b0b205d 0x125c80a8d27158e 0x3402481d102da) (w 0xac402a8133031a 0x74005808b0012 0x772009c0010006 0x40546938ac71616)))))) (q (q (q (q (q (w 0xf6c21d84390b8e 0xff4197875107ca 0x1bc29081430762 0x4cc0c6800d0a72) (w 0x22c00482b100aa 0x4001801d0016 0x29e40078a568033 0x21440fd82ab0b4a)) (q (w 0x212c4298ce3109a 0xac4009801916fa 0x7404580550012 0x400680030022) (w 0x5d400540038016 0x2600082390c0e 0x1d743c18c57084d 0x113402f82ab011e))) (q (q (w 0x140408188801f 0xe840488784800b 0x6602e80028027 0x216c02c84431615) (w 0x2440c3877110ce 0x2c45e81b5001a 0x6e048886d002a 0xf40a7810703a5)) (q (w 0x76000811d0016 0x4e000830d0025 0x2c0da8afd0039 0x13347d68fee803f) (w 0x43c53e850309ea 0x2c45e81b50002 0x84048801c8043 0x18245118e40803b)))) (q (q (q (w 0x22f400982ab003a 0x34001800b036a 0x208c00787d2803b 0x1640ed82b2801f) (w 0x6bc0d6812d06e2 0x34011800b001e 0x4c155801e801f 0x3d200fc00d0006)) (q (w 0x54003837b001e 0x140018b6b0032 0xe4006801f158e 0x4c155801a801f) (w 0x5c0088005001a 0x2c007818d144a 0x49458540118006 0xf04563900316d6))) (q (q (w 0x4cc02a80170022 0xc006800f031a 0x1c4369400f800a 0x32b400588bd16b6) (w 0x47403c40118002 0x400880910027 0xc007800b117a 0x1fbc78c80348023)) (q (w 0x13ac016401b8fca 0x3682010c24715e6 0xbc5088383145a 0x3400d82a918fe) (w 0x640038015195a 0x6bc0078011000a 0x400680210052 0x17fc00880030016))))) (q (q (q (q (w 0x43c01d4007801e 0x3c0288cad0016 0x1e0018007000a 0x53c1648a7502c1) (w 0xee40748047008a 0x400c0c28029030e 0x4cc02a801703f6 0x4400383c1031a)) (q (w 0x16001800d000a 0x1e00581b7030d 0x6dc0e880810011 0xee402640098016) (w 0xacc7008a3f082a 0xe5c02c89f50e66 0x2b1c00a800701ea 0x74195843b0302))) (q (q (w 0x32b406d808d0ada 0x6dc000850f0d6a 0xc00280090016 0x29fc1f3400f801a) (w 0x80465d830303ca 0x50c01483b1048e 0x343e081ad0352 0x2400581b70002)) (q (w 0x7c004c003000a 0xc0028145001e 0x288c009400f8016 0x2c74000800f0023) (w 0x2c0018005036e 0xb240748f50801f 0x9b4123818506e2 0x4a00ac00d0112)))) (q (q (w 0x2c58e8001161a 0x36c19580148027 0x1c02a800b036e 0x3c0098ac70012) (w 0x1e0068003000a 0x1400381450015 0x2c740db80110006 0xc0058001000a)) (q (w 0x140868270800b 0x580010006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h61 h67 h77 h95 h96 h97 h109 h111 h117 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3926,(R u1 Z8 1),(R u1 Z8 1)⟩,Z938,(R u117 Z1894 117),(R u127 Z2837 127)⟩,⟨⟨Z342,Z4014,Z342,Z342⟩,Z1129,Z2094,Z3112⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,(R u82 Z1319 82),Z2258,Z3498⟩,⟨Z755,(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨Z146,Z3947,Z146,Z146⟩,(R u18 Z982 18),(R u98 Z1948 98),Z2900⟩,⟨⟨Z385,Z4034,Z385,Z385⟩,(R u32 Z1184 32),(R u98 Z2148 98),(R u61 Z3185 61)⟩,⟨⟨(R Z564 u67 67),(R Z4152 u126 126),(R Z564 u67 67),(R Z564 u67 67)⟩,(R Z1388 u95 95),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3566⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1669 1) 34),(R Z2646 u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3969,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,Z2016,Z2947⟩,⟨⟨(R u1 Z423 1),Z4057,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,Z2200,Z3321⟩,⟨Z612,(R u32 Z1413 32),Z2370,Z3632⟩,⟨Z821,Z1780,Z2682,Z3865⟩⟩,⟨⟨⟨Z314,Z3989,Z314,Z314⟩,(R u18 Z1081 18),Z2051,Z2994⟩,⟨⟨Z497,(R Z4101 u126 126),Z497,Z497⟩,Z1274,Z2233,Z3439⟩,⟨Z695,(R u61 Z1465 61),Z2480,Z3703⟩,⟨(R u82 Z902 82),(R u98 Z1829 98),(R u117 Z2745 117),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3932,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u34 Z1910 34),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨(R Z349 u67 67),Z4018,(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1154 u31 31) u55 55),(R u109 Z2102 109),(R Z3118 u123 123)⟩,⟨⟨Z541,Z4137,Z541,Z541⟩,(R u82 Z1328 82),Z2265,Z3524⟩,⟨(R (R Z775 u95 95) u111 111),Z1534,(R (R Z2615 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,(R u18 Z986 18),(R (R Z1979 u47 47) u55 55),Z2907⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R u32 Z1190 32),(R u98 Z2157 98),Z3196⟩,⟨⟨Z586,(R Z4157 u126 126),Z586,Z586⟩,(R (R Z1393 u95 95) u123 123),Z2341,Z3578⟩,⟨(R u32 Z794 32),(R u98 Z1736 98),Z2654,Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3974,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1052,Z2025,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R Z2218 u111 111),Z3328⟩,⟨Z616,Z1428,Z2448,Z3641⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1796 u67 67) u97 97),Z2693,Z3873⟩⟩,⟨⟨⟨Z318,Z3995,Z318,Z318⟩,(R u18 Z1093 18),Z2055,(R Z3016 u126 126)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,Z1285,Z2240,Z3458⟩,⟨Z716,(R (R (R Z1496 u77 77) u95 95) u125 125),(R Z2484 u111 111),Z3719⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R (R u117 Z2751 117) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3937,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,(R Z967 u67 67),(R u34 Z1917 34),(R u127 Z2852 127)⟩,⟨⟨Z362,Z4025,Z362,Z362⟩,Z1167,(R Z2114 u97 97),(R Z3122 u123 123)⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,Z1341,Z2269,Z3540⟩,⟨Z779,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2623,Z3789⟩⟩,⟨⟨⟨Z194,Z3959,Z194,Z194⟩,(R u82 Z1000 82),(R Z2005 u111 111),Z2911⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,(R u32 Z1199 32),Z2170,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127)⟩,⟨⟨Z594,Z4165,Z594,Z594⟩,(R u32 Z1399 32),Z2345,Z3613⟩,⟨Z805,(R u98 Z1742 98),Z2665,Z3842⟩⟩,⟨⟨⟨Z275,Z3979,Z275,Z275⟩,(R u117 Z1059 117),Z2040,Z2965⟩,⟨⟨(R u65 Z452 65),Z4081,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1241,Z2223,Z3339⟩,⟨Z621,Z1440,(R (R Z2459 u47 47) u64 64),Z3668⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R u117 Z2729 117),Z3895⟩⟩,⟨⟨⟨Z328,Z4004,Z328,Z328⟩,(R u82 Z1107 82),Z2060,Z3091⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,(R u18 Z1297 18),Z2249,Z3465⟩,⟨(R Z720 u77 77),Z1500,(R Z2513 u53 53),Z3730⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z2768,(R Z3917 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3942,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u98 Z1937 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z378,Z4030,Z378,Z378⟩,(R Z1179 u95 95),(R u34 Z2125 34),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R (R Z1366 u31 31) u59 59),Z2275,Z3559⟩,⟨Z784,(R (R u32 Z1632 32) u64 64),(R Z2642 u123 123),Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3963,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R Z2010 u111 111),Z2922⟩,⟨⟨(R u1 Z411 1),Z4051,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1212,(R (R Z2193 u47 47) u59 59),(R (R Z3316 u96 96) u126 126)⟩,⟨Z601,(R u32 Z1406 32),(R u109 Z2359 109),Z3617⟩,⟨Z812,Z1763,Z2678,Z3860⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,(R u117 Z1069 117),Z2044,Z2978⟩,⟨⟨Z472,Z4091,Z472,Z472⟩,Z1267,Z2228,Z3395⟩,⟨Z671,Z1447,Z2475,Z3684⟩,⟨(R u18 Z890 18),(R u34 Z1815 34),(R u117 Z2736 117),Z3900⟩⟩,⟨⟨⟨Z335,Z4010,Z335,Z335⟩,(R u82 Z1119 82),Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z524,Z4117,Z524,Z524⟩,(R u18 Z1305 18),Z2254,Z3491⟩,⟨(R (R Z747 u31 31) u47 47),(R u32 Z1504 32),(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨Z926,(R u117 (R u109 Z1886 109) 117),(R u117 Z2789 117),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3928,(R u1 Z12 1),(R u1 Z12 1)⟩,Z941,(R u117 (R u109 Z1898 109) 117),(R u127 Z2840 127)⟩,⟨⟨Z346,(R Z4015 u126 126),Z346,Z346⟩,Z1135,(R u109 Z2096 109),Z3114⟩,⟨⟨Z531,(R Z4123 u126 126),Z531,Z531⟩,(R u82 Z1322 82),Z2259,Z3501⟩,⟨(R (R Z772 u77 77) u111 111),(R u32 Z1516 32),(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,(R u18 Z983 18),(R u98 Z1949 98),Z2903⟩,⟨⟨Z386,Z4036,Z386,Z386⟩,Z1186,(R u98 Z2151 98),(R u61 Z3186 61)⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,(R (R Z1389 u95 95) u123 123),(R (R u109 (R Z2327 u77 77) 109) u125 125),Z3572⟩,⟨(R u32 Z791 32),(R u34 Z1723 34),Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3970,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1026,Z2019,Z2948⟩,⟨⟨(R u1 Z424 1),Z4058,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,Z2205,Z3324⟩,⟨Z613,Z1418,(R Z2381 u126 126),Z3635⟩,⟨(R Z826 u96 96),Z1789,Z2690,Z3866⟩⟩,⟨⟨⟨Z315,Z3991,Z315,Z315⟩,(R u18 Z1082 18),Z2052,Z2995⟩,⟨⟨Z498,Z4103,Z498,Z498⟩,Z1277,Z2235,Z3445⟩,⟨Z710,(R u61 Z1466 61),Z2481,Z3704⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),(R (R u117 Z2747 117) u125 125),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3933,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,(R u34 Z1911 34),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨(R Z351 u67 67),Z4020,(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2103 109),(R Z3119 u123 123)⟩,⟨⟨Z542,Z4138,Z542,Z542⟩,(R u82 Z1329 82),Z2266,Z3525⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R (R Z1548 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,(R u82 Z997 82),(R (R Z1982 u47 47) u55 55),Z2908⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,(R u32 Z1191 32),(R u98 Z2160 98),Z3197⟩,⟨⟨Z588,Z4162,Z588,Z588⟩,Z1394,Z2342,Z3579⟩,⟨(R u32 Z796 32),(R u98 Z1737 98),Z2655,Z3830⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3975,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u117 Z1053 117),Z2028,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1236,(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨Z617,Z1429,Z2453,Z3644⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2696,Z3874⟩⟩,⟨⟨⟨Z319,Z3996,Z319,Z319⟩,(R u18 Z1094 18),Z2056,(R Z3017 u126 126)⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,Z1288,Z2241,Z3460⟩,⟨Z717,(R (R (R Z1497 u77 77) u95 95) u125 125),(R Z2485 u111 111),Z3721⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R (R u117 Z2752 117) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3938,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z969 u67 67),(R u34 Z1922 34),Z2859⟩,⟨⟨Z373,Z4026,Z373,Z373⟩,Z1171,Z2117,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z550,Z4142,Z550,Z550⟩,Z1349,Z2270,Z3542⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2624,Z3791⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3960 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1007 82),(R Z2006 u111 111),Z2912⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,(R u32 Z1200 32),Z2174,(R u127 Z3295 127)⟩,⟨⟨Z595,(R Z4166 u126 126),Z595,Z595⟩,(R u32 Z1400 32),(R Z2354 u45 45),Z3614⟩,⟨Z807,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3849⟩⟩,⟨⟨⟨Z287,(R Z3980 u126 126),Z287,Z287⟩,Z1063,Z2041,Z2966⟩,⟨⟨(R Z455 u77 77),Z4085,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1260,Z2224,Z3352⟩,⟨Z630,(R Z1441 u96 96),(R (R Z2460 u47 47) u64 64),Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R u117 Z2730 117),Z3896⟩⟩,⟨⟨⟨Z329,Z4005,Z329,Z329⟩,(R u82 Z1109 82),Z2064,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z520,(R Z4113 u126 126),Z520,Z520⟩,(R u18 Z1299 18),Z2250,Z3467⟩,⟨(R Z721 u77 77),(R u32 Z1501 32),(R u117 Z2525 117),Z3745⟩,⟨Z917,(R (R Z1877 u45 45) u53 53),(R Z2778 u53 53),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3943,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z973 18),(R u98 Z1942 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z380,Z4031,Z380,Z380⟩,(R Z1180 u95 95),(R u34 Z2128 34),(R u61 Z3182 61)⟩,⟨⟨(R Z559 u67 67),Z4148,(R Z559 u67 67),(R Z559 u67 67)⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2307 109),Z3560⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1663 1) 34),Z2643,Z3795⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3964,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),Z2011,(R u61 Z2931 61)⟩,⟨⟨(R u1 Z417 1),Z4053,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,(R (R Z2195 u47 47) u59 59),Z3317⟩,⟨Z606,(R u32 Z1407 32),(R u109 Z2362 109),Z3618⟩,⟨Z814,Z1768,Z2679,Z3861⟩⟩,⟨⟨⟨Z308,Z3984,Z308,Z308⟩,Z1070,Z2045,Z2981⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,Z1268,Z2229,Z3397⟩,⟨Z677,(R u61 Z1454 61),Z2476,Z3686⟩,⟨(R u18 Z894 18),(R u98 Z1826 98),(R u117 Z2738 117),Z3901⟩⟩,⟨⟨⟨Z336,Z4011,Z336,Z336⟩,(R u82 Z1120 82),(R Z2089 u45 45),Z3108⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,(R u18 Z1306 18),Z2255,Z3493⟩,⟨(R (R Z748 u31 31) u47 47),(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨Z935,(R u109 Z1887 109),Z2795,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3929,(R u1 Z14 1),(R u1 Z14 1)⟩,Z948,Z1905,(R u127 Z2841 127)⟩,⟨⟨(R Z347 u67 67),(R Z4016 u126 126),(R Z347 u67 67),(R Z347 u67 67)⟩,(R (R Z1151 u31 31) u55 55),(R u109 Z2097 109),Z3115⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,(R u82 Z1323 82),Z2261,Z3517⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1525,(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3950,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z984 18),(R u98 Z1950 98),Z2904⟩,⟨⟨Z389,Z4038,Z389,Z389⟩,(R u32 Z1187 32),(R u98 Z2152 98),(R u61 Z3187 61)⟩,⟨⟨Z572,Z4155,Z572,Z572⟩,(R (R Z1390 u95 95) u123 123),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3575⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),Z2652,Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3972,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1048 u53 53),Z2020,Z2958⟩,⟨⟨(R u1 Z426 1),Z4059,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1230 u96 96),Z2211,Z3325⟩,⟨Z614,Z1423,Z2435,Z3637⟩,⟨(R Z827 u96 96),(R (R Z1794 u67 67) u97 97),Z2691,Z3868⟩⟩,⟨⟨⟨Z316,Z3993,Z316,Z316⟩,(R u18 Z1083 18),Z2053,Z3001⟩,⟨⟨(R Z509 u66 66),Z4105,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,Z2236,Z3449⟩,⟨Z713,(R u61 Z1467 61),(R Z2482 u111 111),Z3706⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R u117 Z2748 117) u125 125),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3934,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z964 u67 67),(R u34 Z1912 34),(R u127 Z2849 127)⟩,⟨⟨(R Z352 u67 67),Z4022,(R Z352 u67 67),(R Z352 u67 67)⟩,Z1158,Z2106,(R Z3120 u123 123)⟩,⟨⟨Z544,Z4139,Z544,Z544⟩,(R u82 Z1331 82),Z2267,Z3536⟩,⟨Z777,(R (R Z1552 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3957,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z998 82),(R (R Z1983 u47 47) u55 55),Z2909⟩,⟨⟨Z402,Z4043,Z402,Z402⟩,Z1192,(R u98 Z2161 98),(R Z3203 u64 64)⟩,⟨⟨Z590,Z4163,Z590,Z590⟩,(R u32 Z1395 32),Z2343,Z3582⟩,⟨(R u32 Z797 32),(R u98 Z1739 98),Z2656,Z3831⟩⟩,⟨⟨⟨Z249,Z3977,Z249,Z249⟩,Z1057,Z2031,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z4064 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1238,(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨Z619,Z1430,(R (R Z2456 u47 47) u64 64),Z3661⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2697,Z3875⟩⟩,⟨⟨⟨Z320,Z4000,Z320,Z320⟩,(R u18 Z1095 18),Z2057,Z3071⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,(R u18 Z1290 18),Z2242,Z3463⟩,⟨(R Z718 u77 77),(R (R Z1498 u77 77) u125 125),(R Z2486 u111 111),Z3722⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2753,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3939 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u98 Z1932 98),Z2871⟩,⟨⟨Z374,Z4027,Z374,Z374⟩,(R Z1176 u95 95),(R u34 Z2119 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,(R (R Z1363 u31 31) u59 59),Z2271,Z3543⟩,⟨Z782,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2636,Z3792⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3961,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1008 82),(R Z2008 u111 111),(R u61 Z2918 61)⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,(R u32 Z1202 32),Z2179,(R u127 Z3296 127)⟩,⟨⟨Z596,(R Z4167 u126 126),Z596,Z596⟩,(R u32 Z1401 32),(R u109 Z2356 109),Z3615⟩,⟨Z808,Z1746,Z2671,Z3854⟩⟩,⟨⟨⟨Z288,Z3981,Z288,Z288⟩,(R u117 Z1064 117),Z2042,Z2969⟩,⟨⟨Z460,Z4087,Z460,Z460⟩,Z1262,Z2226,Z3359⟩,⟨Z632,(R Z1442 u96 96),Z2473,Z3680⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R u117 Z2732 117),Z3897⟩⟩,⟨⟨⟨Z330,Z4006,Z330,Z330⟩,(R u82 Z1113 82),Z2067,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z521,Z4115,Z521,Z521⟩,(R u18 Z1302 18),Z2252,Z3488⟩,⟨Z724,(R u32 Z1502 32),(R Z2538 u97 97),Z3756⟩,⟨Z922,(R u109 Z1880 109),(R u117 Z2782 117),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),(R u98 Z1943 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z382,Z4032,Z382,Z382⟩,(R Z1181 u95 95),(R u34 Z2134 34),(R u61 Z3183 61)⟩,⟨⟨(R Z560 u67 67),Z4150,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1370,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3561⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3799⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3965,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),Z2013,Z2932⟩,⟨⟨(R u1 Z420 1),Z4054,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1215,(R (R Z2196 u47 47) u59 59),Z3318⟩,⟨Z607,(R u32 Z1411 32),(R u109 Z2364 109),Z3619⟩,⟨Z816,Z1777,Z2680,Z3863⟩⟩,⟨⟨⟨Z309,Z3985,Z309,Z309⟩,Z1076,Z2046,Z2989⟩,⟨⟨Z486,Z4097,Z486,Z486⟩,Z1271,Z2230,Z3399⟩,⟨Z680,(R u61 Z1456 61),Z2477,Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R u117 Z2739 117),Z3902⟩⟩,⟨⟨⟨Z340,Z4012,Z340,Z340⟩,(R u82 Z1121 82),(R u109 Z2091 109),Z3110⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,Z1311,Z2256,Z3495⟩,⟨(R (R Z749 u31 31) u47 47),(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨Z936,(R u117 (R u109 Z1892 109) 117),(R Z2805 u126 126),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3931,(R u1 Z16 1),(R u1 Z16 1)⟩,Z950,(R u34 Z1906 34),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨(R Z348 u67 67),Z4017,(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1153 u31 31) u55 55),Z2100,Z3116⟩,⟨⟨Z539,Z4135,Z539,Z539⟩,(R u82 Z1325 82),Z2262,Z3521⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1532,Z2594,Z3769⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3952,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z985 18),Z1958,Z2906⟩,⟨⟨Z392,Z4039,Z392,Z392⟩,Z1189,(R u98 Z2154 98),Z3195⟩,⟨⟨Z574,Z4156,Z574,Z574⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3577⟩,⟨(R u32 Z793 32),(R u98 Z1735 98),Z2653,Z3828⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3973,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,Z2021,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4061,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1234 u96 96),(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨Z615,Z1424,Z2446,Z3639⟩,⟨(R Z829 u96 96),(R (R Z1795 u67 67) u97 97),Z2692,Z3872⟩⟩,⟨⟨⟨Z317,Z3994,Z317,Z317⟩,(R u18 Z1087 18),Z2054,(R Z3013 u126 126)⟩,⟨⟨(R Z510 u66 66),Z4106,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1282,Z2239,Z3452⟩,⟨Z715,(R (R Z1495 u95 95) u125 125),(R Z2483 u111 111),Z3716⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R (R u117 Z2750 117) u125 125),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u67 67),(R u34 Z1916 34),(R u127 Z2850 127)⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,Z1161,(R u109 Z2109 109),(R Z3121 u123 123)⟩,⟨⟨Z545,(R Z4140 u126 126),Z545,Z545⟩,(R u82 Z1332 82),Z2268,Z3539⟩,⟨Z778,(R u32 Z1617 32),(R (R Z2620 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3958,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z999 82),(R (R Z1984 u47 47) u55 55),Z2910⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,(R u32 Z1197 32),Z2166,(R u127 Z3250 127)⟩,⟨⟨Z593,(R Z4164 u126 126),Z593,Z593⟩,Z1397,Z2344,Z3602⟩,⟨Z804,(R u98 Z1740 98),Z2664,Z3832⟩⟩,⟨⟨⟨Z262,Z3978,Z262,Z262⟩,(R u117 Z1058 117),Z2039,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1239,(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨Z620,Z1436,(R (R Z2458 u47 47) u64 64),Z3665⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1803 34),Z2699,Z3881⟩⟩,⟨⟨⟨Z321,Z4002,Z321,Z321⟩,(R u82 Z1103 82),Z2058,Z3085⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,(R u18 Z1293 18),Z2243,Z3464⟩,⟨(R Z719 u77 77),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2488,Z3724⟩,⟨(R u82 Z914 82),Z1850,Z2767,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3940,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z971 18),(R u98 Z1936 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z377,Z4028,Z377,Z377⟩,(R Z1177 u95 95),(R u34 Z2122 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,(R (R Z1364 u31 31) u59 59),Z2273,Z3553⟩,⟨(R u32 Z783 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2641 u123 123),Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3962,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),(R Z2009 u111 111),(R u61 Z2919 61)⟩,⟨⟨(R u1 Z408 1),(R Z4049 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1211,(R (R Z2191 u47 47) u59 59),(R u127 Z3298 127)⟩,⟨Z597,Z1404,(R u109 Z2357 109),Z3616⟩,⟨Z810,Z1751,Z2673,Z3858⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3982,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u117 Z1065 117),Z2043,Z2977⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,Z1265,Z2227,Z3388⟩,⟨(R Z643 u45 45),(R Z1446 u96 96),Z2474,Z3683⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),(R u117 Z2733 117),Z3899⟩⟩,⟨⟨⟨Z334,Z4009,Z334,Z334⟩,(R u82 Z1115 82),Z2068,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,(R u18 Z1303 18),Z2253,Z3489⟩,⟨Z735,(R u32 Z1503 32),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨Z924,(R u117 Z1881 117),(R u117 Z2783 117),Z3920⟩⟩⟩,⟨⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u18 Z981 18),(R u98 Z1944 98),Z2898⟩,⟨⟨Z383,(R Z4033 u126 126),Z383,Z383⟩,Z1182,(R u98 Z2145 98),(R u61 Z3184 61)⟩,⟨⟨(R Z562 u67 67),(R Z4151 u126 126),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1381,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3564⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),(R Z2645 u123 123),Z3800⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3967,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1021,Z2014,Z2946⟩,⟨⟨(R u1 Z421 1),Z4056,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1218,Z2198,Z3319⟩,⟨Z610,(R u32 Z1412 32),Z2368,Z3620⟩,⟨Z818,Z1778,Z2681,Z3864⟩⟩,⟨⟨⟨Z310,Z3986,Z310,Z310⟩,(R u18 Z1077 18),Z2047,Z2990⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,Z1273,Z2231,Z3434⟩,⟨Z694,(R u61 Z1457 61),Z2478,Z3697⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),(R u117 Z2742 117),Z3904⟩⟩,⟨⟨⟨Z341,Z4013,Z341,Z341⟩,Z1126,Z2093,Z3111⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,(R u82 Z1316 82),Z2257,Z3496⟩,⟨(R (R Z750 u31 31) u47 47),(R u32 Z1514 32),(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨Z937,(R u109 Z1893 109),(R u127 (R u117 Z2834 117) 127),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
