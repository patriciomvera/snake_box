import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685058197) (lf 136904835915977) (lf 9518817198302440800262)) (node (lf 7674638256168252850316) (lf 4228341815) (lf 2039929) (lf 7674638256168252850316)) (node (lf 18144022470681) (lf 4058707078566841466894) (lf 10200793112) (lf 18144022470681)) (node (lf 94569476931722) (lf 14564384969) (lf 131953073193006) (lf 94569476931722))) (node (node (lf 7305658333200028598407) (lf 100617260679318) (lf 16175177901) (lf 7305658333200028598407)) (node (lf 17044108140551) (lf 106115490054304) (lf 1941725) (lf 17044108140551)) (node (lf 106113677861009) (lf 132505178595529) (lf 95667980976156) (lf 106113677861009)) (node (lf 4058562945784431820814) (lf 423388948615217178) (lf 737338) (lf 4058562945784431820814))) (node (node (lf 112709673787531) (lf 106115288703129) (lf 4722875450107926216784) (lf 112709673787531)) (node (lf 119307817394327) (lf 127007486173319) (lf 778303) (lf 119307817394327)) (node (lf 1482921) (lf 14363033811) (lf 12885426206) (lf 1482921)) (node (lf 97318524526737) (lf 14832836817) (lf 13825163342) (lf 97318524526737))) (node (node (lf 113811198697607) (lf 1548349) (lf 13724918087123332661300) (lf 113811198697607)) (node (lf 1286173) (lf 58829979639883) (lf 85771570872336) (lf 1286173)) (node (lf 8486285992611741450374) (lf 1761367) (lf 15435874339) (lf 8486285992611741450374)) (node (lf 8855234388183685070992) (lf 4353927054535982596166) (lf 16643981402) (lf 8855234388183685070992)))) (node (node (node (lf 1204363) (lf 65424767508503) (lf 132506789159081) (lf 1204363)) (node (lf 10403094675) (lf 4228309023) (lf 136905641238713) (lf 10403094675)) (node (lf 35736342749209) (lf 113813078204559) (lf 10201022488) (lf 35736342749209)) (node (lf 15906218155) (lf 136903762043033) (lf 105565330604086) (lf 15906218155))) (node (node (lf 900812294115631238) (lf 66524816023607) (lf 7584211051) (lf 900812294115631238)) (node (lf 47832447049751) (lf 1679561) (lf 16443482301) (lf 47832447049751)) (node (lf 864779649611399312) (lf 132505178595473) (lf 113260167282716) (lf 864779649611399312)) (node (lf 97318524477583) (lf 14832803997) (lf 933946) (lf 97318524477583))) (node (node (lf 918828891648401546) (lf 136902151184553) (lf 132507057660081) (lf 918828891648401546)) (node (lf 7969822190145161576596) (lf 1035945575462789254) (lf 8657969217) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 7852433491) (lf 15435874334) (lf 56628540203047)) (node (lf 132503030849705) (lf 14765719760) (lf 13825359950) (lf 132503030849705))) (node (node (lf 114908697059469) (lf 106115557138589) (lf 136355885252788) (lf 114908697059469)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 100065222246416) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 4353854987594686316566) (lf 933923) (lf 12416524455)) (node (lf 1466419) (lf 128108608413863) (lf 131956831289446) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 4353710854812276670486) (lf 1117020816129196200) (lf 2617368583)) (node (lf 14161436819) (lf 4722659250934311747616) (lf 136905574121656) (lf 14161436819)) (node (lf 35736342732817) (lf 114363102445710) (lf 10201284632) (lf 35736342732817)) (node (lf 12684992653) (lf 16711885001) (lf 126456051843126) (lf 12684992653))) (node (node (lf 13624254603) (lf 101717107974297) (lf 7449960551) (lf 13624254603)) (node (lf 118209782145171) (lf 1630279) (lf 1056879) (lf 118209782145171)) (node (lf 1400995) (lf 16174948553) (lf 10469851164) (lf 1400995)) (node (lf 96768768655502) (lf 14832803997) (lf 12885639232) (lf 96768768655502))) (node (node (lf 43432789811215) (lf 9150449853405433594024) (lf 132506990543024) (lf 43432789811215)) (node (lf 1269787) (lf 14564335817) (lf 3326245) (lf 1269787)) (node (lf 100616656707719) (lf 14295916693) (lf 16643981342) (lf 100616656707719)) (node (lf 106114751766673) (lf 14497218720) (lf 14362165334) (lf 106114751766673))) (node (node (lf 114910844559503) (lf 12953559197) (lf 8121147447) (lf 114910844559503)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 117657408552976) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 118761685926086) (lf 100067235512366) (lf 15637815465)) (node (lf 98968060313746) (lf 1044962122311188646) (lf 933994) (lf 98968060313746)))) (node (node (node (lf 13355835527) (lf 101167352135846) (lf 495455339819909162) (lf 13355835527)) (node (lf 954862087250813074) (lf 106115557171361) (lf 1121530463204868280) (lf 954862087250813074)) (node (lf 10805813401) (lf 14027448525) (lf 10201481240) (lf 10805813401)) (node (lf 61026049810471) (lf 9150562459341049888920) (lf 136351656640566) (lf 61026049810471))) (node (node (lf 13624369291) (lf 136902151184567) (lf 7449927727) (lf 13624369291)) (node (lf 963870386017198226) (lf 113812943986823) (lf 974943) (lf 963870386017198226)) (node (lf 1384611) (lf 8855378520966094717072) (lf 1335326) (lf 1384611)) (node (lf 62126769446959) (lf 6376087583) (lf 12885835840) (lf 62126769446959))) (node (node (lf 113809185431691) (lf 279256166205636650) (lf 531488535422451762) (lf 113809185431691)) (node (lf 50031738740763) (lf 14564270217) (lf 3342709) (lf 50031738740763)) (node (lf 127005338427527) (lf 16443482325) (lf 12886237248) (lf 127005338427527)) (node (lf 132504104607913) (lf 1859746) (lf 15435874394) (lf 132504104607913))) (node (node (lf 114910844559497) (lf 4362592315) (lf 7986798679) (lf 114910844559497)) (node (lf 3468267126628559306766) (lf 8707854109071898132620) (lf 131951059927056) (lf 3468267126628559306766)) (node (lf 1400875) (lf 1777753) (lf 117659421818926) (lf 1400875)) (node (lf 16443154611) (lf 66528037642343) (lf 16643981426) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 136904835915945) (lf 1138823)) (node (lf 7674638256168252850312) (lf 4228341807) (lf 4722911483303528431672) (lf 7674638256168252850312)) (node (lf 18144022470673) (lf 4058707078016750108686) (lf 10939990040) (lf 18144022470673)) (node (lf 95668988559498) (lf 16711885015) (lf 11677876270) (lf 95668988559498))) (node (node (lf 110511187435657) (lf 1515577) (lf 132507057627309) (lf 110511187435657)) (node (lf 30238650343447) (lf 106115489988768) (lf 1941693) (lf 30238650343447)) (node (lf 10805780625) (lf 114912858284177) (lf 100066027552796) (lf 10805780625)) (node (lf 4058562945234340462606) (lf 423388398255423514) (lf 15435874362) (lf 4058562945234340462606))) (node (node (lf 112710479126669) (lf 136902151184565) (lf 4722875450107657584688) (lf 112710479126669)) (node (lf 119309428007061) (lf 127008023044231) (lf 576525630872207422) (lf 119309428007061)) (node (lf 1482925) (lf 117661972979858) (lf 13825064990) (lf 1482925)) (node (lf 132503030849709) (lf 14832836769) (lf 126457662455886) (lf 132503030849709))) (node (node (lf 783705509597364358) (lf 35738222026805) (lf 16712114389) (lf 783705509597364358)) (node (lf 103914386186381) (lf 113813212455051) (lf 9663922192) (lf 103914386186381)) (node (lf 8486322021408760414342) (lf 4353854988144777773126) (lf 15436374118) (lf 8486322021408760414342)) (node (lf 8855301943827497320592) (lf 4353927054535982596134) (lf 15435874405) (lf 8855301943827497320592)))) (node (node (node (lf 1335435) (lf 4353710855362368127014) (lf 136904835670185) (lf 1335435)) (node (lf 12013707411) (lf 4228243487) (lf 136905641107641) (lf 12013707411)) (node (lf 35736342749201) (lf 114363102478534) (lf 105563317338136) (lf 35736342749201)) (node (lf 12685025453) (lf 16711885013) (lf 113261912113206) (lf 12685025453))) (node (node (lf 5033517067) (lf 66524279136281) (lf 7584211047) (lf 5033517067)) (node (lf 100615582834835) (lf 1745097) (lf 15906611389) (lf 100615582834835)) (node (lf 319523) (lf 16174948557) (lf 117658213859356) (lf 319523)) (node (lf 96218744414351) (lf 1810637) (lf 16643981370) (lf 96218744414351))) (node (node (lf 918828892453707914) (lf 136902151184537) (lf 132506789224625) (lf 918828892453707914)) (node (lf 7969822186296669536392) (lf 14027399367) (lf 3326211) (lf 7969822186296669536392)) (node (lf 88859811120682653817520134) (lf 14564368595) (lf 868382) (lf 88859811120682653817520134)) (node (lf 106114751783057) (lf 120960776274080) (lf 136353267253326) (lf 106114751783057))) (node (node (lf 88520417992841) (lf 12953559221) (lf 8121147507) (lf 88520417992841)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 9664151568) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 119311441748119) (lf 1335410) (lf 15637749927)) (node (lf 63225878470707) (lf 127558852821190) (lf 15435972710) (lf 63225878470707)))) (node (node (node (lf 9597689991) (lf 101717107859607) (lf 1117024664621220008) (lf 9597689991)) (node (lf 7748434236364146507923) (lf 4722659250934311682080) (lf 136905573990584) (lf 7748434236364146507923)) (node (lf 35736342700049) (lf 113813011087502) (lf 126454038577176) (lf 35736342700049)) (node (lf 15906349229) (lf 14564270233) (lf 12214681654) (lf 15906349229))) (node (node (lf 10403045515) (lf 136901614297269) (lf 7449960527) (lf 10403045515)) (node (lf 118209782145159) (lf 56630687948871) (lf 1056863) (lf 118209782145159)) (node (lf 1466531) (lf 14027399313) (lf 131951865233436) (lf 1466531)) (node (lf 96218677297294) (lf 14832738461) (lf 126456722931776) (lf 96218677297294))) (node (node (lf 43433863553039) (lf 9150418326558640242840) (lf 132506722107568) (lf 43433863553039)) (node (lf 32437673631771) (lf 15638077641) (lf 3162407) (lf 32437673631771)) (node (lf 127005875314855) (lf 14832836821) (lf 11678277678) (lf 127005875314855)) (node (lf 132504104607917) (lf 120960776274080) (lf 131955757547606) (lf 132504104607917))) (node (node (lf 114908697043081) (lf 12685058205) (lf 7986896999) (lf 114908697043081)) (node (lf 2287540397372235497486) (lf 14027432077) (lf 9664413712) (lf 2287540397372235497486)) (node (lf 12416524425) (lf 118761685926038) (lf 11677417518) (lf 12416524425)) (node (lf 12416622771) (lf 127558852591782) (lf 16643981418) (lf 12416622771)))) (node (node (node (lf 11208417415) (lf 101167352135830) (lf 495454789460115498) (lf 11208417415)) (node (lf 954862087519248530) (lf 106115557105825) (lf 2007277) (lf 954862087519248530)) (node (lf 106113677893777) (lf 132505178595533) (lf 136349643374616) (lf 106113677893777)) (node (lf 61026049777679) (lf 50033349713947) (lf 12885426234) (lf 61026049777679))) (node (node (lf 13624500363) (lf 101717107875993) (lf 7449731119) (lf 13624500363)) (node (lf 963870386017198214) (lf 127008023060679) (lf 974911) (lf 963870386017198214)) (node (lf 1417379) (lf 1728595) (lf 11677319198) (lf 1417379)) (node (lf 62125695688721) (lf 6376054863) (lf 136352327729216) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 279256166205636634) (lf 531488535422320690) (lf 96216999387271)) (node (lf 10470252690) (lf 15638012041) (lf 3342711) (lf 10470252690)) (node (lf 127005875298439) (lf 14832803989) (lf 13825761358) (lf 127005875298439)) (node (lf 132503030800529) (lf 827491) (lf 868442) (lf 132503030800529))) (node (node (lf 114910844690577) (lf 4362592311) (lf 7986798647) (lf 114910844690577)) (node (lf 3468267126628559273998) (lf 1695823) (lf 9664610320) (lf 3468267126628559273998)) (node (lf 58827831894059) (lf 66526426882073) (lf 11677679662) (lf 58827831894059)) (node (lf 12685090997) (lf 136905372803303) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 136905372803273) (lf 1204359)) (node (lf 7674638256168252833928) (lf 4228341791) (lf 4722911483302723125304) (lf 7674638256168252833928)) (node (lf 35736342749213) (lf 114912858300615) (lf 95667712540696) (lf 35736342749213)) (node (lf 11879686315) (lf 14564384921) (lf 136351119769646) (lf 11879686315))) (node (node (lf 110512261243017) (lf 35737953558569) (lf 15906480301) (lf 110512261243017)) (node (lf 47830836387863) (lf 106115221553312) (lf 16443613405) (lf 47830836387863)) (node (lf 12953329817) (lf 16174948559) (lf 10469457948) (lf 12953329817)) (node (lf 97318524510375) (lf 1810525) (lf 868410) (lf 97318524510375))) (node (node (lf 774704907479523466) (lf 136901614280857) (lf 132507057856721) (lf 774704907479523466)) (node (lf 101715631349897) (lf 963883583378350214) (lf 8658034801) (lf 101715631349897)) (node (lf 98967590600866) (lf 14228807826) (lf 14362001438) (lf 98967590600866)) (node (lf 106114751783081) (lf 14832771233) (lf 13825294414) (lf 106114751783081))) (node (node (lf 927820697673220230) (lf 35738222026797) (lf 16712114357) (lf 927820697673220230)) (node (lf 121506572230797) (lf 13826097355) (lf 10939924496) (lf 121506572230797)) (node (lf 3825541159) (lf 4353854988144777773078) (lf 1335402) (lf 3825541159)) (node (lf 8855301943827497287824) (lf 4353927054535982366758) (lf 16643981413) (lf 8855301943827497287824)))) (node (node (node (lf 1335443) (lf 4353710855362368126998) (lf 1117024664621465768) (lf 1335443)) (node (lf 12013723795) (lf 1581121) (lf 136904835801273) (lf 12013723795)) (node (lf 18143888220177) (lf 936862535504150670) (lf 113259898847256) (lf 18143888220177)) (node (lf 11879686285) (lf 14564368537) (lf 117659958689846) (lf 11879686285))) (node (node (lf 9597722763) (lf 66524816023577) (lf 7584211023) (lf 9597722763)) (node (lf 100615582834823) (lf 1745101) (lf 134156258083004) (lf 100615582834823)) (node (lf 811043) (lf 14027432081) (lf 10469720092) (lf 811043)) (node (lf 96768768688294) (lf 14832738461) (lf 113262583201856) (lf 96768768688294))) (node (node (lf 1171471) (lf 136901614182553) (lf 132506990739664) (lf 1171471)) (node (lf 7969822190145161576584) (lf 14564270279) (lf 3350935) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 14832804051) (lf 16107044894) (lf 100617059377319)) (node (lf 132504104607919) (lf 14765719712) (lf 14362034262) (lf 132504104607919))) (node (node (lf 97317584773263) (lf 106115557073053) (lf 8121147495) (lf 97317584773263)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 105562780467216) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 119311441649815) (lf 16643981347) (lf 12416589993)) (node (lf 100617462112403) (lf 127558852821158) (lf 136354877866086) (lf 100617462112403)))) (node (node (node (lf 10134610055) (lf 100617327796375) (lf 495455339820105802) (lf 10134610055)) (node (lf 99516339626131) (lf 4722659250934043246624) (lf 1121530463204868280) (lf 99516339626131)) (node (lf 88521223381137) (lf 1712209) (lf 10201415704) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 16711884953) (lf 131953610063926) (lf 8707709976289488486540))) (node (node (lf 11476787339) (lf 106115288719529) (lf 7449960495) (lf 11476787339)) (node (lf 819738705199775878) (lf 118211393167559) (lf 1056831) (lf 819738705199775878)) (node (lf 1859747) (lf 132505178546321) (lf 10469916700) (lf 1859747)) (node (lf 1450033) (lf 6376087639) (lf 12885770304) (lf 1450033))) (node (node (lf 43433863667727) (lf 9150449853405299277976) (lf 1085497268139327664) (lf 43433863667727)) (node (lf 50029859676187) (lf 14027399305) (lf 3350935) (lf 50029859676187)) (node (lf 100617059360903) (lf 16443449557) (lf 12215148598) (lf 100617059360903)) (node (lf 132503030833297) (lf 63229100089443) (lf 14362230870) (lf 132503030833297))) (node (node (lf 97317584773261) (lf 12684992669) (lf 7986896983) (lf 97317584773261)) (node (lf 3468132018089646800910) (lf 15906611405) (lf 126453501706256) (lf 3468132018089646800910)) (node (lf 15637881001) (lf 118761685827734) (lf 105564793733166) (lf 15637881001)) (node (lf 12685058227) (lf 127008761233574) (lf 16107061360) (lf 12685058227)))) (node (node (node (lf 13355901063) (lf 828762948696850582) (lf 1941613) (lf 13355901063)) (node (lf 1237015) (lf 106115288670369) (lf 2007261) (lf 1237015)) (node (lf 10805813393) (lf 114912858316945) (lf 10469228572) (lf 10805813393)) (node (lf 4058562945784431853606) (lf 423388948615282762) (lf 13825065018) (lf 4058562945784431853606))) (node (node (lf 7453250302387237781643) (lf 136901614297257) (lf 1974385) (lf 7453250302387237781643)) (node (lf 963870385950048390) (lf 127008023109831) (lf 909407) (lf 963870385950048390)) (node (lf 1482915) (lf 63228026216531) (lf 12214255646) (lf 1482915)) (node (lf 62126769446929) (lf 6376054815) (lf 933955) (lf 62126769446929))) (node (node (lf 113811198713999) (lf 279256166205571098) (lf 531487984525656114) (lf 113811198713999)) (node (lf 10470252682) (lf 8560262142083443769480) (lf 3187075) (lf 10470252682)) (node (lf 6715398561535624495238) (lf 16443416725) (lf 14362632278) (lf 6715398561535624495238)) (node (lf 132504104607889) (lf 958565) (lf 16107044954) (lf 132504104607889))) (node (node (lf 6493974569610265067656) (lf 4362592303) (lf 7986667575) (lf 6493974569610265067656)) (node (lf 3468267126078467915790) (lf 4058707078566841499718) (lf 136349106503696) (lf 3468267126078467915790)) (node (lf 96218878664843) (lf 14564384981) (lf 126455514972206) (lf 96218878664843)) (node (lf 12416622741) (lf 132506789404873) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 136905372803241) (lf 1335431)) (node (lf 10134659219) (lf 4228309039) (lf 136905641238745) (lf 10134659219)) (node (lf 18144022437905) (lf 114912858267791) (lf 100065759117336) (lf 18144022437905)) (node (lf 12684992683) (lf 136903762043081) (lf 12214288438) (lf 12684992683))) (node (node (lf 756688309946753158) (lf 35737953558553) (lf 131957301805228) (lf 756688309946753158)) (node (lf 47832447000599) (lf 811075) (lf 16443613373) (lf 47832447000599)) (node (lf 12953329809) (lf 14027448465) (lf 105563585773596) (lf 12953329809)) (node (lf 97318524510351) (lf 1810645) (lf 16107044922) (lf 97318524510351))) (node (node (lf 918820095555379338) (lf 106115288604825) (lf 132507057856689) (lf 918820095555379338)) (node (lf 119309428072601) (lf 1035941177416278150) (lf 8658034753) (lf 119309428072601)) (node (lf 1368103) (lf 14363025554) (lf 737310) (lf 1368103)) (node (lf 97318524493969) (lf 14564335777) (lf 131955220676686) (lf 97318524493969))) (node (node (lf 1187857) (lf 35738222026781) (lf 16443416757) (lf 1187857)) (node (lf 121508719730837) (lf 13691871370) (lf 95667175669776) (lf 121508719730837)) (node (lf 11879653543) (lf 4353854988144777674774) (lf 16107462768) (lf 11879653543)) (node (lf 8855301943827363070096) (lf 4353927053985891008550) (lf 15435907174) (lf 8855301943827363070096)))) (node (node (node (lf 89070240874630) (lf 4353710855362368028694) (lf 1080992019110232232) (lf 89070240874630)) (node (lf 14161207443) (lf 2398355985748246003744) (lf 136905574121688) (lf 14161207443)) (node (lf 35736342732825) (lf 114363102478478) (lf 117657945423896) (lf 35736342732825)) (node (lf 15906250925) (lf 136903762026649) (lf 12214550582) (lf 15906250925))) (node (node (lf 10403029131) (lf 106115288719541) (lf 7584210991) (lf 10403029131)) (node (lf 118209782161559) (lf 14228750536) (lf 1056887) (lf 118209782161559)) (node (lf 1368227) (lf 132505178579089) (lf 126454307012636) (lf 1368227)) (node (lf 96768768688270) (lf 1810589) (lf 117660629778496) (lf 96768768688270))) (node (node (lf 25840603766799) (lf 7084382990303170461848) (lf 132506990739632) (lf 25840603766799)) (node (lf 7969822190145161560200) (lf 15638012103) (lf 3178789) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 16443416787) (lf 933918) (lf 127005338443943)) (node (lf 132503030849681) (lf 14765654176) (lf 126458199326806) (lf 132503030849681))) (node (node (lf 114909770817679) (lf 12953559213) (lf 8121147479) (lf 114909770817679)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 113259361976336) (lf 8117414155484147122316)) (node (lf 11879653513) (lf 118211661586583) (lf 16644333688) (lf 11879653513)) (node (lf 100067639189666) (lf 1044962122311188646) (lf 16107044970) (lf 100067639189666)))) (node (node (node (lf 11208351879) (lf 828762948696850582) (lf 495455339820105770) (lf 11208351879)) (node (lf 117110136316053) (lf 106115557171377) (lf 136904768684216) (lf 117110136316053)) (node (lf 106113677893785) (lf 62127843434513) (lf 131951596797976) (lf 106113677893785)) (node (lf 1433647) (lf 136903761928345) (lf 12214747190) (lf 1433647))) (node (node (lf 13624270987) (lf 106115288719513) (lf 7449927759) (lf 13624270987)) (node (lf 963853893275631750) (lf 127007486189767) (lf 974959) (lf 963853893275631750)) (node (lf 10773348927599370633250) (lf 16174948497) (lf 136349911810076) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 6376087631) (lf 131954281152576) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 2287666513556575436826) (lf 531488535422451794) (lf 96216999387275)) (node (lf 50031738724379) (lf 15638143177) (lf 3162467) (lf 50031738724379)) (node (lf 127005875364007) (lf 14564368533) (lf 1335354) (lf 127005875364007)) (node (lf 106114751733905) (lf 106993846205060452603936802) (lf 136353804124246) (lf 106114751733905))) (node (node (lf 114909770817677) (lf 864795044384964764) (lf 7986896951) (lf 114909770817677)) (node (lf 3468267126628559306774) (lf 15906480269) (lf 9664544784) (lf 3468267126628559306774)) (node (lf 15637749897) (lf 118211594469526) (lf 113261375242286) (lf 15637749897)) (node (lf 12148170901) (lf 1908841) (lf 136355548954736) (lf 12148170901)))) (node (node (node (lf 13356032135) (lf 101167352037526) (lf 16175177933) (lf 13356032135)) (node (lf 17044108140563) (lf 106115490054320) (lf 2007229) (lf 17044108140563)) (node (lf 12953329821) (lf 14027448521) (lf 10940022812) (lf 12953329821)) (node (lf 4058562945784431853582) (lf 423388948615282714) (lf 14362001466) (lf 4058562945784431853582))) (node (node (lf 86321394720907) (lf 136901614297241) (lf 70926084186161) (lf 86321394720907)) (node (lf 101715631349911) (lf 118211393151111) (lf 909375) (lf 101715631349911)) (node (lf 1417385) (lf 118211795902611) (lf 475166) (lf 1417385)) (node (lf 106114751783085) (lf 6375989279) (lf 117661569302606) (lf 106114751783085))) (node (node (lf 113811198697611) (lf 279255615845777434) (lf 2007157) (lf 113811198697611)) (node (lf 10403070090) (lf 1663051) (lf 83572547584016) (lf 10403070090)) (node (lf 8486322024707362447522) (lf 9003002018649834406036) (lf 1335386) (lf 8486322024707362447522)) (node (lf 7084346957107568115856) (lf 1892455) (lf 933978) (lf 7084346957107568115856))) (node (node (lf 7674566190327676371080) (lf 4362592287) (lf 113038991888536552793096246) (lf 7674566190327676371080)) (node (lf 1318945) (lf 4058707078566841499662) (lf 85772107743256) (lf 1318945)) (node (lf 95669055742114) (lf 136903762043093) (lf 11677810734) (lf 95669055742114)) (node (lf 16443187381) (lf 132506789404841) (lf 16443187381) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17ee0dd81bd0ae9 0x17ec27381b909d9 0x10ac21685c28bf7 0x17fe16882ae8bfb) (w 0x180618982cb061d 0x15f2301c46d07c1 0x1602302c5e9085e 0x1816302842b0872)) (q (w 0xa52303c04f033d 0x6f414a4609836e 0x9f413d85708c17 0x183e0de84428c1b) (w 0x18462ec80d90b45 0x86a309c27f01f5 0x13c27a461582d2 0x186621584c28c2f))) (q (q (w 0x186e13d82290415 0x104a30ec14707c5 0x54188461f82d6 0x188e17485fe8c43) (w 0xc8c15746258622 0x5240ce431d863a 0x189e0dc82948647 0x18a62c482890a81)) (q (w 0x18ae13c827b0b0d 0x18b6236846f0b9d 0x18be21484310bd1 0x18b42f684790bad) (w 0x18c606c80f88c5b 0x1642312c6250625 0x17b2319c46d08e2 0x18ce319859908f6)))) (q (q (q (w 0xc4231ac17b033d 0xfa42084637864e 0xb8c1854639859e 0x18f60dc819c8c77) (w 0x18fe16582d106e9 0x12121f2c3f907c9 0x28c07d464187f2 0x19160ab83ec8c87)) (q (w 0x15d42c485b307f6 0x125a323c5bb0b6e 0xc941e846498712 0x19362ae800e8c97) (w 0xa92327c2790525 0xcc41e8465183b2 0x19561da85468ca7 0x3a32bc2810a7d))) (q (q (w 0x1564007455f8abe 0x155e2ab800e8ab3 0xeac1d3831f055d 0x196e1e683d10cb3) (w 0xf3a32ec2bd0615 0xe3415783ab0632 0xaba32fc65b0726 0x198e1d58661874e)) (q (w 0x6b2332c1eb0a79 0xeec2e6466782ae 0x2406d4669876e 0xc6415740db81ba) (w 0x150c1de85be81bb 0xa142a046698cd2 0x1554007466b84f2 0x19b60df82a28aab))))) (q (q (q (q (w 0x55c110466f84de 0x19ce1c484928ce3 0x51233ac1bf0289 0x11c42a8455d8aba) (w 0x4dc26684d08cef 0x13460e28674899b 0x19d609781330441 0x15d233cc41f0899)) (q (w 0x11ac2dc467b850e 0x11d42dc467d8b76 0x73414f467f8b5e 0x1a0e19886628d03) (w 0x1a162a084c70aa1 0x198c157832b0791 0x125c23184050d0f 0xaf418846898926))) (q (q (w 0x1a3626385d68d17 0x1a3e26284c90b75 0x512348c41f08a1 0x124c24b820302e2) (w 0x74c15146938316 0x4cc10c469584de 0xe543498697825e 0x8dc09282a1054a)) (q (w 0xd6c073809a8d27 0xdc03140e78402 0x862100c3110616 0x21c073435b83ea) (w 0x14ec142857281cf 0xa2c141853e8d33 0x134234dc6990507 0xd6e34b815706b6)))) (q (q (q (w 0x1a5e2bb83bf0a75 0x173232ac6550a89 0x195632a83bd0772 0x1a762a684290a95) (w 0xec34fc1570365 0x17c188830f0592 0x17ac19e85d88d43 0x150c219854a8d47)) (q (w 0x168c133852e8d4b 0x14d413385a88d4f 0x150413e853a8d53 0x9fc14585748d57) (w 0x11d435446ab8d56 0x6b2356c2670a56 0xc940e184510312 0x15441dc85e08d5f))) (q (q (w 0x15241f2854c8d63 0xf962a4854d0856 0x3a2a9c553001d 0x156c00746758cea) (w 0x153c1ea854a8ab7 0x7de0fb809a8d67 0xf962a8846d07c9 0xdca35ac28b0341)) (q (w 0x4bc0b046b7867e 0x113c169841082c3 0x10ac2f746b988a2 0x7e40f846bb8862) (w 0x5340e281b08d7b 0x11e423985d48d7f 0x1524069852e8d83 0xb4416b84528d87)))))) (q (q (q (q (q (w 0x17bc21a85808d8b 0x10bc214857e8d8f 0xb0418846c78d8e 0x4fc0a182528d93) (w 0x1b360f5825a8d97 0x1b3e09f814304a1 0x67a0afc16902bd 0x1b4e15186d1836a)) (q (w 0x16d236ac14707cd 0xb2236bc5f30452 0x7418846d98596 0x1b76115820e8db7) (w 0x1b6618986d9061d 0x1b7e0d7817904b9 0xa52370c1850301 0x8a428d46e3836a))) (q (q (w 0x5ec2c246e5844e 0x8ac24146e78b56 0x1ba619082ae8907 0x110a375c2290529) (w 0x5e40d946ed8376 0x99c14846ef828e 0x1bce0f5820a8de3 0x67a37ac2290a81)) (q (w 0xd5423446f78376 0x1bee051820c8df3 0x7ac10646fd8456 0x1c060e6854c8dff) (w 0x1c0e0c3818b035d 0xa7a382c167035d 0x75c03e4707846a 0x1c26224842680fb)))) (q (q (q (w 0xf22385c3fd0899 0xfdc242470d864a 0x16040db84f88e1f 0x12cc32047118bf6) (w 0x8ac2dd47138972 0xad41be82ae8b77 0x16c238ac37706e6 0xdd238bc5410772)) (q (w 0xdd238cc381056a 0xd2c1a683c9060a 0xc1638c8715055e 0x58238dc1ff0959) (w 0xaf418946158c2a 0x1c7e1a982ae8e3b 0x1042390c2b50615 0x1c8e226845102e2))) (q (q (w 0xaba392c355055d 0xdda393c37d0702 0xe441574729857e 0x1cb609f82548e57) (w 0x78a397c34d055d 0x116a0f1c1e5027e 0x5d420741e583d6 0x37222dc48f0926)) (q (w 0xc941854731863e 0x185630a82208e67 0xa8a281c503001d 0xf3239ac2a503f6) (w 0x3a39bc373069a 0xcc415741398272 0xf4417783cc8e73 0xaa415683990e77))))) (q (q (q (q (w 0x1cfe1fc84428e7b 0x88c25c84b30909 0x62c150474187f2 0xc5c39f4743854a) (w 0xf3c16883cc8e7f 0x173406b852a8e8b 0x1d2616682c48e8f 0x124a3a5c2670c9d)) (q (w 0x13a23a6c48f02ea 0x3da3a7c571009e 0x13423a8c3bd014a 0x7b410d4753845e) (w 0xf3a268c4d10ea6 0x130a3a9c127065a 0xcf41cf475588d6 0x1d6606987508eaf))) (q (q (w 0xce23adc38306e5 0xaac1e483cd023a 0x764227475d855a 0x1d861fd84528ebf) (w 0x1d8e06c828501ed 0xaba3b2c0d90741 0x1caa3b3c393071a 0xcac39c472b8716)) (q (w 0xb8406a83a08e73 0x1dae170841a8ed3 0x53c007817d0289 0x108c157476d82b2) (w 0x3e23b7c6c5089e 0x34c07b477180a2 0x40c27f4773850a 0xaf41bb477589be)))) (q (q (q (w 0x1c1638281b28eef 0x1de618880170401 0x1dee01c8033061d 0xa523bec43b0985) (w 0xc5417e45fb8bf6 0x1e0602880fa8eff 0xd9a3c1c0510c25 0x2a407b47858152)) (q (w 0xffc1f647878512 0x1a6c261478982a6 0x1e360b381608f17 0x180a3c7c2890ae1) (w 0xa2437d460387f2 0x1e46092865e8df7 0xbf23c9c445091d 0x741b947958566))) (q (q (w 0x64185479786e2 0xdec2414799861e 0x1e6e09282a08907 0xdc23cec1d9053d) (w 0xb223cfc797058e 0x116a3ccc30b0f32 0xe0c1e447a18706 0x86c00d81608f47)) (q (w 0x3641cf47a58432 0x1ea615983628f4f 0x1eae17a82f10791 0x86a3d6c7930791) (w 0x5a424b47af811e 0xfb23d8c40307da 0x1ed620187b382a6 0xfac1f6801f0589))))))) (q (q (q (q (q (q (w 0xb0616083f48f6f 0x187e1f5861f07e9 0x87a3dcc3fb091d 0x28c07b47bb8472) (w 0x1efe0b5840e8f7b 0x1f0611f80ad0435 0xbfa3e1c3830f3d 0xacc1f047c580a2)) (q (w 0x1e3e3c7853a8f8f 0x1f261e7835307a1 0xdc23e5c175053d 0xfec22647cd857a) (w 0x1f4611382948f9f 0x124a3e9c05109cd 0x22c0fb47d58472 0x7c609981f083ef))) (q (q (w 0xf620aec12f02b9 0x4c40bf43d9826a 0x606098818082ff 0x7ba0b1c12f02c5) (w 0x4c40c141ef8266 0x1af609986bc8307 0x57a388c28d0e21 0x4c4370415f825e)) (q (w 0xf761ee84608dc3 0xf5a095c12b0295 0xee43b1412d825a 0xd6e14b835a8297) (w 0x1d721ebc00d09a1 0x4c43b644618752 0xa06140821089a3 0x83237ec2890df9)))) (q (q (q (w 0xa143ac475d8512 0x1d8e1df87708eb3 0x1e12220c42b0881 0xf942a4476d88fa) (w 0x1dc6083814a87cb 0x4da000c4cb0001 0x136c23f4137899e 0x132e26e84d688ff)) (q (w 0x2267c4dd09a5 0x4bc007400189aa 0x4f609e800e825f 0x3a09ac135001d) (w 0x4cc00741318262 0x4ee09d800e8267 0x3a269c539001d 0x15ac00744d58ac6))) (q (q (w 0x136e2b3800e89af 0x3a26ec51f001d 0x1594007451f8ade 0x3e272800e8a73) (w 0x512003c0070289 0x340a2400b8016 0xf6c153812c801b 0x5160b58638825b)) (q (w 0x186a153c2f10e11 0xef43c343db88e2 0x158e1dc876489cb 0x1d622b2c0030d41) (w 0xef43b645678202 0x15be1da87568ad7 0x1e5230dc2eb0791 0x130a31cc43105c2))))) (q (q (q (q (w 0x1c09946a18862 0xee429d47098016 0xb841ce47578af6 0x1d9633183c88eb3) (w 0x18523b6c41f0e45 0x96a30ac005011e 0xb841d1478581b2 0x1e5606a84e48f0f)) (q (w 0x130a3aec0a90eb9 0x1b1c26147d78866 0x1f6e01b82e68fb3 0xbf23eec3110616) (w 0x2943b947df8562 0x1f8e3eb857e8fc3 0xc5419b87d305fd 0x1f9604783428fa7))) (q (q (w 0x139c3e2c3170f89 0xcb408e83ce8fcf 0x1b8c22847e9875a 0x3400385528dc7) (w 0x3543a845538016 0x47c28285210fd7 0x1d423f6c0ff024a 0x2a407d47ef8212)) (q (w 0x1fce0b382188fe3 0x14ea3fac0ff0ea1 0x1fde2bc87ed8fda 0x130a3fcc1030ec5) (w 0xe7a2b8c57108ee 0xb2418847fb81ae 0xb9c3fec0370006 0xd92400c7990fff)))) (q (q (q (w 0xdd2401c53b014a 0x11ac4014805813a 0x14406a80f89007 0x201e273853b0a42) (w 0xa523d4c33d0f51 0x1aac3a848098446 0x35407a480b8a76 0x10cc17082fc81eb)) (q (w 0x35434d80f885fb 0x139c290853b00a2 0xf3407f8127023e 0x1f8a406c5770cc2) (w 0x20342bb846b0d56 0x1e2a406c5830b0a 0x1c34235878b8d8e 0x19842c18585101a))) (q (q (w 0xcf4401480d8af6 0x14141bc85850af2 0xabc406837d071a 0x62c0f048038b06) (w 0x1612406c2a50542 0x200c2bd480f8eaa 0x29407d48038eae 0x204e23a84c29023)) (q (w 0x20561a788090925 0x15f440bc4730985 0x148437885749033 0x3fc19c8461024e) (w 0x19841e683c90d36 0x118c24982230ae6 0x1bc640182af0716 0x10cc37887b91031)))))) (q (q (q (q (q (w 0x15dc34d84630afe 0x200c157838b0b06 0x15c611c85708de3 0x88c2b885fb0ae9) (w 0x1a6c23186c70926 0x1bc438683270b02 0xf241e680ff0b06 0x200c157838b0cc2)) (q (w 0x24430a45718eae 0x185600c83768bf7 0x160c2c2846b0fc5 0xecc15746618d36) (w 0xcec1ce43b18762 0x1bc613882a28767 0xdd41b8808f0689 0x206e1fe83ea9007))) (q (q (w 0xfaa40ec1dd0545 0xb2c226481f8576 0xb3c1f64821859e 0x88c148482387ea) (w 0x209e1618374904b 0x33a414c739079d 0x39e15080cd01ce 0x20ae414837d0799)) (q (w 0x20b615582cb1005 0x20be15582bb1005 0x26a418c2230909 0x20ce06680cf010e) (w 0xa7a41ac1dd0549 0x7c0ae48378472 0x7c241cc3ed07d6 0x20ee110821f03e6)))) (q (q (q (w 0xaba311c34b0c45 0xdfc157483d880a 0x10041f5483f870e 0x207e200881e9083) (w 0x1eda421c0b3104d 0xaba422c3eb059a 0xa92423c397071e 0xbbc2ff48498496)) (q (w 0x34c12e45ff86a6 0x213612584969097 0x125c1ba83e9043d 0x572427c23f015e) (w 0xfc400d81690426 0x8cc24843f186ea 0x8f424b485188ca 0x15c242ac40310a7))) (q (q (w 0x154a42bc2ab055a 0x1af242cc27304ea 0x1f7a42dc2190162 0x15e43d18803062a) (w 0x100433187e308ea 0x15fc17084330b06 0x1f7e33088570af6 0x198c158877f0f45)) (q (w 0x11d42bc881f07e2 0x160c3ef84970fc6 0x15fc170843307b2 0x10cc40c86610af6) (w 0x1ea21f8c5830afe 0x11d43f1477f88e6 0x160c1f883830af2 0x1f9c29d43f18cc2))))) (q (q (q (q (w 0x1b1c1fd857c8cc3 0xfaa3d4c57f0862 0xcf41b147df857a 0xc2c16687988fc7) (w 0x20661ec83f48fcf 0xdd21f0c3d507c1 0x116a310c2bf0c42 0xc4a22dc2ab08c6)) (q (w 0x118c157485d80b2 0x25604a820490bf 0x218615582b51005 0x15f2431c035061d) (w 0x9ac2a948658d42 0x5c0ae486784de 0x21ae08d82a090d3 0x1c7a436c2390541))) (q (q (w 0xb3c185486f85d6 0x21ce058837290e3 0x1c82374c31b0dd1 0x1f6c18847218642) (w 0x52a3edc2bd0cba 0xad43ee48758152 0x1cbe175872e90ef 0xb023d4c7a90985)) (q (w 0xd2c1a242c182b6 0xdd404787cc90f3 0xb5c30f487b857a 0x93424b487d87d6) (w 0xadc420487f8806 0x22060b3815c9083 0x294441c33d06c9 0x21842bc488588ea)))) (q (q (q (w 0x1884100488788ea 0x1b43bc4889856a 0x11d43ec488b87ea 0x1f6640783830af2) (w 0x1f62407c2cd0fb9 0x1ea23ecc5830d8e 0x107c2bc844d08ea 0x215c398872b0706)) (q (w 0xc423d4c3f10aee 0x1cc422882bd1116 0x11a4256488b90ae 0x48c0ef81430316) (w 0x222c2bc83990fda 0x1144226872302e2 0x198c20f83cf07b2 0x15dc42b87310ae2))) (q (q (w 0x15c62c187a907e2 0x15c43d4c2a9101d 0x15dc42b87310fb2 0x21922b8c57b07e2) (w 0x221c2bf87dd056e 0x15c41e486630756 0x15dc42b87310b06 0x121c25643f187e2)) (q (w 0x1f6623284928ae3 0x3fc08f8127100d 0x198242bc3d1100f 0x13242ba84b1024e) (w 0xe44331466187e2 0x201c432c3d1079e 0x13142c285770af6 0x221e1f884c90aea)))))))) (q (q (q (q (q (q (q (w 0x12b443381710549 0x15f2433c48d090e 0xf643db857d8efe 0x219c2c185790aee) (w 0xe0c2ff83c705e2 0xbc61bc82d10e56 0x1984433c2e10afd 0xbc42bb8663079a)) (q (w 0x13142c284c90aea 0xf32445c3f10b02 0x15fc24e82e10cc2 0xfc42628585091e) (w 0x198606a87628aff 0xbc444582d30afd 0x13242c28575110e 0x15dc2bd8581098a))) (q (q (w 0xfec2be42f187e2 0x107c2bc8583089a 0x15f61bc872b0706 0x11342bfc4a5091d) (w 0xf243318887880a 0x15f62bb857b0afa 0xb5c3318807079d 0xfc42c284c70aea)) (q (w 0x15d43f683ce900f 0x15e425083f1098e 0x201c226841f0e4e 0x131c2ba88570b0a) (w 0x15dc2bd857d0b0a 0x1f4a2bec2f107e2 0xbc42be853b10ce 0xfc42bb857b0962)))) (q (q (q (w 0x15de19e839c85e3 0x15f615782f50899 0x1f9a3e9c09d0419 0x202a403c2f50f9e) (w 0x21642b9852101ae 0x11340b88487095a 0x13242c0841f08a2 0xf3c07f87ed0aea)) (q (w 0x198c18c85790a0a 0xe443958383072a 0x1486178857b07e2 0x1c8c15e877907e9) (w 0x15e4393841f07b2 0xf3c093857b0fda 0xbc42628581064a 0x14842c284c70aea))) (q (q (w 0xc943d4866307e2 0x14842c284c50b02 0x1fda290c2f107e2 0x148432d857b10c2) (w 0x14841e4866305e2 0x132444385808ae7 0xf2433185730aea 0x1fda2b9c3f10a42)) (q (w 0x131c2ba81271112 0xf2433185730b0a 0x148432d857b07e2 0x6c05a457385e2) (w 0x8e41ec837507ea 0x116c249887b057a 0x7ac14047ed88c6 0x16143f687f68503))))) (q (q (q (q (w 0x15ec0928731098a 0xc942c084c90aea 0x148432d83f10ae6 0xc6439542f185e2) (w 0x1486124849687e3 0x12422b9c4870899 0x5e420b45858406 0xb5c0b884128fdb)) (q (w 0x6c047812e8fef 0x215e15f83749017 0x21662c984330b15 0x1662433c38506e9) (w 0xd2c3124887845a 0x222639482bf06ea 0xa4a445c055033d 0xec41e4488d8372))) (q (q (w 0x340058554911f 0x165421485928aab 0x5c0d488809123 0x224e17687dc9103) (w 0x22561fa888108a2 0x225244bc1cd0359 0x1644214859507b2 0x162c188830b0862)) (q (w 0x155244ac5930866 0x16c0d84555800e 0x22660e181ae80b7 0x225421483250b29) (w 0x22562c984330b16 0xd0a44dc05f0625 0x1f8c2cb489d8696 0x19e244fc2bd0b1a)))) (q (q (q (w 0x227c2c8467987f6 0xde42c785930862 0x225415884bd096e 0x6c437081b2912b) (w 0x22860c081ac913f 0x6c2451c1890301 0x225442c48a5839e 0x1f961a587e4912b)) (q (w 0xf3a453c2e905cd 0x90415048a9864e 0xa82456c2691157 0x22407848af84d2) (w 0x5ac0b1408981da 0x22ce0a781ac9163 0x220a45ac18b08a1 0xb841d0488388ea))) (q (q (w 0x9041238554916f 0x3541dc80f89173 0x22f61a784689177 0x68220bc17b082d) (w 0x202c1ba48bf828e 0x5ec20d48c186e2 0x4fc0e186b89187 0x231e43c8374918b)) (q (w 0xc42464c08d0265 0x188c1ba48a7914e 0xb3416346238622 0x87a465c37706e6) (w 0x4bc0d948cd82ae 0x5ac0ae48cf8262 0x1d2a0aec3eb07ea 0xd2c1ba474b8222)))))) (q (q (q (q (q (w 0x106a15fc2bf0e52 0xaf41fa48d185be 0x235615883e691a7 0xaba46bc17b0645) (w 0xaf40ae48d98576 0x23760dd84ea91b7 0xaf438e86230eed 0x237e171830e8c47)) (q (w 0x238616b82cf06e9 0x1d340fd8299049d 0x5ec12c48e38926 0x5c00c83f491cb) (w 0x23a60dc819e91cf 0xfb2475c09106e5 0x1cc41e848ed87f6 0x1b7605386dc91df))) (q (q (w 0x198a478c3f110c9 0xbac17348f3856e 0x23de16782c891eb 0x125a47cc2cd0591) (w 0xf5422c48099012 0x23f6202844c91f7 0x10b426483170c1d 0x14c02a84e28c1f)) (q (w 0x150c02784ee91ff 0x1a5c178490191fe 0x240e18b84428d2f 0x1836306867b0b11) (w 0x19ee14582870a79 0xd92482c05501f5 0x14ca483c0a908fa 0x24262d3854d01a6)))) (q (q (q (w 0x1502485c16d0921 0x16e2486c5ad00aa 0x135a487c4fb0396 0x1a488c00b000e) (w 0x1c22489c1c5037e 0x155a48ac1c5037e 0x157a48bc00b000e 0x14f248cc00b000e)) (q (w 0x13041d046578cae 0x4bc0d6491b85c2 0x247600580070262 0x34003800b09a5) (w 0xa241428586923f 0x245e00689169243 0x8dc491c9210cad 0x249e33d878e924b))) (q (q (w 0x18a248ec00d1239 0x19ac29f46298c56 0x342ac462b924a 0x166a494c0070016) (w 0x18ac13f892b8cd6 0xb842d8462b924a 0x24b61ea876a924b 0x6b2497c8230589)) (q (w 0xd0a498c16d02d2 0x10844624933869a 0x130425f8300926b 0x238420849378566) (w 0x24e639c845291c3 0xeb41e782f301e1 0x24ee0aa822085e7 0x24f61218249000d))))) (q (q (q (q (w 0x154a49fc33f055d 0xa924a0c92904fa 0x1e5c05a49438492 0x5640d8494586e6) (w 0xe541e6494791ce 0xcb419982ae9293 0x5400d81b09297 0x8644a7c8c9129b)) (q (w 0xb5c3df4951843e 0x110a4a9c4910926 0xd40c04955885e 0x4fc49889578362) (w 0x113a4acc16d02d2 0x108445a495b87f6 0x25761db8754916b 0x11624afc7390791))) (q (q (w 0x14f42a481eb0d66 0xf640b4823d07da 0x153c22f8407092e 0x8f429e49618a7e) (w 0x153c4b08477092e 0x123a4b0c74d080e 0x1eb4256496388ca 0x11940fd87ad8cc6)) (q (w 0x11944b18493080a 0x25864b0891f12cb 0x14ec17c817b11a1 0x114409481cf00ea) (w 0x9cc13584311052 0x107c256854b0d66 0xe541c586630656 0x9ac34040758e56)))) (q (q (q (w 0x152229dc69b0cd6 0xfec243891f00ea 0x258429f8407080a 0x23460fd849080eb) (w 0x11344b3c41f0e55 0x25a603a89610bfe 0x1134229849b1215 0x25ae480819e9217)) (q (w 0x5b424884630e71 0x259c227490b9216 0x1d44b0891f1216 0x119446884ac9217) (w 0x25a4485896711a3 0x14ea485c96100ea 0x195e29f8657045e 0x232219ac335055d))) (q (q (w 0x86410f805f00c2 0xd3c39849618362 0x200c00282c692cf 0xb5c2094969868a) (w 0x25be246817512db 0xc3a4b8c40307d9 0x1f724b9c32700ba 0x25d63cc82c905d6)) (q (w 0x25de1d882750959 0x14224bcc2390431 0x104a4bdc5ab06f6 0x9bc48f497d85a6) (w 0xa94151822f12ff 0x260e13582a09303 0x6fc48f8985845e 0x8e424b49819302))))))) (q (q (q (q (q (q (w 0x248c1428980930f 0x262611a82a49303 0x248c4c0898b838a 0x112c0d749818cd6) (w 0xce24c6c2d3081e 0x18e24c7c2ab055a 0x7e410c49918982 0x265605884d29327)) (q (w 0x1e7a3cbc3730f2e 0xa7a4cbc371059e 0x266e0df899984de 0x1a0201ac0350359) (w 0x7c203ac07504de 0x267610f8219011a 0x5344cfc99b123d 0xde43ea8465133a))) (q (q (w 0x2686142866b1246 0x268e4ce814d123d 0xac40a3815707c9 0x119c0fc88030432) (w 0x266c14289a30a76 0x266c14289a287cb 0x269621384ac9347 0x12b24d3c2ad074e)) (q (w 0x150a4d4c3c9054e 0xaec15a85490e7e 0x269c40189a90cc6 0x9ac14f81b50a9a) (w 0x266c1f289a30a76 0xa142a884bf096a 0x26842a8837b0a8a 0x49c271850106f2)))) (q (q (q (w 0xa1433589811246 0x1abc0be806487cb 0x210c0ab81b1035a 0x22f4256453b926a) (w 0x1abe0be81890f2e 0x84c1ba8307058d 0x1abc0d781ad002e 0x150a357c3c9105a)) (q (w 0xe9433188611236 0x152c2a380d70d5e 0x104c1f646af850a 0xf643578157105e) (w 0x151429d8285123e 0x8d42a8891f06f6 0x8e414e8299045e 0x49c08f851d07ca))) (q (q (w 0xde44c0866b0a02 0xf9634d8923050a 0x6fc29dc26b123d 0x49415082a5038a) (w 0x15041f2862b8c56 0x9e634d8279050a 0x194a01ac0350361 0x24021f2c2a90ece)) (q (w 0x247a357c325066e 0x12b239fc2490486 0xc423cbc4510316 0x180245ec8f7131a) (w 0x1ef2300c2a905ce 0x92c3cd47bd8202 0x12fc25d83e691ef 0x201e43788069237))))) (q (q (q (q (w 0x26060ec81d30aa9 0x26861e7837d0e61 0x7824d1c72707a1 0x96a4d5c7391296) (w 0x1542c549ad81a6 0x26c621a84c2935f 0xa9a31ac4350c69 0xdac3f242a7831e)) (q (w 0x22e611b88b88fcb 0x1c22456c1171159 0xc8447e4709801a 0x241e1de89069367) (w 0x24ea441c3b51105 0xedc3b4493b8166 0x18e61db86388ed3 0x18c2416c2d11059))) (q (q (w 0xedc3bf46318772 0x1f8e23a87e28eff 0x1ea23f5c1010fd5 0xef43f847a985a2) (w 0x26d621689028fe3 0x120a474c27d11d1 0xefc3e2448388fa 0x26de1da83a28f8b)) (q (w 0x22121cec3b50739 0x9ec3e848858772 0xef61de88108fa3 0xd8a408c43312b9) (w 0x9f431343638776 0x1b8e26386e292bb 0x2e605c80050175 0x1f8a05dc2850c61)))) (q (q (q (w 0xe1c4304631876a 0x1f8e14487f0870f 0x23a220bc435082d 0x10cc3b547f1885e) (w 0x1f5e1db87d68ed7 0x1a823e2c42d0f89 0xed42bb48e988e6 0x15de264895c876b)) (q (w 0x109a45ec7051179 0x5430a495d8312 0x26e60aa883a8c2b 0x10ac30149bb9246) (w 0x7c1f488b08c07 0x64c48e8552937b 0x9ac14f49bf88a2 0x270e48e89c1845e))) (q (q (w 0x228e0d680351145 0x24724e2c22f053d 0x24724e3c235045e 0x108432b88a3029a) (w 0x248c142869b08a2 0x272e33583151393 0x247414f81f50435 0x20dc35c49cd938e)) (q (w 0x1afc0d781890e06 0x154a4e7c1b102ae 0x5824e8c235045e 0x274e4ce81f1000a) (w 0x272c49b49d583ea 0x1a6c4e389cf009a 0x114249bc9230cd6 0x62403282a300de)))))) (q (q (q (q (q (w 0x55c0d68035030e 0x150c49b85491397 0x1a6c14289c7139e 0xfd249bc9230cd6) (w 0x11441ec89d7860e 0x27660ab81ad0312 0x273c2a28937126a 0x19ac34d8285138e)) (q (w 0xd2c46049379246 0x228c18386e906ee 0x276435c88e108a6 0xb1c1ba48e180be) (w 0x1a6c49a89c6858f 0x23844e589230cd6 0x271c4e78235126e 0x2386491866b0d36))) (q (q (w 0x6b40c4870f089d 0x12d447081550e1f 0x88c2a882790976 0x19ac34d8285138e) (w 0x84c38748e19246 0x12d411189c711c2 0x19ac49182790976 0x1c3e14285510d36)) (q (w 0x64c0c386671189 0x55c0a686b88ccf 0x24de00a821e91c3 0x1c3c4a8c03512a1) (w 0x24724e5c9230d36 0x199c4e5814d0cae 0x19ac491870f053e 0x19aa32bc69b050a)))) (q (q (q (w 0x1d424b470f9392 0xa943878239078e 0x19ac34d86570472 0x254a03ac923050a) (w 0x1804164465782ae 0x272601d86d88e1f 0x195c0a6820312fd 0x8e441b869b12a2)) (q (w 0x248c03a82850cd6 0x272e32b821e92ff 0x276e18782df136d 0x27761f688230825) (w 0x278611a89df87b2 0x19ac4bf8075043e 0x278410c49e39246 0xd44f180151192))) (q (q (w 0x25fc03a89230362 0x19042a449e18cd6 0x12ec25a854d0aa2 0x25fc03a8279050a) (w 0x248c4f089510446 0x12ec25a883093c3 0x278e09384e29063 0x14ec14f49e5862e)) (q (w 0x7d44cf453b9336 0x20c40a6821b053e 0x25fc2a883f904f2 0x15344f081570a92) (w 0x248c335828500ea 0x1d4109853a80eb 0xa1449189e1029a 0x267203ac69b0cd6))))) (q (q (q (q (w 0xfec248427982ce 0x20c619e89b68a77 0x25fe030805f09a5 0x1b224cfc8830a8d) (w 0x7b409280b712fe 0xd6c10c821f0542 0x6fc48f822f02ae 0x18436d435b838a)) (q (w 0x21c24e82048d93 0xf2405b829b03da 0xb24166862b07a2 0x7140df891f045e) (w 0x248c14280750d36 0x232410c42058cd6 0x81418881a900be 0x6fc48f822f0d92))) (q (q (w 0x1a6c335835b038a 0x816142892300ea 0xc4415886b31235 0x81410f81470352) (w 0xc541b0835b0a92 0x7140df891f045e 0x138c18b85431246 0x1a6c03a866b0396)) (q (w 0xb8c1824205850a 0x6a40aa84d3061e 0x247c117821f07ae 0xf22164c1c5037e) (w 0xad41b682af074e 0x134c188830f05c6 0xb2405886c912fe 0xc5c2a182050a8a)))) (q (q (q (w 0xc5433581cb09c6 0x1a6c03a8923050a 0xb260f68218840b 0xc161fc88510aa1) (w 0xd6e0ab83d907d9 0x1522315c9230d36 0x6fc48f862b060a 0x248c03a869b038a)) (q (w 0x110c1fb866b050a 0x8140da84bf096a 0xf144d4420580ea 0xc1613582a1078e) (w 0x2c315c00d119d 0x1ace0df81c51226 0x1c005800d0a3d 0x1b6e49783f48a3f))) (q (q (w 0x19aa489c7b503cd 0x1d434d82050e02 0xc1c0324075850a 0xa161a78372840b) (w 0x6c401a801500c9 0x1c0603a853e8cd7 0x84c340826b137d 0x228c0e68197029a)) (q (w 0x1a0248dc1cd08a2 0x1afc4e389170406 0x1ce4032835f139e 0x1d419283c5078e) (w 0x253448d8127039a 0x21c0478009039a 0x8e433340879246 0xa941518921138e))))))))) (q (q (q (q (q (q (q (q (w 0xd42ab435f839a 0x253403a86678426 0x21c4cd891b839a 0x245a497c70106be) (w 0x155c01a814d04d6 0x1a040e6894d00ea 0x1c041af80871236 0x2732043c923125e)) (q (w 0x248c0a68087039a 0x8e449a491b9336 0x7340ab891b138e 0x624462491b9246) (w 0x87c0e689c713b2 0x24be0e681b1035a 0x21c491891b043d 0x26a600289ba929b))) (q (q (w 0x624228806f00ca 0xd7c497894d138e 0x6b449180870e02 0x73448d80350362) (w 0x21c491891b0f76 0x76438340878d36 0x1c1e057821a86bf 0x1c9a3ddc42108a1)) (q (w 0x7405b491b875a 0x11e0238194925f 0x1c005800d0269 0x25360ab89dc832b) (w 0x2c4ddc00d025d 0x13ec18b85c8937f 0x14c407a85da939b 0x71414f49cf8a96)))) (q (q (q (w 0xb4c43849d98492 0xdb405b4871881e 0xddc166871e93c3 0xdec441471f86e6) (w 0x265649d899493cf 0x125a49bc017126d 0x2da4f4c2d305a2 0x6ca4f5c383072a)) (q (w 0x6ec27149ed82aa 0x27c6058821a93df 0x39a4f9c1570431 0x49415283cd02de) (w 0x91c09282a482df 0x27de210844e93eb 0x14424fcc0750a11 0x140a4fdc5010772))) (q (q (w 0x27f6003800b001a 0x3400580070a71 0x34003813093ff 0x2c003855a9403) (w 0x1d412e455b801a 0x281622384909407 0x281e21c84350bcd 0x14b234cc69905e1)) (q (w 0x3e405d8a0981a6 0x12b41e184929417 0x1d431a4a0d8542 0xa7c5028a0c941f) (w 0x105e1ea8416940b 0x20e24c0c2191301 0x23ec26a4a0d87f6 0x81c23b81eb141a))))) (q (q (q (q (w 0x74c09781951302 0x1c48889ff0aae 0x1194384800d0016 0x1e743408a0508be) (w 0x23922abc29f03a6 0x23960f5879d80ea 0x27fc47288970aa5 0x2444098891704c2)) (q (w 0x340058007025e 0x154e2ab826b04de 0x4bc2a982190aa9 0x2c384800d000e) (w 0x154e2ab826b04de 0x168a44bc04f0d69 0x129c3af48e58efe 0x154c2ab84070922))) (q (q (w 0x5ec21a84188aa7 0x155e06c8a088833 0x12343afc6630799 0xa5c14c844f080a) (w 0x12343d648fb8aa6 0x11324c0c489080a 0x281624784ad0782 0x1274227829d0799)) (q (w 0x23ec4c08a050916 0xa741e948fb8aa6 0x118c25287391272 0x23ec20f872b091e) (w 0xa641e944a58aa6 0x101422287ad0cc6 0x107c39584a50912 0x1bca252c55311f6)))) (q (q (q (w 0x154e143847b0292 0x1eb60a381790359 0x1722023c183008d 0x11ec2f5418380a6) (w 0x2a4051850e91f7 0x7ac23b820c9303 0x161c0bd8592940b 0x7fc37c83cc9413)) (q (w 0x129422784ad053a 0x168420b85d89423 0x122509c5db0bbe 0xbe07880eb005e) (w 0x12614e82a7079d 0x3c603a84770de5 0xc00b8181035d 0x35c06c851c8de7))) (q (q (w 0xedc1dc8542942b 0x167407885c8942f 0x286650b82fd0b16 0x1441df84330601) (w 0x286427985470b82 0x286e06a85249433 0x17c42d280f10b25 0x51c50cc2b11432)) (q (w 0x88c1ec83ed07d6 0x57c3798162943b 0x105c2a4415f82d2 0x273c50584178a9e) (w 0x1bcc10785868de7 0x14fc052859e8de7 0x2942c649cf8a12 0x152a50fc9810a0e)))))) (q (q (q (q (q (w 0x28864e78a1f082e 0x2745108a1906e9 0x284c50b86330de6 0x152c20b853e8de7) (w 0x5240518512882f 0x13a450a87629433 0x105c50c85870b16 0x285c379841701f6)) (q (w 0x228c34b86af1426 0x10741118a1d02be 0x57e19b8325062a 0x247c35780bb0abd) (w 0x2c0068007122e 0x271c11a822f13a2 0x47c1e3808702be 0x114c15180ff024a))) (q (q (w 0x129450884210092 0x57e251844e8093 0x1d40cf4417852e 0x1bce005800e8d2f) (w 0x12425086830899 0x1c26a4049882e 0xa7a20bc00b001a 0x1a620afc04902be)) (q (w 0x235c2ec49c78eae 0x19ec2ed85a10b1e 0x4944c148d7940e 0x6740bd8509122e) (w 0x6724c1c1490456 0x260e0a489830dce 0x8ac15081250a29 0x27464ff85f304d6)))) (q (q (q (w 0x494150826b082d 0x28462f6822b0a26 0x2842488c00d1221 0x260e50389d11306) (w 0x5ec29e874f0d2d 0x7740da85870b26 0x154c27a49d1839a 0x284634b804f09f6)) (q (w 0x284650883230a91 0x284e02781490d69 0x286627585a30a7e 0x77450c817b1421) (w 0x7344e38983140e 0x57c0da81d903a6 0x152a508c4a50092 0xa8409285150df6))) (q (q (w 0x17c42d2826b03d6 0x27444c18a1113fe 0x18cc4e3867b140e 0x1241ec84a51072) (w 0x7340e981d9036a 0x13c45d463382be 0x47c2a585310cf7 0x13dc13582a101fe)) (q (w 0x285412f498393fe 0x74c0ee898302f6 0x57c0ec81cd138e 0x19ec29249838092) (w 0x260c27589d18a7e 0x275415080ff023e 0x271c0ee87a503d2 0x1240af81d9039a))))) (q (q (q (q (w 0x3fc08f89d09307 0x13ac48b826b0542 0x13dc027854a93a3 0x6840ce89d582f6) (w 0xf641f6814713a2 0x7740e981cd138e 0x1240af81b503b2 0xdec44240499306)) (q (w 0xaf42a585150ba2 0x17cc2e283eb0f22 0x10ec21a8a070be2 0x271c1ec84a50092) (w 0x18d2024c15f039a 0x16842798547009e 0x271c04380490bb6 0x57c0e681dd036a))) (q (q (w 0x57e02786968093 0x57a024c0490c65 0x153c0afc43502f6 0x18d62f8863389f6) (w 0x83a34bc3bf0605 0x1d412d49838152 0x86158802084b7 0x1ad2290c4030a41)) (q (w 0x184a4e8c43b00aa 0xcf40f24a11809e 0x287613f870083cb 0x1752510c841055d) (w 0x1712511c47708fa 0x17da512c43b086a 0x1d9a513c4c9098e 0x28a61c2852b075a)))) (q (q (q (w 0x28ae28981090a91 0xa8a516c1cb0545 0x10dc1804a2f83a2 0x50c3964a318566) (w 0x1d450f80f68e5b 0x36402780f89467 0x28de02680ba946b 0x4aa51cc04f0a89)) (q (w 0x133c0ce819f0022 0x3642e64011826e 0x133e02f81ae8257 0x20e251dc8e70db5) (w 0x18444f4a3d82ce 0x29061ca8492947f 0xa424b8c14f12e1 0xcdc2284a4380ea))) (q (q (w 0x7240e1855c948b 0x292603a84c2948f 0x1732525c33708a5 0xf423c2c0750f0a) (w 0xea44a54a4d864e 0x1fa43b383d1079a 0x414278852b149f 0x42428780ff0216)) (q (w 0x1e163c2854494a3 0x1572529c26d0ab9 0xa8c152826d048e 0x22ca52ac117115a) (w 0xba4abc14f12ae 0x295e457873d03fa 0x1b7a079c04d01e5 0x294a079c0f300ea))))))) (q (q (q (q (q (q (w 0x47c15187351286 0x7140df855c8dbf 0x14aa529ca55115a 0x41c081850f115a) (w 0x72c0df84f10aba 0x252c1e84a55838a 0x826104829094b3 0x157252dc3190ecd)) (q (w 0x5c4584a5d83e6 0x297e26482949163 0x175a530c7310791 0xf724a4c4c71292) (w 0x10cc2e843498692 0x25245118a4887bb 0x197c2df866907ba 0xf762d7858d0232))) (q (q (w 0x167a334c1190cbd 0x99c4d643dd87ba 0x16bc03a83dd0a56 0x16342ea81eb0a8a) (w 0x7ac2ea43dd8b3e 0x1bfa4a4c58d0b3e 0x287c11385d51446 0x167c03a83dd0a1e)) (q (w 0xf762a285af0b1a 0x14aa37fc4051271 0x16bc3c28267075e 0xf762cf894907ba) (w 0x1e16414838b0799 0x252a366c0750d99 0x26b61e683cf071a 0x294e529811f14ad)))) (q (q (q (w 0x7fc15081251465 0x4941e74a5784d6 0x295c25682a71466 0x14ac069865504d6) (w 0x151452a81cb14a6 0x6fc0e2855d04d6 0x1e6e120879a94a7 0x19541d787471466)) (q (w 0x9ac2a28a5514a6 0x1d1e0df81c50aba 0x294e1e782a70959 0x1d1e1ee87470b3d) (w 0x34c52ac0750f79 0x98403a80f294af 0x40450f859f01a6 0x143c2a282710a56))) (q (q (w 0x9ac137855d13ea 0x1632079c3dd0e8e 0x34c092850f14aa 0x3cc151811f0a56) (w 0x167c2a283dd0e8e 0x285451940f38caa 0x23dc08f85450caa 0x90c15085cd01fe)) (q (w 0x7140df855d04d6 0x167c36685d48e8f 0x14ac06982610b1a 0x3cc3a385450dbe) (w 0x28ca52ac3dd0b3e 0xa8c47b80ff0caa 0x14ac2a280d314aa 0x167c07987470dbe))))) (q (q (q (q (w 0x9bc2ae40f387ba 0x1b1417a82ae87bb 0x1d442542f588a2 0x7ac03a82588dbf) (w 0x1d1e03a89b084b3 0xeb4398872b07a1 0xeb4395484b8752 0x1ba24d8c3cf07a2)) (q (w 0xd2422e4a3388c6 0x132c26c812d08b2 0xf72096c137099a 0x287c2a2413784d6) (w 0xf7609388a88693 0x174217ac35305e9 0x4ac03a825f02f6 0xc94229412b8a8a))) (q (q (w 0x2524095857888b3 0x20f2079c0f30b3e 0x4ae22884530846 0x4ac197c32f0669) (w 0x108e04e814a866b 0x233410c8035129d 0x1d440b44cb82ae 0x1d43aa85d4899b)) (q (w 0x205e01a88a089b3 0x193241ec46b0ba9 0xb5c249464d8156 0x22864288465081e) (w 0x25523d9c1750f65 0xe5c24b494987f2 0x8621cbc23f0802 0x2ea4a7c1f503f6)))) (q (q (q (w 0x4744d8495580aa 0x15427885bf064e 0x1d406c80f9146a 0x23a603a88e894ab) (w 0x1a862e7862d0d41 0x8844ac818514b9 0x55c466869f0362 0x52c026809d0d42)) (q (w 0x3cc2cf80750176 0x175c26385cd0ba2 0x1362350c5450b5e 0x13662cf8435098e) (w 0x174252ec409055d 0x15e42d785d709b2 0x2441d44d98d42 0x52c026809d113e))) (q (q (w 0x55c350c5450176 0x3cc2ea88e90b9e 0x23a62e685d10b3e 0x36452a86ad04b9) (w 0x17342a2817b00ea 0x974133852a8d5b 0x130a12ec0d914aa 0x23a42bc84350d5a)) (q (w 0x17442cf85af00ea 0x27dc2ae46ad89b2 0xf8c1fb8851148e 0x55c0a685cf07aa) (w 0x3cc2ea86a1028e 0xf8e2e685d10b3e 0x15140bd807504b9 0x13242e983e30af2)))))) (q (q (q (q (q (w 0x174435684af0962 0x13642d7859f0b9a 0xf8e0a6899c84bb 0x13660d081471339) (w 0xf3212ec65504b9 0xccc33145798e56 0x1ab609189ac8d43 0x9742d78a510a89)) (q (w 0xea439c89b084bb 0x157409b8a2e91d3 0x3cc12e822f046a 0xa940eb81368abb) (w 0x4de12e855d0542 0x157631786bb0bcd 0x18be2f884330b91 0x11be23784750bf1))) (q (q (w 0x204a4a8c15512a1 0xde448349ad886a 0x17c3824907867a 0x1d7623e875c93ef) (w 0x102e157840b092d 0x64e0c9818b12b5 0x1772030c0610365 0x10a42e34a478852)) (q (w 0xb6c0144a518866 0x295621c85c285b7 0x298e23e84790b21 0x1df6261877d14a9) (w 0x114a52ac16d0361 0x2996194840703b6 0xef24d7c9af0a79 0x221c2834a67809a)))) (q (q (q (w 0x16ec28548878dca 0x29c28045bb8dca 0x1452372c361143e 0x125a534c50d0866) (w 0x5340d84a6b87f6 0x2c5004a6d838e 0x119412284929403 0x29c6272858894df)) (q (w 0x130a04dc09b0195 0xac43184a73940e 0x189e114862694eb 0x29de21d842f0b8d) (w 0x29e627e822909d1 0x2c53dc12f0431 0x14c2764a7d800e 0xb8434b4a7f8b5a))) (q (q (w 0x14cc06a85dc9503 0x14dc45d85e09507 0x2a1e06984e4950b 0x14d2544c0bb0bbd) (w 0x54c4ce4a8b88ea 0x1734054858e951b 0x2a4602688ba951f 0x1bce003800d0de5)) (q (w 0x124a549c0d90b0d 0x6dc0af4a9588c6 0x29f63848a7c952f 0x17ca53dc13314f5) (w 0x131c31346e78dce 0x11bc41e85d68c4f 0x5260a4854888df 0x20f62c582290b95))))) (q (q (q (q (w 0x298c2e7847b0b19 0x1c00684dc88f7 0x11d42f5458d8016 0x14aa531c6c10b9e) (w 0x11b42a44a8b9516 0x3426d4a998aa2 0x102a54dc00b000e 0x12bc22e440b88b6)) (q (w 0x2a7e0da89d0953b 0x135a550c1851401 0x1c005800d08ee 0x11dc29e4aa38aaa) (w 0x11cc2c84aa58a9e 0x23ec2cb4aa788ee 0x24040d048fb954e 0x106c1cd845c9553))) (q (q (w 0x106e17087c48737 0x16942a58a3509ed 0x150c51a84ee88bb 0x1784238858e946b) (w 0x9bc135851e9557 0x27be4f7854c955b 0x17ba557c0d30ec5 0x22aa558c5a702f6)) (q (w 0x3453e48ab84d6 0x5040a181e094fb 0x167402a853e9567 0x237646e85a6956b) (w 0x13ba55bc4730bcd 0x168255cc5c70376 0x149429f8abb9176 0x2aee55d8524957b)))) (q (q (q (w 0x6ec27580d309c1 0x11742ed4abf9212 0x2b0618d845088bb 0x13c561c1031175) (w 0x2b1e0e9829e958b 0xef248cc00d1231 0x2ec2cd4ac980aa 0x8cc3ec4acb8b62)) (q (w 0x22e0458098959b 0x2660e881dd1535 0x1942567c0a50295 0x253c4ce4651846a) (w 0x2b4e3a389fe95a3 0x13dc56ac04f0779 0xa0c2614ad78506 0x21ae138886a95b3))) (q (q (w 0xfd256dc14b0b4d 0x114256ec21306de 0x2b7e3ed865d05da 0x13aa22ec28308b9) (w 0x3dc02784f301b2 0x11b42f54ae181f6 0x11cc2fc4ae388d6 0x2b9e23584fc95cb)) (q (w 0x28d42e04ae989f6 0x187a51ac2830b3a 0x21f615e887d105e 0x17b2546c1411519) (w 0x2a32571cae315ca 0x5ac4ce4ae5846a 0x17d423585f695d7 0x2bbe23985e895db)))))))) (q (q (q (q (q (q (q (w 0x11cc2e44af18bea 0xd3c4014af38b86 0xdd257ac2bd0f9a 0x9bc5634af7857a) (w 0x2c00389ba958f 0x29ce5718a729377 0x8643d28167053d 0x2bee15e862495f3)) (q (w 0x26960a1826b1349 0xa1637c828508d1 0x25e2075c11b01d5 0x1c24003800d025e) (w 0xdb43a44afd8016 0x63c0f04749803a 0x2c0606a85a095ff 0x2c0e48887550a3d))) (q (q (w 0x2c165598203106d 0xdcc064835103ed 0x582383c0af0e0e 0x274c3d2401f803e) (w 0x1dcc0a5852c93a7 0x2c260b883ec960f 0x1512585c3510195 0x14c2e54b0d88ea)) (q (w 0x60c27d4b0f89fa 0x1b9610386e48307 0x97a04cc1d70131 0x1d412b425f80ea) (w 0xeee1dd8a3084af 0x1ef217ec3b705f9 0x11f44c147bd8512 0x5be123816e9307)))) (q (q (q (w 0x1b72304c27d0c11 0x1d450546dd88e2 0x1bfe15586fe9417 0x2842518c115149d) (w 0xa1c3134a118216 0x293e55f89ee8c4f 0x67a182c1430609 0x9ec3754abf8876)) (q (w 0x24161df89048dd7 0x28124c1c2891305 0xedc45b4a0580ea 0x22de4d4869a876f) (w 0x2b220f2c47d03c9 0x131c37549a98516 0xcd60ea83348dd7 0x185630a8019118d))) (q (q (w 0x2712463c1891401 0x283a4e2c26b1566 0x75c4c44ac98376 0x1bc60da86f09313) (w 0x2c4656c84350a95 0x10d428a8ad70ba1 0x3fc56c8127024a 0x11d42a74ad79622)) (q (w 0x2b142ef4b118a8a 0x2b142e64b1389f6 0x49c589847509e2 0x2c4408f8a8b0506) (w 0x13c5644a8b95ae 0x2ac40dd84f69593 0x1f241cc4ad782f6 0x25ec2cf47c987a2))))) (q (q (q (q (w 0x13cc083851092f7 0x41c2704b118a8e 0x177c56285349627 0x2b16141854f09f6) (w 0x14ca3bac7750a01 0x1dca58ac54d0202 0x1d9c1e84b178202 0x1dd40808b129633)) (q (w 0x2c6e1c688289627 0x1be45294b1d879a 0x11bc56c4b1f879a 0x245a56cc1970d8e) (w 0x2b6434a865115a6 0x2b4e545898508de 0x9bc4ce81671375 0x2b4c11c886d054a))) (q (q (w 0x1f22545ca8b130a 0x1cf639e83d1101e 0x17f42f484370b8d 0x2b4e52485aa901f) (w 0x145c2a687e10a65 0x17c421885ea8fc3 0x2c8602883bc95b3 0x734591c7351239)) (q (w 0x169a592c6510d32 0x19b23f0c5d30fc2 0x5ac40b466d84da 0x169421885a2964f) (w 0x14bc21885309653 0x176421885da9657 0x2cbe08384fc965b 0x168a402c2b11009)))) (q (q (q (w 0x11b45244b319492 0xf8e0a083e29667 0x1494275867b0b41 0x2cd60dd86068cf7) (w 0x2cde28c81010a69 0xcb44a587270e6d 0xdd439d88d88e6f 0x8dc1c2870691b3)) (q (w 0x22be11788ae8e0f 0x134357868b1201 0x234c19287788d17 0xf645128779857a) (w 0x147c59984169673 0x2cf621985c29677 0x19259fc23507c5 0x2b8c3c54b4191ce))) (q (q (w 0x1e963f987a48f17 0x1dd428e810d09c5 0x279c2d0410d9626 0x49428489cf0b52) (w 0x130c03a85ab0b3e 0x1d8a3bac62d0aba 0x71415247f380ea 0x1d4316861893cf)) (q (w 0x262c54d8417122e 0x1dd44c2878b0cde 0x262c59d89168c33 0x1cc23bac9850cde) (w 0x198c1e4830508ce 0x240c2ce4b1390c2 0x245c4e081b51626 0x2cfc32082231336)))))) (q (q (q (q (q (w 0x1094256464187f2 0x1be4481c26f084b 0x18ec53d4b3b922e 0x2d0e05980b106da) (w 0xf5c33a81a911bd 0x130c5a188b7043e 0x27040da89b50b3a 0xf0c3938b3b045e)) (q (w 0x49c2758641078e 0x2cc452483f9167e 0x1e2c30c8ae30aba 0x19062ae8ae315a6) (w 0x22de2d0841b0b39 0x237e2d2853f09d6 0x2cee50a85570a8d 0x2c4333425b84b6))) (q (q (w 0x107422046678166 0x6fc3338285095a 0x2cfc48b826f1336 0x8bc58989c08883) (w 0x198c1e483150882 0x14fc27588b710c2 0x19041bc81270b4a 0xfe4524878b0c32)) (q (w 0x2cc2220cae30aba 0x110456946198aba 0x1dd42ae8ae30c32 0x169a220c78b0aba) (w 0x11042fb85e91666 0x1dcc29744418aba 0x29cc34c46198a92 0x19ec29f4641810e)))) (q (q (q (w 0x190632084408ccf 0x19ee4e08b3f1239 0x19043bac1cd126a 0x237c2d344418882) (w 0x2bb437b8ae88c83 0x240434d817b0986 0x2abc27b46f78d32 0x1bdc2e2854b0a62)) (q (w 0xf6443e86410def 0x47c07f86c70882 0x1a64545869b024e 0xa8c0e886408f17) (w 0xa8a320c91704de 0x22de1d78271163e 0x1bda46fc26f145d 0x1c1c58188df021a))) (q (q (w 0x21f434d8641116e 0x261436383d915ca 0x11043c586991516 0xf6459f894c8c83) (w 0x151a320c4410c82 0x15442a785431022 0x199e04386671416 0x199c2f987550be1)) (q (w 0x21c3458b390ef2 0xf6407f811f024e 0x110432086991516 0x199c331882a8ccf) (w 0x1241fe86991516 0x812333c4410c82 0x1a543dd801900de 0x24741fa80350362))))) (q (q (q (q (w 0x199c0e681571382 0x11043208ae507b2 0x1d450e859a840b 0x884048883a8883) (w 0x1936057864c8c83 0x16d42d887870b59 0x1a2e15985c88ccf 0xd14155834b058d)) (q (w 0x16cc21885b4858f 0x1c1e01d88628def 0x14e626a84310a71 0x220c1b3868b0bd5) (w 0xb1e16388ca8d17 0x1c8a3c3c76d055d 0x1f7418582a905da 0xab418d87868e47))) (q (q (w 0x7e40fa84ac8f17 0x2443d7481183e2 0x218e59e85e68f5f 0x1712465c6e90615) (w 0x218e4318431086e 0x152a517c2730959 0x150a539c5490862 0x17021dbc54b076e)) (q (w 0xefe50b8547077e 0x14320aac155147d 0xee42a44a178212 0xd143944a3f8bb2) (w 0x185215fc005057e 0xafc1df4615800a 0x157a394c6550166 0x1532545c4d30772)))) (q (q (q (w 0x13ca569c5dd0772 0x176c2bd85a11592 0xdc188457b8772 0x14fc4f78a0e95db) (w 0x1d5c569857b0a96 0x1c6449f87148af7 0x176c1dc854a8eaf 0x2c0e1c08860927f)) (q (w 0x2c4e2ef83b90a9d 0x2c7e22d87310ec9 0x86a301c2b10c05 0x1f941a280910e82) (w 0x2a2a048c37d06f2 0x1ca431d83770162 0x1cc430183bf0caa 0x2441be83bf0e4e))) (q (q (w 0x28fc589893f07aa 0x18744ce40918caa 0x24fc1ea84b9097a 0x105231dca3f1626) (w 0xa6431d4415897a 0x6bc38844bd934a 0x1c5c1168295036a 0x105420e84ad097a)) (q (w 0x12cc16f80370076 0xc6419383f90982 0x24fc1ea83cd01fe 0xdc41a78a3f1626) (w 0x2a2c1df83c90e62 0x2bc4fd87290162 0x1954569809106ea 0xc4c026857a882b))))))) (q (q (q (q (q (q (w 0x2c454584151136 0xf24193865506ea 0x2b4c0488729077e 0x2c4c49f83d50c06) (w 0x2c0c3318ad3147e 0x2c7a048c655077e 0x2c0c04886b10706 0x1e1a048c655077e)) (q (w 0xc941c1837d0702 0x10544308764882b 0x24632a8091064a 0xefa0fbc1f70439) (w 0x4d446940918122 0x87615e887b1182 0x12ce56f806d0ef1 0x187c41588d302ae))) (q (q (w 0xe0c1c0886f07b2 0xaf41888037043a 0x195404887290cba 0xc941df44bd877e) (w 0x2b74249457b897a 0xf6430fc7cd10fa 0xaf4393837515ea 0xefc18c857b0122)) (q (w 0x2a32048c655097a 0x49438b44bd8f66 0x18ee1118a048af7 0x1f6c176888108a1) (w 0x1c4632e88d315f6 0x24429e83b90b1d 0x16841dc853e8e2f 0x8a42bd89fa8773)))) (q (q (q (w 0x2d2115c7170456 0x124c00d857b817e 0x2bd443d88d306ea 0xe0c1df8091057a) (w 0x1c4443e47298caa 0x1c4c569471187b2 0x8ac3888a3f082a 0xf241e7837906fa)) (q (w 0x1ac41df86550122 0x2b4a048c6550f46 0x180e1df83250c06 0x7ac30187d306e9) (w 0x1c5c25c84c10772 0xc64393865b0456 0x24fc1ea83bf0caa 0x195443e8a3f1626))) (q (q (w 0x24419286b107b2 0x1ca458f422b877e 0xc64393865b0456 0xf640488325063e) (w 0xd22048c3bf0caa 0xbac3ed422b8dca 0x2c0c33143498cba 0x12e615a86628773)) (q (w 0x24433183ab10ed 0x24432c83bf0caa 0x14c5074091877e 0x43c08984e0877f) (w 0x180e00182e68983 0x211232ac8870529 0xe141e6465987f6 0x1b963c984ac8d63))))) (q (q (q (q (w 0xd341ac87cd0f41 0x20b433147118706 0x130e04884c28e27 0x17ba2ddc5bb0b11) (w 0x2afa38bca51085a 0x228c228472982f6 0x6400a83748e83 0x1ece0488b068ef3)) (q (w 0x1f4e085810509c1 0x1d623d3c0910f4d 0x57c27747598122 0x15023f2c5430b8a) (w 0x21de293850b0202 0x16d243dc10909fd 0x1702460c5ad0866 0x292249fc5db0866))) (q (q (w 0x10dc2d949a58122 0xecc1b949fb8b5a 0x28fe20388528767 0x1c5e52887170b89) (w 0x26c2524c33307a1 0x41443d4a51823e 0x279e12389e690f7 0xe7a545c091073d)) (q (w 0xf421cfc091142a 0x2afe1998a8d8246 0x16b42a1810b09dd 0x16b426385ca95a7) (w 0x178426385b095bb 0x1a3c51385b6960f 0x2444aa86988d1f 0x209641288cc8d33)))) (q (q (q (w 0x27407bc09101ed 0x290e1338a42944f 0x171a3b5c17b0ed5 0x17ba589c5cb098a) (w 0x177258fc5f3098a 0x1532598c5e1098a 0x2922599c551098a 0x13142f44a49824e)) (q (w 0xe043314b398bda 0x2d0e11486e2967b 0x14fc220866109d5 0x14725a2c59d0a4a) (w 0x21dc43d8501021e 0x21ee13e888c90ef 0x15442cc80d50f79 0x2236048851b0a6e))) (q (q (w 0x169c29f841b09d5 0x16a5a3c59d0b4a 0x24407c405b82b2 0xece04883b281f3) (w 0x1e7a08bc11704a5 0x1df25a4c34d06a6 0x2443de477d8122 0x1e0e04887828f7b)) (q (w 0x138a321c0910c85 0x4463e9851d0222 0x1e7e3cf8b4912d1 0x1f4e23884770bf1) (w 0x1f4c2cb846b0b31 0x172c21985f29693 0xec448d882e9697 0x24ec05881309237)))))) (q (q (q (q (q (w 0x24407d493b8442 0x3f604880fc81f7 0xd9a1d0c0910741 0x2441b443678122) (w 0xd96048836486d3 0xbfa1d1c0910745 0x24418042ff8122 0xc0e04883028603)) (q (w 0x1dca309c0910c25 0x2443aa47738122 0x133604884cc8eab 0x1fea178c09105e1) (w 0x24440947fb8122 0x282e0488a0a9027 0x1d1a52bc09114ad 0x2444d647478122))) (q (q (w 0x28460488a10935b 0x11723c0c0910f01 0x24451a445d8122 0x3d604880f4946b) (w 0x2b823f0c0910fc1 0x24458b4ae18122 0x2c960488b24962f 0x199a102c0910409)) (q (w 0x24434546678122 0x24604886188d17 0x1f0a30cc01513d9 0xe9419d87a3105a) (w 0xb8406a87690746 0x17ac36085df0b92 0x1ffa360c4c315c6 0xc94228879905da)))) (q (q (q (w 0x27b616f83a08ed3 0x3544f68a91061d 0x12d432580ff0a9e 0xec429a83a5064a) (w 0x201c39549ed8bbe 0x201e19289ed0706 0xc3c02683bd0a9d 0x3fc19284b505da)) (q (w 0x14642b3854e93db 0x16a448882730a6a 0x101c24384ad0316 0x14644f6844d08a2) (w 0x1e8c39583950baa 0xc94403870d079e 0x10142bf870c900f 0xc94403839111fa))) (q (q (w 0x11940b68910900f 0x10140c7848f092e 0x1bfe1c886ff11fa 0x165a4f6c4b50ea1) (w 0x1a2c04e80a70436 0x12b40c5891103ea 0x177c2038487091a 0x146422684510f9e)) (q (w 0xde43958395083e 0x198c3d185d50eca 0x1a2e40384af0dfe 0x244237fcb370a9d) (w 0x1e4c4bb84ad04e6 0xec423187938e9a 0x2a4639c838b0662 0x13402981af05e1))))) (q (q (q (q (w 0x177c561854e966f 0x14d419b84fb096a 0x3e2548c68b1522 0x1442a74ac381a6) (w 0x1a2c19b84fb1522 0x1502345c8070b92 0x12bc1b24807877a 0x287c115853c9523)) (q (w 0x162405383648457 0x161a50fc4af0a16 0x1344034a199432 0x41c1de4807861e) (w 0xd9a5a7c541169b 0x8ac07d4b518456 0x2d5608384ec96a7 0x25d43cc800311e9))) (q (q (w 0x2d5e06b8a0292eb 0x16425acc4b501f5 0x2d6e2e785490eba 0x2a42505ca0b1575) (w 0x5c0b14abb814e 0xd403281b0802f 0x7ac5ad4b5d82c6 0x6ba5adc5910b46)) (q (w 0x164a458c1ad1162 0x52c50d4b5f85c2 0x13c07d4a1b81ee 0x28e651c84f096c3) (w 0xe7619e82e10739 0x2d8e279804f0a8d 0x229a30ac0150c29 0x288c15e82bf002a)))) (q (q (q (w 0xafe001820711f6 0x2d9651183830fa5 0x12bc22181b5035d 0x57401b803b096e) (w 0x17d41ec87df07ee 0xc543e98af50f72 0xab415f821d0fba 0x288c15e8b651006)) (q (w 0x236a0aec20711f6 0x57415e889b07b2 0x81c47d8a230006 0x2d9e3bc821c857f) (w 0x2d9a5b4c1470d69 0x57438e8b65057e 0x57610388fb1446 0x6d40dc88490b71))) (q (q (w 0x2a8e1018aa2857f 0xc025b2ca310a69 0x27343764b6b8562 0x57425b84af09f6) (w 0x273618a83d08ddb 0xafc25b84af0885 0xfdc3768121139a 0x92c53585f5109a)) (q (w 0x81c47d8a230712 0x6fc55141218fa6 0x23ec29088490542 0xe241258493040e) (w 0xbc409287d31446 0x1dca090c4bb0242 0x12bc29a86a90412 0x16a2104c5a90976)))))))))) (q (q (q (q (q (w 0x5742e480511512 0x81c08a84fb154a 0x8242dc42bf81fe 0x3fc15f854f0242) (w 0xafe40283008243 0xf42290c34d11b1 0x1c4e1e686ed8e26 0x1c4a402c2b105f9)) (q (w 0x288c3e983890242 0x4743c084fa8243 0x23ec25d891b079a 0x28c0ae85c9040e) (w 0xe0c09085190212 0x4241048a230fa6 0xa52104c1210a32 0x2a92424c4bb095e))) (q (q (w 0x93a104c2070412 0x41c07d484d83fe 0x3543de48d980a2 0x82409385b89513) (w 0xe0c27d8a230e26 0x12ec46c8a230fa6 0x2a94051815d0b92 0x5760908519040e)) (q (w 0x1f3a104c32b0cf1 0x244439c86798842 0x1cac3dc8a3f08c6 0x165c1fd88510412) (w 0x1b042a747d382ba 0x198c29a89b30be2 0x12ec25787a3075e 0x8cc4888421096e)))) (q (q (q (w 0x298c1c18a3f0d12 0x1b060ae85970fa6 0xf1423187930251 0x1b0419b83310e72) (w 0x12943898689047e 0x165c3e98a630706 0xb8417f46c182ba 0x1f4e51383728f27)) (q (w 0xd3c0a081770135 0xdcc5208649081e 0x2bc11f80090e32 0xe0c3bc812900c6) (w 0x2c41d587568137 0x16419384d70f46 0xe0c3bc815d0b2e 0x8e43df899c9447))) (q (q (w 0x1f545828387130e 0x1e8a04dc3830136 0xe1c18c87a1093a 0x17c26b80b10eae) (w 0x5742cb8a230136 0x26e1c187790d82 0x4a4398834f0fa9 0xdc02c80af0cba)) (q (w 0xaf43e68b6706ea 0xe0c0ae85970136 0x2bd43ea81288137 0x188c18880af064e) (w 0xe0c0ae8597057a 0x116c398409b8136 0x26c3abc3830d82 0x1e8c1c386628137))))) (q (q (q (q (w 0x34407b409b8136 0xe0c1c3888e8ef3 0x1d5c40a87cc9447 0x13ec0de8a230e62) (w 0x26c08f811d0b72 0x17d425d84af01fe 0x1cc204dc3830d82 0xf44388c31f0e22)) (q (w 0x1b041c1809b079a 0x16e4111860a8137 0x14d43ea84930206 0xf3427d83a906b2) (w 0x12bc1f883270e62 0x17d40ae85970976 0x132c17843a98d82 0x205611181b50eaf))) (q (q (w 0x14d428c87eb0bbd 0xea41e889b1072a 0x6ec3ab43a98976 0x22fc2c14757836a) (w 0x12ec41b84cb15a2 0x5742cb8239096e 0x17542b385a8917f 0x165c349854f0a32)) (q (w 0xa42511c09b02ba 0x2056149887b102a 0x14d451185b90d52 0x5742cb84bb095e) (w 0xea407f86c10bea 0x153c04d85d514c6 0x6141ec89129447 0x2a8e02686129227)))) (q (q (w 0x2bd60ae85970d3e 0xec44b783070791 0x19141fa84cb0362 0x2bd41ec89131082) (w 0x165c36085b902ae 0x28442c1491382ba 0x146427d80a51226 0x47c08c811d0b72)) (q (w 0x298c1d480ff1446 0x26e2a7809b0baa 0x125c1d4c3f70c1d 0x26a428c823f072a) (w 0x17d40ae859709f6 0x153c04d85c90d82 0x1227 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1226679837741495606097674426274549346397913122),(11,1035927981128999055),(15,1035937327380496551),(16,6124994650490130194503),(23,544755279439118145865691332752),(26,96768768655499),(35,4787153802823830214726680507973770),(36,16175136961),(45,1040428282691068039),(48,932341341542989959),(58,516155),(62,58336906516558436010918024),(67,16174817343),(68,8117414157133615882380),(69,954862089062776981),(72,8486204891527316242454),(74,73751411801025943633633427),(76,869293696008462448),(77,136903090167922),(92,117659959230615),(93,409860003831472142),(109,1278107),(110,116562259992776),(115,66801121396443998319747208),(117,66498041368780108440174737),(120,517946396499173414),(121,14362787926),(122,3357451553647590817806),(123,279240771163602966),(124,279240771163602958),(125,279240771163570190),(126,279240221072211982),(134,85772108693537),(136,85771571175457),(139,614076596982460083579682824349),(144,84120626413623),(149,9187564032779745624237),(150,163355144567727868511113725296057621217314),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,117658482778198),(156,92918531571846),(157,95117554827398),(158,99515601338502),(162,136355079839911),(164,1035858154019414046),(165,409860003831472150),(170,932345739924816007),(174,7986888759),(175,3947868970543292342289),(176,1035923583082487942),(177,1035927981128999046),(183,118760209195161),(191,11678351531),(192,11544125578),(193,927820695726317583),(201,1121528813870096557),(202,124806650757288),(241,1080969475564880016),(242,4280162589091381600311),(247,12215287987),(248,12081062034),(251,64079857665644473118539925),(256,7674777888649368436870),(258,136352395354240),(260,136905372786893),(270,8523368657784717525126),(277,117659959230487),(299,270248416591036442),(300,517946946456313898),(301,85765933981746),(302,14362869846),(303,32438948806682),(316,828762948831158441),(320,4353949547791886106646),(321,516143),(322,1117027412192166038),(339,15906513073),(351,65289926854581615318982670),(352,1040455772629557383),(355,8486470661086043586694),(356,828762948898177171),(365,1049431081818857606),(376,11677450286),(377,923341288442667156),(378,1085489020795486384),(382,481935193277063238),(383,495439944778072078),(384,495439944778039310),(385,495439394686681102),(386,9002952466407603216561),(398,116562259992721),(401,33249260347934903160397866),(407,132505379938449),(410,1121528812594897041),(420,1040453024387563727),(429,127558852468911),(431,1085473625686335657),(433,4353827965996922167366),(434,531473140380483606),(435,531473140380385302),(436,531472590289027094),(451,136903627759817),(459,1121523314298642585),(461,2393609092689340831525873215946779),(462,4243233072696968011855),(463,702612125512253499),(464,50583642390554),(465,50033282596890),(468,1049400840886427665),(472,14832697501),(473,7969961796231957798986),(474,517964540790104138),(475,927792106880352282),(476,14832820431),(477,463918595744325646),(478,3210012709596625575950),(479,3947959048583220944913),(491,7121267468502220062867),(492,227),(493,544971292731129894),(494,120960172171409),(496,35667554925223303713710150),(497,101167352111273),(498,132504641339545),(504,136903761993935),(517,75264487744112721952964777),(522,1085493968597868751),(523,1035926881885814886),(524,486447588594638895),(525,4169446095851568226321),(529,680093575471693855),(530,1098999269116313773),(544,1572927),(556,132506722099376),(557,1121528264047395029),(558,79171951124512),(560,1080982672120594589),(567,16644751479),(573,126458199982199),(575,123314861355260900778098742),(577,4722911482202070376473),(594,16712081601),(601,4888632711090444262899068058214543),(604,121510464970951),(606,127008761110697),(608,702640711069343769),(609,70376663924798),(613,1040432681274704047),(614,576523981604839483),(615,932341891634380939),(616,8523206506205483950226),(617,80273610948638),(618,1035908187906162790),(619,80273610948722),(620,455617249454590607030151929870),(621,1080944184179867760),(622,702641815480746012),(626,391843406298734618),(641,684627416971264024),(655,1116991675178483832),(656,69823620516521145634390166),(668,1035908187906162799),(669,1121530463808970936),(681,4243215040154167599151),(682,819754099772031030),(683,85765866643483),(684,864771402066083904),(685,927840490828922958),(686,16108011631),(687,80273610948698),(689,414381198463688735),(690,64685206127272410331078795),(691,391845605254864921),(693,396364600662482975),(695,517964540790104090),(696,9187541526327286505660),(697,9187582063123053093072),(699,508942495779250208),(700,136903963279520),(701,6826115050925536198790),(702,8892375600151817486536),(703,1121526614914212056),(706,1121523863249158325),(710,810742502202245148),(733,9150449851754151936057),(765,1035943925054292115),(766,126457662546031),(767,14832836817),(768,113812943519882),(769,13691871367),(770,131956831797359),(771,33247747651866065744683025),(772,4722659247634904252433),(773,38689795484596856347164689),(774,105565331505215),(775,508963937799643153),(776,126450682552347),(777,292751570045681678),(778,14429577351),(779,8486150848330982481935),(780,824254950485975175),(781,118761216123083),(782,6161744005855139651682),(783,4949502224333669549936963355074711),(784,972895730972352647),(785,1040449725315334286),(786,977397681265098894),(787,4464621008333423632416),(788,12886392895),(789,54408119017795615619891334),(790,136354878636151),(791,13825359983),(792,517963990832963654),(793,5313175762413703004207),(794,648581022463950895),(795,113812742217870),(796,3948067152569081397327),(797,833229156942012438),(798,34156212980577554080808998),(799,118211527385238),(800,116010759012502),(801,2287643980713756401678),(802,1044962122311065775),(803,559606930624056423382736355374),(804,1121523864993988761),(805,132505648357536),(806,6752197464743073595478),(807,4722659249834732945440),(808,1085473625350676640),(809,132505648308384),(810,614073271218727776875710906400),(811,75264635363083714307678375),(812,75264524642109967430238414),(813,14497210528),(814,1040449725382910154),(815,13892845721),(816,27505977261037230997348369),(817,1810632),(818,819718358059868190),(819,927847081858039834),(820,13892821145),(821,7600851288121161212048),(822,869290946961080477),(823,106114617548960),(824,1040432131183337622),(825,1121530462063755417),(826,824241204979908742),(827,136347428249630),(828,1121528813870252205),(829,869295345209041068),(830,136352327721024),(831,117660630048832),(832,1085473625686343855),(833,16175046865),(834,136352327802910),(835,132505648398536),(836,136905372663992),(837,136905371951218),(838,1117010363989803073),(839,136355549544577),(840,132505111470256),(841,136902151168153),(842,132504104575136),(843,4058639521273291726862),(844,6419876808651683659807),(845,1425471),(846,16107036702),(847,1040432130981970062),(848,14832771217),(849,126450683011155),(850,13825335326),(851,1035913683047817277),(852,85769557909565),(853,12886327359),(854,14765203601),(855,132505177284623),(856,120960708771993),(857,869293696008708238),(858,4058499894839288782862),(859,972895731307430035),(860,9150670557827942449320),(861,16107036775),(862,16443138194),(863,869295345141883022),(864,136905371869298),(865,1035913683047768091),(866,132505715417264),(867,16107552879),(868,936862533691826311),(869,1116994424628682904),(870,517946946456313882),(871,1116998273120780461),(872,6530642832140206948366),(873,477901680581132207316355334158),(874,6161744005855072501830),(875,1116998267818156087),(876,8486466158039661658246),(877,8523413693231168536710),(878,4464503913093844484121),(879,270248416054075421),(880,11879669898),(881,596758433233301061579059953696),(882,75264635367607107359219900),(883,136351119769643),(884,132505379938511),(885,544971292731113504),(886,121510532145312),(887,96216797241383),(888,106113610784817),(889,810742502202146832),(890,864757652734271518),(891,126456723005504),(892,136355885293748),(893,4353683833214512390169),(894,4464643520833666670617),(895,85772108447777),(896,516126),(897,103915594293390),(898,96218677321870),(899,114363102224523),(900,98968060395688),(901,1085497268072218825),(902,132505916866767),(903,69521130766659259036942470),(904,9187559534128390611151),(905,14497276064),(906,968389382498779286),(907,16107815023),(908,118211393167510),(909,1062970470956474549),(910,1040449725315760270),(911,995413729243398294),(912,1085485721589465289),(913,9150670554527931424966),(914,134704738697416),(915,14564384972),(916,32341680539510592244146190),(917,16711885004),(918,1116998273120706712),(919,121510196502728),(920,14228791503),(921,132505044336838),(922,106115020226720),(923,968388829588406417),(924,16174973137),(925,14497194144),(926,9150548945243297022104),(927,1121502422503882782),(928,1085481871218172070),(929,106115221528736),(930,14765596832),(931,576525630670594095),(932,119310837670039),(933,4722659249284238778385),(934,136905573990569),(935,6715398548333900587023),(936,3210012709596625584153),(937,120960037953681),(938,576527280475324478),(939,69822255308784818331197457),(940,481935743771099215),(941,136903627784342),(942,391843957598208031),(943,14497153184),(944,1121528813870252208),(945,2914864804417272758289),(946,14497218760),(947,14564294809),(948,8892366589103936438448),(949,3948044634570407501871),(950,9150670554527931408584),(951,8892375597952793968813),(952,3357573150837261385745),(953,265729972281516054),(954,9150670554526924595375),(955,1040449725517127830),(956,698092029250625558),(957,114363102093451),(958,8486430085806295597103),(959,4243215057748501389391),(960,2914864804417272725521),(961,2914878315216154837009),(962,136905372696736),(963,9150670554528199868616),(964,1085494518957400233),(965,9150670554527864299720),(966,1035925232752582790),(967,100067235586094),(968,13893116057),(969,4058765631409378418702),(970,3357699264821437128733),(971,9003096605237595209901),(972,8486466158589753508040),(973,106115490029721),(974,481918149437308975),(975,8486497688185728516296),(976,9187577558973267239112),(977,136903963369680),(978,8486331036855090684078),(979,414381199000559647),(980,14564319433),(981,15906570445),(982,96768767647783),(983,116010826260627),(984,1121523315976634537),(985,702593979610554390),(986,1121523315976364201),(987,8560329705974331457736),(988,1121530463808970968),(989,132505111232685),(990,247715023881977881),(991,1080992019110232231),(992,1121496924475826311),(993,9187514494833246453960),(994,508950193568473105),(995,35667370430758769427931215),(996,9150548945242827260056),(997,1049444828667314345),(998,1040450275608510671),(999,1121528814205984976),(1000,4722659247085215547417),(1001,65289927304931679297331226),(1002,1121530462130938039),(1003,4722897966455654572094),(1004,136903694680245),(1005,1040449725382910156),(1006,114363102494918),(1007,1044962122311327951),(1008,8855401011472950493216),(1009,391843406298734606),(1010,7600707119599589916719),(1011,8486479672687237652682),(1012,13758603409),(1013,3357699268669660700697),(1014,770176016668516450),(1015,3210026236888182112281),(1016,508942495175229454),(1017,2914851293618390646801),(1018,5940243438988997902361),(1019,1117024664621359281),(1020,2914864803867382726673),(1021,414381199000559645),(1022,69521130771167260804972683),(1023,69521130771167260872106184),(1024,8486466158589753524424),(1025,118761685942470),(1026,896275155826376783),(1027,4219253765793649427726270409736217),(1028,616564265231226961725015588896),(1029,116009685147786),(1030,72542670448848202592682128),(1031,131956832059503),(1032,129757137494162),(1033,576523981604708414),(1034,571983611228968481653965422624),(1035,96768768704678),(1036,15503769766),(1037,1085494518957547718),(1038,1085473625686147217),(1039,1121523315976626377),(1040,132506990485703),(1041,127008761258150),(1042,4685689757393953524971057977983008),(1043,1040450275608019079),(1044,132505916833952),(1045,132505916858528),(1046,14430118089),(1047,127008090284233),(1048,517963990765748250),(1049,534854176828936409132123234440),(1050,1085473625417711761),(1051,1121502422705299632),(1052,8560329705972183711912),(1053,100616455241874),(1054,9150512902143969075257),(1055,136903762043084),(1056,1121523315976560841),(1057,1040450275608289415),(1058,8560329705974532849870),(1059,136903761952921),(1060,535964093543481376),(1061,1121517817142968477),(1062,9039769388963176186008),(1063,9187518998982964994201),(1064,136904768413877),(1065,1121523865061089449),(1066,1121523315305275561),(1067,972895730904776839),(1068,113261912383542),(1069,9039872971204916986007),(1070,932356186828841099),(1071,136905641001160),(1072,118761685901513),(1073,15436726383),(1074,16711811232),(1075,118210788794518),(1076,819750800968704143),(1077,106115221397649),(1078,1121502422705299616),(1079,121510599155912),(1080,8855486620551492485288),(1081,972895731106373779),(1082,3357699267022003896351),(1083,105563586494497),(1084,14564352146),(1085,4722875425365692899360),(1086,9150666051479267893455),(1087,1121523315305160857),(1088,100067437764751),(1089,517963990832963606),(1090,4243161012903637934105),(1091,1116992773347090489),(1092,968387729405624455),(1093,33248374904215516744073247),(1094,9150404801464227528795),(1095,118761216082077),(1096,131953610055734),(1097,1067467474789294278),(1098,119309226336310),(1099,4058499894839288782865),(1100,1085463729074946190),(1101,932356186829086859),(1102,119311374639250),(1103,96218408665226),(1104,75264487744095128357609640),(1105,130303940485286),(1106,1085463728604979342),(1107,932356736584630410),(1108,120960171901073),(1109,106115020095641),(1110,106115020071065),(1111,869295345544462493),(1112,8597218666330316988586),(1113,1040428282691272873),(1114,132505111339181),(1115,1116998822540869789),(1116,869296444452053046),(1117,3357586662186302021646),(1118,576949579437753854169768378502),(1119,616563962151438033149499932686),(1120,113262583472192),(1121,4058765635257266298927),(1122,9150670557827942441133),(1123,130304208887976),(1124,98416425255046),(1125,1085484072322023622),(1126,1040432681274695830),(1127,788210208669253766),(1128,1121526065158389941),(1129,1040455773166624934),(1130,7342335626572483805222),(1131,1035927975893532719),(1132,2914864803867114258449),(1133,69823804979453883109982342),(1134,1080943079298834479),(1135,106114483224721),(1136,74962293209700666021634215),(1137,75264635255000071962632344),(1138,69517477788854081183932474),(1139,127008760782983),(1140,1121528813198770333),(1141,972895729025728659),(1142,1121528813870399654),(1143,118761484574880),(1144,136903761977504),(1145,127008425763015),(1146,14832722058),(1147,136902151209113),(1148,1035947225669755014),(1149,15436529783),(1150,1121528814205796553),(1151,79170139185167),(1152,113259361722383),(1153,1098999269116354733),(1154,2914864812663677116438),(1155,8006404891980710993951),(1156,131951865233435),(1157,136905372303390),(1158,927847080649941007),(1159,797233348962942992),(1160,98967590600818),(1161,616537665284464051283565076512),(1162,7121253958802984001682),(1163,98967590600762),(1164,98967590600794),(1165,127008425828509),(1166,810744701695393960),(1167,98967590600734),(1168,12214329375),(1169,1491007),(1170,864749957629435968),(1171,12215238719),(1172,864790096045736000),(1173,12885426239),(1174,34760676079558595959185450),(1175,963879731866034322),(1176,101716571013289),(1177,121510397894802),(1178,1117025214175502509),(1179,101167351849095),(1180,132506722140336),(1181,64986515114354248252702858),(1182,1121502422503882887),(1183,13825335386),(1184,7084360467906450227263),(1185,1121502421899878560),(1186,7969961829223346929810),(1187,1040455770549117063),(1188,38690090848697359412887599),(1189,14228791441),(1190,74962256293718160435437736),(1191,103916131229862),(1192,828762948562706567),(1193,9187577558973266985127),(1194,3357663238224448061471),(1195,1040428282691289257),(1196,12416573609),(1197,1121528814205984944),(1198,131957301805227),(1199,132505916866772),(1200,7637780809464317075622),(1201,136904768684213),(1202,136905372663989),(1203,134704336085199),(1204,69521204589671502350762184),(1205,62264992867876677941059626),(1206,1117024664621359272),(1207,131957033476281),(1208,1121523315976298665),(1209,113813010899089),(1210,8486497687085747134664),(1211,1099008064873668765),(1212,1121502422369714342),(1213,1117010365533331514),(1214,1117024664621293736),(1215,932341339932188702),(1216,963853886832238615),(1217,391843957598109727),(1218,106115154485408),(1219,1121523865061171383),(1220,869295344739156113),(1221,869295345141883040),(1222,70428415436174596618125454),(1223,1080981022584717456),(1224,32342566113845914806902847),(1225,1103483076057931942),(1226,64986515114354246910296094),(1227,8597218685024632193230),(1228,106115221553325),(1229,106115221545133),(1230,101167352152230),(1231,517962341497946134),(1232,990911229463224480),(1233,118211460300960),(1234,70376663924795),(1235,1099010264769462444),(1236,3210089279036695240729),(1237,7822360836893427728552),(1238,4722884455656503885871),(1239,927841582420713487),(1240,136903157612701),(1241,1121528814205788361),(1242,4722875446807444717585),(1243,409875400350056474),(1244,824254949143756935),(1245,98967590600871),(1246,128106460790951),(1247,810742502202335366),(1248,106115154485424),(1249,7121267467952464429224),(1250,8855306450726129352848),(1251,1425454),(1252,69521130766643865874161798),(1253,75264635363083714307678358),(1254,14496825425),(1255,117657945194519),(1256,355810761995763743),(1257,8486331036855224877224),(1258,648550785088839695),(1259,8523413690482456576143),(1260,1121502422705234089),(1261,62871780211568413543907354),(1262,9150666051479267508390),(1263,1117024664486740134),(1264,8006783227888810475654),(1265,106113676853264),(1266,7121168354119737008158),(1267,869290946692645017),(1268,136903225057464),(1269,1121515614361501830),(1270,4759651801778912182297),(1271,1080943078694838302),(1272,968375087236792467),(1273,1040432681274720431),(1274,106114684625049),(1275,932341341543014539),(1276,10201063448),(1277,1035941176878686272),(1278,810742502202212376),(1279,98967590600810),(1280,98967590625448),(1281,32989308600346),(1282,517946396499173398),(1283,15435948079),(1284,100059182391339),(1285,702595628877996046),(1286,75264524642109965081100456),(1287,481917598943272974),(1289,33249260316405857410867217),(1290,85768014356507),(1291,7600743148397011410975),(1292,69519949891262831195979823),(1293,5755794012650479018006),(1294,532543),(1295,475423986818769702332698083392),(1296,9187519004480322003148),(1298,13825335343),(1299,680077630741143578),(1300,995414824928854044),(1301,1035911484024561697),(1302,869298093920878737),(1303,1099008066215911581),(1304,10537345169),(1305,1121531013564604623),(1306,927820693310398496),(1307,644064778452729887),(1308,963849490866233359),(1309,8523413693231168536719),(1310,70126220951324129169359015),(1311,1121528812863414441),(1312,136905573728409),(1313,4722659249284775673885),(1314,132506990280849),(1315,131948845293658),(1316,118760746262673),(1317,132506721845393),(1318,118761148645521),(1319,8855139796090580492315),(1320,136903157883037),(1321,1098999267975372960),(1322,833262149673730190),(1323,265742616665235481),(1324,118761484189841),(1325,119311039062169),(1326,1085495617529675945),(1327,4169256928722756698144),(1328,120960776306895),(1329,15436791927),(1330,1121528812259319953),(1331,5276160652335521194009),(1332,113259899117592),(1333,1121528813870317752),(1334,824254950418817166),(1335,136903694655641),(1336,58035154348193384763744282),(1337,15435948062),(1338,896279553872953431),(1339,131955220668463),(1340,9150404794861318774800),(1341,828762946549137542),(1342,828762948831117480),(1343,7600923328665922953231),(1344,33249408052505077646352398),(1345,1080949679992332315),(1346,74959156740724048504545294),(1347,3209999211442194341917),(1348,409857804741091353),(1349,50583642456090),(1350,118761215697041),(1351,963870381855465495),(1352,581012736281559062),(1353,819705163584626715),(1354,136903694917816),(1355,3947895998188370518033),(1356,136354877857822),(1357,1080962878159519856),(1358,581027580426731570),(1359,797180567908302879),(1360,98967926169768),(1361,644050482989621270),(1362,12214788126),(1363,126456051982451),(1364,62264992867876677941059622),(1365,136351656632410),(1366,1116998823144915064),(1367,23878572599384038466363409),(1368,131948911910955),(1369,1080963428250927248),(1370,113253590360079),(1371,126451824091242),(1372,8855364976073895190575),(1373,4759656335618532106265),(1374,702595630622834702),(1375,118760745934993),(1376,1085497266461581488),(1377,2287661995112265916430),(1378,85771571576879),(1379,132504104665261),(1380,4169446078257234698257),(1381,864726314974961678),(1382,136903694672053),(1383,3357699267020460384281),(1384,103916198355110),(1385,927847086018904097),(1386,26296424184570101287297041),(1387,8855085706165807865899),(1388,15435972719),(1389,8854941608568777072662),(1390,1117005970171502670),(1391,8892371093253386789040),(1392,5312941542245918826518),(1393,16644882551),(1394,127006546518185),(1395,1116971880411979792),(1396,136349106495504),(1397,1049439880529477801),(1398,936862535571259531),(1399,1080990362393010288),(1400,131956831346800),(1401,126457662595150),(1403,1040450275608486038),(1404,69520355917831526730317998),(1405,8523373161384681005198),(1406,9187347844052834156712),(1407,8855504605810728960144),(1408,31887917817883),(1409,14430101705),(1410,616568195125877223662843969680),(1411,136352327802970),(1412,1040455770616176806),(1413,65289853522526062416937096),(1414,117655731068958),(1415,9150512881256066572303),(1416,83572548124705),(1417,1117024662808698958),(1418,1080949679992348697),(1419,265729422391451670),(1420,114362900807833),(1421,1085488471039279257),(1422,132505916407961),(1423,136355549028458),(1424,26297051441422601822609425),(1425,7121235942205115662496),(1426,8892199938872944361518),(1427,1049435481946030249),(1428,15435948090),(1429,126454307086364),(1430,15435948122),(1431,9150233644879191466009),(1432,136355549028442),(1433,136355549028382),(1434,34156212967058508525854737),(1435,6494019569317285339151),(1436,1117024664419311718),(1437,10469466139),(1438,14832836823),(1439,106115154436265),(1440,8523413688828961087626),(1441,596758433233301061579059945504),(1442,62266763962518419779567648),(1443,1080977169931001914),(1444,16644489335),(1445,136353267253359),(1446,3210012709046467043342),(1447,58031649363235488537911310),(1448,64684246648837511576215622),(1449,64684246648806721492082702),(1450,7084198277837396107289),(1451,409860555399315485),(1452,580981946197393422),(1453,8486466144289927512120),(1454,569514684466392652439331405958),(1455,819705165262708790),(1456,2287607951916737413137),(1457,79170877382671),(1458,84122371244060),(1460,6161707942969434431502),(1461,896276804355612686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244c09189a90a31 0x153c04d85c901fe 0xeac1e94a118baa 0x3241ae894b055e) (w 0xe545208905013a 0x26a428c8397047e 0x17240ae85970976 0x28442ea854f0136)) (q (w 0x4145b285188193 0x3262a780c90212 0x32427d810b1225 0x14d2064c54f0baa) (w 0x3fc08283cd1236 0x3241c18712920b 0x1a5c015819e9227 0x27c1ba80010562))) (q (q (w 0x12ec309809d0142 0x2b12000c055096e 0x246c00085190246 0x26c2e485690b7a) (w 0x11fc36085f50372 0xf7c0ae848106c2 0x153c0648383120a 0x7dc065402b9226)) (q (w 0xdd4014898f07d2 0x2bc11f81230c92 0x16f40008519072e 0x6e404d85c90ad2) (w 0xd8423f86c10bea 0x215442183df0902 0xe0c482815d0b2e 0xac3d189130a9e)))) (q (q (q (w 0xfdc40440018192 0x408e84fb0c1e 0x3241c189051226 0x17d425d84af0372) (w 0x26c2e4854f0d82 0x13ec1d4835a8003 0x1b042fa815d0b2e 0x4178809b0b92)) (q (w 0x216c249402b8976 0x23aa04fc157119a 0x6b426b893b0162 0x2860ae8597006a) (w 0x27c0e082331221 0x210c42a80a10056 0x417881570706 0xae0ae85970976))) (q (q (w 0x27e11989930925 0x70402d83d90db5 0xc370861880b7 0x23342658395016e) (w 0x55c11982c9013e 0x165c25d800105e2 0x132a050c02b02ba 0x16c488823d038e)) (q (w 0x16e0ae859702ae 0x1462064c1571339 0x32411f8783014a 0x1754050805b09f6) (w 0x153c0ae85970056 0x4178809b0b92 0x704488402b8976 0xe5443f84cb013e))))) (q (q (q (q (w 0x42c28c84fb047e 0xbc40ab802b0212 0x5742cb84bb0002 0x236448740018a9e) (w 0x12ec46684cb013a 0x5742cb85b90472 0x1d5c55988be8057 0x8e42fa84bb00ce)) (q (w 0x274202dc15d0b2e 0xa944a781b5028e 0x16c27d812710da 0xac2c180550472) (w 0x165c2dc86930a32 0x1724360800102ba 0x244202dc54f0136 0x262443682a50316))) (q (q (w 0x177a033c239024e 0x21b408f853501ea 0xe0c2ea80a500aa 0x41c4da83f7130e) (w 0x16c03384fb0eae 0x172411c802b0b06 0x12ec36085f50136 0x16e43498519095e)) (q (w 0x153c0ae85970002 0x1d5c4e8814715a2 0x160c02d806709f6 0x1a4c11c85190056) (w 0x165c25d80010b72 0x153c36085f502ba 0xd12000c09b0b92 0x1f541a782390f5e)))) (q (q (q (w 0x5742cb8a630706 0x5742cb8987132e 0x453183830136 0x16e1a783448057) (w 0x27a43df84651339 0x125c249815d0b2e 0x286167880280cf 0xd3c03387a30cc6)) (q (w 0x1b042498497132e 0x453183830136 0x198c15580a080cf 0x2860008a630706) (w 0x2840e3c49d091d 0x2860008a630706 0x18fc27d809d0f05 0x182c27d41f78666))) (q (q (w 0x1f0c3d0834f1296 0x42405087a303ee 0x19c111823f0a32 0x4531802b0b72) (w 0x12bc2a7809b0b92 0x17d40ae85970976 0x1d8c2e440018d82 0x219c29a82bd01a6)) (q (w 0x2b8c25d8119015e 0x11bc10285b90216 0x5742cb84af0002 0x2952015c5a90a9e) (w 0x243bb825500ca 0x20ec32081f3000a 0x19e0ab88cd0442 0x2b8c03386090b05)))))) (q (q (q (q (q (w 0x1464116854f0216 0x12bc23782050b72 0x2ba42fc815d0b2e 0x52c2ef40678002) (w 0xac033809b813a 0x16e4574810b0b52 0x165c2578001040a 0xdca015c54f02ba)) (q (w 0x2bc1c283cd0a42 0x19c04d85a88143 0x8142dc8ae90216 0x5742cb84af0002) (w 0x2b8c01580a10a9e 0x5742cb800108de 0x2b8c09180a08057 0x5742cb800108de))) (q (q (w 0x292c2fa40678056 0x51414a81b50372 0x153c084802b0976 0x12bc10285b9045a) (w 0x2b8c0ab85830bf2 0x26e0ae85970002 0x6d40dc86910be9 0x160c25782050b72)) (q (w 0x5742cb8ae302ae 0xac1be894b0e4e 0x11bc28c809b06ea 0x42442480670002) (w 0x19c28c822d0a9e 0x17e425782050b72 0x2860ae85970002 0x13402a86370b91)))) (q (q (q (w 0x95602c831083ef 0x28404e81f701f5 0x12ec0ab85830136 0x153c084802b15c6) (w 0x8142dc80670a32 0x40ae8597095e 0x12bc35482908137 0x8b42a781090976)) (q (w 0x165c25782050b72 0x28600085f902ba 0x3b4110894f0115 0x3ec068809d01d2) (w 0xdf4393804301f2 0x12ec08e891b0796 0x153c084802b15c6 0x8142dc80670a32))) (q (q (w 0x5742cb84af08de 0x1464050809b0002 0xafc07d408b80ce 0xdf42e484b70976) (w 0x22c18a894b064e 0x424015804d0117 0x16e403385190a9e 0x165c257846f040a)) (q (w 0xaa050c00102ba 0x14642a781090116 0x11bc10285b900ce 0x40ae8597095e) (w 0x7dc15e85c880cf 0x73c4ef408b80aa 0x22c1788a6d0362 0x12ec04d80a100ce))))) (q (q (q (q (w 0x11bc571815d0b2e 0x6015854f0002 0x27c2015c2f507a1 0x2c435b406783da) (w 0x26e05988568117 0x2442050c09d0c25 0x17fc2b8415d9336 0x88605d854e83ef)) (q (w 0x14ea148c16d07c5 0x2da1cbc2331326 0x6721d4c0030012 0x118c3dc416582ca) (w 0x460b280108797 0x130a0b2c3d910f9 0x4261447f885e 0x38c03e89108977))) (q (q (w 0x244203ec26d04d2 0x130a071c2470482 0x29241d8426d898a 0x39403f4521879a) (w 0x1fe1d882d90782 0x160c145805501f9 0x3fc1ee85c9145a 0x1f40b9891081cb)) (q (w 0x34403f80e504d2 0x135a03ec0ff0a42 0x5a4049856b0042 0x1cc134891103de) (w 0xd2c07480eb007e 0xde41e7894b06ae 0x8142cb87270baa 0x148439585f9098a)))) (q (q (q (w 0x1f41d787e901fe 0x131410280b90d96 0x153c39385d5014a 0x148439585f90a32) (w 0x1f22010c7e901fe 0x77419b808305b2 0x1cac39380210bea 0x863f480ff0a42)) (q (w 0xcdc01fc2f5079d 0x34407e407383ba 0x1fe1d783ce80fb 0x1f4074409381fe) (w 0x252c03485ff06ae 0x294010804d0126 0x81449085190baa 0x1c9c03985f5098a))) (q (q (w 0x1fa4290872b0bf2 0x86435854f01fe 0x153a034c9870409 0x146401084fb020e) (w 0x1ce25584548043 0x17e2010c0210dfd 0x10a4261407d84da 0x40c45b85348127)) (q (w 0x5bc27d83950173 0x153c010814103ae 0x2442068c0ff054a 0xa840c580d104d6) (w 0x13ea068c0ff054a 0x9bc15181d10172 0x344125824101c6 0x862a7802101fe))))))) (q (q (q (q (q (q (w 0x842dc810b0a9d 0x4145b240b989f6 0x2e401085b90a9e 0x1464084854e8173) (w 0x8601085b90172 0x12ea05cc2311221 0xc541e440d180ea 0x39656c84c281c7)) (q (w 0x3ae141842f1669 0x2da0b7c1070a15 0x229c18941ef8c32 0x9a618b83008463) (w 0xfd207ac05101e9 0x22142a042d982ae 0xd5e25a87f88697 0x1542290c2e11061))) (q (q (w 0x12d43b1453b9216 0x15ae2ab87628ad3 0x3322b8c2e10745 0x13e40918023047e) (w 0x1d8c04e85170b2a 0x8e07b87eb0f2a 0xabc091832d07a5 0x8c28b84f90cc6)) (q (w 0x8e25a87eb0ec6 0x2112066c0ff01ed 0x299c18743d387b2 0x18260d082f08b7b) (w 0x182e00580070c55 0xbc2307c31505f9 0x12d43c045538aa6 0x18ae11f81288c33)))) (q (q (q (w 0x1926171849d05f1 0x15621dcc3b90e19 0xc2c01b84db0992 0xdd404786210622) (w 0xf2425c873106e2 0x269a25cc3b90e62 0x1a5e12788e30286 0x2fc3a683d90c3e)) (q (w 0x2bdc32d84630926 0x12e41dc868f08b6 0x12e645a81de8773 0x206230fc3830771) (w 0x1be425646b78352 0x1adc0ef8143116a 0x107c228844d07fe 0x198c15782bd15f6))) (q (q (w 0xc941be83810f0e 0x77e1dc861f0d1e 0xee62d584c70b35 0x198c410870b0e45) (w 0x187e347870d064a 0x1b062dc84c70bf1 0x1a3c38684a10c3d 0x1b86231848e8c3f)) (q (w 0x7ec3a681871401 0x1bfe4ae84ad0926 0x604001805f1391 0x61c256417f82fe) (w 0x13242dc41818842 0x23cc3ee47238bea 0x107c20288008eaf 0x1dde228876108a6))))) (q (q (q (q (w 0x111c24489750959 0x1e0e3bb840507f6 0x198c4d984050afd 0xb9a3d0c61f0e1a) (w 0x1e542a6461b8c36 0xb3c3ee47958b2a 0xabc30f87af891e 0x12741e483a70756)) (q (w 0x18ac24947c98792 0xabc32d861f08c6 0x1fe63e4831f0632 0x118c3a686970925) (w 0x20260f585a69003 0x3fc29987f90f29 0x17740ef85d30cb6 0x2b6a3cac7a10992))) (q (q (w 0x4642a68517014a 0x13242e985dd0f2a 0x1e8432d80ff03be 0x13b43b8859a8f2b) (w 0x16bc2a080a50b62 0x196c08c850b03be 0x29c42a047a18f2a 0x1e8432d862b01fe)) (q (w 0x77c3ca85af0926 0xc7c157861f08c6 0x166a30fc7c90632 0x1e84293861f01ae) (w 0x16d230fc7950b62 0x24a23cac5f3098e 0x187a3d0c51f098e 0x131c28547f98f52)))) (q (q (q (w 0xcf455d48318a36 0x215631885b89093 0x215426386310bf1 0xac4583861f06f2) (w 0x18c60ef825d0e66 0xaba42ac0bb0d09 0xc941c587990412 0x18c40ef861f0ff2)) (q (w 0x16bc403850a8c63 0xe540ef84b50992 0xe2c06e886501fe 0x18c43fc868f0c3e) (w 0x1341de854c900f 0x220a42bc0ff061e 0x22142a6485b814e 0x215c28b48678e46))) (q (q (w 0x37443288070ba6 0x18c4347838b072a 0x1fe430f81df096a 0xf54461859a8c63) (w 0x18c416f84b10e46 0x101c25c84ac900f 0x107c3bb844d090e 0x12e630f81df0636)) (q (w 0x18c43fc886f0e56 0x16cc40381970c3e 0x1e2c19287fe900f 0x77c403878b8d1e) (w 0x1c8a3ffc6310ff2 0xde41ca850b0696 0x187c2d881df0b5e 0x4a42438a2e8697)))))) (q (q (q (q (q (w 0x70c0e4844d1252 0x1cac1e78769083e 0x21bc0ef8325072a 0xbc43fc861f0c62) (w 0xd2c25a85b50ffe 0x18c43fc81df0f16 0x1fe40ef878a8697 0x22144fe478b8c62)) (q (w 0xde4485812904e6 0x1ddc0e181c904ba 0x1ffe0ef878b0c3e 0x1ffc48c82730251) (w 0x70c0e48487095a 0x1a2c3bb84b9089a 0x1fe443781df072a 0x187c39582ed10ca))) (q (q (w 0x145a25cc6310f16 0x12e42e985dd10ce 0xd2c264837903be 0x3743c5861f072a) (w 0x1e2c3fc861f0716 0xd2e06c868481bb 0x12e61dc833d136e 0x77c58386c104ba)) (q (w 0x166a3c5c63105be 0x149a3fcc5a70992 0x17723ffc5330992 0x1502403c5b10992) (w 0x36442bc54d0992 0x1fe4403833d136e 0x187c39582090e46 0x1e2c06e863105be)))) (q (q (q (w 0x142a06ec1df04ba 0x201a0efc5170992 0x13242e9461f81aa 0x187c4f686318b5e) (w 0x8243ff885703be 0x3fc1e483830e56 0x3741e78123023a 0xe640368afa8f17)) (q (w 0xaa4156841f08a2 0x20c64f6883090cf 0x1ffc30f84b50fe9 0x215c09181df023a) (w 0x187e1c1863101ba 0x16ba3fac32701b9 0x187c432468d8d1a 0x198a30fc68f0fea))) (q (q (w 0xf2424e83ab0f5e 0x187e3fa868f0c3e 0x1f9a3d7c7f50f91 0x1f7441f88f90c06) (w 0x7441d8b508c07 0xac447c801f000a 0x76c0e7806d0622 0x12bc20a825d0ed2)) (q (w 0x1ab43d787a906f2 0x3743fa83cf0c3e 0x9741a58830803f 0x1f6c3428b070772) (w 0x3fc00f878b10ce 0x1fd406e86ad079e 0x1ea433187af0c3e 0x13417f401f8f5e))))) (q (q (q (q (w 0x24b206ec4b1035e 0x1cac3ca461f8962 0x7c3958adc8ed3 0x187c0bc80dc8f17) (w 0x1a2c36040dd85c2 0x131c39585ec8c3f 0x1cac58345ed8b66 0xc543b4861f01ba)) (q (w 0x146a360c32b0f16 0x287c26385991576 0xd8c15883f511c2 0x1c9c3b3825d067a) (w 0x187c2f683fb160e 0x113c3c586c107b2 0x1b061958379095e 0x21141b182b30bd9))) (q (q (w 0x2c1c30f83d9067a 0x12bc56e872704ba 0xd8e1958379003e 0xd8c3d7c38b0e71) (w 0xf4a1b1c6c10896 0xd8c3938445003e 0x1dfc34643638656 0xd8c2f6861f07a7)) (q (w 0x1e2c3d78727160e 0xbfa1b1c32b06f2 0x1b0625884c7161e 0xb843608a7f05fd) (w 0xe2c3c58769160e 0xcac18a801f0962 0x12d41b182f1066e 0x12e430f43638e72)))) (q (q (q (w 0x1a343b48b0705c2 0xab41be838b0f16 0x5ec44586848973 0x7c56e84b50962) (w 0x11440da87950772 0x7fc4c9468d86c6 0x1b060ab894f095a 0x13a427686eb09f9)) (q (w 0x15a607f85688dd7 0x1b322ddc8870b75 0x15a4342476984ce 0x73c375801f15ba) (w 0xf3c07f8451036a 0x70c3d086c106c6 0x11340b8868d05e2 0x1a361b184b508a2))) (q (q (w 0xabc39382d71089 0x107c1a5868c8d83 0x12e400f86c10756 0x17b21a5cb070772) (w 0x1e1c154838107a6 0xde41ec8b070696 0x2b7430f84b906c6 0xf4e395834b803e)) (q (w 0xb8413986c30745 0x17642f385a30d46 0xe8e00f85c3082e 0xacc3bf83e10bb5) (w 0x253a159c4b1095e 0x2aec2c543e18c3a 0x143419e83d507c2 0x12bc15985c10b8a)))))))) (q (q (q (q (q (q (q (w 0x2462159c01f0962 0xe8c159855b0efe 0x5c424384ad116a 0x107c228844d07ee) (w 0xf641e986590756 0xd2c1c1839504ba 0xd8c1bc801f0c3e 0x77c05288568567)) (q (w 0x1a3c1c18631072a 0x12bc19e83650566 0x1a3c1c1863106f2 0x201c15987230566) (w 0x13242e342b38566 0xf321a5c01f0b5a 0x77a1b1c3af023a 0x198c55f83658fd6))) (q (q (w 0xacc1b187ff096a 0xe8c35683648747 0xacc25a83630ffe 0xe8e06a835686cb) (w 0x77a1e9c36509da 0xf4c3ff8119077a 0xacc25a83cd01fe 0xf4e1b284ed00a2)) (q (w 0xf4c1d783a30ffd 0x2a2a1b2c36509da 0xcec3e943a381aa 0x219406a80ff0746) (w 0x198c1d7882d0ffe 0x18c415984b5074a 0x1f4a1d1c68f06ca 0x3fc1b28631096a)))) (q (q (q (w 0x35415983a3079a 0xcec00f866686cb 0x13b21b2c0d506ca 0xd943ff811d0ad2) (w 0xd9615983a3079a 0x201c1b280d90ff1 0x19843ff436590ae 0x1ab408c885709f2)) (q (w 0x3fc1b284c9096a 0xe8e40382b3079a 0x3fc25a8b2110ad 0xe8c0ef82b3079a) (w 0xf4e1b284c909f2 0xb841f0c05305fd 0x215c3f587fe8973 0xacc25a83d306c6))) (q (q (w 0x77e1d181df100e 0x17ba1e9c0a50c31 0xacc1e4831505fa 0x15a61b284c9100e) (w 0x22c421803d09b5 0x36c40082e50dfe 0xcb44a5846308b6 0x7c1b1807700de)) (q (w 0xacc1e683c90d1e 0x15a4158880280df 0x77c2e9806f131e 0xd94264801f0746) (w 0x2672037c2b30792 0x41401140778912 0xacc31888571506 0xd9426483a70d1e))))) (q (q (q (q (w 0x1bc1d787ff100e 0xcec513871e8047 0x219407f83ab096a 0x1a3c0118663105a) (w 0xd9426488571506 0x2a0c545806f075e 0xebc40383a510ae 0x8e03783650992)) (q (w 0xd02037c6530ebd 0x1ce43e7408b92d2 0xee407f885483bf 0xb9601182b300de) (w 0xd0627e84c709d9 0x1142172c2e5160d 0x73c1e483658942 0x1441788341066e))) (q (q (w 0x12d434282e500aa 0x2632172c0230566 0x118c1e586e10302 0x120429d82af027e) (w 0x13da1a0c3310656 0x1abc178834100a2 0xe8e02683c9066e 0xee63318405038d)) (q (w 0x123c27a844b01b9 0x13cc39c84630796 0x1abc178834100a2 0xf241d18315066e) (w 0xacc25a868b0772 0x37602682e50046 0x1ec21a0c57f08a9 0x118c4af43a387b2)))) (q (q (q (w 0xb9415980230e9a 0x20b40b683408773 0xe8c203879f092e 0x125c1268b52898f) (w 0x28fc20380dd096a 0xee4263813f1216 0x7c159802305ca 0xee607f806e849b)) (q (w 0x93601182b3049a 0x3fc01182b300dd 0x2d141ea876a898f 0x8fc11183b316b6) (w 0x4a41788497017e 0xe941d781d50386 0x194c4af83410cf2 0x12d415584050662))) (q (q (w 0x1a2c26382b3003e 0xd06170802305ca 0xbfe1e4831505fd 0xb8406e82b30962) (w 0x14c21a0c3410cc6 0x14ee2a583b39176 0x131c06e84b5075e 0x25dc29d45698682)) (q (w 0x15a44af82ab08c6 0xacc25a84210682 0x8c17284c701ba 0x14ee0fd86888683) (w 0x257c23184ad13fe 0x11144b189fe8ad3 0xeca2b4c3c90ad2 0x14921d9c569075e)))))) (q (q (q (q (q (w 0x3e42b4c0d501b2 0xbfa2f6c95f075e 0xecc17084b1074e 0x93426383411216) (w 0xacc01182e501ba 0xd0448585ed096a 0x8c17280dd098e 0x77a06ec4b50566)) (q (w 0x14ec37241df8796 0xb9217fc4650792 0xd06159802312ca 0x1bc33183c511f9) (w 0x9341a089190842 0x374159802305ca 0x25dc2b585a08767 0xcdc198846309e6))) (q (q (w 0x10841d983c912be 0x3742a383411232 0x8c172824d098e 0x154a011c2b3096a) (w 0x18ac2e1858b1162 0x16744bb81810446 0x101c225855b0d12 0xbfc03784b50dc2)) (q (w 0x118c1e483370662 0x1a2c159895f0796 0x8c1a5801f15ba 0x6060db828e81bb) (w 0x60417887ed1261 0x11142ad84990446 0xf5406e841d0842 0x1b942e185c504c2)))) (q (q (q (w 0xcdc23183cb09de 0x12c41e4895f05fe 0x2b7434585ad096a 0xd2c00f806f01fe) (w 0x23f206ec2b30046 0x198c20283c50afe 0x2b74159806f01ba 0x7e011834b003e)) (q (w 0xe8c2ad842103bd 0x2882011c7b908ca 0x19e43e78195083e 0xe8c23280230dd2) (w 0x130a011c7b90796 0x126c24740dd9282 0x247406e4181889a 0x105c29c891108e6))) (q (q (w 0x111c006800b000e 0x604203801f0842 0x11cc50e84c281bb 0x24a420b85391222) (w 0x7c006800b000e 0x130a126c181080e 0xbc4503801f11f6 0x11440e1828f8882)) (q (w 0xaba159c0dd049a 0x3e2172c4630c92 0x43414a42ff809e 0x124c4bb8223047e) (w 0x6d400f82b305ca 0x1144220818d03aa 0x101406e824d0276 0x11cc26141d58302))))) (q (q (q (q (w 0x281c0ea85b30b72 0x70c00f844105e2 0x75606e8451049a 0x26742fd88730f05) (w 0x130a159c4510f1a 0xacc14742e5803e 0x22d40e1818103aa 0x75606e8451049a)) (q (w 0x130a147c6170a91 0x1834159c2f1140e 0x298c22881c3003e 0x37412681d50c42) (w 0x22d43c187a48663 0x7c422886210386 0x9340ea80050662 0xaca06ec18101ba))) (q (q (w 0x23ec314801f0e82 0x8cc2038163088e 0x60406e84650926 0xb9414a86f682c7) (w 0x23ec314801f10ee 0x114425681b50762 0x29bc3c1862102c6 0x124c0fd82330446)) (q (w 0x60420280dd08ca 0x16a41da85a081bb 0xc9401180dc82c7 0x1ecc50d85a081bb) (w 0x75630682f08303 0x167443184cd0b91 0x8c06e801f0b86 0x7c608487d08047)))) (q (q (q (w 0x9363db82cb07d5 0x14a2159c83d0b59 0x11042614331820a 0xa0c1724341803e) (w 0xd2e08f82a28507 0x1921d9ca630985 0x254435f814d006a 0x101e08f88ae876b)) (q (w 0x3ca09bc0ff026d 0x20a42e984c5040a 0xe541c68a290bae 0xf3220ec0e101fe) (w 0x16bc20e8499875e 0x13c407f85450216 0x40c2a2441d826e 0x4dc278841d0a56))) (q (q (w 0x143c0838544883b 0x4de09b84f1083a 0x10761f283b11639 0x161224dc3ff08a5) (w 0x213424b44c783f6 0x2c24459450f891e 0x5c0d6453b829e 0xe4c55f4017835e)) (q (w 0x1ab42a9c6630727 0x1860ac80608ad7 0x6c4229830707dd 0xfbe22383ec82b3) (w 0x198c1d383fd1271 0x107608c841c8aff 0x130a2c2c8810621 0x10e426145ed886a))))))) (q (q (q (q (q (q (w 0xc8e21c83228bf7 0x153a306c2410d01 0x150c2a3854b0a42 0x185e41086628a43) (w 0xc2a30ec0750b0d 0x2b5c46e42eb85d6 0xa9230fc1a10346 0xb92314c8df1172)) (q (w 0x10dc261462b851a 0xb36166886e8c63 0x2802324c30f0622 0xa9439a870302d2) (w 0x72c51681af0362 0x14402a84f90b02 0xf42329c04d003e 0xc3c18883cf059a))) (q (q (w 0xb3602686530b8e 0xad42e98a8313d9 0x49428b811f01fe 0x194e2a68663003e) (w 0x17d444f83d50da9 0x1c9c2f482e30bde 0x24244f685d3057a 0xc4415886530792)) (q (w 0x1442c085c7061e 0x49427c8517009e 0xb3407f8127023e 0x12c425783150a9a) (w 0xef2166c04d003e 0x1fc16684b5162a 0x2643144581862a 0x3f408180a909f2)))) (q (q (q (w 0x145c54188ab01f2 0x12d403f85330b02 0x1fe18a82cd003e 0x2661e78b3d07a1) (w 0x15322c0c743003d 0xc5404c85d300fe 0x1be42128a9a80ff 0x18a614c822f046a)) (q (w 0x280a329c2b11501 0x3e42a6465984c2 0x242425a82cd01fe 0x1fe00f807f023e) (w 0x1ac00980c5004d 0xb741f9831102d2 0x100415b83d1092e 0x239c34f40138722))) (q (q (w 0x1ae08480fa804f 0x31605880b309b5 0x266c54d80cd1309 0x53403a809d0426) (w 0x171a066c5a701b2 0xddc18885d307a6 0xc1427c834511aa 0x49c0d48517134e)) (q (w 0x27043cd81f901fe 0x2a6c0f6826b130a 0x5340a3821b1336 0x17bc1ea85dd019a) (w 0x17a42ae85f515e2 0x6260c484ac82d3 0xf54578855d07cd 0xb362f785e90bea))))) (q (q (q (q (w 0xdd43938b3d0c51 0x47c16682b10fc2 0x8dc54d866f01fe 0x5340a38169045e) (w 0x2a6a0b4c5dd019a 0x195c10d899b03f2 0x53406681690472 0x119454d40cd8bba)) (q (w 0x81411c86571336 0x2932066c14d019a 0x8a42cd41698c92 0x1a7426142378b56) (w 0x1f8a166c441003e 0xb762cb854f0042 0xc162ee80d90b4d 0xdde09f84210d71))) (q (q (w 0x21c8c4771349 0x417243d388e6 0xfce31185d487cf 0x14642fc884714d5) (w 0x136e11182270452 0xfce04e80a907e5 0xda226dc4db0529 0xa2438046298152)) (q (w 0x404985f08cc3 0x1932333c5a900ea 0x89c37d464d815a 0x8d411789188d03) (w 0xbd62ff82f48d0b 0x1a2e1c18a41016d 0x1c22346c28b01f5 0x11d4000468f8386)))) (q (q (q (w 0x1512360c4c30d47 0x4742bc46c3933e 0x196a2bcc3b10fd2 0xfc422d46d591e2) (w 0x17ec17846e58e62 0x10e41a045fb803e 0xece3e183b28dd7 0x124a37dc3c70621)) (q (w 0x2a5237fc87900b6 0x1a2c249471f8716 0x1c8e57184c28d17 0x1f123a1c9010d69) (w 0xe5424b474d96be 0x239c44f476b847e 0x1dfe0ab86db0006 0x1e0e09381cb0549))) (q (q (w 0x1bea3c3c72b092d 0x8123c5c0c113c2 0x1e5622084b512f2 0x27c4f583f10d91) (w 0x1e544b0808d122a 0x8e434d80750b3a 0x1b2622084b5040a 0x195a3cac36d11f1)) (q (w 0x12d4102823908ca 0x1e7e22080870d36 0x1e7c3d0c99b122d 0x81411c86c9029a) (w 0x12d4220869b00ea 0x1c0414480750b0e 0x7e40a687a08d93 0x8e44e5821f0436)))))) (q (q (q (q (q (w 0x1b24491869b040a 0x1d425a8441010e 0x7e44cd87088d93 0x87c10d89cb029a) (w 0x130a3cfc2050472 0x170c1e987a18d92 0x17f62e381570bfa 0xb5c3d7c819081d)) (q (w 0x27c0fc87490922 0x23411c81c5122a 0xa7a3d8c20512f2 0x8e42fe87b115a2) (w 0x205a2fec79f040a 0x195a3d8c91d029a 0x8e414f8ad1093e 0x743c547b7840a))) (q (q (w 0x234c497478b8df6 0x30416b840f07ea 0x234436809f10a2 0x8e44bc8ad1133a) (w 0x1aca3e1c3d9040a 0x1f0c32b81a908ca 0x1edc0e282050472 0xc422fec79f0bfa)) (q (w 0x1bea174c31305d2 0x8e43ea849107d2 0x1ad42a246fb840a 0x2bec36386c11472) (w 0x217a3cfc2f106aa 0x1a420083e905d2 0x74443686fb0f3e 0x1e940b389bf0316)))) (q (q (q (w 0x51c1028239036a 0x1532034c2150036 0x3fc29985a70ee6 0x81411c89988f3f) (w 0x1a400d8153137e 0x1ede24f89528f4b 0x8e4034829f0f4a 0x1bec4064069840a)) (q (w 0x5041028239160a 0xc9c0b483dc8df7 0x58437d81270f4b 0x1a600d80690282) (w 0x85411c87b715f1 0x19744b387cc842b 0x1a4c4f5868b0752 0x8e40318009006e))) (q (q (w 0x21b210ac2150036 0xf3a37dc83700da 0x1cd4038830b10de 0x1f5416b83e9024e) (w 0x5040b08203098e 0x1a410a86fb0036 0x62c4df4071840a 0x49c0b0c989054a)) (q (w 0x1a410a86fb00e2 0x1a610282390036 0x21b2038c2391339 0x49c10ac23915a2) (w 0x2acc4ce430b840a 0xc2c1028239106e 0x81411c8ad100d2 0x275430f406980d2))))) (q (q (q (q (w 0x225c29f419d833a 0x131e0ce830b89d6 0x14aa30fc18b0e11 0x147427084ff15aa) (w 0x2b5c52782568df7 0x9c44364257833a 0x6d40ce47c3823e 0xbc412b8261106e)) (q (w 0x1b1c10d81e9028e 0x1f0c11c8069043e 0x26143844257840a 0x1c26093898911be) (w 0x1f2615281671019 0x1c2412b88dd0615 0x51c10d82f10d8e 0x1a41028239043e))) (q (q (w 0x2374217830a80d3 0x7d430f42578b4e 0x8e443682a51312 0x150c4808ac283eb) (w 0x3fc30fc11f0a52 0x17f417880690b3a 0x1f2456847cf8d92 0x17f411c87cf10da)) (q (w 0x1d0c2a147cf840a 0xe0c36085be8e87 0x62c2ad82030faa 0x49c43682a51312) (w 0xbc40348a770f9e 0x1b2410282390bfa 0x26140b0886c80d3 0x80e11c812702c3)))) (q (q (q (w 0x80a0b0c23902c1 0x8e44bc821b0036 0x2a6c262851e8407 0x26244c288df0b7f) (w 0x74441b45fd824e 0x49c0fa47cf84de 0x7d603485fd0406 0x59c0a987b7053d)) (q (w 0x1d0a101c235043e 0x106427b47439572 0xb7c0ce81bb087e 0x95c022872b05f2) (w 0x12c41c183c70752 0x12a425380c1027e 0xa7c4a9885304e2 0x54c0b582f10f92))) (q (q (w 0x1b240a3814d02ce 0x80c034823503ea 0x11611a8141133a 0x67611a81411339) (w 0x2c42e985670a99 0x169c060851713d6 0x7a43ce42038a66 0x98413882030436)) (q (w 0xbc43e4829f10a6 0x5340a8816702d6 0x1142d385ef033a 0x11611a81f50d92) (w 0x54617886e701d5 0x2cfc17886e71669 0x12c426284fd0aa2 0x7a636882a4833b))))))))) (q (q (q (q (q (q (q (q (w 0x80e08f8ac30a65 0x2ccc083804f03d2 0x2cfc58f82f102f6 0x169c27c87910a2e) (w 0x8d40228b13033a 0x7d403484b10d92 0x13c10185a6808b 0x1b4c3c88517020e)) (q (w 0x13e4558826f009e 0x271417884b11536 0x13140a884fc833b 0x22bc45b4151833a) (w 0x19bc28f419d823e 0x41c05d41e9930a 0xa140c481ae8407 0x2ab4117829d0a3e))) (q (q (w 0xbb401e418983d2 0x2044097842705ee 0x86c10f81a507ae 0x198c0c4829f1336) (w 0x2742eb87191112 0x80c02687b30fd6 0x1e4428d81070a6e 0x13142d58aad09fa)) (q (w 0x5440ce80db1662 0xa1459e890281b7 0x8bc1b98715001a 0x87c320883b0ba6) (w 0x1e4428b809d014a 0x13e406681030ee6 0x67406d85330b4e 0x3360a883d9129a)))) (q (q (q (w 0x294c1e08b3d0e79 0x196c32f89850df2 0x33459940db8546 0x7d403486c91626) (w 0x69c0f740cd808a 0xb24207878b11a6 0x272c32b82d70182 0x119442889c10fb2)) (q (w 0xf6411c89c5130a 0x13e417f82f08183 0x20dc0da84c6825f 0x51c0ad89bf04de) (w 0x2714178899d13a6 0x7d425886c90472 0x1a603480cd008a 0x195c16b87490f5d))) (q (q (w 0x119442887d91396 0x8e44cd855b02a3 0x55c060899c8313 0x228453e40c18472) (w 0x1a44cd81890182 0x33411c804503ea 0x2dc1b68200808b 0x273c56186fa80d3)) (q (w 0x239c03140c181f6 0x5045758048819b 0x696173830e8313 0x23d418483dd0401) (w 0x10441ee80cc83d3 0x7a439982cf0cc6 0x107c003800b034a 0x129422c84510842))))) (q (q (q (q (w 0x8d4117832507b2 0xa7414b80da819b 0x198a066c4a5019a 0xc9432d83cf0f52) (w 0x19c059806881b7 0x1be40fc83990436 0x12422384ad06aa 0x1142034c4a50536)) (q (w 0x1c34034829f0946 0x33419287910cc6 0x151a034c0db024e 0xc942e685110b7a) (w 0x13c40af85d0834b 0xcf41cf41e98a8a 0x25ec44241e983d2 0x7a4284853f0b3e))) (q (q (w 0x18d42d441e985e2 0xbc401b81a503d2 0x152c2b185da834b 0x28541d041ef941e) (w 0x167a0f7c1ef16c6 0xc3c16f81ef02c6 0x2dc10b8133034a 0x1802099c32505e2)) (q (w 0x6d4099800900c6 0xae415a84530f1a 0xe943ee82cf056e 0x1a415487a90e1a) (w 0x33406d80ff024e 0x1294192819d0f22 0x187a034c0450d92 0x1b2417880ff024e)))) (q (q (q (w 0x156a066c0690b3a 0x3343288695130a 0x2472034c069008a 0x1e0c4cd89c1076a) (w 0x3360228069039a 0x6c401a83d91681 0x1a541bb88e1024e 0x8e411a891d0842)) (q (w 0x1a40e680cd045e 0x275c0d840cd808a 0xddc3dd815707b2 0x8bc11c8235123a) (w 0x266c4e14133839a 0x1ec2099c1cd0266 0x7340998141027e 0x1160228069019a))) (q (q (w 0x150a034c3e90f7d 0x297449c40cd942e 0xbec41f80dc8267 0x69612a820082c7) (w 0x13b20f7c1b91561 0x44429385410206 0x21e04384408223 0xbc2090c4770241)) (q (w 0x129401141f58f1e 0x4e18f80128047 0x21ea100c5fd003d 0xa1c19142038992) (w 0x86e13f87ee842f 0x9a211ac0751585 0xe2c3704269885a 0xa1e091865e84ff)))))) (q (q (q (q (q (w 0x1e6213ec27d0c79 0x2644364429b8ffa 0xae6145819e856f 0x3da17bc28b15c1) (w 0x1d439442898512 0xa2e1458b6085f3 0x69217fc4790c61 0x13144a441a58006)) (q (w 0xe2e26488148647 0x1d0a1cfc11f116d 0x1d441243b594ee 0xa3400f829287af) (w 0xf7600e87948527 0x85213ec42f04f9 0x8cc450416182c2 0x106637a853c842b))) (q (q (w 0xf3221fc04f0571 0x285407c44a3823e 0x10262048454894f 0x13e222ac0510469) (w 0xbc2263c4fd098a 0x11440da81cd077e 0x1c044f182af083e 0xf1c29f80450a96)) (q (w 0x15121dfc04905ae 0xbec1df837d0a42 0x151c29f80d7008a 0xf821dfc11f0a3a) (w 0x6c21f0c2e10962 0x238435c80351682 0x112c1f089c7167e 0xefc1e48315088a)))) (q (q (q (w 0xbec02483d90a96 0x278c2a38127008a 0x200c0f443bf840a 0x73425088210a9e) (w 0x49c08f8125036a 0xf0c1d287010a8e 0x7a61df83a70cc6 0xe9c25081330d71)) (q (w 0xefc0f4857f0756 0x4cc59982048267 0x1fc3c985ee8267 0x1a14253891680ff) (w 0x12d406082f083d3 0x8665b48218877f 0xf0c1d386171005 0xefc03382191022))) (q (q (w 0x49c08f812501fe 0x12d417884b10266 0x12414f8447036a 0x8661af8ac714fa) (w 0x4cc08f80ff03d1 0x2dac1fa41e9845e 0x302117c3150962 0x8bc02d814506e2)) (q (w 0xcac25680470012 0xddc3dd83c7078a 0x86414e81e90842 0x49407f804505e2) (w 0x12d40998127023e 0x11e1af804907b2 0x6c43bf861500c9 0x7343ba8157006a))))) (q (q (q (q (w 0x49c02282fb008e 0x6244dd404787b2 0x9ac1378299133a 0x1fc5984047808e) (w 0x12c402284c5008e 0x47c07f84b5150a 0xdda023c2050266 0x270448e81b102ae)) (q (w 0x81426381cd0d7e 0x13402a805109ce 0x1140938133008e 0x131c34a8b24808f) (w 0x1c0c592407f808e 0xbc403f8a2d0402 0x11c022805500a2 0x247a03fc4b5009a))) (q (q (w 0x207404087350322 0x8044c4833703ba 0x26143794081808e 0x2040228b2500a6) (w 0x11c328804d00fe 0x16fa060c0470d2a 0x2614178898b0cde 0x20406084c700a6)) (q (w 0x11c02284b500fe 0x14448f407f809a 0x1fc10240818de6 0x306023869480ff) (w 0xbe2099c09d01f9 0x9841518145836a 0x245c4ff817b16ae 0x1fc4c289190b1a)))) (q (q (q (w 0x11c0608b250ca2 0x1bc417c4189808a 0x624592807f008a 0x245c4ff80c1008e) (w 0x11c3288189080e 0x131429940478182 0x155c580407f8a6e 0x169c26285aa8183)) (q (w 0x131c1ab8b328313 0x6240ce807f01ae 0x11c59880450402 0x266c4e94047840a) (w 0x50c02382390323 0x137a0cec3df027e 0x11418b89e5077a 0x11c34980ff096a))) (q (q (w 0x8e413c41e9824e 0xeea100c141008e 0x29f20f4c04503d2 0x81615289850402) (w 0x7a6023823903d2 0x534178419d833a 0x8be07f8b588433 0x9e648f8ae50a91)) (q (w 0x2b9428980a5045d 0x2bf4023422f84f2 0x11c349822e84f3 0x1d2440c422f84f2) (w 0x27144e58657062f 0x11943ec8215024e 0x11417d822f0282 0x9e2117c0470472))))))) (q (q (q (q (q (q (w 0x812195c9850402 0x6740238239045e 0xbc40da84d8833b 0x12c4137899b053e) (w 0x8e40ce8143096a 0xb3c034419d808e 0x125c566899d1006 0x11c11c871f0706)) (q (w 0x167c11a854480d3 0x1a60ce80ff00d2 0x1c602389c100e1 0x67615285810655) (w 0x1a6023823900d2 0x8be02382390339 0x266c3e788ff05e1 0xcae0238239008a))) (q (q (w 0x49c03889010431 0x866100804505f6 0x2404040815105e1 0x11417d81270432) (w 0x19ea040c0470472 0xcac04041518396 0x8e41024081896a 0x2040ce4205808e)) (q (w 0x1a603480470472 0x20602280510a99 0x153402a815105e1 0x11404084f90f9e) (w 0x1532040c4b5008e 0x169c04080ff046a 0x6fc304406980d2 0x20625a84b1036a)))) (q (q (q (w 0x11c11c80690339 0x119432b89c480d3 0x14aa0a8c0470472 0x14bc42981e90706) (w 0x11c13c815302d6 0x147402284e100a2 0x49c034811f02a2 0x2a7c1784153845e)) (q (w 0x54c137899b053e 0x8e4022811f0a3a 0x51c03484b5008e 0x20413c4153845e) (w 0x544138829f02ce 0x46c2a684f900a2 0x51c11781530a66 0x1a40238239008a))) (q (q (w 0x8e40a1899c8103 0xc5c10a411b808e 0x11417d81410fb2 0x5460238239043e) (w 0x81407f86190a39 0x1f0c08d870909c2 0x2744bc8069008a 0x11c11c8081043e)) (q (w 0xc49b889e80d3 0x233404686bd0d16 0x8e434d815713e6 0x298c4d24081808e) (w 0x214c4e3838304ae 0x9e40a3816b029a 0x2704137812700e2 0x1a411c8837054a))))) (q (q (q (q (w 0x11417d880f008e 0x8540c8827880e3 0x1c402382390402 0x49c0408aa880e3) (w 0x10ec0da807105f6 0x2032022c045138e 0x51c0ad804502c2 0x80403880470472)) (q (w 0x46c38481e0808b 0x804023804512f2 0x55c0a88278808b 0x8e410080451336) (w 0x9e2022c071008e 0x20dc4e0826f15ca 0x1160238071008a 0x1512038c1271069))) (q (q (w 0x112040c54908f2 0x1522022c047094a 0x2c409d40478776 0x28c2c7408d8166) (w 0x72c032411b8a22 0x3642ce414d8d66 0xae20a8c5430b82 0x28c34641538376)) (q (w 0x17644aa85a282b7 0x59e051828882c3 0x196002800900c9 0x161a0b5c4190aa1) (w 0x8a42fb4191846e 0x248a0cec5950b6e 0x6020f4c441008a 0x7a45054201813a)))) (q (q (q (w 0x15340de84e2840b 0x1de407742158a82 0x8660e4868e81df 0x8be2db842b0b65) (w 0x15f2012c0251065 0x3ca11bc3530bfe 0x154211cc25d008a 0x1c8212bc501045a)) (q (w 0x97615a86e915da 0x15e213cc2ff0a89 0x21ba15ac9b10666 0x25cc52686ad0726) (w 0x9e638082788573 0xc5e4a5833708c1 0xebc1b187450e49 0x1c9c19383168657))) (q (q (w 0x1b0a18bc7e91346 0x12b21abc3830456 0x1284226435f8ae6 0xcf43fd853e8727) (w 0xf8611f8a40877f 0x2cb459580d50741 0xb7c1d783a514e6 0x2cac45d8a7285bf)) (q (w 0xc3c07f804d165a 0x12fc1d7832501b6 0xb7e431855d05be 0x5a2203c65f0219) (w 0xebc203832700ba 0x72c4f3891c82d3 0x1066516826b0cde 0x20c04280570095)))))) (q (q (q (q (q (w 0x10644fe894b02e6 0x72c3c1866f04d6 0xeac1d383af145a 0x4dc40985b88097) (w 0x7c220894b1346 0xe9c08281010096 0xbfa025c2df0756 0x9ac2c6894300fe)) (q (w 0x28b40e5866f1242 0x4dc2b58877008a 0x14a4297894b1346 0xeac1d383af0096) (w 0x2ccc13c404b82d2 0x20e43b87830e7e 0x1c04041841905c9 0xe9c4a589a3075e))) (q (q (w 0x20e0b485430756 0x19bc042c56b10ed 0x252c4d180810106 0xe9c1d7804b0a92) (w 0x1e6a025c2df0756 0x40c2c6408184d6 0x279c040891f0de6 0x12c08681110cde)) (q (w 0x94331404b875e 0xebc0a082470ece 0x268a012c3ab074e 0x20e33183ab105a) (w 0x5a627a83bb09dd 0x11a0b9c3bb0a5d 0x150a023c1730206 0x5a402385290206)))) (q (q (q (w 0x20c09b89cd1202 0x11449382f10ece 0xebc08684070222 0x103a023c04b0756) (w 0x109a025c2d30896 0x15e413b40838f56 0x12b414b81fb03ce 0x79a0b4c1710912)) (q (w 0x252c39889ab029a 0xf240b880070016 0x198c0b487d90e3e 0x1f92003c40107f6) (w 0x1c5c5a389010602 0x13cc06087628017 0x2c2a385c10a5a 0x128c0df892703ea))) (q (q (w 0x1ec07f8315036a 0x18aa005c3c9079a 0x177c2c785b108ee 0x1d3427440c183d2) (w 0x484261414d8b2a 0x7c38b814d0243 0x269429f416983d2 0x162a0b9c01f154a)) (q (w 0x3040b981690242 0x3060f4801f0e2e 0x1dac11f80c90095 0x4fc0a181290182) (w 0xeca064c07b03c6 0x7a400f87170116 0x55c03b86448243 0xc6415483d90242))))) (q (q (q (q (w 0x78c0a182ad08d2 0x19402d894480ef 0xfd40d98019058a 0x200c36080f28033) (w 0x143c0258019137a 0x7a4064811900ee 0xaa41ec8185027e 0x1c5c0a182ad08d2)) (q (w 0x1ec0f1801f0632 0x168415b85a28033 0x298c26180750b4a 0x641e640778472) (w 0x62c0c783c9095a 0x32617c854a8033 0x51c1da86b50616 0xac4025890107ea))) (q (q (w 0x6fc005849703ea 0x1c5c00c8045053a 0x6d4156831908d2 0xf64256813f0286) (w 0x63c1e483cd00f6 0x217c4be400b8316 0xb9200cc13f05a6 0x4fc41c8121837e)) (q (w 0x6413f8b4907b2 0xbec36484ad0016 0xf241e6807b131e 0x4820b4c18b031e) (w 0x2c00c827f1692 0x263c17d86c9095a 0x63c1e483cd00f6 0xc8c04841218316)))) (q (q (q (w 0x5ce07f879f111a 0x5cc04e83730455 0x235c25181251432 0x5a409081f503c6) (w 0x9fc1a78315036a 0x1ec256800b0032 0x62c0c783c9079a 0x4a411580ee8243)) (q (w 0x80406540ef81fe 0x32e07f80ef0232 0x3be2d384290b49 0x94401480cb0d39) (w 0x1b1c3e681bf00c2 0xbec36481210aba 0xd3c4c7827f06ba 0x63409f81430556))) (q (q (w 0x641e6807b030a 0x63c25683c90016 0x30412740298316 0x11a43988787053a) (w 0x1ec09f81430052 0xf240058019079a 0xa60c5818f095a 0xc54157882d00ed)) (q (w 0x2b8c3d04061803e 0x1844c7827f05f6 0x7c0f186450aba 0x2c00c8029008a) (w 0xf3403d83d9095a 0x2e0c5818f0792 0x289400f86ab0e45 0x51c5544019938e)))))))) (q (q (q (q (q (q (w 0x271c512801907da 0x74c192827f0d56 0x2c4af844b0386 0xf3403d83d9036a) (w 0x1004157400b8792 0x6600583ab074e 0x2a72014c6c91025 0x8ac50c814b0cca)) (q (w 0x49409381bf03ea 0x6d4014801f00d2 0xa607f833d06c2 0xa41ea87dd0b85) (w 0x2c16f83ab07a2 0xb3c202804b0eb2 0x4fc1d280190cc6 0x1692014c33d0016))) (q (q (w 0xa42988a8b01ae 0x2c1d283af067a 0x13cc50982f08053 0x1a40e881bf0b1e) (w 0x130c2a381b5003e 0x198c20282df0d46 0x2c01480190bb2 0x1843e386c880c3)) (q (w 0xa42ed85d907aa 0x2c00c82df07ee 0x1d42d440298d46 0xe8406b85a880c3) (w 0x14d42ef83a505c2 0x1722034c00b075e 0x2c1d580690fba 0xb3c02580290be2)))) (q (q (q (w 0x2c09f80190cc6 0xa640185d48033 0xb3c00c88030471 0x6600583a70cc6) (w 0x6600c81c70015 0x12e2c78a870a8d 0xaec034c2df0e45 0x1b3c05783750cc6)) (q (w 0x1bb203bc01f0e5a 0x640058077053a 0x285405d83b680ef 0x24044178abd11ae) (w 0x2c0c1788045074a 0x7441d781b50cc6 0x1dc15080ff037e 0x1a203bc18b0016))) (q (q (w 0x1dc00f8663105e 0x1682005c00b0032 0x16b2034c5570ad2 0xb9203bc52904ce) (w 0x42c3f940c1808a 0x162408584e88197 0x16c408584f28243 0x5ce549858e82d3)) (q (w 0x6162a681050a65 0xf420c5c727105d 0xf920c6c96d12fa 0x1ecc28e418f824a) (w 0xdc10e41c78a4a 0x74e310865d0622 0x168a066c0cd0b59 0x130a0f1c5a507aa))))) (q (q (q (q (w 0x5dc16d41f59182 0x13e4085854c82ef 0x48429e41fb8b6e 0x13b420e816e8243) (w 0x42c20e84de82df 0x1e9a0b7c16f0212 0x23840d84247867a 0x9de022867e849f)) (q (w 0x17b213cc4290b69 0x16d400f82fb0d92 0x554178427f808a 0x156417d86c904fe) (w 0x144a13bc277008a 0x144a13fc5150862 0x86e2a485cf0436 0x103420882d70c95))) (q (q (w 0x5a60b48546852f 0xade42583f10799 0xc0aa42c59362 0xa0e022828282ab) (w 0xb02169c22314bd 0x1af43e042db87b2 0xbe6002823f1482 0x17ec17fc0051371)) (q (w 0x36410d80f7013a 0x9dc02282fb0d92 0xb6c5318003000a 0xb6c53182828437) (w 0xbec364815505e2 0x152410d85d884ef 0x9da10dc2f905b6 0x554178821b0872)))) (q (q (q (w 0x168a10dc2fb0d92 0x298c022821b0dd6 0x1b240aa82f105b6 0xb1443b421b85f6) (w 0xbe4022821b01fe 0x86c1c1809a8437 0x3fc39b83d08437 0x2bc43b83850222)) (q (w 0x44213bc04510ee 0x1c1c01e4085810a 0x1643bd82e30082 0x10605788cc807b) (w 0xa0e1f6817513b9 0xb161e78a5b0799 0xe0c59e882b00fd 0xcf454842db8e26))) (q (q (w 0x13fc053853505f3 0x1142918829071a 0x198c00f83790a56 0x29e00f8125031e) (w 0x29c29a885b09fd 0xde4022852306c2 0xa22053c52d003e 0x13fc28e80a300d2)) (q (w 0xb6c1c280ff0617 0x11429180a70a56 0xc543d140a7803e 0x26ec0ca88ec85b7) (w 0xc8e51e83ec832b 0x16121aec4770001 0xaf43ef88d30896 0x21a400d8888871b)))))) (q (q (q (q (w 0xaba00dc8d311b6 0xe0c1e843a185d2 0xe8615e83a08767 0x22c21dac66d122d) (w 0xc5a0c3c1870326 0x9c41a54317823a 0xede21983e68697 0xa840ff848b0df1)) (q (w 0x9c408f834b14a6 0xd2e1d783b70946 0xa2a1dbc0610975 0x1d4c39543bb8146) (w 0x1b542fc43e7879a 0x13c32143f1898a 0x42f685f0880b 0x47c562440780c2))) (q (q (w 0x153a206c0db024e 0x17242ef802112aa 0x10362c185a9081a 0x9841388b570a69) (w 0x16a42ef85f102f6 0x6d431944118b06 0x1066150829f024e 0x49c27d8ac90a9d)) (q (w 0x17240c18144884f 0x109c1f882a311be 0x106412482431222 0x13142fc85f10822) (w 0x16a42c1840d0bea 0x60e2038582828b 0x7c1db4145828a 0x51400f818287e3)))) (q (q (q (w 0xfe01f864a828b 0x562015c02b079d 0x5661ff814f0392 0x17d40ac81c31221) (w 0xf642f8862f0852 0x13411a4159828a 0xa640ae81448307 0x13407c854e82bb)) (q (w 0xb1609282c4880f 0xf42203c061080d 0xfcc07b440d8c92 0xfce2a7840700c2) (w 0x59e2a781670a31 0x6c40ab83f30b2d 0x5143178ad9080e 0xec423384ac87e7))) (q (q (w 0x165a190c3210dd2 0xc84317440789b6 0x7240e189110892 0x2d0c2cb4321828a) (w 0x11940fc89f30bf2 0x1842568ad903fe 0x1c2c56c41f9828a 0x7342dc81f90762)) (q (w 0x5140e481c31222 0x2b64322840683f3 0x7e4223841f07b2 0x7342dc86a90642) (w 0x280c13083f3036a 0x346068814500c2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,974962),(3,75264340183679178301120684),(5,972895728891699262),(6,98967590600851),(7,657604719695413264),(8,1226679837741495613525919272475096149085470754),(9,136904701501641),(11,8486322025807343861928),(12,136903694622893),(13,69823804979453883109982376),(15,1572993),(16,933921),(17,136905372663886),(18,995401631863668889),(19,8523413676186657964167),(20,972894081033060438),(21,132505111232672),(23,544755279439118145865691332752),(26,96768768655499),(30,936862535705043083),(31,1085481873298555040),(32,8523364137141049614489),(34,1581239),(35,8855473104801653456929),(36,16175136961),(37,6715020214629455626269),(45,16443400338),(48,933951),(50,113259563843727),(51,968375087236817043),(52,10469236763),(53,2398355969803246813198),(55,16175005856),(56,132504104665233),(57,8892375600151548895408),(58,516155),(59,7600923335263932358715),(62,9150116547995714306110),(63,1117024659453255708),(64,12953493657),(65,131957301903532),(66,12886179873),(67,1974335),(68,8117414157133615882380),(69,8486475167988299972808),(70,968374536809668746),(72,8486204891527316242454),(73,576525631073640510),(74,73751411801025943633633427),(76,14430109856),(77,972895730905047175),(79,1121515066753458342),(80,680079280008585230),(83,1085486817677942812),(92,6826119560573618430066),(93,409860003831472142),(96,100613233688638),(98,8855405529915917942896),(100,2914851302415557443598),(101,2914878330059561844753),(102,927847086555775009),(104,72842503511707073353351194),(109,16174932128),(110,9187564034978701901902),(113,14765719633),(114,1035898290959171646),(115,66801121396443998319747208),(117,508932599234945041),(119,16107036730),(120,517946396499173414),(121,14362787926),(122,27505977125928692286144529),(123,279240771163602966),(124,279240771163602958),(125,279240771163570190),(126,279240221072211982),(134,85772108693537),(136,105563586428961),(139,614076596982460083579682824349),(141,819738701105192983),(144,864791193677381665),(149,9187564032779745624237),(150,163355144567727868511113725296057621217314),(151,594263812443302498794303905818),(152,94018043199622),(153,680077630673993742),(154,124804368777350),(155,14362001441),(156,92918531571846),(157,95117554827398),(158,99515601338502),(162,1425522),(164,1035858154019414046),(165,409860003831472150),(166,72542264440288960181616671),(168,13825064987),(169,34156212899501764597915662),(170,113811735830663),(172,1040430481848287343),(173,2029353534884803715086),(174,7121294491748782055538),(175,3947868970543292342289),(176,8485961684502249209887),(177,9187564034428946186432),(178,1117024664487125199),(179,684609819214348314),(180,105562780680225),(181,1116998272918429726),(183,8892195420977785741343),(185,100059182260251),(187,128102769434758),(191,1035945575932330155),(192,702595628877996054),(193,644047184454737949),(194,1080949679992610849),(195,616566985941785177053134708909),(196,136355549028410),(197,127008023085257),(198,1117024664620957856),(199,132504641609881),(200,1116998272918437945),(201,1121528813870096557),(202,9187564043223227007144),(206,9150666030035837517881),(210,936862535235518603),(227,85764054679574),(233,8523368657784785199302),(234,105565331505198),(239,1121528814205984984),(241,126451555524666),(242,4280162589091381600311),(244,63),(247,1080899647985541163),(248,4722659247085215539225),(250,7600923319873453948990),(251,9187541526327085113532),(253,1080969473349779489),(256,702644559158706207),(257,508942496047685664),(258,85764054704142),(260,136905372786893),(266,1080969473349263390),(267,463901001410535466),(268,1085466478256726191),(269,136903090692231),(270,8523368657784717525126),(272,513460389258985486),(277,117659959230487),(279,1080990367291924544),(280,113812742193290),(282,265729972281516046),(283,1085495068377948360),(284,1753174),(291,4243165518152532975647),(294,8560329705974331482318),(295,74962293209700666021634190),(298,936862535235281035),(299,1116976274834137118),(300,517946946456313898),(301,85765933981746),(302,8892299034010014261387),(303,32438948806682),(308,508950193299922958),(310,545000433682071614),(315,118209782186017),(316,105560700477504),(318,508942495175229478),(319,126454038650904),(320,4353949547791886106646),(321,9150666051479267647654),(322,1117027412192166038),(323,13892788369),(324,247715573772009494),(325,211686776753012753),(327,1035907085977903119),(328,100617193644201),(329,292768064666468384),(331,9150634525730845032608),(333,8486466158589753491595),(339,15906513073),(345,9150512907648506642489),(346,136899936362641),(347,1121511220073201821),(348,932341340871794833),(351,65289926854581615318982670),(352,1040455772629557383),(354,120960172171417),(355,8486470661086043586694),(356,828762948898177171),(358,131954281201694),(361,6825804249768716009504),(364,1040455772025577647),(365,136903963369553),(366,100063209250830),(367,15436849263),(370,105561036013630),(372,113813212414094),(373,995409880751382726),(376,11677450286),(377,923341288442667156),(378,132505983983792),(379,648544187012341782),(380,4759777935007897280534),(382,481935193277063238),(383,100617059221639),(384,495439944778039310),(385,495439394686681102),(386,131948911779867),(389,702645108444758044),(395,14429692049),(398,116562259992721),(401,8560329705972183736494),(405,1103494069630509201),(407,132505379938449),(408,7600761162795520892959),(410,1121528812594897041),(416,12885868654),(420,1040453024387563727),(421,707127820841246782),(427,75263638977677358854242334),(429,127558852468911),(430,974903),(431,75264524664624667032158396),(433,14496800913),(434,132505983910064),(435,531473140380385302),(436,531472590289027094),(443,1117025214175510701),(451,136903627759817),(453,69822218100018308717183008),(454,72846304045475188767637681),(456,576523981604479031),(457,132506722214096),(459,9187564043223428407462),(461,2393609092689340831525873215946779),(462,4243233072696968011855),(463,136352395329693),(464,8523364152535823220878),(465,136904701575337),(468,117657945956491),(472,14832697501),(473,136903627767968),(474,58337312412494697623429178),(475,8590868590),(476,16175005729),(477,2029353534884803715089),(478,3210012709596625575950),(479,4243165518152532738077),(485,1121528813870317781),(489,974951),(491,4685689757393953524971057843757088),(492,227),(493,544971292731129894),(494,126458401448087),(496,136905573720217),(497,101167352111273),(498,132504641339545),(499,1121517266447630481),(503,8892398123648451748006),(504,12885835886),(505,792696214029336602),(514,18740379557561637011660817),(516,8892393607402762928297),(517,75264487744112721952964777),(518,995409880751014030),(522,1085493968597868751),(523,1035926881885814886),(525,4169446095851568226321),(526,16174522521),(529,680093575471693855),(530,1098999269116313773),(543,4058499894839557218321),(554,2914851293618390671377),(556,132506722099376),(557,1121528264047395029),(558,79171951124512),(560,1080982672120594589),(567,16644751479),(573,126458199982199),(575,576525631073271855),(577,4722911482202070376473),(588,14496825501),(589,1085494517749383337),(593,120960776151197),(594,16712081601),(601,4888632711090444262899068058214543),(604,33249408052505628006277137),(606,127008761110697),(608,702640711069343769),(609,70376663924798),(611,1117024658647949328),(613,1040432681274704047),(614,576523981604839483),(615,932341891634380939),(616,8523206506205483950226),(617,80273610948638),(618,1035908187906162790),(619,80273610948722),(622,702641815480746012),(626,391843406298734618),(641,684627416971264024),(647,75264192533143952200892568),(656,113255536377882),(668,1035908187906162799),(669,1040455770481967273),(681,14832312465),(682,819754099772031030),(684,864771402066083904),(686,16108011631),(687,80273610948698),(690,64685206127272410331078795),(691,391845605254864921),(693,1253521),(695,517964540790104090),(696,481935193411280922),(699,508942495779250208),(701,6826115050925536198790),(703,132506655105200),(710,810742502202245148),(733,1116998272919207993),(735,9150666023438097121409),(767,14832836817),(769,9187514495932623872204),(770,131956831797359),(771,33247747651866065744683025),(773,810744151738220686),(774,8892199941622327533721),(775,941311152100073542),(776,126450682552347),(777,292751570045681678),(781,118761216106634),(782,12214329398),(785,1040449725315334286),(786,977397681265098894),(787,4464621008333423632416),(788,4353823459647710224415),(789,64878568546366),(790,136354878636151),(791,13825359983),(795,113812742217870),(796,3948067152569081397327),(797,833229156942012438),(799,118211527385238),(800,116010759012502),(802,1044962122311065775),(803,559606930624056423382736355374),(805,132505648357536),(806,824242854582894678),(807,4722659249834732945440),(809,60148118291459210752548878),(810,614073271218727776875710906400),(812,103907808591898),(814,1040449725382910154),(815,13892845721),(816,516151),(817,1810632),(819,8590868593),(820,13892821145),(821,7600851288121161212048),(822,869290946961080477),(823,106114617548960),(824,1040432131183337622),(825,1121530462063755417),(826,824241204979908742),(827,136347428249630),(828,1121528813870252205),(830,136352327721024),(831,117660630048832),(832,4353724365611158724633),(833,16175046865),(835,132505648398536),(836,136905372663992),(837,9187577528181639495814),(838,211686776753012750),(840,132505111470256),(842,132504104575136),(843,338961783775439308899401138612782337630360),(844,6419876808651683659807),(846,16107036702),(847,1040432130981970062),(848,14832771217),(850,13825335326),(851,1035913683047817277),(854,14765203601),(855,132505177284623),(856,120960708771993),(859,1040440377453437071),(861,16107036775),(864,70376126865470),(866,132505715417264),(867,16107552879),(868,639039),(869,1116994424628682904),(870,517946946456313882),(874,16711803040),(875,1116998267818156087),(876,8486466158039661658246),(877,8523413693231168536710),(878,4464503913093844484121),(879,270248416054075421),(881,596758433233301061579059953696),(882,1121528264047337679),(884,132505379938511),(887,96216797241383),(889,810742502202146832),(891,126456723005504),(892,136355885293748),(894,4464643520833666670617),(895,136903359135890),(898,96218677321870),(899,114363102224523),(902,132505916866767),(903,69521130766659259036942470),(904,9187559534128390611151),(907,16107815023),(909,1062970470956474549),(910,1040449725315760270),(911,16711852216),(915,14564384972),(917,16711885004),(919,121510196502728),(920,14228791503),(921,132505044336838),(922,106115020226720),(924,16174973137),(925,14497194144),(926,9150548945243297022104),(928,1085481871218172070),(931,576525630670594095),(932,119310837670039),(933,4722659249284238778385),(935,6715398548333900587023),(936,3210012709596625584153),(937,120960037953681),(938,576527280475324478),(939,1040453023917793484),(941,136903627784342),(942,391843957598208031),(943,14497153184),(944,1121528813870252208),(945,2914864804417272758289),(946,14497218760),(947,14564294809),(948,4243043903368260198426),(950,9150670554527931408584),(951,8892375597952793968813),(952,3357573150837261385745),(953,265729972281516054),(955,9187564033879257505968),(958,8486430085806295597103),(960,2914864804417272725521),(962,136905372696736),(964,1085494518957400233),(968,13893116057),(969,4058765631409378418702),(971,9003096605237595209901),(973,106115490029721),(976,70376663924814),(977,136903963369680),(978,932351236476379278),(979,414381199000559647),(980,14564319433),(982,96768767647783),(985,702593979610554390),(986,1121523315976364201),(988,1121530463808970968),(990,247715023881977881),(994,508950193568473105),(997,1049444828667314345),(998,1040450275608510671),(1003,4722897966455654572094),(1004,136903694680245),(1005,1040449725382910156),(1006,114363102494918),(1007,1044962122311327951),(1009,391843406298734606),(1011,8486479672687237652682),(1012,13758603409),(1016,508942495175229454),(1019,1117024664621359281),(1025,118761685942470),(1026,896275155826376783),(1028,1080927140004159539),(1029,116009685147786),(1030,72542670448848202592682128),(1031,131956832059503),(1032,129757137494162),(1033,576523981604708414),(1037,1085494518957547718),(1038,1085473625686147217),(1039,1121523315976626377),(1040,132506990485703),(1041,127008761258150),(1043,1040450275608019079),(1044,132505916833952),(1045,132505916858528),(1046,14430118089),(1047,127008090284233),(1052,8560329705972183711912),(1053,100616455241874),(1055,136903762043084),(1056,1121523315976560841),(1059,136903761952921),(1060,38992100843584694522404889),(1061,1121517817142968477),(1063,9187518998982964994201),(1064,136904768413877),(1068,113261912383542),(1070,932356186828841099),(1072,118761685901513),(1073,15436726383),(1074,16711811232),(1079,121510599155912),(1080,8855486620551492485288),(1082,3357699267022003896351),(1083,105563586494497),(1086,9150666051479267893455),(1087,1121523315305160857),(1088,100067437764751),(1089,517963990832963606),(1090,4243161012903637934105),(1095,118761216082077),(1096,131953610055734),(1097,1067467474789294278),(1098,119309226336310),(1100,1085463729074946190),(1101,932356186829086859),(1102,119311374639250),(1103,96218408665226),(1105,130303940485286),(1106,1085463728604979342),(1108,120960171901073),(1110,106115020071065),(1112,8597218666330316988586),(1114,132505111339181),(1118,576949579437753854169768378502),(1120,113262583472192),(1122,9150670557827942441133),(1123,130304208887976),(1124,98416425255046),(1125,1085484072322023622),(1126,1040432681274695830),(1127,788210208669253766),(1128,1121526065158389941),(1129,1040455773166624934),(1134,1080943079298834479),(1137,75264635255000071962632344),(1138,69517477788854081183932474),(1140,1121528813198770333),(1141,972895729025728659),(1142,1121528813870399654),(1143,118761484574880),(1146,14832722058),(1147,136902151209113),(1148,1035947225669755014),(1149,15436529783),(1152,113259361722383),(1155,8006404891980710993951),(1157,136905372303390),(1158,927847080649941007),(1160,98967590600818),(1163,98967590600762),(1164,98967590600794),(1165,127008425828509),(1167,98967590600734),(1170,864749957629435968),(1171,12215238719),(1172,864790096045736000),(1173,12885426239),(1177,121510397894802),(1178,1117025214175502509),(1181,64986515114354248252702858),(1182,1121502422503882887),(1183,13825335386),(1185,1121502421899878560),(1186,7969961829223346929810),(1187,1040455770549117063),(1189,14228791441),(1190,74962256293718160435437736),(1194,3357663238224448061471),(1195,1040428282691289257),(1196,12416573609),(1197,1121528814205984944),(1199,132505916866772),(1205,62264992867876677941059626),(1206,1117024664621359272),(1207,131957033476281),(1208,1121523315976298665),(1211,1099008064873668765),(1214,1117024664621293736),(1215,932341339932188702),(1216,963853886832238615),(1217,391843957598109727),(1222,70428415436174596618125454),(1223,1080981022584717456),(1226,64986515114354246910296094),(1227,8597218685024632193230),(1229,106115221545133),(1230,101167352152230),(1232,990911229463224480),(1233,118211460300960),(1234,70376663924795),(1238,4722884455656503885871),(1239,927841582420713487),(1240,136903157612701),(1241,1121528814205788361),(1245,98967590600871),(1246,128106460790951),(1251,1425454),(1260,1121502422705234089),(1261,62871780211568413543907354),(1262,9150666051479267508390),(1265,106113676853264),(1267,869290946692645017),(1268,136903225057464),(1270,4759651801778912182297),(1271,1080943078694838302),(1273,1040432681274720431),(1274,106114684625049),(1275,932341341543014539),(1276,10201063448),(1277,1035941176878686272),(1282,517946396499173398),(1283,15435948079),(1284,100059182391339),(1285,702595628877996046),(1286,75264524642109965081100456),(1287,481917598943272974),(1290,85768014356507),(1293,5755794012650479018006),(1298,13825335343),(1301,1035911484024561697),(1304,10537345169),(1305,1121531013564604623),(1306,927820693310398496),(1307,644064778452729887),(1309,8523413693231168536719),(1311,1121528812863414441),(1313,4722659249284775673885),(1314,132506990280849),(1315,131948845293658),(1316,118760746262673),(1320,136903157883037),(1321,1098999267975372960),(1323,265742616665235481),(1324,118761484189841),(1327,4169256928722756698144),(1328,120960776306895),(1329,15436791927),(1330,1121528812259319953),(1332,113259899117592),(1333,1121528813870317752),(1337,15435948062),(1338,896279553872953431),(1339,131955220668463),(1340,9150404794861318774800),(1341,828762946549137542),(1348,409857804741091353),(1350,118761215697041),(1351,963870381855465495),(1355,3947895998188370518033),(1356,136354877857822),(1360,98967926169768),(1361,644050482989621270),(1363,126456051982451),(1365,136351656632410),(1367,23878572599384038466363409),(1370,113253590360079),(1371,126451824091242),(1374,702595630622834702),(1376,1085497266461581488),(1379,132504104665261),(1381,864726314974961678),(1382,136903694672053),(1383,3357699267020460384281),(1385,927847086018904097),(1388,15435972719),(1391,8892371093253386789040),(1393,16644882551),(1395,1116971880411979792),(1399,1080990362393010288),(1401,126457662595150),(1403,1040450275608486038),(1405,8523373161384681005198),(1407,8855504605810728960144),(1413,65289853522526062416937096),(1414,117655731068958),(1416,83572548124705),(1419,265729422391451670),(1420,114362900807833),(1421,1085488471039279257),(1423,136355549028458),(1425,7121235942205115662496),(1427,1049435481946030249),(1428,15435948090),(1430,15435948122),(1431,9150233644879191466009),(1432,136355549028442),(1433,136355549028382),(1435,6494019569317285339151),(1436,1117024664419311718),(1437,10469466139),(1438,14832836823),(1444,16644489335),(1445,136353267253359),(1446,3210012709046467043342),(1447,58031649363235488537911310),(1450,7084198277837396107289),(1454,569514684466392652439331405958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59a0fcc13f164d 0x514488826b0c1a 0x1b2a0b3c0450b2e 0x59c4cd866f024a) (w 0x12940e6804903f2 0x514068801f008a 0x17d400f866681a3 0x27b42ea416781a2)) (q (w 0x269426285f90f46 0x425682a70a9e 0x17d42f8842904d6 0x2444040851901a2) (w 0x59c0a281c5037e 0x17e426289a48643 0x10a40008465080f 0x244406885f50be2))) (q (q (w 0x59c0a281c5037e 0xf0c3ec84068823 0x6fc4888001053a 0x1f214ec145038a) (w 0xc8414e82a10486 0x9ac03080010822 0x5140e281bf1222 0x17d42f8842902ce)) (q (w 0x8ec05c416781a2 0x2a428c8597119a 0x2e60a2809d014a 0x8c211dc1f30ce1) (w 0xb7214ec3130076 0x26f418842dd809a 0x1462190c4530362 0x8a411685970082)))) (q (q (q (w 0x29aa020c223028a 0x88c02085f90706 0x73400f85b9052a 0x1754010814500c2) (w 0xa9c0034041836a 0x1adc1c183110032 0xf6415e87df10fa 0x20c0038412845b)) (q (w 0x1fda003c00b105e 0x101a003c0070706 0x153a041c0010706 0xf2403d84fb0836) (w 0xaec3318083079a 0x5e429d800707d6 0xd2c29a80d702ce 0x10a42ef822d0b92))) (q (q (w 0x17d41ec85f10b52 0x51401080610082 0x38c17e40418baa 0x20c1c1807c8107) (w 0x172415882bb0cc6 0x18400087df07d6 0x10a42ea85df07b2 0x25b203ec5f10bea)) (q (w 0x15ec38f40e38706 0xdd41b88803011e 0x172404182b105b2 0x177c1ec89470be2) (w 0x20bc33183cd0826 0x51402081f901c6 0x226a041c5d500fa 0xaf410e84cf0076))))) (q (q (q (q (w 0x1f40fc80e30106 0x5141ec89470baa 0x35c29a407d8082 0x5e426880d104e6) (w 0x882041c021028a 0x16c2568083166e 0xdd41b88445011e 0x8403083eb07ea)) (q (w 0x1c342e485a907b2 0xcdc27d85d50bbe 0x1f4020857f0792 0xf242e48315100a) (w 0x15fc2ef85f10e1a 0x1a4202dc07d0082 0x20ac02d8727078e 0x1042ea807d0afe))) (q (q (w 0x17d420e85348083 0x146401086670ee6 0x3641f989a480b7 0xa3400f80210002) (w 0x18aa03ec5a90bbe 0x153a041c0610002 0x9ac0ae407d80fa 0x260a068c2a5053e)) (q (w 0x51c0a780d10446 0x165c020854f028a 0x34603e85b9008a 0x11406882dd0361) (w 0x51403e85b90082 0x84069828880fb 0x1142cb80410152 0x3462d4811f0a6a)))) (q (q (q (w 0x90c2fc84c50d81 0x184068826b0542 0x7140df89110082 0x5140e685f50852) (w 0x3462a785f100fa 0x7c402d40e387e2 0x16e400f81b50b52 0x5640a180b901a2)) (q (w 0x153c020807d01c6 0xb2411186e280b7 0x111c2fc856509ae 0x191416083971046) (w 0xc9402d859702ae 0x10a40ac862f0bea 0x514010806101c6 0x17c41ec804106c2))) (q (q (w 0x8606885b900fa 0x198c46884070b51 0x6fc2fa840f1222 0x20c2dc81cd038a) (w 0x840a28001054e 0x146458b85a88083 0x146405185350a9e 0x16e08f81250a9e)) (q (w 0x1cd433789591221 0x10402d8145054a 0x106030800105ca 0x104331805b079d) (w 0x106030800105ca 0xa202dc1251631 0x842f585df0c72 0x1f6544854e8053)))))) (q (q (q (q (q (w 0x13142fa81cd0d89 0x5141e888650bf2 0x1f429a4083803e 0xaa402d8519023e) (w 0x1f600f80830bbe 0xb4416580290b91 0xedc03e8315063e 0x2b642f880410556)) (q (w 0x407240298042 0x11400f802100c2 0x1db2000c0290b2e 0xc1c22840218552) (w 0x132c0ab828305b2 0xf64495801f03ea 0xc0a014c0450aea 0xac42da85ad124a))) (q (q (w 0x106022857505b2 0xa424080930c8d 0xf7c495801f040e 0xa602283d90b6a) (w 0x12dc33f88d30081 0x1340d388a30052 0x1142ba83d902ae 0x55c3a4809e8053)) (q (w 0x204c2d7404185b2 0x191c214804111a6 0x24ac00f82070902 0xf6400085b507be) (w 0x106022857502ae 0x19f4225830f03e9 0xec41d804113ba 0x6c444f8aa10012)))) (q (q (q (w 0x24ac00f84bd0052 0x15d41ec864502ae 0x1745aa4009808a 0x5bc13b402981f6) (w 0x16b436d85410f02 0x9c34f892b00be 0x27740e784ed013a 0x240d683d90a76)) (q (w 0x106022857502ae 0x2ac2d78b4f0a15 0x24a4020813d0162 0x27740e781c309da) (w 0x14ec0ab81ad1256 0x1a7c02683d9004e 0x10602285750012 0x1b6c28580290a81))) (q (q (w 0x11449580b10156 0xa604e804d02ae 0x15c2d6826909d9 0x191c014855900be) (w 0xf7c10380410902 0xf6401382d90562 0x15d4004869f009a 0x2d342d74027808a)) (q (w 0x9a42d688d30a82 0xa0c276823f0a16 0x24a410c81c10b6e 0x9c466867103e6) (w 0x1a7c0d6853b009a 0xf6416c82b10012 0x1142ba81571256 0x10d40d482f08013))))) (q (q (q (q (w 0xe841ec851511a6 0x145421887a0804f 0x105428b84c508da 0x144c1c1851b0a1a) (w 0x220401380c08053 0xf6443e88d315be 0xe0c28d838108d6 0x1cc40148afb0d92)) (q (w 0x9e000850d06fa 0x9b2014c7550001 0x255428240418866 0x114407f81cd0a02) (w 0x145c39c841f1056 0x11428384710082 0xe0c28d837d0e4e 0x14244fc80270a2a))) (q (q (w 0x1061c086630a22 0x10cc1c180290a35 0x7c28a802713f2 0xaac12e40278082) (w 0x18615e81d28083 0xb3c1c9407d864a 0x257c39c86631006 0x3642844083804e)) (q (w 0x1bc07f851101f2 0x137c2808051010e 0x1c3428683c9066e 0x20e0138083074e) (w 0xf32043c4290a29 0x9c07f88771236 0x2ae04389a48127 0x2c600f80830a2e)))) (q (q (q (w 0xfdc322815f0a09 0x6f4280801f0886 0xf6428580830a2e 0x137c1e483150a2a) (w 0x2e60138317075e 0x2e427f82670715 0x11cc28385130126 0x145c05884b708ee)) (q (w 0x428589f90106 0xe943d340938a12 0xd144a240b18f46 0x14415f87808173) (w 0x137c55785008183 0x128c07f812709fe 0x14344fc8027079a 0xce2068c5090126))) (q (q (w 0x198a071c2ef105a 0x34407180e59492 0x3460418093004e 0x13fc26f84550a01) (w 0xf4452880ff024e 0x24c013850d01a2 0x218433140d18a12 0x51601383c901a2)) (q (w 0x53e04180d10dca 0x14040a7820115ed 0x1c441e684a301fe 0x20c01380d1028a) (w 0x1422013c09313f2 0x20c28b84c50156 0x141c013851b08e2 0x29a2013c093008a))))))) (q (q (q (q (q (q (w 0x11ec261409381b6 0x34644185108157 0x51627480510b15 0x53e27e80510b95) (w 0x56636480f90a85 0xcf4288837b0bc1 0x576158836706d2 0x57e07e80d90bb5)) (q (w 0x49c43280db163d 0x13c2e284f7064e 0x28543de416780aa 0x164c08f85310a96) (w 0x20aa0d3c01f008a 0x3ca0e0c06f167a 0x1bc1bc81c11092 0x7c0228593034e))) (q (q (w 0x2c6a0d3c0010bb6 0x74e1f2806f0cc6 0x16940d38515024a 0x8d20d3c5ef003e) (w 0x47c298854b02ce 0x7c600f85a501fe 0x12d40b380a302bd 0x7c2d280450b26)) (q (w 0x20320afc5150a96 0xe542b583cd004a 0x2c7c0f8815f0496 0x65c00f81a7087a) (w 0x2af4080852482bf 0x13aa0b3c53f075e 0xf3c18a83370972 0x168406d859d0962)))) (q (q (q (w 0x20740ee8072834f 0x13ac029816680e7 0x1d9c16b850900e6 0x69c1d586630782) (w 0x62406d806f0b3a 0x57c0bd801f096a 0x41ce80f280e7 0xf042d082cb1006)) (q (w 0x59e1d283a70cc6 0x13ac02987930b41 0x167418a816707ce 0x12c403986d510ca) (w 0x57c0bd801f008a 0x1654262859880e7 0x14fa0b3c01f008a 0x49c28484eb080a))) (q (q (w 0x11425a8a09024a 0x3fc0af817b003e 0x107c256407380e6 0x28c013415f8756) (w 0x7c625a8a0a834f 0xfa0f9c06909c9 0x40c11a403f864a 0x28c284404f809e)) (q (w 0x3c4107853f03eb 0x2082100c4b5095e 0xeac33187dd0942 0x24040ad8542841f) (w 0x198c0378a4901fe 0x16c28680450b16 0x56e34183ab003e 0x77427786070a85))))) (q (q (q (q (w 0x83c0ad82f5036a 0x1cc00f84b50962 0x12400f415b8d06 0x167432c84ac841f) (w 0x20a41aa844502a2 0x13ba037c06f079e 0x494093850d0776 0x162c2a1806f01fe)) (q (w 0x56c00f8073008a 0xf6400d406f841e 0x7c022841507fe 0x57400042198e1a) (w 0x7c25284af0fba 0x3cc1158399055a 0xc9438682d70432 0x56c107806f0f22))) (q (q (w 0x7c2528197008a 0x2b1c08b869480df 0x12940228143027e 0x56e0928252822f) (w 0x7c02282a3053e 0x83e00f84a502bb 0x14fc393888501e5 0x7c02285a10a12)) (q (w 0xbe4025421986f2 0x7c02280f30456 0x29c10c804b8e4e 0x3fc08f83c906f2) (w 0x12843cd82a3088a 0x400f820f0092 0x12c44b5420f883e 0x1bc17d8073096a)))) (q (q (q (w 0x83c0ee81b50433 0x49c40e420f803e 0xf1438d4221803e 0x112c14f82a302ba) (w 0x83c00f84a50092 0x6d41108218845b 0x83e107822d08a2 0x163448b86df123d)) (q (w 0x984138826f04d6 0x83e00f8073041e 0x12ac33187390811 0x7c10781d9074e) (w 0x1abc4f183ce8433 0x14e00f805500a6 0x68c0f881490a79 0xffc15280ff00a6))) (q (q (w 0x12d4258804902ea 0x7640378073008a 0x86400f8271041e 0x13a4027852280a7) (w 0x7643e58048809f 0x14e1078053003e 0x12c42ca815309d1 0x14c039801f008a)) (q (w 0x14fc47b81f480df 0x7c02281890b0e 0x54e06b8b308293 0x97a0bac6d51201) (w 0x7d625884af0736 0x121c15083c30959 0x2bfc0f08019091a 0x7c02283230806)))))) (q (q (q (q (q (w 0x1cc10b828e8033 0x14c1ec8019036a 0x12d4258819f032e 0x1b6a00cc1b500e6) (w 0x24f44dd86d5000e 0x90c10b84170646 0x49c0e881d70542 0x12d40da83d90032)) (q (w 0x1cc0cb801f008a 0x6c480400780a6 0x34c27281f101e6 0x7c022819707b2) (w 0x151c06b825e8033 0xc2c0f580730032 0x6600f824b0492 0x1cc2a489ef042d))) (q (q (w 0x34c12f401b80a6 0x13840dd8216833f 0x6c0cf85330a5e 0x14c03981eb0032) (w 0x47c093829f01fe 0x6600f80070546 0x13ac29f81490515 0x49c07f801900a6)) (q (w 0x400f80070546 0x219435083e6800f 0x1d3c0374019824e 0x1be0cb801f008a) (w 0x13a42ca807301d5 0x7c02280530032 0x114003853d000e 0x1bc29e4007803e)))) (q (q (q (w 0x1be00f80450032 0x27bc29f8175141d 0x1242075c0530a96 0x247c00d8403093e) (w 0x1c135826f0532 0x96200dc06f003e 0x4037826100e6 0x237421f4007800e)) (q (w 0x14c03984b109d6 0x6c0754007800e 0x6400f4007800e 0x54c12f4007800e) (w 0x6240f5807300fe 0x1c00dc1670002 0x7c0a0839f00a6 0xf540fa406f800e))) (q (q (w 0x6245988b3903d6 0x65c00f80451072 0xf6458f816700e6 0x14c003818d0002) (w 0x47c00d406f80de 0x14c00f800700de 0xf0c25488e2800f 0x145a00dc01f008a)) (q (w 0xcdc0154053898a 0x14c28d406f83ba 0x1ce31d82a480a7 0x102a075c1d913e9) (w 0x25640ae4149907e 0x12d400382f1053e 0x3c40c44153803e 0x28c041415d82ce))))) (q (q (q (q (w 0x161a041c2891302 0x11403480830096 0x14f2025c379003e 0xf24053804b0402) (w 0x5740af8049088a 0x12b44518001028e 0x88c022815303fe 0x47c09280ff053e)) (q (w 0x12d400382f10546 0xf141b2404b803e 0x12e025801f0546 0x2ccc03f8a891661) (w 0x47c025816700a6 0x12e00f82a3024a 0x2cc459980a30ee1 0x16fc04080530312))) (q (q (w 0x6fc0e58167098e 0xbc402581cd038a 0x12e00f84b5000e 0x3ca029c1a71301) (w 0x1a61bc83831106 0x3da03fc2430fb1 0x72c07080d5021a 0xbc402588f700a6)) (q (w 0x20600f84b5000e 0x1fc2c683af0945 0x1c178804b13b2 0x204034801f096a) (w 0x40df804500a6 0x1c178804b11ee 0x3ca034c01f096a 0x1fc1c18587159e)))) (q (q (q (w 0x141c2748555020e 0x72c0df89d9008a 0x1c178804b11ee 0x1a6034801f096a) (w 0x20624e846314c1 0x3fc12580531435 0xa8c08f804b053e 0x20e00f84b500d2)) (q (w 0x1d5c47a8871091d 0x12b41d583c3078a 0x12944ec817d118e 0x1c178801f0096) (w 0x60c0d740a7896a 0x148c2c380ff014e 0x276414f82430aaa 0x47c093814d0b16))) (q (q (w 0x12c25280690546 0xbc4041801f008a 0x20206ac4b5000e 0x162c14f80d50916) (w 0x1a41518127029a 0x7c022804b094a 0x295c28840698106 0x1142c7852d0b42)) (q (w 0x47c3d94083803e 0x168408d82430542 0x1a400c8b11008a 0x35600f804b11ee) (w 0x2464337811f0105 0x12c4ec88f701aa 0x7c25a800705e2 0x2e4079406980d2)))))))) (q (q (q (q (q (q (q (w 0x1145ae8521000a 0x7c25a800705e2 0x20e0a38200800b 0x1224040800507da) (w 0x12c47b89d908c6 0xf641118127037e 0x2cec022853d0002 0x1a408f899b0a7e)) (q (w 0x12d400382f10cde 0x20c4514081803e 0x6fc2008663095a 0x14f400088f70446) (w 0xbc4034899b008a 0x123c00f84b5000e 0x12041c04b0102 0x20c00b845b014e))) (q (q (w 0x23dc25289d90102 0x49c0df81430096 0x1a429f8b3b008a 0x1c178866f023e) (w 0x1092002c01f096a 0x14395848b0786 0xbc400f866f1336 0x1602584b5000e)) (q (w 0x1fc000837906ad 0x1a44ec8045123e 0x1c178804b11ee 0x16002801f096a) (w 0x96a00bc1e501e5 0x984000804b83d6 0x1a600f800504e2 0x15540e281f90091)))) (q (q (q (w 0x114002826b04de 0x12d400382f1003e 0x29840a280f88093 0x3cc1c1801b0e3e) (w 0x3fc00c824913ea 0x59c4a1853d01a6 0x1c17881c50092 0x9ac1378555096a)) (q (w 0x9c402280690a46 0x141a00cc01f000a 0x27d429e80190ace 0x1a42aa8523038a) (w 0x12d400382f1008a 0x14135827104de 0x7144ab4019803e 0x9ac1378019122e))) (q (q (w 0x1c178801f000a 0x5fc3824049896a 0x1e043f1859d009a 0x13ac07f804906c2) (w 0x49429f8053024e 0x1c17881c51286 0x9ac1378917096a 0x1402280190b0e)) (q (w 0x22c4cb4069803e 0x1c7c24b82a914c2 0x3cc1c181490036 0x250c124812500d2) (w 0x245c0e28045094a 0x1c178826b04de 0x1400c8049096a 0x14c07d401b803e))))) (q (q (q (q (w 0x3fc2ce853f00a2 0x7e415284eb08b2 0x6244ac807113ea 0x161c48b81c50036) (w 0x14137826b0032 0x12d400382f1008a 0x1e2618005803e 0xfac188844b12f9)) (q (w 0x6e1d587568033 0x2aa00fc3310b59 0x42c2d94049800a 0x10b4221406989ea) (w 0x42426f4071800a 0x42c280407f89c6 0xe4203fc07f0226 0x144d24081800a))) (q (q (w 0x29e00287a08107 0xa52055c0050ef9 0x1424240b9800a 0x386002864e81ab) (w 0x120a08dc0050fad 0x143aa4149800a 0x54e00284cc829b 0x1d1a0aec0050e95)) (q (w 0x144d6415f800a 0x5d600283d682cf 0x204a0bfc0050ca9 0x145214183800a) (w 0x63600286c08313 0xa20cfc00508fd 0x29e42764005800a 0x69e53b80068053)))) (q (q (q (w 0x17742ed817b04f9 0x11cc00341af8b42 0x6fe13d892a8377 0x1a0e5c863000d) (w 0x203c00341d1837e 0x78623b800683af 0x1a0f8caa7000d 0x16920fac1bf0866)) (q (w 0x83e2ce82018866 0x228a10bcb49000d 0x46c2d0421987de 0x7a410b411b8b3a) (w 0x8865128006842f 0x8b625f843505e1 0x1a08dc11b0b49 0x19c4547424986ba))) (q (q (w 0x35c3b4424b813a 0x96652385da84a7 0x22604480df01d9 0x55c2d881af138d) (w 0x178206fc147008a 0x168403a8259000a 0x5c60b881f881db 0x168403a82590491)) (q (w 0x14b415a84f2835f 0x16c407f810f0226 0x54c000410f8a22 0x1682089c5a104b2) (w 0x23447541538106 0x6b401a893b0abe 0x7e40da8a5e83f3 0xb0c4b785a100ea)))))) (q (q (q (q (q (w 0xfb40a984750472 0x8cc48c823f021e 0x16c411184bd01da 0x9640d7858f008a) (w 0x41ec83f50bba 0x271a0a9c1130bb2 0x16c42ee81530aee 0x11411f810f0446)) (q (w 0x37c07681af0b1e 0x44c2ec81af0b1e 0x6bc06f858e821f 0x8e206fc1130bb2) (w 0x267404f836d031a 0x43c06f83f5043e 0x6bc2c781130bb2 0x168412c807501da))) (q (q (w 0x29d41fa40df87b2 0x37c11c837907b2 0x5c420740ed8002 0x78c22b410f85ae) (w 0x117c041833d08ea 0x1a089c00108ea 0x249c00341538aba 0x43c2078141133a)) (q (w 0x1574089849105ae 0x8e423a80df01da 0x60c11c40ed8002 0x3b44b783ed0aba) (w 0x1b22087c00107b2 0xfb4087807511ca 0xf6411c80ed12de 0xe0c1bc80df0002)))) (q (q (q (w 0x37e2b584e880eb 0xe0c07988950319 0x7a400340ed83d2 0x22540768216821f) (w 0x148c080853c81db 0x50628383af0227 0x50429e810301bd 0x37c1d7852281bf)) (q (w 0x15ac089850681bf 0xcac52982a28227 0x4242c487e904e2 0x15ac28381130a7a) (w 0xbca089c0df01fe 0xf3415087670186 0x48408382710a0e 0x13a406f80ff0a7a))) (q (q (w 0x40c29e40c38226 0x44c27480c30a46 0x37e07683628187 0x29a089c0830b0d) (w 0x268425140a785f6 0xc7c4d14121823e 0x47c09083b1075a 0x16540de817e8243)) (q (w 0x30c251870d0b12 0xbec36480df09d2 0x44a0a0c3af112a 0x1a0a0c1411692) (w 0x164430e85950856 0x10dc0034171954e 0x18741d7870d0b16 0x5c4553859101da))))) (q (q (q (q (w 0x464009814082e3 0x5c407683d1111e 0x124c0de82d28283 0x1f4530834f0b2a) (w 0x162a0bfc0c30f9a 0xc542c4817f0182 0x246c3d184e90946 0x2d2423a80f301be)) (q (w 0x187429e80c30226 0x1e02060c17101da 0x216406040df8456 0x5c4192814082e3) (w 0x4060c0c11122 0x47c15b8a508283 0x5fe08c86b082e3 0x1a0c1c1bf0491))) (q (q (w 0x8840ea41af940e 0xb441c984ac83c7 0x10844bb827505ae 0xe4a0fcc1430df2) (w 0xd4c1d582af05ae 0x1304049421f8bfe 0xc9419b87671182 0x22d40038739055a)) (q (w 0x1be40fc821f095a 0xd7421081430772 0x24e07f8695037e 0x3fc3c2868310c9) (w 0x70c0f140938126 0x121c1af876f0dd2 0x12940df835d040e 0x78e21084ad08c6)))) (q (q (q (w 0x4fc4ad81c31419 0x8c17d81cb043f 0xd7410383d903c6 0x9d421084a5037e) (w 0x8c17d81ca83c7 0x88424e87b88443 0x78c25281bf06ba 0xec44d981ca8443)) (q (w 0x78c11085ff0cf2 0xd7421084a5037e 0x206a0f1c1f90397 0xf641d881f99042) (w 0x8a450242218842 0x2743e681d11182 0x167430786e283a3 0x7442cd81910b4a))) (q (q (w 0x7463e681bf040e 0x1f340e8893f000d 0x14220e8c1bf06e6 0x117c0a481e5083a) (w 0x108413a8221095a 0x170406f85468293 0xd8c386841d09e6 0x24c10383610292)) (q (w 0x8840f18117037e 0xdc415881d081bf 0xd7410380df01e6 0xd3c0f181170126) (w 0x12b40e5814308d2 0x37e21082750442 0x6fc3e68b4b000d 0x37c2f085ab002e))))))) (q (q (q (q (q (q (w 0x12b422f8469069e 0xd740a182070442 0x72c13a81170842 0x6bc0ea401783c6) (w 0x45c0df8017126a 0x40e5835d040e 0x1a540ad8ac6802f 0x4fc0a18207094a)) (q (w 0x45e585837281bf 0x40f581bf0419 0x209c0bb81168293 0x13ac07a859c822f) (w 0x71c0a485a10a7e 0x1f439c8117013a 0x29141bb8451089e 0xd7421083850016))) (q (q (w 0x9440df80170126 0x37c09f82070286 0x7e4331870c81eb 0xf642108a07144a) (w 0x7540df835d000e 0x14fa0a4c0df040e 0x1b6c0a3898301e2 0x81c07983d9064a)) (q (w 0x70c462894708a2 0x3d400083d90842 0xf0c1e3879681e3 0x50c07881490df2) (w 0x2cec27240f18842 0x45c028813281eb 0x113c03e87390566 0xe14005837708a2)))) (q (q (q (w 0x5ac59d80f501e6 0x24c21081230052 0x50c12881bf002e 0x37c0788191027e) (w 0x57c0ea400b840e 0x1f606f818280a3 0x83c46081890a51 0x8b40e18451064a)) (q (w 0x24c210807d0866 0x81c00585bb002e 0x6242d2407d81be 0x1f4078c5310b6a) (w 0x24c103800b0b76 0xc2a005c0df002e 0x24c00b804b04ce 0x1ef42a0404b8002))) (q (q (w 0x16c4293850b01ae 0x12e00b80df0096 0x37c0df835d0235 0xfdc06a404b8096) (w 0x2c06d804a80fb 0x142005c00b03a6 0x94c2d2404b8386 0x5c2ed85310b6a)) (q (w 0x8a00bc00101be 0xd740c381f503ee 0x5c103800b01be 0x144210844f08a2) (w 0x5c10380df06ba 0x81c06f835d0096 0x2ca40034017802e 0x2c10f8017000f))))) (q (q (q (q (w 0xd74210820707b2 0x36a005c0df037e 0x107c560401781fe 0x8c431872b0097) (w 0x382028c5e70866 0x168c16f84ad04c2 0x89c2c88851088e 0x11940da8863002e)) (q (w 0x1440e181c9082e 0x8b42ae84a50b66 0x5c25f80b90bce 0x16cc02881b510c6) (w 0x144a028c55d094a 0x15740118051072a 0x782028c5e70866 0x35606180938cc2))) (q (q (w 0x30c06bc6610491 0x206217808081bf 0x3d629682470a49 0xde407a810101a1) (w 0x30c029810d1492 0x198c43b8137008a 0x252c4d140d1874a 0x4341d383ab01a2)) (q (w 0x4da068c3af01fe 0x147419989a3077e 0xeac3318547021a 0xebc06883a501fe) (w 0x197c0d382f081a3 0x34407f86950cde 0x114061866108ee 0x91c48b40f58222)))) (q (q (q (w 0x39c120891f1232 0xb54023818b026e 0x941d583a5031e 0x3d408880d101fe) (w 0x444331805b0782 0x342012c0d10756 0x169a012c0250aa6 0x7fc0ca4047885a)) (q (w 0x7240e18a6b0f72 0x3461d1850e80b7 0xbfa043c0870a2d 0x23c1a340b38166) (w 0x106020868681cf 0x10ac07ac1bb0001 0x1842a480410a9a 0x134c17d86c90e62))) (q (q (w 0x23c073836b0136 0x88c34582568083 0xc9c03f821514be 0xd34386854d0792) (w 0xbec3648041069e 0x26c05780450a82 0x10604780e706d6 0x1642ac806b0a05)) (q (w 0xbec3648313009a 0x26c022808f013a 0x6b2030c0af06d6 0x4c409c808d03ce) (w 0x114047805f1016 0x23ba035c36b0136 0x1ac178868d01fe 0x27417d86c91196)))))) (q (q (q (q (q (w 0x134020806106d6 0x3fc074811080d7 0xcc01680fb011b 0x11404e82fb0d92) (w 0xd44026804100c2 0x184a035c06b069a 0x134035855900fe 0x26c022808f013a)) (q (w 0x10403080af06d6 0x2d5401340618626 0x11417b806b80fe 0x40604e8041015e) (w 0xbec36480f50bb1 0xd041e985a281eb 0x3d4022806b0296 0x26c467803b0d3e))) (q (q (w 0x404178808f06d6 0x10403080af0d92 0x157207ac2fb013a 0xec34f80f5064a) (w 0xc4408082f1119e 0x26c03082fb0d92 0x156207ac08f06d6 0x3d402680370c26)) (q (w 0x114047809d00d6 0x2bc1b5809b0082 0x11cc0cf406180c2 0xbc400080c500d7) (w 0x1b2418888cf0652 0x26c10e84d505f6 0x424551808f06d6 0x23c04e85590a06)))) (q (q (q (w 0xdac04d8041008a 0x168a04dc061015e 0x18da035c5a700d6 0x16604d806100b2) (w 0x1b241788a07014d 0x86c0aa862d05f6 0x18602c808f016e 0x245c23c85390105)) (q (w 0x4e409d813d09aa 0x23c03080ad0c9a 0x26e173831280c3 0x4d400a8343055a) (w 0x164047806107ea 0xb404640619016 0xe4074402d8066 0x3fc1e640318062))) (q (q (w 0x54a019c89d1266 0x84c24a862d0e1a 0x1a7c0d989f7131a 0x227417d86c90aca) (w 0xd0c1a782ab1266 0xdc01d808f00b2 0x464018403780c2 0xc408a82f68073)) (q (w 0x1b2401b82f10302 0xea4019809d05f6 0xd0c1a889330082 0xc6047805900c2) (w 0x226c178885d05ed 0x27401882fb0d92 0x10402c80610066 0xdbc0734031811e))))) (q (q (q (q (w 0xc04d40318062 0xc405e8015003a 0x760478343055a 0x52c596862b0b61) (w 0x52c12c4007800e 0xde14e81b28067 0x40c2ac812109b9 0x25fc00780fb0216)) (q (w 0x1b24026801500ba 0x74047809d05f6 0x3e00e836f0462 0x7c2020c61b0619) (w 0x4173871d0d8e 0x1b2402083250632 0xc9c546404185f6 0x10400a80b500c6))) (q (q (w 0xdac018808f001e 0x29a007c01d06de 0x6945a483250d8e 0x74018800f06de) (w 0x3c1b781a4802b 0x2fc1e64041803a 0x104398834d0dfe 0x2d400e836b002a)) (q (w 0x23c018800f0006 0x44401c8312802b 0x1c166402d805a 0x2fc3398b4910fa) (w 0xb141ec802d079a 0xc943978351069e 0xc4418f83270e62 0x2d400a805f1136)))) (q (q (q (w 0xdac1b7800f0006 0xbec3648031003a 0x1f3457b808f013a 0x382003c83f0007) (w 0x73c015400f836a 0x761c18002802b 0x1892016c01b0791 0xc615e800306fa)) (q (w 0x142c27681070a81 0x7a4024403980fe 0x12604e86228083 0x43a02cc0a91105) (w 0xb244ce406190c6 0x1fe0f4820c80c7 0x21f203ec37900f9 0x632046c0030712))) (q (q (w 0x7a40eb408f83d2 0x2b62ae810e8137 0x153205acaef021d 0x15ba05bc1e9025e) (w 0x7ac03f40bd874a 0x3da05fc4770b4e 0x7a40d040c583d2 0x3a60f481a281cf)) (q (w 0xa4a05cc1e90171 0x7a407c40f583d2 0x3e60f480fc81ef 0x84207dc1e90415) (w 0x7a43a840fd83d2 0x4560f486e28203 0x53208bc1e90ec5 0x7a41de411983d2))))))))) (q (q (q (q (q (q (q (q (w 0x48e0f486dc8237 0x42097c1e902cd 0x7a41c5401183d2 0x4ce0f4862a8263) (w 0x1209ac1e9033d 0x7a4055400583d2 0x4e60f481ba8157 0x43a035c1e900d5)) (q (w 0x12940b1413b8e2e 0x3f623e80fc827b 0x57a09fc8e90f09 0xc94372414388ee) (w 0x53611a85268293 0x79a0a9c16f0221 0x8e20adc0450522 0x298c087415f811e))) (q (q (w 0x59e571810e82c7 0x3fc08882b910ed 0x5de34e810e82df 0x22420c0c0a90501) (w 0x43a0c1c69d0152 0x2943d94187954e 0x6260da80b8814b 0x7ec0848a310a2d)) (q (w 0x6162db854d030a 0x62e23b86bb021d 0x63611380a3017d 0x63e04e86230471) (w 0x2fe18280bf09ca 0x4ca0c5c18b0bd1 0x11dc0c5808d0e2e 0x8e40c6851707b2)))) (q (q (q (w 0x1652099c30509ca 0x10b42ee418b9012 0x8ec466418d8b82 0xf6c377825e833f) (w 0x1340a7814503d6 0x1bf20a2c5ad01ee 0x1eb412f41a183d6 0x7ac2e585ad07b6)) (q (w 0x51c07d41a38b16 0x5e414f81ad0446 0x7ac366825f04c2 0x5e60ed849a81f7) (w 0x166a0d2c37f0795 0x271a0d3c5b101b2 0x29dc0874135826a 0x6be33b810e835b))) (q (q (w 0x21bc0ec865d052d 0xac1c08383046e 0x6ee192864b1056 0xcb419987270ebd) (w 0x1c204cc0ff0132 0xc5448d84f507f2 0x13f417989a3005e 0x1bcc27c824303fa)) (q (w 0xa840da81c5039a 0x41c27782710546 0x9c09080ff0cda 0xba038c099021a) (w 0x247c0fe82f3075e 0x19b415182a1038a 0x264086807104e2 0x198c3a9402f81fe))))) (q (q (q (q (w 0xf32038c3810e4e 0x1c607f807101ca 0x448d84770155 0x43409080450186) (w 0x2ae01789c700e2 0x6b2072cb2f0aa1 0x20ac1c180e508e2 0x43409080ab079a)) (q (w 0x9c01789c700e2 0xbe02280c301fe 0x441784770135 0xf34090841d0762) (w 0x941e64071870a 0x30c0178071070a 0x9600080ff008a 0xf42017c89f138d))) (q (q (w 0xe2038c38501fe 0x940388877062e 0x6cc0b68aa080e3 0x10b406b409b8362) (w 0xe4088841d03f6 0x2ae012809915a6 0x2bc31f873b0671 0xe1420e80ab0186)) (q (w 0x3fc04c80390222 0x10b408c4099804a 0x2be54c810e8157 0xc9c01c86690221) (w 0x271a012c0250132 0x94038409980ba 0x1c60e789c6804b 0x396014810b02d5)))) (q (q (q (w 0x43628481430a29 0x271a0a1ca07021d 0xe94123416d8386 0x6ce237810e835b) (w 0x69e2a081a70201 0x50429e80a50b0d 0x3ca052c1a7008a 0x22644e341a7811e)) (q (w 0x71625e894c837f 0x4c20e3c87504b1 0x26c466413184ce 0x3a40f780e68393) (w 0x55c0cf81c881cf 0x134452814e81d3 0x17cc32982d88393 0x4642d541cb87b2))) (q (q (w 0x55c0e481ca83a3 0x1a645a4846b05f6 0x7260e8808303a2 0x7240e5c0250365) (w 0x142f041c98002 0x19441d41c98392 0xb24408406581d2 0x74e0ab89f3133a)) (q (w 0x1b6c13082850959 0x27417f8175033e 0x208c10c8663018a 0x169406c815707b2) (w 0x271c21982fb0012 0x722062c1c90876 0x107428a41758402 0x216436b81a101e2)))))) (q (q (q (q (q (w 0x10cc25b82fb1696 0x31606281750392 0x3fc0a983370029 0x72421d89c7018a) (w 0xbec0e4893f0002 0x52c0268048818b 0x126041823508de 0x3c606281190b95)) (q (w 0x52e0ab88d30365 0x954021806d0111 0x1f6c56f83490032 0x3a00cc329057a) (w 0xca400c8adf04c2 0x12429b8a9715ce 0xf64235846f0be6 0x744041867d138e))) (q (q (w 0xf64078814b0f12 0xc942598030801f 0x3e00782168033 0x134021c42301d1) (w 0x28944e3859d02b2 0x1260628151001e 0x93c44f844b0e0d 0x146a036c1570d3e)) (q (w 0x88c063811b022a 0x1b411c81d3009a 0x191400488d30432 0x6c1ec819702ae) (w 0x117200dc325005a 0x3640808515050e 0x8b400c85a50472 0x36c1ec801b138e)))) (q (q (q (w 0x51200cc00f0092 0x28944e381a3039e 0x6e062859d02a2 0xf641c6832515bd) (w 0xde402c88948093 0x12411c8325005a 0x3e00780190036 0x8e200cc04d031d)) (q (w 0xbac3ee401b90ea 0x3e00780008093 0x2262b28aa3113d 0x176c16c822d0009) (w 0x162f082bd07b2 0x340f6824b0111 0x17c3a0855f0386 0x864411806d060e))) (q (q (w 0xf643c482d90c8a 0x36002815702aa 0x344e3812f0bb5 0x17042d880050472) (w 0x1600080c5001e 0x36001807d0fbd 0xf64006875d0471 0x8a455580c50b82)) (q (w 0x163c0f585b10bc2 0x400785a1000a 0x33420e801e800b 0x140628017001f) (w 0x16ac05585a6800b 0xf640e2401f8b3a 0x20a03ec13500db 0x2265a485f7085a))))) (q (q (q (q (w 0x7a062c1330b29 0x53c05d40c7800a 0xc5c09885368177 0x10b4087846f0176) (w 0x11ac09d40bb8bee 0x172a05dc0bb01e3 0x1406380bb01e2 0x2ac00280c50177)) (q (w 0x1405d801f0112 0x8e41d7817e8113 0x68427280770a1a 0x2242e5858b0d9a) (w 0x2ec5a4801f01b2 0x4642f0401f800a 0x7e002801f031a 0x22600280ef03a1))) (q (q (w 0x7c002816508dd 0x36403680b68157 0x1b1c02e8042816f 0x271a021c083016e) (w 0x2de217806d80da 0x7c002807d0085 0x43a021c0ab0112 0x1402182590156)) (q (w 0x67451b80be8087 0x7c00285950b4e 0x7ac096407d8086 0x1fc00c80f68113) (w 0x98c044822509ca 0xf7c0de80f504ca 0x2e200cc1eb01b2 0x10a410b4089837a)))) (q (q (q (w 0x15b42f28b490032 0x1fa00cc5990b56 0x15ac2dd805380a6 0x16640f5801909fa) (w 0x18a200ccb490b56 0xc41588239067a 0x13ac193805d0622 0x64431389c70112)) (q (w 0x1f400c8b490b0e 0x148a03fc01f0086 0x304055c1bd02ba 0x6600c82290052) (w 0x3b41c281eb00a5 0x2ac27440298006 0xa411c84e50182 0x6606c8b490032))) (q (q (w 0xc411c833d13b5 0x43c21789c700ba 0x1fc06c8019064e 0x10c5a4801f00fa) (w 0xa604485dc8033 0x1740188a8f1409 0x189c4e3802909e6 0x17842ee858f0452)) (q (w 0x7c02180190b42 0x140c24019800a 0x72c00c401f8032 0x3342b58ad28053) (w 0x7c00c8029085a 0x7ec1438516803f 0xc405b80288063 0x6400f8109000a))))))) (q (q (q (q (q (q (w 0x13ac14385088053 0x30c0728a048087 0xc9c02e89da80a7 0x36404089c700a6) (w 0x30c05480310086 0x4dc002833d0052 0x6401281090216 0xa1c2884029803e)) (q (w 0x42400f802902d2 0x9e404140198032 0x19f400fc5b70b36 0x271a002c0050032) (w 0x14000401981d2 0xa60ab8064800b 0x1902018c2d9138d 0x8a4006404386de))) (q (q (w 0x36235800301da 0x55c029c06314f5 0x19602687f080c7 0xe202ac05501ed) (w 0x1f607f86691152 0x144a03fc00502cd 0x2cb2040c52f083a 0x8e413f810101b2)) (q (w 0x1c3401084150ece 0x218c59482df064a 0x1fa010c00500fe 0x8600280210aba) (w 0x163c2c985710b15 0x2ae0aa89c68113 0x203c00784370101 0x28aa007c109020a)))) (q (q (q (w 0x1a60078069050e 0xe428b83270029 0xa1c0a9408181fe 0x10e44e380810aba) (w 0x1fc00780690856 0x3e0108109000a 0x54c1948015138d 0x1fc11789fb0872)) (q (w 0x8407f800f0b66 0x21445064005800a 0x1d840bc8195039e 0x932007c3fb0cf2) (w 0xfec007832f034a 0x162c0b98116801f 0x26c4ce401589d2 0x2b340ab83d91476))) (q (q (w 0x13405083728043 0x267404d83f50086 0x168a034c15707b2 0x8cc033407f8272) (w 0x10e02183f480cf 0x3a040c23d07c5 0x10842aa400f87b2 0x16c287824512b6)) (q (w 0xfec07683a314d6 0x286022811280b7 0x3b41b9833b0111 0x11d411c8423008a) (w 0x163c0b985870142 0x226022800101ae 0x286001837f0741 0x24c076800302bd))))) (q (q (q (q (w 0x148a044c089008a 0x22400040b7846a 0x11e023859c8113 0x71c04480451121) (w 0x216205cc0890472 0x22205dc089008a 0x2f411c40bf8d8e 0x163c0b980030e1a)) (q (w 0x43205ec045112a 0x17cc0f586fd0f22 0x8b44e384b70b4a 0x2f604480bf017a) (w 0xc9420e811f0e79 0x2f605e8000817f 0x8e405287910a0d 0x11414688950006))) (q (q (w 0x3bc43e801a814b 0x224052825907b2 0xfa444987328037 0xc9422c874108a2) (w 0x6e05e801b039a 0x2ea052c0890e2e 0x21d449f40bb8036 0x2f605d801b0112)) (q (w 0x49407586951645 0x6844e38027039a 0x8e425b8b4b144a 0x6c05280bb017a) (w 0x6c044820f0112 0x7405c401b8002 0x5c40f940278036 0x7411c80270b0e)))) (q (q (q (w 0x22438b801b008a 0x37c00dc01b094a 0x11f4041401d808a 0x11406a801a804f) (w 0x3e40cd80fc8107 0x10bc0c583050152 0x30c0128137003a 0x764e380450036)) (q (w 0x4dc02280270185 0x1743d24027804a 0x2263c88b1080bb 0x30c0128907026d) (w 0x2940d683cc814b 0x9409b80ff014b 0x19a429240b9808a 0x13ac08381030a12))) (q (q (w 0x2ec05c80888177 0x6c07f801d00ba 0x3fc052818c803b 0x9c0228025026e) (w 0xed202ec01b003a 0x142429289e7115a 0x22607f81070206 0x7402e8047011d)) (q (w 0x7600d8025026e 0x10ec4e381cd00e5 0x6040cc825e808f 0x3ea02ec1eb08fa) (w 0x54402e89c7039a 0x3fc0138047002e 0x11406180a908fa 0x7400d8025026e)))))) (q (q (q (q (q (w 0x2ec0ee803e802f 0xcdc275402781fe 0x271c0e680890056 0x20c013859d0876) (w 0x6c07f801d002e 0xf4c05680178002 0x35c00b80450b22 0x10200dc0170aba)) (q (w 0x6ac458401d804a 0x7343a084590642 0x9e1928017008a 0x2fa015c8fb021d) (w 0x18408f813f0242 0x11400b814106ba 0x1bc00d40418036 0x103418487e6808f))) (q (q (w 0x6ec32583cf0092 0x218c06b4049864a 0x5400b801b0092 0x6c0248045008e) (w 0x124431801d002e 0x7600d8045002e 0x281c06b804f0b0d 0x11400b8027138e)) (q (w 0x7409380410036 0x218c06b80148037 0x7407f81270036 0x6ba00ac017008a) (w 0x540bb4017894a 0x43a00dc00108ee 0x5c00d401d94e6 0x8ac5024017802a)))) (q (q (q (w 0x1060d889c6804f 0x271a023c1cd138d 0x65c302404982ae 0x1760d489c6809f) (w 0x271a02fc05f138d 0x5f44e3405780ae 0x1ce0cb86c680df 0x271a041c565138d)) (q (w 0x1a7c4e34035806a 0x23e45e89c68113 0x271a052c645138d 0x1d044e340a9932a) (w 0x2ee4b889c68173 0x271a05ec60b138d 0x56c4e340bf8432 0x3160b789c68183))) (q (q (w 0x271a04dc09b138d 0x1a44e340c786b6 0xa601489c680d3 0x271a040c081138d) (w 0xdc4e340218042 0x33633589c6806f 0x271a031c063138d 0x16c4e340b38166)) (q (w 0xbb4393854480b7 0x1404399870d0246 0x4940a389bd0cc6 0x114c01f80b907fa) (w 0x10d4192804708a2 0x114539854b0d4a 0x154400d8017002a 0x14f400d84a5002a))))) (q (q (q (q (w 0x21200ac045002a 0x21da00bc0ff0932 0xe5439580390fd2 0x47415a4017802e) (w 0x3fc425807c8037 0x21fc1228194807f 0x212022c84714d6 0x312023c015007e)) (q (w 0x11dc056403f807e 0x11dc00a801e80fb 0x1a743408086803f 0xf6438b8477011a) (w 0x60c019869c810b 0x3bc0f5808501e6 0x24c103807d003e 0x1a7400b8004803f))) (q (q (w 0x400f8093002a 0x540028540803f 0x54002853e8067 0x107c3b3802680fb) (w 0xc94006802d022a 0xcc04986a514e6 0x5ac03e83d9003e 0x540028551040e)) (q (w 0x36c3528118801b 0x142a8800d01fe 0x36000801f002a 0x28c07983890a29) (w 0x7ac1038a050eba 0x421b80231652 0x7c00680510862 0x7c006800b1216)))) (q (q (q (w 0x176c02c890a804f 0x89c28a838901e6 0x8c1bc8001004e 0x1bdc02884370862) (w 0x7c0058207002a 0x342013c0d7001a 0xfec104872b008a 0x2c1038015004e)) (q (w 0x4aa005c00d003e 0x2b8c056400d82da 0xc44881a6803f 0xe3c067400381da) (w 0x8fc04b807900f6 0xea455080c1063a 0xbc020806f0e0e 0x234c04080190112))) (q (q (w 0x28200cc04907b2 0x1d92003c0070552 0x9e1c183870292 0xb600f855d02c6) (w 0xb2019c70f0461 0x1b4001c00b0006 0x4a41e84041805a 0x18c11f848d111e)) (q (w 0x29404c805f060e 0x541ec80190062 0x10400980030156 0x3b40114013805a) (w 0x64002853c8033 0x2c00a82fb0026 0x1453980ae8047 0x21444dd402d802a)))))))) (q (q (q (q (q (q (w 0xec01b81bf011e 0x2ac36c803311f2 0x19c33a40338026 0xc3c1ee80bd05c6) (w 0xdfc18d82e9001a 0x2ac0098033027a 0x1742468052801b 0x1ddc14d841f089a)) (q (w 0xc940138603001a 0xbec00a80dd0f52 0xb404080130156 0x2fc08a400d8046) (w 0x154402480090026 0xc41838015000a 0x18c111800d0046 0x1241ec80ab005e))) (q (q (w 0x20a013c00d0046 0x9c019c0350896 0xf6405288d31046 0x8c00680490026) (w 0x9c1ec88ec804f 0x8c00680490026 0xc1c33183ce801b 0x2944118033005e)) (q (w 0xb402483d90062 0x30c01280ff0026 0xfa009c00b001a 0x360068013002a) (w 0x342a58435014d 0x2009c015000a 0x1544009802388d6 0x62009c015000a)))) (q (q (q (w 0xc009800b05f6 0x66035800c8007 0x13c00a81390b65 0x1cc0874025801a) (w 0x442bb4027801a 0x178c070826304ca 0x11cc0dc817b0ac2 0x2c0138aef156e)) (q (w 0x9400c800d00e6 0x13456540118002 0x54009867f000e 0x39a00cc011004e) (w 0x234c0508147009a 0xf6423a88410472 0x9c00680730026 0x6600080110032))) (q (q (w 0x45868065000d 0x15342a5817b021e 0x4400c853f0a82 0x340398013002a) (w 0x1c0238012800f 0x34503807e800f 0x660a1800c8023 0x98435381ed0129)) (q (w 0x123424384d5082e 0x299401e833501c2 0x107c27a81b5089a 0xdfc54b804b0636) (w 0x2adc53185b3027a 0x374008801908e6 0xc10d82fb002a 0x460098007001a))))) (q (q (q (q (w 0x19e40c98a330959 0x23b43da89bb0842 0x21443d4823707b2 0x661fd82fb01ba) (w 0xc00980150022 0x4e2008c001000e 0x3400885490872 0x4c00a80190002)) (q (w 0x4c02380070006 0xdcc46480a88007 0x36001813a800f 0x1240598043000d) (w 0x167403b80e0800f 0x4e2008c003002a 0x242009c003101e 0x2c200cc5a3062e))) (q (q (w 0xcec19f808b0596 0xc3ad82c706ea 0x962ec85a30706 0xb8400c87c509e9) (w 0x1764012809d0bce 0x2cc00985490b86 0x7c001880f030e 0x2d4001880f02c6)) (q (w 0x4e0008003101e 0x166c2a0890d0299 0x2bca00cc003002a 0x7e001847302c2) (w 0x4e05680010026 0x2b400983d30a91 0x1c02b809a8027 0x27c010899d00d2)))) (q (q (q (w 0x124001807507b2 0x1542003c0130012 0x1400680218046 0x118c34b4023802a) (w 0x1e8c1e6894b0e3e 0x2ec40f856b0cc6 0x3b423a823907b2 0x4c011800d002a)) (q (w 0x32c27480010016 0x162c29e852301a6 0x542c485870282 0x1c012c0030016) (w 0x62406640078046 0x2400180070052 0xe0c04f899d0446 0x8c00684750472))) (q (q (w 0x400980250092 0x264d780b6800f 0x2c2c381410a7a 0x6c00c40258006) (w 0x14fc55a82048033 0x15428e40278006 0x9c59d820304ce 0x6c00c81b90022)) (q (w 0xf32008c023000e 0x661c183b301c6 0x200c15883011469 0x240423a8239096e) (w 0x246c23082db0006 0x213c00880190252 0x5423a82390706 0x8c00680130006)))))) (q (q (q (q (w 0x360008007004a 0x153400389550bb9 0xc00685a70b8e 0x1ab41ac8a58800f) (w 0xad443b839507c2 0x27a439d82ae801b 0x26c41ca823f131e 0xc00a81110072)) (q (w 0x1c061802301fe 0x3fc00a800d0016 0x2c00380c30046 0x14010810e800f) (w 0x1400186a5002a 0x8fc3444005802a 0x141ca80070056 0x182006c00310c6))) (q (q (w 0x45c27a40118006 0x108452240138036 0x2b34094841700e2 0x11cc30880130382) (w 0x34001801515e6 0x141c1802b147e 0x40038011096e 0x50c006c01114c6)) (q (w 0x4400f80008023 0xf4c00e8001801a 0x16a000c0010a92 0xfec0058015018e) (w 0x504004400d800e 0x34001800b0b0e 0x77c21081948013 0x2144104872b147e)))) (q (w 0x4002800907f6 0x6dc0644009800e 0x1c00784e31202 0x150c00a85410a7e) (w 0x14000800d0006 0x5400b40018012 0x50002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h79 h95 h97 h109 h112 h114 h119 h123 h125 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1331 82),Z2681,(R (R u1 Z18 1) u2 2)⟩,⟨Z403,(R u63 Z1566 63),Z3071,Z403⟩,⟨Z778,(R Z1983 u167 167),(R Z3919 u79 79),Z778⟩,⟨(R (R Z1074 u93 93) u117 117),(R u112 Z2254 112),Z4030,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨Z139,(R (R Z1393 u95 95) u123 123),(R u126 Z2794 126),Z139⟩,⟨Z517,(R (R Z1655 u95 95) u128 128),(R u126 (R u125 Z3211 125) 126),Z517⟩,⟨Z820,Z2043,Z3943,Z820⟩,⟨(R Z1154 u151 151),(R (R Z2300 u61 61) u173 173),(R (R Z4055 u93 93) u109 109),(R Z1154 u151 151)⟩⟩,⟨⟨Z277,Z1432,(R Z2880 u184 184),Z277⟩,⟨Z598,Z1791,(R u63 Z3246 63),Z598⟩,⟨(R u82 Z907 82),(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3966 u79 79),(R u82 Z907 82)⟩,⟨Z1211,(R u112 Z2472 112),(R Z4104 u109 109),Z1211⟩⟩,⟨⟨Z345,Z1500,(R Z2991 u62 62),Z345⟩,⟨Z671,Z1866,Z3896,Z671⟩,⟨Z966,Z2170,Z4005,Z966⟩,⟨Z1231,(R Z2615 u179 179),(R Z4131 u109 109),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1351,Z2692,(R u65 Z28 65)⟩,⟨(R u65 Z437 65),(R u63 Z1572 63),Z3112,(R u65 Z437 65)⟩,⟨Z783,Z1997,(R Z3924 u93 93),Z783⟩,⟨(R u82 Z1109 82),Z2259,Z4035,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1401,(R u63 Z2808 63),(R Z190 u66 66)⟩,⟨Z531,(R u98 Z1735 98),(R u126 Z3222 126),Z531⟩,⟨(R Z824 u79 79),Z2047,Z3949,(R Z824 u79 79)⟩,⟨Z1161,(R u112 Z2368 112),(R (R Z4062 u93 93) u121 121),Z1161⟩⟩,⟨⟨(R Z296 u66 66),Z1438,Z2901,(R Z296 u66 66)⟩,⟨Z614,(R Z1796 u97 97),(R u63 Z3273 63),Z614⟩,⟨Z935,(R u34 Z2125 34),(R Z3975 u79 79),Z935⟩,⟨Z1215,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z4111 u121 121),Z1215⟩⟩,⟨⟨Z383,Z1538,(R (R Z3015 u114 114) u121 121),Z383⟩,⟨Z719,(R u98 Z1932 98),Z3901,Z719⟩,⟨(R u82 Z998 82),(R Z2196 u171 171),(R Z4011 u121 121),(R u82 Z998 82)⟩,⟨Z1235,Z2630,Z4154,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1367 u155 155),(R Z2697 u114 114),(R u1 Z100 1)⟩,⟨(R u65 Z452 65),(R Z1629 u160 160),(R (R Z3119 u123 123) u128 128),(R u65 Z452 65)⟩,⟨Z791,(R (R Z2009 u111 111) u119 119),(R Z3930 u109 109),Z791⟩,⟨(R u82 Z1119 82),(R u112 Z2266 112),Z4044,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1423,(R u63 Z2817 63),(R u65 Z227 65)⟩,⟨Z554,Z1746,(R u63 Z3234 63),Z554⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2054 112),(R Z3956 u117 117),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u126 Z2374 126),(R Z4069 u109 109),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z309,Z1442,(R (R Z2909 u119 119) u128 128),Z309⟩,⟨Z618,(R u98 Z1836 98),Z3496,Z618⟩,⟨Z951,(R u98 Z2152 98),(R Z3979 u79 79),Z951⟩,⟨Z1222,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z4119 u117 117),Z1222⟩⟩,⟨⟨Z389,(R u126 Z1542 126),(R u63 Z3025 63),Z389⟩,⟨Z723,(R u98 Z1943 98),Z3907,Z723⟩,⟨(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),Z4017,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R Z2644 u123 123),(R (R Z4159 u117 117) u121 121),(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1389 u95 95) u123 123),(R (R Z2724 u61 61) u181 181),(R u65 Z127 65)⟩,⟨(R Z509 u66 66),Z1644,(R Z3123 u128 128),(R Z509 u66 66)⟩,⟨(R u112 Z816 112),(R u112 Z2039 112),(R Z3937 u121 121),(R u112 Z816 112)⟩,⟨Z1142,Z2273,Z4048,Z1142⟩⟩,⟨⟨(R u65 Z238 65),Z1427,(R u63 Z2824 63),(R u65 Z238 65)⟩,⟨(R Z561 u79 79),Z1779,(R u63 Z3242 63),(R Z561 u79 79)⟩,⟨(R u82 Z901 82),Z2060,(R Z3962 u79 79),(R u82 Z901 82)⟩,⟨Z1191,(R u63 Z2398 63),(R Z4076 u121 121),Z1191⟩⟩,⟨⟨Z330,(R (R Z1469 u61 61) u157 157),(R (R Z2934 u61 61) u185 185),Z330⟩,⟨Z634,(R u98 Z1840 98),Z3849,Z634⟩,⟨Z962,(R u98 Z2160 98),Z3988,Z962⟩,⟨Z1226,(R (R (R (R Z2539 u97 97) u114 114) u117 117) u121 121),(R Z4127 u109 109),Z1226⟩⟩,⟨⟨Z398,(R u63 Z1557 63),(R u63 Z3035 63),Z398⟩,⟨(R Z748 u143 143),Z1955,Z3914,(R Z748 u143 143)⟩,⟨Z1023,Z2223,Z4023,Z1023⟩,⟨(R u82 Z1323 82),Z2652,(R Z4165 u121 121),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),Z2682,(R u65 Z24 65)⟩,⟨Z404,(R u63 Z1568 63),(R Z3094 u188 188),Z404⟩,⟨Z779,(R Z1984 u167 167),Z3921,Z779⟩,⟨(R (R Z1075 u93 93) u117 117),(R u112 Z2255 112),(R Z4031 u121 121),(R (R Z1075 u93 93) u117 117)⟩⟩,⟨⟨Z185,Z1394,Z2795,Z185⟩,⟨Z518,(R (R Z1656 u95 95) u128 128),(R u126 (R u125 Z3212 125) 126),Z518⟩,⟨(R u112 Z821 112),Z2044,Z3944,(R u112 Z821 112)⟩,⟨(R Z1155 u151 151),(R (R Z2302 u61 61) u173 173),(R Z4059 u93 93),(R Z1155 u151 151)⟩⟩,⟨⟨Z288,Z1433,(R Z2884 u184 184),Z288⟩,⟨Z607,Z1792,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z607⟩,⟨(R u82 Z910 82),(R (R Z2112 u97 97) u109 109),(R Z3969 u79 79),(R u82 Z910 82)⟩,⟨Z1212,(R u112 Z2474 112),Z4108,Z1212⟩⟩,⟨⟨(R Z347 u79 79),Z1501,(R u126 Z3003 126),(R Z347 u79 79)⟩,⟨Z705,Z1882,(R Z3897 u79 79),Z705⟩,⟨Z967,(R Z2191 u171 171),Z4006,Z967⟩,⟨Z1232,(R Z2616 u179 179),Z4141,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1363 u155 155),Z2693,(R u65 Z29 65)⟩,⟨(R u65 Z440 65),(R u63 Z1573 63),Z3113,(R u65 Z440 65)⟩,⟨Z785,(R (R Z2005 u111 111) u119 119),Z3925,Z785⟩,⟨(R u82 Z1113 82),(R u112 Z2261 112),Z4038,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1404,(R u63 Z2811 63),(R u1 Z213 1)⟩,⟨Z541,(R u98 Z1736 98),(R u126 Z3223 126),Z541⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2051 112),Z3950,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,(R u126 (R u112 Z2369 112) 126),(R Z4063 u93 93),Z1167⟩⟩,⟨⟨(R Z298 u66 66),Z1439,Z2904,(R Z298 u66 66)⟩,⟨Z615,(R u98 Z1826 98),Z3327,Z615⟩,⟨Z941,(R u98 Z2145 98),(R (R Z3976 u79 79) u117 117),Z941⟩,⟨Z1216,(R u112 (R Z2483 u111 111) 112),Z4112,Z1216⟩⟩,⟨⟨Z384,(R u126 Z1539 126),(R u63 Z3019 63),Z384⟩,⟨Z720,(R u98 Z1936 98),(R Z3902 u93 93),Z720⟩,⟨(R u82 Z1000 82),Z2200,(R Z4012 u121 121),(R u82 Z1000 82)⟩,⟨Z1248,(R (R Z2641 u119 119) u123 123),(R Z4155 u121 121),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1375,(R Z2699 u114 114),(R u65 Z115 65)⟩,⟨Z455,(R Z1630 u160 160),(R (R Z3120 u123 123) u128 128),Z455⟩,⟨Z794,(R (R Z2010 u111 111) u119 119),Z3934,Z794⟩,⟨(R u82 Z1120 82),(R u112 Z2267 112),(R Z4045 u117 117),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1424,(R u63 Z2820 63),(R u65 Z231 65)⟩,⟨Z558,Z1763,(R u63 Z3235 63),Z558⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2055 112),Z3957,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2375 126),Z4073,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z310,Z1444,(R (R Z2910 u119 119) u128 128),Z310⟩,⟨Z621,(R u98 Z1837 98),Z3498,Z621⟩,⟨Z952,(R u98 Z2154 98),Z3982,Z952⟩,⟨Z1223,(R (R u112 Z2487 112) u128 128),Z4120,Z1223⟩⟩,⟨⟨Z392,(R u126 Z1545 126),(R u63 Z3029 63),Z392⟩,⟨(R Z745 u143 143),(R u98 Z1944 98),(R Z3908 u109 109),(R Z745 u143 143)⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),(R Z4018 u93 93),(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),(R (R Z2645 u119 119) u123 123),(R Z4160 u117 117),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1390 u95 95) u123 123),(R (R Z2726 u61 61) u181 181),(R u65 Z128 65)⟩,⟨(R Z510 u66 66),Z1646,(R u126 (R u125 Z3208 125) 126),(R Z510 u66 66)⟩,⟨Z817,Z2040,Z3938,Z817⟩,⟨Z1148,Z2294,(R Z4050 u93 93),Z1148⟩⟩,⟨⟨(R u65 Z239 65),Z1428,(R u63 Z2826 63),(R u65 Z239 65)⟩,⟨(R Z563 u79 79),Z1780,(R u63 Z3243 63),(R Z563 u79 79)⟩,⟨(R u82 Z902 82),Z2064,(R Z3963 u79 79),(R u82 Z902 82)⟩,⟨Z1192,(R u63 Z2399 63),Z4077,Z1192⟩⟩,⟨⟨Z332,(R (R Z1470 u61 61) u157 157),(R (R Z2935 u61 61) u185 185),Z332⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1841 98),Z3857,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z963,(R u98 Z2161 98),Z3994,Z963⟩,⟨Z1227,(R u34 (R u18 Z2551 18) 34),(R (R Z4128 u109 109) u117 117),Z1227⟩⟩,⟨⟨Z399,(R u63 Z1560 63),(R u63 Z3036 63),Z399⟩,⟨(R Z749 u143 143),Z1958,(R Z3915 u121 121),(R Z749 u143 143)⟩,⟨Z1038,Z2233,(R Z4024 u109 109),Z1038⟩,⟨(R u82 Z1325 82),Z2678,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1337,Z2690,(R u65 Z25 65)⟩,⟨Z405,(R u63 Z1569 63),(R Z3096 u188 188),Z405⟩,⟨Z780,Z1985,Z3922,Z780⟩,⟨(R u82 Z1103 82),(R u112 Z2256 112),Z4032,(R u82 Z1103 82)⟩⟩,⟨⟨Z187,Z1399,(R u126 Z2799 126),Z187⟩,⟨Z519,(R (R Z1657 u95 95) u128 128),(R u126 Z3220 126),Z519⟩,⟨(R u112 Z822 112),(R u112 Z2045 112),(R Z3945 u93 93),(R u112 Z822 112)⟩,⟨Z1156,Z2329,(R (R Z4060 u93 93) u117 117),Z1156⟩⟩,⟨⟨(R Z294 u66 66),Z1436,Z2897,(R Z294 u66 66)⟩,⟨Z608,(R Z1794 u97 97),(R u63 Z3269 63),Z608⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3970 u79 79),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1213,(R u112 Z2476 112),(R Z4109 u117 117),Z1213⟩⟩,⟨⟨(R Z348 u79 79),Z1502,(R u126 Z3004 126),(R Z348 u79 79)⟩,⟨Z706,(R (R (R Z1899 u97 97) u109 109) u117 117),Z3899,Z706⟩,⟨(R u18 Z972 18),(R Z2193 u171 171),(R Z4008 u117 117),(R u18 Z972 18)⟩,⟨Z1233,(R Z2619 u179 179),Z4149,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1364 u155 155),(R Z2695 u114 114),(R u65 Z31 65)⟩,⟨(R u65 Z446 65),Z1606,Z3117,(R u65 Z446 65)⟩,⟨Z788,(R Z2007 u119 119),Z3928,Z788⟩,⟨(R u82 Z1114 82),(R u112 Z2262 112),Z4039,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1413,(R u63 Z2814 63),(R u65 Z221 65)⟩,⟨Z546,(R u98 Z1739 98),(R (R u126 Z3229 126) u128 128),Z546⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2052 112),(R Z3951 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2370 112),Z4067,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1440,(R (R Z2906 u119 119) u128 128),Z300⟩,⟨Z616,(R u98 Z1827 98),Z3328,Z616⟩,⟨Z948,(R u98 Z2148 98),(R Z3977 u79 79),Z948⟩,⟨Z1217,(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z4114 u109 109),Z1217⟩⟩,⟨⟨Z387,Z1540,(R u63 Z3023 63),Z387⟩,⟨Z721,(R u98 Z1937 98),Z3903,Z721⟩,⟨(R u82 Z1007 82),Z2205,Z4013,(R u82 Z1007 82)⟩,⟨Z1264,(R (R Z2642 u119 119) u123 123),Z4156,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1381,(R (R Z2721 u61 61) u181 181),(R u65 Z125 65)⟩,⟨Z491,(R Z1631 u160 160),(R Z3121 u123 123),Z491⟩,⟨Z814,Z2011,(R Z3935 u117 117),Z814⟩,⟨Z1126,(R u112 Z2268 112),Z4046,Z1126⟩⟩,⟨⟨(R u65 Z232 65),Z1425,(R u63 Z2821 63),(R u65 Z232 65)⟩,⟨(R Z559 u79 79),Z1777,(R u63 Z3236 63),(R Z559 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,(R Z3958 u121 121),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R u63 Z2394 63),(R Z4074 u117 117),Z1182⟩⟩,⟨⟨Z320,Z1446,(R Z2911 u128 128),Z320⟩,⟨Z622,(R u98 Z1838 98),Z3613,Z622⟩,⟨Z960,(R u98 Z2157 98),Z3984,Z960⟩,⟨Z1224,Z2499,(R Z4121 u121 121),Z1224⟩⟩,⟨⟨Z393,(R u126 Z1546 126),(R u63 Z3030 63),Z393⟩,⟨(R Z746 u143 143),(R u98 Z1948 98),Z3912,(R Z746 u143 143)⟩,⟨(R u82 Z1011 82),(R (R Z2221 u111 111) u123 123),Z4019,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R (R Z2646 u119 119) u123 123),(R Z4162 u121 121),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1391 u123 123),Z2753,(R u65 Z129 65)⟩,⟨Z512,Z1649,(R u126 (R u125 Z3209 125) 126),Z512⟩,⟨(R u112 Z818 112),Z2041,(R Z3940 u79 79),(R u112 Z818 112)⟩,⟨(R Z1151 u151 151),(R (R Z2297 u61 61) u173 173),(R Z4053 u93 93),(R Z1151 u151 151)⟩⟩,⟨⟨Z244,Z1429,Z2859,Z244⟩,⟨(R Z564 u79 79),Z1789,(R u63 Z3244 63),(R Z564 u79 79)⟩,⟨(R u82 Z903 82),Z2076,(R Z3964 u79 79),(R u82 Z903 82)⟩,⟨Z1202,(R u63 Z2401 63),(R Z4097 u121 121),Z1202⟩⟩,⟨⟨Z336,(R (R Z1471 u61 61) u157 157),(R (R Z2938 u61 61) u185 185),Z336⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1850,Z3866,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨Z964,(R u98 Z2163 98),Z3996,Z964⟩,⟨Z1228,(R u34 (R u18 Z2561 18) 34),(R Z4129 u109 109),Z1228⟩⟩,⟨⟨Z400,(R u63 Z1562 63),(R u63 Z3037 63),Z400⟩,⟨(R Z750 u143 143),(R Z1979 u167 167),Z3916,(R Z750 u143 143)⟩,⟨Z1052,(R u112 Z2250 112),Z4028,Z1052⟩,⟨(R u82 Z1328 82),Z2679,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,Z2691,(R u65 Z26 65)⟩,⟨(R u65 Z434 65),(R u63 Z1571 63),Z3111,(R u65 Z434 65)⟩,⟨Z782,Z1991,Z3923,Z782⟩,⟨(R u82 Z1107 82),Z2257,(R Z4034 u93 93),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1400,(R (R Z2802 u114 114) u117 117),(R Z188 u66 66)⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),(R u126 Z3221 126),Z522⟩,⟨(R u112 Z823 112),(R u112 Z2046 112),Z3946,(R u112 Z823 112)⟩,⟨Z1158,(R u126 (R u112 Z2367 112) 126),(R Z4061 u93 93),Z1158⟩⟩,⟨⟨(R Z295 u66 66),Z1437,Z2898,(R Z295 u66 66)⟩,⟨Z610,(R Z1795 u97 97),(R u63 Z3271 63),Z610⟩,⟨Z917,(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R Z3971 u79 79) u109 109),Z917⟩,⟨Z1214,(R u112 Z2479 112),Z4110,Z1214⟩⟩,⟨⟨Z353,Z1503,(R u126 Z3010 126),Z353⟩,⟨Z716,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3900,Z716⟩,⟨(R u82 Z997 82),(R Z2195 u171 171),Z4010,(R u82 Z997 82)⟩,⟨Z1234,(R Z2620 u179 179),(R Z4153 u117 117),Z1234⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1366 u155 155),(R Z2696 u114 114),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z447 65),(R Z1627 u160 160),(R (R Z3118 u123 123) u128 128),(R u65 Z447 65)⟩,⟨Z789,(R (R Z2008 u111 111) u119 119),Z3929,Z789⟩,⟨(R u82 Z1115 82),Z2265,(R Z4040 u109 109),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1421,(R u63 Z2815 63),(R u65 Z225 65)⟩,⟨Z548,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3233 63),Z548⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,Z3955,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 (R u112 Z2371 112) 126),Z4068,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z308,Z1441,(R (R Z2907 u119 119) u128 128),Z308⟩,⟨Z617,(R u98 Z1828 98),Z3488,Z617⟩,⟨Z950,(R u98 Z2151 98),(R (R Z3978 u79 79) u121 121),Z950⟩,⟨Z1218,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4118,Z1218⟩⟩,⟨⟨Z388,(R u126 Z1541 126),(R u63 Z3024 63),Z388⟩,⟨Z722,(R u98 Z1942 98),Z3906,Z722⟩,⟨(R u82 Z1008 82),Z2211,Z4014,(R u82 Z1008 82)⟩,⟨(R (R Z1283 u93 93) u121 121),(R Z2643 u119 119),(R Z4158 u117 117),(R (R Z1283 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1388 u95 95),(R (R Z2722 u61 61) u181 181),(R u65 Z126 65)⟩,⟨Z501,Z1643,(R (R Z3122 u123 123) u128 128),Z501⟩,⟨Z815,Z2021,Z3936,Z815⟩,⟨Z1129,Z2269,(R Z4047 u121 121),Z1129⟩⟩,⟨⟨(R u65 Z233 65),Z1426,(R u63 Z2823 63),(R u65 Z233 65)⟩,⟨(R Z560 u79 79),Z1778,(R u63 Z3241 63),(R Z560 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2057 112),Z3959,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R u63 Z2396 63),Z4075,Z1190⟩⟩,⟨⟨Z329,(R Z1468 u157 157),(R (R Z2933 u61 61) u185 185),Z329⟩,⟨Z628,(R u98 Z1839 98),Z3765,Z628⟩,⟨Z961,(R u98 Z2158 98),(R Z3986 u93 93),Z961⟩,⟨Z1225,Z2511,Z4122,Z1225⟩⟩,⟨⟨Z394,(R Z1547 u93 93),(R u63 Z3031 63),Z394⟩,⟨(R Z747 u143 143),(R u98 Z1950 98),(R Z3913 u117 117),(R Z747 u143 143)⟩,⟨(R u82 Z1012 82),(R (R Z2222 u111 111) u123 123),Z4022,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),Z2647,Z4163,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),(R u126 Z2793 126),(R u65 Z130 65)⟩,⟨Z513,(R (R Z1654 u95 95) u128 128),(R u126 (R u125 Z3210 125) 126),Z513⟩,⟨(R u112 Z819 112),(R u112 Z2042 112),Z3942,(R u112 Z819 112)⟩,⟨(R Z1153 u151 151),(R (R Z2299 u61 61) u173 173),(R Z4054 u93 93),(R Z1153 u151 151)⟩⟩,⟨⟨Z275,Z1430,Z2874,Z275⟩,⟨Z597,Z1790,(R u63 Z3245 63),Z597⟩,⟨(R u82 Z906 82),Z2094,(R (R Z3965 u79 79) u93 93),(R u82 Z906 82)⟩,⟨Z1210,(R u63 Z2402 63),Z4103,Z1210⟩⟩,⟨⟨Z342,(R (R Z1473 u61 61) u157 157),Z2965,Z342⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1852,Z3895,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z965,Z2166,(R Z3998 u109 109),Z965⟩,⟨Z1229,Z2594,(R (R Z4130 u109 109) u121 121),Z1229⟩⟩,⟨⟨Z401,(R u63 Z1563 63),Z3042,Z401⟩,⟨Z777,(R Z1982 u167 167),Z3918,Z777⟩,⟨(R (R Z1071 u93 93) u117 117),Z2252,(R Z4029 u117 117),(R (R Z1071 u93 93) u117 117)⟩,⟨(R u82 Z1329 82),Z2680,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
