import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 1138823) (lf 136902151184537) (lf 66528037642343) (lf 14362894422)) (node (lf 10268893331) (lf 127008023060679) (lf 139104933028083) (lf 10268893331)) (node (lf 1368103) (lf 123709085524113) (lf 1007679) (lf 1368103)) (node (lf 132503030833297) (lf 9150593986187843141784) (lf 105563585773596) (lf 132503030833297))) (node (node (lf 11208351879) (lf 68723570810909) (lf 549498535348551754) (lf 133054732320846)) (node (lf 10268893321) (lf 15638143177) (lf 7986896983) (lf 10268893321)) (node (lf 11342766217) (lf 14564368595) (lf 3178789) (lf 11342766217)) (node (lf 133602945163411) (lf 16980353229) (lf 15033172003) (lf 133602945163411))) (node (node (lf 95117487743115) (lf 4362592303) (lf 1695919) (lf 133055940280416)) (node (lf 1843357) (lf 14832738445) (lf 136905574121688) (lf 1843357)) (node (lf 11611234445) (lf 118211661586583) (lf 100065222246416) (lf 11611234445)) (node (lf 4353710855362368028694) (lf 576514084926357584) (lf 11677769774) (lf 4353710855362368028694))) (node (node (lf 13892706439) (lf 1859779) (lf 64329148555315) (lf 16241279082)) (node (lf 1008911880117485712) (lf 53331750412305) (lf 139104664527069) (lf 1008911880117485712)) (node (lf 11745452199) (lf 123709622509769) (lf 100065759117336) (lf 11745452199)) (node (lf 66524279136281) (lf 2007269) (lf 131953610063926) (lf 66524279136281)))) (node (node (node (lf 1204363) (lf 9150449853405433594008) (lf 128108608430249) (lf 1597546)) (node (lf 14429659287) (lf 127008023044231) (lf 139104664576181) (lf 14429659287)) (node (lf 100616656707719) (lf 8855378520966094717072) (lf 576527830432333886) (lf 100616656707719)) (node (lf 132504104607889) (lf 14765670602) (lf 15369207836) (lf 132504104607889))) (node (node (lf 13356032135) (lf 12953559197) (lf 68727060930605) (lf 15369683030)) (node (lf 119309428007061) (lf 1663051) (lf 7986667575) (lf 119309428007061)) (node (lf 12416524425) (lf 16443449557) (lf 3293509) (lf 12416524425)) (node (lf 12416622771) (lf 139103322218701) (lf 1335402) (lf 12416622771))) (node (node (lf 43433863553039) (lf 576496490592567352) (lf 576522881959002160) (lf 1876074)) (node (lf 1581201) (lf 423382350740111374) (lf 136904768684216) (lf 1581201)) (node (lf 12684992653) (lf 118761685827734) (lf 117657408552976) (lf 12684992653)) (node (lf 101717107859607) (lf 15101305049) (lf 131953073193006) (lf 101717107859607))) (node (node (lf 7674638247921714299016) (lf 1679561) (lf 4501537041969656250418) (lf 136355548954736)) (node (lf 1859747) (lf 123709085573325) (lf 139104597410012) (lf 1859747)) (node (lf 1450033) (lf 119311441666201) (lf 117657945423896) (lf 1450033)) (node (lf 101717107974297) (lf 531481937547149350) (lf 13087801408) (lf 101717107974297)))) (node (node (node (lf 1597587) (lf 12685041835) (lf 136904835670185) (lf 16644595832)) (node (lf 14429642899) (lf 8486466157489704943750) (lf 9150688575524852891828) (lf 14429642899)) (node (lf 127005875364007) (lf 16309199059) (lf 8658067521) (lf 127005875364007)) (node (lf 1466419) (lf 1810525) (lf 136349911810076) (lf 1466419))) (node (node (lf 900803498022609030) (lf 12684992669) (lf 139104127393965) (lf 133055269191766)) (node (lf 14832607389) (lf 927853687049044106) (lf 4722911483303528562776) (lf 14832607389)) (node (lf 1400875) (lf 16443416725) (lf 3285391) (lf 1400875)) (node (lf 12685090997) (lf 6510338135) (lf 16912769148) (lf 12685090997))) (node (node (lf 9731956871) (lf 12953559225) (lf 16175177937) (lf 16644874360)) (node (lf 15100780697) (lf 114912858300559) (lf 8255332459) (lf 15100780697)) (node (lf 279249568330498062) (lf 53332287348761) (lf 9664544784) (lf 279249568330498062)) (node (lf 101167352135830) (lf 1859683) (lf 105565330604086) (lf 101167352135830))) (node (node (lf 14161207443) (lf 1876173) (lf 133605898215603) (lf 138555109113976)) (node (lf 1482915) (lf 132505178595529) (lf 1139544861982818492) (lf 1482915)) (node (lf 62126769446929) (lf 136903762026649) (lf 10201415704) (lf 62126769446929)) (node (lf 136902151184567) (lf 15638257863) (lf 15369502784) (lf 136902151184567)))) (node (node (node (lf 10134560903) (lf 1540266) (lf 9150666052578913616040) (lf 15369617486)) (node (lf 14429905047) (lf 15638012103) (lf 8121147495) (lf 14429905047)) (node (lf 8486322021408760414342) (lf 133605092909203) (lf 8657969249) (lf 8486322021408760414342)) (node (lf 12148170899) (lf 16980386013) (lf 12886237248) (lf 12148170899))) (node (node (lf 11476787339) (lf 106115557073053) (lf 1974479) (lf 15369764960)) (node (lf 1228942) (lf 15906480331) (lf 136905641238745) (lf 1228942)) (node (lf 11745452171) (lf 4353854988144777674774) (lf 83572547584016) (lf 11745452171)) (node (lf 16443220149) (lf 1843297) (lf 13087653934) (lf 16443220149))) (node (node (lf 13892722831) (lf 581699) (lf 16174948529) (lf 133056342933606)) (node (lf 12953264273) (lf 13893165199) (lf 4722929499901061333084) (lf 12953264273)) (node (lf 97318524510351) (lf 66526963769369) (lf 138548129792016) (lf 97318524510351)) (node (lf 31339772813337) (lf 958565) (lf 123157516910646) (lf 31339772813337))) (node (node (lf 954862087519248530) (lf 56630687948871) (lf 133605831098546) (lf 954862087519248530)) (node (lf 1482925) (lf 132506252353741) (lf 1056863) (lf 1482925)) (node (lf 97318524493969) (lf 136903761928345) (lf 138548666662936) (lf 97318524493969)) (node (lf 136902151184565) (lf 15504007335) (lf 133053792796736) (lf 136902151184565))))) (node (node (node (node (lf 1204359) (lf 136901614182553) (lf 136905372803303) (lf 15033983072)) (node (lf 100615582834835) (lf 118210990497927) (lf 136905641320661) (lf 100615582834835)) (node (lf 56628540203047) (lf 132505178546321) (lf 974943) (lf 56628540203047)) (node (lf 106114751733905) (lf 9150593986187708924056) (lf 13087506460) (lf 106114751733905))) (node (node (lf 13355835527) (lf 68723570745373) (lf 549498535348551722) (lf 136353267253326)) (node (lf 12416393367) (lf 14564270217) (lf 7986896951) (lf 12416393367)) (node (lf 15637749927) (lf 14832804051) (lf 3326245) (lf 15637749927)) (node (lf 16308920467) (lf 14832738461) (lf 15033720928) (lf 16308920467))) (node (node (lf 95118293049483) (lf 4228309039) (lf 131956832059566) (lf 136354475212896)) (node (lf 1253521) (lf 1695823) (lf 136905574121656) (lf 1253521)) (node (lf 15906218155) (lf 118761685926086) (lf 105562780467216) (lf 15906218155)) (node (lf 4353710854812276670486) (lf 576514084926324816) (lf 15369355310) (lf 4353710854812276670486))) (node (node (lf 13892968591) (lf 11953940565911115726914) (lf 4501537042520553046098) (lf 16643981418)) (node (lf 1368227) (lf 62127843434513) (lf 139104664527037) (lf 1368227)) (node (lf 11745452175) (lf 136904298930391) (lf 105563317338136) (lf 11745452175)) (node (lf 66524816023577) (lf 1892455) (lf 133053121708086) (lf 66524816023577)))) (node (node (node (lf 1335435) (lf 9150418326558640242840) (lf 136905372803273) (lf 16107724912)) (node (lf 100615582834823) (lf 7896134315035445444742) (lf 139104933028053) (lf 100615582834823)) (node (lf 127005875314855) (lf 1728595) (lf 8658067577) (lf 127005875314855)) (node (lf 7084346957107568115856) (lf 1802450) (lf 10469851164) (lf 7084346957107568115856))) (node (node (lf 92919001391241) (lf 16980123837) (lf 139104396091597) (lf 126458199326806)) (node (lf 14564139161) (lf 13893214411) (lf 113038991888536552793096246) (lf 14564139161)) (node (lf 15637881001) (lf 14564368533) (lf 3260743) (lf 15637881001)) (node (lf 12685058227) (lf 139103053717661) (lf 16107462768) (lf 12685058227))) (node (node (lf 9731956875) (lf 576496490592567344) (lf 576522881958805552) (lf 16108003440)) (node (lf 1843345) (lf 423381800648753166) (lf 1121530463204868280) (lf 1843345)) (node (lf 15906349229) (lf 118211594469526) (lf 123154966773776) (lf 15906349229)) (node (lf 100617327796375) (lf 15101305041) (lf 133052584837166) (lf 100617327796375))) (node (node (lf 12013707411) (lf 1745097) (lf 134706483716307) (lf 138554572243056)) (node (lf 10773348927599370633250) (lf 132505178595533) (lf 139104597409980) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 136903762043033) (lf 123155503644696) (lf 35737416622097)) (node (lf 136901614297269) (lf 531481387455791142) (lf 113262583201856) (lf 136901614297269)))) (node (node (node (lf 873787397950750854) (lf 12617924778) (lf 9150666052579048063176) (lf 16913031292)) (node (lf 118209782145171) (lf 5973352521) (lf 9298262528114529304756) (lf 118209782145171)) (node (lf 127005875298439) (lf 14295916691) (lf 8658034801) (lf 127005875298439)) (node (lf 12282405043) (lf 68725987057693) (lf 11677319203) (lf 12282405043))) (node (node (lf 900812294652502150) (lf 16980091053) (lf 1080994217999302828) (lf 136353804124246)) (node (lf 121508719730837) (lf 7315497035) (lf 4722911483303528562744) (lf 121508719730837)) (node (lf 11745468587) (lf 1761367) (lf 3309941) (lf 11745468587)) (node (lf 12416622741) (lf 6510338127) (lf 100067235512366) (lf 12416622741))) (node (node (lf 96216999387271) (lf 12953559217) (lf 16175177905) (lf 16913309820)) (node (lf 12953297041) (lf 13893198023) (lf 2072701) (lf 12953297041)) (node (lf 279249568330465294) (lf 66526426882073) (lf 131951059927056) (lf 279249568330465294)) (node (lf 101167352037526) (lf 63229100089443) (lf 13087719478) (lf 101167352037526))) (node (node (lf 14161436819) (lf 1876181) (lf 134156727894226) (lf 14161436819)) (node (lf 1417385) (lf 114912858284177) (lf 1139544861982818492) (lf 1417385)) (node (lf 106114751783085) (lf 136904298930377) (lf 131951596797976) (lf 106114751783085)) (node (lf 101717107875993) (lf 15638257831) (lf 126456722931776) (lf 101717107875993)))) (node (node (node (lf 11208302727) (lf 1458346) (lf 67627280851019) (lf 126457662455886)) (node (lf 118209782145159) (lf 13490512009) (lf 8121147479) (lf 118209782145159)) (node (lf 8486322024707295297670) (lf 16309182611) (lf 8657969217) (lf 8486322024707295297670)) (node (lf 16308936883) (lf 15101304989) (lf 1597603) (lf 16308936883))) (node (node (lf 13624270987) (lf 139101174472877) (lf 1974447) (lf 126458870415456)) (node (lf 1286297) (lf 14832771277) (lf 136905641238713) (lf 1286297)) (node (lf 783720904639398026) (lf 4353854987594686316566) (lf 85771570872336) (lf 783720904639398026)) (node (lf 1499191) (lf 4722803383716721393744) (lf 113261375242286) (lf 1499191))) (node (node (lf 11745222795) (lf 1630403) (lf 132507057856721) (lf 136354877866086)) (node (lf 15100747921) (lf 936862535504150670) (lf 4722929499901061333052) (lf 15100747921)) (node (lf 11879702699) (lf 123709622509781) (lf 85772107743256) (lf 11879702699)) (node (lf 35737953558553) (lf 1876195) (lf 15369420854) (lf 35737953558553))) (node (node (lf 954862087519273109) (lf 98531217821732469624815622) (lf 2007157) (lf 954862087519273109)) (node (lf 1876141) (lf 123709085556881) (lf 1056831) (lf 1876141)) (node (lf 106114751783057) (lf 8265118743802991411352) (lf 10940022812) (lf 106114751783057)) (node (lf 136901614280857) (lf 15503777959) (lf 136352327729216) (lf 136901614280857))))) (node (node (node (node (lf 1335431) (lf 7084382990303170461848) (lf 136904835915977) (lf 1876163)) (node (lf 10268893319) (lf 127008023109831) (lf 136905641320629) (lf 10268893319)) (node (lf 100617059377319) (lf 132506252353681) (lf 974911) (lf 100617059377319)) (node (lf 132504104607913) (lf 14832787659) (lf 113260167282716) (lf 132504104607913))) (node (node (lf 11208417415) (lf 12953559221) (lf 1941613) (lf 138552290541646)) (node (lf 14563877015) (lf 15638012041) (lf 7986798679) (lf 14563877015)) (node (lf 12416589993) (lf 16443416787) (lf 3162431) (lf 12416589993)) (node (lf 8929043885775664726162) (lf 16980353181) (lf 1876131) (lf 8929043885775664726162))) (node (node (lf 918828892453732493) (lf 1432179870104207406) (lf 1974385) (lf 138553498501216)) (node (lf 1581209) (lf 423382350740144198) (lf 136905573990584) (lf 1581209)) (node (lf 12685025453) (lf 972895731106496662) (lf 13087408144) (lf 12685025453)) (node (lf 101717107957927) (lf 576514084792107088) (lf 126455514972206) (lf 101717107957927))) (node (node (lf 7600842263877932630150) (lf 1646787) (lf 4501537042520553046066) (lf 16912449642)) (node (lf 1400995) (lf 62128917192781) (lf 139104664395965) (lf 1400995)) (node (lf 11745419407) (lf 123709622509721) (lf 13087473688) (lf 11745419407)) (node (lf 66524279021593) (lf 531481937547378758) (lf 136351656640566) (lf 66524279021593)))) (node (node (node (lf 1597579) (lf 9150449853405433495704) (lf 136905372803241) (lf 16241279043)) (node (lf 118209782161559) (lf 8486430125394151096454) (lf 139104933028021) (lf 118209782161559)) (node (lf 127004935774343) (lf 14430150867) (lf 8658067569) (lf 127004935774343)) (node (lf 8855301943827497320616) (lf 1802442) (lf 131951865233436) (lf 8855301943827497320616))) (node (node (lf 110512261243017) (lf 12685058205) (lf 139104396091565) (lf 14362165334)) (node (lf 7969822186296669536392) (lf 13758980235) (lf 2039929) (lf 7969822186296669536392)) (node (lf 15637749897) (lf 16443482325) (lf 3318163) (lf 15637749897)) (node (lf 12148170901) (lf 139103053652125) (lf 16241680498) (lf 12148170901))) (node (node (lf 96216999387275) (lf 576496490592534576) (lf 576522881690370096) (lf 16241279077)) (node (lf 1843393) (lf 114912858300615) (lf 8389615731) (lf 1843393)) (node (lf 1433647) (lf 1777753) (lf 15369109520) (lf 1433647)) (node (lf 828762948696850582) (lf 15101272273) (lf 136351119769646) (lf 828762948696850582))) (node (node (lf 14161191059) (lf 1876169) (lf 134706483716275) (lf 136355683172466)) (node (lf 1384611) (lf 114912858316945) (lf 139104597278908) (lf 1384611)) (node (lf 62126769446959) (lf 136904298930389) (lf 15369175064) (lf 62126769446959)) (node (lf 106115288719529) (lf 15638257891) (lf 117660629778496) (lf 106115288719529)))) (node (node (node (lf 4764852231) (lf 12617924778) (lf 8855486620552901755048) (lf 117661569302606)) (node (lf 12282159239) (lf 14027399367) (lf 9298276040562678857908) (lf 12282159239)) (node (lf 6715398561535624495238) (lf 16309215443) (lf 8658034785) (lf 6715398561535624495238)) (node (lf 100617462112403) (lf 15101305045) (lf 11678277678) (lf 100617462112403))) (node (node (lf 11476770955) (lf 16980091037) (lf 1135037413527748780) (lf 138552827412566)) (node (lf 990895282651824268) (lf 14027432139) (lf 4722911483303528431672) (lf 990895282651824268)) (node (lf 96218878664843) (lf 4353854988144777773126) (lf 3277175) (lf 96218878664843)) (node (lf 16443187381) (lf 6376054863) (lf 105564793733166) (lf 16443187381))) (node (node (lf 113809185431687) (lf 12953526449) (lf 16175145169) (lf 15435907174)) (node (lf 15100780689) (lf 113813078204559) (lf 68727732084797) (lf 15100780689)) (node (lf 279249018239107086) (lf 53332287332377) (lf 133050571571216) (lf 279249018239107086)) (node (lf 100617260679318) (lf 1035953273856082082) (lf 113261912113206) (lf 100617260679318))) (node (node (lf 945853788350218387) (lf 1026937276964864194) (lf 134156727894194) (lf 945853788350218387)) (node (lf 1482921) (lf 132506252353743) (lf 1056891) (lf 1482921)) (node (lf 97318524526737) (lf 123709622395033) (lf 133051108442136) (lf 97318524526737)) (node (lf 136901614297257) (lf 128108608413863) (lf 12885770304) (lf 136901614297257)))) (node (node (node (lf 13355786375) (lf 1548349) (lf 67627280850987) (lf 13825294414)) (node (lf 7896026202252887867526) (lf 14564335817) (lf 8121147447) (lf 7896026202252887867526)) (node (lf 11879653543) (lf 8929188018558074372242) (lf 8657838145) (lf 11879653543)) (node (lf 12282388627) (lf 16980353237) (lf 13825761358) (lf 12282388627))) (node (node (lf 13624500363) (lf 9298023808193998979228) (lf 1892559) (lf 15033253984)) (node (lf 1286289) (lf 15906513101) (lf 136905641107641) (lf 1286289)) (node (lf 11879686315) (lf 119311441748119) (lf 10939924496) (lf 11879686315)) (node (lf 4353710855362368127014) (lf 436900847076180048) (lf 117659421818926) (lf 4353710855362368127014))) (node (node (lf 13892706443) (lf 1663171) (lf 1085497268139327664) (lf 138553901154406)) (node (lf 15101075609) (lf 1712209) (lf 4722929499901061201980) (lf 15101075609)) (node (lf 11879702695) (lf 136903762043093) (lf 10939990040) (lf 11879702695)) (node (lf 66524816023607) (lf 1908965) (lf 126456051843126) (lf 66524816023607))) (node (node (lf 1237015) (lf 118211393167559) (lf 68727597867123) (lf 1237015)) (node (lf 1876149) (lf 132505178579089) (lf 1007735) (lf 1876149)) (node (lf 132504104607919) (lf 9150593986187843240088) (lf 95667980976156) (lf 132504104607919)) (node (lf 106115288604825) (lf 1044962122311188646) (lf 138551351017536) (lf 106115288604825))))) (node (node (node (node (lf 1597575) (lf 9150449853405433594024) (lf 136904835915945) (lf 15436636262)) (node (lf 12282175639) (lf 118211393151111) (lf 139104664576213) (lf 12282175639)) (node (lf 96218610196615) (lf 8265082710607389065360) (lf 778303) (lf 96218610196615)) (node (lf 132503030800529) (lf 14765670602) (lf 117658213859356) (lf 132503030800529))) (node (node (lf 13355901063) (lf 12953559213) (lf 68727060930667) (lf 123159664394326)) (node (lf 14563877013) (lf 8560262142083443769480) (lf 7986798647) (lf 14563877013)) (node (lf 15637815465) (lf 14832836821) (lf 3260741) (lf 15637815465)) (node (lf 7852236853) (lf 139103322218709) (lf 15436374118) (lf 7852236853))) (node (node (lf 1171471) (lf 1581121) (lf 576522881959002192) (lf 15436914790)) (node (lf 1843353) (lf 423382350740144142) (lf 1121530463204868280) (lf 1843353)) (node (lf 15906250925) (lf 118761685926038) (lf 113259361976336) (lf 15906250925)) (node (lf 101717107957911) (lf 123709890961617) (lf 11677810734) (lf 101717107957911))) (node (node (lf 1187857) (lf 1745091) (lf 4501537042520552914994) (lf 133057014022256)) (node (lf 1466531) (lf 62128917192721) (lf 139104127525053) (lf 1466531)) (node (lf 792729753094504590) (lf 136903762043081) (lf 113259898847256) (lf 792729753094504590)) (node (lf 106115288719541) (lf 531481937547378726) (lf 138550679928886) (lf 106115288719541)))) (node (node (node (lf 1335443) (lf 9150449853405299277976) (lf 132506789159081) (lf 16241942642)) (node (lf 12282159251) (lf 8486466154191170060422) (lf 9298276040563618513076) (lf 12282159251)) (node (lf 100617059360903) (lf 133605092925651) (lf 8658067553) (lf 100617059360903)) (node (lf 8855234388183685070992) (lf 1720522) (lf 133051376877596) (lf 8855234388183685070992))) (node (node (lf 756688309946753158) (lf 16980091061) (lf 132507057627309) (lf 131955757547606)) (node (lf 12684861589) (lf 13893197963) (lf 66528440295513) (lf 12684861589)) (node (lf 8560118009301034123400) (lf 14832803989) (lf 3342687) (lf 8560118009301034123400)) (node (lf 16443154611) (lf 9298167940976408625308) (lf 16644333688) (lf 16443154611))) (node (node (lf 113809185431691) (lf 576496490458316848) (lf 16175177961) (lf 16242221170)) (node (lf 10537345169) (lf 14027448523) (lf 8389615723) (lf 10537345169)) (node (lf 279249568330498086) (lf 66526963769431) (lf 126453501706256) (lf 279249568330498086)) (node (lf 101167352135846) (lf 123709823844560) (lf 138550143057966) (lf 101167352135846))) (node (node (lf 12013723795) (lf 1745101) (lf 134706483585203) (lf 138554706460786)) (node (lf 1417379) (lf 123709085573321) (lf 139104060407996) (lf 1417379)) (node (lf 62125695688721) (lf 123709622493337) (lf 126454038577176) (lf 62125695688721)) (node (lf 106115288719513) (lf 128108608643271) (lf 123158187999296) (lf 106115288719513)))) (node (node (node (lf 9597689991) (lf 1540274) (lf 9150634525732254580904) (lf 123159127523406)) (node (lf 14429642887) (lf 14564270279) (lf 8121147507) (lf 14429642887)) (node (lf 8486285992611741450374) (lf 14430134419) (lf 8658034753) (lf 8486285992611741450374)) (node (lf 133602945179827) (lf 15101305037) (lf 12215148598) (lf 133602945179827))) (node (node (lf 13624254603) (lf 139101174472885) (lf 1974503) (lf 15033213024)) (node (lf 1237135) (lf 14832738507) (lf 4722911483302723125304) (lf 1237135)) (node (lf 11611234443) (lf 4353854988144777773078) (lf 3187075) (lf 11611234443)) (node (lf 12685058197) (lf 1576312652513853518) (lf 11677491246) (lf 12685058197))) (node (node (lf 11745239183) (lf 106115490054320) (lf 16175145137) (lf 131956831289446)) (node (lf 15101075613) (lf 13893197967) (lf 68727731888189) (lf 15101075613)) (node (lf 97318524510375) (lf 53332287234073) (lf 136349106503696) (lf 97318524510375)) (node (lf 1515577) (lf 1089996469384528034) (lf 117659958689846) (lf 1515577))) (node (node (lf 954862087250813074) (lf 1630279) (lf 134156727763122) (lf 954862087250813074)) (node (lf 1876137) (lf 123709085573265) (lf 1056887) (lf 1876137)) (node (lf 106114751783081) (lf 136904298930329) (lf 136349643374616) (lf 106114751783081)) (node (lf 136901614297241) (lf 15504007367) (lf 131954281152576) (lf 136901614297241)))) (node (node (node (lf 10134610055) (lf 68723839311901) (lf 67627146371115) (lf 131955220676686)) (node (lf 1253401) (lf 15638077641) (lf 7986896999) (lf 1253401)) (node (lf 12416524455) (lf 7852466261) (lf 3350935) (lf 12416524455)) (node (lf 16308953267) (lf 14832803997) (lf 14362632278) (lf 16308953267))) (node (node (lf 909820592747806859) (lf 4362592311) (lf 1892527) (lf 131956428636256)) (node (lf 1581213) (lf 15906611405) (lf 136904835801273) (lf 1581213)) (node (lf 12684992683) (lf 119311441649815) (lf 95667175669776) (lf 12684992683)) (node (lf 4353710855362368126998) (lf 576514084926357592) (lf 123156980039726) (lf 4353710855362368126998))) (node (node (lf 11745222791) (lf 1728707) (lf 1990771) (lf 16107044970)) (node (lf 15101075601) (lf 62128917192783) (lf 4722929499900524331068) (lf 15101075601)) (node (lf 96218744414351) (lf 119311441764505) (lf 95667712540696) (lf 96218744414351)) (node (lf 31339772715033) (lf 1941733) (lf 12214681654) (lf 31339772715033))) (node (node (lf 47832447000599) (lf 127007486189767) (lf 112434528969722038816768052) (lf 47832447000599)) (node (lf 1026919682631073954) (lf 132506252353737) (lf 1007711) (lf 1026919682631073954)) (node (lf 132504104607917) (lf 9150562459341049888920) (lf 100066027552796) (lf 132504104607917)) (node (lf 136902151184553) (lf 1908841) (lf 13826023502) (lf 136902151184553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fa339c3150685 0x16d233ac54b02de 0x150a33bc16f02e2 0x19de33b853f02da) (w 0x113233cc29d04e9 0x5ac126467b8cee 0x18ec20086428cfb 0x18fc1ac85728cff)) (q (w 0x5c412646818cd2 0x1a1614e83828d07 0x12c2343c36904e9 0x16ca344c4010932) (w 0x932345c241047e 0x5c4226468d83c6 0x195c173854e8d1f 0x1a4e08f81d08d23))) (q (q (w 0x6f234ac4990a11 0x9d234bc23f03ba 0x53a176c2ed05e6 0x5b412646998206) (w 0x1a7617383c28d37 0x1a7e24c849b0c55 0x1a7c32d84a50c65 0x173424d85bc8d3f)) (q (w 0x126c25485e48d43 0x18cc24e85d68d47 0x12742ee46a38d46 0x129c32d46a58932) (w 0xf0a352c6a50bca 0x68c00946a7869e 0x26405c46a981ce 0x1ab60da84948d57)))) (q (q (q (w 0xd22357c01b0065 0xfa2358c295053a 0x12da359c4990802 0x126428586b58802) (w 0x1ae61fd83488d6f 0x1aee09f814309d5 0x1af62f783990bf9 0x17f235fc36b0991)) (q (w 0x4a360c2350452 0x1752361c6010b3e 0x4a362c5b300c6 0x16cc2e9859700b6) (w 0x1b2628886448d8f 0x1b2e2d886130025 0x1b362f485990025 0x168e2d186030025))) (q (q (w 0x1b3e1d483a704e9 0xe32368c2af0bd5 0x1b561d086d38556 0x185a1afc35f0d0d) (w 0x4a343c5a300ba 0x18042cf861500ba 0x189a36bc6870762 0x1b5c36cc3b3076a)) (q (w 0x17bc1d885ec8daf 0x16f41d885be8db7 0x17ac22085b48dbb 0x1b8617482748dbf) (w 0x4a371c5f10bd6 0x97c1c345a58b4a 0xf8427446e584ba 0x12a42e846e787be))))) (q (q (q (q (w 0x165c00946e98bda 0x77431945978ba6 0x179a375c5ed0bae 0xe8413a46ed8952) (w 0x175c1a785e48ddf 0x48c07f46f18bb2 0x17bc0ee86428de7 0x18c05c46f58bb2)) (q (w 0x189c24d86428def 0x8940bb80fe8df3 0x1bf61ca82748df7 0x18a42cf86fb0b79) (w 0x133426e46fb828a 0x18a42cf80fe8dff 0xf7c1f084ea8b3f 0x194c2d880fe8e03))) (q (q (w 0x3ac28f85228b63 0x148e038838a8a3f 0x852381c4810989 0x1c161138257027a) (w 0x13241f084850de5 0x11d2379c0e3098a 0x1c261ed870787c2 0xd1a385c22b042d)) (q (w 0x174366470d862e 0x1c462f583170e1f 0x1c4e02e805b0b75 0x1c5607180e703a9) (w 0x2e238bc0a30171 0x1c3c2f5471980b6 0x96c12f834a8e1f 0x1c7612185b48e37)))) (q (q (q (w 0x1c7e2f585d100c6 0x1c7c120823f0d89 0x17bc11f85d88e3f 0x174424e85fa8e43) (w 0x176424e86428e47 0x17b425085f88e4b 0x1ca624084748e4f 0x1cae288850b0bf5)) (q (w 0x1b3c13a82f9079d 0x1314264848b0816 0x1cbe28b86328e5b 0x17ea398c4810981) (w 0x18aa399c5130a36 0x190a39ac62f0806 0x190a39bc50f0a16 0x17ea39cc5130a32))) (q (q (w 0x190a39dc5ef0a2a 0x1cee39d851d0a2e 0x1cf62ec85150bc9 0x6dc19780b300f1) (w 0xa3e12d828e8167 0x1422197c2af070d 0x87c2e7473f899a 0x87c33247418afa)) (q (w 0x16e400947438b16 0x1c5400945958b2a 0x167400947158e36 0xf4c31e459d8bfe) (w 0x1e60d680788e8b 0x6b631d85150cb5 0x1d1e1ed83e108e5 0x18c208bc0e3022d)))))) (q (q (q (q (q (w 0x19a23a4c4a5093e 0x1ce639c863f0a2a 0x1d2e11281930429 0x1d361ee83e10985) (w 0x1d3e041819d03a1 0x1d462de834f0b99 0x8223a9c21f0491 0x82a104c20d01ea)) (q (w 0x19f2105c0f301f2 0x8f2106c50709f2 0x100422347558176 0x6c411e4757884e) (w 0x3cc07c82068eb3 0x1d6e0ce8216840f 0x118a3aec1250315 0xd6425a475f8616))) (q (q (w 0x1d8e21384d88ec3 0xeba3b2c30d04e9 0x64423247678576 0x25c04880128ed3) (w 0x1db61ef84348ed7 0x85a3abc4f90ead 0x9323b7c1a90362 0x4ea3b8c50709f2)) (q (w 0x1dce10b821b027e 0x13fc232477580ba 0x1dd60ce87748eef 0x1bd406281e10ad5) (w 0x159a3bcc1bb0c86 0x15a23bdc5eb018a 0x7742fa477d818a 0x23c009477f8cc6)))) (q (q (q (w 0x4f412b4781812a 0x7843b04783844e 0x1e1623e84dc8ec3 0x2e23c3c42709bd) (w 0x94c10c45238a46 0x1e2e0f081c08f13 0x9223c6c1db0ee1 0x1e4610b878f843a)) (q (w 0x15da3c9c323075d 0x16d23cac1db03ba 0x18823cbc5b303ba 0x17523ccc6410766) (w 0x188a3cdc5d90766 0x19123cec6430766 0xe3a3cfc6250766 0xf410d47a1807a))) (q (q (w 0x1e9608181c08f47 0x5523d3c39309b9 0x18436b47a98206 0x1eb60c8821a8f57) (w 0x1ebe30b83b10c29 0x112a3d8c1030379 0xe7437747b3884a 0x180c1d985fe8ddf)) (q (w 0x1ebe36c87ae8f6b 0x1ea23dbc317071d 0xca424847a98a0e 0x1eee08181528f73) (w 0x13a23dec27d0ddd 0x12423dfc4ef0372 0x1f0627784e90372 0x1f0e2d183b30b39))))) (q (q (q (q (w 0x6ec37581e10ef9 0x1f16192831c8efb 0x118a3e3c1ed04ad 0xb9c1e247c989fe) (w 0x1f360c881bc8f97 0x3823e7c21d0495 0xcb427747d180b2 0x97412f838e8fa7)) (q (w 0x18ec1d9861a8fab 0x7841d9877a8faf 0x1dee3ce877903ba 0x16523ecc2f5079d) (w 0xe323edc06100c6 0x3943b947dd8796 0x1a0a3efc21b0ee7 0x13b23f0c50709f2))) (q (q (w 0x18c2da47e38456 0x17240b585528fcb 0x1fa60a6816d0fcf 0x1ad23f3c6770fcd) (w 0x12ca35ac50309f2 0x1a4a3f5c4ed08f6 0x46c08b807300e2 0x18c387843d071e)) (q (w 0xe5c13a82ef05b6 0x17c42f4838d072a 0xed42f586db0b32 0x9405c46938bda) (w 0x1a4c3f7c0610fdb 0x1a4e2f683b50bd6 0x17b41da85eb05b2 0x132424a84748fe3)))) (q (q (q (w 0x72c0e480f5063a 0x2e408d811700e2 0xe641c787f10882 0x9fc1ea82970532) (w 0xe341ca839704ea 0xed42f586db0052 0x16642f486930bda 0x7842fd427f8be2)) (q (w 0x110421e811a8d27 0x4c05c808f0fe3 0xabc2cc85e90fda 0x17b41da85eb04fe) (w 0x17b41da85eb05ae 0xcac03d427f84fe 0x9d20d9c0750366 0x1fce1ad83610556))) (q (q (w 0xd1c13e835b04e9 0x4c18b87f58696 0x17c42f482af0556 0xabc36647f78b32) (w 0x9fc3fb87f98126 0xd1c14b828c8fef 0x19418b81110696 0x2e401d80cb0026)) (q (w 0x9fc2cc85e90132 0x1ff616a834a8ff7 0x1ff23fbc7f70ff5 0x1fe400980b9062e) (w 0x17a41d985eb055e 0x9f41a447f98b32 0x1fdc2f747fb86c2 0x1fb23fbc27f0ff2))))))) (q (q (q (q (q (q (w 0x1fde3fb87ed8042 0x1ae23fcc315071d 0x112a3fec38d0792 0xf241a347ff884e) (w 0x8f2401c3891003 0x64c1cc811701e6 0x86c10c838d0ffa 0xc5c366803900b6)) (q (w 0x26405c80c11006 0x1fdc13f83b30bde 0x1c441c747fd8fda 0x1fb43fb87118172) (w 0x1fde13f80990ffa 0x17ac2f482ef0dc5 0x1ff61cb82748dc7 0x9d2401c4010965))) (q (q (w 0x1843874805864e 0xc3413f470f8bd6 0x3cc0224807871e 0x58421f803f0232) (w 0xe6c1cb805b0196 0x158c3c585fa9013 0x124c063807d098e 0x3d408f81230692)) (q (w 0x202408d81150502 0xe5c1cc827506c2 0x141c281838d0d9a 0x4042cc85f10bd2) (w 0xc5c40387f70ba2 0x202613f838f062a 0x9d4405c3970719 0x201c2f885e906c2)))) (q (q (q (w 0x94014834904fe 0x17aa403c27f1012 0x201c2f783b30fde 0x17bc1d985eb0fe2) (w 0x1fc63fb8599100e 0x17ea400c8010715 0x201e23d847d0982 0x17dc26486b30bf5)) (q (w 0xa5c14c843b023e 0x17cc146811b0232 0x16642f483fb05a6 0x9dc3f887f70202) (w 0x2441a546b38052 0x4c359827f062e 0x86a404c5e90b32 0x454406c0f5034a))) (q (q (w 0xf400487f70b32 0xd0c18a87f11012 0x462407c27f0d66 0xc54407843f101a) (w 0xecc2f783610686 0x202401e80090d66 0x166413f87f70fe2 0x1fde40487f10da2)) (q (w 0xd0a406c3b30da1 0xab413a830d06b6 0x1acc13f85f10bd2 0x202440685ef0fee) (w 0x8405c427f8fe2 0x9fe3f6827e8d67 0x1fb61ad836104e9 0x75c0f081d30ba1))))) (q (q (q (q (w 0x1fde143834a8fe3 0xd2415a829504e9 0x140c3c54809879e 0xdcc13a480f8a0e) (w 0x204e16b80b89023 0x20561a583170e1d 0x17dc1ff82e30cf5 0x9fc27c843707fa)) (q (w 0x3cc107467b8a86 0x11f427485fc902f 0x17cc1e987c908f6 0x17c2fa83d70cf6) (w 0x1b3415c85fb00a2 0xe143f683630bf2 0xd241858315062e 0x17c42f485030696))) (q (q (w 0x17bc05c803b0b32 0x17ac1da85ed0766 0xadc1c5467b9026 0xc5c1a387ed0f93) (w 0x17a433d80230026 0x2e401d85990be2 0xed42f683b30bde 0xe3433dc8130bd6)) (q (w 0x1ac419182749033 0x17c42f482bb0696 0x205416d481b9032 0x205633d85eb1036) (w 0x118c40dc3d30be9 0xe5c3f68348903b 0x17a440a83b30bde 0x174240ac8190be2)))) (q (q (q (w 0x19dc03981d50f76 0x10e42f985f7071e 0x1f943878059087a 0x1b8c16d8441008e) (w 0x1b6c1da85eb072a 0x141c40c88150bda 0x124a3f2c67b04fe 0x205626084c9036a)) (q (w 0x8c03980390025 0xe3c05c82170432 0x20662cc85e9043a 0x2e42f683b50e1d) (w 0xe3a40fc3150636 0x201c26e48218cf6 0x2064410881f0bf2 0xe5c13a82970532))) (q (q (w 0x13e41c886bd072a 0x19ec2f885e909fe 0x19ec1c683b90fca 0x207e1ca87fc9033) (w 0x17ac33d82870e21 0x1b6c3f285ef0766 0x1d842fd467b9032 0xe942fe8815100e)) (q (w 0x9d414f82f301c2 0xcf419182db0576 0x17c428184f90682 0x158c02e80990ba2) (w 0xe343fc85f90112 0x16642f4876b101a 0x19ec2f783b30bd6 0x17bc3b5880d071e)))))) (q (q (q (q (q (w 0x1c4633d85990bd2 0x1dda1f3c10307cd 0x17da3bbc5030f5a 0xf4c21385f3086e) (w 0x13fc27c84d90bea 0x13140eb81be8fcb 0x11ec23e84610bf6 0x1f428385030fca)) (q (w 0x6a410b44618cf6 0x10443b782048fcb 0x11f440385fb098a 0x13142fd480d88f6) (w 0x118440684629033 0x17e42e8850309fe 0x1af41c8830b062a 0x1fb41ca82750772))) (q (q (w 0x2642f88711072e 0x118633d80890bd2 0xe3c01e881b0eed 0xee435e85f9100e) (w 0x8f407982048eef 0x6bc24a82190992 0xf41ea847908e6 0xa042f987770ff2)) (q (w 0x22423083430532 0x9d43f680990ed6 0xe6c1ca8399072e 0x19ec2cc85f10bd2) (w 0xc541c544618e22 0xb6a406c4610eef 0xb341a1481b8556 0x16642f4876a859b)))) (q (q (q (w 0x208e230838a9043 0x140c27f880708c5 0x20960928204900f 0x17ec27484c9091a) (w 0x11342258401084a 0x201c2fe816909f2 0xb7413f844302ce 0x17d42f983d30bee)) (q (w 0x9fc14f82ff07fa 0xf5c04c8089079e 0xab401e803b04ea 0x17c42f4838d055e) (w 0x17e423087110b32 0xcf41a0830b101a 0x1dac411830d0cf6 0x118633d85990bd2))) (q (q (w 0x203a388c4010891 0x6a4102476b8206 0x13140958414900f 0x13e4226480d8982) (w 0x70c09887ac901f 0x32c0818677029e 0x110421c85f30bee 0x141c28186df087a)) (q (w 0x1e042e886db00fa 0x19ec1da85eb055e 0x11842f685e90b32 0x13fc27c84de8f03) (w 0x209e35e838c9047 0x1d62414c7810719 0x86c10b81cf026e 0x4c063809d033e))))) (q (q (q (q (w 0xc7438782db004e 0x134c13f859900e2 0xe6c33d83b1104e 0x20a41ca86e30bd2) (w 0x17b41da85eb0db6 0x1e041c7878108c2 0x1186213844684ff 0x45a2ccc2ef0dc1)) (q (w 0x1b6e0e8867b823e 0x157400946e183aa 0x10fc1ea455d8aca 0xf9e20083e68dc7) (w 0x1d6627281b90929 0x4a1f3c50307cd 0xbfc13a40ed81da 0x13041f088148f03))) (q (q (w 0x20a60cf81d4904f 0x1524415c16f02a5 0x18a41da8618905b 0x16741da86c2905f) (w 0x20ce0cf821a9063 0x112a41ac2270431 0xca4274483785c6 0x18041da85fe9073)) (q (w 0x18741da862c9077 0x15241da8546907b 0x16ec1da85bc907f 0x18bc1da861e9083) (w 0x211624084e89087 0x10e441f816b1081 0x16ea423c27f0fce 0x1f9c21c854702d6)))) (q (q (q (w 0x140c28381c29093 0x1044260484b8206 0x13940dc823c909b 0xf561ed83d4909f) (w 0x214630e83b30c79 0x214e2dd83b30b7d 0xe3c3fc80710139 0x143c28e85fc90ab)) (q (w 0xa2e14b828a90af 0x11ca42cc315068d 0xc441c5885b865a 0x217e26885c690bb) (w 0x218628084f50491 0x1302431c39909d9 0x1312432c41106ce 0x6fa433c4c10256))) (q (q (w 0x21a62d985cd0f2e 0x1d823e4c7c9071d 0x67c23c4761893a 0x21b624b850890d7) (w 0x1d4a437c363068d 0x11bc24847538a22 0x145c1244871835e 0x10d615f843490e7)) (q (w 0xb1a43ac51b0a11 0x109c210487785be 0xa6c0194421899e 0x9d200ec129003a) (w 0x20421b7c37506de 0xbe43c0481186da 0x6bc0dc82148f03 0x10041ac84b690f3)))))))) (q (q (q (q (q (q (q (w 0x21f6142834a90f7 0x12da43fc6770499 0x1a542e2488183c6 0x22160cf84749107) (w 0xb1a443c07f0671 0x87410c488985c2 0x22361ac83be9117 0xefa447c2e10785)) (q (w 0x87426d48918722 0x225613c83389127 0x74a44bc393077d 0x226e084889983e6) (w 0x157a44ec6890b91 0x17405c489f811a 0x228e22d84c09143 0x272018c031025d))) (q (q (w 0x22742e248a5818e 0x229e05280b8913b 0x22a61a18027068d 0x95a455c74110e5) (w 0xa341a148ad830a 0x11ec26c48af9152 0x22ce16f844a9163 0x142245ac34d0775)) (q (w 0xffc22348b7894a 0x22ee1b1880c9173 0x16d245ec363079d 0x9408b48bf819a) (w 0xe1a460c1cf03a2 0x2032461c2bf0572 0x9e419a48c5864a 0xf3a464c5bb118f)))) (q (q (q (w 0x2312465c2bf057a 0x157a462c2751022 0x4940e940db81b6 0x233e0f681ce919b) (w 0x742468c2df0775 0x100c26048d380e2 0x235e19284c091ab 0x1e5c0f080dd0abd)) (q (w 0xb7c45a48d98b66 0x16fc3678844916b 0x170c28685190b9e 0x48c20a48db8b72) (w 0xe0a46fc4c911bb 0x23861a1834b011a 0x1252294c52904c5 0x238e2398479035e))) (q (q (w 0x12c2472c1e30491 0x239e20084990a26 0x22ba474c8b70b79 0x9e41f248eb86c6) (w 0x23b60cf868a87cb 0x227a477c0990d15 0x1e5e2da879703c6 0x95a44fc3910781)) (q (w 0xaa416248f1843a 0x8a410b48f3870e 0x23de36784e891eb 0x21ca47cc2850685) (w 0x22742e648fb83c6 0x23fe13b82c891fb 0x1732480c1db0499 0x131246dc8db0a26))))) (q (q (q (q (w 0x484357490383e2 0x1ae03580788d5f 0x45203cc0e907a9 0x38c08d411581c6) (w 0xf561f084908237 0xf5a248c3e10925 0x96c14843d781d2 0x69607381a48523)) (q (w 0xc7209dc0e50275 0x38c08c431d84be 0xa3612d828c8233 0x1ab2247c3e1091d) (w 0xf8424a449387c2 0x10ce1ef8432892b 0x104a158c25d0561 0xf7420a441387ba))) (q (q (w 0x10661ee8418882b 0x1f9a20bc3dd082d 0x1743ed46ad848e 0x1f1612f87c48fb7) (w 0x1b8a3dcc3e10f71 0x96c14546e381d2 0x1f9e1f088708517 0x9ea3acc32d0eb1)) (q (w 0xf6423f425984b2 0xf6628a876084f7 0x226a23fc2471091 0x146434e408b8116) (w 0x1df63be86328ec3 0x1fc2344c5170d11 0x1c6c3fa47f183c6 0x21261d883388feb)))) (q (q (q (w 0xf0a438c51d077d 0x1464223489b8766 0x1cb63a6872c920b 0x1dd239fc5110e7d) (w 0x145443d4775801e 0x221e1a8888690f7 0x1f2a483c4a90a11 0x148407547cb8a32)) (q (w 0x916292824481d7 0xeda131c52704c5 0x14d425543b78a5e 0x91629b82448957) (w 0x98a290c5310a55 0x14b429442638a62 0x38e07180128a4b 0x4a078c0f10025))) (q (q (w 0x39400940e981d2 0x39e073801281cb 0x4a077c0ef0025 0x16b400945278b4e) (w 0x14ae2d580128a53 0x4a296c57b0025 0x16a4009452f8b5e 0x4e29e80128a63)) (q (w 0x3fa002c00501fd 0x3c07f400b8016 0x3fe2cd80fe801f 0x1e229ac6050b49) (w 0xf6c1eb453784c2 0x14f61ed86e287af 0x1d622bdc3250fcd 0x984074459b87c2)))))) (q (q (q (q (q (w 0x3fe30280fe81d3 0x14a2293c6070a4d 0x182c29545298c1e 0x14b62c1852c8a57) (w 0x14c2297c6110a5d 0x151400945318c12 0x151624e86968027 0x1dd22c1c3b310ed)) (q (w 0x126443d45a580c6 0x16a625488868b4f 0x157a2d5c68b117d 0x142c44e8353018e) (w 0x16ae0cf85aa8b5b 0xe2a2d7c2cf079d 0x170c13a8311072a 0x6c08b46978b72))) (q (q (w 0x1b8e011828c8037 0x39a3acc02103a9 0x110a3bac00b000a 0x95a3f3c2f905d2) (w 0x1c437048778976 0x4fc09d487b8006 0x227600487de910f 0x157a3f3c7e7079d)) (q (w 0x33406385b511f6 0x173447184ef043a 0x133c45b49098b86 0x22f42e785bd1082) (w 0xae415a89090902 0x11e41c385ab0556 0x17142dc807908e6 0x16ae1cb826f0b8e)))) (q (q (q (w 0xdfa45bc2ad0719 0x24361e7890b818e 0x23223f3c3970fcd 0xcda464c4a505d2) (w 0x67c2d9890f80fe 0xaac3ed82da9223 0xcd413b82790b76 0x23264648913894a)) (q (w 0xd3446486d31081 0xc5418d85bd0fce 0xe5c2e285ab0616 0xc5448445ab8d2e) (w 0x10ac1e780dd06fe 0x173c2da85c905f2 0x173428585170a26 0xe5c13785b900f2))) (q (q (w 0x1f9e2d584fb0d2e 0xaf417c88db0b91 0xc2c18d89129193 0x22f41a685bd0f92) (w 0x13e43f388c9079e 0x1a5c1cb85c50b56 0x85c15688868b57 0x23b43f3c38d0436)) (q (w 0x216e191885a9193 0x236e23a832508f1 0x1722476c6a10a11 0x16ea210c5c70842) (w 0x52c2194909887a 0x92a48ac4ed1227 0x172248bc6770e82 0x19dc3464919886e))))) (q (q (q (q (w 0x4ea48ec55f1237 0x87c125491f8072 0x16d4491c6771243 0x1422492c0cd0196) (w 0x142ca4927893a 0x742494c00b001e 0x24b60d0892b811e 0x22fa497c2a9058d)) (q (w 0x13ba464c3971192 0xad41c649318456 0x24d634b83971267 0x242a49bc4cf0a11) (w 0x24d41cb83cf04de 0x10dc210490b8d2e 0x170c2e788e307a2 0x13bc10e88728843))) (q (q (w 0x78c15482b90842 0xd9418a855f070e 0xf3c06685b51216 0x23241cb826f0b56) (w 0x108649a85cd0d2e 0x15f2485c11d039d 0x24d60608925924a 0x1dce0cf87731065)) (q (w 0x10dc2e789350b91 0xc5415a8386926b 0xe3249cc397117a 0x24d4422893b8572) (w 0x16ac1cb88c90842 0xa241a544218d2e 0x232628d88be8d2f 0x10862d589190842)))) (q (q (q (w 0x171a2d5c3d308c5 0x7fc49449358ec6 0x1bf249ec5c303f2 0x111a37ec5b90b86) (w 0x23c2ca493f884a 0xc942764941812a 0x34448e85b49287 0x24fc27440d181ae)) (q (w 0x251623d8462923b 0xe1c169c2d30685 0x10f42d64947861a 0x244c27445ad88fa) (w 0xc942d685cf10c6 0xc244a385bd0716 0x10842e580cb079e 0x1bf42dc85c304ea))) (q (q (w 0x239e23e88e68b5b 0xe2a489c43d0b89 0x9d42d689478642 0x173437e85b90b86) (w 0x252618688ae8b5b 0x23cc4a5c30b0669 0x25242de835304f2 0x16ec06382dd0abe)) (q (w 0x125c2dc87d9079e 0x10dc2e284210b96 0x170c13a85ad128e 0x16b62e686fd0b72) (w 0x171c479c4d10a11 0x25362e584971293 0xe2a4a7c1d70499 0x78c3f04951861a))))))) (q (q (q (q (q (q (w 0x16d429f85c912a7 0x33406587d90abe 0xe2c1868841018e 0x255e21384da92ab) (w 0x9d42d6894712a9 0x173437e85b90b86 0x255623e85ce8b5b 0x235a3cbc7970ea5)) (q (w 0x25661c588d788aa 0x256e1b683cf0612 0x10f416788c5070d 0x32c1e7895b0fb2) (w 0x9d42d6836d0dfa 0x14222d6c5b90b86 0x23162e286fd893e 0x122c48ac91509d1))) (q (q (w 0x257624584e892b7 0x1f8243fc87f0b69 0x1cc43d495f83b6 0x25860dc83d490f7) (w 0xd2a068c0d501a1 0x258427740d58046 0x170c494496189d2 0x258e17083bc9253)) (q (w 0x9624b2c8d10b91 0x2241a34015802a 0xeac1d6827484b3 0x258419388388757) (w 0x20e60448348875b 0x5616380150589 0x121e243830f08e5 0x11d24b3c08d0691)))) (q (q (q (w 0xae415849698912 0xf0a4b6c03b12d7 0x26c34b496f8ea2 0x125c3bb85ca8d2f) (w 0x23b41c885cd0a12 0x126421b85c492e3 0x1734284897112ca 0x1d8e23e876292e3)) (q (w 0x16cc2e5808d10b1 0x157c284849d092e 0x25c41a6875106b2 0x1ac05649718b9a) (w 0xe34023892e80d7 0x217c2e5492f8172 0xb7c1e1497392e2 0x86c119813a92eb))) (q (q (w 0x25e609d821a92ef 0x13a4277846f12ed 0x173c1c682b10572 0x21a24bdc5c7099e) (w 0x1f404e80c50322 0x21a627e80b90436 0x21a24bec22b0431 0xe3401e803b1066)) (q (w 0xb0c18d897b0002 0x21a64b9838b12e2 0x25ee276846f042d 0x9224bfc03d0561) (w 0x10dc4b2498183ae 0x21a63a888690722 0x173c4b2c4cf0b8d 0x2616448838a9307))))) (q (q (q (q (w 0x6e424a49878ea2 0x9e44a589869313 0x25c427e88690b8a 0xd22434c7510b7a) (w 0x6ac0d249878512 0x263610d82191317 0x263e434877712e5 0x26463fc803d0431)) (q (w 0x11e423986a909ca 0xc54141828100f2 0xd0c1a688909327 0x16e44c186ef1326) (w 0x263c4b983150b86 0x2272434c86912e2 0x25c618e889d80e6 0x239248bc9170b69))) (q (q (w 0x16d448b80db0e82 0x259447640d181a2 0xbe42d640db8b9e 0x21b2476c3cf05fe) (w 0x17342e785cb099a 0x23b406885c8922f 0x245c21083610b9a 0x34643485bf01b6)) (q (w 0xe6c1a387970af9 0x16d42e785cd062a 0x36c48b842106c2 0x33443485bf01a2) (w 0x1732068c8690b7e 0xac41c640db929a 0xe2c18e80090f2f 0x25360cf81ce922f)))) (q (q (q (w 0x24a225bc1d7096d 0xc2c48849738466 0xe344bf821a9223 0x1a842af838b1222) (w 0xd341b083750b7a 0x108413482c311da 0x1a8643485bf01b6 0x874488c19f042d)) (q (w 0x19dc126824b11b2 0xf3c18080cd0b6a 0x16fc06d84210b9a 0x236635085c910d2) (w 0x32c066891b0b69 0x172446c83750abe 0x36c21085cd0d42 0x93206dc8690b7e))) (q (q (w 0xe6406d43758d5a 0x34643485bf01a2 0x9d206dc3930781 0x261a1cfc3a3073e) (w 0xa6440a46a1812e 0x236616f83c090d3 0x95a48dc2830691 0x10ac274497f83e2)) (q (w 0x172421b88c49307 0x264497498f85be 0x128425185bd0b66 0x172c4c785cb0a12) (w 0xb7c48c492f8b7e 0x172c49788c5113e 0x11c47f489f8b7e 0x227a47fc0b90692)))))) (q (q (q (q (q (w 0x9d244fc5cb10be 0x261a497c36706ba 0xdc413a498f8136 0xcb440a437186f2) (w 0xc9c15d86789327 0x9ac20588148cf3 0x265e2028814932b 0x24a24ccc4910989)) (q (w 0x804264499b8362 0xd241fa81d2933b 0x4524cfc08d0992 0xff4012811f0392) (w 0x12e448e49a18692 0x2684264491d87fe 0x8bc27649a38502 0xa7c40a49a5891a))) (q (q (w 0x22e440a49a784d6 0x170c4d385ad04de 0x109c06883cf05ba 0x23b42e485cf0b8e) (w 0x1bf42e548b9913e 0xe5c2d689970b8a 0x34444f88b9072a 0x24cc1e748b98b86)) (q (w 0x265e44f88b90732 0x245c26489a11189 0x16b4135829f052a 0xe641e783d7132e) (w 0x172c16185b91172 0x172c42f889f01a2 0x16f4250894890bf 0x34444f885f06c6)))) (q (q (q (w 0x6740ea485f8b96 0x22e60f584c4913f 0x1322462c1b90921 0x2686203899783ea) (w 0x26a6135826f0b59 0x26ae15a82b71179 0x26b620a80f50921 0x80c2af807f0b65)) (q (w 0xb7c23049af83ea 0xd0a230c4030b92 0x121445c49b18532 0x26ce18d84789173) (w 0x241616f84271209 0x10be217818108b9 0x13aa4dac14b09d9 0x100c03c493f927e))) (q (q (w 0x12e448284730b92 0x24162e385b907fe 0x26de239843700f1 0x14fc0c3842f1251) (w 0xeec16e82e108ba 0x23442e489b7090a 0x24bc461834d120a 0xc542dc85c301a2)) (q (w 0xe8442248d190be 0x230c46885cf120b 0x170c2dc8315125e 0x2462468c85f01a2) (w 0x16f425285c5116a 0xf0a45ac5bf11a2 0x24642df82df069a 0x1ddc2de84a50b8a))))) (q (q (q (q (w 0x22d645a839110be 0x234618a88c3125d 0x100c2e482df1239 0xa6423088ae923b) (w 0x171c16185b907fe 0x13024dbc3430b9e 0x109c3bb83911162 0xaec13a48b18b9e)) (q (w 0x11e40e385b29373 0x10dc2e28079094e 0x26dc45885c90992 0x13f42dc8315068e) (w 0xd441e148b18b8e 0x11824dbc1f70abe 0x11862e280d107fe 0xb7c26489b701a1))) (q (q (w 0x129425485b308c2 0x34442f88b10b7a 0x171448c85c70b9e 0x217c45885bd094a) (w 0x26c4377446181a2 0x170c2dc8777062a 0x1bbc4da88449163 0x171445c84051252)) (q (w 0x16f425484a50b66 0x120426088671162 0x170c2dc88b508c2 0x11862df80d110be) (w 0x173c45ac9370b8d 0x241248cc4611173 0x16fa468c92f11a2 0x24de1a68905877e)))) (q (q (q (w 0x75c49e82490b69 0x8740a5891d0986 0x24dc1c8884509da 0x217c48c84810b7e) (w 0x252c239491d81a2 0x24742e2807904f2 0x246424088d10b7a 0x217c2e185b9069a)) (q (w 0x1e3a230c46101a2 0x8042da893f03ae 0x16f41dd83510abe 0x13142df82df1162) (w 0x118424084c107fe 0xeee068891910be 0x25ca458c42d09d5 0x10ac422491d8362))) (q (q (w 0x24de18886ef04ea 0x100c205807908e6 0x170c2dc83bb0b92 0x118448c84810982) (w 0x266a1ddc0d110be 0xe4442284ed0296 0x120443384c50776 0x34442f84611232)) (q (w 0xdcc33988e88777 0x108420285c50532 0x1186068885f0776 0x230248cc22704ad) (w 0x2594230493f833e 0x24d42e744618b9e 0xdcc23084c108f6 0xeec068885f0842))))))))) (q (q (q (q (q (q (q (q (w 0x21fa230c5cf12ca 0x129c28440d781ae 0xd1c23c81c70b66 0x217c2108373062a) (w 0x1e447480d10776 0x171c21b84cf0b8a 0x11842e4840b0992 0x217c21083730b72)) (q (w 0x11862e780d10776 0x35e1e7830101ad 0x21fe210837311d9 0x13240eb80d71249) (w 0x21fc2e483cf053e 0xdcc2e784610722 0x3441dd885f0842 0x11861cc83ce81af))) (q (q (w 0xdcc24084c1053e 0xeec068885f0842 0x2fc2be40d181ae 0x9ac245880c81af) (w 0x217e19282748777 0x21fe2068403022d 0x244a476c48b04e9 0x249606885bb093e)) (q (w 0x2422487c351121d 0x256c13a490981a2 0x1bbc4ae8274926b 0x256e17383c09297) (w 0x24962e589251291 0x13c24a4c1b9042d 0x11f437f495d8af6 0x8ec11b89288dff)))) (q (q (q (w 0x25ce115821492cb 0x9ea4cdc11703a5 0x201213dc5250a66 0xc7c13d42b7856e) (w 0x24c1a341a7834e 0x120c239427b8632 0x1362292c30f063f 0xa4c17284df034e)) (q (w 0x13f42e384270782 0x172422f85b70b82 0xa4e18d838e834f 0x16fc2e781a71169) (w 0x8620d3c905124a 0x6a449486bb123a 0x219c484807908ea 0x17340d38481098a))) (q (q (w 0x24141a689250b72 0x16cc142896680f3 0x22e424c849d0b8a 0x12b43a883590abe) (w 0x241406885bb069a 0x1dda0d3c0790b7e 0x170c2dc86730f7a 0x1e42568751034e)) (q (w 0x3442dd8905069a 0xd1a03cc9250b7e 0x10e42dd41a78632 0x86a03cc07901a2) (w 0xc441c542e58346 0x16de26686fc8a67 0x1bf61a582d50711 0x3442dd85b71225))))) (q (q (q (q (w 0xe2a2dbc5cf0b96 0xe443bb43138626 0x22e603c85b70f7b 0x24242e284a51169) (w 0x22d62e788b90b7a 0xa141a4807111f1 0x9bc21589609173 0x101c10184c891f3)) (q (w 0x11ec24088fc920b 0x244e137843291fb 0x1ef649287bd00f1 0x13b24b3c7610a7d) (w 0x120443384c5123a 0x10ca48ec34d0ea2 0x13a4276814b0daa 0x10e447e80d10b76))) (q (q (w 0x1ef4484891d11fb 0x3442dd88b5124a 0x1e603c83910b7e 0x14223dec35f1071) (w 0xe5c36948398d3e 0x22d640588108da7 0x10f41b988830b99 0x3442dd85c7099e)) (q (w 0x1e42db84210b9e 0xc5413e83429107 0x108444188e904fb 0x171c2e284cf0b6e) (w 0x16ec03c85cf087a 0x10f447e45b781a2 0xe641e7834d124a 0x1e44d485990b6e)))) (q (q (q (w 0x170c2dc80d10b76 0x34624684c480f3 0x9d44b282bf09d5 0x16e4150840d0972) (w 0x23b22dbc3270b86 0x259427784ed0856 0x170c2dc840b081a 0x13ac19682749107)) (q (w 0x103444189650576 0x170c2dc829f08b6 0x23b6271825691d3 0x115c4b2887709d5) (w 0x130a43bc40d089e 0x61449e8929091a 0x23b426148fd82fe 0x23b647e842d127a))) (q (q (w 0x242627486790981 0x13b426581ff12c9 0x23b422e491d91d2 0x220e44188ed91fa) (w 0x16d444185b711d9 0x172428a85cd0a3a 0x16de28785cf0a32 0x220e215894704e9)) (q (w 0x17142e3830b0b55 0x10dc2e5847b070e 0x252c42284e9056a 0x16dc14e86791106) (w 0x143c2e685c90b9e 0x170c2dc85150a32 0x16de03c84f709ea 0xc7247ec511117d)))))) (q (q (q (q (q (w 0x4ec1c5821b00e6 0x146c2e4845d028a 0x13a425c80cd0b6a 0xe3415c82ad09de) (w 0x20441b1836d0842 0xe642e185b906e6 0x16fc03c88fd0b9e 0x220c1d649258b6e)) (q (w 0xe642e185b90842 0x173428b88be8843 0x1e42db85bf124a 0x249649988109107) (w 0x173421085130b91 0xe64441829d124a 0x16dc2df88fd0b9e 0x108603c85c30b72))) (q (q (w 0x16de28684390b91 0x145c441c8bf0b7d 0x23b245fc5cd0a2a 0x17342e485cf10ee) (w 0x145428c850f0b6a 0x23f42e748778a3a 0x21dc2df83cf0732 0x220a476c42100f2)) (q (w 0x1e42e7850f0a22 0x23f60ff84c89107 0x1322492c4ef12ca 0x23a4492842d127a) (w 0xa543af8342924b 0xd441de49658b96 0x172c1e989650b7a 0x11ec24085c50b8e)))) (q (q (q (w 0x2674260855f086e 0x23a416e84f709ea 0x16d449286ef0722 0x170c44184210a3a) (w 0x14642e488ed0b72 0x17221dec5bf00f2 0x23261de80791192 0x6c449489af0675)) (q (w 0xe2c26582790616 0x16f4216845b0b8a 0x25444a588d510c6 0x1e0417c82ff0916) (w 0x220c1de83991192 0x1e427b85c30b72 0x22fc47685bb0842 0x122c48e43bd80f2))) (q (q (w 0xbac17886ef04ea 0x21dc2da85c90b9e 0x16e428e85190a1e 0x16dc2e742eb8b86) (w 0xbac2df83cf0732 0x143449a85ce85e3 0xbbc17a83950b92 0x16fc17882e90b32)) (q (w 0xbae2e185b905d6 0x1724178c3990fb1 0x142c28985bf0b9e 0xef417585cd0a2a) (w 0x13aa03cc0790842 0xb7c22642eb828e 0x10861948490877b 0x13ec37f445b8986))))) (q (q (q (q (w 0x21de4ad853e8b6f 0x21da441c4fb077d 0x172403c84fb0192 0xe4c06b48778b7e) (w 0x35e2df85cf10ee 0x21de012807101c5 0xd2245fc0970171 0x22441c648c9850e)) (q (w 0x23b609c821891d3 0xe3a48ec13102a1 0x249618b834b05aa 0x15824cec1e30bc9) (w 0x179437883590112 0xd643b049af8772 0xd441d883c29363 0x26ee0b8824a936f))) (q (q (w 0x92a3c3c4cf0f0d 0x6ac10d49bd82da 0x2c2cb49bf8432 0x15024e0c5db001e) (w 0x144e049c385c2 0xca419084729383 0x271e11a8218938b 0x13b24e4c0810171)) (q (w 0xc9c3fe49cb8356 0x273619389468ffb 0x2e4031805b0561 0x1f24158838e939f) (w 0x226a4e9c07113a3 0x66c10a49d585c2 0xdf4135838093af 0xe062ed89c086fb)))) (q (q (q (w 0x11d24e0c1a3042d 0xe024ecc19b090a 0x86a4edc227044a 0x15c4e1491d923a) (w 0xefa362c5b30d8a 0xb4415349c38a1e 0xe841c782b105aa 0xe2a4eec38b0dde)) (q (w 0x4040a949df8dde 0x264e4c984c093c3 0x26b640a89ad1019 0x13024f1c1af0349) (w 0x21dc1a44945928a 0xc9c1c549e58686 0x27a6106827e93cf 0x11324f5c50702a5))) (q (q (w 0x251432149ed8cfe 0x13fc281846893df 0xad418349f18616 0x27d64f3827493e7) (w 0x9224fbc0910171 0x141c27c89f983b6 0x27f60d5823c93f7 0x76c0df49ff828a)) (q (w 0x280e0e5821a9403 0x26e2502c06f01cd 0x26e61c7838d0646 0x27b21f5c3d307d5) (w 0x240413f49ed8992 0x282614b828c940f 0xc5c505c34b068e 0x17c05b87c3141b))))))) (q (q (q (q (q (q (w 0x11043d7843f00b6 0x132433f83e8941f 0x140c0808119023e 0xb8c12a89ec9423) (w 0x10fc27c80c90a96 0x110421d863f0c2e 0x59c0b48a0702d2 0xa641c7803d1422)) (q (w 0x9dc1468341067e 0x10fc3eb850709f2 0x2242b5843b0c7e 0x1f0c05c80990f36) (w 0x11043d78a0f13ee 0x140c3d6846893db 0x1f5c42883d309fe 0xc2c09c8441087e))) (q (q (w 0x1f0c33983430f32 0x11043d78a0f13ee 0x1de435a446993da 0xcf43e4892f0f3a) (w 0x2643cd8469069a 0x1f5c30186390172 0x283c21d863f087e 0x11e2234c4410f5e)) (q (w 0x6bc23c46b5862a 0x11a23d6c31508e6 0x11043d78a0f117e 0x27b602f88be88d3) (w 0x11a41d883b30c2a 0x284609c898c940f 0x185450789f70b3a 0x6ec23483b10766)))) (q (q (q (w 0x141c5004a13940e 0x1ffc3cf4a018a06 0x1f2414b89f4942b 0x24418b834b068e) (w 0x28663e482b0942f 0x94c058884f08e5 0x59c10c853d028a 0xe2c50c803b0272)) (q (w 0x1ed450983150ff2 0x11a41d883b30c2a 0x27d63e489f49427 0x185430c8a1701c5) (w 0x1ed423483b10766 0x1f2a503ca071426 0x14f442e47cb86b2 0x2c413f822b075e))) (q (q (w 0x8741c587c913f6 0x4e45088219062a 0x16c05c80890ace 0x18540dd8a070012) (w 0x1ed423483b10766 0x26450780b8940f 0xecc30a8a070f36 0x74a234c4690762)) (q (w 0x1e541244a078222 0x11a2507c50709f2 0x5bc4f544698882 0xc841a449eb8206) (w 0x702509c2870fee 0x69250bc5030a0e 0x286610c821b044a 0x286e2b480910ab9))))) (q (q (q (q (w 0x9d250ec103142d 0x32413f4a1f8502 0x5b406485ee9443 0x288e23485bf0cea) (w 0x190a512c21f0f0d 0xffc2244a278ed6 0xe3a515c4c91453 0x147c2148a2b067a)) (q (w 0x15ac15781df03b2 0x24404480970b46 0x13e40eb87790172 0x191451185a10c6e) (w 0x76619982c3076e 0x76405c807d142d 0x176423485bf0206 0x1d3432841d98d56))) (q (q (w 0x13241ff880e83bf 0x75c1e282e7069a 0xede17384f9143a 0x13e41db87ff0b8d) (w 0xcf44c943b785ce 0x111c1ff838f071a 0x171c15784270ff2 0xedc0b785c30b2a)) (q (w 0x24403e846909f2 0x28621dbc2e7012e 0x15541e984230262 0xabc2a887f9084e) (w 0x2402214c0c90026 0x10a413f844782da 0x147e27f850709f2 0x2f413f874113f5)))) (q (q (q (w 0xedc28f853f0192 0xede04b809108d2 0x87410b81911095 0x168628384f9137a) (w 0xb9c0b787ff0ae1 0x157c2d0827f0852 0x11a427f84f9076e 0x25c044809100fa)) (q (w 0x147c0b78900876f 0x9fc2ca850709f2 0xabc2ae852d017e 0xedc1c88393071a) (w 0x2440ec86ab08d2 0xede05c80970112 0xd04186876705b5 0x9fc05f8429871e))) (q (q (w 0x147e157838d088e 0x13e436585cf0af2 0x22404884690a0e 0x173231bc0b9012e) (w 0x13e429785770a3e 0x22404884690a0e 0x18dc1db80b9012e 0x10a6214838c8a3f)) (q (w 0xabc2ca876b0ab9 0x1f423480bf0852 0x2e404b80890122 0x1a6c2ca47678a3e) (w 0x172c3b185c68ef3 0x1fe41c683910b42 0x9fc3ca8779055e 0x18dc1db851f0ece)))))) (q (q (q (q (q (w 0x1f40488089012e 0x13fc28384f90172 0x78c35b43b788d2 0x269c4d6451f86b2) (w 0xcf41a0830d05b6 0x111428f85e5071e 0xabc3fc85db07c6 0x2fc214451f8bce)) (q (w 0x1584157851f04fe 0x24404480970b2e 0x2e435583b703b2 0xede4a285e283b3) (w 0xa7c1db89af0789 0xd041e982db05ba 0xe44377830b067a 0x1fe41c6838f0bc6))) (q (q (w 0x25c2cb82af0bbe 0x176c2ec80b90122 0x13fc28184f90ba6 0x1c2a1dbc1d90d56) (w 0x251228fc84b0322 0x147c13f45a187a6 0x147e28384f9088e 0xa7c4a283e70aed)) (q (w 0x15c42ba86ef07a6 0x13fc281851f0ada 0x130423d896487cf 0xbcc29f87cb0b9a) (w 0x171c37783d3053e 0xf9c2e1855f0b96 0x1f423484ff0a06 0x27ba1f3c3910112)))) (q (q (q (w 0x1bbc3b583d3053e 0x16fc2b586410c7a 0xd0416d83e70c72 0xe341c7830b067a) (w 0x13fc28182af0ff2 0x1f41db81d908d2 0x86a0ecc00d0112 0x1f541dbc0e5140a)) (q (w 0x766048809703b2 0xf9e28384f9088d 0x191a0ecc1d90171 0x644500451f887a) (w 0x2fc058827f042e 0x6940d784ea8c6f 0x4dc10b84330d6f 0x10a40708a190456))) (q (q (w 0xaec4dc82f30c6e 0xe341c7834105b6 0x17742b782af0ff2 0x25c21e85270c0e) (w 0x2e44fb807d0112 0x76428f84450d56 0xbce08183e883b3 0xf121f4c17f1231)) (q (w 0x26e414f85a10d02 0xcf41a082db05ba 0xe3c33383910616 0x197c15787f9071a) (w 0x18fc32586570a56 0x140c27c87d50872 0x25c21e808909fe 0x76605c81d90122))))) (q (q (q (q (w 0xf1630c83b30c71 0x10a615082990691 0x147e2b383b30ad5 0x14da2d0c77b037d) (w 0x216c339863787ee 0x9fc11583af064e 0x87405881a513f6 0xf410d82190356)) (q (w 0x1e6c1c7838b0f92 0x24404b87c30132 0x76405c80890a3e 0xff420285a08a3f) (w 0x1e6c03e85030a0e 0xf5c05c83410132 0xc341e28275062a 0x16860ec87b50a3e))) (q (q (w 0x10dc13484c50831 0x212c3eb83fd0b42 0x6a40d7811507ae 0x1ed40c881a501ea) (w 0x1e6c03e846910a6 0xcf404880970132 0x147c18a80b90682 0x1024005411583b2)) (q (w 0x1e7a204c6ef045e 0x4041fe84090dfe 0x13e43ce877b0382 0xf143da85030a0e) (w 0x812204c391043a 0x131443381b104a2 0x1d9e27288c48b43 0x1dec20487a50fad)))) (q (q (q (w 0x11a442985030a0e 0xf5c1c687670b42 0x86c10b803d026e 0x22403e87b5022a) (w 0x25c3e180990f36 0x2e41a0833d0122 0x147c18a8799061a 0xecc30f411583b2)) (q (w 0x8c50441d98c7e 0x27c4204c34b068e 0x1f5c1e98115016e 0xe444345038f32) (w 0x140c0c8821b042e 0xc54428811508d2 0x140e08a80b70812 0xecc2a3451f886e))) (q (q (w 0x1fc4439476b8a96 0xd1c14089f48ef3 0x1a1a3bdc71b0696 0xff23ccc2e705c6) (w 0x1bbc214828113c2 0x5bc1e280470a0e 0x12c3b5846910a6 0xf5c1c6851f03b2)) (q (w 0x1c6c01d87f90a06 0x214450a8115016e 0x11a4429816f09f2 0x24025876b0f32) (w 0x45428f81d90002 0x109c51483fc8f33 0x13e43cf885107ae 0x8c01083150e36)))))))) (q (q (q (q (q (q (q (w 0x1f0c028876b02de 0xf14281877b062e 0x76408a8799016e 0x76623488530a3e) (w 0x258428fc4b909d1 0x9d4377838d0572 0x1c6c1eb83fd0852 0x1dae4c380230042)) (q (w 0xc3418b87c303b2 0x140c3cc877b062a 0x76608a80b7078a 0xf1607380e50435) (w 0x17405b871b124a 0x45608a81d900c2 0x76608a84690db9 0xe32281c0710171))) (q (q (w 0x1c0c3be46dd874a 0x21c05185d7041a 0x45412380e1014a 0x175a3ccc06703b2) (w 0x85c098819f0f52 0x1e6413f822b12fa 0xe7418e843d0c56 0x1b741c7838d0a06)) (q (w 0x45405c81d90f5e 0x1e6e4f581d88f33 0x1e7604a808f0d85 0x1e6c3cfc43d0c55) (w 0x1e64157879d0bae 0x1e6608a80b90f5e 0x18d427c87ff0c59 0x5bc1d88799022a)))) (q (q (q (w 0x227a3ccc2e703b2 0x5bc28381530202 0x25dc10b479b816e 0x54c081879e8f4b) (w 0x175c0b783b10a0e 0x1e6403086d70f36 0x4541d887af03b2 0xc740cf891c8daf)) (q (w 0xabc1c7838d0646 0xf9c2eb808f0f3a 0x9fc2b4816d0172 0x152402c80c90186) (w 0x4543d785070dae 0x14da1f3c3b103b2 0x213c23a86d7887a 0xc740cf82170162))) (q (q (w 0xe3c09b838d0646 0x2e4047879d055e 0x1e6e425879e8f33 0x175c3e782170322) (w 0x1f428384f90f32 0x1e6a3ccc2470172 0xe323cdc0b900fa 0x1ea61c7831d0646)) (q (w 0x1e740cf87b5855e 0x644037879b0bae 0x1e6605c87990436 0x85c11587ff0c69) (w 0xe34191831d033e 0x23c3ce82af071e 0x4004809c8f37 0x45421e87ae8f87))))) (q (q (q (q (w 0x86c382813a8f97 0x212c50b819103ae 0x175c3e1879f0206 0x3242a482e70f36) (w 0x13e43cc827f018a 0x18b40ec87af08d2 0x11c05c807d0762 0x15221f3c11507ce)) (q (w 0x1e660b7816d1442 0xf9a3cdc79d0171 0x76408a83b10f32 0x1e661c8838c87cf) (w 0x74c0e780951409 0x168c03981d08f3f 0xabc3cf87ef10ee 0x180c3d7838d0716))) (q (q (w 0x2e23ebc11507ce 0x4c4023821b0396 0x1fbe080814f02a6 0xabc1c783230639) (w 0x73c3cf808f033e 0x180c3eb87ef03a6 0xf9c51181150f5e 0x2e23ebc50703b2)) (q (w 0x1ebc0ce81c70f56 0x14dc23a47ab822a 0x10f418e859b0fdf 0x2c1c6832303ea) (w 0x4ec04782af071e 0x4fc0a880470172 0x85c10d81b10262 0x11a428387d70f56)))) (q (q (q (w 0x288c31c81d90f5e 0x25e23d5c11507ce 0x81450080f30322 0x1f5e12881b104fe) (w 0x64442587cb0c75 0x15ac3e187d7042e 0x11a405c807d0146 0x1eac2ec811503b2)) (q (w 0xb5c1c747cb87ce 0x1f5e10b82d780e6 0x1b643d780610d0e 0x27a23f8c3e7022a) (w 0x1642a587f104a2 0x7643d781d70f96 0x1a1a3e5c3e7022a 0x1b643d7806105ae))) (q (q (w 0x11c48e83e7022a 0xf9c51181d90a0e 0xc7442787ee85af 0xc8c05d80c5087a) (w 0xabc1c787c3071a 0x86c09f813b0012 0x52402246d98172 0xe3405d80c30582)) (q (w 0x11615787c3007e 0x109c208837b1455 0x1914513885d025e 0x94c31d8537000a) (w 0x9fc21e88350456 0x9400c856b13f6 0x6940228a05010a 0x1b6403782110356)))))) (q (q (q (q (q (w 0x1ebc23484f9043a 0x1eac2ec8a2303b2 0x18e4301863d0f96 0xb5c05c807d07ce) (w 0x10f431d4045822a 0x11410b81911096 0x176416b80b900fa 0x4543d783e70f56)) (q (w 0xec431f404583b2 0x11602281150c5e 0x3820ecc1030c75 0x87c43942d7873e) (w 0x45421c87ae87cf 0xc444ef4045808a 0x250c4ef411584ea 0x11a63ea826b073a))) (q (q (w 0x13ba3c5c07f0f15 0xa6414744318862 0x1ebe14b828e8f57 0x1f2e0ed85070ea5) (w 0x1fbe28384f90d19 0x22123f8c94f0991 0xb8c347480f8902 0x9e4164468f8a36)) (q (w 0x214616f85469097 0x1742429c2e30899 0x176238ec68b0e3a 0x14644ba41d983b2) (w 0x243e254890e910f 0x19aa48ec1250985 0xc5423949438a36 0x15540bd85f8928b)))) (q (q (q (w 0x2c002852882f7 0x5cc00249658c9e 0x5cc3ba497782ee 0x10fc08c497982ee) (w 0x13ec1e0411982ce 0x4f410c49af8a0e 0x27a617187fe93c3 0x13bc275832d07a9)) (q (w 0x141427d84b293d7 0x27be00786cc8967 0x200e28284fb1005 0x17c4002800b13dd) (w 0x27a627d89e893df 0x124e23a88db0925 0x20a24f8c05f0d99 0x1da40ea49fb810e))) (q (q (w 0x11f404385050a02 0x17cc4fd85f907a6 0xe4c2db49fb8bf6 0x10ec35981168b6f) (w 0x17e423e88030bee 0x21c4fd81c50926 0x17cc26981d703e6 0x1ace06285fb0a6e)) (q (w 0x134c35982070ea9 0x2e2103c0c50362 0x1d5602f86b3810a 0x31c17180db0bdd) (w 0x1c7c21d85430bee 0x16043aa811900ae 0x27bc09f81450462 0x81c0fb82030e3a))))) (q (q (q (q (w 0x31428384fb0362 0x272435980e4840f 0x17a410c813902c6 0x1ace062871d040e) (w 0x752401c05b13e1 0x119c2fc49f1810e 0xc2c28285011052 0xd341a785ed04b2)) (q (w 0x141427d84b5010e 0x11f441485f888cf 0x17ba233c08708ce 0x27c40c88467018e) (w 0x75c35981f70bf6 0x18c08b4467818a 0x21c05c49f18042 0x45c0af821293f7))) (q (q (w 0x1acc0e289fb0042 0x81e233811f040e 0x119e10d813f042d 0xf02359c073071d) (w 0x10f42f549fb85c2 0x150c2f7839313f6 0x2ec06180c70b02 0x81c062850709f6)) (q (w 0x17cc13c85ec840f 0x31410385f49403 0x28260d88214840f 0x1a9a50ac1430431) (w 0x8cc10c46a785c2 0x1f2403182b0942f 0x58c38e4a1d871e 0xf52510c19d1392)))) (q (q (q (w 0x1aec0a187d38fa6 0x6940fb81f313de 0x17f410c82171442 0x10ca510c0c5040e) (w 0x13ac09d82bf0876 0x2882511c6bb09da 0x2ac4ee47e58fca 0x59c0d2805b00e6)) (q (w 0x4ac2f485f10436 0x47c0f9871d0252 0x17f411989ef024a 0x3143f281b1040e) (w 0x2e404286cc9443 0x289e0b181391392 0x27bc0f9871d1442 0x17f43f281b10466))) (q (q (w 0x2e2103c0c5040e 0x1c7404387730072 0x200c38b47e5944e 0x1f9417288330e3a) (w 0x13a2103c207018a 0x119c4944717936a 0x7cc0f482070482 0x27220f4c89f038a)) (q (w 0x7140f4821b02be 0x17c05c41e9913e 0x1b0c35385a288cf 0x14bc0098715018e) (w 0x16c02b87db0b3a 0x141c27d80b900be 0x7a40fb82070482 0x141c27d896e8d4f))))))) (q (q (q (q (q (q (w 0x16fc170850711fe 0x14fc3ed85bb018e 0x7a40fb80ab0186 0x2e435382070482) (w 0x1a9e0b1821a83d3 0xaa41c787e580e6 0x1b1c0238507058e 0x2e402f871f0d8a)) (q (w 0x7a43458241018a 0x1762345c207047e 0x8fc0f4868b018e 0x28220f4c0a3040e) (w 0x47c0b342078352 0x1f4c247468b824a 0xb84173861e891f 0x3841b1820e8d8b))) (q (q (w 0x1d8442883c28fa7 0x1d82428c50709f6 0x444032496f8a0e 0x21f44f849b58812) (w 0x27c629e847490fb 0x223a504c429082d 0x1722510c50709f6 0x157c2e285bf0b4e)) (q (w 0x11045054a278b9a 0xd345104a2d887e 0x6c44314a2f868e 0x28ce34581189463) (w 0x17c02b805b0025 0x8fc06486cc946b 0x81251bc5970026 0x46412a8207840e)))) (q (q (q (w 0x28dc09c82558d16 0x28d40f480970132 0x26d251aca350172 0xc0ce81d5062e) (w 0x6cc1a34a378012 0x28e603989d08367 0x8fc2a18251042e 0x18c02b8a370a82)) (q (w 0x28d400480910172 0xc5c50e89f6946b 0x1f544f680e513ef 0xb844d74a378272) (w 0x17d411f85de935f 0x28f604c87149477 0x1251fc10f03a9 0x1b1a520c1f903fe))) (q (q (w 0x53402f8803047e 0x16c35582548d8f 0x1a2c10342558002 0x81e0f48a370d8e) (w 0x81c04c89ed0e29 0x81e0f48a3704aa 0x81c521c2510431 0x28dc5214207946e)) (q (w 0x1c7c51787209487 0xc4da889e945f 0x8241b18a2e948b 0x28d40338347148a) (w 0x2e40318a3704aa 0x7a452182070122 0x28be039821a84ab 0x81e51b820704aa))))) (q (q (q (q (w 0x9564f782411251 0x81c38e81c50435 0xe344b687c0946b 0x3dc11e8399087a) (w 0x209a4b6c20f01e6 0x9541a4823307e2 0x20a44b681f506c6 0x1c740f481d50352)) (q (w 0xb6414c86e292db 0x9541a48233104e 0x6a441481f506c6 0x1fb2371c71d03aa) (w 0x1f044048a438572 0x3dc11e8399071a 0x25b4371820f01e6 0x6a4414871b0182))) (q (q (w 0x1b8e38e81e903aa 0x26402580510e29 0x17bc447870e92db 0x291628384fb0a86) (w 0x14fc2dd888f0b7d 0xd241a68a450482 0xec38a80610046 0x1b8c07080b1071a)) (q (w 0x25b428384fb061a 0x7a404c889f0172 0xe3a371c2070e3a 0xd2c01187150076) (w 0x26444f80b90dc6 0x864371c2070e3a 0x8c38a488f946a 0xd2c3558a358072)))) (q (q (q (w 0x2f44da4a458132 0x6cc05c811f10fa 0xc004819d113e 0xc5c0d9c099148a) (w 0x7a4103871d111e 0x5041cf80b490fb 0x9543e9836701f6 0x4ea1cfc1e9041e)) (q (w 0x6a403b839f01e6 0x8419081d50dc6 0x25b451a87150692 0x26438d80b90072) (w 0x81c38e888f0366 0x24f21cfc87d03d2 0x7e40f883810486 0x8c05c46e383fe))) (q (q (w 0x223e0d2821690fb 0x7e40f88317062a 0xac249ec39f04a2 0x86401e892f05a6) (w 0x3ec3ea838f0f92 0x281403280b885a7 0x21f604b887c936b 0x1b8c128893d05a5)) (q (w 0x110a169c207073e 0x1dbc44746e387fa 0x39249ec315111f 0x1f541c78219007a) (w 0xe4355893c946b 0x1f5410c8a3501ca 0x16fc12185d8927b 0xe7c128893c946b)))))) (q (q (w 0x674105813a927b 0x240f48219042e 0x22361c9888c948b 0x15842bf85e50bce) (w 0x7a428384fb0486 0x81c522893c948f 0x24f61cf825105a6 0x15f42e7888d0b99)) (w 0x7a428384fb0abe 0xe7c05f82d3040e 0x124c0898536911b 0x522c19f1052))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(10,807167736690843351689300885576),(13,1035923583082487945),(14,109413823348873),(24,4706014259679983407852216439144582),(34,1835103),(53,534854176828931903333271257224),(60,95663820357678),(69,100616656593031),(89,121508719665298),(104,1139547609419415733),(106,968389378673074311),(107,76171182081789449672048686),(109,4722929486155689361437),(113,873790146729820294),(114,873792345753075846),(115,873796743799586950),(116,124804368777350),(117,14315123789751604543522),(118,873791246241448070),(119,873793445264703622),(120,873797843311214726),(127,107214464712872),(138,9335147001364501561538),(139,1035923583082487942),(140,55012618834602977764950150),(141,1035927981531652230),(157,95669055742090),(189,8929021365024385925136),(210,1089971177462849682),(211,1094493471136465043),(214,1117019166458519654),(217,7933045809333962891416),(236,8486511180284925698087),(239,15369437304),(244,12416393279),(259,118209916559423),(260,1116998273120780440),(261,1116994424628682904),(262,427877702486581265),(290,1751935443647512622),(298,7084360467906450227263),(300,118761685926041),(305,14794739153262386675778),(317,1094493471136735379),(318,1094493471136932041),(319,12885680192),(325,977398780709625990),(326,1035941177416278150),(327,1035945575462789254),(328,1035945575865442438),(329,16309108883),(344,113263389532298),(347,8412710712439840768194),(358,7969961829225159319755),(361,136903627579455),(363,564568365914393531758394146960),(370,16308846739),(373,1139544858761240749),(374,8412670175645416308881),(376,1139543211977146575),(377,4353900032386247614511),(393,14765695123),(398,1089988771796639890),(399,1121529913046376658),(407,120960373612683),(431,8412692696941886718105),(439,8412728726838417309849),(440,9187505488733100589209),(442,72541969292404120854446136),(446,1117015867454570648),(448,819754099772031030),(463,118210386403391),(469,9335079443521531822237),(470,9335169527061367455961),(475,873781350636798086),(477,76473745650164372365574357),(478,4722875446808652931120),(482,106662426919046),(490,1117027414004367540),(491,16242204866),(492,544999333096251417),(498,4353900032388126924879),(499,4612230989720588845085),(500,132504104665261),(501,4353949574183386660902),(516,8486470663288824971407),(521,1117024664621465800),(522,1080992019110232232),(523,1117020816129196200),(524,1117024664621220008),(528,1135041812513890484),(532,128107534688406),(535,8892375593004521857169),(536,1139531665762648237),(537,131957301805228),(538,1135037413527888044),(547,38689795484596856280178713),(557,76171514204269013099806900),(560,139103322177744),(563,11745280135),(564,139103523479740),(575,783705505234690097),(579,1139544311555875029),(583,9150688575525389566132),(584,1135041812513849524),(585,9298276039463032791218),(586,1135043461982617780),(597,120897009716031642428686390),(601,544999333566079032),(603,6825871834553210699864),(641,14161174670),(655,9335174027362258616537),(656,3285319),(657,14765154446),(658,1121529913046393045),(659,1035908187906162790),(660,1089951383434608754),(661,1080944184179867760),(662,702641815480746012),(663,1116972981198831736),(664,80273610948714),(665,16309256405),(666,125903880405126),(667,1884387),(670,15235301551),(674,544971292731129894),(686,684627416971264024),(701,136355885244595),(705,508960089509019662),(714,783706608773414958),(715,819735405792378934),(716,8412728724089973891266),(717,136355885326525),(718,927821796849270862),(719,963869287847886934),(720,9187577545776375971992),(721,1008886590141939808),(722,113811735601295),(723,4464621029226963206169),(724,3579091736498079719449),(725,36876591452328371157786706),(726,1013422079767593006),(727,1013430876934627531),(728,1135006073687965820),(731,37783396492990287110963229),(795,1859783),(825,133605160050886),(826,8264925050529462878257),(827,864786795631353905),(828,1026942225639678146),(829,1035929630799093894),(830,4722659250934043238417),(831,9150621011627119288416),(832,9150666047626010296409),(833,4722875425365827190801),(834,9150593986187708997784),(835,8264798949191549976654),(836,4464634545523806371905),(837,833262149740863630),(838,4722911454162846089241),(839,508963937799643153),(840,8855473062466563088465),(841,9150449786876590481433),(842,4722915988551550877758),(843,1040449725516931207),(844,3800308532600855978026),(845,4722875425365827190831),(846,4722875442960160981009),(847,136354878636151),(848,127008090284167),(849,136353804632183),(850,136354878374007),(851,11946811535),(852,1094481374092542086),(853,14429905038),(854,1080959577744744497),(855,109962371203209),(856,118211527385238),(857,13557457043),(858,133605831139506),(859,76473487377709849090875538),(860,1040450275608158358),(861,139104596893867),(862,995401079087431744),(863,1121523864993988761),(864,103914385932352),(865,963850593868234838),(866,1080977166776803345),(867,7084369475653715746879),(868,1135030260057505857),(869,1134987379708313724),(870,864771402066083904),(871,9335079445721964413122),(872,914336286801248320),(873,15101190349),(874,16980238541),(875,1859791),(876,64685169152709573679104142),(877,69519986937908557633470598),(878,16980197533),(879,105558351282222),(880,8486326530506415587462),(881,72544109484054730486694054),(882,1802435),(883,16980418780),(884,963875885588340800),(885,9150548936445525671993),(886,1135007169977966679),(887,1139536064882999490),(888,9150593984536427307062),(889,9187573042176412975271),(890,9150593972441799458873),(891,13892968598),(892,1117015867252465760),(893,7896075762191498395694),(894,8117535781814701047951),(895,4722929499351238279228),(896,16980418748),(897,1139547611231617208),(898,106115221569709),(899,133606032556210),(900,16309330098),(901,16980123826),(902,118761685434515),(903,864771402401169472),(904,4722911480554212614192),(905,78624410157102),(906,7932924192900087103622),(907,139104597278893),(908,11745280139),(909,14430003350),(910,105565331505215),(911,864791193610469439),(912,1008911881861857343),(913,1116998272918937664),(914,1117015865104982112),(915,1089988770453708864),(916,1139547611231699122),(917,136352327803005),(918,76473745654665222408388792),(919,1117010363989803073),(920,1139547611231748312),(921,136352327802993),(922,9187528005075795230806),(923,136354475286653),(924,136355549806721),(925,136354475802753),(926,1117015865105063990),(927,4612217506411644985406),(928,9297942725251046023214),(929,1134992875118403645),(930,1008869545362612320),(931,16309330130),(932,133055269232743),(933,106115154485418),(934,16711983288),(935,101167351931027),(936,9150548926544216793134),(937,562985691710423069),(938,11745304711),(939,37783396483988588099002448),(940,824256598411174023),(941,12617965715),(942,7084382987553988771984),(943,7785075503138941591650),(944,508960090515767313),(945,316950433490470860305430569052),(946,8412683687543608770754),(947,1103514964445528253),(948,6604483882421530288226),(949,5132048862526765507744630331007111),(950,138554371571884),(951,1515701),(952,52231164854320),(953,133602945122442),(954,68915929865480813025755282),(955,16309256407),(956,475419151041668226078080466969),(957,1040456872678277270),(958,1117010361103884343),(959,1116998267818156087),(960,8892357587952331268290),(961,106115221528747),(962,38690238463192243689455676),(963,4722929494952654897212),(964,12953460906),(965,36574359866791184122036249),(966,427877702419480601),(967,851250702679785528),(968,801711106778710072),(969,9298167940976341516444),(970,1116976274834137143),(971,120960105152650),(972,1654877),(973,963870935101816918),(974,963870935705796694),(975,873799495061913738),(976,14094262411),(977,13624557707),(978,139100167717002),(979,38690238463189493702164509),(980,133055269912722),(981,1049465171377447046),(982,133605831139509),(983,1035947225669755014),(984,35667111987164711735410735),(985,1067423488014942256),(986,1089988771460563083),(987,14430060691),(988,1117027414004408500),(989,3800308532600855977998),(990,8412683683694915371161),(991,139104060407989),(992,76473708765686722736128212),(993,963870386017198219),(994,1103514963975757970),(995,869298094457880745),(996,1720525),(997,4612113896129807228953),(998,6604465837232668205094),(999,851250702679785520),(1000,8265073695708331311247),(1001,4401815256244570643064535446126736),(1002,195),(1003,113812071145615),(1004,1085491220020134095),(1005,113809252540462),(1006,15101206730),(1007,11946803338),(1008,508958989057720337),(1009,139104597278913),(1010,116010221985935),(1011,120960037830830),(1012,1080943079768596527),(1013,626464157735033522699033706552),(1014,8412728726839155589314),(1015,544987786076618777),(1016,75264192533108759976198192),(1017,68917073730266362789060802),(1018,68917073721256414755258518),(1019,968389382498336903),(1020,16309215434),(1021,1013428127551529110),(1022,8412728729038313029826),(1023,4722929494952654798896),(1024,123709488251030),(1025,864787345521631296),(1026,8412710712439907877058),(1027,7084382990303103352984),(1028,4624946529149149318418606776139926),(1029,15101173962),(1030,75264635363109006095352008),(1031,1139547611231699127),(1032,9187505493132019597506),(1033,13893197974),(1034,76171514204269013838266580),(1035,9150449853405299318936),(1036,9002983991055238496320),(1037,936862535705477262),(1038,475405851677038353932152881216),(1039,1026944424931295426),(1040,968379483135492160),(1041,563009333425307708),(1042,7084382990303170535576),(1043,9298280542513307254996),(1044,133602945056918),(1045,4169243409676329164814),(1046,529881862313000388621442007054),(1047,125908444364895),(1048,7896134285344537362527),(1049,16308953258),(1050,12953428138),(1051,4722875449006467973137),(1052,74961887282221612415041598),(1053,117661570195551),(1054,117661569466463),(1055,963883579619401744),(1056,963883581632667694),(1057,1080981572138434655),(1058,1139547611231781084),(1059,7896071250343319298097),(1060,4353868498943659786262),(1061,3800452665383265624078),(1062,1121530462131003561),(1063,9039899997201130422428),(1064,7600707138843593867327),(1065,4722875446807444717585),(1066,8966027447013330837638),(1067,138551351058529),(1068,133605160050838),(1069,133605831188693),(1070,16309305557),(1071,9039931532844889342146),(1072,67624327675960),(1073,139104597319868),(1074,1121530462063894697),(1075,136905573990569),(1076,623997044361353740367232049351),(1077,133605831098551),(1078,4722915988552356184126),(1079,1121520016703504534),(1080,436900847076180033),(1081,544971293200973880),(1082,4501537040869876047934),(1083,950366185211486346),(1084,16443154602),(1085,1035943925054292115),(1086,14430036103),(1087,9187564044322335940742),(1088,38690090871215907842564121),(1089,436900847076180031),(1090,134156727894199),(1091,508960090515767375),(1092,3579091732100301332494),(1093,1392701),(1094,9298127388780834316334),(1095,1089974476333301906),(1096,995365892903387224),(1097,6973445789342178902124),(1098,35667112131297494145032214),(1099,4722929486155689426973),(1100,824251651682672790),(1101,576514084523606095),(1102,14161395859),(1103,100616455241875),(1104,13892763787),(1105,9187577559523492823249),(1106,8301998703555248275590),(1107,14563877006),(1108,118761685926023),(1109,623974373828914017208839372846),(1110,1085473625686343849),(1111,69521204589670402503540930),(1112,1139544862318100653),(1113,4722875449007676186672),(1114,9187505493132019581122),(1115,14765629579),(1116,1040450275608486035),(1117,616567892894588977933727752392),(1118,1121520017039089872),(1119,14429569159),(1120,8486331036855090659496),(1121,15906521293),(1122,1135041812513849533),(1123,35667112131297494145056847),(1124,972895730904776839),(1125,130307229155533),(1126,824256049930616982),(1127,869295345343209638),(1128,76473745663674070997852354),(1129,950360688727310483),(1130,1121530463808970968),(1131,9187564034979104710865),(1132,4722875442960161013839),(1133,133605831123122),(1134,8855486620552901755047),(1135,616566683599825468032359530663),(1136,614085967264501865862003212471),(1137,76171477315282266889027794),(1138,4722911454162846187545),(1139,4612231017211802476632),(1140,909797499983347800),(1141,616563661100750440629039333570),(1142,12617900171),(1143,968369587530244159),(1144,106115221553213),(1145,4722897970854774947902),(1146,12953469085),(1147,76473561164708137047490754),(1148,9335169527061703000269),(1149,544971293200973849),(1150,1121523865061171369),(1151,7969961796232091926607),(1152,4722659250933976137753),(1153,1121530462130938039),(1154,1121523315305160857),(1155,4722915973707069898807),(1156,626472924513747514806054297794),(1157,828762948696940713),(1158,74961702841849758124474568),(1159,3579091736498885025817),(1160,16308994231),(1161,131957301878956),(1162,1139544862251253964),(1163,8929215041255417430220),(1164,106115221553325),(1165,972895730502123655),(1166,1121530463204548777),(1167,95669055742095),(1168,4722929468561355571229),(1169,3894653490560844469355137267646493),(1170,968387729405665423),(1171,4722915988550946635831),(1172,810743601982406702),(1173,101167352135827),(1174,133603012305043),(1175,9187505488733838868674),(1176,139104060408001),(1177,14765662413),(1178,626472924366137526820678467778),(1179,626472924476876542456607867074),(1180,1121529912979284173),(1181,15906603213),(1182,118209916223551),(1183,8966153548904489402536),(1184,824254399454986286),(1185,1135039056150757441),(1186,134156727894231),(1187,14765727957),(1188,16443154610),(1189,76473745632148872733720770),(1190,133603012305062),(1191,833236304170303536),(1192,14765711573),(1193,4464621024826768957457),(1194,9297942706013082640430),(1195,38690238463189494776291388),(1196,9187564037178329309393),(1197,4722875442960161013777),(1198,76473708738656327737770163),(1199,4169392038360777957393),(1200,9335169527061367455956),(1201,3579091739248066945041),(1202,8929034874177625145458),(1203,52593586324489687966351406),(1204,1139544311555596466),(1205,130305953980554),(1206,968374534997680271),(1207,508960090112909329),(1208,1089988771796639918),(1209,139101174382762),(1210,4722875442960160981071),(1211,8412584591307564245127),(1212,564559297937638673671957897362),(1213,1139544311153189052),(1214,16980123818),(1215,1121502422705299632),(1216,833236304170303548),(1217,1139544862318362829),(1218,945826297002311768),(1219,1040450275608019079),(1220,1135043461982617789),(1221,1089975025887764626),(1222,133053122166930),(1223,1040450275608289415),(1224,133605092720779),(1225,76171514204269013838307544),(1226,76171514204273961640591561),(1227,1121523865061089449),(1228,76171514204260216671240372),(1229,69520023853914703256535174),(1230,9150404751430072582169),(1231,75264155639668449299849369),(1232,1121523315305275561),(1233,616564265785070719723181252782),(1234,139104932823221),(1235,76171514204266814009647305),(1236,123709353738286),(1237,1121520016703463627),(1238,5111783787408652626005325860470984),(1239,436899746691932177),(1240,4464621025928226742289),(1241,133605830836371),(1242,62266837853094002279137414),(1243,576514084456497177),(1244,1026935627563204802),(1245,4722875425365827223569),(1246,4722875425365827223599),(1247,1482922),(1248,16308994195),(1249,563003286044246104),(1250,133605831155925),(1251,16979935389),(1252,10268860558),(1253,1139544860908757171),(1254,1777877),(1255,112163810566294),(1256,14094549130),(1257,113259832303754),(1258,576514084523597841),(1259,133603280724138),(1260,136905506963637),(1261,869298644146520118),(1262,5132024102818842691042497226948744),(1263,1139536064144801986),(1264,12617916589),(1265,1103514961828012178),(1266,7969961822627082592394),(1267,14564368594),(1268,37783101309046415134425105),(1269,9335169527061367193780),(1270,14429839495),(1271,864790096045736000),(1272,1099011912761753775),(1273,8265082710607321956496),(1274,1026940026146586818),(1275,118209245241482),(1276,4722659250934311739417),(1277,4722803383716721319953),(1278,9298023808193931870364),(1279,9298023808193931911324),(1280,8486466149785069477952),(1281,100616723816599),(1282,873796744135131270),(1283,1040432681274695830),(1284,9150634525731381903510),(1285,8486470663288824971398),(1286,8486470661086043594886),(1287,9150269659934462804023),(1288,1089971177127035019),(1289,968391031765778567),(1290,15906341037),(1291,16979959978),(1292,1089977224910946450),(1293,5608490317826732245016),(1294,115460466139274),(1295,69823878766432928203858114),(1296,436897547668676625),(1297,1139544858761191562),(1298,38690238422652148918001693),(1299,614090803521236669991085342766),(1300,1049409089505689648),(1301,75263602093183216416292912),(1302,968389380350853254),(1303,14161363091),(1304,1139544861244334261),(1305,55919534564749182701256838),(1306,1008906383766847551),(1307,14429839531),(1308,113261711351946),(1309,105565330948159),(1310,968374534997622918),(1311,824256600088952967),(1312,9187505475537685807239),(1313,71637267540893617756922050),(1314,76171477315258624502841479),(1315,623996740026762813731122962479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c13483af0f2d 0x7a4186887d0692 0x24f404b8001019a 0x29261cf82d3017e) (w 0x7a452481b30431 0x94405f888d148e 0x15520d9c2d3073e 0x12d2524c55908fa)) (q (w 0x1aaa525c50509f6 0x291c0d98a4d80c2 0xe7c05f82d3111a 0xd3425a41b3927a) (w 0x141427d887d0692 0x2914320847d03ae 0x24f404b8207146a 0x6cc32282d30c86))) (q (q (w 0x288a0d9c39f019a 0x21f410b834b0af6 0x404b81b30432 0xb4c1cf8251127a) (w 0x81e22984ea8367 0x86a169c4370a6d 0x90c2e4439f834a 0x90c2de488d8bc2)) (q (w 0x1204275493d8bae 0x291e02482c8948b 0xd44441c5071105 0x28d40f482430abe) (w 0x6cc49e871d019a 0x25ec03987c4949f 0x25ee1c584ed042e 0x293c1c883930b9e)))) (q (q (q (w 0x28d405f82430afa 0x293e0d9871d019a 0xe441c9897b0bcd 0x13ec05f857f077e) (w 0x28d4527856106a2 0x24f4283871d019a 0x1fe24bdc1e90366 0x90c2a04a4f8076)) (q (w 0xafc2194a518a7e 0x6d4529c4ed09d6 0x295e0cc821294ab 0x1772441c3911105) (w 0xe0252cc5f3047e 0x150a52dc9ef047e 0x212252ec541047e 0x13ec26d4a5f86a2))) (q (q (w 0x59a26dc4270a02 0x5e40838a6180a6 0xbec180827494c7 0xc0637784ee85f7) (w 0x130c26282a111b9 0xca413588de94cb 0xc1a46fca650922 0x8ac12b4a6784de)) (q (w 0x117421b841694d3 0x123411784ea882f 0xee4022887094d7 0x29a2537c35114db) (w 0x1e041e74a7183fe 0x29d628e824894e7 0x9d253bc18514d1 0xa8420c4a798606))))) (q (q (q (q (w 0x246220cc4bf0256 0x145433844bf83e2 0x17ba39bc7370c8a 0x73a364c8570d92) (w 0x1d442df485783e2 0x29f6066862694f7 0x1e7a53fc1f10991 0xd4c2b54a8181c6)) (q (w 0xd443214a83869e 0x15a2541ca830aee 0xc22542c62706b2 0x18ca543c26b04de) (w 0x1b0a542ca83150a 0xab41c44a898e2a 0x57412b4a8b872e 0xd0c14c88ae951b))) (q (q (w 0x18f41a88570951f 0x15d41a886409523 0x5cc11d82569527 0x2a5e0b8844a952b) (w 0x2904005800f0a61 0x29060ff81f90c92 0x2a661a182990991 0x2e454dc15f0435)) (q (w 0x212254ec08f033a 0x9e41f54a9f84f2 0x2a8e11f85d49543 0x9cc1ee837b0981) (w 0x2a8a552c26d07c2 0x1b7e0a686df0882 0x85c10c81391409 0x175c11f85ec9547)))) (q (q (q (w 0x2aa61c8838a954f 0x2aae0c2817f0701 0x2ab62f082df0ba9 0x175c557c3610ff9) (w 0x1142ed85d3076a 0xf5e13083d69563 0x11229ec2610a79 0x97c43b4ab3819a)) (q (w 0x1d9e196876690ef 0x237221ac3df0869 0x2643ce48dd87ba 0xade12e82b68f3b) (w 0x1ffa217c2fd085d 0x3c3ba47ff8a1a 0x1bfe28586fe8eeb 0x1c7255ac50d0f0d))) (q (q (w 0x26c51f46c78d8e 0x26561368994947f 0x1e6a06bc04501ad 0x146446c479b8d56) (w 0x2a661b38a9891b3 0x16a2471c74711c5 0x9cc1dd45a98762 0x24de12f89368777)) (q (w 0x111a4dcc7d51371 0x9cc2344447847e 0x29963a68a6488d3 0x137255bc50b10d9) (w 0x14544724ab98a22 0x1e9e28787a69577 0x54255ec39d0a65 0x8fc4804abf8482)))))) (q (q (q (q (q (w 0x1e1e28c87869583 0xf0a561c3b50669 0x2ac3e94ac58a2a 0x27d63ea89f48fa7) (w 0x2022563c2410d35 0x142c28448098e36 0x28ae2868a2a9593 0x1dd23b5c01f0ed5)) (q (w 0xec4487477581fe 0x23661d988d8921f 0x28421d9c3b3110d 0x146c22348878012) (w 0x28462668ab6888f 0x2b1a06dc50f01b5 0x12844794ab78a36 0x2b2e0a18432958f))) (q (q (w 0xec413c82e1148d 0x8ac1128494948f 0x2b3e1058918959b 0x2b4646d849508e9) (w 0x2ae206ac01f01a9 0x82c12b4ad3843e 0x150417385d895ab 0x225a56bc0c9019a)) (q (w 0x156256cc50709f6 0x161256dc62505c2 0x95a56ec53b05c2 0x287405c4adf83ce) (w 0x2b0e13c8ac2943b 0x2b8631282790cb9 0x2992571c1ab03a1 0x6840ea4ae58222)))) (q (q (q (w 0xb7c44d4ae7811e 0x12de25b81cc9137 0x155a574c08f01c9 0x141444a4aeb9442) (w 0x141454f4aed8a0e 0x2bc604780b895df 0x9bc1918309079d 0xfe423a4af384d6)) (q (w 0x1e7c08780e295eb 0x2be60dc84c295ef 0x2bee2a582e30c2d 0x14005800f0a5d) (w 0x1e7438d4afd8ca2 0x18d257fc0070d86 0x742580c63108fa 0x33431f4b038366))) (q (q (w 0x292e1ac8a4a960b 0x852152c2a50065 0x5fc25f4b07838a 0x2c2e11282169613) (w 0x7423e3c1850f8d 0x16dc2e74b0d811a 0x124a2dbc57d0b7e 0x10b42774493833e)) (q (w 0x2b440858536961f 0x10b424788b09623 0x2c4e1cc84ee891f 0x2bb2429c40110a5) (w 0xffc1fe4aed86a6 0x2c5e17187fe962b 0x2c6649f811d1299 0x194a58dc4270891))))) (q (q (q (q (w 0x2c76328864f08fa 0x14bc365847d12c9 0x2c74002800b001e 0x2c1e5838166963f) (w 0x14005800f01d1 0x64c3ba4b2187b6 0x2c9600780e29647 0x2462593c0ff0016)) (q (w 0xc942484b2982e6 0x155417186209657 0x19ac23e8666965b 0x1d2c0ab8256965f) (w 0x20441e74157844a 0x5dc12b474b8556 0xcb44d64b3183fe 0x1ace3598216935b))) (q (q (w 0x2362454c3151151 0x13ec4ad4b338726 0x87c55a495b8a0e 0x2c8c1188218966b) (w 0x67c10a4b378436 0x2cee1a88ad89673 0x67c4a6802503a1 0x42459181d0967b)) (q (w 0x3e452a4b3f804a 0x1c6c14b880494ab 0x2c5a402c3470696 0xdfc1e74b4182e2) (w 0x27ac48983d49687 0x14f44a2491394a6 0x2d1e2468a52968b 0x2d26010801f03a5)))) (q (q (q (w 0x2d2e14f829d0991 0x12460cf81930921 0x27aa26dc47d09b5 0x4ea0a3c913028e) (w 0x24c0e84b4d8012 0x2d4608881ce969f 0x7440e9810b1645 0x2d56108825696a7)) (q (w 0x10345abc45b14fd 0x2d6e04d81d296b3 0x2d7626184210991 0x2c825afc1ff080e) (w 0x85a5b0c1eb03ea 0x25244424b63845e 0x2d9601e87f89293 0x248a5b3c21f1375))) (q (q (w 0x2acc2b985630196 0x141c27c84390882 0xe642bc839b0ab6 0x2dc16d4923808a) (w 0x141c27c8b6696d3 0x2dae1e5804496cf 0x2db60668ad30ac5 0x11427f857708fa)) (q (w 0x3345b3856296df 0x14e45b789950ae6 0x156c18a85750196 0x15e41ca82750736) (w 0x15b41cb87ed0732 0xed42b48565008a 0x2dbe1c889230ace 0x2db6260847b16d9))))))) (q (q (q (q (q (q (w 0x3342b1821f141d 0x2642b08b6d008a 0x2dbc1a183470532 0x156c13a87ed0af2) (w 0xe541cb83990ad2 0x248c2b383b50736 0x15942b684ff008a 0x25c50d49238722)) (q (w 0x2542ae4a0f8666 0x3c2ae4a1b811e 0x15b4002856d0016 0x2dbe44e847696db) (w 0x3c00580050a61 0x4cc10c4b718c92 0x3c00280e496e7 0x7b45908ad096eb))) (q (q (w 0x142ce4b7783e2 0x2de630c800f0016 0x2dee30d81030ba9 0x13d426883bf0c81) (w 0x258c2d14b7d808a 0x2c0028b790026 0x12341a68045001e 0x130c26483910792)) (q (w 0x10e422984ef03be 0x95c0c4817f08ae 0x62611584ad115a 0x25ca456c4810985) (w 0x3c002896381ca 0x25ce07f800b0eea 0x7fc0fc83df085a 0x39c4b14b7f8312)))) (q (q (q (w 0x6240fc81ff01fe 0x2e0611584ea92c7 0x258c0028b8387c2 0x2dfc0c481ff03f2) (w 0x258c5c1800a92c7 0x6240fc81ff16fe 0x258c5c1800e92c7 0x6240fc81ff16fe)) (q (w 0x85c51c888e92c7 0x7c421c8219026e 0x258c11d8a450312 0x124310496396fe) (w 0x2e0e253865896ff 0x168a5c2c5150a11 0x18e4005800f000a 0x3c0028526970f))) (q (q (w 0x25925c4c6470016 0x40c32d4965801e 0x1142844b8b8bca 0x1f24402838a971b) (w 0xa843394b8f862a 0xa743394b918532 0xabc5474b93852a 0x11dc1f7806f01ce)) (q (w 0xcb442d88a90ce6 0x1fe45c88275056e 0xe2c3e487d5171e 0x66c4b44b95862a) (w 0x2e66098814e972f 0x23f25cdc1030f15 0x123439d4b9d880e 0x23c57b4b9f8d92))))) (q (q (q (q (w 0x128c25486309743 0xf841ee84c09747 0x1fa433b85f6974b 0x146c28b86688cef) (w 0x97c13388e28fd3 0x4dc59c4ba784c2 0x80c5bc4ba9844e 0x67c23b41fb83f6)) (q (w 0x2eb606380449757 0x205a5d7c53d0275 0x5e42cf481781f2 0x75c55b4bb182ea) (w 0x2ed659181ce9767 0x2ede0d088d308f1 0x8a455a83930b0d 0x1d7c1c54bb9843a))) (q (q (w 0x2ef61c987869777 0x13125dfc4030985 0x2e325e0c48503f2 0x10ac4084b8d8a1a) (w 0x2f1620385369787 0x18ba5e3c3990089 0x12042764bc98876 0x2f3627084c09797)) (q (w 0xff25e7c2dd0ffd 0x98c2554bd187ae 0xbf617e8a7884c7 0x29e653281af11bd) (w 0x2f4e0da81b109d5 0x1b0a5eac4970c61 0x65c4b44bd78106 0x2f661c888d892d3)))) (q (q (q (w 0x2f6e0d581b1039d 0x2afa4d9c1a11365 0x7741244bdd8092 0x2f864ff821897bf) (w 0x2f8e24d84a10cd9 0x2c8a5f2c1910a89 0x50405a4be78266 0x86c09f823c97d3)) (q (w 0x13343304beb842e 0x11ec55c4bed899e 0x2fc620884c897df 0x1b142a382df0aa5) (w 0x246409e88348d8b 0xb9c1a7866897e7 0x256a5fac3c1077e 0x133c31e4bf78726))) (q (q (w 0x2fee26785e697f3 0x18fa5fec32d0921 0x12942ee4bff8a1a 0x76c4304c018952) (w 0xc9c150837a9807 0x14e2602c4c50986 0x1582603c54103b6 0x158a4cec795133a)) (q (w 0x157a349c7950d26 0x2dd23cac5630482 0x13ba5bac0ff0016 0xeae1d582750856) (w 0x6060c081870ee9 0x1882604c1dd0d35 0x2592605c61d09a2 0x5b445949658c9e)))))) (q (q (q (q (q (w 0x2f760b58bdc9167 0x1502587c233161d 0x5ac606c55703ba 0x25aa607c24b0492) (w 0x1344333496b807a 0x17ac02485429823 0x305626886489827 0x305e33684d10cc5)) (q (w 0x30662f782410b7d 0x306e2ca82410d99 0xd3c53d82410bf5 0x19aa60ecc190666) (w 0x17b260fc58d043e 0x2e12610c6270a3a 0x9e41794b8589a2 0x147e215851e85e7))) (q (q (w 0x1322611c1d703a5 0x4c455f4c258806 0x309e085894c957f 0x230226bc4d710e5) (w 0x1a6c60f4c299646 0x2c8c5b1469b8492 0x6bc3ba4c1f8016 0x30b624584c49857)) (q (w 0x3022617c4970c41 0x12442624c098a2e 0x30ce08185449863 0x2f565f18bd50c65) (w 0x2f8e33584cf0cbd 0x187a61ac19b042d 0x2bf261bc61d084e 0x18d261cc38103ba)))) (q (q (q (w 0x129c2eb46ed8dda 0x14b261dcc010c56 0x30f60058005001e 0x30fe10184070985) (w 0x1d2431584a10cb1 0x3106120824a8e93 0x2c002800f0a55 0x6e090801a9887)) (q (w 0x1422622c40d1159 0x12142614c478e46 0x23ce24c88f29893 0x2dd2236c46d0985) (w 0x31360938c4b827a 0x313e251849f0bb9 0x2e0e6278b830bc5 0x1c0448981850ee9))) (q (q (w 0x13443164c518456 0x8ec2474c538c62 0x315e268866498ab 0x199432f89630cc5) (w 0x8ec11b8b2098b3 0x3e411b8a5298b7 0x317e0dc847498bb 0xf0c56d889715b9)) (q (w 0x1464287866a95b7 0x318657d87fe95bb 0x1ae046806b1619 0x2c3607a80f9031d) (w 0x1aa631c2df0ffd 0x12245294c6584d6 0x319e05281d28913 0x19a2634c17f04ad))))) (q (q (q (q (w 0x15ba635c5e1093a 0x310a636c561094e 0xd643114c438c96 0xd6429c4c6f8ace) (w 0xf0463782e10aae 0x7ac0684c71877e 0x31d61c9859098e7 0x31de2c283930c49)) (q (w 0x31e62bc83510c69 0x1a0263acc750ce1 0xefc1e08c6f05be 0x126c33446818772) (w 0x30dc26f4c7b8c5e 0x2c0426e44df8c4a 0x1dd2580c6350c66 0x1dd43944c7d83be))) (q (q (w 0x1c5c11b8c5b18ff 0xdea640c4811796 0x22b438189c50822 0x2712642c5371907) (w 0xa845e5837b18b6 0x12044568703180a 0x315607c8c54938b 0x2fb65f68c570cdd)) (q (w 0xa45054c578a12 0x11e262dc1d30696 0x322642b8c8787f2 0x19ca236c3ed08d9) (w 0xd2a645ca7f07e2 0xcfc1fe43fb87f6 0x251464584b90396 0x11b618a8c8908da)))) (q (q (q (w 0x1ffa643cc87039d 0x1dd45bb4c8985ce 0xa8c1a44b7783ce 0xe0a00ec033003a) (w 0x2c4446742a384de 0xfe429b4b1181ea 0x74441481f10926 0x126432c4c8b833e)) (q (w 0x127c3364c8d892e 0x324624b8556991f 0xb842aa4c938aaa 0x2c246144c958c42) (w 0x2792614c1f10e9a 0x9cc00080290706 0x3fc2cf811704da 0xfa40e981931646))) (q (q (w 0x196a4f2cc291182 0x2c2a647cc8d191e 0xfcc5ab4b0b8326 0xff264bc1f11616) (w 0xa244c38c998832 0x6740e281371512 0x26624c3c2170432 0x2d5c20a826b0542)) (q (w 0x26660f888c10326 0x2d6264dcc8f0a11 0x19a25acc1ed01ea 0x30bc3114c9d892e) (w 0x327e24f8656985f 0x127c3104ca18cce 0xa141a44ca38c36 0x31a611d8c68850b)))))))) (q (q (q (q (q (q (q (w 0x5fc22e86b10601 0x143704301885a 0x8ec1804ca58eea 0x1c6c1698969194a) (w 0x8ee21b89631412 0x2c07f80051649 0xc060f68a7681ff 0xfcc4e2846d03a5)) (q (w 0x294a236c8ad080e 0x53422142eb85d6 0xd2c14b83829413 0x1204532434b868e) (w 0x230408e825694ef 0xc941c54b25839e 0x32a627683d5194f 0x7440e9811d1645))) (q (q (w 0x32ae115870114d2 0x30a2652c1ed1949 0xcfc1454cad96b2 0x21b43374caf804e) (w 0x32c62018a7e90db 0x32ce58681b912fd 0x1004173816f0899 0xa60148116996b)) (q (w 0x319a4cfc36b133d 0x29de0f7870314ee 0x11cc12f86ef1901 0x29dc203840507da) (w 0x6240f788ad0902 0x2c43b418983de 0x77c3828b0b190e 0x2534085819f03a2)))) (q (q (q (w 0x2c2c1fc8ad08e0b 0xa3253bc19f129a 0x13342d84c6598ca 0x30f62c48c3c98cf) (w 0x1e4e1c68793071d 0x320612e82af1501 0x321e2b983510c5d 0x32de29d82e70b19)) (q (w 0x18ba548ca910c59 0x32da65cc657094a 0x19aa65bc3c3112e 0x1a7665b85590d3a) (w 0x32de2ad83510b0d 0x32ce5ab8cb30985 0x32ee54081130f3d 0x1a7265ec3930dfd))) (q (q (w 0x1d1c5c7469d817e 0x3bc5bb4cbf862a 0x14d40f681f1174e 0x330601d806496ef) (w 0x2d2c661c76d08b9 0x1034379837b04d2 0x30a458488571632 0x236c04c808703e2)) (q (w 0x2c2c1698c8b15a2 0x32b2662c19f086e 0x1243114cad886e 0x2dfc2aa4cc78aae) (w 0x2fc21c8ada96ff 0x33140628cad150a 0xa9256dc14d0772 0x264581412d825a))))) (q (q (q (q (w 0x1b7e36f871c854b 0x283a33bc14d0ced 0x21c50d4a0f8112 0x2c0e1ee8b949437) (w 0x2bfa5cac0c50e39 0xed44254aff801a 0x29560d88a549097 0x85a62ac96318a9)) (q (w 0x3d45af4cc980de 0x25260c9894896bf 0x19f2388c5130e21 0x258c5ac467d8482) (w 0x32d62898cb496b3 0x2b8a4d3c26d134d 0x3e42474ae38362 0x2bce1908af2891f))) (q (q (w 0x2dba3c5c49d0f15 0x90c3dd4b6f8346 0x30261218c089997 0xf924cfc1f7133d) (w 0x145425a4ccd894a 0xec61d88bf4896b 0x2d5a5fac2430385 0x1d3446f4b5783e2)) (q (w 0x29e63a68a7891bf 0x269a57fc01115fd 0x146c45949a7853a 0xbce25282f29167) (w 0x2b6a0abc1e702ad 0xb844254adb8192 0x334601d87a8999f 0x1172533c26b14cd)))) (q (q (q (w 0xe341d782bf0576 0x1aac076803b061a 0x316c08481850246 0x6cc0ce81d313ca) (w 0x323c21c8509054a 0x31405f8cad086e 0x2fb41998aff0132 0x2b6c0a683b9198a)) (q (w 0x27960d98508857f 0x2a0401e82db0885 0xdec13282971696 0x1bcc3828a650906) (w 0x86c4a68b3d095a 0x1c160cf8217044e 0x1c1453b853715a1 0x24b405b8217044a))) (q (q (w 0x1c160cf80c503a2 0x67c3828251042d 0x2d7c64b8bb48e0b 0x110c64087a895b7) (w 0x48c0e98095011e 0x32cc5f98adb1332 0x1c1406280c9154a 0x26660a683b9057e)) (q (w 0x31454280c90d39 0xee415f89990d3b 0x2a9604a8ae89333 0xc74191826f0f2d) (w 0x7c434e4adb93a2 0x1a764cc83b9057e 0x14ac36587630a51 0x1a023b1c52f0a62)))))) (q (q (q (q (q (w 0x38c02e803b0f32 0xccc57f86ab1692 0x7440ce81d3018a 0x325c46f49998132) (w 0x7440e981931332 0x18422149998132 0xe40ce89870e2a 0xccc10c8217123e)) (q (w 0xf5c4c3c6ab0132 0xafc4cc8251029a 0x1a7404c8c8b0d3a 0x4f40c98c50857f) (w 0xafc115897d042e 0x1e7a34ec2bf14d2 0x122c1bd82650f42 0x49c26184c90f8a))) (q (q (w 0x2fcc5ba819d023a 0x8ac380897d042e 0x2c343d0ca69018a 0x534534869d12c6) (w 0x1a7606482bf0772 0x8644ccc14316e9 0x79c0f889eb15d3 0x8ac380869d03da)) (q (w 0x2c340a3469d857e 0x8dc5868ade976b 0x325e1158910846f 0x1a72669cc810719) (w 0x271234ec2bf192e 0x4ea236c46d190a 0x261c12b49c5827a 0x24441158bb507ae)))) (q (q (q (w 0xafc34e80c90456 0x32946554987829a 0x123a642c22b0e02 0x10dc64280f30476) (w 0x261c11587011616 0x53415f869d0132 0x261e5f98caa8477 0xafc11d81f10132)) (q (w 0x19fc258423b8d3a 0x19d463042bf8c86 0x12c631e843d029a 0x190c322847d057e) (w 0x189c54186410192 0x33411d80c50df2 0x1c14066823b0c7e 0x185a15fc0cd029a))) (q (q (w 0x1f43138439112a 0x24668469d819a 0xcd418589d1112b 0x10e430b82790172) (w 0x33431d869d0c4e 0x2a0c37c84370476 0x8ec0668627018a 0x53415f8cc5057e)) (q (w 0x2ed453442bf819a 0x2ba234ec0c90456 0x8ac4f5869d03da 0x33406482370c72) (w 0x29a234ec23b029a 0xc045c346f983da 0x1a74115848f1616 0x325c11d80cd057e))))) (q (q (q (q (w 0x2fe432242bf857e 0x15e426785708603 0x156426785508d3b 0x2ba60b78b169507) (w 0x26640a18c510df1 0x27ac380897d042e 0x19d451446f98456 0x32b431f8cb3084e)) (q (w 0x18f40a6864503e2 0x28a615f80c90476 0x258c11b81f10f41 0x8de0a682bf1452) (w 0x18f23d0c0491095 0x32411b4a2989a2 0x5346628704846f 0x6242364705846e))) (q (q (w 0x7c43a682370e0a 0x97c2394189857e 0x6260668188846f 0x2bf215fc4270e21) (w 0x2d5a236c227044a 0x2f6a382c0f5024e 0xe64373471195ea 0x2ed606680d696af)) (q (w 0x2dc0b34bf982ee 0x4140e781d30422 0x6245fc825701ae 0x136c2e74bf983da) (w 0x172403c85cd0b8e 0x3345fc44db8b96 0x31460ce80e697f3 0x2db658f8a4b16d9)))) (q (q (q (w 0x564642caa50171 0x56610c87d50272 0x95a64bcb23042d 0x5660c480d702b2) (w 0x142410c813316d9 0x79c0eb8bed17aa 0x19fc25941ef83de 0x190431f847d1422)) (q (w 0x7be0eb81ef0c8a 0x79c0f78b7315f9 0x62406b8bf902b2 0x3340c480d7087e) (w 0x16c44ab8c4282b3 0x8941138b71163e 0x24a20f3cbed043a 0x5620f7c225044e))) (q (q (w 0x292a0accbf903ce 0x16fc23e80eb03ca 0x88c2e585c10b26 0x1e412280eb8442) (w 0x157c2be847d0f4e 0x10ec2e585cf0b7e 0x173428082470376 0x31405f843b00f2)) (q (w 0x19020acc18902b2 0x16dc03c41e59422 0x3340ac41e78b96 0x2b440ab894c82b3) (w 0x2ed429e84930443 0x6260ac8189033e 0x124c21d8b111181 0x624111c537033e))))))) (q (q (q (q (q (q (w 0x5660c4843702b2 0x190c32282bf0c79 0x8ec066863f0c76 0x171c2008b1a8313) (w 0x17242e685cf0b8a 0x18fa15fc1690312 0x62406480cd0cea 0x23c426d41898476)) (q (w 0xafc0c480790366 0x1334335418982b2 0x2c2c56842bf8cce 0x6260c4819f0a6e) (w 0x2bdc259c05b0d55 0x2bfc15281b3033a 0x56428484db8666 0x164e5f68c8f0312))) (q (q (w 0x16de12d826711c1 0x164c249819f0441 0x95a0c4c1890a6e 0x12c2110c23902e6) (w 0x62411d80cd0192 0x5a444982568473 0x14fc23e842713d2 0x35c2e585bb01be)) (q (w 0x2fb411c85c700f2 0x191211cc189087a 0x8e42e7823b019a 0x30bc57486608473) (w 0x37c62b84971926 0x10f411d81b303ca 0x7960d9807881bf 0x7940d980df10d9)))) (q (q (q (w 0x5640c48bed0472 0x172411d8b0481bf 0x37e0c4843f01be 0x2b445908ba916ed) (w 0x2c2c53b809b0126 0x7960cf8c8b1622 0x37a11cc315070d 0x37e0ac818903ca)) (q (w 0x190a0f2cc610c79 0x12c62e6823b019a 0x37e0c4843f01be 0x1d7c62d41898872) (w 0x18ec31e83d30132 0x190423e818913ca 0x5646478bed0476 0x11f407587a682b3))) (q (q (w 0x172c2df855f048a 0x3140ac80790afa 0x3ae5f682470376 0x3ac2e7823b0c89) (w 0x10dc25880bf019a 0x88c06f40eb81be 0x10ec06f843701d6 0x2c2c37c40df81be)) (q (w 0x37c115891101be 0x3ae48588c081bf 0x2dd20acc19d169d 0x97c2db41898266) (w 0x6845a7422384ca 0x11dc194834a848b 0xc6413d81a10126 0x12c6049870c84cb))))) (q (q (q (q (w 0x315a2c9c0bd17c1 0x78c55b45b78d3e 0x1b34295855d0b83 0x1b340f1855c8cff) (w 0x17dc3b085428df3 0x78c513470d8482 0x1e541dc870d0b6a 0x17f444b85808ebf)) (q (w 0x9043a081e68f4f 0xee43af80bd0f4e 0x486090811683cf 0xee454281e70b6d) (w 0x1c44c247a781be 0x224e157838c90db 0x21463d482af10a1 0x2144009c7610025))) (q (q (w 0x12d2428c3b9150a 0x17dc597857303c6 0x2a1434f80df10a2 0x164c0b348518772) (w 0x2e409c821b0396 0x1f5457b859380ae 0x23863d380df10a2 0x6740478a9d0399)) (q (w 0x1f54076820e839b 0x2384428876f0b26 0x2cba2c9c0df0f4e 0x15c25a8a490ec2) (w 0x73404781d70172 0xee4542869f0b26 0x21e22c9c5b70f4e 0x124c568894d02c2)))) (q (q (q (w 0x2e9c0cf853d13e2 0x14dc4a48ad08927 0x1b6c41445b7833e 0x16dc2c947a7833e) (w 0x214615784428b27 0x37c3ca835903cd 0x1b820f3c59309b6 0x315a43cc19d0126)) (q (w 0x1b820f3c1e7191e 0x79c0cf84930132 0x2fdc2e441e78b26 0x1c3429f857d0b9e) (w 0x1a22249c0c30176 0x14a429386cb08fa 0x21c0e687190d9a 0x14aa2c9c49303d2))) (q (q (w 0x21c344c1cd0e32 0x124c2c988e183d2 0x862249c0df03ce 0x2e405d803913fa) (w 0x74c60d811701e6 0x21c0f4874f03a2 0x17dc12085c88b27 0x73438c8a8891e3)) (q (w 0x124c1a78593010e 0x79e0f380df03d2 0x14a429388e70d95 0x1d3c33d889e8927) (w 0x1f3c10b45938106 0x2fb40f38c9a8cf7 0x239e0468a8883cf 0x21c20f3c5b703cd)))))) (q (q (q (q (q (w 0x1a542f9490b8722 0x67436d889e92af 0x2e40258c1b0db7 0x2bbc36887a8930b) (w 0x26404785ed0cfe 0x16d43af898500fa 0x17aa3afc0df0be6 0x30c38649e592ea)) (q (w 0x1c3606f85b50ebe 0x2ec02e812118c9 0xd240d9871503a6 0x1d7e2c9808d0d56) (w 0xd3c1ac85ed0ac6 0x1c3606f870d069a 0x37c28288810f29 0x1c3412085c50802))) (q (q (w 0x220406189669103 0x2362440c70d0482 0x1c4c01d89678f32 0x164c04686ab0e2a) (w 0x22041ac8a7b0f2a 0x37c1dc870d0482 0x2206272838c8e1b 0x86c29b803d110a)) (q (w 0x23c60d89e9842e 0x37c386819f0f4e 0x8cc60f470d83ce 0x2bbc5c44a278432) (w 0x11045d8817916f2 0x8cc0e580e102ce 0x2a8c10d8235045e 0x4e438c805b00fa)))) (q (q (q (w 0x29de26d83b9001a 0x157437c85a70a4d 0x8d402b80e08df3 0x23c54ec2170172) (w 0xee453b86f9033a 0x1c6406180128df3 0x1be40f48087039a 0x73438c86c28027)) (q (w 0xd3c54281e9010e 0x4e00984db0772 0x1c3237cc1390435 0x4e0f380df0026) (w 0x72c070817902cd 0x2a8c10d8a27046a 0x14ac006813900b6 0x2a72386c64b011e))) (q (q (w 0x1c3438c852b033a 0x17dc12085c911c2 0x79c1dc80df0026 0x1ea415789e48027) (w 0x23860cf89e88e1b 0x2644f4c6cd0e1a 0xf44744a77811e 0x158c1ac8a76953b)) (q (w 0x2ba602580b894ef 0x17e44ab84d10be9 0x1e924abca770f4e 0x2c160048a77833a) (w 0x27a258dccb50a85 0x2b2041c08d0106 0xe344f4c35f0166 0x279458fc2af0daa))))) (q (q (q (q (w 0x86451381f30056 0x17c4366870d153a 0x1d842a180830bd2 0x20e04187a7160a) (w 0x307a386cb1b00f1 0x1aa4f2ca27026e 0x27940f9802b019e 0xd1c366870d061a)) (q (w 0xd3c2f68593011a 0x17cc2f88083069a 0x4c0f380df12ae 0x1d840f185388057) (w 0x1ed42b34083956e 0x2adc0f1800912ea 0x20a067c09911c2 0x79c06780b90096))) (q (q (w 0x20e015801300f2 0x20c33f819d0cf5 0x1e4015816d01be 0x26454240838026) (w 0x271c07040cf8772 0x2e402580390b27 0x157406783b90cf7 0x20c1ac8a8510f2)) (q (w 0x20e0f383b901be 0x302a067cabf0435 0xabc43a870d9136 0xac00987b58f52) (w 0x234470869f0012 0x1ed244dc1e70106 0xab41af47b58012 0xe44186838d00d6)))) (q (q (q (w 0x271c58f887118b6 0x48407b8b990432 0x1ed40e98101022e 0x1e40b68ab703ae) (w 0x1e9c6478009001a 0x4c01580831136 0x67407247b583ce 0x1f3c438c219042e)) (q (w 0x5b43da87d51137 0x1ed600980790056 0x255e05c805d0885 0x1aa4bacc150c9d) (w 0x255a513c1f3005a 0x2f5a4abc083010e 0x4444d4a9d811a 0x5b44ab8a9d1512))) (q (q (w 0x20c00980790056 0x197a015c7b5069e 0x18bc4708667158e 0x4c1dc867b0132) (w 0x20e01580df03ce 0x1ed633388f30cbd 0x1ed244dc4d10cbd 0x4c04180870f4e)) (q (w 0x14aa041c02b0cae 0xac0f3808314ee 0x17ac50088488057 0x1424257844c8107) (w 0x2e142fa44af82da 0x4e410d819f0bf2 0x74c04685388f6b 0x5c40b3804d19a2))))))))) (q (q (q (q (q (q (q (q (w 0x92412581d702d2 0x86410e80091576 0x41409c821b033e 0x1ed4284897513ca) (w 0x4e410d819f191e 0xac00981e701be 0x1ed6049889e809b 0x1d2473c8e70ab9)) (q (w 0x9ec12282650152 0x142464681a10632 0x149c1dc88390126 0x2a602680130d2a) (w 0xf120d0c19d0435 0x27c10742458faa 0x239c54080ed01e2 0x2dd204fc3330446))) (q (q (w 0x1c41f0889f020a 0x17e2111c86b110a 0x12da132c5f509a2 0x4141a7819d10da) (w 0x88c629897516ea 0x86c5b185370466 0x4427e819d10e2 0x88c4ba43c58802)) (q (w 0x14dc119810516ea 0x21c444f821b16c6 0x12de0498011033a 0x8cc26882230cb1) (w 0x86c5b185370caa 0xf14008819d10e2 0x79c0548245096e 0xe2a026c04d0056)))) (q (q (q (w 0x1a5432b40a9874a 0x199a009c013009a 0x4e410d819f1136 0x197c1118c10878b) (w 0x8bc119821b0a6e 0x14ac0088871033a 0xac0f38013078a 0x9042844013809a)) (q (w 0xae06f85fb0b9a 0x1a7c6478099171d 0xae00986510056 0xabc5428aef0c45) (w 0x18cc3d4807d010e 0x241dc84db0e32 0x142409c821b033e 0x13601580130cb6))) (q (q (w 0x1340f3c833191d 0x2baa026c02b0272 0x2e4542862300ae 0x73404781e90dee) (w 0x3a1e2c3b909b6 0x20a43b78133020a 0x323c049815905ca 0x14bc1e285090d3e)) (q (w 0xac0098651009a 0x13604786f68057 0xf1660b88e10b6d 0x88a25bc9bd0b99) (w 0x1344338866d045e 0x12dc29b8663099e 0x67410e821b027e 0x14bc280861110e2))))) (q (q (q (q (w 0x37c2fd802b078a 0x2d2009c0130cd2 0x21e404f402b8662 0x17ac5238542813f) (w 0xcc638786aa8447 0xf41e2c0090f51 0x1f5410c8871096f 0x1b3413c86d08d2b)) (q (w 0xe34185889d066a 0x87426e83910716 0x21c2368c5ed0d2a 0xe445dd483991da) (w 0x20e410e84dd89ba 0x17d41e987d50da2 0x1da415246d18bf2 0x17d41e985090da2))) (q (q (w 0x37c2fc85f3191e 0x1b4606f85f908fa 0xd1c185881d0be5 0xd642f68563011a) (w 0x11f4368834d069e 0x323c06f85f90bfa 0xf4c23e84dc8da3 0x172c2e385cf0b8a)) (q (w 0x87421d84dd8482 0x1b4464780130d2a 0x222a40ecc8f0a12 0x1aac04f84dd0072) (w 0x323c1dc80df09b6 0x27e64d881d0da2 0x9043ca875f14f5 0x2bba26ec34d0772)))) (q (q (q (w 0x2e42f586d180fa 0x243d48cd1055e 0x1b323afc5ed0be6 0x27a240ec7a5033a) (w 0x8641c681210742 0xe401d81d30cf6 0x1d7c0d986ab0132 0x1f541dc881d0012)) (q (w 0x1b442dd41218be2 0x1ea466882af0172 0x1b4612085bd0012 0x1d7e3d2819d1835) (w 0x26143898a210a7d 0x1d7c36888ef0d56 0x48609082410b8a 0x1422368c0e70f49))) (q (q (w 0x37c647809f0242 0x1ac14d828c813f 0x96418683490872 0x17b404681e90176) (w 0x14241a684dd0f2a 0x37c04f834f06b2 0x4c21d8013191e 0x27e03988d280d7)) (q (w 0x2b2090c1af1395 0x17aa056c2970536 0x16dc03542599402 0x67c47087a4852f) (w 0x10ec035829709bb 0xa5e5f6806b8026 0x1e94122c19d0489 0x15c426885748ebf)))))) (q (q (q (q (q (w 0x314c1a3808d103b 0x242c1a6834f06b2 0x1ac06f838b04ca 0x1964268865490db) (w 0x13f44638c529117 0x226e60586ab0616 0x226c1a786ab18a5 0x1d7c01d82af1116)) (q (w 0x1ac14b838d10da 0xd64513881c9137 0x1ea44f28891069a 0x25d43af889d0dde) (w 0xe741d2806b0faa 0x21b444d8385052e 0x16da035c0130876 0x10ec035829789ba))) (q (q (w 0x227403a406b8026 0xe435544dd833a 0x2e3a3afc6950432 0x13e4490486d8126) (w 0x32c02248918a0e 0x22460b688909137 0x75c420867d107d 0x2d2402f806104fe)) (q (w 0x25444d80b9019a 0x2042463c04509f2 0x1d2c1c648d38556 0x16bc1c6474b808a) (w 0x9bc1ca87968b5f 0x402289d1063a 0x16bc02247978006 0x9d44d5880a91cf)))) (q (q (q (w 0xd245d2830d0506 0x231c04d8363068e 0xc72141c045000e 0x19f4420480b95e6) (w 0x23b603080b89083 0x1aaa479ca4d118d 0x231c479844300be 0xac415c845c91e7)) (q (w 0xf34107838d0256 0x205c3ae876f0792 0x21f40638b490692 0x10ec44d80cd0172) (w 0x402288f30872 0xa0e463809b0506 0xff421b841903a5 0x263c144831507ae))) (q (q (w 0x26c14181130d2e 0x10043474283918e 0x75c06583748d2f 0x2acc13f850709f2) (w 0x1bcc24a4375808a 0x3cc1c683990792 0x73c64088c101ea 0x23c141804506ea)) (q (w 0x67c29b847511b6 0x1743ee82da86eb 0x9b429a828f055e 0x11041ba426d808a) (w 0x110414187a6851f 0xed42ce428f851e 0x110a1bac2830f3a 0x14dc4d983750df2))))) (q (q (q (q (w 0x110a1bac19f051e 0x1c644184535851e 0x26cc14783750a6a 0xcba147c2830a6e) (w 0x1c6c3fa80e7072e 0x1d1c14180450132 0xcbe18a84791366 0xa0c19780991415)) (q (w 0xa3e1478537062a 0xcbe02286cf079d 0xc721bac7c51229 0x1141c7838d072a) (w 0xb3616683868a6b 0x32a238dc44110f5 0x258421980f90296 0x1141cc838b061a))) (q (q (w 0x1f7601782a68ebb 0xd0a3fac3631749 0x218a12dc25f04b6 0xeb407c814b0f72) (w 0xeb421987b98732 0x226e02286d30732 0x226c022839911cd 0xb3c1c6489b851e)) (q (w 0x226c40885ae859f 0xe6437386e50da6 0x1fbc2b345af808a 0x1ee449d84328fdf) (w 0xa3c0228399075a 0x5c43d989608f73 0x32c13f883f150e 0x1ee41e782dd019a)))) (q (q (q (w 0xe642d7884309f2 0x1c523d9c28f008a 0x2e41c683170076 0x27423dcc0991416) (w 0x13a441884bd013e 0x1b9440882b9055a 0x1141cc838d0dce 0x194578489b8506)) (q (w 0xad448b48c79062 0x226c1e783bb11cf 0x16bc3dc838d0f66 0xa3c14180450732) (w 0x2a041b7820e8777 0x11413680f101da 0xe2a136cab30506 0x224c372826d0e36))) (q (q (w 0x83a136c0450da6 0x39c54081d5010e 0x16be07880ed01c6 0x14bc29887570a4d) (w 0x148a369c6cb0a56 0xb74369838d05a2 0x114449826d079e 0x1d8a136c3bb0506)) (q (w 0x2e2168c4ff09f2 0x14d2291c08f0b4a 0x148c16885a5855e 0xe4414783bb0506) (w 0xf2437e426d84da 0x2e4544887b0962 0xccc04c88a10dee 0x9b6141804504da))))))) (q (q (q (q (q (q (w 0x2d0a168c80b0089 0x148e0228269056a 0x1b4e1da87ef0c45 0x18ac31988530c29) (w 0x9fc41f81710da6 0x13e406680c70196 0x1b4e1368843008a 0x27f407988171335)) (q (w 0x16bc25986e10ebe 0x33418b80c70182 0xccc04c8aff1416 0xa0c022826d0da6) (w 0x30f2136c3bb051e 0x9fc2ca80c11122 0x110407780f101da 0x14ac02286e51566))) (q (q (w 0x224c1dd82830d96 0x2acc59a827e81e3 0x1b2c295852d0a62 0x1694022839b0722) (w 0xeec147828301e2 0x23c02686da81e3 0x2a22026c28301e2 0x2641b188a10962)) (q (w 0xa0c022804d0666 0x87c411404d84da 0x3c63128585186e 0xed42c38b670c69) (w 0x9fc1c8839b01e2 0x210c0228ab30716 0x114065883f05a2 0x1940b2889e81e3)))) (q (q (q (w 0x2404780b90196 0xeec147828301e2 0xa32078c04d008a 0x2e941a4830d10d2) (w 0x3c404c83631416 0x1141dd826d009a 0x3102026c28f0506 0x10e402640f1843a)) (q (w 0xc8414b891682cb 0x594026843b0716 0x9a4137837e84db 0x9b602280c704da) (w 0x231a147c3c90089 0x9b44088297916e 0x10ec14780cb0dca 0x20bc0268283008a))) (q (q (w 0xe642db426d82ca 0xa3e022826d079e 0xa3c1ddc7cf0d29 0x9fc141850709f2) (w 0x33421d80cb108e 0xba147c045009a 0x169620582a7132e 0x16de00680111061)) (q (w 0x32c13a85a5051d 0xf3c1cb8395018e 0xa44022804d04da 0xa0c0b285b7105e) (w 0xe2c18883ba84db 0x141c27c843b108e 0xe54066827f060a 0x16dc417826d0f02))))) (q (q (q (q (w 0x1140b2804d0506 0xa3e0498a0c84db 0x1174182c2990519 0x27f44ff83490296) (w 0x1b843dc83990792 0xe402d80c10432 0xa3c35580cd1512 0x2641998045009a)) (q (w 0xa3e0b2826d0506 0x2641a483c70f71 0x9b414782ff051a 0xa0c022804d02ca) (w 0x234a0b2c43d009b 0x20cc168426d84ba 0x227429182b1007a 0x10fc1c5838d15e6))) (q (q (w 0x11406580c7009a 0xa0c21f8296851f 0xa3c4088297809a 0x20bc02283cf0196) (w 0xb460b282830b6e 0x4dc11e884f0e21 0x67c3b98833042e 0xed426f43bb887e)) (q (w 0xe4427f84f91602 0x1a5410e80450732 0x1341418ab30776 0x594022839b0732) (w 0x29fc1dd43c785a2 0xf1c1b98405102a 0xe5c1ca839b04ea 0x13402282d10732)))) (q (q (q (w 0xa0c0b285b7105e 0xe2a168c04d086e 0x33041c643c7862e 0x11406584df887e) (w 0x1340b282d10d56 0x3dc10741658506 0x1ae413a81d301fa 0xe541e483490502)) (q (w 0x3340638165072e 0x134022809915fe 0x264a0b2c2d10666 0x9d414084050ce6) (w 0x96c1cc8397072a 0x5941b18ba5117a 0x596168804d008a 0xeb2168c4370099))) (q (q (w 0x148e1b187ed057a 0x2a242d2c03b0719 0x1aac1e683cb0962 0x2640b28283008a) (w 0x2a1c48b44b18666 0xb441c682b50196 0xf2c2588165008a 0x13421e8165008a)) (q (w 0xff40e480b88963 0x2d2c260846b09be 0xe2c184829f052a 0xf34065828f052e) (w 0x13414180450eee 0xf2c25882d102ca 0x13421e8165008a 0x2584465875c809b)))))) (q (q (q (q (q (w 0x1fca0b2c781008a 0xabc1e2428384ba 0x19443088274851f 0x16ca14bc36306c2) (w 0x17842f3857f1122 0x9f413a42d1809a 0x11ae18a87470fda 0x2032258c17f16e9)) (q (w 0x22ac2e645b7935a 0x1bf6349824c8da7 0x15fc2b0821f0ef1 0x13428385e70bca) (w 0x114066827f0182 0x15641f3853a8e23 0x32c0608507041a 0x1c6e02280cd04fe))) (q (q (w 0x32c38d820d0aad 0x1b4c02280cd04fe 0x19401087110d26 0x32c06085070172) (w 0xcf402280cd04fe 0x23e421d88b70f92 0x1b4e02283650fda 0xf7c20b843b0315)) (q (w 0x32c36980f701f6 0x62e02286e5019a 0xab429584930a5d 0x8437e8710882f) (w 0x110c35680b909be 0x32c1b2850709f2 0x124e02280cd04fe 0xe3418b805f082d)))) (q (q (q (w 0x124c21f87c90172 0xcf44fa4417869a 0x105c49d87c08927 0x1141ad87ed0926) (w 0x30e43f044178dca 0x3dc07d864b0a9a 0x1340c5841701fa 0x114066827f0196)) (q (w 0xc543a389f48317 0x2ac42ea418b8316 0xf9c2c44417809a 0x14b2249c5070ca6) (w 0x34008861307ce 0x141c24987fd000e 0xf9e022839b0732 0xf9c249cab304fd))) (q (q (w 0xa5c1b2892303c2 0x105c022835b072e 0x28dc10d418b8316 0x16343f0853a86cb) (w 0x62c1e7804487cf 0x87c58e8ab8882f 0x194c2c4894509bf 0xe6c13a83db07c2)) (q (w 0x105c1c88397072a 0x2acc13f804509fe 0xcba20bc18b04b6 0x96c20b83990dce) (w 0x16220c5c18b008a 0x112197c65309be 0x207c486441788c2 0x1140c5882f1076))))) (q (q (q (q (w 0x1b4e1da862489bf 0x207c1e7894709bd 0x1140c5882f1076 0x32c3f085588317) (w 0x1342f381dd008a 0x31c4ce875289bf 0x1bf602680450a0e 0x9fa388c6710b22)) (q (w 0x3342b6854d12a6 0x153602280c70196 0x14ea0d3c091034d 0x13fc524855915a6) (w 0x207c235832e8e37 0xe441cb83950736 0x2acc20b83cf04fe 0x62c3ea804509fe))) (q (q (w 0xa0c3fe838c865f 0xcbc0c587d5008a 0x153421c864a865f 0xcbe0c5832f0ca2) (w 0x18442dc84390cfd 0x1c00680110882 0x1f2c2c4418b8316 0x62c40f85db0ca6)) (q (w 0x3040638923082e 0x11455983cf04fe 0x1f0c05c418b809a 0xf244a3837e88d7) (w 0x62c1978045018e 0x8344aa85ca8317 0x32c3f0883e865f 0x31c066827f133a)))) (q (q (q (w 0x18d22a6c04d008a 0x1f84421467f8da6 0x161c1da85848da7 0x238c14085368b0b) (w 0xd8413583150ce6 0x8343a04747808a 0x1c6c27f832f1572 0x10ec02280cb0182)) (q (w 0xf9a197cab304fe 0x267419783e78dfa 0x11406580c1009a 0x173a197cab304fe) (w 0x2acc13f843b041a 0x834341866a841b 0x1c6c28384f9065e 0x3041c8804d133a))) (q (q (w 0x1d1c559827f0196 0x31c1b08417079e 0x105c388818b008a 0x2acc13f818b06c2) (w 0x21020c5c0450182 0x2acc13f84f90876 0x9fc4ce86d2841b 0x20fc106804d1566)) (q (w 0x31c4ce80cb0316 0x134559827f008a 0x8361c283ce8317 0x932197ca050171) (w 0x141c27c804d133a 0x110416180cb08fe 0x31c066827f0316 0x87c4fc418b808a)))))))) (q (q (q (q (q (q (q (w 0x19cc12d8a1e882f 0x210c512883c8d07 0x10dc34185850cfe 0x33413f80c109f2) (w 0x8f44c846d3808a 0x121410280f301da 0x23ac5478a990982 0xc5445481a704b6)) (q (w 0x33406380c1009a 0xe5c1ca8ba50da6 0x1b4e1c880450792 0x9fc27f8bef0981) (w 0x210a27fc045019a 0x87c27f840b1376 0x161441f867f04ea 0xe545d286d31076))) (q (q (w 0x13e41c883c9072e 0x9fc06580c10a0e 0x17521cbc045019a 0x13fe02685d7076a) (w 0xed62b383b50ad1 0xed4369c1db0ea5 0x9fc28384ff018e 0x1140608585019a)) (q (w 0x1141cb88bd0cfe 0x1dc413f43978316 0x11d2388c045019a 0x1c6e2628867100e) (w 0x177c2f084271455 0x13438881d703b6 0x1c4602280cd04fe 0x11fc388878d0bcd)))) (q (q (q (w 0x1341e489230872 0x33413f80cb018e 0x62c02284410586 0x8143a64711872e) (w 0x1d2a3a0c0fd01ee 0xe5c38887478dca 0x11406380cd0e82 0x27e21cbc04d0316)) (q (w 0x2f2c27f83b5043a 0x141c27c8bc7117a 0x11406380cd04fe 0x1c6a388c3970316) (w 0x31c06683c90dae 0x62c240804d008a 0x1c443a38711072e 0x31c0c5804d0e82))) (q (q (w 0x16821cbc045019a 0x2a8c22146d7918a 0x26542028429012e 0x1d044c9825b103e) (w 0xe641ca86d7019a 0x13402280c70792 0x19fc20b84fe8daf 0x141c27c86d70b0a)) (q (w 0xe64491827f0182 0x62c02280c7019a 0x1cc3c84417872e 0xdb40ed838b063a) (w 0x22f41e784ff076a 0x62c28384f9082e 0x114066827f018e 0x24041684397872e))))) (q (q (q (q (w 0x13e421c844108fe 0x9fc06580c10a0e 0x248c1cb82c3019a 0xb460228399018e) (w 0x1343a0826d0719 0xf3c1cb80cd018e 0x62e022818b05a2 0x122c2d088a309e5)) (q (w 0x1140c5804d0f02 0x5c45e7818a85a3 0x1b944a88780872f 0xed6022818b0796) (w 0x3041da86fd0b19 0x1bf42c443b5808a 0xed602280c1076a 0xbfc3c0881f12a1))) (q (q (w 0xed430986530cd6 0xd0a1dac18b008a 0x33413f4417852a 0xf9a1dac045076a) (w 0x31c060804d133a 0xed422280450196 0x137c33843e78926 0xed624983b507ce)) (q (w 0xc54186852302c9 0xe6437286e70716 0x5960c58045076a 0x11417787d5103d) (w 0xc3416643b58316 0xba43ea82750fda 0xed40c5804505de 0x207c5c989a6859b)))) (q (q (q (w 0x96c5d2818b0732 0xc221dac04506c6 0x23ac1c489ab086e 0x2e94166825b0316) (w 0x1141b183b50196 0x163436985728713 0x134283866b0bc2 0x96c499827487cf)) (q (w 0x62c4d38389061a 0x1ddc0228363174a 0x1b8a1c4c165076a 0x1234102811f0d16) (w 0xc2448a829f1696 0xe344d582b1007a 0x2acc02680b70682 0xb44065877707ae))) (q (q (w 0x62c1c4838b175a 0xd8c5d282cd04b6 0x11fe0b283b5008a 0x11fc249c8090719) (w 0x32c1c482d1150e 0x96c16683b5175a 0x1140b28363174a 0x182c13a41658316)) (q (w 0x2dac0c542cd8c96 0xe2601d80b885a3 0x1e5c29a8831013a 0x13402280c70626) (w 0x1e04168853302ca 0x62c417883b008a 0x153442143b582ca 0x14e21dac165076a)))))) (q (q (q (q (q (w 0xb44167447f872e 0x15c2167c18b076a 0x1f0c1c442d188fe 0xad41dac2b10713) (w 0x13402283cb071a 0xf9a0b2c1650316 0x33413f80c105ea 0xf9e0b2818b008a)) (q (w 0x141c1cb87530a75 0x15445b3858a872f 0xbdc16881db072e 0x114066827f0182) (w 0xb461f381650316 0xb442a08b670afd 0x9fc06082f7009a 0x5940c58045019a))) (q (q (w 0x257c2bc42d187ce 0xf9c16885e70ab2 0x59417b80cd04fe 0x1360c5804d008a) (w 0xba417a82ef1269 0x1b9416786e70316 0x1340b280450732 0x1da022c045018e)) (q (w 0x25c476404d80da 0x62e24e85de82cb 0x142213fc045124d 0x1a4c2e842cf808a) (w 0x144c285866a85a3 0x8c00f834885d3 0x142c286866885ef 0x188c24c861a872f)))) (q (q (q (w 0x174425385f287cf 0xd2417b828c88ff 0x311a26fc0990d56 0x1141df44f3808a) (w 0x62e0c58662877f 0x27ea27cc0971409 0x10344cb44ff808a 0x186c25385d48a0f)) (q (w 0x195425385de8a13 0x14ce5d2880c8a47 0x14d628685110bed 0xfbe26083ef08e5) (w 0x14ee32b84a70bc1 0x332a174c2e90ce1 0x145c311454d8092 0x1fa42fb45858bd6))) (q (q (w 0x114340458d8e66 0x19fe04d891a8caf 0x1a0628c851d0bed 0x188a369c4a70bb1) (w 0x1b3a36bc6170a2a 0x145c2fe46fd86c2 0x150a388c72b0ce2 0x1cce33b872b962e)) (q (w 0xba23a3c2411379 0x103461442e9872e 0x111c2bc439794fe 0x19ae2fe866b0bce) (w 0x1366213850d09b1 0x153e2a781030a81 0x85c0cd81330ee9 0x1aa43ef474b8432))))) (q (q (q (q (w 0x1b4e369863a8eaf 0x1d7630b850f0c49 0x67c5b0810b039d 0x1dc60b68c628ec7) (w 0x17f21e0c0450781 0x39229ac5351286 0x11bc29947738272 0xc9c4574777915e)) (q (w 0x2ffc32243278646 0xbac567477995ba 0x12c23c6c22b14a6 0x2c8463f44b1830a) (w 0x1274251866c8f23 0x178c24b85e48f2f 0x24c07247b38f2e 0xcd23e5c1d5147e))) (q (q (w 0x1141e14335808a 0x1d8602287608787 0xcea19cc0450671 0x11419b433b808a) (w 0xb1e02282c6866f 0xb12164c0450591 0x11416542c5808a 0x1cfe022873e8597)) (q (w 0x241a3f0c0451421 0x11456447e9808a 0x5602280148fdf 0x36a3f9c04511fd) (w 0x11403c40db808a 0x1ff60228ac480f3 0x2b1a403c0451361 0x1144e1480b808a)))) (q (q (q (w 0x20560228c70901b 0x8ea411c04510e9 0x114444423b808a 0x20c60228896905f) (w 0x1aa06fc04501bd 0x114009406b808a 0x12be02284ae8027 0x19ba022c04511d1)) (q (w 0x1464287866712c6 0x20f606685f89077 0x20fe1cc866f0a22 0x131427681b112c9) (w 0x10b413a848b10ce 0x2106307864f0856 0xd8c45e8995103d 0x210e307864f0c62))) (q (q (w 0x2106245884109d1 0x116c423c40d11f9 0x258c07a840d03fe 0x214e4b8838a88b7) (w 0x11641e788bd06da 0x117243ac83f0876 0x22263c08a731786 0x2106135836d1081)) (q (w 0x29cc444851f1021 0x19bc41f88751082 0x183c06685f90a22 0x98411b451f8c9e) (w 0x12042158275046f 0x11ca130c6e7108a 0x14442f6483f85a6 0x14442bc48418c6a))))))) (q (q (q (q (q (w 0x14442f948758ac6 0x13dc19a48898cba 0x2b8428882589123 0x10e406688411122) (w 0xd3441f830b086e 0x20fe1b9826106c6 0x224632985110be1 0x225e30985110bd1)) (q (w 0xce244dc30b0669 0x22ae27b88a380fe 0x225a462c10317e9 0xc2c46148c7819a) (w 0x1742461c4f7066a 0x1174469c8ab1632 0x210428882591186 0x179c2488bea9187))) (q (q (w 0xd344618ae11156 0xf843c080c11082 0x231c40880cd10ea 0xd8c21b84390876) (w 0xf841b9826106ee 0x20fc25e84b9090a 0x2e943728a72907f 0x14442f5483f907e)) (q (w 0xc2c19d48758c4a 0x20fc1b683ce9187 0x231c22a84c0918f 0x147c41f836d0906) (w 0x2096412845c907f 0x1172288c5110cc9 0x19960798125086a 0x2543eec2910fb9)))) (q (q (q (w 0x5c15348c78132 0x1f7200bc0b90046 0x8144638017197e 0x10dc33280cb018e) (w 0x130426484850872 0x207c1b982ff0816 0x20fc28f88971122 0x20fc1cc80cd002f)) (q (w 0x29cc4ac83ce8a3f 0xce23eec6e5174a 0xaa4163483f89ee 0x22ae13c88aa918f) (w 0x167a474c0471095 0x29c44be81f90266 0x622479c63514d2 0x29c44be81f90e02))) (q (q (w 0x2e0a0c4ca690456 0xb2247ec1bb087a 0xd245968b7f04ee 0x23f431080890186) (w 0x199c3cb8ba306d6 0x2e0c21f85cb086e 0x6d459542778376 0xf023cbc8d5184a)) (q (w 0x8743a348ff8722 0x6d60da82049203 0x15d406484470bf1 0x2e0c21f85cb04ee) (w 0x10fc03c49078376 0x14144838b7f1217 0x241e47e81bb1706 0x1882486c8d90c81))))) (q (q (q (q (w 0x33432088fd11b2 0xb1c154838c9237 0x246c1c888fd0c42 0x241c47e80c9165a) (w 0x1414223890a91fb 0x23f42fc81bb1706 0x2e0a13bc2770aea 0x9dc33381bb086e)) (q (w 0x1d241cc88bc84ef 0xbe44a548fd886e 0x10b447e82f985fe 0x193c39681eb12ca) (w 0x1d241b185070c1e 0x23f613b85e3086e 0xbd43c0830d11d5 0x23f44ca860f0c9e))) (q (q (w 0x210c21b874906c6 0x10dc32c84a511fa 0x193c36785b69087 0x1d1c48545b78c1e) (w 0xc942cc84de91d7 0x183c32786b11176 0x178c04c83471086 0x22ee3a4836304ee)) (q (w 0x1fec59687f30c41 0x22ec45e85b70196 0x199c3a483630132 0x16de13b85e31086) (w 0x1fc41fa8c230499 0x32c2fc855502e2 0xd8c04c8349019a 0x210c333850509ee)))) (q (q (q (w 0xfd62db82770bc6 0x253a3f8c0cb0aa9 0x1fee0b8850509ee 0x4042e58b7f02a5) (w 0x5c43fd81d3140e 0x155413b85e30a0a 0x199c065883d0ff7 0x163a45dc5b71086)) (q (w 0xff247ec21f0182 0xa2e20389a10516 0xf5c06789e50396 0x2dfc3a388fd0cde) (w 0xfd42db84f70c9e 0x5c404a808f0a52 0x32c2aa88430cce 0x242c13b85e31176))) (q (q (w 0x10f441e85b70a0a 0x10dc33340cf8b6e 0x17e4647817107eb 0x9dc2f184f701be) (w 0x15d22dbc7f1019e 0x14142db80c70d1a 0x33c06f85f90cda 0x33e13b85e309ee)) (q (w 0x2f9a0cac195169d 0x28fc0e9816703ea 0x722dbc09b021e 0x1040b380690392) (w 0x7ac0fb8965026a 0x193c13b85e30b6e 0x3b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,74962256289190918019350625),(10,98531217821736868208263240),(11,76171514199761563503566962),(13,126455515504777),(14,22747317913808598102524041888346655855845030420594),(20,1035937327380496551),(21,9039895505146307911820),(24,4706014259679983407852216439144582),(34,111059265134680),(38,954879131560116373),(53,74961887142613322904313953),(60,11677450286),(65,38219645824560841782241852097319927830),(69,100616656593031),(79,116010826260627),(84,16980263069),(86,7416487435122425118868),(89,121508719665298),(103,133056007430258),(104,1139547609419415733),(106,118211594018951),(107,9298240000218438680622),(109,68725986951197),(111,136352395354240),(113,873790146729820294),(114,873792345753075846),(115,873796743799586950),(116,124804368777350),(117,8486331036855090684078),(118,873791246241448070),(119,873793445264703622),(120,851250702679670831),(127,1026919682631073959),(138,9335147001364501561538),(139,1035923583082487942),(140,55012618834602977764950150),(141,1035927981531652230),(144,139102986346675),(150,128103306305670),(157,95669055742090),(163,76473708765688919074701489),(171,869295345544585383),(172,118209849516179),(178,14430101639),(189,8929021365024385925136),(192,8892357563211104788625),(196,1139547607875846319),(197,136351656632426),(202,968375087236817043),(208,12282314899),(210,1089971177462849682),(211,133605160050835),(214,1117019166458519654),(217,14429921343),(218,9039769388963176186008),(230,101167352111251),(236,8486511180284925698087),(239,15369437304),(242,67707446605564675520987184),(243,1117019163707392119),(244,12416393279),(247,869298643609649198),(253,9187406391946964574286),(259,1139544862318100657),(260,1116998273120780440),(261,1116994424628682904),(262,1013428677575835851),(272,869295894897729693),(273,510089329938044392780948045871),(283,16376553667),(284,133605428486346),(285,869295341987176495),(290,100617327558790),(298,7084360467906450227263),(300,8486466157489234174016),(301,14497276099),(304,76473745663681218024734920),(305,163355310700935027896652610293898863460406),(306,133053792870464),(310,9187505493132019622091),(315,133048893849655),(317,1094493471136735379),(318,1094493471136932041),(319,576527830633398327),(321,8412728726839155613899),(322,1040450275608486038),(325,5050891987919620723782104919621766),(326,1035941177416278150),(327,133055269953675),(328,1035945575865442438),(329,16309108883),(331,8302012232500166361208),(337,9150593986187239162008),(338,118209782366271),(344,113263389532298),(347,1026942225639629000),(351,1135040163111460976),(354,43985767317574),(355,43985767317518),(356,43985767284750),(357,43435675926542),(358,1080980472493310064),(359,70376932425790),(360,9150449851754151936057),(361,1974499),(363,564568365914393531758394146960),(370,16308846739),(372,138555110064257),(373,1139544862250991793),(374,8412670175645416308881),(376,1139543211977146575),(377,3837386685927263756335),(379,118761685377159),(380,626472924403067048164572405954),(381,8412728724089973784721),(382,8892357580805304238225),(384,138553498493024),(386,1049465170840576134),(393,14765695123),(398,1089988771796639890),(399,1121529913046376658),(403,69521389057112788866498754),(407,873796743531151494),(408,7932964743438674804800),(410,531473140380483654),(411,531473140380483606),(412,531473140380385302),(413,531472590289027094),(421,74961665925842512922214550),(431,8412692696941886718105),(434,14429864111),(439,8412728726838417309849),(440,9187505488733100589209),(442,626470808745917169124538679442),(446,1117015867454570648),(448,819754099772031030),(452,963881932902563979),(459,75264524637600868633862318),(463,1089971177462775954),(469,626470506071704371203474423965),(470,9335169527061367455961),(472,74962255829776474208657425),(473,62128917250127),(474,7896134317234737037464),(475,873781350636798086),(477,76171292793794483692429468),(478,4722875446808652931120),(479,70375254491224),(480,70375254491216),(481,70375254458448),(482,133055269912715),(483,14765711507),(490,1117027414004367540),(491,1982691),(492,544999333096251417),(498,4353900032388126924879),(499,1117019165250478158),(500,132504104665261),(501,4353949574183386660902),(503,75264635376620353927921863),(506,133056410042480),(509,1040449725516800150),(516,8486470663288824971407),(521,1117024664621465800),(522,1080992019110232232),(523,972895731106586825),(524,131957033476281),(528,1135041812513890484),(532,128107534688406),(535,1085495067303846033),(536,1139531665762648237),(537,131957301805228),(538,138554371711148),(547,508942495712141337),(557,1121529364297031849),(560,139103322177744),(563,11745280135),(564,16980287676),(565,963870386017124491),(566,1116998823144915064),(575,1035933479626268736),(579,1139544311555875029),(580,9335147007960497430700),(583,9335169527061702738093),(584,1135041810500346035),(585,68917073743777711963930774),(586,1135043461982617780),(597,120897009716031642428686390),(599,2596450523211174855419866108117039),(600,8892357570357997478059),(601,118209782341771),(602,4464643554371925901368),(603,133055269658763),(607,1121502422369697965),(619,37783470306985980824371256),(620,4612235521361185693788),(621,118209782341695),(622,824254399387959443),(623,8486475169637231820983),(633,74960485185556822413017150),(636,968380584526274698),(639,576514084792033297),(641,14161174670),(643,1121528812863414441),(644,1035941176207663182),(648,138547123011649),(655,1121528813466951794),(656,3285319),(657,126456051982442),(658,1121529913046393045),(659,1035908187906162790),(660,1089951383434608754),(661,1080944184179867760),(662,702641815480746012),(663,1116972981198831736),(664,80273610948714),(665,9187577558973267247304),(666,138554572800129),(667,1884387),(669,1080990366620901488),(670,1859759),(674,544971292731129894),(678,3800385093794521276433),(679,8486322008206566809616),(686,684627416971264024),(701,136355885244595),(705,508960089509019662),(706,1117005970171502670),(710,136355549544577),(713,9335061413178090127504),(714,783706608773414958),(715,819735405792378934),(716,8412728724089973891266),(717,136355885326525),(718,927821796849270862),(719,963869287847886934),(720,9187577545776375971992),(721,1008886590141939808),(722,14765121675),(723,4464621029226963206169),(724,436896997308817433),(725,36876591452328371157786706),(726,1013422079767593006),(727,74960559017599351705911430),(728,1135006073687965820),(736,544997681681260569),(795,1859783),(811,74962256181087484129321052),(818,76171219011321789555351721),(821,76171181937668212806090799),(825,133605160050886),(826,8264925050529462878257),(827,1080969473349263407),(828,1026942225639678146),(829,9335061413176882151563),(830,576496490189807633),(831,972895730502393991),(832,131954281291873),(833,73450766964290252902662348),(834,9150593986187708997784),(835,8264798949191549976654),(836,72542338402951824741023856),(837,833262149740863630),(839,508963937799643153),(840,8855473062466563088465),(841,1116998270905163831),(842,1089988770185797766),(843,4464621029225755320337),(844,3800308532600855978026),(845,623994321104969183787613618223),(846,138548666654744),(847,136354878636151),(848,127008090284167),(849,136353804632183),(850,136354878374007),(851,11946811535),(852,1094481374092542086),(853,14429905038),(854,1080959577744744497),(855,109962371203209),(856,118211527385238),(857,13557530771),(858,133605831139506),(859,76473487377709849090875538),(860,1040450275608158358),(861,139104596893867),(862,995401079087431744),(863,1121523864993988761),(864,103914385932352),(865,963850593868234838),(866,1080977169931051089),(867,864791193812328511),(868,138553499058305),(869,1134987379708313724),(870,864771402066083904),(871,9335079445721964413122),(872,9334926295292053635206),(873,1035951071812313184),(874,16980238541),(875,1117015866715676750),(876,64685169152709573679104142),(877,8486326528305781694598),(878,16980197533),(879,105565330718783),(880,8486326530506415587462),(881,72544109484054730486694054),(882,1802435),(883,16980418780),(884,963875885588340800),(885,9150548936445525671993),(886,1135024766056366199),(887,1139536064882999490),(888,9150593984536427307062),(889,9187573042176412975271),(890,9150593972441799458873),(891,13892968598),(892,11946811531),(893,7896075762191498395694),(894,76472970819354333613318338),(895,563016481593065532),(896,16980418748),(897,1139547611231617208),(898,76171514204247570341306537),(899,133606032556210),(900,16309330098),(901,16980123826),(902,73147612721771813257617496),(903,864771402401169472),(904,138555109671041),(905,78624410157102),(906,7932924192900087103622),(907,139104597278893),(908,11745280139),(909,616567893005251421378190950552),(910,105565331505215),(911,864791193610469439),(912,1008911881861857343),(913,1116998272918937664),(914,1117015865104982112),(915,1089988770453708864),(916,1139547611231699122),(917,475412501027287136226008105008),(918,76473745654665222408388792),(919,1117010363989803073),(920,1139547611231748312),(921,4868253717377428188883566316748847),(922,9187528005075795230806),(923,138555109933185),(924,136355549806721),(925,136354475802753),(926,1117015865105063990),(927,563014832325402686),(928,1121522214183026840),(929,1134992875118403645),(930,1008869545362612320),(931,576522879072960559),(932,133056343752823),(933,1094500066394497192),(934,16711983288),(935,101167351931027),(936,9150548926544216793134),(937,562985691710423069),(938,11745304711),(939,1094481373756997766),(940,824256598411174023),(941,12617965715),(942,1135030265225158734),(943,1089974476198731910),(944,62128917250065),(945,75264598429086809742213289),(946,8412683687543608770754),(947,134706416558269),(948,6604483882421530288226),(949,626470808413911805144608137351),(950,138554371571884),(951,1515701),(952,37783101309056311812956207),(953,873794546454118534),(954,1026919683100868776),(955,41377150588619933961616214087945437363),(956,138554573062273),(957,1040456872678277270),(958,1117010361103884343),(959,1116998267818156087),(960,8892357587952331268290),(961,106115221528747),(962,38690238463192243689455676),(963,4612194984015663169596),(964,12953460906),(965,4464503913093844484121),(966,76473708774696118665003160),(967,851250702679785528),(968,76473745663674068514472104),(969,1135030265091539100),(970,864786796167815192),(971,76171514204273961841918163),(972,1654877),(973,100614844530774),(974,100615448510550),(975,873799495061913738),(976,3800421136337515962385),(977,13624557707),(978,139100167717002),(979,8966153548354129412230),(980,133055269912722),(981,1049465171377447046),(982,133605831139509),(983,1035947225669755014),(984,35667111987164711735410735),(985,136355683680375),(986,118209782268051),(987,14430060691),(988,8486493184035741163654),(989,3800308532600855977998),(990,8412683683694915371161),(991,139104060407989),(992,76473708765686722736128212),(993,963870386017198219),(994,1103514963975757970),(995,1085473625686335657),(996,1720525),(997,532372856547274895651708911754),(998,6604465837232668205094),(999,851250702679785520),(1000,8265073695708331311247),(1001,537330963897042314827213799568),(1002,195),(1003,113812071145615),(1004,1085491220020134095),(1005,113809252540462),(1006,1121528813467697368),(1007,11946803338),(1008,68727597850686),(1009,139104597278913),(1010,116010221985935),(1011,120960037830830),(1012,576527828351696951),(1013,626464157735033522699033706552),(1014,8412728726839155589314),(1015,563017031751745598),(1017,972895727078998095),(1018,136904567431383),(1019,968389382498336903),(1020,16309215434),(1021,4908915114647068470241528504000577),(1022,66526963761232),(1023,563012083009585200),(1024,123709488251030),(1025,864787345521631296),(1026,8412710711340798935190),(1027,544997683828563985),(1028,564568668109027016408521334934),(1029,576523981403381822),(1030,68725987049560),(1031,1139547611231699127),(1032,9187505493132019597506),(1033,13893197974),(1034,74961001559291693955293276),(1035,1116998273120706712),(1036,9002983991055238496320),(1037,936862535705477262),(1038,133051108515864),(1039,1026944424931295426),(1040,968379483135492160),(1041,549504033309073470),(1042,4888645092303967519637040748986520),(1043,9298280542513307254996),(1044,133602945056918),(1045,4169243409676329164814),(1046,529881862313000388621442007054),(1047,436892599530430478),(1048,576529478290440221),(1049,16308953258),(1050,12953428138),(1051,4722875449006467973137),(1052,873801694085243014),(1053,9187568525928710422625),(1055,581012736281460758),(1056,1135024766727495766),(1058,1139547611231781084),(1059,1121528812863496361),(1060,4353868498943659786262),(1061,463918595744325646),(1062,1121530462131003561),(1063,9039899997201130422428),(1064,1080990368030638219),(1065,1089992070465749166),(1066,8966027447013330837638),(1067,1121502422369714342),(1068,133605160050838),(1069,133605831188693),(1070,16309305557),(1071,9039931532844889342146),(1072,67624327675960),(1073,139104597319868),(1074,1121530462063894697),(1075,136905573990569),(1076,623997044361353740367232049351),(1077,133605831098551),(1078,1094500068206502035),(1079,1121520016703504534),(1080,873801694084939910),(1081,544971293200973880),(1082,1135020368680984654),(1083,116009685147786),(1084,8486470648443270488198),(1085,1035943925054292115),(1086,14430036103),(1087,9187564044322335940742),(1088,139104664240317),(1089,121502545150015),(1090,134156727894199),(1091,133053122207883),(1092,1135033562820517990),(1093,133056343007334),(1094,1080963977804906559),(1095,1089974476333301906),(1096,138553834602625),(1097,14765645963),(1098,133055269429387),(1099,138551552901249),(1100,824251651682672790),(1101,950324398467506246),(1102,14161395859),(1103,100616455241875),(1104,13892763787),(1105,4353827965996116664345),(1106,8301998703555248275590),(1107,14563877006),(1108,133605160050823),(1109,38991658108215576318369817),(1110,1139547611231748280),(1111,69521204589670402503540930),(1112,1139544862318100653),(1113,4169450602749730758703),(1114,9187505493132019581122),(1115,14765629579),(1116,1040450275608486035),(1118,1121520017039089872),(1119,14429569159),(1120,8486331036855090659496),(1121,950324398400258070),(1122,4353895502396998934550),(1123,111605799575566),(1124,972895730904776839),(1125,130307229155533),(1126,824256049930616982),(1127,869295345343209638),(1128,76473745663674070997852354),(1129,2709853633304242275571395871649178191812624409),(1130,1121530463808970968),(1131,9187564034979104710865),(1132,62128917282895),(1133,133605831123122),(1134,1080992019110232231),(1135,623997044361407791257462669479),(1136,1139544311824048267),(1137,9298276039463033012434),(1138,4722911454162846187545),(1139,73148129617964379789705419),(1140,644071377401937999),(1141,8522972284932885823548),(1142,13892763783),(1143,968369587530244159),(1144,1080969475363045439),(1145,75263528346765710664368214),(1146,12953469085),(1147,76473561164708137047490754),(1148,9335169527061703000269),(1149,544971293200973849),(1151,121504625598544),(1152,851250705901035567),(1153,1121530462130938039),(1154,1121523315305160857),(1156,626472924513747514806054297794),(1157,15502655534),(1158,8929233000671700811855),(1159,436896998114123801),(1160,16308994231),(1161,76473708765688919074701484),(1162,1139544862251253964),(1163,8929215041255417430220),(1164,106115221553325),(1166,1121530463204548777),(1167,95669055742095),(1170,968387729405665423),(1172,810743601982406702),(1173,101167352135827),(1174,133603012305043),(1175,9187505488733838868674),(1176,139104060408001),(1177,14765662413),(1178,626472924366137526820678467778),(1179,76473745663681218561597640),(1180,1121529912979284173),(1181,15906603213),(1182,963870387493060671),(1183,8966153548904489402536),(1184,824254399454986286),(1186,134156727894231),(1187,14765727957),(1188,133605830877365),(1189,76473745632148872733720770),(1190,133603012305062),(1192,14765711573),(1197,508960090381344785),(1198,76473708738656327737770163),(1200,9335169527061367455956),(1201,139104932995265),(1202,1089970077414260850),(1203,111058258501711),(1204,1139544311555612853),(1205,130305953980587),(1206,968374534997680271),(1207,508960090112909329),(1208,1089988771796639918),(1209,9335079428127026675880),(1210,16242221179),(1211,8412584591307564245127),(1212,564559297937638673671957897362),(1213,846778446986461247),(1214,16980123818),(1215,1121502422705299632),(1216,833236304170303548),(1217,1139544862318362829),(1219,1139516820946346134),(1220,1135043461982617789),(1221,1089975025887764626),(1222,133053122166930),(1223,1040450275608289415),(1225,76171514204269013838307544),(1226,9298280542513911234761),(1227,1121523865061089449),(1228,1067478468093370536),(1230,1116992773347090489),(1231,1121523315238166681),(1233,616564265785070719723181252782),(1234,139104932823221),(1236,123709353738286),(1239,436899746691932177),(1241,133605830877331),(1242,62266837853094002279137414),(1243,576514084456497177),(1244,125358352974024),(1245,4722875425365827223569),(1247,1482922),(1248,16308994195),(1250,97318457401482),(1251,16979935389),(1252,10268860558),(1254,1777877),(1255,112163810566294),(1256,14094549130),(1257,113259832303754),(1258,576514084523597841),(1259,133603280724138),(1260,136905506963637),(1261,869298644146520118),(1262,5132024102818842691042497226948744),(1263,1139536064144801986),(1264,12617916589),(1265,1103514961828012178),(1266,1139536062332600459),(1267,14564368594),(1269,9335169527061367193780),(1270,14429839495),(1271,864790096045736000),(1272,1099011912761753775),(1273,8265082710607321956496),(1275,118209245241482),(1276,4722659250934311739417),(1278,9298023808193931870364),(1279,9298023808193931911324),(1281,100616723816599),(1282,873796744135131270),(1283,1040432681274695830),(1284,131956832059439),(1285,8486470663288824971398),(1287,118207634554904),(1289,968391031765778567),(1290,15906341037),(1291,16979959978),(1292,1089977224910946450),(1293,100615448510488),(1294,115460466196618),(1296,436897547668676625),(1297,1139544858761191562),(1300,123153557643360),(1302,968389380350853254),(1303,14161363091),(1304,1139544861244334261),(1305,55919534564749182701256838),(1306,1008906383766847551),(1307,14429839531),(1308,113261711351946),(1309,105565330948159),(1310,968374534997622918),(1311,968374537145409671),(1312,1121502422503882858),(1313,71637267540893617756922050),(1314,1139547611231781052),(1317,4464634536725028732953),(1319,133605092352139),(1320,819750799357239312),(1321,1139544862250991788),(1322,139104328556725),(1323,103366241108115),(1324,1035933479626129471),(1325,7084369478404239851583),(1326,864791193677455376),(1327,4353868498392762753046),(1328,6494042137350181625991),(1329,788223404620783751),(1330,9187577558973266985127),(1331,1008923428546789520),(1332,139101174431920),(1333,139104932954293),(1334,53332488683585),(1335,436899747228819481),(1337,72846193360509896266252482),(1338,436884902144081976),(1340,623997044361407791257462661287),(1342,117660696969302),(1343,1121523865061171383),(1344,7158165463545855164550),(1345,138548129783824),(1346,1117015867252736089),(1347,1080981022584717456),(1348,6752183951195412414550),(1349,123709152665739),(1350,869298094524981415),(1351,70428415467721786926940354),(1352,1008923974476578905),(1353,8929233021562488823895),(1354,1139516820946280621),(1355,4722875449006535221265),(1356,1121514518809747640),(1357,97868280291471),(1359,35667112144808293027143702),(1360,35667554911710304667295782),(1361,873801693548175494),(1362,873798944500670602),(1363,963875885588070463),(1364,1720413),(1365,8892199938323725557814),(1366,8855364996965891448886),(1367,8412728729038313152706),(1370,563012083009683516),(1371,62126769504303),(1372,4612235521359776063548),(1373,4464548950739855573017),(1374,16980533461),(1376,576496490122706969),(1377,4353895520541424107599),(1381,131957301805227),(1382,1117027411990945981),(1384,9298276039463032750258),(1386,74960522106096258035064984),(1387,869294791224598582),(1388,563003285641355293),(1389,1089988771393454218),(1391,869298094457921712),(1392,9298194954321929101383),(1393,103916131229846),(1394,75264635363083714307678375),(1395,133602945056915),(1396,10067517579),(1398,36573806464478319221088278),(1399,31133418919791602168225814),(1401,8855450582408893153424),(1402,1099011915244781735),(1403,7158165463547801387146),(1404,1121523863249158325),(1405,8265069165717538734161),(1406,1116991675178483832),(1407,13087727702),(1409,16309362903),(1410,139100503261331),(1411,56826339641450344322777230),(1412,1121528811319910573),(1413,12953510069),(1414,1080963428250927248),(1415,139104395952301),(1416,76171477315263022549581993),(1417,139104060448956),(1418,1040455772025438313),(1419,4612194984014454849553),(1420,8966153548904489427118),(1424,124806650757288),(1425,1026921332368310440),(1426,69520355917831526730317998),(1427,8412526040113757872262),(1428,106115221545133),(1429,1135041812513841332),(1430,8929151952371149840465),(1432,1121502422705234089),(1433,563012082338488349),(1434,4612194984015327404061),(1435,1026921331764297885),(1436,133603280740522),(1437,4612122915424226746393),(1438,133603012305031),(1439,8412544060559849742471),(1440,4612194984014454988817),(1442,134156727804079),(1443,9335174029558261653676),(1444,101167351849095),(1445,136903225057464),(1446,95669055742099),(1448,1040432681274720431),(1449,8523422683936205406358),(1450,869295895166189739),(1451,16980418785),(1452,9187568552321285021865),(1453,968375087236694151),(1454,9298280542513306992820),(1455,9298280542513239957673),(1456,1121521114201645228),(1457,16980025522),(1458,133605092581515),(1460,936862535504150679),(1463,134156727468179),(1464,98967590600810),(1465,12617900205),(1466,1026919682631098536),(1468,927840490828922958),(1469,8486430115490425069607),(1470,8929233005619100483672),(1472,139104597409985),(1473,133056343490679),(1475,1008905284121591904),(1476,1035926881885814886),(1477,9150620988537844391975),(1478,8264704362053429502014),(1479,133605965357206),(1480,133606300901577),(1481,133605092892873),(1482,100067236323391),(1483,139104530219189),(1485,299617156619161784526542594073),(1486,1121523315305357481),(1487,1103505066894467201),(1488,7158165463547801428106),(1489,133055269232695),(1490,16711983320),(1491,138555110088899),(1493,134156727763127),(1495,124806113878154),(1497,101712409403439),(1499,1094498966614499475),(1500,529896674458371435459724976214),(1502,4612194984015662907421),(1503,1121530463808970936),(1504,1121529912375124149),(1506,136904835883177),(1508,117659489140822),(1509,1139547611231649980),(1510,9335174027911947329752),(1512,1089998668676251814),(1513,139104060121269),(1514,136355683942519),(1516,121503618965583),(1517,103916131229862),(1518,355820107844632593),(1519,4722911454162846187575),(1521,138554572234864),(1522,806210858115325990),(1524,8117414164281381068948),(1525,1135012671294685340),(1526,16913416315),(1528,1121515067961442473),(1529,12953518253),(1533,1135007169910759478),(1534,1135041811104325811),(1536,126456051982423),(1537,553978492321456153),(1538,75264635291046463315312792),(1539,6715299469142836846608),(1540,544997681681326127),(1541,133054732394574),(1542,9150404794861318774800),(1543,614073270923579871696358178863),(1545,7600923328665922953231),(1547,136355683197048),(1548,1008911881324986431),(1550,74961665822238822651060287),(1552,1008923977161121878),(1554,1121528813870317752),(1555,1094501715393568937),(1556,75264524637588223578980520),(1557,1103507265045233832),(1558,1139547609419653304),(1559,1117025762320244814),(1560,76171514087164425457295539),(1561,4464575972337149952047),(1562,16308994229),(1565,126458199982199),(1567,1121530463137374361),(1568,576496490458251311),(1569,1080962878159519856),(1570,9335174031211085889705),(1572,1121529913448792245),(1573,1026919682966642856),(1574,1049464069583937707),(1575,126456051982451),(1576,873798945037435014),(1577,133055269265494),(1578,1139543762806513837),(1580,869262905857409130),(1582,1139544862251032757),(1583,1094498966950027442),(1585,4612194984015663063088),(1587,9297969755651815989363),(1588,1139543209829400749),(1589,1117024661198004336),(1590,1035927980054863896),(1591,9150512885652569923662),(1593,1139547609419407541),(1594,9298275991627162722397),(1595,9298086840441269624910),(1596,9298122867041077305433),(1597,1117024663345487984),(1598,6789212565475876470904),(1601,5132066197314019215469570044534936),(1602,873798944500596874),(1603,8855401009271242760281),(1604,4612194984015662809105),(1607,136355684073591),(1608,1116971880411979792),(1610,8929151952371149709393),(1611,1026924081415815336),(1612,72544072590572630381633702),(1614,1117024656970113136),(1615,1080990362393010288),(1616,1090003066655006832),(1617,1089997567486255182),(1619,16443474133),(1623,119310837670039),(1624,9187564043225643098295),(1627,7895909108658951888924),(1628,1080990368768385136),(1629,8523269561548874596490),(1630,4612231017210728382493),(1631,16309215382),(1633,76171219011314642461261996),(1635,9150512881256066572303),(1636,12617703571),(1637,463901001410535438),(1638,468430992672743503),(1639,3800466176182080118798),(1640,1089988767366897803),(1641,8117499738722420277382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217a2dbc09b1191 0x1a3626484c50816 0x6bc3f8ca9512c9 0x74c50381d114f2) (w 0x190427b823b00f2 0x178c0f88505019e 0x10fc3a4483d84ee 0x13dc11d890a9087)) (q (w 0x17e428280cf0c82 0x5ea42fc2770bc6 0x1e40dc897f0ec2 0x178c27b85f90476) (w 0x33c320850504ee 0x1fc4210417b869a 0xd9c20a84c302f6 0x8ec03c885f0e92))) (q (q (w 0x1414067864109ee 0x178c2fc81f1088a 0x41441e417b84ee 0x13dc11d807903a6) (w 0x7c428280cf0c82 0x111404c82770bc6 0x9dc2f185f91206 0x13dc11d80791086)) (q (w 0x17e428280cf0c82 0x74a3f8c2770bc6 0x4143a4883d8132 0x7c43f8817b10be) (w 0x13dc2fc823b00f2 0x33c32082770bc6 0x37c2fc417b8a0a 0x5ec13b85e309ee)))) (q (q (q (w 0x1fc621d866682f7 0x17e411d807902f6 0x9dc2f1850509ee 0x59a0bdc0cf0c82) (w 0x1d22421c1391406 0x9dc2f1843f0132 0x193c4f28a7890bf 0x41421f81d10876)) (q (w 0x9dc2f1885f03a6 0x38c04f8a2c9177 0x10fc3a4810f1176 0x178c42f81d30c1e) (w 0x10a420a485f84ee 0x232610e8a749177 0x259447ec23316e5 0x178c42f81f503d6))) (q (q (w 0x14143a9490384ee 0x110464a475382f6 0x5d400e490780ce 0x190416e89070aaa) (w 0x259421f8749019e 0x178c42f81f503d6 0x51405a401d84ee 0x724186816700ee)) (q (w 0x4d400483490686 0x9ac43441c98086 0xfc15781c9051a 0xf0c1e0834d0722) (w 0x33c32084f70c9e 0x1d4c2c780430002 0x19bc09a843f0e92 0x25940eb81f71206))))) (q (q (q (q (w 0x178c42f81f503d6 0x7602d801d04ee 0x84a09ac1710ccd 0x4d42aa41c9833a) (w 0x72429480530876 0x934124821d0266 0x25940eb850509ee 0x178c42f81f503d6)) (q (w 0x7600e817b04ee 0x33c32085051191 0x14e42f81d702f6 0x13dc1268169160d) (w 0x178c42f81d70a0a 0x14c00e817b04ee 0x7d40f589650266 0x7613b85e310be))) (q (q (w 0x7600e843f191d 0xf0c16f843d0c41 0x14e067864109ee 0x2643188a930e92) (w 0x9dc2f18087019e 0x178c04c874907ea 0xd54131413584ee 0xb6426f41c986b2)) (q (w 0x279443842638d56 0x754591823310fa 0x323c28383490052 0x74307864f0e92) (w 0x10dc13b85e3026a 0x26541318348851b 0xa3421b8749191e 0x98e13b85e3026a)))) (q (q (q (w 0x1b6c355805d0a51 0x4d400e82770bc6 0x21ec505428d8e92 0x75c33e42d98006) (w 0x13dc4b68b490aaa 0x178c00e85cb02f6 0xb5a1aac8bf04ee 0x14a435588b712da)) (q (w 0x33c21c82d906aa 0x4d400e817b048e 0x24bc1b582770bc6 0x323c1b3860f0c9e) (w 0x98e21b874904c6 0x14a216bc2850c61 0x74c089874f1142 0x9dc2f18a9303ee))) (q (q (w 0xd3416b8135019e 0x4d406786410ec2 0xb5e13185550cce 0x141427b84af0785) (w 0x4d43fd42d989fa 0xb9c16c866d05ae 0x199c06786410aaa 0x5ec00e85cb04c6)) (q (w 0x98c029866685af 0xb7c142862080a7 0x13dc25684af17aa 0x33c32084fd0a0a) (w 0x4d400e85cb02f6 0x14c1a682630cce 0x22cc159801486ab 0x30c2ba83570392)))))) (q (q (q (q (q (w 0x193419984ab0a42 0xb5c1f1817b0c1a 0x14c00e85cb06aa 0x199c067864105be) (w 0x2a4a00ac27704c6 0x540e4c6310186 0x5602982d7019e 0x5431082850391)) (q (w 0x33c16b8053069a 0x16dc1464015826a 0x1d2413b85e3069a 0x1643554053802a) (w 0x1d842aa80150e92 0x199c02982770bc6 0x14e067864104c6 0x132414c88dd03a5))) (q (q (w 0xdac0fb80598692 0x5ec5d980588393 0x1d2464786670b96 0x7409a8263002a) (w 0xf0a00ac2770bc6 0xb7c00a801d869a 0x98c33380530c42 0x56067864109ee)) (q (w 0xb3a029c3ff05e5 0x144c16740598a32 0x4d653f80de819f 0xf0a0bdc2411045) (w 0x1d1a131c2df0a36 0xe644864277843e 0x145441d866c850b 0xa663e880b8851b)))) (q (q (q (w 0x21c3a7871915ed 0x1d6437042b383d2 0xbce1a7881885af 0x2faa1aac3530671) (w 0x2b6a1abc3990736 0xb8c16443e3833a 0xfd603585fa8593 0x744087819d01c5)) (q (w 0xe6c11e40e383a6 0x2422089d28737 0x232a255c08f0e3a 0x2bbc2f944af86fe) (w 0x148638e843f0dbe 0x221c306c44115b5 0x193638e84ab0666 0xcea36fc4410e39))) (q (q (w 0xccc282843f04b2 0x2744185807d0e3a 0xbcc290433b8dbe 0xe2c24083ae85e7) (w 0xd3c23785fb0f92 0x14f429082f310ba 0x2ec06380a50bde 0x4e43e1821b03d2)) (q (w 0x1f4199864d0676 0x2c41c642f38e3a 0x2444470833b847a 0x1b3419983c48a43) (w 0x1b7e17182c68c9b 0x12ac366833319a1 0x1b8617980951066 0x25441984ab0c99))))) (q (q (q (q (w 0xccc147464d85e6 0x25441984ab0d9a 0x1d9c1c5475385e6 0xd3443387598f8a) (w 0x1d4c12c83390666 0x12ac03e83330a0a 0xce617988330432 0x13a43a9c451079d)) (q (w 0x245c3e28af30642 0xabc15683990716 0x17bc06580c1047a 0x13ec19c85fb00d6) (w 0x86425586cd0666 0x25410d81931066 0xce632680f305e6 0x8f41cc83750715))) (q (q (w 0x304c36f47d18182 0xecc2f780cb0a86 0x17ac14585fb06a6 0x10dc21e85b50bee) (w 0x19341548339087e 0xf5c04385630666 0x25410d81cb1066 0x1ccc2f5433985e6)) (q (w 0xd441d9464d8bee 0x193406585ef0dbf 0x21c2b184370bee 0x59c2da85fd0bea) (w 0x72c59b89e513fe 0x86410d85f10672 0xbcc04a86cd0dc2 0xb2a326c5eb0956)))) (q (q (q (w 0x2cec2f780cb1826 0xccc2f5864d04b2 0x16042fe80870ac6 0x27944ff81670b6a) (w 0xfc15481cb166e 0x17c419c8b230292 0x1b3437082190436 0xa3c25582f3012a)) (q (w 0x25436683331066 0x14820a4c2f30956 0xf12165c5371292 0xf4199833988be) (w 0x25425586cd0292 0x3074022458185e6 0x27941cc86bd0ec6 0x213c1dd847509a6))) (q (q (w 0x2444165838d0162 0x4dc2c085f9033e 0x1b340a48139007a 0x17c425582f3012a) (w 0x4fc12a414989f6 0x2444088810b15c6 0x2b6a179c8291066 0x227c3878cd10586)) (q (w 0x2d4c3b789ef0216 0x2e417983330be2 0x18456d43bb8292 0x160600080030957) (w 0x86c0ce8cd101cd 0x1604326c695027e 0x17a417983bb0b03 0xbce0a480b90666))))))) (q (q (q (q (q (q (w 0x2e419985e90b01 0x12ac05c43bb8292 0xccc00180010292 0x218c3e2838a8957) (w 0x334436645818732 0x1cce0fa81d08dc3 0x258415c89cf09b9 0xe341c5831300da)) (q (w 0x17bc060823d0732 0x2b8c4f7873307ea 0x12ac34a86e1033a 0x2e419984fb0776) (w 0xb5a036c2f30292 0x67c414883302be 0x52405c82f300da 0x1b4353871c80db))) (q (q (w 0x1b1c51c81490172 0x1c7437b80b900b6 0xa2a036c14900da 0x47c4f741498216) (w 0x24440e8813f0362 0xb5e0cf88291066 0x1ae44fe80f30051 0xe341e483990692)) (q (w 0x2d24032803b0ebe 0x1aac0e982d70586 0x26415281590662 0x32c06081b309b6) (w 0x166a16bc06d0bda 0xe2c23987ed0992 0x2c0c18a853d055a 0x438c888710aa)))) (q (q (q (w 0x1b1a179ca370432 0x13e405c880100e6 0x6cc2f485f105e6 0x1c7451b821b018e) (w 0xb5e03685ed05ae 0x27f44ff80f30231 0x17ec16885a68233 0x10fc2f980890ac6)) (q (w 0x17bc38e843b0bee 0x1b42f6809905ae 0xc4e468870285e7 0x1b42f6833d0715) (w 0xeec5f887768777 0x464058823114b6 0x10ec22082f30626 0x2a8c44381ab087e))) (q (q (w 0x2dc04b81b30be2 0x1c742f484f90272 0x6ae03685ed0132 0x150c1c58391135d) (w 0x1b1c38f805700e6 0x2e438e82d70bde 0x23fc1c642f38356 0x2d244da803b09f6)) (q (w 0xb8426d82c30bd2 0xcc405c896d0a86 0x17b40d981590356 0xb5c2f782f300da) (w 0xa941b2871c8357 0x1b603685ed0356 0x6ae27b84f508c5 0x22d216bc4390a69))))) (q (q (q (q (w 0x1b244488711112e 0xc4e21d885285e7 0xadc1b6801708be 0x14d444882f306e6) (w 0xade364871106c6 0x17d2179c5030639 0x264c3ee43318a22 0x5c15b845f1122)) (q (w 0xeee36487110a6a 0xf4c1dd83ff1999 0x21d421b88890662 0x14d400b884105ae) (w 0xf3a16bc6c90e22 0x22bc40f8a7311ae 0x117c4ca8439086e 0x1c4415b82d7002e))) (q (q (w 0x1b2429a8891112e 0x27bc28e8b86802f 0x18fc28d85ee856f 0x3ec15b42d78d02) (w 0x17a2198c0fd01ee 0xada1ddc6030a3a 0x5c53584eb0466 0x1cec178858c88c7)) (q (w 0x4fc5ba42f1802e 0x12ae26281b110ce 0x17ca26ec40d08c5 0x17d2275c63b0a3a) (w 0x27ba27cc63d0a3a 0x1f64288cc430a36 0x131438b81b1056e 0x122c1ce84ed10ce)))) (q (q (q (w 0x1b942cc4535802e 0x10e416b8399079e 0x14d600b8ba50a6a 0x1a06320851d0bf1) (w 0xb5a178c53505e1 0x27ba29ac58d06e6 0x204235ccafd0a2e 0x163416b83990dce)) (q (w 0xbc412e82ab0872 0xe641c642ab802e 0xaac00b82d705e3 0x145c36642ab8872) (w 0x17a413a46c98a5e 0x1b86166851b0be2 0x17b20d5c3d30355 0x147430b46e78e5e))) (q (q (w 0x4ea28ec2ab0bd6 0x138448b46f7896e 0x12dc51147118902 0x1c4448b84e70432) (w 0x12de00b82ab0e76 0x1c4425b889b08e5 0xd34155801709ee 0x308413c82d30e76)) (q (w 0x147416b843709d6 0x1cec48e8462896f 0x3cc37b821888c7 0xada388c2d70876) (w 0x245c272871113c2 0x5c53584630902 0x117425b873b0556 0x9ac1508367096e)))))) (q (q (q (q (q (w 0x12de16b873b04d2 0xeec19886ef0fcd 0x1da400b82d70876 0x120413a868107a6) (w 0x13dc27a847b0916 0xeec198873b002e 0xb5c27c843709d6 0x114c2314711896e)) (q (w 0x1172231c2d708ae 0x137616b873b09ba 0x137421589cd04e9 0x5c25b871108c6) (w 0x118e16b83bb0662 0x19e416b894705f9 0x12de19883bb08c6 0x13e4185847b0b55))) (q (q (w 0x13dc27a838709d2 0x1a0418382bd13e6 0xb5c1558a6704c2 0x13ac130c73b002e) (w 0x19e416b84b7086e 0x118c14e83310776 0xc1e02382c6857b 0x145c32d86071021)) (q (w 0x1b221c3c2bd0be6 0x118e003800d0022 0xaf225bcc13058d 0x1fc2e843cd879a) (w 0x1fc2f244dd8ac6 0x181e26e85170aee 0x245a168c99d05a1 0x5c3f686c98732)))) (q (q (q (w 0x1c4623182ab057a 0x3f407b80fb0d71 0x1cbe1d488f88e3f 0x1d8e2f285170ba1) (w 0x5c38f872f0e21 0x5a388c2bd139a 0xd8c4e682ab0d92 0xc4a3b4c2bd0e22)) (q (w 0xd8c3b480170752 0xc4e4e682bd0e22 0x147c4e68b0306fd 0xa8415e831308be) (w 0x17ca388c2bd018e 0xaf23b4c65b0a2e 0x1eec3b14777818e 0x61c1558c130ed2))) (q (q (w 0x1efc27781450d72 0x13ec21d8079002e 0x1c4421b845d02d2 0xc4c22f851f079a) (w 0x49408e883d057a 0x147c27781450d72 0xc4c3df82bd08be 0xf34388845d002e)) (q (w 0x1b9c12c88d28f77 0xaac3bb85630f76 0x49421d8437069a 0x147c27781450d72) (w 0xc4c3df82bd08be 0xf34388845d002e 0x2c645c581528eef 0x4943bb8517198e))))) (q (q (q (q (w 0x51403c86b9030e 0x117421b843b02d2 0x13ec3df84ef0e22 0x147c1e680170556) (w 0x54e15e831308be 0xd344558437070d 0x1b9c3b182ab0b0a 0x147c231871f0fda)) (q (w 0x15dc15e831308be 0x147c231871f06de 0xe1e15e831308be 0x9e419a830b10d5) (w 0xe1c21b82d30ed2 0xaac2c2834d09ee 0x54c21587ed0dce 0x147c231871f002e))) (q (q (w 0xcd615e831308be 0x145c1558259107d 0x20a408487a6870f 0x181c00b89690d72) (w 0x10dc169838700fa 0xdbc216834d066a 0x54c21587ed0dce 0x147c231871f002e)) (q (w 0x10ec15e831308be 0x54e15e80170732 0x1b8400b83a90719 0xaf42c6836d0a6a) (w 0x2114429431382a6 0xd8c0a683130572 0x14d437080170752 0x54c15e858d06da)))) (q (q (q (w 0xc743f282f28627 0xe341c582b9108a 0xd8c27d831300f2 0x16341b686e10752) (w 0x5c0a982bd0a6a 0x17ac28d861e82a7 0xf434542bd8556 0x123404c82b1040a)) (q (w 0x2d2c26083491006 0x5c0a982ab062e 0xc4e14a829f056a 0xb74189830705e5) (w 0x1cc41548a87018e 0x32c15a8309053e 0x16340a983cf0556 0x5c16b83990716))) (q (q (w 0xc1c25b8078860f 0xb7415584fb0552 0x5c1cc80cb079e 0xe641c682d702a6) (w 0x1442183c2d7002e 0x5c4d284ed0466 0x123451843138b1a 0x192c04c8492866b)) (q (w 0xb5c183851b02a6 0xdbc063820486df 0x5c2c682d7066a 0xe1e473838c86df) (w 0x144438b848106de 0x5c2c682ab066a 0xcd616b8153079e 0xcd45a589330611)))))))) (q (q (q (q (q (q (q (w 0x192c17d858d0556 0x182c16b8153079e 0x1b8a17dc3070a36 0x47c1eb803d1466) (w 0xa7c5a5852b024a 0x24405b8097052a 0xad440482cd0132 0x219c24082ab071a)) (q (w 0xf3c325858d002e 0xc1c28d82d702a6 0x219c240838705f6 0xf3c2c682ab05f6) (w 0xad600b82d702a6 0xad424588670625 0xe642c68153002e 0x130215ac01705ae))) (q (q (w 0xe2a166c8d5151e 0x5c39d82d78732 0xc2c1e5838a85f7 0xc1e00b815308c2) (w 0x5c5cf8bd30995 0xf44e8430982a6 0xc4e1c782330432 0xcd6004803d073d)) (q (w 0xc4c15b850713a2 0x1cc41558309071e 0xcc41c586ef0816 0xbec0a983070776) (w 0x2f3400b82b50616 0xeec1c586ef0816 0xc2c17d83070662 0xc1e15a8153002e)))) (q (q (q (w 0xc4c19a8507056d 0x1bbc20587310556 0x5c0a983bb0662 0x102c184873b0716) (w 0xac41dd83310dde 0xad439d838b0742 0x2f341c782ab002e 0x5c1c586ef0816)) (q (w 0xcc439d82b502a6 0x11ec0d543138776 0x13e421b84c109d6 0x1cec0a987310d02) (w 0xf9461041ab802e 0x13ac186868107a6 0x102c2018275126e 0x10ac27c81ab07fe))) (q (q (w 0x1cec18382b509ee 0xc4c00b83bb0662 0x11ec2d584f88357 0x24dc27589830d02) (w 0x102c201894b0dde 0xcc439d84f709ea 0x11721b7c0170776 0x10dc0a284eb04c2)) (q (w 0x9a41d0842f09de 0x2641024261802e 0x245c1a484c90f7a 0x13bc0a2845d052a) (w 0xc240a987310556 0x9844a5826b01e6 0xcc41dd873b002e 0x22744f187de84c3))))) (q (q (q (q (w 0xadc28383350876 0x1cc42748261071a 0xc4c1b7830902a6 0x5c0d582b5060e) (w 0x19fc07342618e76 0x223c10b850713ca 0x132444e897109ca 0xa56398843b0982)) (q (w 0xdbc13086ef073a 0x54c00b83130356 0xcc439d8307056a 0xe643ee41ab8776) (w 0xad40d5801702a6 0xc9422884e884c3 0xe6417d83cf14e6 0xad4130871f08c6))) (q (q (w 0x6ae0d5801702a6 0xf3a130c39914e5 0x5c30c85ff05f2 0xaac2c2851d02a6) (w 0xf3c22881ab057a 0x54c0d582bd0a3a 0x54c1cc851c82a7 0xb3c00bc0170356)) (q (w 0x6ae25282ce82a7 0x1e2155ca290c81 0x90416742b58e3a 0x22c215ec5bb056f) (w 0x31cc5bc82f98466 0x19f42a342fb8a0e 0x328c21d82bc860f 0x120460582fb0902)))) (q (q (q (w 0x5c21b85eb05f6 0xbe40fd42bd8872 0xaf438184810e36 0x8fc16741fb8872) (w 0xaf42ea85090bd6 0xaf600b84370872 0xaf429b81fb1815 0xb3a0fdc4370872)) (q (w 0x8cc21842bd8a1a 0xbee3ff863485f3 0xefa184c6a3059d 0x12a42ef43138722) (w 0x6c457c43318c5a 0x18d41198a4486df 0x6321c3c425084e 0x18520c6c0f501f2))) (q (q (w 0x111c2b4439f887a 0x4ec48f846a8753 0x15241c388368777 0x31c31783310776) (w 0x10f430a84370196 0x8643518c3b09ee 0x18d21e5c5d71746 0x1ffc1c88425108a)) (q (w 0x185416f88d91166 0x10dc317843d0662 0x175c5d186a31876 0xf2e0a683cb0c4e) (w 0xf2c28284f70f9d 0xf3617383c08797 0xe1c31a8a6b0b3d 0x11241c3c425084e)))))) (q (q (q (q (q (w 0xf4e1ff84070e6a 0x30ec28283cb1215 0xf960fc8c488797 0x22b43768c6314f9) (w 0x185421b862f03fe 0xf2c2f686a3087a 0x100e61d85d71746 0xe1c06488370a91)) (q (w 0x18bc21e86150806 0x1a8c61d84f7086e 0xf2c2f685d71746 0x1a8c61d84f707a6) (w 0x18b42eb8ba3094e 0x17b406485488797 0x10dc317816d02de 0x30ec1e5850500f2))) (q (q (w 0x13221e5cc3b087e 0x3920dac4c1036a 0x7e412b43d38636 0x18d426784228807) (w 0x111410a8a530262 0xf440cd848501f2 0x3d44ec862d070e 0xe1e26782ce842b)) (q (w 0x8bc00b8aa70c6a 0xf2c3168215044a 0xf4626782bc842b 0x17b2211c22b0c6a) (w 0x18b421180170e8e 0x87421f893d0b7a 0x120452944238796 0x18b42678635085f)))) (q (q (q (w 0x2a9c0798445059e 0x10c621183cb002e 0x18b42a48b17073d 0x95c31a81690306) (w 0x101c21881ff115a 0xf2c1e841838846 0x1aec10c439f927a 0x18b41cf86350902)) (q (w 0x8540c1859f0846 0xf2c1674183887e 0x60c3198513042b 0x15221cfc62d099e) (w 0x3243138569100e 0xe7c55380cd018a 0xe7e0c186330c6a 0x12d2211c43f1279))) (q (q (w 0x189c542878d08f6 0x175c06680c50efa 0xe7c0c186330796 0x312c10c439f888a) (w 0x108c55b890a8863 0x60c1cf86eb0bda 0x1b0c47f88928307 0x12430a80b9010a)) (q (w 0x2724061854905ce 0x11c2de85d70752 0x24c431a439f8a32 0x112c1c88393084a) (w 0x15240b782e70782 0x146405f85870192 0x5be2de839f0bda 0x15a21cfc3710e05))))) (q (q (q (q (w 0x5b400b80c71582 0x189c1d4c0cd0bda 0x5be2de85d702de 0x175c2f6816d1995) (w 0x108e0b780c90b7a 0x20b2224c0cd002d 0x175c081816f0846 0x175a0b7c5bd127a)) (q (w 0x1621d4c5bd0752 0x60c49e83cb18a6 0xea4313816f0c56 0x5be0d78c5c80b3) (w 0x1bac0ed839f0ad1 0x17b431485d70c02 0xe6446c8626873f 0x1cc0d243a98722))) (q (q (w 0x3342d386268847 0x85649e821488c3 0x29f2231cc53059d 0x1df4525448b8a32) (w 0x294c23d848d0c66 0x33431380c50ad2 0x1bec0b9859f05f6 0x534222816902ee)) (q (w 0x3242a482e70c5a 0xf3217dc0cd0c4e 0x292a245c48b0726 0x18cc3c6849388f6) (w 0x75c245863511e6 0x2fc2c3844504ae 0x3242a480c50ad2 0x16417d80cd0c4e)))) (q (q (q (w 0x2ee431a42fb8bae 0x2cc43a5448b8456 0x1df423044b78c52 0x12dc31980c50ad2) (w 0x1640c1862b0bae 0x2cc42468c4a88c3 0x18d45428a530312 0x11846298b8d0786)) (q (w 0x4cc22283cb0c52 0x152417380c50432 0x33431385190192 0x2dd217dc2fb00b2) (w 0x294c0d789131662 0x122c31344618266 0xbee17d862d019a 0x1faa245c0f9168d))) (q (q (w 0x87422086150752 0x133c31a85ed0492 0x60c3158401059e 0xbec00b8aa708c6) (w 0x24520c1c0590796 0x120442284b79276 0x110430a83a909d7 0x18d422281830c66)) (q (w 0x2a9c23182cf099e 0x1641e582fb002e 0xe7c1d084ea80b3 0x18d402c81d70dd6) (w 0xf2c1678463099e 0xbec5538017088a 0x145453e40598c5a 0xbee02c8bc88307))))))) (q (q (q (q (q (q (w 0xe7e5df84211849 0x8521d4c1dd10e5 0x29f210acc5305f6 0x18ca210c0170a1e) (w 0x108431a89630306 0x85400b80590c5e 0x95c0fe83ba8307 0x16431781850456)) (q (w 0x18bc2cf843b12fa 0x13fc30a41fd80b2 0x152431385150872 0x24c406c80dd0722) (w 0x18cc2168c690416 0x36602c862f12c6 0x3640fe819b16c5 0x311437540d98306))) (q (q (w 0x60c02c862f03ae 0x1f3410b40dd81b2 0x2a9c1e585d703fb 0x40c2cf80dd0f1e) (w 0x10dc169862b172e 0x18bc2eb82fb0b7a 0x2a9c00b818300b2 0x7f206ec0d90bda)) (q (w 0x1bac21b862b0206 0x10b421d8a450b7a 0xf2c2eb80dd0466 0x2a9c0c180590c5e) (w 0xe1c31640d981b2 0x36431a84210796 0x18bc21d893c81b3 0x85a02cc0d900b2)))) (q (q (q (w 0x3660cd82d318be 0x258206ec6fd0759 0xe3418682b10572 0x6920c1c39913a2) (w 0x20c20fec317062a 0x8562f3820b8a1e 0x11dc17dc59b0715 0xf2e3ff85e6875b)) (q (w 0x209a210cb0d04ad 0x4a231c429171e 0x182c41c44eb887e 0x8cc62144f9821e) (w 0x142608284f9045e 0x41462181b10d11 0x3284167450d821e 0x193405c42bf857e))) (q (q (w 0x5c41982bf09b6 0x182c2868227027e 0x13e42848111021e 0x674233852a857f) (w 0xafe15f81d50e32 0x14aa233ca551225 0xafc04780950df2 0xba227cc2bf038e)) (q (w 0x1f42174c0df0456 0x514284c3c5055a 0x13ac02d863f02ce 0x5c04c80950f3e) (w 0x68427c860b05d2 0x67c15f81cb0326 0x2a92174c2190436 0xafc305850d8272))))) (q (q (q (q (w 0x26c29542e985d2 0x182c5d045118126 0x2b9228bc4f9057e 0x84c4f288df0372) (w 0xafc32581cb020a 0x10fc41982e909f2 0x130a28ec5170272 0x51462181270eb2)) (q (w 0x73c0b381930432 0x26402d88330a3a 0x2417484f9057e 0x19b215fc5170272) (w 0xba62f185f91812 0x10d227cc3151705 0x2faa21ac14b09ce 0x153228bc2310466))) (q (q (w 0x89456f451d82d6 0x18e451a810b0016 0x14d61a988a28a3f 0x54a2a3c49f0029) (w 0xd3c1df454d802a 0x2444e89d08ad3 0x161e1a783b28b0b 0x16365c0823b13c5)) (q (w 0xef22d3c235042d 0xeca1dec16d09ea 0x151c16745ab869a 0x9ac1508c308baf) (w 0x64c0cf8b5d082a 0x181e5ac8c28882b 0x3012319c7450c75 0xc84262464d97fa)))) (q (q (q (w 0x1ffa340cb2b063a 0x128400a468982da 0x2d540b346b9859e 0x50409d46e192f2) (w 0x25412246e380d2 0x2ff40158490848b 0x67434089e68057 0x67c0e381930132)) (q (w 0x1bae120806c8dcf 0x2a2c1bd46fb859e 0x21c373800d04ea 0x264205819d0d02) (w 0x64c3a68b5d048a 0x1912373c19f038e 0x21c070471198f2 0x64c1cf843b0c0e))) (q (q (w 0xaa38bc1c7033e 0x1a2015c2310086 0x604025804108aa 0x1dd40008087025a) (w 0x1bec4d440418326 0x124401580410e2e 0x5c5f686e7098a 0x103430387490eea)) (q (w 0x64c0cf8b5d073e 0x2640e3874d0876 0x213c1c5402b848a 0x1064b18219138e) (w 0x1f1402082110d29 0x2794079840d0986 0x67c3a680990056 0x91400081c7033a)))))) (q (q (q (q (q (w 0x106643863e8057 0x71c0c98bf30ee9 0x2dc37084428087 0x72c0e38193033a) (w 0x10c0a4802b001a 0x67c1eb82450002 0x164c5ae40438132 0x172a0a4c12702f2)) (q (w 0xe7e33385f902f6 0xa3c0e3874d0085 0x10e122819f0132 0x10141c5881f0c99) (w 0xa2c4f28b5d0d02 0x64c0ce874d10a2 0x3400081cb038e 0xf141eb80870056))) (q (q (w 0x9140cf8099051e 0x1dd43e881488517 0x1d341458843028a 0x33441e282ad0086) (w 0x26404386950422 0x71c0c9819d033e 0x10e01582450002 0x10fc0b381270829)) (q (w 0x64c0cf8b5d00b6 0x4e401581cb038e 0xdb4616402b848a 0x1b1457d863e824f) (w 0x9160008cd28293 0xa2e0fa840d16b9 0xa2c0e98b5314f1 0x64c0cf877503ea)))) (q (q (q (w 0x125c167428b8086 0x1156319846486db 0x119636b89630eb9 0x2dd2248c1f5184d) (w 0xe2a2c9c11f0ede 0x1ffc3124607875e 0x5cc1298b790916 0x187430f816902ee)) (q (w 0x8fc0c4806c8c67 0x193463b83c08c9b 0x1b1405f84fb0c66 0x1b406686170192) (w 0x31bc1e14633847e 0x32427d86c50c66 0x1b406280cd0c2e 0x18ce220843b047e))) (q (q (w 0x61410b819b1251 0x35a326c17f04a6 0x90c340c0cd0872 0x90c2dd823f00da) (w 0x132462682188d8b 0x17340d9825701a2 0xd341a88359127a 0x16fc5ca855f0b86)) (q (w 0x1722068c22b019a 0x1b864b186d78ec2 0x8ac10c84b1028d 0x85c1898120828f) (w 0x170c27d86e1028e 0x3342df80c90a7e 0x8ac0d9825701a2 0x51c32686d6828f))))) (q (q (q (q (w 0x32429f81b304ae 0x34411580cd0b7e 0x193424982ea828f 0x25ec53443138456) (w 0x2e542af81e10626 0x1b411580cd0b7e 0xc4e0dd8243047e 0xc4c2e688831795)) (q (w 0x34411580cd0b7e 0x90c0dd823f00da 0x1bdc4bd878281a3 0x8ac0a380d10432) (w 0x90c03686330d8a 0x2e2068c1bb047e 0x3ac0ce80430fb6 0x8ac21e81f112fe))) (q (q (w 0x1a520a3c4fb01be 0x1f6c05c86ab012a 0xc4e2dd8217033a 0x56433d806101cd) (w 0x23bc0d982a50d56 0x250414c449380da 0x51c2dc8493051e 0x1ccc03585cc828f)) (q (w 0x2e403087db033a 0x51c0f4808716a6 0x8d41dc85c309f6 0xc4c11782331252) (w 0x1aac2c041478b76 0xa6610b819d0fb6 0x1aac189c28f1281 0x124e0ce87db0172)))) (q (q (q (w 0x86c48f83130171 0xa641198493054a 0x51e2dd81470b7e 0x1f7c14cc03d0a41) (w 0x4fc0cf8b63087a 0x16ec488822b1066 0x117c1474147828e 0x16cc4a080990627)) (q (w 0xf421e82ca8927 0x172c4198911027e 0xb2e2d989410926 0x1734035810b113d) (w 0x3040078c190e66 0x2b8c10d8beb027e 0x1843ed8871033a 0x13ec16588a10172))) (q (q (w 0x1a042d985b90b86 0x3442d985bb028e 0x224c33c82da801f 0x132441987af007a) (w 0x147c5c3812316ba 0x94c1158227044a 0x180c0f884ad03be 0x85c27d80df019a)) (q (w 0x2dc06686170b46 0x23c04c8043039e 0x13ec06f81f1012a 0x2d240ce8686828f) (w 0x51c05c80cd03a2 0x8ec27d80df03e2 0xf2a0a3c6eb09f6 0x27142f0897d15ae))))))))) (q (q (q (q (q (q (q (q (w 0x177c12b81691556 0x2aa43c385e08597 0x276c115845b0bce 0x66403982cb043a) (w 0x2406685d90346 0x2437587df0bbe 0x124e128897a8797 0x295a1e5c6eb0796)) (q (w 0x2412b82cb138a 0x1e1417285e28597 0x89c2f3813b0726 0x1794165821d0456) (w 0x140427d80090796 0x2fc2bf80cd0bb2 0x1bac0a380d10926 0x2ef42bf42cb801e))) (q (q (w 0xb9606685d9017e 0x179c17284391119 0x177c375821d0456 0x10e44ad85e085cb) (w 0x12c61c888928797 0x12c406483cb0a81 0x1bac06685d90b2e 0x3c0a385d50596)) (q (w 0x271410c42cb81a2 0xb2c00082e504ae 0x34437585d50926 0x17520a3c00f028e) (w 0x3460a380d10882 0x51a165c8110991 0x2a6c0a342e58882 0x17c2ce819d03aa)))) (q (q (q (w 0x3440a382e50172 0xf2c38980b88797 0x185a1e5c147029a 0x51402184eb0a12) (w 0x20e410d825317b6 0x17fc27d81670876 0x1c4c09c883309b6 0xf2c04a808f0b3a)) (q (w 0xb940a3814d01a2 0x23c2ce81391406 0x34417283cb012a 0xcfc3d740d1828e) (w 0xb960d78a52828f 0x74459481051645 0x344167433f83a6 0x12c625286268797))) (q (q (w 0x1de2284c48105d5 0x123462e451f819a 0x7c454a8b79091b 0x215c15088dc8a43) (w 0x65e0cb8bc107ca 0x155a150c73701bd 0x14821f2c54b0a2a 0x185c28c80df1662)) (q (w 0x148611582bf0882 0x64423d84d108a9 0x18f417585470c82 0x10f458c80eb0c76) (w 0x8ec0f8897f0c2e 0x148403c822b01be 0x10c4c3445581a2 0x185c29fc43d01d6))))) (q (q (q (q (w 0x1606115897f03e2 0x160428c853f0c3d 0x115439c81f112fe 0x105222ac22b0a42) (w 0x25fc5928b190e0a 0xcf4258452183e2 0x237c09a886b057a 0xa2c39981cf0246)) (q (w 0x14dc2908227170e 0x1d3421e8b0b0c76 0x133c31f82a103e2 0x1e411d86450c7a) (w 0x1e411d86170ef2 0x4d622a877901a2 0x4140878157164d 0x2ca41458157839e))) (q (q (w 0xa840f8874d026a 0x10c0ab413588aa 0x7c43a68b29067e 0xaf60a18b1282af) (w 0x215c19fc04303a5 0x33409a445583e2 0x185423281aa826b 0x186c19e84cf019a)) (q (w 0x10dc312886b0c3a 0x744068843905a6 0x1bcc3a689630516 0x7c409a8b0908aa) (w 0x2d645858b268963 0x11545848b3f0962 0x12c609a81f10e9a 0x31543e38701192d)))) (q (q (q (w 0x12c409a82a10456 0x2b3410b4521819a 0x67c169847511b6 0x4d609a84b10a42) (w 0x117425d82bd15a1 0x11d459c81431896 0xaf60cf80f31182 0x51422e84bb15a1)) (q (w 0x230415e814b0466 0xaf60cf847501e6 0x4ac56884e308b9 0x49623a812503ea) (w 0x117427180c10479 0x4944a680eb0246 0x4d415e821716f2 0x11d421d843701b2))) (q (q (w 0x67c16988db0f02 0x49621c85ff0c32 0xaf60cf8233042d 0x312c22e82fd060d) (w 0x1e400b8b390286 0x17ac30c85ff01a2 0x12ec0eb88db026a 0xb4c15e8ad108ea)) (q (w 0x67c07988c101b2 0xc1e21c84370876 0x8741188c771571 0xaf431284cf060e) (w 0x17ac09286170c3a 0x11d423d81350872 0x1cca092c19f05a6 0xf9c30a8507067a)))))) (q (q (q (q (q (w 0xf2a183c61b094a 0x4945bc8307002e 0x10dc169886b01b2 0xc1e21c8135033e) (w 0x189440788fb0c45 0x18740688307099e 0x85c10e81350bd6 0xc1e0cf843905a6)) (q (w 0x159c0f9808703a1 0x3640928b79060e 0x112092c19f0872 0x4fc6644307807a) (w 0x2c8438343e78342 0x20cc09f85930963 0x138e0d8811f033e 0x394074825f10d5))) (q (q (w 0xf9c5d7886a8a43 0x14fe00481a100e2 0x7440ea84e31221 0x14fe29f84e3833e) (w 0x67c09a80f90a2d 0x27c457a81168a2f 0x3d40dc8bdb046e 0xa6614c88328b03)) (q (w 0x159c24885c10c45 0x1e430f85eb16f2 0x4d4068843f087a 0x160404381250a2e) (w 0x4960cf84e3012a 0x49441982990a41 0x67c09a80950b02 0x244427185170a7e)))) (q (q (q (w 0xa6602188ec824b 0x19fc4cb89e51511 0xccc13a892f0852 0xe3415c84ee8923) (w 0x10c24845178742 0x1ac1554491833a 0x2b2c0008437182e 0xf544f58a2310c6)) (q (w 0x85c0c9821909ea 0x24445f6851708d2 0x414c83e28557 0x145c15584910d2a) (w 0x2fb44ba87d508d2 0x245214cc911042e 0xaae5f686d5194e 0x23e41c58325122d))) (q (q (w 0x48609081a487ab 0x26341f1c03d0f4a 0x11a61c5838d113a 0xe2c1c6889d07c5) (w 0x7ec36a837087c7 0x2fb44b189751816 0xac401e898c83f7 0x24bc14a44918b0a)) (q (w 0x30c2ba42958816 0x2df41e08359192a 0xa54336864109ea 0xe64248838f12e2) (w 0xe441d086ef073a 0x1984307897508d2 0xa5621d843917da 0x1cbc234c7ed14e5))))) (q (q (q (q (w 0x107c41786410732 0x10242aa830d17ba 0x264355804712da 0x27343a9441f8c1e) (w 0xf5636483d509d2 0x1ac15686410732 0x107c56d8001078a 0x19844ba84f50cda)) (q (w 0x302c21b850100f2 0x99421d84390b0a 0x2fb414a82990456 0x1aac5a487b8883f) (w 0x130c3b3838b12e2 0x103428381f5139a 0x8bc1198965083e 0x10ec5f682950532))) (q (q (w 0x11a214ac439086e 0x285c219441f8732 0x1dac22144699596 0x2e4030805f15b6) (w 0x141e0018001012a 0x1e9409d80f90349 0x183228bc0030002 0x141c4c68517146e)) (q (w 0xa544ba8bed04d6 0x13c2283c0030002 0x13d44ef87c50f1e 0x9940ee80030a02) (w 0x25d428386ef1262 0x11a4336860f17da 0x141c3778295126a 0x178c3078bed12ea)))) (q (q (q (w 0x9bc18e838a89e3 0x141c377800309e2 0x13c63078bed12ea 0x145e00185171319) (w 0x28dc4c6459d97da 0x13c62ce84f10006 0x9bc377893b12c1 0xbe44b2459d8c1e)) (q (w 0x38c0c9859d03ea 0x1bbc000809b147e 0x183c5f689750a0e 0xc0008adb09e2) (w 0xc341ba42f98882 0xc14a82750716 0x2fb44ba85070dde 0x74a17cc2f90c1e))) (q (q (w 0x263c08982891932 0xf5c56d809b0886 0x13c40018001052a 0x2fb436a82f985f2) (w 0x9d415582f886eb 0x2fb428386ef06ea 0xaae14a860f12ea 0xf448a857b0435)) (q (w 0xe641c5838d116e 0x13d4480829885f3 0x21321bac2950cce 0x6944b282170ece) (w 0x1bbc234892f14d6 0x4dc37b83e30742 0xf8e3078009131a 0x1bc44e8813071d))))))) (q (q (q (q (q (q (w 0xf8c29487a50b0a 0xa540a682ab12ea 0x1d92037cbed06ea 0xa0437789df116e) (w 0xdd403782e88503 0x1be14a8667048e 0x281435988130b09 0x85c0a6860f0a52)) (q (w 0x2fb403785f90456 0x163432042e98556 0xe34529839909c2 0xba4004803d026e) (w 0x17e4115897d042e 0xa545f684f500de 0x199c1c8828480df 0x10c2bd8914850b))) (q (q (w 0xe3401d868b03a6 0x302c142838b116e 0x279410d81050882 0x25d45f688870272) (w 0x14040378079052a 0x86c0b18502850b 0x1cc280806f00f2 0xaac14285290716)) (q (w 0x2a4c061855485d3 0x198427a8b7d079a 0x19041c882950cce 0xba46298bed0732) (w 0x1404037807913ee 0x1be15582850a52 0x8ac4be8461042d 0xa56425888a850b)))) (q (q (q (w 0x1f12155c33f039d 0x2a041c588b7125e 0x13242618767160a 0xaac0828b3f0246) (w 0x2dc4304897503ea 0x8bc03784d10466 0xf5417c42e997da 0xcfe1e282ad0732)) (q (w 0x1ac21b88eb0cbd 0x140427a833f0c7a 0x41748663043a 0x8ac132806f09a2) (w 0xffc1de433f97da 0xa04085865f17a2 0x25d427a806b086e 0x8bc1198b710c12))) (q (q (w 0x134400082e90cc6 0x2fb4115826500de 0x1cbc186841e80d7 0x18f41cc82f90716) (w 0x2fb4605833f00d6 0x1bc268860912ea 0x1ae280807905d2 0x10e431e843d0025)) (q (w 0x403582450732 0xba403784d109ea 0x2072035cbed160a 0x1ac076808b11ca) (w 0x874304850109ea 0x8cc5b8822b04ca 0x13441748663045e 0x1ae5f68b0500de))))) (q (q (q (q (w 0xcfa122c8fb1039 0xc344ef4281851e 0x2604035433f84d6 0x99410e850109ea) (w 0x2392035cbed0456 0x99410e850109ea 0x2fb417486630456 0x22621bac06f09a2)) (q (w 0x4141ba8571011a 0x13441198b7100d6 0x1ae5f6822f00de 0xa04045874f01d9) (w 0x2dc40f9806b0c12 0x8bc03784d10466 0x874280824517da 0x198c5f6822b04ca))) (q (q (w 0x1ae03784d105d2 0x8ac132821d1805 0x134403585df17da 0xcd4368408b80de) (w 0x145c1c5838d113a 0x14041d48662848b 0x2fb41158265043a 0x1bc268806b0bbe)) (q (w 0x197c220870c8503 0x1bc26884f50876 0xcd63b3824485d3 0xb0c37b85851319) (w 0x182420681fb0d7e 0x2dc4140820300d6 0xba45f6822f0466 0x1bc268808b0ae2)))) (q (q (q (w 0x7ec3a3865e83f7 0x140427a82e900f2 0x2fb41158265043a 0x18f20fdc06f09a2) (w 0x22c2b881fb018e 0x2f7a0fdc06f09a2 0x214076428189ea 0xa52076c0b91392)) (q (w 0x8bc1198b71120a 0x1344045857117da 0x302c0fd834d00de 0xb841a7866318a6) (w 0x31c18b863d18a6 0x14c460589d10aa2 0x11c02f806300ae 0x2dc4304888701da))) (q (q (w 0x1ac5f6822f0466 0x1bc268808b0ae2 0x87414040ed83f6 0x994280806b0bbe) (w 0x2fb403784d10456 0x3b4377824484cb 0x1344304822f00d6 0x9165f6897500de)) (q (w 0x91420883350995 0x182413286630406 0x7ec1a680ed00d6 0x8cc5b8808b0ae2) (w 0x2fb403784d1045e 0x17c04a80b880d7 0x3b603582168117 0x19fa0fdc06b0531)))))) (q (q (q (q (q (w 0xaaa101c275125e 0x862122c10903ea 0x1ac56d8517146e 0xc0008bed03f6) (w 0x85c23486b684cb 0xc13284390503 0x2fb41d0806b03f6 0xa5666480b884cb)) (q (w 0x1344035828f0a62 0xa0214cc26500de 0xe8421c8805113a 0x10e4664828085d3) (w 0x7ec14c844105d2 0x2fb44ba83a100d6 0x24402e85308533 0x1bc268829904ca))) (q (q (w 0x1544415865e85d3 0x11c280804f0872 0x7ec2ef81030532 0x14c2027c06f09a2) (w 0x10f4445804f124a 0xa64132850100f2 0x18c174806f09a2 0x1ac3eb404f8532)) (q (w 0xa64027828f0a62 0x13e03784d104ca 0x221c10b8a390a61 0x9940278585051f) (w 0x1bc268806b03f6 0x222c0818be48533 0x2fb44f18a53086e 0xa6407681a501f2)))) (q (q (q (w 0x994027828f00f2 0x7ec2ef850100d6 0x1a32174c06f09a2 0xe3c1748663125e) (w 0x6a45298491078a 0x3b40d289e301f2 0x13c14782990a62 0x25d45f683a104ca)) (q (w 0x1ac03784d10c12 0x1cc090404f83f6 0x2fb4027838b042e 0xe2a027c1fb00d6) (w 0x85a076c2170846 0x1f8c0768121835e 0x17d40fd806b17da 0x3b603784d1009e))) (q (q (w 0x29a414084531701 0x85c3b78199035e 0x13c2fa81fb00d6 0x13445f680ed0742) (w 0x75c0de419980de 0x4ec4e281031232 0x10f4142888b00f2 0x2435982b10872)) (q (w 0x140410b8191034a 0x3b41d085df09fa 0x25d40fd821917da 0x13c2fa806b0332) (w 0x1602027c06f09a2 0x13c10b81b1167a 0x42c4c0894c80d7 0x2dc410e850109ea))))) (q (q (q (q (w 0x1be2fa804f027e 0x11d41c684e50675 0x1ac027806f0a6e 0x1be3ef803d027e) (w 0x1bcc076c3c90719 0x233c0f68b110c7a 0xf4037822b0476 0x13d409f87df16e2)) (q (w 0x140403c806b009e 0x20ca035c04f1066 0x13c03584e30a1a 0x1ae02789110c12) (w 0x4440d083e70275 0x21dc435853701d2 0xf845ba406f809e 0x42c1fc84751292))) (q (q (w 0x13c488813f129a 0x191407684c881d3 0x13d4115823b159a 0x140403c804f1222) (w 0x252409f833a81db 0x236c49f812301da 0xf4074853708ea 0x24444a6806f0272)) (q (w 0x133c02781d1167a 0x14dc23a888100d6 0x1bc488803d01d2 0x13c59e894d03a2) (w 0x13a035c04f1066 0xf7c4cc406f9066 0x3b62588b7481d3 0x2a1412480450bdd)))) (q (q (q (w 0x148401e838d0732 0x13d41158099011e 0x7d410e81d70a02 0x6c409f80ed03e6) (w 0x13c03780951222 0xf419d419980d6 0x13c488813f154a 0x7d40cc81ed174e)) (q (w 0x24440d8813f01da 0x138c035804f00de 0xd3c25a406b809e 0x6661a6833680df) (w 0x6f629884cf0d95 0x1e20f6c28d002d 0xd6c14b400f801e 0x996240847283f7))) (q (q (w 0x21e2140c465002d 0x90c34c42858006 0xa3e51080d0851b 0x9da14bc0030db5) (w 0x244e942778a36 0xba64d780d08533 0xcfa19ac43b09d5 0x96c457433b84e6)) (q (w 0xdd65d28992867f 0x3421dec25b151d 0x2bb406843c595de 0xe5e6588396879b) (w 0x1992193c26b064d 0x5c1fa412b8256 0xf8e1208c0e87ab 0x13ca120c2410d35)))))))) (q (q (q (q (q (w 0x96c40f43e7802e 0xfd61b3846284b7 0x92a1fcc6d9042d 0x265a125c247002e) (w 0x7d40e983fd195e 0xff6203810b087a 0xc9a0a3c027028d 0x2e94255426784ce)) (q (w 0xffe249871c864f 0x7221f3c06d07cd 0x2fec2ef408d811a 0x101e63c83b28393) (w 0x13c51b8b650fbd 0x6409744118436 0x2e42818b75037a 0x6e425c84bd08f2))) (q (q (w 0x14f40b1815b02c2 0x85c09f87d513e2 0x86c09c804f0e12 0x15e44fc85fc82c3) (w 0x1ac0b083ba883f 0x104410d8217027e 0x4e43aa81bc82c3 0x114c48f88a688a7)) (q (w 0x5841b887c90636 0x86c10b813f0faa 0xc9a0b0c04f0e12 0xe3405d80c5109e) (w 0x58422987df007a 0x58610d8217027e 0xa4c3ef87c9139d 0x584004831b0102)))) (q (q (q (w 0x14f423c4161809e 0x1ac0b083bb009e 0x86c2088217027e 0x19545488a9e8527) (w 0x2b8442443278c3a 0x110419384cf18f2 0x10fc03e84fd0602 0xc6c0de805f0172)) (q (w 0x5841dd82930272 0x4fc035841100b2 0xa4e027821b042e 0x334193c0c117d5) (w 0xeec29e89d90526 0x85c09f804f02c2 0x58603584110436 0x107c26782490be9))) (q (q (w 0xa4e28084f50d26 0x58410b83ad009d 0x3342298292875b 0x87410d81c90fbe) (w 0xc6c0b0806b042e 0xeea149c04f075a 0x1ac1498139018e 0x104410d8217027e)) (q (w 0x198c26786708527 0x13d418387de883f 0x58420f834f0436 0xc04035841100b2) (w 0xc444c489f10526 0x85c3ea8161075a 0x27c40274161809e 0x4bc13484128527))))) (q (q (q (w 0xe34220815b0562 0x13945ba843f0876 0xa4c09c823307c2 0x86c5b1806b0412) (w 0x1c0b082170456 0x9605c8019004a 0x13c0128baf0e51 0x4e40b082170466)) (q (w 0x1ac199809d0436 0x13941c540258172 0x94038847702b7 0x58410b804f0172) (w 0x1f541e989d0804b 0x13c012806300be 0xeea012c21b0272 0x9410b821b0466))) (q (q (w 0x96199816100d6 0x17ec35e834f0089 0x294051870307c6 0xf405c838d0186) (w 0x13d403c87a5123e 0x134c035804f0a02 0x8ac119821d004a 0x82610d8161042e)) (q (w 0x394040831b1439 0x86c10481390eaa 0x96012804f0faa 0x20602f810702cd) (w 0x13b4119822f1641 0x5840ad8216820f 0x9402c831508ee 0x35c06b009e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,11677581358),(9,74962256289190918019350625),(10,16241320050),(11,1572993),(13,126455515504777),(14,119305602342992),(18,11946385495),(20,1035937327380496551),(21,9298280510074157129879),(24,4706014259679983407852216439144582),(32,8855446079355061403737),(33,136901480046743),(34,111059265134680),(38,954879131560116373),(39,1982587),(41,8596646656944328073263),(44,14362787926),(53,1458299),(54,12885426239),(55,4464643554371925893176),(60,11677450286),(64,792729753094529159),(65,38219645824560841782241852097319927830),(69,12282355847),(70,9187559539076192723097),(79,116010826260627),(84,16980263069),(86,7416487435122425118868),(89,121508719665298),(103,549505682912452670),(104,639039),(106,118211594018951),(107,9298240000218438680622),(108,16309428405),(109,68725986951197),(110,5132063721132078142707285182046402),(111,136352395354240),(113,7158165463547801419914),(114,873792345753075846),(115,873796743799586950),(116,130304208887976),(117,8486331036855090684078),(118,8965928365623847772328),(119,873793445264703622),(120,851250702679670831),(127,1026919682631073959),(131,1139544861378838696),(138,9335147001364501561538),(139,1035923583082487942),(140,41874576557865098696580131602163679366),(141,1035927981531652230),(144,16443211957),(146,16308953166),(147,1139547610023633080),(149,9298244502169805332649),(150,128103306305670),(154,12953509966),(157,95669055742090),(163,126458401448087),(164,1080987069696835665),(169,105561304514622),(171,136902151168175),(172,118209849516179),(178,14430101639),(183,1139542660073562291),(189,549504033309073455),(192,8892357563211104788625),(193,76473708765680674549645450),(196,1139547607875846319),(197,136351656632426),(198,1080969475833340078),(202,968375087236817043),(203,75264598469620856327168181),(204,977345996164579350),(208,12282314899),(210,1089971177462849682),(211,133605160050835),(213,576527829425643582),(214,1117019166458519654),(217,14429921343),(218,75264192533143952200892568),(222,1134987379708313723),(228,138550679920694),(230,101167352111251),(236,8486511180284925698087),(239,15369437304),(242,67707446605564675520987184),(243,1117019163707392119),(244,12416393279),(246,133049564938337),(247,869298643609649198),(253,1013429227600052344),(254,968389930576674995),(257,616563056268892237742038507655),(259,1139544862318100657),(261,68725987016733),(262,1013428677575835851),(266,9297978721614015414301),(272,869295894897729693),(273,510089329938044392780948045871),(283,16376553667),(284,133605428486346),(285,869295341987176495),(288,76171181775508933567774767),(290,136901479964807),(293,35738289143856),(298,7084360467906450227263),(300,8486466157489234174016),(301,8412728729038246043848),(304,76473450448213247899893954),(305,508960090113040449),(306,1139547611231699154),(307,1035949424760234190),(310,9187505493132019622091),(315,563012080190742557),(317,1094493471136735379),(318,1094493471136932041),(319,576527830633398327),(320,1085490669324083278),(321,8412728726839155613899),(322,1035946124077547667),(325,9298280534813437223084),(326,463901001410535466),(327,53332220043281),(328,1035945575865442438),(330,12617670798),(331,1035928531287326867),(332,13825663123),(336,1135043460573175991),(337,9150593986187239162008),(338,118209782366271),(341,136901547188390),(344,113263389532298),(345,873798944769122367),(346,105565331505198),(347,576527830432096303),(350,139104529866925),(351,131953677688944),(354,43985767317574),(355,43985767317518),(356,508950193299922958),(357,75264192587205291147804856),(358,616567892931419408538531381442),(359,70376932425790),(360,1116998272919207993),(361,1974499),(363,16980386002),(364,36574396877392164984201263),(370,9335133468573843218604),(372,53332488478737),(373,1139544862250991793),(374,8412670175645416308881),(376,16980385994),(377,1089988771796639886),(379,118761685377159),(380,1139547061274550411),(381,136355885236413),(382,8892357580805304238225),(384,138553498493024),(386,1049465170840576134),(388,9150548930944343949374),(393,117661636845683),(398,1089988771796639890),(399,1121529913046376658),(403,1135030814041866418),(407,873796743531151494),(408,117659958960234),(410,9150409315508007469153),(411,531473140380483606),(412,117661301301363),(413,139102651064514),(415,8486475169637500305608),(421,74961665925842512922214550),(426,4464643538427194843158),(427,1013431425079607474),(431,8412692696941886718105),(434,14429864111),(438,576527830633832510),(439,136904768463029),(440,9187505488733100589209),(442,9298280542513307295960),(446,1117015867454570648),(448,819754099772031030),(451,576529479699882046),(452,963881932902563979),(459,9187564034977762304174),(461,76170628665955890754912428),(463,73148867388627239809499250),(468,544971293200973879),(469,626470506071704371203474423965),(472,74962255829776474208657425),(473,62128917250127),(474,7896134317234737037464),(475,873781350636798086),(477,7896026214348925264024),(478,8597218685024632193230),(479,70375254491224),(480,70375254491216),(481,70375254458448),(482,3800466176732373180438),(483,14765711507),(485,70376932425806),(486,4464575984432314523670),(488,563014832191529022),(490,74961887183172657987985472),(491,1982691),(492,544999333096251417),(497,74960116079538558556667951),(498,1117015862554927120),(499,1116998272918962240),(500,132504104665261),(501,4353949574183386660902),(503,75264635376620353927921863),(506,76171514141209272132378774),(508,7896138808738058715278),(509,1040449725516800150),(510,1121523315976364201),(511,101717040807999),(513,1121502422705283248),(515,76170222526800506359914575),(516,8486470663288824971407),(522,623997044287575753677516202152),(523,972895731106586825),(524,131957033476281),(527,138555109105784),(528,72542670466868099532832912),(529,1089987120515678387),(532,128107534688406),(535,9335174031211018813612),(536,1026924081214529704),(537,131957301805228),(538,15906611389),(547,508942495712141337),(548,1843329),(554,136902151168166),(557,1121529364297031849),(563,76473708765688919074742444),(565,963870386017124491),(566,1116998823144915064),(575,1035933479626268736),(579,1139544311555875029),(580,9335147007960497430700),(581,1139547611030061237),(582,1139547611030102197),(583,9335169527061702738093),(586,1135043461982617780),(599,614089896642359503180113969304),(601,118209782341771),(602,4464643554371925901368),(603,1139544862251393244),(607,1121502422369697965),(619,37783470306985980824371256),(620,4612235521361185693788),(621,118209782341695),(622,7084369463005371957271),(623,8486475169637231820983),(625,16308953238),(636,1035946125956661367),(639,576514084792033297),(641,14161174670),(644,9335174031211018813617),(648,8855405529915917942896),(654,3800385099292549177361),(655,138554572808321),(656,8965941872572694085766),(657,126456051982442),(658,1121529913046393045),(659,1035908187906162790),(660,1089951383434608754),(661,1080944184179867760),(662,702641815480746012),(663,1116972981198831736),(664,80273610948714),(665,9187577558973267247304),(666,4464643538427195088921),(667,1884387),(669,1080990366620901488),(670,1859759),(671,16308953235),(674,544971292731129894),(675,16241320039),(678,1089976671128141886),(679,8486322008206566809616),(686,684627416971264024),(692,576527279267217495),(701,136355885244595),(705,508960089509019662),(706,13825851539),(707,544997683829071951),(713,1026922431410167975),(714,783706608773414958),(715,819735405792378934),(716,8412728724089973891266),(717,136355885326525),(719,963869287847886934),(720,9187577545776375971992),(721,1008886590141939808),(722,14765121675),(723,16980000925),(724,436896997308817433),(725,119304595710031),(726,1013422079767593006),(727,74960559017599351705911430),(728,1135006073687965820),(731,972895730905047175),(747,1089941486755962942),(771,9298167936028472082588),(795,1859783),(811,74962256181087484129321052),(821,76171181937668212806090799),(825,133605160050886),(826,8264925050529462878257),(827,1080969473349263407),(828,1026942225639678146),(830,576496490189807633),(833,73450766964290252902662348),(834,9150593986187708997784),(836,4612194984014522097711),(839,508963937799643153),(840,8855473062466563088465),(843,4464621029225755320337),(846,138548666654744),(847,136354878636151),(848,127008090284167),(849,136353804632183),(850,136354878374007),(851,11946811535),(852,1094481374092542086),(853,14429905038),(854,1080959577744744497),(855,109962371203209),(856,118211527385238),(858,133605831139506),(860,1089941486755831870),(861,139104596893867),(862,995401079087431744),(863,1121523864993988761),(864,103914385932352),(865,963850593868234838),(867,864791193812328511),(869,1134987379708313724),(870,864771402066083904),(871,9335079445721964413122),(872,9334926295292053635206),(873,1035951071812313184),(878,16980197533),(879,508960090045931545),(881,515036255499018370953050669192),(882,1802435),(884,963875885588340800),(885,12885418031),(886,1135024766056366199),(887,1139536064882999490),(888,9150593984536427307062),(890,9150593972441799458873),(891,1089988769246183595),(892,11946811531),(894,76472970819354333613318338),(895,563016481593065532),(896,16980418748),(897,1139547611231617208),(901,16980123826),(903,864771402401169472),(904,9298167937124090740825),(906,7932924192900087103622),(908,11745280139),(910,105565331505215),(912,1008911881861857343),(913,1116998272918937664),(914,1117015865104982112),(915,1089988770453708864),(916,1139547611231699122),(917,475412501027287136226008105008),(918,76473745654665222408388792),(920,1139547611231748312),(923,138555109933185),(924,136355549806721),(926,1117015865105063990),(927,563014832325402686),(928,1121522214183026840),(929,1134992875118403645),(932,133056343752823),(933,1094500066394497192),(936,9150548926544216793134),(938,11745304711),(939,1094481373756997766),(941,12617965715),(942,1135030265225158734),(943,1089974476198731910),(944,62128917250065),(947,134706416558269),(950,138554371571884),(951,1515701),(952,37783101309056311812956207),(953,873794546454118534),(954,1026919683100868776),(956,138554573062273),(957,1040456872678277270),(959,1116998267818156087),(960,8892357587952331268290),(963,4612194984015663169596),(964,12953460906),(965,4464503913093844484121),(968,76473745663674068514472104),(969,1135030265091539100),(970,864786796167815192),(971,76171514204273961841918163),(972,1654877),(973,100614844530774),(974,100615448510550),(975,873799495061913738),(976,3800421136337515962385),(977,13624557707),(978,139100167717002),(979,8966153548354129412230),(980,133055269912722),(981,1049465171377447046),(982,133605831139509),(984,35667111987164711735410735),(985,136355683680375),(986,118209782268051),(987,14430060691),(988,8486493184035741163654),(992,76473708765686722736128212),(993,963870386017198219),(995,1085473625686335657),(996,1720525),(997,532372856547274895651708911754),(998,6604465837232668205094),(1001,537330963897042314827213799568),(1002,195),(1007,11946803338),(1008,68727597850686),(1012,576527828351696951),(1014,8412728726839155589314),(1015,563017031751745598),(1016,133052651946096),(1017,972895727078998095),(1018,136904567431383),(1019,968389382498336903),(1020,16309215434),(1022,66526963761232),(1025,864787345521631296),(1029,576523981403381822),(1030,68725987049560),(1031,1139547611231699127),(1032,9187505493132019597506),(1034,74961001559291693955293276),(1035,1116998273120706712),(1037,936862535705477262),(1039,1026944424931295426),(1040,968379483135492160),(1042,4888645092303967519637040748986520),(1043,9298280542513307254996),(1044,133602945056918),(1049,16308953258),(1050,12953428138),(1052,873801694085243014),(1058,1139547611231781084),(1059,1121528812863496361),(1061,463918595744325646),(1063,9039899997201130422428),(1068,133605160050838),(1069,133605831188693),(1070,16309305557),(1072,67624327675960),(1074,1121530462063894697),(1075,136905573990569),(1077,133605831098551),(1078,1094500068206502035),(1079,1121520016703504534),(1083,116009685147786),(1087,9187564044322335940742),(1090,134156727894199),(1091,133053122207883),(1094,1080963977804906559),(1095,1089974476333301906),(1097,14765645963),(1098,133055269429387),(1101,950324398467506246),(1102,14161395859),(1103,100616455241875),(1104,13892763787),(1106,8301998703555248275590),(1108,133605160050823),(1110,1139547611231748280),(1115,14765629579),(1116,1040450275608486035),(1117,8855486620552029077654),(1118,1121520017039089872),(1120,8486331036855090659496),(1121,950324398400258070),(1122,4353895502396998934550),(1123,111605799575566),(1126,824256049930616982),(1128,76473745663674070997852354),(1133,133605831123122),(1135,623997044361407791257462669479),(1137,9298276039463033012434),(1140,644071377401937999),(1142,13892763783),(1144,1080969475363045439),(1146,12953469085),(1147,76473561164708137047490754),(1150,16979976365),(1156,626472924513747514806054297794),(1159,436896998114123801),(1160,16308994231),(1161,76473708765688919074701484),(1162,1139544862251253964),(1163,8929215041255417430220),(1167,95669055742095),(1172,810743601982406702),(1173,101167352135827),(1174,133603012305043),(1175,9187505488733838868674),(1176,139104060408001),(1178,626472924366137526820678467778),(1179,76473745663681218561597640),(1180,1121529912979284173),(1183,8966153548904489402536),(1184,824254399454986286),(1186,134156727894231),(1188,133605830877365),(1189,76473745632148872733720770),(1190,133603012305062),(1192,14765711573),(1198,76473708738656327737770163),(1201,139104932995265),(1203,111058258501711),(1205,130305953980587),(1206,968374534997680271),(1207,508960090112909329),(1208,1089988771796639918),(1209,9335079428127026675880),(1211,8412584591307564245127),(1212,564559297937638673671957897362),(1214,16980123818),(1215,1121502422705299632),(1217,1139544862318362829),(1220,1135043461982617789),(1221,1089975025887764626),(1222,133053122166930),(1223,1040450275608289415),(1226,9298280542513911234761),(1231,1121523315238166681),(1233,616564265785070719723181252782),(1234,139104932823221),(1236,123709353738286),(1241,133605830877331),(1243,576514084456497177),(1244,125358352974024),(1245,4722875425365827223569),(1247,1482922),(1248,16308994195),(1250,97318457401482),(1251,16979935389),(1252,10268860558),(1254,1777877),(1256,14094549130),(1258,576514084523597841),(1259,133603280724138),(1260,136905506963637),(1261,869298644146520118),(1262,5132024102818842691042497226948744),(1263,1139536064144801986),(1265,1103514961828012178),(1266,1139536062332600459),(1269,9335169527061367193780),(1270,14429839495),(1271,864790096045736000),(1278,9298023808193931870364),(1281,100616723816599),(1282,873796744135131270),(1284,131956832059439),(1287,118207634554904),(1289,968391031765778567),(1290,15906341037),(1291,16979959978),(1292,1089977224910946450),(1293,100615448510488),(1297,1139544858761191562),(1302,968389380350853254),(1303,14161363091),(1306,1008906383766847551),(1307,14429839531),(1309,105565330948159),(1310,968374534997622918),(1311,968374537145409671),(1312,1121502422503882858),(1313,71637267540893617756922050),(1314,1139547611231781052),(1319,133605092352139),(1320,819750799357239312),(1321,1139544862250991788),(1324,1035933479626129471),(1325,7084369478404239851583),(1326,864791193677455376),(1327,4353868498392762753046),(1328,6494042137350181625991),(1329,788223404620783751),(1330,9187577558973266985127),(1332,139101174431920),(1334,53332488683585),(1335,436899747228819481),(1337,72846193360509896266252482),(1340,623997044361407791257462661287),(1345,138548129783824),(1346,1117015867252736089),(1347,1080981022584717456),(1348,6752183951195412414550),(1350,869298094524981415),(1352,1008923974476578905),(1355,4722875449006535221265),(1356,1121514518809747640),(1359,35667112144808293027143702),(1360,35667554911710304667295782),(1361,873801693548175494),(1362,873798944500670602),(1366,8855364996965891448886),(1367,8412728729038313152706),(1370,563012083009683516),(1371,62126769504303),(1372,4612235521359776063548),(1373,4464548950739855573017),(1374,16980533461),(1377,4353895520541424107599),(1384,9298276039463032750258),(1386,74960522106096258035064984),(1388,563003285641355293),(1389,1089988771393454218),(1392,9298194954321929101383),(1395,133602945056915),(1396,10067517579),(1402,1099011915244781735),(1405,8265069165717538734161),(1406,1116991675178483832),(1407,13087727702),(1409,16309362903),(1410,139100503261331),(1412,1121528811319910573),(1413,12953510069),(1415,139104395952301),(1418,1040455772025438313),(1425,1026921332368310440),(1430,8929151952371149840465),(1432,1121502422705234089),(1433,563012082338488349),(1434,4612194984015327404061),(1435,1026921331764297885),(1438,133603012305031),(1439,8412544060559849742471),(1440,4612194984014454988817),(1442,134156727804079),(1444,101167351849095),(1445,136903225057464),(1446,95669055742099),(1448,1040432681274720431),(1449,8523422683936205406358),(1451,16980418785),(1453,968375087236694151),(1455,9298280542513239957673),(1456,1121521114201645228),(1457,16980025522),(1458,133605092581515),(1460,936862535504150679),(1463,134156727468179),(1464,98967590600810),(1466,1026919682631098536),(1469,8486430115490425069607),(1475,1008905284121591904),(1476,1035926881885814886),(1479,133605965357206),(1480,133606300901577),(1481,133605092892873),(1482,100067236323391),(1483,139104530219189),(1485,299617156619161784526542594073),(1486,1121523315305357481),(1490,16711983320),(1491,138555110088899),(1493,134156727763127),(1497,101712409403439),(1499,1094498966614499475),(1503,1121530463808970936),(1504,1121529912375124149),(1506,136904835883177),(1509,1139547611231649980),(1512,1089998668676251814),(1514,136355683942519),(1516,121503618965583),(1517,103916131229862),(1518,355820107844632593),(1521,138554572234864),(1524,8117414164281381068948),(1525,1135012671294685340),(1529,12953518253),(1536,126456051982423),(1537,553978492321456153),(1538,75264635291046463315312792),(1539,6715299469142836846608),(1542,9150404794861318774800),(1548,1008911881324986431),(1557,1103507265045233832),(1559,1117025762320244814),(1561,4464575972337149952047),(1562,16308994229),(1565,126458199982199),(1567,1121530463137374361),(1568,576496490458251311),(1569,1080962878159519856),(1573,1026919682966642856),(1575,126456051982451),(1576,873798945037435014),(1578,1139543762806513837),(1580,869262905857409130),(1587,9297969755651815989363),(1589,1117024661198004336),(1590,1035927980054863896),(1594,9298275991627162722397),(1596,9298122867041077305433),(1597,1117024663345487984),(1598,6789212565475876470904),(1601,5132066197314019215469570044534936),(1602,873798944500596874),(1604,4612194984015662809105),(1607,136355684073591),(1608,1116971880411979792),(1614,1117024656970113136),(1615,1080990362393010288),(1617,1089997567486255182),(1627,7895909108658951888924),(1628,1080990368768385136),(1629,8523269561548874596490),(1630,4612231017210728382493),(1631,16309215382),(1633,76171219011314642461261996),(1635,9150512881256066572303),(1636,12617703571),(1637,463901001410535438),(1639,3800466176182080118798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247c01c82f701dd 0x374521838c81df 0x1240aa40dd8732 0x5863e38b8682b7) (w 0x82611582bd091d 0x1f1c1048b0b15f9 0x37a149c2a10456 0xa4e14982bd8e72)) (q (w 0xa84115820902c1 0xa4c15e80df0a2a 0x25ca06fc0cd1616 0x63a0b0c22b0e02) (w 0xaac534811d02ba 0x73a0aec0df03e2 0x12b40ef8c7d01fe 0x572104c0df03e2))) (q (q (w 0x334064877917e6 0x8220aec0df03e2 0x37c25f897f044a 0x37c0f88a688527) (w 0x2c2c625897c8543 0xaac08e84ad03be 0xa8606f82a103e2 0x237c2d185371365)) (q (w 0x7c415080f50212 0x2302084c0cd01be 0x37c0f88109082a 0x33415080d70476) (w 0x37c0f8879f02ba 0x57406b823b0c06 0x1e7a084c2a1019a 0x8ec30180df03e2)))) (q (q (q (w 0xa84066815d01ae 0x168c0ce892a857b 0x8ec08482bd0226 0x57406f81f101ae) (w 0x37a084c2a1019a 0x7c45db42bd88aa 0x2ccc296430781be 0xc1c2d186cb0a56)) (q (w 0x4d40cb82090442 0x41415080df03e2 0x10fc29b82bd021e 0x2a32087c109019a) (w 0x43c46f8a650372 0xa8415e8109087e 0xa4a084c0df03e2 0xac082821304a6))) (q (q (w 0xaac15087190272 0x110c08480df03e2 0x792015c1350586 0x18fc32280c90cea) (w 0x4d416180d70476 0x10fc15080cd02ba 0x3ac22e402b8056 0x9a45a584370eda)) (q (w 0x37c015896303e2 0x4260ab80de81d7 0x3ac194809906f5 0xe5c43f80a50986) (w 0x2cfc14581d10212 0x12b40ef82ab1612 0xac06f896303e2 0x12406485588057))))) (q (q (q (q (w 0xae066802a81bf 0x11e2075c48307dd 0x2332084c3190346 0x52c3ba410f823a) (w 0x4d63948bcb108a 0x17842fb81dd0cd1 0x2f2c0a5884482af 0xb1c2c18afa8297)) (q (w 0x1754223856682bb 0x54e0368152832f 0xcdc2ee807f0add 0xb7c2f541df9586) (w 0xc2c48741e58bee 0x8260a483c283e3 0x862109cb3d0f4d 0x13c167422182c6))) (q (q (w 0x94e027836c8477 0x219a145c4050d9d 0xb8c54b42938902 0x8cc50a84ee8543) (w 0xaac5ea42bd8732 0xdb622f8994860f 0x1aa1cbc2c30795 0x1e420cdc04f0336)) (q (w 0x1c0c1498ba50362 0x2ad42fb41b19796 0x1d7c1c8821d086e 0x279408b85fd071a) (w 0x26427185f101e6 0x84366803b0bea 0xeb635581a11006 0x2d4c43283d50d79)))) (q (q (q (w 0x71459184d30dde 0x86c058876713fa 0x17a42f8838d0ebe 0xec010809909c6) (w 0x68436683ad0d56 0xbe20d0c6ab0042 0xe640c180dd14e6 0x2c8c0fa81f301c2)) (q (w 0x17f4360833b0466 0x17ea0c1c5e90be2 0x7ce03681f50fc2 0x7dc07083f5103d) (w 0xe341c886ff0bf6 0xbdc18686cd0076 0x7cc59b87d3068e 0x86410e818309a6))) (q (q (w 0x1c3c4b681930586 0x68444f81d503a6 0x17e435585e90be2 0x2d20c1c09909c6) (w 0x205c03b82030746 0x2d2405587d30642 0x25b436680ef01aa 0x64c10880f30282)) (q (w 0x28dc3ef891f033a 0x17c435581830072 0x5c27f40778bd2 0x1af402585430e1e) (w 0x17d426785a50722 0x20845c740b58012 0x6ac2f940d58be2 0x352077c06d002e)))))) (q (q (q (q (q (w 0x52c0d840d5949e 0x60e1128c348283 0x1ff20d0c22513ad 0xd3c3fe41b186b2) (w 0x80e04a88ec83e7 0x8ea19dc1250475 0x344092802b002e 0x271437143ad8586)) (q (w 0xeb421e87488797 0x16da1d6c2c3024a 0x16da1e9c3ad06c6 0x5c34883ad003a) (w 0x7621e84390056 0x151c1eac2c30249 0xb0c068833b003a 0x206a00ec02b002e))) (q (q (w 0x151c323892f05da 0xa1c509804f072e 0x5c00385b70136 0x7402a843d0056) (w 0x1e1618125075a 0x34400ec04f0bad 0xc5401580170586 0x10f431d809b0fee)) (q (w 0x1e1d683d3000e 0x156027819f00d5 0xd2204dc3d5009d 0x3c410c40298052) (w 0xa1e16c82b681e3 0xade04b80910a5d 0xe2c4a2859b0431 0x7ec39242d9862a)))) (q (q (q (w 0x10dc1fb86570ce6 0xe443e4808909ee 0xc541c782af0716 0x2e3c15b8b6505b2) (w 0x54352849d0ca2 0x6ec25480590946 0xd74187833e83f7 0x105c19f42b784d6)) (q (w 0x9d4075834285db 0x1e2c32140eb925e 0x1532187c5d90ad6 0x212c318433b809e) (w 0x178c21f84db0cb2 0x1884596833b047e 0x17e4023806300ae 0x1be42f18aa50172))) (q (q (w 0x183c2fc839f047e 0x86c2228501002a 0xe4c3c3866080c7 0x23d42c780cd0c82) (w 0x85c10e866f00c6 0x41455281d480c7 0x8fc2e585e30272 0x8ac5ba85f90dd6)) (q (w 0x86c09f806316c6 0x18e307864f042e 0xcee02f805b0a51 0x196433683cd0ae9) (w 0x10fc03e80870086 0x674318833b0172 0x8fc2e585e309b6 0xcee03185f90dd6))))) (q (q (q (q (w 0x1cc4c68a3715b5 0x90c2e5888713a2 0x18c19d802b0bc6 0x18e3f880d10586) (w 0x90c375802b0bc5 0x1902031c0630b96 0x7b411d4073819a 0xe3a0f6c063002a)) (q (w 0x25ac277423b918e 0x446088889e8677 0xb3a039c1ed00e5 0x5c0278063002a) (w 0xac03b401580e6 0x1b3c141823880c7 0x159c1b085650ada 0x15e426787ee80e7))) (q (q (w 0x12642b880d100e6 0x1ce1b185770ade 0x15dc24c80d1019d 0x13c21c857306c6) (w 0x10f42b3856f00e6 0xac2b040738ace 0x10fc2af87950486 0x144c24e8386819f)) (q (w 0x8e6129801483db 0xbe45078b8f01b9 0xd8c2b68565086e 0x2bd419e882884a7) (w 0x67c48889891756 0x7b42b087e1002a 0x10dc2b982530af2 0x15c41b1857706b6)))) (q (q (q (w 0xc544ef40cf819e 0x7b61b0836301ba 0x144c24c83870ae1 0x33c2b783630aee) (w 0x15b42b281ec84a7 0x15cc129857903db 0x8fc066856284a7 0xa0c26d85608507)) (q (w 0x1cc16182530886 0x1e541674073819e 0x15c4267856f0932 0x10ec2bb85790a16) (w 0x1cc0678253819a 0xbb2039c36303da 0x15b445e8a73061a 0x33e12980730aca))) (q (q (w 0x264066812b0409 0x1304165848510b2 0x9a4205899505fe 0x15942b680cf04b6) (w 0x10dc21c825300e6 0x15942b68261019f 0xe9c4a8412b80e6 0x1e52067c0cf0256)) (q (w 0xa0c2b0802b09b6 0x4444c7855c8257 0x1c64045855c8223 0x720f6c5610132) (w 0x5c09581ed04f6 0x26438c81110ade 0xb5a00ec0730ac2 0x221c10d8119062a))))))) (q (q (q (q (q (q (w 0x16c09c80c11546 0xf1a088c0010e32 0x5439f85790732 0x1cc4f6855d034e) (w 0x6ec21f8c6d0222 0x15940958563003a 0x19445c8284803b 0x44619982f71512)) (q (w 0x19445c8ccb0add 0x158c2af816d0006 0x158402380cf0ae6 0x283c03380b90222) (w 0x1572033c073003a 0x1cc05c806705ee 0x32c29c4067941e 0x1fe400a406780ce))) (q (q (w 0x3c20d3c4a300e7 0x158c0b68563002e 0x15ca0f6c03901e3 0x1582078c0cf01e2) (w 0x2d9402741a7834e 0x3c401e81a7059e 0x157c03381ed0d56 0x4ac0678573003a)) (q (w 0xa2c398401d802e 0xe5434140678282 0x3c635a8014819f 0x4ae2198269095d) (w 0x4e4385857b13a1 0x120408f822102ce 0x8ac12b8a5302c2 0x14f45cb843b0882)))) (q (q (q (w 0x47c0998834823f 0x5cc2448160823f 0x8ac08f817d02ee 0x5ce1158a52823f) (w 0x8ac090417d82fa 0x4860bb816102fa 0x95c0c4843b08cd 0x23f4115811f0242)) (q (w 0xbc4ee80b8823f 0xc0088cc90192 0x1c0409b80f3111e 0x27ac10084bd0976) (w 0x8ac09e825701f2 0x50c498832d12e2 0x47c0158a170d76 0x4f42408ad4805f))) (q (q (w 0x486115802b0d76 0x1ce42ab83b10c85 0x3140908218827b 0x10ba017c22b005e) (w 0x4864b1802f0456 0x278a0a1c96302e5 0x50c10c8217169a 0xbc08f822b0056)) (q (w 0x76418741218242 0x114157813a8287 0x2a14017822b0432 0x47c03c81430e72) (w 0xac02c8121019a 0x15cc03f85e082e7 0x3240b9820882ef 0xac02c80790286))))) (q (q (q (q (w 0x3340908739150a 0xecc4464173823e 0xac0b980d1146a 0x4840668a85023e) (w 0x3241478a508243 0x244a0b9c02b146a 0x8620bec21705ca 0xbc08f822b0776)) (q (w 0x16c2017c0c50056 0x1de20c4cb870a1e 0x3340d3c01712fa 0x19720f6c131002e) (w 0x152a100c63b0a1e 0x622104c5590a1e 0x1ec40d64221844a 0x4c44be873684a7))) (q (q (w 0x2e212dc0170892 0x46c01842618812 0xd9c2378261012e 0x94420688470986) (w 0xac41a82190312 0x10dc06480c512c6 0xc600b84390342 0x11240f6814d0262)) (q (w 0x20d40c441a184b6 0x116c130c017137e 0x96c4b181310342 0x686224801703da) (w 0xdec134829d1985 0x103442384c30652 0x86441a826104a2 0x684130c01712c6)))) (q (q (q (w 0x96c22480c50262 0x8820d0c01703da 0x86a0f6c017044e 0x1e220d0c1310342) (w 0x6860d080170262 0xac2ec850f0bcd 0x8041468221802e 0x6240fc81af177e)) (q (w 0x5fc0c281690e6e 0x13ec0a7417f802e 0x10dc0d6414f82d2 0x1cf40a781030313) (w 0xac0d0817f12c6 0xf84615414f802e 0x53e224814e82ff 0x53c0d6c51f002d))) (q (q (w 0x278c00489c4835f 0x5c01582eb0432 0x53422487390a12 0x94a0a7c1af029e) (w 0x1cf427d84f7086e 0x6444b180170056 0x53c00b825703ae 0x291407481a6835f)) (q (w 0x5c39c81ff0352 0x1aec25e834681d3 0xbc4be81611992 0x7fc07481a50846) (w 0x6a401581af0e72 0x3340a7801704ae 0x10e43ae40e9802e 0x32410487790092)))))) (q (q (q (q (q (w 0x53e07480170892 0x8020d4c4fb02a9 0x6a408181af886e 0x11243bc8221029e) (w 0x1de2074c0e90342 0x5a0a7c0170456 0xc413041a98456 0x7b40c280c508b6)) (q (w 0x53c0d487370422 0x53400b80e90892 0x1d740ad82088063 0x68427d84390192) (w 0x6bc1108103002e 0x11e400a40e98892 0x112421c8280829f 0x12406483e482b7))) (q (q (w 0x56c0d084fb02aa 0x3a44b1873d0206 0x258c0c480170056 0x5c066801701d2) (w 0x5561cc86e481d3 0xc6018870b002d 0x6b20adc5090029 0x2e1a018c0e90062)) (q (w 0xcfa074cc430a32 0x10ec39c418986c6 0x112427d803100f2 0x1e409981a68343) (w 0x123407484fb0062 0x13ec01880791662 0x33400b81a112c6 0x6b400b822b002e)))) (q (q (q (w 0x13ec01880790876 0xb3a018c309002f 0x68635280e9802e 0x69e21f81e70d49) (w 0x6a64a281fd05f5 0x3142ab89bb0bf5 0x5c33487c30186 0x86410e883305b2)) (q (w 0x6b638c853d0876 0x1b406282d90f85 0x179438c81ad047e 0x11b20d6c53d1066) (w 0x20632889770102 0xb3c3aa82d110c1 0x5c2f285fb047e 0x8740d686a90102))) (q (q (w 0x20cc10d89bf0432 0x262a040c1a70c22 0x86400180810116 0x5c0d382ce835b) (w 0x20520d3c081009e 0x8ac062864318ea 0x1b406480cd0452 0x179410c81a7047e)) (q (w 0x6b4220852f033a 0xbe411e41a7802e 0x190c0b380c1028a 0x1c6419a843b0396) (w 0x864443802b00b6 0x2040d381ad137e 0x2e2040c21b002e 0x28bc4e8405780ae))))) (q (q (q (q (w 0x1ac354804e834f 0x2b6a0d6c0090006 0x133c30e41af912a 0x133c32a41e78c4a) (w 0x79c13c8ae103db 0x7fe00b87e883f3 0x9fa0d5c0170355 0xc5400a4201802e)) (q (w 0x88623a80148413 0xf5a114c6a90029 0x11c400a425388be 0x93600b824c84b7) (w 0x692127c017049d 0x5c1e141a588be 0x9ee00b83be84c3 0x5213fc4810029))) (q (q (w 0x117c18e42818622 0xa2e18d80148507 0x52146c3190029 0x5c225429d88de) (w 0xb3e00b83c08597 0x520cfc19f0029 0x5c12441a38346 0xb9622f87268493)) (q (w 0x52175c45f104d 0x217400a42f990d6 0xc26471801485ff 0x52187c8450029) (w 0x117c3e043119052 0xc6649c8014862b 0x5218dc4870029 0x216c00a431d925a)))) (q (q (q (w 0xcd646d80148653 0x521a1c5250029 0x117c48b435b8ce6 0xe5e468801486c3) (w 0x521cfc9370029 0x9f400a43a7927e 0xeb655e801484fb 0x521d8c7ad0029)) (q (w 0x276400a43bb901e 0x45608a8014877f 0x221a1e0c45f1431 0x117c1ba43c388be) (w 0xf4e00b844c86eb 0x521eac9c10029 0x2b4400a43d78e52 0xfbe00b880a87cb))) (q (q (w 0x521fac8a90029 0x2cf400a43f7928a 0x104644280148813 0x52209c94d0029) (w 0x2e9c00a4415948a 0x10be22f8912882f 0x52219c45f16bd 0x22b400a44439756)) (q (w 0x112e5b280148893 0x52226c9490029 0x2e4c00a44539606 0x11865cb801488ab) (w 0x52231cb6f0029 0x1c0c00a44659722 0x11a622f8a7888cf 0x2f52236c0170cf9)))))))) (q (q (q (q (q (q (q (w 0x5c620446f88be 0x11ce22f874888e3 0x328a23ac45f191d 0x117c617447788be) (w 0x120657a801488f3 0x52241c45f18a9 0x32fc00a44859906 0x122622f8894890f)) (q (w 0x112009c0170025 0x21b400a4045802e 0x123e22f875e891b 0x13fa248c45f0f65) (w 0x244400a4493802e 0x12be3a580148957 0x52258c6830029 0x117c22d44bb8eae))) (q (q (w 0x12f622f879688b7 0x5225fc45f17a1 0x117c37b44c39066 0x134622f8ada8997) (w 0x52132c2650029 0x1cc400a4237846e 0xbce22f82f289c3 0xf8a275cbc10029)) (q (w 0x5c4db43e3802e 0x36606c801489db 0x15a21c3c017070d 0x5c35c44ef802e) (w 0x49400a44f188be 0x3b60768014824b 0x372279c5210029 0x138c00a40dd88be)))) (q (q (q (w 0x13d622f898c89c7 0x52027c45f009d 0x5c12044f78a7e 0xc7e18f80148483) (w 0xc1a27dc45f0f51 0x52c00a430788be 0x4d609a80148297 0x52150c0170541)) (q (w 0x42400a42938526 0x84e10980148213 0x520c1c1830029 0x5c14340eb81d6) (w 0x5060a08014850f 0x108a27fc8590029 0x5c4ea442388be 0xade15b80148a03))) (q (q (w 0x5216cc2d90029 0x2b9c00a40d581aa 0x117c00b82388a0f 0x33e0678014802f) (w 0x52033c0670029 0x117c0be4239968a 0x560d4801482fb 0x150a0d4c45f035d)) (q (w 0xfcc26441af981a 0x117e24f80e887e7 0x8fc03645099712 0x25f2285c0e9047f) (w 0x1dcc10c450d946e 0x541f2450f87aa 0x105c287843f0a6e 0x143401589ed0306))))) (q (q (q (q (w 0xf9602780e8802b 0x28dc1e083c3034d 0x5422083c18056 0x105e25180e8802b) (w 0x82407382ad0c0d 0x27b41b287d500e6 0x10fc29b82b70212 0x143406680bf0782)) (q (w 0x3a200ac441002a 0x542854109989e 0xd9610489d0855b 0xcac05781b700f5) (w 0x1d61a38075014e 0x1ee0b18a2f1459 0x68c1ea828d00e9 0x10fc29340758122))) (q (q (w 0xab425384a300ea 0x28f42cb407593da 0x2e44f6807a814f 0x27b403a80a70122) (w 0x1104027836480eb 0x139411c407580ea 0x8241c580b10232 0xf0c02d801513da)) (q (w 0x4e410c821b0966 0x5d4005407580ea 0x1244074407b82f2 0x5e61c8827a815f) (w 0x179a0dbc3b30ba9 0x9ec2ec42398fc2 0xd341c88363051b 0x5e61a68178855b)))) (q (q (q (w 0x174c2ed86fd0bb2 0x8e615685e50472 0xd341c883c90519 0x108c35382f2855b) (w 0xbc38e838b0642 0x17844b785408657 0x1d438e89630192 0x269419583630bb2)) (q (w 0x1762156c34d055a 0xcae1a683630416 0x15042ec839305d1 0xba638e80c9019a) (w 0xbcc0d3c163034d 0xf0c4e884d10642 0x179c19582e905e7 0x344161857f055a))) (q (q (w 0x34416182f2855b 0x1c74066837c85d3 0x1762174c2e9172a 0x32406685410a02) (w 0x1d4068834d0e3a 0x85a156c2ad05d2 0xba64d283c7034a 0x1754195c43d189d)) (q (w 0x10ac2f0826302f6 0xa2408684be82f7 0x5ec27484b90212 0x174417482330702) (w 0x22dc0d285970e16 0x176403c834d078e 0x24bc02789a506c6 0x1d411c85db0ba6)))))) (q (q (q (q (q (w 0xd8c2ec8215055a 0xf92084c57f069a 0x424248810d855a 0x5ee13482a28213) (w 0x42402c84a10219 0x87c06685d08213 0x8560608108821b 0x8e602580510b2d)) (q (w 0xfdc13f84370d49 0x6ec25480590946 0x51410c426385a6 0x3ec07980f91896) (w 0x155c6638cce8547 0x14c22e42ad8c46 0x196c31182ad0606 0x6ec02c86430b9a))) (q (q (w 0x10b421b843b0872 0x3a43e6802480a7 0x8fc0dd86f503b2 0xab41c884ee855b) (w 0x10dc029802f056a 0x6ec02c82a30876 0x3ec377839904c6 0x11742cd843080a7)) (q (w 0x14c232845507ee 0x3cc07c86ef05a6 0x2c3c3ea842d01f6 0x102c484845c80a7) (w 0xe8411b81451296 0x14c0a5827f082a 0x142a029c42d01f6 0x13c13180530906)))) (q (q (q (w 0xd34130405380a6 0x1dc46384fa8297 0x8400f80470622 0x1c3c028854305c6) (w 0x54420e82ca80ef 0x19dc023806d0bea 0xb8c40185b5088a 0x54638780510a86)) (q (w 0x1f7c12d8b1507a5 0x8c00082c313a2 0x1c3c2a182e30042 0x11c2e88ccb0be6) (w 0x16d422280510cee 0x17440a884171006 0x130a03bc07700da 0x1ba20a8c0630672))) (q (q (w 0x2d40a984a301aa 0xec01c81510ba2 0x271203bc0770d9a 0x29a410c89790896) (w 0x176425a81d705a2 0x1794352859b0612 0xd341af892f0fda 0xfdc23d83b10ba6)) (q (w 0xbfc2ed80f10346 0x8241c587c90a6e 0x15040c08068816b 0x176c16f82e10bc2) (w 0x2ae42e840d5859e 0x179c0e480cd021a 0x176406083990afe 0x175401d803701aa))))) (q (q (q (q (w 0xd6c13e85970536 0xe4422a80b507ea 0xe2c03987c904ea 0xec410485d305fe) (w 0x3c40d183f708f6 0xe2a01bc5db0a6e 0x12c401b40b58412 0x8242e987c9125e)) (q (w 0x5e41fa40378bb6 0xdc18483990bb2 0xb6206ac2090652 0xdc06a85970896) (w 0x2d419480f10346 0x176c557828c806f 0x2d41c8834d0ba6 0x35431b835a81ab))) (q (q (w 0x10f42ee4037806e 0x3562f384cd08be 0x162086c4370bc1 0x174c2508491125e) (w 0x1c720a8c0e90bb6 0x54408480bf00ea 0x2fc179871c82f3 0x54406882c302f2)) (q (w 0xf920a8c04f0212 0xecc2ea81798656 0x174c13783ab0bc2 0x8542ec85db04d2) (w 0x179c0848235069a 0xd341d980d102a2 0xeac2f082150bb2 0x4242f3826f046a)))) (q (q (q (w 0x176c0a882690ba6 0x134c06a81b68303 0x43462740d58302 0x17641a680d507ca) (w 0x2fc38e40d5842a 0xdea06ac10901aa 0x85408480bb00ea 0x3540a8826f04d2)) (q (w 0x4261d9800e81ab 0x26a409583990629 0x17341a981090b7e 0x17242de85c303ea) (w 0x7a43ca82b5086e 0x24a2086c02f00f2 0x422086c10d0ede 0x874127410986a6))) (q (q (w 0x16fc06586ad02fa 0xaac2e681e30212 0x25043ca89e50216 0x17240868b53010e) (w 0x16d42e185bd086e 0x10fc01782b500f2 0x1c6406287c2821b 0x10426c87108257)) (q (w 0xecc06841519522 0x60621189d082fb 0x1e5406081091831 0x21c4fe85c90b9a) (w 0x2e4015843707fa 0x86c0d484f51646 0x94c26585850432 0xb0c2de85c300f2))))))) (q (q (q (q (q (q (w 0x3e086843f001e 0x1922084c3510415 0x20e2086c5b1099e 0x6de04583610736) (w 0xacc1c88a6f0ad9 0x9cc138863906c2 0x167c06882c30c0a 0xf6c1f0841109b6)) (q (w 0x82e07e80f701f6 0x9cc1388b57036d 0x104406882c30c0a 0x82c1ed84db07c2) (w 0x3dc4f78a5b04aa 0x3a40dbc0fb01fa 0x85621f86468417 0x8de3a083771749))) (q (q (w 0x1fd432884970415 0xf841fb8b5718ce 0x3ec07b80fd07b6 0x6dc1d489ee84ab) (w 0x96e07e80fb01ee 0x96c10f80c10b11 0x8dc3288b570b62 0x3f407d89ef0376)) (q (w 0xfbc324423781ee 0x104412a859f036e 0x8dc2ed83db07c2 0x8de07d80f701fa) (w 0xc3c1a6839114d9 0x27bc1ef83dd09c2 0x8dc31c80fb01ee 0x133c32980fd009e)))) (q (q (q (w 0x8741d442558c92 0x27bc32885db036e 0x13c07e82550822 0x3dc07d83db07c2) (w 0x192426786530e02 0x176c0ff859e84ab 0xf6c07e841107ee 0x6dc07d83e101ee)) (q (w 0x954105425b84aa 0x6dc21b85088417 0x3ec07b825b04aa 0xdac3a0425581fa) (w 0x127c10a425b974a 0x98e1fb8628842b 0x1274314825b0ca1 0x131a12dc5db0952))) (q (q (w 0x27bc1ee83e11766 0x192c07d80fd01ee 0x10f430c85ab04aa 0x125c24f86510c8e) (w 0x18e41f083db0822 0x96c12a864b046e 0x96a0dbc1b700f2 0xf6c0db82150822)) (q (w 0x5820dbc20b07c2 0x6dc07d80f701fa 0x3ec07b810d02c3 0x1e4a07bc0e901fa) (w 0x2fc03a812b0562 0x34412182c30b86 0x6dc01585db04e2 0x98a07dc1610772))))) (q (q (q (q (w 0xf841ed84a30952 0x3f60db802b0bb6 0x3de07e80fb01ed 0x3dc31c80cd036d) (w 0x7c02e83b681ef 0x49200fc07104be 0xf5a07dc2c30626 0x4c29b8467038e)) (q (w 0x436542833681fb 0x1f7c09d80f90349 0x1ac074416189ea 0x82e10682da836f) (w 0x3dc12f830d0b32 0x97c1408598841b 0x14cc0d0421581ee 0x13c16180d1087a))) (q (q (w 0xc8419282f505de 0x3dc10a825f0b32 0x85603888a48343 0xcf41a080b70419) (w 0x30ec0cc820a816f 0x85421e8061004e 0xc2c03e80b700b2 0xa0c09240618342)) (q (w 0x1c416183cf0646 0x16ba05bc0610132 0x3dc01582af04da 0x2dc21e814716d2) (w 0x18404a807104be 0x3442788280816f 0x1e720d0c09b0586 0x1662105c09901f6)))) (q (q (q (w 0x82c07b825f0342 0x3ea030c061016e 0x13b42d140b78132 0x25403080711436) (w 0x2de16e80b70416 0x14ca07dc1ab0c75 0x9ea0d0c26b064a 0x3f4260847b02a2)) (q (w 0xb6c1c881470f56 0x4c157889309f6 0x2540438061087a 0x1c404c805d0136) (w 0x10f407d4013816e 0x82c04d80610026 0x149a009c2c301a2 0xb0c068843d0356))) (q (q (w 0x25403880130136 0x2452009c4390416 0x1e202ec4e90572 0x283c2208597088e) (w 0xb0c068852b1042 0xabc04b801300e2 0x10f461d409b8872 0x111c2fa40b78026)) (q (w 0x2f8c0e484cf0d3a 0xa0c0a080e90cd6 0x16418581990342 0x3442208079021a) (w 0x184185807d0586 0x1c405b838500b2 0x4c04d8439087a 0x724487869c8137)))))) (q (q (q (q (q (w 0x3a402c81210602 0x34405b8439087a 0x4c030830b0586 0x5e4104409b8136) (w 0x26c00982c301a2 0x281425481b68137 0x21402c82af0b2e 0xb0c068809b0112)) (q (w 0x26e009807104be 0x50a05bc4f91875 0xa7c2608a85008a 0x21416d89b90cf2) (w 0x12ec14e8059004e 0x1c40b087df0412 0x110403c838d00c2 0x26c21e82c301a2))) (q (q (w 0x9e07b801304be 0xe44022834f0279 0x17ba07dc059071a 0x3ec2a586f508da) (w 0x294051829d098a 0x13ec1fc80c50186 0x10e40308071013a 0xb0c068844100f2)) (q (w 0x9c00080130136 0x9c1f28208804f 0x10f405b82c301a2 0x1afa009c01f0026) (w 0x3dc13a401f881a 0x18607b86ee804f 0x2042038c0f70f01 0x3dc005409b81ee)))) (q (q (q (w 0x1607b80048017 0x24ba04ec0f711ed 0x3dc49a40b781ee 0x3f607b839681f7) (w 0xdc2086c0f7073d 0x3dc3ba412181ee 0x45607b8114827b 0x1dea0a1c0f713bd)) (q (w 0x3dc539414781ee 0x58607b8b2282a3 0x2cfa0bcc0f7166d 0x3dc5a9419981ee) (w 0x6de07b8b748343 0x12ba105c0f70919 0x3dc258420d81ee 0x8de07b82fc842b))) (q (q (w 0x3fa12ac0f713c9 0x3dc2c940ff81ee 0x37607b80dc84b7 0x3aa09ac0f70269) (w 0x3dc03340eb81ee 0x33e07b80ce80cf 0x2aba03dc0f700f5 0x10fc36940f781ee)) (q (w 0x230c4e842638056 0x16413c812b04c6 0x18ec30b802b002a 0x10fc00a805900fe) (w 0x3142b5802b0bb2 0x66415540158882 0x3ea0ccc0f903d6 0x26424340fb873a))))) (q (q (q (q (w 0x191401785ee84c7 0x66412281b684db 0x16122800484e3 0xe2a0bac17514c1) (w 0x2e2139c30d04ce 0x9d604b805180a2 0x9f62428bc50891 0xa3601582bf11e1)) (q (w 0xa6e015843b07fd 0x158214fca8502e5 0xa8e5ca855f0486 0x28d402c835102e5) (w 0xac21d82a3019a 0xf6423e80d8855b 0x16cc2e785cd1252 0xbac22b82568567))) (q (q (w 0xac01b80d513b6 0x3242808a5081ab 0xad606880cd146a 0x85a15cc02b0876) (w 0x1314121817f03de 0xd3414d83e901aa 0xb0c15682730572 0x35621d843701a2)) (q (w 0xacc0f7c2430bc9 0xd6414d83e901aa 0x33451a82a30572 0x85a06ac43b0056) (w 0x8ac534820702fe 0x35614d83e901aa 0x15f42e78cbd0b99 0x179c65e857e82ff)))) (q (q (q (w 0x116c0bf82430bca 0x29a40668a35017e 0x3540c28257043a 0x5fe015843b0536) (w 0x2e5424a83f7053d 0x5fc17f80f5019a 0x3540c28a6905a6 0x5fe015843b0536)) (q (w 0x5fc423834d02e5 0x35621d80d5019a 0x90c2f380db0afd 0xb0c0a480bf01ae) (w 0x28d406480d501a2 0xa520b9c02b019a 0x7f40d2823b008e 0x5240b9822b0e16))) (q (q (w 0x35406882c30192 0x10820b9c02b019a 0x6cc0648173044a 0xbc0b9c07501aa) (w 0x5f45998cb682ff 0x104147417d81a2 0x5f420340418aa6 0x35406880150082)) (q (w 0x33406280c902fe 0x1d82020c173017e 0xa8c5288a3506a2 0x16406a8041111a) (w 0x5cc01580cd0192 0x32dc06d8c788083 0x47c05f80c504c2 0x34416180cd0292))))))))) (q (q (q (q (q (q (q (q (w 0x5403a80c901aa 0x7bc2e640db819a 0xac06d82b482e7 0x6cc0ad825682fb) (w 0x10406a802f0456 0xdc1a8805882b7 0x56c06b824302fa 0x28d4151804101aa)) (q (w 0x10606d802b019a 0x28d402081b102e5 0xa8c06480cd0292 0xac06882c301b6) (w 0x6e4240404181aa 0x130c085813701da 0x32ec255819f0826 0x2b6206ac25f013e))) (q (q (w 0x15f460c80430ea2 0x10fc2d680b90b9e 0x9ac137803b17d6 0x123c07c82330462) (w 0x35400782830672 0x97c04f8cbb0002 0x15f204fc0410dd6 0x5e42e38391166a)) (q (w 0x4dc12a85cf0716 0x27c036819d1976 0x1bac2dc800f01e6 0x4dc10d40d58082) (w 0x3c06a81d11282 0x35621f80410dd6 0x6e4501813701fd 0x2d4408585950956)))) (q (q (q (w 0x104c18e840903a2 0x27c06a8443033e 0xa3204fc0410dd6 0x27e04f80d5886e) (w 0xe442e38b3501a9 0xec0bc838d0afa 0x4dc12a86ab0b9e 0x2bfc0d08cbb01e6)) (q (w 0xccc04c807502b2 0x10403686eb013e 0x1ac405682a6813f 0xe6403080e106d2) (w 0x48c05980b113fa 0x45c3dc848f01e6 0x1aac010896d0b2a 0x2bfc0e982130036))) (q (q (w 0x264152807502b2 0x1bac06882c30666 0x171a00dc09f0082 0x16f413c850507d6) (w 0x10437585c50036 0x2b608080d1013e 0x1f404383550f29 0x2b415581d30b9a)) (q (w 0x6c2de82790a0a 0x27c02086eb0b8a 0x2c442740ad81a2 0x14dc01e8411071a) (w 0x165425580f30986 0x1043758409074e 0xa5a056c0ad013e 0x2b604f80ad011e))))) (q (q (q (q (w 0x38c059c25f13a1 0x2b406882c30e32 0x14c455082f881ab 0x141443b879d0a4e) (w 0x40404a81cd01a2 0x27c06a80ad0a6e 0x3540e580ad0df2 0xb0c0598a0481af)) (q (w 0x73c06a809501a2 0x1a3c29c40b381ae 0x1b40688401079a 0x78c12740db8082) (w 0x10403680db0ade 0x152206dc21d02d2 0x2a8c06d862b0d2e 0x10ec040807b051a))) (q (q (w 0x3409c805b02ce 0xaac0e781930166 0x27c03680d101ae 0x25403e80ad0036) (w 0x3602080d5010e 0x86a002c1990009 0x2e404781c70ee6 0x1bac2de808b0c02)) (q (w 0x6e020800d0366 0x16c3ce889f0d85 0x1bac2de808b0036 0x1ee020800d0366) (w 0x6c02d8c510435 0x1bac2de808b0c02 0x27e020800d0366 0x6c04f815f00f5)))) (q (q (q (w 0x340d986eb0b7a 0x141c279401b8082 0x3203dc1390116 0xf34297409f8ede) (w 0x23c50d852703ea 0x27c0db80b900fa 0x4e403d8163001e 0x6cc375808b0266)) (q (w 0x3e00d8041001a 0x1141c683570b7d 0x2c0fa85cd06a6 0x25040e38137007a) (w 0x6c37580b90ede 0x10400681e90f2a 0x1d6c0d4401b801e 0x6cc161813b027e))) (q (q (w 0xe44a084e3001a 0x3c02086eb0036 0xb0c0d4400f81a2 0x2e400681b301a2) (w 0x71c007889f0986 0x3e006800f0436 0x86c10b813f04b5 0x36006800f038a)) (q (w 0x1c8403e83510789 0x1d402c80cb00ae 0x10438e843f14b2 0xa84036400f801a) (w 0x1c7411f843b0bc2 0x6e068800d0082 0x34061800f0ac1 0x2722007c041047e)))))) (q (q (q (q (q (w 0xf0c26882c9008e 0xb0c1a686f108ce 0x16421f8a5904f2 0x109c2f380d100ea) (w 0x17840078a5d0036 0x7a438e8a3b0876 0x34020823f018e 0x178406387210766)) (q (w 0x10438e823f0876 0x1b1a02bc0d1001a 0xb0c38c80b9034e 0x104006871d01a2) (w 0x8d41cc80e080db 0x13442f28415061e 0x1f414c87c3079a 0x179c02b856100da))) (q (q (w 0x297400d8425084e 0x178421f8a59001e 0x344161843b1476 0x1c7403a8059047e) (w 0x6ac006c00d0082 0x6e00680e8801f 0x7cc31140419876 0x1b600681be80af)) (q (w 0x51a03dc36b09fd 0x27e31783170a22 0x32e429d8c9f0415 0x128404f85e0815b) (w 0x27e05680090946 0x24145843d13a1 0x1f7a04fc09f015a 0x8a40a78537087e)))) (q (q (q (w 0x2414580110006 0x2ce00684f0815b 0x27c068c04f0035 0x345cd409f815a) (w 0x35600683a8815b 0x178406bc00d03fd 0x38e006824c81b7 0x702074c00d0495)) (q (w 0x3412440ed801a 0x40600681c281ff 0x1e208bc00d1575 0x341e84079801a) (w 0x51e00683868247 0x135a0a7c00d0401 0x3400b4159801a 0x2be00680ae802f))) (q (q (w 0x6a006c00d0061 0x112c10c40318a76 0x5ce5f1801a82b7 0x68c073822b02b5) (w 0x5ce00081730c16 0x14ac0b9844b0435 0x1f2405b4173813e 0x89c6218b9d067a)) (q (w 0x182c0b98c6b02b6 0x60c04f852b0056 0x99c06683ae82b7 0xe2c3e4897d055e) (w 0x56c104844b071e 0x121c04f80bf0a56 0x5ce0c8806c82b7 0x56c04bc097090d))))) (q (q (q (q (w 0x3cc10284c682b7 0x138410a89fd065a 0x21843348031016e 0x87405881db022e) (w 0x86c10c89bf0ae6 0x56c2fb860b0112 0x121c22987c90c7e 0x130c2f082090716)) (q (w 0x25c04f852b0896 0x33c5f18030812f 0xe2c3e482d701ee 0x25c104860b0132) (w 0x126c29a4031890e 0x1be24d806e812f 0x4aa067c48f0955 0x126405640f78056))) (q (q (w 0x3760aa80dc815b 0x572095cc0103bd 0x126c00d41558586 0x5762528a9e82b7) (w 0xabc4508013071d 0x5fe239801a82fb 0x1620c1c4750035 0x313c06841858166)) (q (w 0x686627801a8333 0x5720d1c21d01fd 0x1fc0aec63518f2 0xfa0d3c6350af2) (w 0x1e4c16086cb0ee6 0x2724309838d0eaa 0x9e41dc82c50552 0x69c3d080790176)))) (q (q (q (w 0xb84474863505c2 0x11c05c403f8c6a 0x18d417080479096 0xb8403e8046834f) (w 0x21c0d340478c6a 0xfc2f3804702ba 0x11e34f801a807f 0x3920aec07d0201)) (q (w 0x1f2c51f80110faa 0x69e21f80788023 0x1e20d4c1fb0035 0x76c076416782ce) (w 0x132409481b481db 0x10ec03c4129825a 0xee403a8a90825b 0x14042a841ab818a))) (q (q (w 0x6ae30e81ab0192 0x1aa0d8c04f0165 0x11040d5417382e6 0x6ce03f806c8357) (w 0xac21e85230035 0x18b40fe87f68373 0x4042ef807d00fe 0x1824027817d0452)) (q (w 0x40c06285710336 0x177c0d580790caa 0x644015843d0a46 0x1322080c1b900d6) (w 0x112c229821904a2 0xd3454883f50a62 0x6e60278609035a 0x20d405b8a410991))))))) (q (q (q (q (q (q (w 0x182422587c908a6 0xac03581fd009e 0x13c08083650336 0xe240f889d0837f) (w 0x6e40df862d008a 0x15c401585df0772 0x197a0dcc101018a 0x3c1d98655086e)) (q (w 0x3141dc862d1522 0x162a007c1010c3a 0x154462c839301a6 0x12b428083b304f6) (w 0x852069c1010c3a 0x6fe05b80eb04d6 0x14c45b8844b1069 0x148c1fa84eb173a))) (q (q (w 0x6c01585df0946 0x4042c280d3069a 0x3e0dc800f0356 0x177c007814f0cc5) (w 0x13c24340d38056 0x1f403f862d01a6 0x3142b8802b0bbe 0x4060f0817281a7)) (q (w 0x62c069814f8036 0x3142b8800f0cc6 0x1e2007c02b0bbe 0x101403040d38266) (w 0x6a099c14109c2 0x1354037417388de 0x126c00d81e3022e 0x45e55b85e080df)))) (q (q (q (w 0x1a720c5c2590b51 0xa0418f41ab805e 0x706183801a8373 0x20629781390101) (w 0x1620e1cc890a81 0x5c407141cb81ae 0x73604b856282e3 0x11c20acc15909dd)) (q (w 0x11bc068416982d2 0x1b603e806c839f 0x15620efc49101a1 0xc2c16b403f807e) (w 0xa7402e41e1866e 0x78e352801a80bb 0x6520f4c44100f1 0xd9c4d1419583d6))) (q (q (w 0x9ac1b3821483df 0xd7419f41f184d2 0xd9c1b641f3861a 0x9fc07e82cc83ff) (w 0xef426042018412 0x3f6104827f01fa 0x6fe1048319037d 0x18f200ac01500f1)) (q (w 0x25c2b5400f801e 0x82e13c8096840f 0x159a109c07f0201 0x1e210ac90f0256) (w 0x53408d4105820a 0x17e02f80788237 0x4ea032c14d00c9 0x4e403c413b829a))))) (q (q (q (q (w 0x16e02d80788273 0x1e20b1c16300f1 0x5340c7415f82be 0x89e0a6889c831f) (w 0x1e92119c3c300f1 0x298c03c423b829a 0x90e5518078847f 0x247a124c14d08c5)) (q (w 0x534142424b829a 0x93e0a686d0849b 0x1e2128c71900f1 0x5343ef420d841a) (w 0x96e0a684ba84af 0x1e2008c01100f1 0x5342c241198232 0x6360a6818c84c3))) (q (q (w 0x1e2045c08b00f1 0x53458242678eaa 0xa60a6802884f7 0x442141c14d0795) (w 0x1dcc03c4111829a 0xa2e2878078850b 0x1e203ac07500f1 0x47c03c40f781ee)) (q (w 0x5d60ba8078823f 0x7ba03cc08100f1 0x5c42a54081829a 0x5c61038626829b) (w 0x9a0e6c2590399 0x2de05b836d03e6 0x7be2fb85870bd5 0x6a07dc26b01f5)))) (q (q (q (w 0xa041c541f38dd2 0x3ee13780fa840f 0x17f212cc1470bf9 0x101404041238246) (w 0xc5c01d80a68103 0x50e0308143071a 0xeca135c5ab0fe5 0x22f2137c5d50de2)) (q (w 0xa361b1820905da 0xdac00f802903a5 0xfc32e401f83ee 0x2a44b5895c8053) (w 0x8d436e85a7074a 0x86c1198180807f 0xe9419d40a9937e 0x17f20c0c2350dba))) (q (q (w 0x294a0e9c4cf03ba 0x77613f83d70422 0xe2a0fbc26f0bc1 0xfdc10484950652) (w 0x41415542358762 0x15400d426f83ea 0x19140148624851f 0xa5e23a828e852b)) (q (w 0x57c0db81eb0555 0xa120afc26f01a6 0x78a0f5c0d304e2 0x99c03c4271809e) (w 0xa6603a834f150a 0x85214dc075008d 0x2744114830b04ce 0x20a10ac07500b2)))))) (q (q (q (q (q (w 0x90c03e821d01aa 0x854000825100f2 0x1a7c08f812d03ee 0x6b414c806b03d2) (w 0x1d402c82710536 0xc240fc889a80f3 0xa6c0d6829900f2 0x1d402c869f05fe)) (q (w 0x1e60f482710a6e 0x18fc0a680c302e1 0x1bd430b8279025a 0x18ec00a86430bde) (w 0x1640f480790bb2 0x1a7c147401580ea 0x10200ac01500ea 0x28c233407980ea))) (q (q (w 0x1f0c05d8119014a 0xa1412880f700b6 0x13c0d682290516 0x5403a807900d6) (w 0x20e0c089c680b7 0x35609680d303b9 0x3540ba823f0279 0x99c08f808301c2)) (q (w 0x17c05c89d110ee 0x1d400184d1077e 0x297c34e40d58002 0x10403580d503f2) (w 0x17c13380b900fa 0x540f4853700b6 0x3de03a8c3b00b2 0x6c18080d500d5)))) (q (q (q (w 0x3dc0f4853700b6 0x16e03a8c3b002a 0x5e41168231036d 0x4e40af8c8481ab) (w 0x10c1288c5081ef 0x16c04580f70436 0xe541034015802a 0x22e25b84e880b7)) (q (w 0x10ba07bc399025a 0x87c07441198422 0x1744060857f0bce 0x8444c48220823f) (w 0x57e26785fc829b 0x6220b8c1d30efd 0x140a0bac2091532 0x2a44e884d102c6))) (q (q (w 0x2a6119807503d2 0x3de16b829d01ed 0x7240fc80970d39 0x1e403580f7083e) (w 0x1d402c8015018e 0x17ea04bc0a903d2 0x31c00a40a9839a 0x219c2d0820c81ef)) (q (w 0x2e403e8337069a 0x8a4185829d00be 0x17e03a805913a2 0x58e03a87c304a1) (w 0x1e4027805f00d5 0x1d461d80f702c6 0x11a202fc1e9012e 0x4640cf4075838a))))) (q (q (q (q (w 0x4402340798326 0x1e45b181b7020a 0x4e4069805f00aa 0x11e14b805e8023) (w 0x67c25583350299 0x4429b805f008e 0x440c184c28023 0x5fa008c05f00aa)) (q (w 0x7ac0db84f7032a 0x17c137805501a6 0x9cc45d82ea808f 0x1d40b3407986c6) (w 0x1e427d84d10076 0x10c0b082bd028a 0x9bc10c821b033a 0x5400880470986))) (q (q (w 0x4609681e900be 0x17dc2f5872b0bf9 0x70c2ec40158bea 0x10e2f085df0bce) (w 0x1c2a008c1a70021 0x894201404782de 0xfe01f89c680bf 0xaaa03acc9d0035)) (q (w 0xaaa03cc1f50216 0x2adc1a681d707e6 0xfec3da40978766 0x189a049c093044e) (w 0xa2425f4097812e 0x5c33440d38226 0x3de117848a802f 0xe3a082c42b08b9)))) (q (q (q (w 0x95a08cc9d10f46 0x4b6008817d18a2 0xe32072c0e509e9 0x18427a824f007a) (w 0x204008826104ea 0x4e602c801104a6 0x9ec2688275049d 0x25c2f641458022)) (q (w 0x51204bc6150c5e 0x4e609c807904aa 0x25b405c41458332 0x5140bf824d0132) (w 0x4e602780110272 0x18412788b7004d 0x204008826101f6 0x9e02c801104a6))) (q (q (w 0x400181a50475 0x9e07b8011004e 0x34c4c784191975 0x95404b8093147a) (w 0x9e008802700f2 0x5fc046808301c1 0x13c09c80270342 0x30c025846a804f)) (q (w 0x236008824f0103 0x24e0088065065d 0x2cd2013c1b1004d 0x17842ef80d38726) (w 0x17642e8857f0bce 0x9c05e80d10946 0x69407c813a817b 0x95a07cc25709ea)))))))) (q (q (q (q (q (q (q (w 0x10a049c0110126 0x13c33b801b0946 0x10e05e8011004e 0x38203bc0770bed) (w 0x12c01c899f02f2 0x12e03c86ab147a 0x185431787710c59 0x12c17286270c6a)) (q (w 0x18c172404b8942 0x23c0e881d7156e 0x12e025819d013e 0x12fc20c86a1012d) (w 0x44c65d879b0046 0x4402580010006 0x3442508043004e 0x2640a587f28047))) (q (q (w 0x11cc64f863b05be 0x34424f802308ee 0x66421e80238086 0x15cc13b855a804f) (w 0x10e12081db0af2 0x9c01180070259 0x9aa011c1df000f 0x125c23c864305be)) (q (w 0x9e0b980990036 0x1d4011804f000e 0x8c0968007009e 0x23b402780268097) (w 0x1c0258017012a 0x115c0da40078046 0x2da00bc069030e 0x8e21b80830746)))) (q (q (q (w 0x8c0708237002d 0xcf418680890252 0x13ec1c7838d0172 0x39401e80350072) (w 0x159a00bc00709ea 0x5a013cb7b01da 0x5e0ef801104c2 0x12e000800301f1)) (q (w 0x117200bc011002e 0x43c27386b10852 0x26435587b90286 0x9540bf84370376) (w 0x984027824f019e 0x2d2203ac4370022 0x2e408880e10156 0x404a805109a2))) (q (q (w 0x5c003808300ea 0x7a03ac01104c2 0x124c648401f886e 0x20e027801b08f2) (w 0x20c32186ff0c89 0xe4405880e1003e 0xec067838d043a 0x26435580a715d2)) (q (w 0x70200fc2610376 0x2e410d8a03038e 0x134427d8489007a 0x7e130804f003e) (w 0x8c06a8be902f1 0x330a011c245000a 0x83c40b8429021e 0x8c0bd86850706))))) (q (q (q (q (w 0x2d2405580e1009a 0x2e4088830d0326 0x1444e884d104ae 0x1d400f8001012a) (w 0x5c003801104c2 0x5e21b817e800f 0x1c00fc43d0341 0x281411d4023809e)) (q (w 0x4ec10c404d8022 0x5f4502825680a3 0x4b400340758022 0x1c01182030046) (w 0x8e0b580e8800f 0xac02381a50e15 0x63c02f81b6808f 0x2a041c1370866))) (q (q (w 0x20c41a818f00be 0x32404980af0866 0x44027802b008e 0xac0d08437000e) (w 0x192005c007009e 0x2404880b90192 0x61400380110016 0x12c003802b009e)) (q (w 0x2e003802b0022 0xebc16a89cd0689 0x89c1e387b70f92 0x2fc12b80e70172) (w 0x594008817d00ea 0x7e027801e808f 0x1e00580070056 0x1502005c0650171)))) (q (q (q (w 0x128c2e885d517ba 0x13d4098801101a2 0x22f2025c0070196 0xd8c1ba82eb150e) (w 0x19dc021811e80bf 0x2e065800a8087 0x614032c0090122 0x4402780070096)) (q (w 0x1c5401d82f08097 0x20e35580650132 0x17e02f83f10609 0x17c25e81ff09bd) (w 0x2641b1886f0692 0x11c202fc6ab12da 0x19c42c8816b043e 0x17c00d84971922))) (q (q (w 0x194060896d0106 0x17e02786ab00c6 0x17c02780b30d85 0x19600880070096) (w 0x47403881050135 0xaac093872d081a 0x4403c81f51412 0x1c027825502e6)) (q (w 0x18d45a0854880f3 0x128430a862f0c5a 0x13c33b80150036 0x4400ac04f002e) (w 0x17c03280cb00f2 0x5e00880070096 0x5c004808f0015 0x2600380110096)))))) (q (q (q (q (q (w 0x26004812d003e 0x42005c36305ed 0x24001800101f2 0x2c15e80148007) (w 0x2e447680cb000a 0x27f40284005812a 0x2d6c0ea80dd102e 0x30406580010222)) (q (w 0x73c04a80b90042 0x440048003000a 0xe00380c7000e 0xe00180cd000d) (w 0x162b381db0ba9 0x3014003c1070269 0xc2004c27f04fa 0x72400d400b888e))) (q (q (w 0x7f407e834a802b 0x14dc230831b00d6 0xe4405a40178006 0xc45ec80b4803f) (w 0x12e2f580218006 0x3c4243819102b9 0x17cc2538146809f 0x12c10084370bfa)) (q (w 0xc2025c0030bea 0x17ec1ac85eb0766 0x2032028c5630bde 0x7e00185fd003e) (w 0x6c00b807d0201 0xd64028801f086e 0xc02587230bf6 0x5e2f785d10ac6)))) (q (q (q (w 0x7e2b184ed0bdd 0x7c0f284370315 0x17bc00b80590ba2 0x6fc50440178ac6) (w 0x13a00fc0030022 0xb4c2f984a70206 0xc008801f086e 0x150c17182ca803f)) (q (w 0x27406584250cee 0x17ac13f806706e6 0x440018a090bee 0x13e2fa82590097) (w 0xe644c1809b0281 0x964028c00304fe 0x17d400f86e9009e 0x16200fc0170ba2))) (q (q (w 0x82416b404f8152 0x19612c800300bf 0x78409140678bea 0x19c02c84dd06a6) (w 0x1c8c00b85630bee 0x19e2fa801f0bf6 0x13c2fa872300c9 0x5c00f8067086e)) (q (w 0xc13180178ba2 0x86c55284e2803f 0x86a027c003033e 0x3dc0048b610d76) (w 0xc0cf83bb04fe 0x13c01e896680cb 0x17dc001819f0436 0x19e2f780170bd6))))) (q (q (q (q (w 0x19c21b805501dd 0x7e00b801f0bda 0x154031815b0bd9 0xfb422640638bf6) (w 0x67c10b8beb06de 0x440258a090182 0x3645f5404b8006 0x67c02580c100a2)) (q (w 0x5c00f80630006 0x15ac22385d8802f 0xc01880110042 0xc0188197002e) (w 0x86200fc011002e 0x1f2401e86070162 0x82403980b506ca 0x3cc0d18a528043))) (q (q (w 0x3dc00481d7040a 0x7c001801704fe 0x158434e80d68097 0xc0406b40638dbe) (w 0x79c06b40678bb2 0x18e03380630baa 0x18c039cbe301b5 0x12e00f80590096)) (q (w 0x15cc0bb814f0cd1 0x1643518ab70bc2 0x4402582d1003e 0xadc010401f802e) (w 0x12e00184370402 0xc2c149834d0255 0x1640048265040a 0x6c0fc85a88013)))) (q (q (q (w 0x15e40a3857080c7 0xb4c004801500c6 0x12c61d805901b2 0x2600f8003086e) (w 0x159c2ea807f004d 0x30ec02c80110012 0x7c21b80170096 0x76403f80ec8013)) (q (w 0x30ec004856b0bb2 0x4421b804b00b2 0xd92004c01f002e 0x7a013c2190896) (w 0xbec013404b886e 0x1ac0cd81fd07ee 0x14dc03cc01b00c7 0x24001804b0d4a))) (q (q (w 0x107c109869c8097 0xf409d40838036 0x300c022821d0432 0x30cc2b7408f8022) (w 0x644008808f0aee 0x82c31d408f804a 0x23c2b586170c86 0x1a8c02c80530036)) (q (w 0x240258437150a 0x1640418017003e 0x14e02580090d46 0x8dc05c80190505) (w 0x38411c8081011a 0xeb407f821d0432 0x179403785e7007e 0x98402985610bb2))))))) (q (q (q (w 0xb4400f80170006 0x12c008800900b2 0x9fc1cc808a8013 0x5c02180198006) (w 0x2406080cb0022 0x114c21a8824803f 0x10dc1468175004e 0x6cc34e403f81b2)) (q (w 0x14742b740438036 0x10c00281db180e 0x64401f80591876 0x1c402880d917d6) (w 0x16c00b801f086e 0xc06080cb0022 0x1a242f340058012 0x177c2f082e30032))) (w 0x442ea80cb0a82 0x33 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1589363),(2,75263233203372927501926455),(3,76473745668173270095298674),(4,8265069193210631733400),(5,72543481790275540929077273),(6,136353804632186),(7,15033966698),(8,1589294),(9,14161666199),(10,138550679879734),(11,927848188752363584),(12,616566683415258936007625023542),(13,999542),(14,1013428126544494616),(16,9298167937677873758322),(17,35738154819601),(18,11946385495),(19,118211325952114),(20,76170813101845037817012303),(21,1581239),(23,16980295873),(24,131955824672880),(27,118209714733110),(32,126458199982202),(33,76167934977392634254254130),(34,13556785240),(35,9298167937677538115777),(38,1139517368487198854),(39,13020618890),(40,1139547611097473218),(42,1499259),(43,9150512855415328997454),(44,14362787926),(45,15101239410),(46,76473413518688606007746674),(47,139103322169458),(48,139103053611202),(49,74961739712815507346251890),(50,626472924366119509122962874520),(51,1135030263614275671),(53,1458299),(54,680108418677530674),(57,1135039059707428951),(58,113812473831558),(59,1080969473484251200),(60,74961739712815507346210930),(61,1121514514984124530),(86,4464575984431777832985),(105,4612194984015662948381),(108,16174719090),(111,9298028276052719427599),(113,4362534960),(117,616563962963247941515067539570),(123,139104932987061),(126,76473745605120128278085746),(128,4538444042562338758678),(132,563003285573967897),(134,9335174030109561127026),(138,1139522869334130802),(139,8855256846250652647471),(140,14094549170),(141,1035927981061619759),(144,1121515617918664857),(146,12281856078),(153,9335174024612338483314),(158,98968060395688),(164,1080987069696835665),(168,8892344074404938547394),(169,105561304514624),(170,8264789925495929651214),(171,9150666030035837517881),(172,37783470306988181324046392),(175,1135012667468898368),(178,14430101639),(180,97311141625903),(184,76171477085540954484973623),(190,1695883),(198,1080969475833339951),(205,1482875),(207,12282388594),(212,16643997751),(213,963876433330921496),(214,13020323963),(215,9150449851753615007760),(219,98967590625448),(220,136904366006386),(222,1134987379708313723),(228,138550679920694),(229,117659958984759),(241,136354878374010),(243,138552290533454),(246,126452226809958),(247,72543150100193774236524608),(248,1121523315238314098),(249,963875885588365376),(253,16643973175),(260,14430134386),(265,4538444042564486488089),(273,510089329938044392780948045871),(276,873796743262683250),(282,1135043460707573874),(292,134150284525615),(293,94569476775983),(295,9334926279898353942575),(298,139100503212171),(300,1135012667133354048),(301,873774203005714479),(305,14429905010),(306,1139547610090717298),(310,1008923972597448768),(319,139104933027954),(320,14295916658),(323,36876702119272117116084271),(328,1035945575865442438),(330,76170813146919522501001340),(334,134704335839346),(344,113263389532298),(355,43985767317518),(357,62129655382064),(359,6510313552),(360,1116998272919207993),(363,16980386002),(376,16980385994),(384,138553498493024),(403,1135030814041866418),(408,117659958960234),(417,1121520566459342962),(474,7896134317234737037464),(477,1139547610090496114),(497,9150404794861318799407),(499,1116998272918962240),(507,134155586953330),(520,134155586691186),(521,101167352037490),(527,138555109105784),(547,508942495712141337),(568,35738154827823),(575,1035933479626268736),(579,14429634674),(624,1139547610493419634),(625,12282151026),(667,1884387),(674,544971292731129894),(679,8486322008206566809616),(717,136355885326525),(827,1080969473349263407),(846,138548666654744),(849,136353804632183),(850,136354878374007),(855,109962371203209),(886,1135024766056366199),(903,864771402401169472),(914,1117015865104982112),(929,1134992875118403645),(972,1654877),(996,1720525),(1063,9039899997201130422428),(1122,4353895502396998934550),(1142,13892763783),(1217,1139544862318362829),(1256,14094549130),(1284,131956832059439),(1297,1139544858761191562),(1345,138548129783824),(1366,8855364996965891448886),(1371,62126769504303),(1415,139104395952301),(1517,103916131229862),(1521,138554572234864),(1525,1135012671294685340),(1565,126458199982199),(1567,1121530463137374361),(1596,9298122867041077305433),(1597,1117024663345487984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x10dc0288c3b0029 0xc00280370032 0x92002c009002e 0xb5c02c801b00ba) (w 0xc02f839905e2 0x64401240158012 0x7ec00a801b0086 0x6602c800505a2)) (q (w 0x1a8c00d80150391 0xda00ac0050032 0xc00a801d0016 0x2e0088009002e) (w 0x5441bf82690769 0x16c02f839905e2 0x64402140158006 0x16400d80250392))) (q (q (w 0x1a9429b8015046a 0x14168800b086e 0x31ea002c0090006 0x104c0eb801b156e) (w 0xc03282550216 0x1a2004c0550022 0xaec07a818d0066 0x241d7823d04d2)) (q (w 0x38442784110a6e 0x4641c682810162 0x4fc01e824b006a 0x86c10b82630002) (w 0x67c00b8011009e 0xe32004c003000a 0x86c10b803d0b36 0x14dc20883bb009e)))) (q (q (q (w 0xc002819f086e 0x1abc0b480688017 0x2fac13482bb17b6 0xe3405883af01c2) (w 0x92c01a821d0502 0x85c08c813f007a 0xc0cf804f0436 0x14004800b0022)) (q (w 0x19dc2384009802e 0x67c10b80cb043a 0x1400b80110006 0x36419340158012) (w 0xc002819f0016 0x17ea002c0150012 0x158c2e885f3015a 0x2e13f83f68013))) (q (q (w 0x2e200ac43d0009 0x99412480130e1e 0xc161801104fe 0x129c2fa82590a6e) (w 0xb0c09285d10be6 0x5e00280150006 0x440be88ed049d 0x99412480130033)) (q (w 0xc29b801104fe 0x1a742238be28027 0x30ec00d801d8392 0x4940be825b02ca) (w 0xc21c80110586 0x1400a80170026 0x5f40b282288027 0x6c00bc00300d6))))) (q (q (q (q (w 0x494352800900b2 0x4c00180050586 0x62004c011002a 0x1ac0d6819100da) (w 0x4c35282d10036 0x141618125002a 0x45c008401f8006 0x4c00f800905a2)) (q (w 0xc00282c3024a 0x7200fc0050872 0xb0c09280110872 0x7c0048003000a) (w 0x49400a801303c6 0x1600280030586 0x3aa004c1ed0cb9 0xc0f882090f92))) (q (q (w 0xaa406f82c68027 0x18945f1804505be 0x4c017826d18f2 0x10f421b800f099e) (w 0x3e00282470022 0x6e400b80fd0041 0x231200ac0030a6e 0x1640d5800900fe)) (q (w 0x1ac0c88015005e 0x140158011001e 0x40420f400989fa 0x9c03e822b0d3a) (w 0x13f40018017090e 0x107a007c0050012 0xbc02c81ab0426 0x2400784fd0056)))) (q (q (q (w 0x2600280cd000a 0x1401580130395 0x11c010400f8012 0x14dc00583430006) (w 0x1040018005001e 0x14004802b001e 0x12004c0090352 0x26004800b819a)) (q (w 0x140158003006d 0x4242f3400f8012 0x1764007802f00b2 0x2fc004857f0ac2) (w 0x1600580050056 0x48461f83a1000d 0xc07b813304fe 0x102c2704007800a))) (q (q (w 0xc132810d06f2 0x5c420f4009800a 0x3e0af85f48017 0x55416782a90f31) (w 0x5617380490027 0x6f400bc08511d9 0x54541401d82fa 0x740f380c30602)) (q (w 0x14008800717c6 0x7ba00ac437035a 0x224042805900ea 0x17bc2fd80770172) (w 0x121a00ec1ad000a 0x7e00280030112 0x18f40aa841b0595 0x38a009c16d0026)))))) (q (q (q (q (q (w 0x5b40098049035e 0x4c02b86168027 0x1400880c30292 0x7c02c8015003a) (w 0x30c33b80e28027 0x14008801302ae 0x1d2009c015003a 0x140098019010a)) (q (w 0x2c55b4013835a 0x7400981c917c6 0x4e21b80150022 0xcc437680d30afd) (w 0x19c05d801b0952 0x96a00ac059000a 0x1ca00bc17d002e 0x7c02c81f3002a))) (q (q (w 0xf9a003c0070026 0xa1a00ac0070026 0x7ec39285e5155a 0x44018843d0036) (w 0x3400380130006 0x1e0038013002a 0x1400180170021 0x1e21b8006801b)) (q (w 0x1c008800d1411 0x5606180048027 0x1ea00bc47f02a5 0x6600180050112) (w 0x8a00bc00f002d 0x6c2678a830e86 0xa5461d8011002e 0x4c29b80090032)))) (q (q (q (w 0x1405d8015000e 0x14dc00180788013 0x5e00380090d4a 0x662f782230be5) (w 0x15042ab854f0a89 0x2400b80590032 0x6440088007002a 0x294153401d80d6)) (q (w 0x401d82910172 0x113c08a82b1005a 0x4f4274898308a2 0xe2c1c68b0f053a) (w 0x66c03580050006 0x4bc22c82a68003 0x28c09b81b7081e 0x87410c80a50142))) (q (q (w 0x13408d829107c6 0x66c0028011010a 0x2742000c00100c2 0x86401c8a23053a) (w 0x405c8471043a 0x5ac03580110006 0x16400c8013003a 0x1c00a8009002e)) (q (w 0x24352801b0022 0x56402c4001800e 0x18c0e4800b0052 0x107c0f38301001e) (w 0x1a94000801b0a6e 0x5400380030012 0x600280c7001a 0xc000808709c5))))) (q (w 0x600280c5000a 0x974000400384be 0x3071e 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1439,Z2652,Z4082⟩,⟨(R u79 Z539 79),Z1780,Z2992,(R u79 Z539 79)⟩,⟨Z917,Z2055,(R u63 Z3240 63),Z917⟩,⟨Z1224,Z2274,Z3946,Z1224⟩⟩,⟨⟨(R u65 Z126 65),Z1519,(R (R Z2721 u55 55) u181 181),Z4111⟩,⟨(R u80 Z596 80),(R u98 Z1839 98),(R u63 Z3030 63),(R u80 Z596 80)⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3488,(R u82 Z999 82)⟩,⟨Z1277,(R u109 Z2363 109),Z3999,Z1277⟩⟩,⟨⟨Z276,(R u63 Z1562 63),(R u127 (R u119 Z2852 119) 127),Z4138⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1108 82),Z2211,Z3901,(R u82 Z1108 82)⟩,⟨(R Z1366 u155 155),(R (R Z2459 u16 16) u176 176),Z4026,(R Z1366 u155 155)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 (R u65 Z1695 65) 98),Z2921,(R Z4159 u117 117)⟩,⟨(R u80 Z829 80),Z2020,Z3220,(R u80 Z829 80)⟩,⟨(R u119 Z1168 119),Z2254,Z3923,(R u119 Z1168 119)⟩,⟨Z1404,(R u98 (R u82 Z2587 82) 98),Z4046,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1443,Z2683,(R Z4094 u117 117)⟩,⟨(R u79 Z545 79),Z1792,Z2998,(R u79 Z545 79)⟩,⟨Z951,Z2060,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z951⟩,⟨Z1228,(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3954,Z1228⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1529 93),Z2768,Z4117⟩,⟨Z607,Z1852,(R u63 Z3037 63),Z607⟩,⟨(R u82 Z1010 82),(R u98 Z2157 98),Z3639,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),Z2369,(R Z4008 u117 117),(R u82 Z1316 82)⟩⟩,⟨⟨Z310,(R (R Z1629 u16 16) u160 160),(R (R Z2881 u55 55) u184 184),(R Z4144 u117 117)⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R Z1983 u55 55) u167 167),(R (R Z3122 u123 123) u128 128),(R u80 (R u79 Z811 79) 80)⟩,⟨(R u82 Z1119 82),(R (R Z2221 u111 111) u123 123),Z3907,(R u82 Z1119 82)⟩,⟨Z1375,(R u80 Z2474 80),Z4030,Z1375⟩⟩,⟨⟨Z402,(R u98 Z1735 98),(R Z2938 u185 185),Z4163⟩,⟨(R u82 (R u65 Z866 65) 82),Z2039,(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,Z2258,Z3929,Z1182⟩,⟨Z1423,(R (R Z2619 u55 55) u179 179),Z4066,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1478 93),Z2693,Z4100⟩,⟨(R u79 Z551 79),Z1798,Z3015,(R u79 Z551 79)⟩,⟨Z961,(R u109 Z2096 109),(R u63 Z3268 63),Z961⟩,⟨Z1235,Z2329,Z3959,Z1235⟩⟩,⟨⟨(R Z189 u66 66),(R u93 Z1534 93),Z2799,Z4121⟩,⟨(R u80 Z713 80),(R Z1901 u117 117),(R Z3092 u188 188),(R u80 Z713 80)⟩,⟨Z1023,(R u98 Z2163 98),Z3823,Z1023⟩,⟨(R u82 Z1325 82),(R u63 Z2388 63),Z4016,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u80 Z1644 80),(R u119 Z2888 119),Z4150⟩,⟨(R u80 Z816 80),Z1988,(R u63 Z3135 63),(R u80 Z816 80)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2230,(R Z3913 u117 117),(R (R Z1153 u55 55) u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2488,Z4035,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1740 98),Z2958,Z4167⟩,⟨(R u82 Z903 82),Z2043,(R Z3228 u125 125),(R u82 Z903 82)⟩,⟨Z1202,Z2265,(R Z3935 u117 117),Z1202⟩,⟨Z1427,(R u119 Z2626 119),Z4072,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),Z2699,Z4107⟩,⟨(R u79 Z557 79),(R u98 Z1828 98),(R u63 Z3023 63),(R u79 Z557 79)⟩,⟨Z967,Z2106,(R u63 Z3272 63),Z967⟩,⟨(R u93 Z1267 93),(R u109 Z2358 109),Z3988,(R u93 Z1267 93)⟩⟩,⟨⟨(R u65 Z232 65),Z1540,(R u127 (R u119 Z2840 119) 127),Z4134⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u98 Z1937 98),Z3111,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u93 Z1063 93),(R Z2195 u171 171),Z3895,(R u93 Z1063 93)⟩,⟨(R u82 Z1332 82),Z2435,Z4021,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z335 79),(R u34 (R u1 Z1663 1) 34),(R u119 Z2895 119),Z4155⟩,⟨(R u80 Z820 80),(R u119 Z2003 119),(R Z3198 u190 190),(R u80 Z820 80)⟩,⟨Z1158,Z2242,Z3917,Z1158⟩,⟨Z1397,(R u34 (R u18 Z2561 18) 34),Z4041,Z1397⟩⟩,⟨⟨(R Z510 u66 66),Z1763,(R (R Z2964 u123 123) u125 125),(R Z510 u66 66)⟩,⟨(R u82 Z910 82),Z2051,(R u63 Z3235 63),(R u82 Z910 82)⟩,⟨Z1214,Z2269,Z3939,Z1214⟩,⟨Z1433,(R u119 Z2633 119),Z4076,Z1433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1440,Z2678,Z4086⟩,⟨Z541,Z1781,Z2994,Z541⟩,⟨Z935,Z2056,(R u63 Z3242 63),Z935⟩,⟨Z1225,Z2275,Z3948,Z1225⟩⟩,⟨⟨(R u65 Z127 65),Z1520,(R (R Z2722 u55 55) u181 181),Z4112⟩,⟨(R u80 Z597 80),(R u98 Z1840 98),(R u63 Z3031 63),(R u80 Z597 80)⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3496,(R u82 Z1000 82)⟩,⟨(R u93 Z1280 93),(R u109 Z2364 109),Z4000,(R u93 Z1280 93)⟩⟩,⟨⟨Z281,(R u63 Z1571 63),(R u119 (R Z2855 u117 117) 119),Z4139⟩,⟨(R u80 (R u79 Z808 79) 80),Z1958,(R (R Z3119 u123 123) u128 128),(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1109 82),(R (R Z2217 u111 111) u123 123),Z3903,(R u82 Z1109 82)⟩,⟨(R Z1367 u155 155),(R (R Z2460 u16 16) u176 176),Z4027,(R Z1367 u155 155)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R Z1729 u2 2) 34),(R Z2933 u185 185),(R Z4160 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,Z3221,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1171 119),Z2255,Z3925,(R u119 Z1171 119)⟩,⟨Z1413,Z2594,Z4047,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1444,Z2690,Z4096⟩,⟨Z546,Z1794,Z3003,Z546⟩,⟨Z952,Z2064,(R u63 Z3265 63),Z952⟩,⟨Z1229,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),(R Z3956 u117 117),Z1229⟩⟩,⟨⟨Z184,(R u93 Z1530 93),Z2793,Z4118⟩,⟨(R u80 Z610 80),(R u109 Z1880 109),Z3042,(R u80 Z610 80)⟩,⟨(R u82 Z1011 82),(R u98 Z2158 98),Z3647,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),Z2374,Z4010,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1630 u16 16) u160 160),(R (R Z2883 u55 55) u184 184),Z4146⟩,⟨(R u80 (R u79 Z812 79) 80),(R (R Z1984 u55 55) u167 167),(R Z3123 u128 128),(R u80 (R u79 Z812 79) 80)⟩,⟨(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3909,(R u82 Z1120 82)⟩,⟨Z1381,(R u80 Z2476 80),Z4031,Z1381⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1736 98),Z2946,Z4164⟩,⟨(R u18 (R Z900 u2 2) 18),Z2040,(R (R Z3225 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,Z2259,Z3931,Z1190⟩,⟨Z1424,(R (R Z2620 u55 55) u179 179),Z4067,Z1424⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R u93 (R Z1494 u77 77) 93) u95 95),Z2694,Z4102⟩,⟨Z554,(R u34 Z1810 34),Z3016,Z554⟩,⟨Z963,(R u109 Z2097 109),(R u63 Z3269 63),Z963⟩,⟨(R u93 Z1262 93),Z2345,Z3981,(R u93 Z1262 93)⟩⟩,⟨⟨(R Z191 u66 66),(R u93 Z1535 93),(R Z2802 u117 117),Z4122⟩,⟨Z716,(R u34 Z1911 34),(R Z3093 u188 188),Z716⟩,⟨(R u93 Z1051 93),Z2170,Z3848,(R u93 Z1051 93)⟩,⟨(R u82 Z1328 82),(R u63 Z2390 63),Z4017,(R u82 Z1328 82)⟩⟩,⟨⟨Z332,(R u80 Z1646 80),(R u119 Z2889 119),Z4152⟩,⟨(R u80 Z817 80),(R u119 Z1996 119),Z3177,(R u80 Z817 80)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2233,Z3914,(R (R Z1154 u55 55) u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2499,Z4037,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),(R u65 Z452 65)⟩,⟨(R u82 Z906 82),Z2044,(R Z3229 u128 128),(R u82 Z906 82)⟩,⟨Z1210,Z2266,Z3936,Z1210⟩,⟨Z1428,(R u119 Z2627 119),Z4073,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z2708,Z4108⟩,⟨Z558,(R u98 Z1829 98),(R u63 Z3024 63),Z558⟩,⟨Z969,(R u109 Z2109 109),(R u63 Z3273 63),Z969⟩,⟨(R u93 Z1268 93),(R u109 Z2359 109),Z3992,(R u93 Z1268 93)⟩⟩,⟨⟨(R u65 Z233 65),Z1541,(R u127 (R u119 Z2841 119) 127),Z4135⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1942 98),Z3112,(R u80 (R u79 Z804 79) 80)⟩,⟨(R Z1072 u117 117),(R Z2196 u171 171),Z3896,(R Z1072 u117 117)⟩,⟨Z1341,(R Z2456 u176 176),Z4022,Z1341⟩⟩,⟨⟨(R u79 Z340 79),(R u98 (R u65 Z1689 65) 98),Z2897,Z4156⟩,⟨(R u80 Z821 80),(R Z2006 u111 111),(R Z3199 u190 190),(R u80 Z821 80)⟩,⟨(R u119 Z1159 119),Z2250,Z3918,(R u119 Z1159 119)⟩,⟨Z1400,(R u98 (R u82 Z2577 82) 98),Z4043,Z1400⟩⟩,⟨⟨(R Z511 u66 66),Z1770,Z2965,(R Z511 u66 66)⟩,⟨(R u82 Z912 82),Z2052,(R u63 Z3236 63),(R u82 Z912 82)⟩,⟨Z1216,Z2271,Z3942,Z1216⟩,⟨Z1436,(R u119 Z2639 119),Z4077,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1441,Z2681,Z4090⟩,⟨(R u79 Z543 79),Z1789,Z2995,(R u79 Z543 79)⟩,⟨Z948,Z2057,(R u63 Z3243 63),Z948⟩,⟨Z1226,(R u109 Z2307 109),Z3949,Z1226⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1527 93),Z2753,Z4113⟩,⟨(R u80 Z598 80),(R u98 Z1841 98),(R u63 Z3035 63),(R u80 Z598 80)⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3606,(R u82 Z1007 82)⟩,⟨Z1285,(R u109 Z2365 109),Z4004,Z1285⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1574 u15 15) u29 29),Z2859,Z4140⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R Z1979 u55 55) u167 167),(R (R Z3120 u123 123) u128 128),(R u80 (R u79 Z809 79) 80)⟩,⟨(R u82 Z1113 82),(R Z2218 u111 111),Z3905,(R u82 Z1113 82)⟩,⟨Z1369,(R (R Z2461 u16 16) u176 176),Z4028,Z1369⟩⟩,⟨⟨Z349,(R u98 Z1730 98),(R Z2934 u185 185),(R Z4161 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2025,Z3222,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u119 Z1174 119),Z2256,Z3927,(R u119 Z1174 119)⟩,⟨Z1414,(R (R Z2615 u55 55) u179 179),Z4048,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1445,Z2691,Z4097⟩,⟨Z548,Z1795,Z3004,Z548⟩,⟨Z953,(R u109 Z2091 109),(R u63 Z3266 63),Z953⟩,⟨Z1230,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3957,Z1230⟩⟩,⟨⟨Z187,(R u93 Z1532 93),Z2794,(R Z4119 u117 117)⟩,⟨Z615,(R u109 Z1887 109),Z3071,Z615⟩,⟨(R u82 Z1012 82),(R u98 Z2160 98),Z3756,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),Z2375,Z4012,(R u82 Z1322 82)⟩⟩,⟨⟨Z329,(R (R Z1631 u16 16) u160 160),(R (R Z2884 u55 55) u184 184),Z4147⟩,⟨(R u80 (R u79 Z813 79) 80),Z1985,(R u63 Z3125 63),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1129,Z2223,Z3911,Z1129⟩,⟨(R Z1388 u95 95),(R u80 Z2479 80),Z4032,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1737 98),Z2947,Z4165⟩,⟨(R u82 Z901 82),Z2041,(R (R Z3226 u125 125) u128 128),(R u82 Z901 82)⟩,⟨Z1191,Z2261,Z3933,Z1191⟩,⟨Z1425,(R u119 Z2621 119),Z4068,Z1425⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u93 Z1495 93) u95 95) u125 125),Z2696,Z4103⟩,⟨(R u79 Z555 79),(R u98 Z1826 98),Z3017,(R u79 Z555 79)⟩,⟨Z964,(R u109 Z2102 109),(R u63 Z3270 63),Z964⟩,⟨Z1264,(R u109 Z2356 109),Z3982,Z1264⟩⟩,⟨⟨(R u65 Z226 65),(R u93 Z1536 93),(R Z2804 u117 117),Z4123⟩,⟨(R Z722 u77 77),(R u98 Z1932 98),(R Z3094 u188 188),(R Z722 u77 77)⟩,⟨Z1052,(R Z2191 u171 171),Z3855,Z1052⟩,⟨(R u82 Z1329 82),(R u63 Z2399 63),Z4019,(R u82 Z1329 82)⟩⟩,⟨⟨Z333,(R u80 Z1649 80),(R u119 Z2891 119),(R Z4153 u117 117)⟩,⟨(R u80 Z818 80),Z1997,Z3184,(R u80 Z818 80)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2236,Z3915,(R (R Z1155 u55 55) u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2537 u117 117),Z4038,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z455 u77 77),(R u98 (R Z1745 u66 66) 98),(R (R Z2960 u123 123) u125 125),(R Z455 u77 77)⟩,⟨(R u82 Z907 82),Z2045,(R u63 Z3232 63),(R u82 Z907 82)⟩,⟨Z1211,Z2267,Z3937,Z1211⟩,⟨Z1429,Z2630,(R Z4074 u117 117),Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1500,Z2709,(R Z4109 u117 117)⟩,⟨Z562,(R u98 Z1836 98),(R u63 Z3025 63),Z562⟩,⟨(R u82 Z997 82),Z2114,(R u63 Z3274 63),(R u82 Z997 82)⟩,⟨(R u93 Z1273 93),(R u109 Z2361 109),Z3994,(R u93 Z1273 93)⟩⟩,⟨⟨(R u65 Z239 65),Z1552,(R u127 (R u119 Z2849 119) 127),(R Z4136 u117 117)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1943 98),Z3113,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1103 82),Z2200,Z3899,(R u82 Z1103 82)⟩,⟨(R Z1363 u155 155),(R (R Z2457 u16 16) u176 176),Z4023,(R Z1363 u155 155)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 (R u65 Z1692 65) 98),(R Z2911 u128 128),Z4157⟩,⟨(R u80 Z822 80),Z2011,(R Z3200 u190 190),(R u80 Z822 80)⟩,⟨(R u119 Z1162 119),Z2252,Z3921,(R u119 Z1162 119)⟩,⟨Z1401,(R u98 (R u82 Z2583 82) 98),Z4044,Z1401⟩⟩,⟨⟨Z512,Z1777,Z2966,Z512⟩,⟨(R u82 Z914 82),Z2053,(R u63 Z3237 63),(R u82 Z914 82)⟩,⟨Z1217,Z2272,Z3943,Z1217⟩,⟨Z1437,(R Z2644 u123 123),Z4078,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1442,Z2682,Z4092⟩,⟨(R u79 Z544 79),Z1790,Z2997,(R u79 Z544 79)⟩,⟨Z949,Z2059,(R u63 Z3246 63),Z949⟩,⟨Z1227,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3950,Z1227⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1528 93),Z2755,Z4115⟩,⟨(R u80 Z604 80),Z1850,(R u63 Z3036 63),(R u80 Z604 80)⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3637,(R u82 Z1009 82)⟩,⟨(R u18 Z1306 18),Z2367,Z4006,(R u18 Z1306 18)⟩⟩,⟨⟨Z300,Z1606,(R (R Z2880 u55 55) u184 184),Z4142⟩,⟨(R u80 (R u79 Z810 79) 80),(R (R Z1982 u55 55) u167 167),(R Z3121 u123 123),(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),Z3906,(R u82 Z1115 82)⟩,⟨Z1370,Z2472,(R Z4029 u117 117),Z1370⟩⟩,⟨⟨Z353,(R u98 Z1732 98),(R Z2935 u185 185),Z4162⟩,⟨(R u82 (R u65 Z864 65) 82),Z2031,Z3223,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1176 u95 95),Z2257,Z3928,(R Z1176 u95 95)⟩,⟨Z1421,(R (R Z2616 u55 55) u179 179),Z4049,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1446,Z2692,Z4098⟩,⟨(R u79 Z550 79),Z1796,Z3013,(R u79 Z550 79)⟩,⟨Z960,Z2093,(R u63 Z3267 63),Z960⟩,⟨Z1231,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3958,Z1231⟩⟩,⟨⟨(R Z188 u66 66),(R u93 Z1533 93),Z2795,Z4120⟩,⟨(R u80 Z709 80),(R u109 Z1893 109),Z3079,(R u80 Z709 80)⟩,⟨Z1021,(R u98 Z2161 98),Z3757,Z1021⟩,⟨(R u82 Z1323 82),Z2381,Z4014,(R u82 Z1323 82)⟩⟩,⟨⟨Z330,(R (R Z1632 u16 16) u160 160),(R u119 Z2886 119),Z4148⟩,⟨(R u80 Z814 80),(R u119 Z1987 119),(R u63 Z3126 63),(R u80 Z814 80)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2229,Z3912,(R (R Z1151 u55 55) u151 151)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2482 u111 111) u128 128),Z4033,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1739 98),Z2948,Z4166⟩,⟨(R u82 Z902 82),Z2042,(R (R Z3227 u125 125) u128 128),(R u82 Z902 82)⟩,⟨Z1192,Z2262,Z3934,Z1192⟩,⟨Z1426,Z2623,Z4070,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),Z2697,Z4105⟩,⟨(R u79 Z556 79),(R u98 Z1827 98),(R u63 Z3019 63),(R u79 Z556 79)⟩,⟨Z966,(R u109 Z2103 109),(R u63 Z3271 63),Z966⟩,⟨Z1265,(R u109 Z2357 109),Z3984,Z1265⟩⟩,⟨⟨(R u65 Z227 65),Z1539,(R u127 (R u119 Z2837 119) 127),Z4133⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1936 98),(R Z3096 u188 188),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1057 93),(R Z2193 u171 171),Z3866,(R u93 Z1057 93)⟩,⟨(R u82 Z1331 82),(R (R Z2404 u15 15) u45 45),Z4020,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1654 u95 95) u128 128),(R u119 Z2892 119),Z4154⟩,⟨(R u80 Z819 80),(R u119 Z2000 119),Z3187,(R u80 Z819 80)⟩,⟨Z1156,Z2241,Z3916,Z1156⟩,⟨Z1394,(R Z2539 u117 117),Z4039,Z1394⟩⟩,⟨⟨(R Z509 u66 66),Z1746,(R (R Z2961 u123 123) u125 125),(R Z509 u66 66)⟩,⟨(R u82 Z909 82),Z2046,(R u63 Z3233 63),(R u82 Z909 82)⟩,⟨Z1213,Z2268,Z3938,Z1213⟩,⟨Z1430,(R u119 Z2632 119),Z4075,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1516,Z2720,Z4110⟩,⟨Z565,(R u98 Z1837 98),(R u63 Z3029 63),Z565⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3328,(R u82 Z998 82)⟩,⟨(R u93 Z1274 93),(R u109 Z2362 109),Z3996,(R u93 Z1274 93)⟩⟩,⟨⟨(R Z244 u77 77),(R u63 Z1560 63),(R u127 (R u119 Z2850 119) 127),Z4137⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1948 98),Z3117,(R u80 (R u79 Z806 79) 80)⟩,⟨(R u82 Z1107 82),Z2205,Z3900,(R u82 Z1107 82)⟩,⟨(R Z1364 u155 155),(R (R Z2458 u16 16) u176 176),Z4025,(R Z1364 u155 155)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R u65 Z1694 65) 98),Z2912,(R Z4158 u117 117)⟩,⟨(R u80 Z823 80),Z2019,(R Z3201 u190 190),(R u80 Z823 80)⟩,⟨Z1167,Z2253,Z3922,Z1167⟩,⟨Z1402,(R u98 (R u82 Z2586 82) 98),(R Z4045 u117 117),Z1402⟩⟩,⟨⟨Z522,Z1778,Z2989,Z522⟩,⟨(R u82 (R Z916 u66 66) 82),Z2054,(R u63 Z3239 63),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1223,Z2273,Z3944,Z1223⟩,⟨Z1438,Z2647,Z4080,Z1438⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
