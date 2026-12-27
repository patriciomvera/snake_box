import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2074841 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4501284810151336230954) (lf 130307900334283) (lf 126456051843126)) (node (lf 14161240211) (lf 127008023109831) (lf 4722911483303528562744) (lf 14362124374)) (node (lf 35736342749213) (lf 132506252353741) (lf 85771570872336) (lf 35736342749213)) (node (lf 96218677297294) (lf 51133398278171) (lf 12482723870) (lf 96218677297294))) (node (node (lf 11208351879) (lf 12953559227) (lf 7584211023) (lf 133053390143546)) (node (lf 47832447049751) (lf 15638143177) (lf 16443613373) (lf 128657893703776)) (node (lf 88521223381137) (lf 1089987672217763986) (lf 126453501706256) (lf 88521223381137)) (node (lf 131954281685136) (lf 1843415) (lf 12214255651) (lf 131954281685136))) (node (node (lf 86321394720907) (lf 4722659250934311682080) (lf 132506990543024) (lf 13826023502)) (node (lf 50029859676187) (lf 14832738507) (lf 8658034753) (lf 133056611369066)) (node (lf 10773348927599370633250) (lf 531473140380483654) (lf 10201284632) (lf 10773348927599370633250)) (node (lf 4353710855362368127014) (lf 8634112179769926238370) (lf 1876131) (lf 4353710855362368127014))) (node (node (lf 927820697673220230) (lf 11953940565911115726914) (lf 136905641320661) (lf 16241279043)) (node (lf 3394471143134332141588) (lf 13893197967) (lf 3326269) (lf 3394471143134332141588)) (node (lf 1053937981793255562) (lf 66526963769369) (lf 13087506460) (lf 1053937981793255562)) (node (lf 66524816023593) (lf 127558852591782) (lf 123156980039726) (lf 66524816023593)))) (node (node (node (lf 1597575) (lf 103916399648939) (lf 129758144512170) (lf 136351656640566)) (node (lf 116558434312338) (lf 8486430125394151096454) (lf 136905574121688) (lf 133055269191766)) (node (lf 53328528793625) (lf 8265082710607389065360) (lf 95667175669776) (lf 53328528793625)) (node (lf 35737416622097) (lf 549489187821797402) (lf 13825064990) (lf 35737416622097))) (node (node (lf 84122371432583) (lf 4362592315) (lf 7449960495) (lf 113262583201856)) (node (lf 118209782161559) (lf 50033081294923) (lf 16376365244) (lf 15436914790)) (node (lf 123705863938193) (lf 14832804051) (lf 136349106503696) (lf 123705863938193)) (node (lf 63225878470707) (lf 1843297) (lf 12885426211) (lf 63225878470707))) (node (node (lf 25840603766799) (lf 106115490054304) (lf 4501537042520553046066) (lf 1597530)) (node (lf 32437673615371) (lf 15906513101) (lf 3162371) (lf 136355683172466)) (node (lf 100617059360903) (lf 14564384979) (lf 126454038577176) (lf 100617059360903)) (node (lf 101717107957911) (lf 860261) (lf 15704809578) (lf 101717107957911))) (node (node (lf 7674566190327676371080) (lf 1876169) (lf 8121147507) (lf 117661569302606)) (node (lf 121508719763613) (lf 53331750412365) (lf 3342661) (lf 121508719763613)) (node (lf 26941189349391) (lf 136904298930391) (lf 123155772080156) (lf 26941189349391)) (node (lf 136901614297241) (lf 136905372803303) (lf 131953073193006) (lf 136901614297241)))) (node (node (node (lf 1335443) (lf 102816283967642) (lf 1941613) (lf 113262180548666)) (node (lf 17044108140551) (lf 5973352521) (lf 136904768684216) (lf 1876058)) (node (lf 35736342732825) (lf 63228026200147) (lf 9664225296) (lf 35736342732825)) (node (lf 62126769446953) (lf 53332555816989) (lf 827422) (lf 62126769446953))) (node (node (lf 5033287691) (lf 4228341815) (lf 1974385) (lf 12885729344)) (node (lf 101715631349911) (lf 129206509478091) (lf 1007735) (lf 16242221170)) (node (lf 319523) (lf 16443482325) (lf 10939990040) (lf 319523)) (node (lf 133603213598867) (lf 576514084523606048) (lf 13825761358) (lf 133603213598867))) (node (node (lf 43432789794827) (lf 581699) (lf 134706483585203) (lf 1597541)) (node (lf 102814874558611) (lf 61028197556239) (lf 3326211) (lf 102814874558611)) (node (lf 1035923583015338118) (lf 1777753) (lf 136349643374616) (lf 1035923583015338118)) (node (lf 100617260679318) (lf 1941733) (lf 16643981347) (lf 100617260679318))) (node (node (lf 5570224147) (lf 1630279) (lf 7986896999) (lf 15369617486)) (node (lf 17044242358287) (lf 62128917192781) (lf 3244369) (lf 17044242358287)) (node (lf 2287612463763440320526) (lf 136903762043033) (lf 128653330300956) (lf 2287612463763440320526)) (node (lf 136351858475160) (lf 1080992019110461640) (lf 12214362166) (lf 136351858475160)))) (node (node (node (lf 2617434119) (lf 35738222026781) (lf 16175177933) (lf 15369453626)) (node (lf 30238650327059) (lf 15638012103) (lf 8255266907) (lf 16241279066)) (node (lf 53330676293661) (lf 102158438002440724053245970) (lf 9664413712) (lf 53330676293661)) (node (lf 132503030849681) (lf 15101304989) (lf 16107044894) (lf 132503030849681))) (node (node (lf 10403045515) (lf 4228309023) (lf 132507057856689) (lf 131954281152576)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 909375) (lf 131956831289446)) (node (lf 1466531) (lf 1761367) (lf 10201096216) (lf 1466531)) (node (lf 1499191) (lf 1013430876934635680) (lf 1335386) (lf 1499191))) (node (node (lf 96216999387271) (lf 1630403) (lf 134156727763122) (lf 15704342595)) (node (lf 102265051635850) (lf 495439394686681102) (lf 3260709) (lf 102265051635850)) (node (lf 102816082649227) (lf 66526963769429) (lf 100066027552796) (lf 102816082649227)) (node (lf 66524816023607) (lf 128108608413863) (lf 105564793733166) (lf 66524816023607))) (node (node (lf 10403111059) (lf 98531217821732469624815622) (lf 7986798647) (lf 133054732320846)) (node (lf 279240221072211982) (lf 132505178595533) (lf 3285391) (lf 279240221072211982)) (node (lf 4058562945234340462606) (lf 136904298930329) (lf 286750) (lf 4058562945234340462606)) (node (lf 33539064422427) (lf 4501501009324950700106) (lf 12214550582) (lf 33539064422427))))) (node (node (node (node (lf 1138823) (lf 4501284810151336230938) (lf 130307900334251) (lf 128655075131446)) (node (lf 14161436819) (lf 127007486173319) (lf 4722911483303528431672) (lf 15369683030)) (node (lf 53328528793629) (lf 132505178579089) (lf 9663922192) (lf 53328528793629)) (node (lf 1450033) (lf 549489738181656650) (lf 12885426206) (lf 1450033))) (node (node (lf 11208417415) (lf 12685107357) (lf 7584210991) (lf 136351925076026)) (node (lf 100615582834835) (lf 15638012041) (lf 16443482301) (lf 131956428636256)) (node (lf 106113677893785) (lf 5973385299) (lf 128652524994576) (lf 106113677893785)) (node (lf 1466419) (lf 1843407) (lf 12215148598) (lf 1466419))) (node (node (lf 112159850864778) (lf 4722659250934043246624) (lf 132506722107568) (lf 14362001475)) (node (lf 50031738724379) (lf 15906480331) (lf 8657969249) (lf 136355146301546)) (node (lf 1867938) (lf 531473140380483606) (lf 123155503644696) (lf 1867938)) (node (lf 4353710855362368126998) (lf 8929260084949279064226) (lf 15435874339) (lf 4353710855362368126998))) (node (node (lf 1187857) (lf 1646787) (lf 16443662549) (lf 16241942642)) (node (lf 3394471143134332141580) (lf 13893165199) (lf 3350935) (lf 3394471143134332141580)) (node (lf 1053944578863022218) (lf 136903762043093) (lf 113260167282716) (lf 1053944578863022218)) (node (lf 66524816023577) (lf 127008761233574) (lf 15369355310) (lf 66524816023577)))) (node (node (node (lf 1204363) (lf 103366643826858) (lf 129758144315562) (lf 105565599039546)) (node (lf 116558702747794) (lf 8486466157489704943750) (lf 136905574121656) (lf 136353804124246)) (node (lf 35736342749201) (lf 8855446076609772716176) (lf 100065222246416) (lf 35736342749201)) (node (lf 62126769446959) (lf 1810525) (lf 14362001438) (lf 62126769446959))) (node (node (lf 110511187435657) (lf 4362592311) (lf 7449927759) (lf 117660629778496)) (node (lf 118209782145159) (lf 58829979639883) (lf 15839494332) (lf 15704342629)) (node (lf 123708011454621) (lf 16443416787) (lf 85772107743256) (lf 123708011454621)) (node (lf 102816619585683) (lf 576514084792107088) (lf 12886237248) (lf 102816619585683))) (node (node (lf 43432789811215) (lf 106115489988768) (lf 4501537042520552914994) (lf 15033172035)) (node (lf 50029859659787) (lf 15906611405) (lf 3187075) (lf 50029859659787)) (node (lf 127005875364007) (lf 14564384967) (lf 128653061865496) (lf 127005875364007)) (node (lf 101167352135846) (lf 958565) (lf 16107044899) (lf 101167352135846))) (node (node (lf 7674638256168252850312) (lf 1876173) (lf 8121147495) (lf 13825163342)) (node (lf 8117414157133615939732) (lf 53331750412361) (lf 3162439) (lf 8117414157133615939732)) (node (lf 26941189316623) (lf 123709622509721) (lf 10469810204) (lf 26941189316623)) (node (lf 136902151184537) (lf 132506789404873) (lf 136351119769646) (lf 136902151184537)))) (node (node (node (lf 1597587) (lf 1548349) (lf 16175177963) (lf 12482986042)) (node (lf 30238650343447) (lf 7047094345) (lf 8255332459) (lf 15435874394)) (node (lf 53328528777241) (lf 63228026216531) (lf 13087408144) (lf 53328528777241)) (node (lf 62126769446929) (lf 12839352759550854397980) (lf 1875998) (lf 62126769446929))) (node (node (lf 10403029131) (lf 4228341807) (lf 62129856716849) (lf 15369502784)) (node (lf 119309428072601) (lf 927853687049044106) (lf 1007727) (lf 16643981413)) (node (lf 352291) (lf 14832803989) (lf 100065759117336) (lf 352291)) (node (lf 837769598262853778) (lf 15101305049) (lf 14362001443) (lf 837769598262853778))) (node (node (lf 25840603750407) (lf 614467) (lf 133605898215603) (lf 1876163)) (node (lf 102814874558603) (lf 495439944778072134) (lf 3350935) (lf 102814874558603)) (node (lf 1035927981061849222) (lf 66526963769431) (lf 10469228572) (lf 1035927981061849222)) (node (lf 1515577) (lf 2007269) (lf 16644333688) (lf 1515577))) (node (node (lf 10134659219) (lf 56630687899719) (lf 7986896983) (lf 126457662455886)) (node (lf 279240771163602966) (lf 62128917192777) (lf 3162451) (lf 279240771163602966)) (node (lf 4058562945784431853606) (lf 136904298930389) (lf 131951865233436) (lf 4058562945784431853606)) (node (lf 136352328261784) (lf 1117020816129425608) (lf 13087719478) (lf 136352328261784)))) (node (node (node (lf 4764917767) (lf 35738221977629) (lf 1080994218402152652) (lf 126456320278586)) (node (lf 47830836371475) (lf 13490512009) (lf 8255266875) (lf 16643981402)) (node (lf 53328528744465) (lf 133605092925651) (lf 123154966773776) (lf 53328528744465)) (node (lf 132504104607889) (lf 14832803997) (lf 16241279006) (lf 132504104607889))) (node (node (lf 11476787339) (lf 4228243487) (lf 132507057660081) (lf 133053792796736)) (node (lf 7969822190145161560200) (lf 5436448781) (lf 576527830432464958) (lf 133056342933606)) (node (lf 1859747) (lf 48934106587159) (lf 13087473688) (lf 1859747)) (node (lf 31339772698647) (lf 1859683) (lf 15033720928) (lf 31339772698647))) (node (node (lf 113809185431687) (lf 1663171) (lf 133605831098546) (lf 15705071722)) (node (lf 102264984453258) (lf 114912858300615) (lf 3309861) (lf 102264984453258)) (node (lf 129205167055019) (lf 53332287332377) (lf 102265050841116) (lf 129205167055019)) (node (lf 66524279136281) (lf 127008828350631) (lf 11677491246) (lf 66524279136281))) (node (node (lf 12013723795) (lf 127007486189767) (lf 7986667575) (lf 136353267253326)) (node (lf 1318945) (lf 132505178595529) (lf 3252619) (lf 1318945)) (node (lf 96768768688294) (lf 136903761928345) (lf 1335326) (lf 96768768688294)) (node (lf 67624059232299) (lf 4501501009324950700074) (lf 123157516910646) (lf 67624059232299))))) (node (node (node (node (lf 1204359) (lf 4501284810151336165402) (lf 129207851638955) (lf 131953610063926)) (node (lf 86321931657363) (lf 127008023044231) (lf 136905641238713) (lf 126458199326806)) (node (lf 18144022437905) (lf 132506252353737) (lf 9663963152) (lf 18144022437905)) (node (lf 35737416622125) (lf 549489738181656602) (lf 548894) (lf 35737416622125))) (node (node (lf 13355901063) (lf 12953559197) (lf 7449960551) (lf 12885450816)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 16376496348) (lf 133055940280416)) (node (lf 123705863938201) (lf 5973385237) (lf 131951059927056) (lf 123705863938201)) (node (lf 32439284441139) (lf 1761487) (lf 12482723875) (lf 32439284441139))) (node (node (lf 112160656171146) (lf 106115557171377) (lf 1990771) (lf 14362894422)) (node (lf 32437673615379) (lf 13758980237) (lf 8657969217) (lf 133057014022256)) (node (lf 1368103) (lf 531473140380385302) (lf 10201374744) (lf 1368103)) (node (lf 4353710855362368028694) (lf 8929278099347788546210) (lf 15436374118) (lf 4353710855362368028694))) (node (node (lf 44532435656719) (lf 1679561) (lf 16712114389) (lf 16643981379)) (node (lf 121506840682651) (lf 936862535504150670) (lf 3178821) (lf 121506840682651)) (node (lf 4094009387) (lf 119311441764505) (lf 117658213859356) (lf 4094009387)) (node (lf 106115288719513) (lf 1908841) (lf 126455514972206) (lf 106115288719513)))) (node (node (node (lf 1335435) (lf 103366643826842) (lf 1062978719843958954) (lf 12482797626)) (node (lf 1237015) (lf 1646665) (lf 136905573990584) (lf 15033172058)) (node (lf 53328528793617) (lf 1728595) (lf 102264245534736) (lf 53328528793617)) (node (lf 62125695688721) (lf 53332555817045) (lf 737310) (lf 62125695688721))) (node (node (lf 83572548509830) (lf 4362592303) (lf 7449927727) (lf 12885639232)) (node (lf 963853893275631750) (lf 50033081278475) (lf 134156258083004) (lf 15705350250)) (node (lf 106113677861009) (lf 14832836821) (lf 10200793112) (lf 106113677861009)) (node (lf 133603213631667) (lf 576514084792107040) (lf 1597603) (lf 133603213631667))) (node (node (lf 43433863553039) (lf 106115221553312) (lf 4501537041969656250418) (lf 15033983072)) (node (lf 50031738740763) (lf 1695823) (lf 3227907) (lf 50031738740763)) (node (lf 127005875298439) (lf 14430134471) (lf 131951596797976) (lf 127005875298439)) (node (lf 101167352135830) (lf 1876195) (lf 16107462768) (lf 101167352135830))) (node (node (lf 7674638256168252833928) (lf 1876181) (lf 8121147479) (lf 123159127523406)) (node (lf 8117414155484147122316) (lf 62128917192783) (lf 3293515) (lf 8117414155484147122316)) (node (lf 61026184060943) (lf 136903762043081) (lf 15369207836) (lf 61026184060943)) (node (lf 105565532897432) (lf 136904835915977) (lf 102266795671606) (lf 105565532897432)))) (node (node (node (lf 873787397950750854) (lf 35738222026805) (lf 132507057873101) (lf 123157785346106)) (node (lf 47830836387863) (lf 14027399367) (lf 8255332443) (lf 15704342618)) (node (lf 35736342732817) (lf 50033618214931) (lf 113259361976336) (lf 35736342732817)) (node (lf 106114751783057) (lf 15101305045) (lf 15435874334) (lf 106114751783057))) (node (node (lf 11476770955) (lf 4228341791) (lf 70926084186161) (lf 126456722931776)) (node (lf 7969714099905612644488) (lf 1053954476615417994) (lf 1007679) (lf 16644874360)) (node (lf 1368227) (lf 16443416725) (lf 102264782405656) (lf 1368227)) (node (lf 1089971177395601554) (lf 15101305041) (lf 14362632278) (lf 1089971177395601554))) (node (node (lf 43432789794823) (lf 680003) (lf 134156727894226) (lf 15435874371)) (node (lf 85772310036618) (lf 495439944778072078) (lf 3244315) (lf 85772310036618)) (node (lf 1400875) (lf 53332287348761) (lf 10469269532) (lf 1400875)) (node (lf 35737953558569) (lf 4353927054535982596166) (lf 100067235512366) (lf 35737953558569))) (node (node (lf 10403094675) (lf 56630687948871) (lf 7986896951) (lf 128656685744206)) (node (lf 279240771163602958) (lf 62128917192721) (lf 3244381) (lf 279240771163602958)) (node (lf 4058562945784431853582) (lf 136903762026649) (lf 133051376877596) (lf 4058562945784431853582)) (node (lf 1531963) (lf 1117024664621449416) (lf 113261912113206) (lf 1531963)))) (node (node (node (lf 11208302727) (lf 11658617006051033448476) (lf 7584211051) (lf 128655343566906)) (node (lf 30238650327047) (lf 14564335817) (lf 8255135803) (lf 15369764960)) (node (lf 53330676293657) (lf 133605092909203) (lf 9664503824) (lf 53330676293657)) (node (lf 105564995960976) (lf 14832738461) (lf 16643981342) (lf 105564995960976))) (node (node (lf 11476885643) (lf 1581121) (lf 132506990739664) (lf 136352327729216)) (node (lf 1269787) (lf 6241755149) (lf 8658034801) (lf 136354877866086)) (node (lf 368675) (lf 48934106488855) (lf 113259898847256) (lf 368675)) (node (lf 65424767508519) (lf 63229100089443) (lf 1876003) (lf 65424767508519))) (node (node (lf 113811198713999) (lf 1728707) (lf 2007157) (lf 16107044931)) (node (lf 1286173) (lf 14027448523) (lf 3326245) (lf 1286173)) (node (lf 129205167022219) (lf 66526963769417) (lf 105563585773596) (lf 129205167022219)) (node (lf 35737953542169) (lf 127558852821190) (lf 113261375242286) (lf 35737953542169))) (node (node (lf 14161207443) (lf 113812943986823) (lf 2039929) (lf 14362034262)) (node (lf 18144022470681) (lf 132506252353743) (lf 3187075) (lf 18144022470681)) (node (lf 96768768688270) (lf 8265118743802991411352) (lf 11677319198) (lf 96768768688270)) (node (lf 67624059232283) (lf 4501501009324950503466) (lf 12214640694) (lf 67624059232283))))) (node (node (node (node (lf 1335431) (lf 4501284809600976371738) (lf 129758144512202) (lf 133053121708086)) (node (lf 117108525703317) (lf 7896134315035445444742) (lf 136905641107641) (lf 131955757547606)) (node (lf 35736342749209) (lf 132505178546321) (lf 10939924496) (lf 35736342749209)) (node (lf 35737416622121) (lf 549489738181591066) (lf 1597470) (lf 35737416622121))) (node (node (lf 13356032135) (lf 105565801365660) (lf 7449960527) (lf 13087801408)) (node (lf 100615582834823) (lf 1663051) (lf 16376496316) (lf 136354475212896)) (node (lf 106113677893777) (lf 14564368595) (lf 133050571571216) (lf 106113677893777)) (node (lf 32439284424723) (lf 15034138830) (lf 12483584058) (lf 32439284424723))) (node (node (lf 1171471) (lf 106115490054320) (lf 64329148424243) (lf 737347)) (node (lf 50029859659795) (lf 14832771277) (lf 8657838145) (lf 136355548954736)) (node (lf 56628540203047) (lf 531472590289027094) (lf 15369175064) (lf 56628540203047)) (node (lf 4353710854812276670486) (lf 1876069) (lf 15704342563) (lf 4353710854812276670486))) (node (node (lf 2951695242168969052172) (lf 1745097) (lf 1117027414004498644) (lf 16644595832)) (node (lf 121506572230805) (lf 1712209) (lf 3227973) (lf 121506572230805)) (node (lf 1433647) (lf 123709622509769) (lf 10469720092) (lf 1433647)) (node (lf 136902151184567) (lf 66528037642343) (lf 128654538260526) (lf 136902151184567)))) (node (node (node (lf 1597579) (lf 103366643761306) (lf 129207784521898) (lf 13087752250)) (node (lf 17044108140563) (lf 5436416071) (lf 1121530463204868280) (lf 827482)) (node (lf 53330676293663) (lf 50033618231379) (lf 105562780467216) (lf 53330676293663)) (node (lf 62126769446957) (lf 53332555817037) (lf 15033171998) (lf 62126769446957))) (node (node (lf 1138699) (lf 4362592287) (lf 7449731119) (lf 123158187999296)) (node (lf 48932092846103) (lf 99740291179273090748661770) (lf 1056891) (lf 16108003440)) (node (lf 1008911880453062800) (lf 16443449557) (lf 10200834072) (lf 1008911880453062800)) (node (lf 133602945163411) (lf 576514084792041504) (lf 13825064995) (lf 133602945163411))) (node (node (lf 25840603750411) (lf 1597507) (lf 134706483716275) (lf 1876035)) (node (lf 85232590957988797898440714) (lf 44535523139599) (lf 3293443) (lf 85232590957988797898440714)) (node (lf 819750800901554310) (lf 972895731106496662) (lf 133051108442136) (lf 819750800901554310)) (node (lf 101167352037526) (lf 1908965) (lf 16241680498) (lf 101167352037526))) (node (node (lf 1543675923) (lf 1026937276964864194) (lf 8121147447) (lf 13825253454)) (node (lf 8117414157133615890572) (lf 53331750412305) (lf 3342667) (lf 8117414157133615890572)) (node (lf 61026049810447) (lf 119311441666201) (lf 126454307012636) (lf 61026049810447)) (node (lf 136352328261814) (lf 136905372803273) (lf 105565330604086) (lf 136352328261814)))) (node (node (node (lf 1543626759) (lf 35738222026797) (lf 15906726093) (lf 12483076154)) (node (lf 47832447000599) (lf 14564270279) (lf 8255332411) (lf 16107044954)) (node (lf 53328528777233) (lf 63228026183699) (lf 117657408552976) (lf 53328528777233)) (node (lf 132504104607919) (lf 15101305037) (lf 15704342558) (lf 132504104607919))) (node (node (lf 13624254603) (lf 4228309039) (lf 132507057856721) (lf 128655746220096)) (node (lf 7969822186296669536392) (lf 5436448843) (lf 974959) (lf 128658296356966)) (node (lf 1400995) (lf 9003002018649834406036) (lf 105563317338136) (lf 1400995)) (node (lf 1089973376418857106) (lf 15101304993) (lf 737315) (lf 1089973376418857106))) (node (node (lf 43433863667727) (lf 811075) (lf 134156727894194) (lf 15436636262)) (node (lf 102265051635858) (lf 495439944778039310) (lf 3178789) (lf 102265051635858)) (node (lf 58827831894059) (lf 66526426882073) (lf 10940022812) (lf 58827831894059)) (node (lf 35737953558553) (lf 4353927053985891008550) (lf 102266258800686) (lf 35737953558553))) (node (node (lf 12013707411) (lf 98531217785703672605851654) (lf 7986798679) (lf 131955220676686)) (node (lf 279240771163570190) (lf 101553901283135817486237712) (lf 3318163) (lf 279240771163570190)) (node (lf 4058562945784431820814) (lf 136904298930377) (lf 136349911810076) (lf 4058562945784431820814)) (node (lf 33539064487979) (lf 1925227) (lf 117659958689846) (lf 33539064487979)))) (node (node (node (lf 10134610055) (lf 106115557187741) (lf 7584211047) (lf 131953878499386)) (node (lf 47830836371463) (lf 15638077641) (lf 16443613405) (lf 126458870415456)) (node (lf 53330676293649) (lf 963886882651390098) (lf 15369109520) (lf 53330676293649)) (node (lf 131953275027600) (lf 1008927826794610844) (lf 11678277678) (lf 131953275027600))) (node (node (lf 13624500363) (lf 4722659250934311747616) (lf 132506990739632) (lf 13825065027)) (node (lf 32437673631771) (lf 14027432139) (lf 8658034785) (lf 131957099724906)) (node (lf 434211) (lf 65426781003799) (lf 117657945423896) (lf 434211)) (node (lf 65424633258007) (lf 133606435250403) (lf 1335397) (lf 65424633258007))) (node (node (lf 113811198697607) (lf 1859779) (lf 16712114419) (lf 16107724912)) (node (lf 51131384569883) (lf 13893198023) (lf 3277117) (lf 51131384569883)) (node (lf 837765199679471754) (lf 53332287234073) (lf 10469531676) (lf 837765199679471754)) (node (lf 66524816023605) (lf 127558852821158) (lf 11677679662) (lf 66524816023605))) (node (node (lf 12013756563) (lf 127008023060679) (lf 4722911483303528562776) (lf 123159664394326)) (node (lf 18144022470673) (lf 132505178595473) (lf 83572547584016) (lf 18144022470673)) (node (lf 96768768655502) (lf 9150593986187708924056) (lf 12214255646) (lf 96768768655502)) (node (lf 67623924883483) (lf 4501501008774590709802) (lf 15369420854) (lf 67623924883483))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6360c681930bb1 0x634284818b0a1d 0xbb421082d2831b 0x107c21086728327) (w 0x1ae421185e48d97 0x107c21685e88bcb 0x62412145e58bca 0x1b3e0a383d68d9b)) (q (w 0x8bc368c0cd01e5 0x1a6c2ce8623021e 0x1a8c1b0854c8da7 0xefc1ee46d58d8e) (w 0xdbe1b7826e8daf 0x1b66116822b0ba9 0x12ea36dc10f0761 0x8bc07b46dd893a))) (q (q (w 0x11ac20f84ba8dbf 0x8ac0ec81c08dc3 0x1b9612f84068dc7 0x83a373c15b0301) (w 0x5240e746e982aa 0x62c12146eb814e 0x43c05086d08ddb 0x1bc604681cc8ddf)) (q (w 0x1bce17a811b0761 0x160a37ac2330bb1 0x184a37bc5ef0472 0x17b237cc4990936) (w 0x1a1237dc2290456 0x1ae237ec46b08da 0x1a2a37fc41d084a 0x1bf637e86bd08ee)))) (q (q (q (w 0x43c380c0cd01e9 0x11b423d86088e07 0x1a2c23785f68e0b 0x11bc30047078e0a) (w 0x11e435e470988d6 0x146a385c7090c12 0x175a386c10f0216 0x52387c22d0452)) (q (w 0x5ca388c1390362 0x9fc0a847138316 0x7ec0bc4715804e 0x1c5e209843c83f7) (w 0x124238cc14b07bd 0x117c22c471b86e2 0x1c7e11782408e3b 0x52390c3ef0911))) (q (q (w 0x902391c6450b6a 0x8c42c042298452 0x182c26386148e4b 0x1a34263862c8e4f) (w 0x19242dc80148e53 0x189c2d580148b73 0x16ec32680148b57 0x183c2d380148b77)) (q (w 0xe5c1ca826e8b4f 0xdbe1b2836e8e57 0x35e06c800b01ad 0x36613785c10029) (w 0x17061e883d30949 0x1cb633d846f0be9 0x17ce2f985a30029 0x1822397c14b03a1))))) (q (q (q (q (w 0x1cc62fd85f706a6 0x1cce33f846d0d4d 0x50a39ac1e90399 0x50a2d1c5ff0b46) (w 0x9822dac6830b6a 0x4e4105473789ca 0xf4c2534739826e 0x1ce40a1873b87a2)) (q (w 0x162c236859c8e73 0x15fc237859c8e7b 0x166421085888e7f 0x50426984dc8e83) (w 0x1376115857e89a7 0x115a3a1c45f0919 0x82a3a2c3cd07a6 0x10f23a3c20d007a))) (q (q (w 0x8dc2ec47498832 0x17bc237863c8e97 0x17ec23786a68e9b 0x18ac239863a8e9f) (w 0x1d4e0cb82468ea3 0x10223aac45f08ad 0xc4c1c24757877e 0x1d6e22f84888eb3)) (q (w 0x1d762c784bf0b39 0x1d7e25e84c30d4d 0x18f23b0c4190881 0x1a9a3b1c62f097e) (w 0x1d8e3b184c70982 0x1d962fd84bf0c11 0x1d9e09a81390395 0x1be430e849d0d29)))) (q (q (q (w 0x15f411a85d68df3 0x8ec11985808ed3 0x1d9c0a142338ed2 0x1da60a583e08ecf) (w 0x165a3b5c14b0301 0x15ba3b6c589084e 0x15f23b7c61b0432 0x17623b8c583045a)) (q (w 0x17663b8822f0476 0x1dc612c825f07c5 0x1d419980e70115 0x19042d8801480eb) (w 0x15a4060868c81cf 0x1a7c25f86bc8667 0xf341e984548b63 0x1dd611d81768ee7))) (q (q (w 0xfca0a8c13502a1 0x1dde220843f053e 0x1de6212841f0d7d 0x1dee23b84710d11) (w 0x1d7c35184bf0d8d 0xf3c1e9848a8ebf 0x28c0d581cc8efb 0xa7415084428eff)) (q (w 0x1afc21485e88f03 0x108c20e85e68f07 0x10a435047838f06 0x55c10247858bc2) (w 0x1e260c181748f0f 0x135c3c5c4fd0991 0x23c6c1410002 0x902264c4cb0992)))))) (q (q (q (q (q (w 0x84c11f44cb8306 0x1e460a281c48f1f 0x15423c9c1830485 0x17aa3cac1d703b2) (w 0x1ba22f5c62302ae 0x76c24146e98426 0x1e6617d826e8f2f 0xf0e09d83cd0785)) (q (w 0x10223cdc1d90485 0xcc41cf479d8826 0x1e860ad817c8f3f 0x12920e0c1a90381) (w 0x6a422647a38826 0x1e9e04981c28f4b 0x106a3d4c45d0951 0xfac21e47ab8876))) (q (q (w 0x1ebe19884aa8f5b 0x13ce27284fd09e5 0x17a62f481890a49 0x17a23d8c1670316) (w 0x55c0b945e9831a 0x76e0ed863c8f67 0x9ba1f9c3f30879 0x6a422547b586ee)) (q (w 0x14ec29880148f6f 0x1ee622e84828a63 0x984000878b09c9 0x6940d3878c89cb) (w 0x69e0f88248834b 0x7420f8c30504dd 0x6b41084305835a 0x1e3610984aa8f17)))) (q (q (q (w 0xf023ddc32f0949 0xbd41d843c1879a 0x1efe19884548f7b 0xeb23e0c2190451) (w 0x12428547c386aa 0x25407947c58baa 0x1f260d6845a8f8f 0x1d623e5c4690975)) (q (w 0xab427247cd893a 0xefc22a47cf8552 0x1f4e260823e8fa3 0x110a3eac4c50975) (w 0x8d407947d787d2 0x48c12447d9819a 0x1f7606683868fb7 0xc3e18a830f09c9))) (q (q (w 0x7c218ac3730f69 0x3041c341f18602 0xffa1b9c4990556 0x12c07a47b58556) (w 0x8d405f80f28fbf 0x134427184ee8fc3 0x12ea277c001055e 0x6b422b47e388d6)) (q (w 0x1f9e06683888fcb 0x167e2f1859f0285 0x178e22e81a308b1 0x3da3f4c0c101e5) (w 0xe441d647eb8096 0x1fbe05080f28fdb 0x5743c547f18472 0xbae17583b08fe7))))) (q (q (q (q (w 0xf523fac3610759 0xe2c1d647f787ca 0x1fee11984ba8ff3 0x1f6a274c4e904c1) (w 0x8e42ea47fd844a 0x1e9e11c87a68bab 0x12223ffc2e7075d 0x11dc25d4801886e)) (q (w 0x20160f4848c9007 0x5423cbc3570f2d 0x201e0e581cd0046 0xe12404c2ed0755) (w 0x1f40e6480b819a 0x139e273826080fb 0xf741ef8027050d 0x203e14183e2901b))) (q (q (w 0x1222408c3f507b9 0x117c252481387d2 0x205e0668206902b 0x11fa40cc5e50975) (w 0xf9e1f3846b097a 0xeb225ec1090759 0x13cc130481b86a2 0x13ce24e87dc84c3)) (q (w 0xe1a3eec27507a9 0xcda40ec49d0186 0xfc1594337810e 0x15f240fc409080e) (w 0x40c079457d8baa 0x20861f4843c8bab 0x208e0e680230395 0xf0a412c1e70919)))) (q (q (q (w 0x1dc04543c384be 0xf0609d83c080ef 0x53a0dbc139036d 0x97418f414f826a) (w 0x119e1e98466863f 0xa2a1e2c13b0789 0x964143428b84b2 0x6d609c81b4850f)) (q (w 0x57a190c25d0641 0x4dc0b1415f826e 0x58609b816082c7 0x54a159c25b0565) (w 0x9641444153826a 0x6ce09c81b28513 0x106a15ac25b0569 0xf3c1f8441b87a2))) (q (q (w 0xfd61e783f487e3 0x1c522f4c23d0bd1 0x131c36d4715826a 0x9e612882788db7) (w 0xc62157c253055d 0x94413b431984aa 0x1eae1e887aa84ef 0x1ce2379c4c30de5)) (q (w 0x130c3de48278442 0x1bbe11c86ee8f7b 0x50a414c2450ecd 0x94c277482b826e) (w 0x20b611c81c289df 0xeb23e7c2530f9d 0x954187482f898e 0x7ee11a81fa861f))))))) (q (q (q (q (q (q (w 0x2267c4cf0001 0x133400044d189a2 0x133626b81408003 0x50226bc4d90281) (w 0x13f4275414189b6 0x627d800089b3 0x135a26dc4fb09cd 0x13dc27644d789f2)) (q (w 0x133e27b84ce89cf 0x1342270c4e309c1 0x4d400a44d189c6 0x4ee09d8014826b) (w 0x5209bc1370029 0x16fc00a41398272 0x13ae2bd801489c7 0x52276c5c50029))) (q (q (w 0x173400a44f78b9e 0x13ee2ab801489f3 0x5227ec5d30029 0x141c00a45578b92) (w 0x1e0038142802b 0x50a006c00d0285 0x16b40a140118022 0xf0612f83c08287)) (q (w 0x4ea1e2c3cd0789 0x1944271413b84be 0x50e329814289c7 0x13aa283c2c90f55) (w 0x195c27644eb8b0e 0x13de33184f689db 0x13ea27cc65f09f1 0x199c27e44fb8ac2)))) (q (q (q (w 0x155e32d855689fb 0x1b8a00ac5130029 0x8d4381451388de 0x7ee25981fa8af7) (w 0x16b600680070271 0xe0a2dfc4990975 0xb2c22043838556 0x172601e81608b8b)) (q (w 0x1fc22e6c2ab0711 0xca43df45cf8182 0x115c195845a8ba7 0x195e050882c8ca3) (w 0x12ea371c4270b7d 0x78c11f470388da 0x1efe04f830e8f57 0xc7a418c4611025))) (q (q (w 0x1e4c22048338106 0x8342e4820a906b 0x20de08387c68b93 0x132e1f484cb0885) (w 0x1b7a41cc0a101ed 0x3fc3ef483b8142 0x1f3e18b87ce907b 0x1f7241fc0c30709)) (q (w 0x125425d47dd884a 0xd5c04a83429083 0x211604680f29087 0x4d2423c4210975) (w 0x68c37848498042 0x1f2e24a87ca8de3 0x90a425c4930975 0x125c25d484d83a6))))) (q (q (q (q (w 0x9360cf824c909f 0x1fc2428c4730975 0x8641204853817a 0x1f6e0f287da90ab) (w 0xc6242bc119105d 0xc341c1426184c2 0xe6c1ce826e8633 0xcda42dc4ab10b3)) (q (w 0x1eea19bc4630636 0xfac1ee47bb865a 0x66c125485d84fe 0xa6414a843c90bf) (w 0x110414f843e852b 0x218e20c826e90c3 0x1152432c3bf080d 0xe4a433c4630636))) (q (q (w 0x8fa1c9c4db09ea 0xa641ef44f5821e 0xbb41d8486987c6 0x1164251820c90d7) (w 0x2194160881e8947 0x113c253486d877e 0x175605f85d4889f 0xa7614e82a10e2d)) (q (w 0x574437c0d3041d 0x207c1f583c282bb 0x72a40fc4130e2e 0x1cc0454871835a) (w 0x128a039c0b90176 0x35418f80b500ee 0xa2c0018005004a 0x96133802b054a)))) (q (q (q (w 0x8fa05dc2ab05a9 0x1ffc26542d583a6 0x132e17683ae8947 0x53a439c1e7048d) (w 0x10642524875804e 0xf7c43a83dc90ef 0x21e61a883b090eb 0x21ee1b6836304dd)) (q (w 0x9ba43ec3ed07b9 0x6d243fc37b06ea 0x2206105820f00fe 0x2142441c21309e9) (w 0xf641a74851892a 0x124424681cf0656 0xd3a442c1e90152 0x3343ef4887861a))) (q (q (w 0xc4618887ce9113 0x8323e7c11d105d 0x88c1cf488b835a 0x223622f8815094e) (w 0x20ce22a883308ad 0xd02140c28107b9 0x7a443a488f8626 0x6c13b48918922)) (q (w 0xe7a00dc3430682 0x644269426784ce 0xbe43cc4191831e 0xa743dd826e84ef) (w 0x2843ec44d38826 0x1eee1f488908f33 0x1132448c3ed0911 0x53440748938346)))))) (q (q (q (q (q (w 0x53414183e0901f 0x225e1938320912b 0x20461ee82a11021 0x6e39b84d90035) (w 0xd0a13dc27b10f9 0x1c44106487d8626 0x11cc04a887c9133 0x227624f88329137)) (q (w 0x15623d3c1a90f4d 0x227e41783910446 0x1822417c391105d 0x6540bf48a183c6) (w 0x1fd63fa85329147 0x902452c05701e9 0x61c26648a78316 0x32c26748a9830a))) (q (q (w 0xe4442b48ab818e 0x1d861818760915b 0x22be0c281870281 0x5ea427c471109d) (w 0xc9c22a48b1832e 0xfa43a44327865e 0x1d260cc817e865f 0xaca459c7ed0ab1)) (q (w 0x22d620784090586 0x82a0d8c1b10419 0xfca03fc20f00fe 0x11cc43e48b78596) (w 0x22e6155838690fb 0x154a45dc0c101e9 0x55c1fd4117822e 0x22f60a2817687f7)))) (q (q (q (w 0xffa3c8c79107c5 0x6cc22d48bf82ae 0x230e0a581ce9183 0x231609b81350301) (w 0x1462463c14f07c5 0x62c0c4869705fe 0x1a8c17f851a9193 0xf8a465c18b0312)) (q (w 0xb2c1cf4285850a 0x233e25484a7119b 0x1aa2468c77d0d69 0x234e1e683cf0502) (w 0x5e2100c1570401 0xfa41ef48d5828a 0x23661ec815091af 0x1f92224c3bd0891))) (q (q (w 0xfbc21e48db88be 0x103410481b291bb 0x105c25284a70582 0x97443d8832881b) (w 0x115c22a8083081a 0x7b246fc32708be 0x884419888d06d6 0xf4446881b3094e)) (q (w 0x103423e832711be 0x117c22b84550106 0x12241e785ac864f 0x115412e8083064e) (w 0x103a193c45f08ae 0x140a161c4090586 0x14521b5c04d00ae 0xdae1b585890092))))) (q (q (q (q (w 0x103636c874b0bdd 0x15fa36cc4c310d5 0x3da3a5c23b046e 0x237e049886b80ae) (w 0x18bc2c1810d0a1d 0x238e084858c91c3 0x23962c480bf0ac5 0x187c2cc80bf0ae5)) (q (w 0x18a402b858291cf 0x3400384f691d3 0x164c00848eb8d62 0x3400385a691db) (w 0x1c2dc48ef8c32 0x1c942bf48f1801a 0x4dc09a817a8e4b 0x23ce0a1800d000e))) (q (q (w 0x23d627585930019 0x23b447a8593000d 0x168c47ac23911db 0x5ec01c884891ef) (w 0x79447b403982fa 0x8e411a85ec9093 0x23be00888ee91f3 0x20ca392c8f90e49)) (q (w 0x15f247cc3d304da 0x1fc01c457d8e96 0x1d2e00888f28073 0x137201cc039041d) (w 0x119a26ec6f7045e 0x1bde25584a70662 0x1c00680110b55 0x23b411788f38c66)))) (q (q (q (w 0x742424c84911f7 0xeba47ec149014e 0xbbc05d48ff85de 0x1bd430540bb8972) (w 0xa1e43482868973 0x18aa37ac3bf07c5 0x119a480c63504ea 0xbd433b47af8f5e)) (q (w 0x4d40e8490385de 0x1a6c1b08540920b 0x12e638784b8920f 0x1bec30582310bdd) (w 0x1bee1b086f28463 0x129a387c14903a1 0x104c0b0490988be 0xab4154830e9217))) (q (q (w 0x17cc11c84ea921b 0xb1c395839e921f 0x15fa198c33110b2 0x162c39e847b03d2) (w 0x244611082468e7b 0x12aa489c4c70485 0x10fa198c4a70662 0x11c0be491587d2)) (q (w 0x20fe24e883e922f 0xa5e15082970dad 0x150a36bc4230975 0x1a9a1abc35306ae) (w 0xd5e1ab855106aa 0x246633f83610a7d 0x11462288083036d 0xd5e1ab89190d15)))))))) (q (q (q (q (q (q (q (w 0x6da01dc03b02f5 0x6de0e781cb00f6 0x5fa48cc23511d9 0xdf4244403b8076) (w 0x9a41e9826d079e 0x7ac10f82489237 0x140c08f858e923b 0xdc022411f8e1a)) (q (w 0xb26164840a806f 0x1c36274804f09a1 0x168a1e2c25f0789 0x47c470491f83ca) (w 0x2386091891c823f 0x1c3a2d6c0110b59 0xd9419b470f8156 0xd96239888e866f))) (q (q (w 0xfea447c4c30995 0x12d407943fb8936 0x98612a8260896b 0x211a3cbc47b0f2d) (w 0xd8c44248478986 0x207e131881e86c7 0x5d23d5c4bf0f55 0x8b43764885845a)) (q (w 0x20d62608834923b 0xaca3c8c46f0f21 0xace2038409007e 0xcda2d6c1430b59) (w 0x8d438043378736 0x8e611c8838846b 0x210a1fdc42907f5 0x99440f470188da)))) (q (q (q (w 0x1eae08e87aa903f 0x128a41cc4c51239 0x186447744a3898e 0xf3c3a5859e9087) (w 0xec0b148ef8886 0xf44159403b82f6 0xf34490c26b123b 0xf3c1e8843e9247)) (q (w 0xf7c43483f4924b 0x24a62e98832924f 0x101c01fc03f02bd 0xfc432415f8812) (w 0xfa4245403f8eae 0x24ae18983888eaf 0x1c00680111189 0x13f2496c143118b))) (q (q (w 0x1ad4003800d0022 0xa1e14383e289fb 0x1a94346887d0cfd 0x24c621d8406925f) (w 0x24ce0cb89250e95 0x83249ac9191085 0x2a40e6407980f2 0x34008813a926f)) (q (w 0x249a49cc3cd000e 0x4409a493b8296 0x24fe1de844c927b 0x134226bc4d709bd) (w 0x223c2cc44df8122 0x16602c81809283 0x7324a1c1ad0415 0x21c60d688710046))))) (q (q (q (q (w 0x13a24a2c5ad0399 0x9f417241918322 0x251e0a581ca84fb 0xeb24a4c5ad0419) (w 0xfa443a494b86a6 0x340088530929b 0x14c62a380070a8e 0x4400680070aad)) (q (w 0xe94335494f8d5a 0x3400380e692a3 0x812073c6710022 0x10e424549539232) (w 0x10a435b4955894e 0x2fc2b34957885a 0x256e07a823512b3 0x1f7623883bd0fb9))) (q (q (w 0xfea4aac955048d 0x72c2d1495d877a 0x253422484ec92bf 0x257c0dc84750352) (w 0x124c0a181351272 0x1e744a7820b0b4e 0x3400388eb026e 0x24e42d681430022)) (q (w 0x255422e83d308be 0x246410044498ea6 0x167a100c1a9092e 0x253c10087539162) (w 0x88442182130f3a 0x16b43aa88eb026e 0x3400381351272 0x50c23e88d10022)))) (q (q (q (w 0x1c09a895f0892 0x234400685ad0022 0x122a100c14308fa 0x10a41fe444988be) (w 0x1a321fec49b02ae 0x2562458c66d0556 0xfec4774955819a 0x10e420882211086)) (q (w 0xfa427683bd086e 0x34008800709ee 0x24e41e885ad0eaa 0x13ca477c413129e) (w 0xfec2cf49598556 0x23bc10588430e96 0x10e41f484ed077a 0x253c0a181370822))) (q (q (w 0x4400384f70826 0xf442d68755001a 0x4d43a943fb9272 0x50c0068007026e) (w 0x82a3a9c3d10022 0x257442188ef8442 0x1d4c0b3887509da 0x1d5427b813707f6)) (q (w 0x16b40088007129e 0x104c49c8143001a 0x8040f383d10822 0x11e40a381c087f7) (w 0x23bc42181c1846e 0x4dc276875511d6 0x79c2d181d30272 0x4e610081431272)))))) (q (q (q (q (q (w 0x6cc3aa81c111d5 0x168c0e981f50ea7 0x23be100893903ce 0x18644afc221094d) (w 0x1c1e986a911de 0x210a09cc3fb0272 0xf4c354895f0ea6 0xfec0e98139001a)) (q (w 0x80449c81e70b46 0xf3c122843e8273 0x8041fd81390022 0x24240e086b0887f) (w 0x1aa44af8843087e 0x74c09c801107a6 0x8040f385a307f6 0x24e40f38167129a))) (q (q (w 0x24cc2cf41398402 0x124c30e41398272 0x11e435d43fb892e 0x284049853e887f) (w 0x6a423a81c28ea7 0x253625f83ae91df 0x13ec2dd83910b71 0x25860068011000e)) (q (w 0x3400880070b75 0x840b1817c92c7 0x3342a941638006 0x3042ad49658186) (w 0x14cc04a85f692cf 0x42428d45f78ea6 0x24640ba4105820a 0x25a600680148ea7)))) (q (q (q (w 0x13b24b1c69d12c5 0x1aa40068011000e 0x23ae00888ea92d7 0x1af23a9c0490ea5) (w 0x1d4a4b6c609028e 0x1fea4b7c42902ae 0xb622ebc5d7085e 0x2840e247fb80ae)) (q (w 0x25ce48c820292e3 0x25d60eb8107047d 0x1dd621780570ee9 0x1eda36fc0490dbd) (w 0x8bc47647b78626 0x8ee11d88ec92ef 0x12224bcc9190975 0x18e24bdc3d3079e))) (q (q (w 0x19d20c6c7b1031a 0x92a3d8c42f0852 0x12741c3497d832a 0x33402480f492ff) (w 0xbae1ae82ea9303 0x20e21aec4290975 0x324264483983a6 0x260e48c823e8193)) (q (w 0x261620a82b10815 0x194622d8651063d 0x5fa0dfc1bf0405 0x5544a94203808e) (w 0x262604e84c8930f 0xc1c43f883104dd 0x1392418c7d70606 0x1c1c25d44e58522))))) (q (q (q (q (w 0x263613083849317 0x54a0c8c2f10321 0x6fc25d40218042 0x11743d141539232) (w 0xbc622f84a8837f 0x11e44c7c42d0975 0xb2c13749919232 0x3da3c0c4410f02)) (q (w 0x3c40e341bb8376 0x31406440f182f2 0x32604c8988818b 0xfa4c4c05702f1) (w 0x13c267403f8826 0x20c0d944cf80a6 0x265620984409327 0x1e024cbc5f70b15))) (q (q (w 0x131c4bc4781865a 0x266e155897e9333 0x213a4cec1d309e9 0x2184198484f9232) (w 0x26862348688933f 0xcc2051c0a30e45 0xc1c3d647238f1e 0xfac18384428f5b)) (q (w 0x1eb63d6885a9347 0x7a41f6837b0921 0x26961a886d890b7 0x22ba4d3c0570469) (w 0x1de435b49a9899e 0x76411f46ff8dfe 0x1b0421386788ef3 0x11b423986c89357)))) (q (q (q (w 0x26be00e80b6935b 0x5d24d8c1890f35 0x20ea374c2410dd2 0x12411c483b8092) (w 0x5540a281709367 0x2f4046820f039e 0x90407a80f70426 0x21be0ac886e82e3)) (q (w 0x44003800d1209 0x1a6a482c5ad0286 0x167430489b58b9e 0x135406749b78aee) (w 0x9541a340018002 0x5fc2cf40cf84a2 0x60c023814502d6 0x26e6024851889ab))) (q (q (w 0x156226bc4d70439 0x56c02c47ef8fde 0x1654251859880b3 0x142a251c42d0846) (w 0x12407b49bb91fe 0x26fe02f8180937b 0x27062b485cf0d19 0x8e24e1c41d0d2d)) (q (w 0x173c2b949c59372 0x252e4a5869a938f 0x2726213841d0ced 0x240c28a82ed0a49) (w 0x3dc19e82d69207 0x10ac354433d8762 0xf3c3298671101a 0x1a6a4e5c3cd04d2))))))) (q (q (q (q (q (q (w 0x17ea4e6c5770fd2 0x8e24e0c58f1382 0x21f431649cf89aa 0x18f431d835313a3) (w 0x2840ec81c293a7 0x275e1a9869a93ab 0x3a607480e50419 0x122c19682a106f9)) (q (w 0x108c34b42a1891a 0x1e5445085328917 0x1e540ed85368a67 0x62db800083b7) (w 0xce42fb80970a59 0x39417881b4812f 0x17e2072c22301a2 0x1cec2d64795938a))) (q (q (w 0x3b420b80429143 0x6d4005808502c2 0x143a021c2f10956 0x6d62f780ed9366) (w 0x12aa4e2c97b0b59 0x233448447f98ff2 0x105c3fc48cd85e2 0x1a442d649d982c2)) (q (w 0x27763be85ac93b7 0x154a4efc9c50166 0x278e2c689e18fda 0x3b607d812101d9) (w 0x18b407685cf0ab9 0x3b607d85830bde 0x20aa4f2c5cf0ad1 0x279e111820b0e76)))) (q (q (q (w 0x82a19dc33b0709 0x1d524f4c97b1056 0x3406a49eb9272 0x126436049ed8022) (w 0x25ec4f649ef892a 0x27ce415821093e3 0xd444f8c97b13e2 0x27643f885fa93eb)) (q (w 0x1cec10589e910fe 0x1d1c06a8013017a 0x278c2c749d9841a 0x20bc2a949d993b2) (w 0x279c4f8482f8b1a 0x214c4f949e393be 0x1fc444f48538bf2 0x214c4158211017a))) (q (q (w 0x3ec076882f0efa 0x278c4e080b30b3e 0x277c4f389f513b2 0x57427b40b381f6) (w 0x2772076c49513de 0x5da3f8c0b303d2 0x50c09a482f8092 0x1fc40e58823001a)) (q (w 0x2cc0f4877d0efe 0x9bc20c84aa8167 0x124423283ef10b2 0x18cc2d647f1891a) (w 0x1a742d64853898e 0x1c7431d485390a6 0x3041c2830d0626 0x131c2c1855d0722))))) (q (q (q (q (w 0x214c4f38963095e 0x1b32059c0b30e52 0x32439b471d83a6 0x22ec19182b7009e) (w 0xeb41488385070e 0x3041c880f3075e 0xadc029870c90a7 0xe1c45d83170646)) (q (w 0xebc1d68291070a 0xc5e24a80c10722 0x2ce05983a50b69 0x17e431681d90cad) (w 0x195e382858d0d36 0x168c4ea89b30a51 0x68c2ec859f01f6 0x167c07d81b50e0a))) (q (q (w 0x16744d88502836b 0x227e2c1857f0e1b 0x1d8c07d8121036a 0x6d62ec859f0166) (w 0x68c4ea89b50aed 0x1cc445949b38e0a 0x26ce3b183a51366 0x26d62ae85cf0bdd)) (q (w 0xd4c3f649b39366 0x26cc2ce89c18aa6 0x176407d8657036a 0x6d60d180b30ec6) (w 0x10a424584130d29 0x62438e81708caf 0x167c28c89b90e3b 0x1b1c20986c29367)))) (q (q (q (w 0x2766024871c93ab 0x104c29149df8a52 0x10a44ec89e38a4a 0x1c07649e78846) (w 0x167c4d989e70976 0x88c37b873b135a 0x18e4209863681db 0x112a4d9c4230852)) (q (w 0x12541d6838b0f52 0x18ec3d4c3530626 0x27a64d6862d0c7a 0x10a42cc84130b2d) (w 0x1ea42cd49f18846 0x27a4076859d0b1a 0x176407d81210446 0x1fb42b840ed935a))) (q (q (w 0x27a649c84088f53 0x17442bb83170d91 0xc5a4fac6650d66 0x15c435586590b8e) (w 0xf442d645c78d82 0xa3c1de801a8d57 0x15d41898365089a 0xe3c1c6855f0ad6)) (q (w 0x171c1d683b10722 0x8244f4401b93de 0xd4c00d86ab0dee 0xb3407d89db13ea) (w 0x6b44d681a30b3e 0x6b40d580ed0bb2 0x2cc3b181a3036a 0x16744e0858c8037)))))) (q (q (q (q (q (w 0x6b40d580ed0036 0x1d8c07d81a3036a 0xd4c3de401b8166 0x1a6c28c869701db) (w 0x7641418790836b 0x181436384f90142 0x108c4d989f10bca 0x12543ea428f8bb2)) (q (w 0x1b122afc6c913aa 0x18122e3c5270f7a 0x1e6c1d8850b05ea 0xbd6382855f06a6) (w 0x18f428780ed0c71 0x6d414782f501db 0x104c201818d0ca2 0x1d1c068816107ee))) (q (q (w 0x88c255820d0416 0xe9407d812101d2 0x20d20dac5d90b3e 0x1a5c0ec828f85fe) (w 0x1a6c2fc862d0cae 0x1ea217ac4230bb2 0x271c302455f86a6 0x27c42af84130d57)) (q (w 0x231a2afc4290846 0x219432882df000a 0x166216fc3a5077e 0x76445946ab8d56) (w 0x26dc1a9855f106a 0x167c21186ab05fe 0x28416f89d28abf 0x17bc4d986350c6e)))) (q (q (q (w 0x10a417a855f0b06 0xb7e2ec859f085a 0x13563cd84d501ed 0x7644b889cf0485) (w 0x163434d85f90c5a 0x764376455f8e0a 0x15c420986aa8def 0x173c25d84990dee)) (q (w 0x1c161a988b30e0a 0x173c14786f70ae5 0xd4c38288b303b2 0x167c4db835313c2) (w 0xa3c4da8582851f 0x6d409782df0abe 0x2cc3b185d901f6 0x2c448241b58036))) (q (q (w 0x208c00685b88163 0x1a4405886910efe 0x1672058c1b50036 0x279c4f8428f93be) (w 0xb7c42085c685bf 0x3b44d6828f06a6 0x58420984030ca2 0x82c3a384ab01a2)) (q (w 0x4840748223041a 0x3a62ec859f01f6 0x3b61d6833b01e5 0xeb407983810685) (w 0xb7e1a9846d051f 0x2414046835313c2 0x1dcc358433b87a2 0x100e3dc84a68703))))) (q (q (q (q (w 0x2340e681d31106 0x27841a9846d05be 0x3ec27e83530676 0x1fa4046890485bf) (w 0xb7c31985830aba 0x6c0da80b101d2 0x1d8c2ec83a501f6 0x4844f2401b8166)) (q (w 0x17ec05086df0a36 0x1a8a058c62f01f6 0x3a63c284230826 0x3ec09089d90a35) (w 0x211448241b58b3e 0x2c40da83330d3a 0x6c2c7862f0d1a 0x1d8c2ec859f01f6))) (q (q (w 0x6e1d285b50166 0x23aa021c0430419 0x20ac20440b18d62 0x6c1d340b39272) (w 0x108c2098676836b 0xeba16fc42f0f62 0x126433a43339206 0x23fc287433b8cd6)) (q (w 0x1c161c5881a8b8f 0x17d433d89b10a29 0x10bc21186768f23 0x71626a81c48f53) (w 0x1c00681350395 0x1ee639d894889ab 0x9b43eac39f0b81 0x10bc073481b84d6)))) (q (q (q (w 0x210611f88f2906b 0x5d2422c6e30b2d 0x15c45d418d831a 0xcd619a807690cb) (w 0x18b447488bb0ab9 0x30434b48838b06 0x16b44f948b38ae6 0x23fe47f850291d7)) (q (w 0x62436681bb02ed 0xd3a4b8c42f0377 0x67448a49b18512 0xb7c3d48673122b) (w 0x18a428a81bb085a 0xdac07d85890bea 0x14824d9c40d0b3e 0x5e40c181470fae))) (q (q (w 0x2f4107815502ea 0x25c41d782e701ea 0x26d62cf8333085e 0x23fa0b2c16509ad) (w 0x167c1b589bb136a 0x83a26bc5c7081a 0x632021c2230086 0x82c2e481550826)) (q (w 0xe2c255804301ca 0x88c4d9842f09ae 0x6c07d812f06d6 0x2522021c40d0b3e) (w 0x39639d80f5017a 0xdac44f840d0446 0xe4a0c6c40d0b3e 0x77c0b243938d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1b34120817503c2 0x63409741658312 0x10e00d804301f6 0x258c02184c711e5) (w 0x132c06f80f48087 0x37e0c580570482 0x1664265c8b31149 0x8464f6821089af)) (q (w 0x206c4e285c79056 0x227e09083a706e2 0x2ca10dc21b047d 0x214c19d88b38826) (w 0x19b44a8881b01f6 0x19bc2d7863f0b12 0x19dc2fa81210ac6 0x18a433d81d90dda))) (q (q (w 0x214e3b180fb0bea 0x1bb40ec80df0aed 0x17e445d855881bf 0x37e02b80df11ff) (w 0x11bc2b386e30ae1 0x129c181879e9293 0x1e7e20989950956 0x76412181831292)) (q (w 0x22ec34d49498aee 0x3524dac0571367 0x1fe0b0820f00fe 0x120210dc21b0999) (w 0x86a1e4c3cb0792 0x1b8c32c421b8992 0x4c40bc43cb8c8e 0xf2c10d41318266)))) (q (q (q (w 0x1fc01783c90262 0x68c4168099013a 0x6140c3879f0b92 0x76423782430306) (w 0x15c2178949136a 0x37c26588ff0b3e 0x220c476859f00ae 0x1fe206859f0ec6)) (q (w 0x37e02b89b30aed 0x15c06f877911fd 0x15fc3bc859c81bf 0x1fc109888301be) (w 0x1fe206859f0ec6 0x15a42c788650d19 0x227c1d3885300fe 0x10342cf80430242))) (q (q (w 0x542021c01b01f6 0xdc41b18087135e 0x37e0f480a9039e 0x1c541ec87f107e1) (w 0x88c190834f04b2 0x4bc0d681cf01be 0x24dc1b880a90e36 0x1df43bf801b074e)) (q (w 0xd3a06fc04303d2 0x5441b183d90642 0x73c19a80b70052 0x2a438d81ad091a) (w 0x4840da893706e2 0x10c0f4877f01be 0x4c645e81ce81bf 0x4ce12181d302e1))))) (q (q (q (q (w 0xdac28a871d0b11 0x14a438e859c82a3 0xc140aa88d482e3 0x5442cf421b9286) (w 0x86e054821a82a3 0x62428c87cb0a4d 0x544217821b0266 0x4ce111859f06d6)) (q (w 0x15e42c881650a05 0x3741b581f50266 0x5c42cf8151085e 0x37c3b1804301f6) (w 0x6c0da836b025e 0x241200dc5d90b3e 0x6d4054801b0c66 0x206c482401b8086))) (q (q (w 0x55400c817881bf 0x37e05480de8033 0x6c0908043036a 0x10e41d850c8037) (w 0x4ce066849d01d9 0x54611a82390bd9 0x12405086d10a19 0x1e540a8859f0f8a)) (q (w 0x3ec2da84b90b3e 0x20820a8c8ed0036 0x20820b8c2ff0826 0x195c245869305fe) (w 0x173c2ad41b5885a 0x8e62f686130437 0x17e42b380a10fc1 0x3341c887ee860b)))) (q (q (q (w 0x131c11c83050266 0x1a343cc86148473 0x16d425c82390bf6 0x131c25184ba8473) (w 0x11ec24e82190722 0x15fc2c685530b02 0x54409082390b1e 0x16d425c859f01f6)) (q (w 0x10c2c041518036 0x1b7c28c40438bda 0x8e638680a10f32 0x17e42bf89810a15) (w 0x10c11cc7630472 0x54425c859f01f6 0x17e2021c01b0b6a 0x86a182c559115a))) (q (q (w 0x1d8c25c855f0f32 0xd8e0b680f48437 0x86c2fd87310609 0x8643bc421b8b6a) (w 0x154c2ce857f0b02 0x4843b184b90436 0x6c07d81510086 0x18b43cc85828087)) (q (w 0x16d430580fb0bde 0x9da021c01b0086 0x1c5c23282dd0dca 0xfa43ab841302a3) (w 0x10a430f861b0c3a 0x86e3be8423085a 0xc1607b808d0261 0x1240f480fb0436)))))) (q (q (q (q (q (w 0x86e28681890b02 0x10bc2da80fb0679 0x86c308804d05de 0x167c28684b90086) (w 0x13600d85810036 0x1d0c1ba82271199 0x3ec30983170c42 0x185c30685a503d2)) (q (w 0x13409085810ab6 0x10c00d84b90b3e 0x1d5c1f48150809b 0x1494290852313c6) (w 0x8d424541518efa 0x195c48a86928437 0x12410d8235085a 0x108c216842902a2))) (q (q (w 0x5460f4859f01f6 0x5140b981f70895 0x11742398313036e 0xbc4254852702e7) (w 0x6de24e82290426 0x1484293845f0ead 0x17a425d847708e6 0x1274099838b036e)) (q (w 0x167c07d80491372 0x7a418241b783d2 0x62411a851883ef 0x3ec0a881b703ee) (w 0x6c2da84b90b3e 0x15c20a8c04d0086 0x8643b7857302e2 0x5c41b1822882e3)))) (q (q (q (w 0x10b421481b5019a 0x25ca0b8c59f0846 0x265440386f90346 0x62c46486970fae) (w 0x2fc114859f0306 0x15d20dac5670432 0x84c17884a902e6 0x15ba0b9c49d0452)) (q (w 0x15cc17f87d71006 0xe440b981830316 0x6d424e81330716 0x3ec0a8812102e2) (w 0x6c2da84b90b3e 0xe9c026804303d2 0x21e43a1404391da 0x5460248304809b))) (q (q (w 0x210a021c04312c5 0x5b44ad41718036 0x195c059869482e7 0x148a0dac4290d22) (w 0x260428f89e30166 0x167c21484230972 0x167c0b880fb036a 0x258442b41b78036)) (q (w 0x206c34d856706a6 0x15cc1a988ac83ef 0x104c3fc421b8d8e 0x8642bb857106a6) (w 0x7dc10d82410426 0x7de2cf84290846 0x122c32b88c90881 0x5cc0fb421b8306))))) (q (q (q (q (w 0x5c407d81b70242 0x167c25c85b50086 0x1be425d41738036 0xe2c2558413036f) (w 0x1a6c23682131296 0xd4c3de86970482 0x14a20fbc69b0a32 0x7dc24e87031302)) (q (w 0x81410a88ae83ef 0x26c2bd8169099e 0x1464066849d01e6 0x62428885050a3a) (w 0x21542b341f783ee 0xe4438185768453 0x8a418bc49d0266 0x1be43c386948453))) (q (q (w 0x86405f84410826 0x60c2b388c90d2e 0x48411483170316 0x3ec0b8817303ee) (w 0x6c2da84b90b3e 0x260428d40bf8086 0x185425c859f01f6 0x4843e0856882e3)) (q (w 0x185434680fb02e2 0x232c4ca41718036 0x1e1435181710306 0x127425d859f0846) (w 0x2fc39986150d1a 0x10e021801b0972 0x2fe07a80c51151 0x31607a81f902e9)))) (q (q (q (w 0x5c633b89950ce9 0x10e4768043074d 0x10c0b9c4c712c5 0x131c4b8404391e6) (w 0x2a40f4813082eb 0x62421781750bda 0x188a098c3a50c22 0x1434217813102ca)) (q (w 0x3ec2d286170c22 0x4bc06e83a506d6 0x15ec4a84131898e 0x14520fcc42f02cb) (w 0xe941b585f50376 0x16b44f541bb898e 0x5d44d385f88453 0xc5e4d3851882eb))) (q (q (w 0x7e40dd817582ea 0x23620ddc3a506d6 0x73c228834f004e 0x7a449b871b091a) (w 0x167c1b881bb0152 0xe943c841bb8972 0xd641c9433d898e 0xdac0ba833c86c7)) (q (w 0xdac0fc4175874a 0x74c0e741f9874a 0xdac0b2433d828a 0xaf41b14165874a) (w 0x19c17583af0db6 0x1a6c32382ef098e 0xaf64d380678312 0xbae0bb833d0485))))))) (q (q (q (q (q (q (w 0x6ec0b282bd062d 0xdac25c80fb0262 0x37400d859f074a 0x1a32097c043025e) (w 0x4c630a866d134e 0x6c2cf80fb025e 0x156a097c043074a 0xaf6308861310ca)) (q (w 0xc9403782bb09c9 0x38c3ec83af075a 0x158c10c839101c2 0x16bc337895111ca) (w 0x14c02b804f0c7e 0x1be4ad84c7074a 0x3862ac846f0aed 0x38e0e981a3126d))) (q (q (w 0x167c07d806f0579 0x10c1d2801b0972 0x3ec098812f0242 0x10c1d2801b0b3e) (w 0x8d4316412f91da 0x4bc305858311d2 0x6c2cf8043074a 0x574276401b81f6)) (q (w 0x2842fc40438d6e 0x24e4193412f8cfa 0x97c12c83dc8263 0xc5e11187388577) (w 0xc96263822f0975 0x43c263822f0485 0xcf61a984fc864f 0xc3c268809b0685)))) (q (q (q (w 0x117423f829309d2 0xe2c1c7838d0952 0x32c149c3ad0762 0xc3e07b809f01ea) (w 0x43c263822f0389 0xebc15b8386838b 0x22ac07a42b7871e 0x1a54249869886c7)) (q (w 0x16b42e3439393de 0xc5c1e5c81b0793 0x1c0088968862f 0x28436885b887b3) (w 0x168c008800d000e 0x8bc08785b51086 0x1a441c58132881b 0x8bc20685c10c32))) (q (q (w 0xc5c2da810f098e 0x112e0d484f6881b 0x1df423fc5ad09a9 0x7a43be801103d2) (w 0x692206c40d0286 0x3c4067868f0b6e 0x13c0b58169019a 0x8bc07b80f300a6)) (q (w 0x61c0c280a1021e 0x5a60ec81c481e3 0x5ae2f686230142 0x8e417a86ef0b45) (w 0x167c2da870702d6 0x1a6a0c2c10f045e 0x8bc079879b019a 0x284078810f098e))))) (q (q (q (q (w 0x3c436e85f881e3 0x8bc2cf816b030a 0x3c638385b5098e 0x8bc43581690cf5) (w 0x3c41d34169821e 0x136c27882f681e3 0x12cc0b7820682d7 0x2340e6857b0346)) (q (w 0x33448981d30fb2 0x8bc2cf810f036a 0xc5c20680f11086 0x5b42bd821a82df) (w 0xc5c2cf884302de 0x14c027829282db 0x1ad40e9894480a7 0x131c369808d0486))) (q (q (w 0x15ea0b7c22f021e 0x81404d82151352 0x1274087822f01e6 0x11044ea85eb019a) (w 0x60c0c586c705fe 0x1acc2e8869b02de 0x167c26381f70cca 0x26620b7c10f045e)) (q (w 0x43c25a418588da 0x133c07a418783fa 0x7840a081870136 0x85c10a81fd1226) (w 0x614120810f045e 0x1a3c08784c7045e 0x26e2cf86470b6e 0x232434b8995036d)))) (q (q (q (w 0x131c04d81830316 0x1b74236822f0b3e 0x5b4421816f08da 0x3c42da84c7045e) (w 0x31204dc317081a 0xe9a078c10f045e 0x20d42cf409b8136 0x5be04d816d874a)) (q (w 0x26c0c2c3a501cd 0x3d405e86e8830f 0x69608784c7045e 0x8bc12181bd0ee9) (w 0x6920dac10f098e 0x20c20d2c59f00ae 0x83a0dec7bb04be 0x3d405e88ab0032))) (q (q (w 0x23aa00cc8af01ee 0x25ec08780f5017a 0x8bc2cf805706e2 0xd8a0c3c09b030e) (w 0x43c1178169013a 0x7de19b826e838b 0xc920c3c18709f9 0x76419341fd88de)) (q (w 0xc1c2098722840b 0x6240b886770a2a 0x126410281830316 0x8bc0ec81fd0676) (w 0x19c4320810f098e 0xe94338890482e3 0x25440b885f50152 0x242c3d64171874a)))))) (q (q (q (q (q (w 0x51c0008693005e 0x55403f817901ba 0x27407a80bd041e 0x13d40b482130132) (w 0x7d41d2810f098e 0x1a44117859f00ae 0x632485f90c8e 0xbe4d188630f59)) (q (w 0x1a5c0c480010a31 0x76423782050316 0x11f42cf81710bf2 0x604d816f030e) (w 0x51c35c83bf0509 0x55427c8179028a 0x3d405e820f0362 0x132c35f86c502ba))) (q (q (w 0x84c02b810f045e 0x2654004899e81bb 0x249435b80430826 0x10c3b8802e8087) (w 0x63449281b1066e 0x25242804043874a 0x5a608784c7045e 0x1aec20987710f59)) (q (w 0x5a40c680430726 0x5540bc8145028e 0x22ec07a80bd041e 0x15c23e810f098e) (w 0x37449281890426 0xe940fe8499092a 0x40d281830316 0x8bc2cf809b02e2)))) (q (q (q (w 0x231a021c16f030e 0xbc12f800904b2 0x1c242348607066e 0xe94087807f064a) (w 0x17fc0c1821308fa 0x10c285818b0c0a 0x26c0b881a50312 0x3762cf816f030e)) (q (w 0xc0c198825f0565 0x180c209899510c2 0x181428580dd0932 0x62c0c480430bfe) (w 0xe9410981a50306 0x26c0b7818702e2 0x1de2021c0010b3e 0x37608784c7045e))) (q (q (w 0x43c11781df0031 0x1fc11184f500ae 0x142c2fe847d074a 0x16842f8871f0312) (w 0x10c06e84c7021e 0x5bc0c381710002 0x6117859f0136 0x15c087822f01c9)) (q (w 0x10e11180de8033 0x402180190b3d 0x5bc0c3859f02e2 0x27405f40018136) (w 0x43c117886b01e2 0x167c00cc21500ae 0x16dc34789510c26 0x267438d40438c8e))))) (q (q (q (q (w 0x264434b869307d2 0x8bc2cf8043114e 0x10e309810f098e 0x1be424b81310d31) (w 0x10e30985f90086 0x114400e88d9069d 0x24dc24681cf0172 0x2a400ec1e90e36)) (q (w 0x5b434d83710086 0x13340ea82428087 0x8bc07980c91152 0x13c03fc10f098e) (w 0x15ec33785af0c7e 0x17d42cf8217042a 0x54c3ec409d819a 0x33424e810f098e))) (q (q (w 0xe9430885f5013a 0x43c0dd850c813b 0x18840de861e817f 0x2fc4d3897b0c36) (w 0x11d40c1818b0312 0x43c2cf81b508f2 0x269c2f640bf86e2 0x2740878325017e)) (q (w 0x26c000816d0086 0x188a05fc59f0036 0x27408780bf134e 0x26c000816d0086) (w 0x210a04ec59f0036 0xdc400e40bf893a 0x269c33d401d8152 0x2fc04e801d0c46)))) (q (q (q (w 0x43c2cf801b0086 0x6e000809b074a 0x10bc0ec801909e9 0x1a3c2db86470bf2) (w 0x131c117861312a2 0x1ea416f87ac8033 0x22bc02781c4803b 0x854237879b00fe)) (q (w 0x19bc2fa80cd042e 0x8bc308863f0b5e 0x11f41d2810f098e 0x7f42f640438032) (w 0x10c03fc9a7085e 0x13d2021c019021e 0x131c11785f503b2 0x43c00c804300fe))) (q (q (w 0xcdc0174019874a 0x60c34b86930087 0x1bb40a381750ace 0x84c0fd821901e2) (w 0x12cc08784c7045e 0x15c2fc86490d22 0x1de424b869912a2 0x131c30985f903b2)) (q (w 0x167c00c847d021e 0x22cc30f407f845e 0x76430c84c70dda 0x1be403f849d0bda) (w 0x43c117859f0032 0x1fe21789988033 0x8bc02b842f0189 0xbc34b409d821e)))))))) (q (q (q (q (q (q (q (w 0xcdc04e81830316 0x11ac23486930d32 0x19c2b3851900fe 0x11f408782130432) (w 0x254402b86490d22 0x1fe217832480cf 0x74c49b81af08fd 0x11a434c86490d22)) (q (w 0x19c11f895100fe 0x43c263822f0c26 0x8bc426830480cf 0x43c2638057085e) (w 0x175a03fc3a50c22 0x183c017409d898e 0x11a430d8621066e 0x187c286809d08d6))) (q (q (w 0x1fc0c1818b0312 0x43c30c8611057a 0x8bc2cf8019074a 0x74339402f8426) (w 0x19c4320842d03f2 0xabc1c4401d874a 0x133c103807102ae 0x24dc0a081a309ce)) (q (w 0x13c12181d303c2 0x8bc07880f3056e 0x85c066810f098e 0x19bc2d7863f042a) (w 0x10c33c404f874a 0x12ec23584690ce6 0x13c0c1818b0cee 0x19c4037801d02ca)))) (q (q (q (w 0xe9408784c70c82 0x8bc2cf80670426 0x19c087802f134e 0x26c000801b0032) (w 0x183c137401d8b3e 0x18844d183370ec2 0x27423584690c36 0x187c0c181890a1a)) (q (w 0x184415e88a70e3e 0xe9408784c70c32 0x25ca017c22f0b3e 0x131c11784f501c6) (w 0x19c00e802f019a 0x400d80190b3e 0x16b40e8401d8136 0x1a440fd8145005f))) (q (q (w 0x7fc07a4043893a 0x13e259822f110a 0x1464037830303ed 0x60c0c4899510c2) (w 0x229c34b8413009e 0x192434c80570086 0x127424b869112a2 0x2a400e86f91086)) (q (w 0x26c000801b0032 0x8bc2cf84c7021e 0xd4443e400192c6 0x6e26086f68033) (w 0x1a7c253803f0f5d 0x10b43c280e90d46 0x1bc44b9401d8846 0xd2c408403f81e6))))) (q (q (q (q (w 0x13e3f1869e8087 0x1a2a000c00111d9 0xe12033c9ad1342 0x12ea037c3870622) (w 0x4c276407f8f62 0x16b42e4409b801e 0x168c0ec84fc813b 0x3161c8888e817f)) (q (w 0x34003801109f5 0x1a1423986ba8193 0x8b412040dd8ef6 0x1674235859481bf) (w 0x1c00884f881c7 0x4642b140e5801a 0x3c624e858c81d3 0x50622a899308ad))) (q (q (w 0x54e336842f0f65 0x554208844f0415 0xeec1e283ff07f2 0x6a4239893e82cb) (w 0x23ca0b4c4990626 0x16b43aa40018002 0x5be081855c82db 0xdca0b8c157102d)) (q (w 0x112c0b841758722 0x344a7801111da 0x5e62d18843000e 0x34008847509ed) (w 0x18020c3c5a3000e 0x181a0c5c47508e2 0x167a0c5c18b087e 0x6960c5818d80fe)))) (q (q (q (w 0xfec310849b0d81 0x6961c981a48363 0x19dc0dac4af0f69 0x1a5c2618157077a) (w 0x135a0ddc4c30c3e 0x884470824901f6 0x1b1435c86bf0376 0x130c3d881390cee)) (q (w 0x12fc0da867a8377 0x12fc2f5869b077a 0x5de1b58176836b 0x6f648881830336) (w 0x25b436186c9036a 0x12fc0dd875f0b62 0x6942cf87b10002 0x54c21a895c836b))) (q (q (w 0x4e435185fb028e 0x60c096817682a7 0x185411089110492 0x54e2fd814702a6) (w 0x55c1de87b50cd9 0x6f430a41778d1a 0x51c0a9875f02ee 0x1a842fd86a50d3e)) (q (w 0x40d284af036a 0x12ea0a9c59f0f62 0x5de0c587b10362 0x62e36481c10c45) (w 0x16c40c584bf12c5 0x7ac41381770eca 0x167c000815303a6 0x21d41e7817882a7)))))) (q (q (q (q (q (w 0x6320bbc1b1078a 0x17fc0c341798362 0x20c3c17908ea 0x61e0c3818b904e) (w 0x21d444083cf1055 0x1e2412341a5843e 0x15c06689530426 0x1b242cd869903d6)) (q (w 0x18840ab817908de 0x167c3d880010362 0x61c36086790c0e 0x166c0ba869882f3) (w 0x1b040bc81a50aea 0xf1400081870cf2 0x212c350417982a6 0x17ec23a859f0f62))) (q (q (w 0x1b0a0bcc1790d4a 0x167a0c3c6bf0272 0x81a0a9c15302ee 0x55c0d487fd11ce) (w 0x7ac09c86050c3e 0x61c257859f0d36 0x5e40a984c3097e 0x4e436441538002)) (q (w 0x130c25f81530d8a 0x163a0a9c1790002 0x6a4257868d02e2 0x1a842fd86150d4a) (w 0x209c0bc859f02a6 0xdec1f841538002 0x7ac09c87430892 0x16b4008865082e3)))) (q (q (q (w 0x167c3d881b682ef 0x40a981710e16 0x15c081895a82f3 0x184c335858d0ace) (w 0x17ac4c4875c834b 0x1d940a386c30cf6 0x5c40bc85b1097e 0x54c2cf87b10002)) (q (w 0x5e623784fc82e3 0x5e448f41b18b46 0x1fc09c81b082f3 0xfd20d8c0010b3e) (w 0x1cc12688750056 0x63438381790086 0x5041e9845f08c6 0x5c40a98001044a))) (q (q (w 0x1c0a740438362 0x50449383d302f3 0x4021824903d6 0x10e0d8817102a6) (w 0x17e20b8c179124d 0x22ec0bcc69b08de 0xdac03f873f01c2 0x1fc0f5804c80ff)) (q (w 0x3ec091812d1206 0x13449c8042809b 0x54c2cf80010362 0x40c08685008087) (w 0x10e37c8042809b 0x50203fc13909f9 0x24e403f875f08be 0x54c0008043097e))))) (q (q (q (q (w 0x88439d809c8087 0x1942021c0010086 0x55c35f407f8b5a 0x10c4b1409d8c3e) (w 0x54e40d87668087 0x10c0c6c1e50ffa 0x45c28140438002 0x15c2c0404d809a)) (q (w 0x88412441178c22 0x177a0d8c2331092 0x179c284804b0176 0x23b411d85e10bba) (w 0x402181b1025a 0x2ee45d86128087 0x1f820d8c103111d 0x24e40af41b58206))) (q (q (w 0x2ec2ad41b78826 0x3c607885808177 0xf44415800d1169 0x6ee021893902be) (w 0x6f649c89210791 0x24e445a89211055 0x67a0aec15d0383 0x924123819f825a)) (q (w 0x6ec110815c838b 0x10c0de80010086 0x3fc2b440438376 0x32405085d48377) (w 0x168c42188ed1036 0xe942da822512c6 0x75602180010afa 0x13f44a784bf06b9)))) (q (q (q (w 0x15f42cf81390df2 0xe9400081390e0e 0x262a0efc9630086 0x7de12381e183d6) (w 0x15f40fb819f0491 0x7840008043074a 0x42be8043074a 0x1d4c292419f8f06)) (q (w 0x924123812d0306 0x187c04e859903d6 0x167c0cf84c30ebe 0x1e0c0ea86f90002) (w 0x2760db896303be 0x125c34881770d31 0xe944218939093a 0x1d7c1d287070976))) (q (q (w 0x1abc49c8170825b 0x7ac09684230bca 0x15f42cf80430ffa 0x4b20b8c09d0002) (w 0x7540e2857d03d6 0x4b60008043013a 0x15cc2cc81030d55 0x4b4211801d0916)) (q (w 0x7540b881c503d6 0xe942da80010b3e 0x760c5809d0086 0x10e2c683910aa5) (w 0x600e818d0001 0x76106874701a9 0x276099896701d9 0x3b634b87bd0a31))))))) (q (q (q (q (q (q (w 0x4b62a6811d0c71 0x5c608781090a6d 0x5de2a086d10a69 0x62e087811d0a59) (w 0x6362a0849d0a69 0x67e302846f0d8d 0x6de22f82a105e1 0x7161aa8095051d)) (q (w 0x11cc36286f30a4d 0x26f428b41d586aa 0x20ba0eac1d503bf 0x2540e78517028a) (w 0x40db81d5011a 0x6de0c183a902ce 0x8ec0e289b901ed 0x7561d2823b03be))) (q (q (w 0x75404a81510a2d 0x60c1d2823b036e 0x6dc0a884fe836f 0x21cc1248183024e) (w 0x59c00081e70402 0x546112823b0752 0x6de2da846d09f9 0x1fe008893900fd)) (q (w 0x756348801111e1 0x6dc2da823b038a 0x11b4029830e836f 0x14fc29c85410aa2) (w 0xd5c0db85450a5e 0xea40b3800102a2 0x23b411283a50476 0x546084853080a7)))) (q (q (q (w 0x402981b791da 0x1d9a029c3a902ce 0x1fa433e41df83ce 0x7864e6846d0aca) (w 0x7ae23680950aa1 0x7de2b287ed0cf9 0x77c1ab81e103d6 0x206c11d81670002)) (q (w 0x6d430941df8752 0x5de0bb81c50ace 0x15040c683910139 0x7dc0bb80950a56) (w 0x206c1e483a906ae 0x79c0a9409d8752 0xe9402981df013a 0xea40b380010476))) (q (q (w 0x14b402187c2813b 0x59c000809d0b16 0x10e1d48053074a 0x27608481030a55) (w 0x27429681130aa5 0x40298043013b 0x13e2021c3a902ce 0x4400680070f3a)) (q (w 0x10a449c882b129e 0x10c1d4881b0846 0x54e39d876680a7 0x1abc0724177844a) (w 0x100a0c6c42301cb 0x89427e894f0826 0xe941d4800106ae 0x59c0bb81d3031a))))) (q (q (q (q (w 0x14c0218429096e 0x8940f381528087 0x10e47980530086 0x14e29e83610cf5) (w 0x1c02b88bb0b71 0x39c0648011001a 0x54e1d4881b0476 0x23b20bbc4991171)) (q (w 0x59c000809d02a6 0x229407341538752 0x2f611287b9017a 0x15c421823503a9) (w 0xd84311418d81ce 0x8ec05e818c836b 0xd8427f40bd82a6 0xebc02982ef0a52))) (q (q (w 0x54405e4153875a 0x23b41d481670002 0xf62021c04311e6 0x6d429a40bd8a3e) (w 0x59e15a827c82a3 0x1b520c6c88f0d2d 0xeb41d7805305da 0x46c29641b58752)) (q (w 0x42427f411b821a 0x159208dc11b0a06 0x158a0efc57708da 0x15ca0f0c53d0226) (w 0x10a0f5c54d0226 0x104c0af41f7847a 0x11a423586ba83f3 0x1af423886c883f7)))) (q (q (q (w 0x8941cf41fb83f6 0x50c003893c83fb 0x43405e41ff801a 0x81606086128403) (w 0x81e3f087d90acd 0x1592064c56d0191 0x1b0a107c56f08ee 0xe8c073421788d6)) (q (w 0x25e0dc80968437 0x1e210fc2231085 0x8ac4ba407980f6 0x8ee11686cc8473) (w 0x1eda123c9250eed 0x24644ad424d892a 0x9f608586de84b3 0x1e6a00dc2370035))) (q (q (w 0xfdc0b242378456 0x1be24a806e82cb 0x932142c91911dd 0x130411b424d88f6) (w 0xa3e4928780846f 0x190a149c1031175 0xa86128866106ca 0xabe28b846d0a51)) (q (w 0xad6286849d0a31 0x190a15ec25d08a9 0x10ac33b42df819e 0x19b2178c6cb0d72) (w 0x163a17ac69f0856 0x136026851b0376 0x19ca0ddc6e10d3d 0x16b422b42f7884e)))))) (q (q (q (q (q (w 0xc1606181768607 0x1a8a183c2590b2d 0x62c2c1430f8376 0x25dc305417182e2) (w 0x56410843119232 0x2a40514159835a 0x1844368866a8147 0x169c24e85b88423)) (q (w 0xc9624e862c862f 0x11620b7c16f0b05 0x10cc121431b8636 0xc9430543278762) (w 0xc9e19384ba864b 0x5bc08c810f0aa5 0x18a4087858882df 0x3c40878324866f))) (q (q (w 0xd2e0388260864b 0xd7627684250aad 0x1f21b0c9790b49 0x2404314407d8106) (w 0xbde17b86b68107 0xbdc212842b0ce9 0x165c0bb858885ef 0xe2608788f286c7)) (q (w 0xef62c9810f0c65 0x21320c0c82b0301 0x118c18d43d98bd2 0xb601682a48637) (w 0x10f2152c36912f5 0xa221f8c3cf07a2 0x25c4cb42998532 0x100e0f6877c87f7)))) (q (q (q (w 0x1036357865f04dd 0x97c12e80131181 0x22e04580b48867 0x180a21ac4130565) (w 0x108435f443f88de 0x25940bb44499392 0x404280444b8b2e 0x228c2cf444f8216)) (q (w 0x1622228c04700ae 0x1b8a231c58d108a 0x11ac339446d88de 0xc34405447f8cf6) (w 0x150448387ce8903 0x1b8a245c68d0c5a 0x13cc2c744a388f2 0x12e635088b1096b))) (q (q (w 0x24c3f5415382a6 0x16342fc85190a82 0x1452049c91902a6 0x132e2c4867512de) (w 0x46c2a181050b1d 0x46e19b866c820b 0x150a19bc10f0c59 0x12e434644cd820e)) (q (w 0x13564ac8598899f 0x159a19bc3370b19 0x160a26bc58d0202 0x136e2ae853701fa) (w 0x1b0a272c1070a55 0x135434b443f887e 0x139e1e6891c89ab 0x13c631484270c6d))))) (q (q (q (q (w 0x167a27ac2c70b89 0x60c0cd81970996 0x13e616388b68997 0x13ee002807b1361) (w 0x3ec086885f0a31 0x18f423586348a0b 0x272422486748a13 0x14564ac843e8893)) (q (w 0x202c231451d8e7e 0xc7618e81b288c7 0x162429e81090369 0xc142b945258cda) (w 0x42444745278d7e 0x14ae0bb894e8a53 0x209422a831d08ad 0x115e08084e4863b))) (q (q (w 0x139634683370759 0xeb21c1c3830b2d 0xe2c25a452f82e2 0x19b425ac6a10556) (w 0x153408485988abf 0x1afa2bbc3ad108e 0x1be44bc44d589aa 0x256439f457983ea)) (q (w 0x15f64b283848af7 0x167a10bc2170d6d 0xc1421f4591934e 0x246425d817901c2) (w 0xeb22d0c1f50df2 0x21d22d2c68d120e 0x1d3a2d3c3cd079e 0x3160cf80e1018a)))) (q (q (q (w 0x1a842b488b11039 0x15a4080858e8b5f 0x85a0b7c16f0c5e 0x118a2d8c0e312b2) (w 0x118e0fa86f91232 0x1f821c1c80b0705 0x158c2c4826100e2 0xb3c18342618cde)) (q (w 0xa44191826102ee 0xe1c1d783ad056e 0x7d437c84b908c6 0x11141c5830792ca) (w 0x1d8c2d045b78ec6 0x66401d45a1896e 0x1eac2a580010296 0x15c436185230432))) (q (q (w 0x25641d081f51232 0x171648c89650fbe 0x171431b81750ab9 0x12e40c2844b0b42) (w 0xe841c583390b6e 0x2a416a88c28897 0x8643d5853d0002 0x18a433d85630e5a)) (q (w 0xb561d087631232 0xe8400089391275 0x3142dbc1b50b43 0x112c18384b905aa) (w 0x1d8c222838b0672 0x5dc23f42d58742 0x259416a8307042e 0x1d8c222838b0672)))))))))) (q (w 0xd2c23142178742 0x8441d682b706b2 0x162442c80cd051a 0x19b433786710cf6) (w 0x2464222838b0672 0xe843b181f50df2 0x211842e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(3,1867911),(6,1867915),(8,1867923),(10,657604719695413264),(12,977344347165614102),(13,4464621008333423632416),(14,846779546229506194),(16,126456052375695),(18,181855382048789458900420213348846143520070603411497105),(22,574469467897426504578755592326),(23,125356607848598),(27,112163810410637),(28,7158183480145401471146),(29,1053944579198673062),(31,3732416490000810971946652512018458),(33,824229107063062575),(38,123155772473377),(39,569520122640089334239401345086),(41,9150512885652569923662),(44,8670811983992216232071),(51,136355683942519),(55,2332724720236450689190755142156294),(57,65289816507427531120648328),(58,14832328853),(59,116560246309013),(60,103366643605651),(62,116010826260627),(63,16309321942),(65,8486466157489234174016),(69,534854175943384603354314457224),(73,2765610946135797776964346264117464318813364256),(75,83568722632727),(77,126456924520550),(78,85772108308513),(81,6752197464743073595478),(88,1982578),(89,15839617252),(93,56220806275486318885855246),(94,1179664),(95,136351656190009),(98,5030631860631032463559902878097440),(100,1277980),(103,64877025058838),(107,12483526811),(108,64080595611984007657504902),(110,133056343752823),(111,4722659249833994739744),(112,1116992773615968284),(113,136354877857822),(114,1966192),(115,1687630),(116,7600761173241754034209),(118,8855085727059280592928),(120,12483256350),(130,123155504037921),(139,927843781712404495),(141,1008919579114192929),(143,123158188392481),(150,8855301930079440609313),(151,963870381855465495),(152,136905507037366),(153,2596388617443686728443721152725023),(154,873790146729820294),(155,873792345753075846),(156,16712081601),(157,124804368777350),(160,1099011914909302966),(161,195),(167,100067236438150),(168,9150422813660022513722),(169,337598992448217493003604182726742928482336),(172,73450656099160081296490635),(174,1058459174747725981),(175,1062978719843827886),(176,128654538793098),(177,8633913992795529732231),(178,68613477081142128366411850),(179,579418810166048820720061988999),(180,34760565381073157854027831),(181,2271877489007275099306782794203152),(182,136905506980066),(183,123158188490785),(184,105563317608481),(185,15033442369),(186,3948040130970779901981),(187,481935743771074586),(188,136351656632410),(192,125356070977678),(194,1761358),(195,1053948423730757738),(197,83569393803297),(198,8854874055128015036448),(200,153824247165813226898073070772647151149090),(201,508960089509019718),(207,1117024661198004336),(210,62266542601563696674619439),(211,9150454358654328242328),(216,4169401060405050335261),(217,102266796662930),(218,614090802635468669987398058016),(219,10201341985),(221,569520122640089334239602671678),(222,129206442221724),(223,132506923532405),(224,15772270730),(226,2596440612436493988933551572377625),(234,90),(237,1116998270905163831),(239,1117010365802012700),(240,7600761203479598972961),(245,8855139800492855271457),(248,8892357587952331268290),(251,869295341987176495),(252,1085496717980680366),(253,136355684073591),(254,8265136757101452337341),(255,1867943),(256,79171347030047),(257,96768768655375),(258,837701418608730139),(259,702593979610554390),(263,1035945572509343772),(264,22655985237711636425478926320861164137291171979296),(267,337600488032574004314525808618515240280096),(269,1843278),(271,12684861498),(276,16712098020),(280,105565600006207),(281,12483674175),(282,409860003831472142),(283,544971292731113504),(284,4722659249834464370713),(285,4722659247634904252433),(291,1117025214578606256),(294,4280162589091381600311),(300,702593979610554382),(304,280418592601178745646894537244727432405024),(307,1008927826257715356),(315,8892357580805304344770),(316,12027736550504451858438),(317,1121523315976560841),(318,292759816382890001),(320,1044962122311327951),(322,517946396499173398),(323,8523413693231168536710),(324,1035941177416278150),(325,1035945575865442438),(327,8892326058356624605360),(329,3579078211952684802062),(330,132506990485703),(331,1094503917571219657),(332,1049465170840576134),(334,132506923507913),(336,1089988763675459651),(338,136904567431383),(343,1117010364996706320),(345,1062978719843991756),(346,102264246067216),(347,38690127670121315522838554),(349,15571148995),(350,134156727894211),(353,129207784546474),(356,1058460825156141226),(367,117655663566870),(373,30409133081966396258690910418658131982),(376,131956832059503),(378,1035951073422860384),(379,128658297176175),(385,134156727910626),(386,3948017612972643278877),(387,2609492115459629332731013184415296673813061664),(391,594280740356328245981638033470),(392,12886425663),(394,9187505493132019597506),(395,837749804301860987),(396,7785075497090016829519),(397,133605092925618),(398,616567893005251421379734544570),(399,117661972979858),(400,133055135768722),(402,864793391291703329),(403,21270122678718304475071195484671901728),(407,1121528813870252237),(408,8707890138418337300668),(409,72543149884024840413478944),(410,134702188167317),(411,105559626563617),(413,128656685883470),(414,136345952133207),(427,1117015867252736089),(430,8634112134683976319087),(432,6862765323250385666083),(433,8634004018602950508570),(434,517963990832963654),(437,113259361722383),(439,8412692696941886718105),(441,3948017612972643049501),(448,15369650290),(449,70726661867390990851629115),(452,105559626096671),(457,16242262139),(478,125906967076897),(480,15705358563),(481,16242229475),(482,16242262243),(484,15302353052),(485,15033917596),(492,594267138096255234921281863712),(499,544999334170386520),(504,16175112400),(505,74962293209726508034818248),(506,136355549880520),(509,963870386016411671),(510,486447588594638895),(513,1121522214183026840),(518,1080980472493310064),(525,131957302051020),(537,133603750527158),(538,1085496717980844236),(543,1117021362663121002),(548,131957100494959),(551,702640711069343775),(552,7121190889709925294095),(555,702645109115854879),(561,579418202788166080264604893243),(563,136355885498580),(566,38690090821669164511903799),(575,1117019165250478158),(576,7785075488843612250143),(581,9150593972439786160218),(593,38689574294820702134976567),(602,70730425584149128914001979),(604,70730425516595134570651707),(606,4722803382616940863513),(612,14351864145614343323654),(613,72846414635855541835513915),(614,8264825944946159919135),(615,8634085146068742012987),(616,15089733908562725388294),(617,8892389114799325806786),(618,8855491059272215289915),(619,85767947296801),(620,3187015),(621,864776900563173409),(622,12886392895),(623,1012654900665982928595003260938),(624,3350845),(625,80273610948709),(626,8265006106525253189720),(627,129207985881292),(628,15052993570294320398402),(629,80273610948638),(630,1035908187906162790),(631,262466865186225991416331452422),(632,1053955575388168256),(633,414381198463688735),(634,132505983885488),(635,1089951383434608754),(636,74962293182703810289180872),(637,569517707998579937309007175827),(638,2031736),(642,72844901921723921962639391),(643,130307833077937),(644,1117019164310954048),(649,544971292731129894),(650,5030616992654515355043940230717471),(654,614088988361146893926262235195),(658,614090803299794664217039831118),(659,594281946773318592497587970107),(660,4169401060405050335257),(661,1053892896447127578),(663,7084234341823082627160),(664,1245208),(665,1116992773347090489),(683,1053922586415644778),(687,70730425584209602389172283),(699,39879923116756757889442749497360375870),(700,1053912689468620859),(701,614073270001148107264059105339),(702,5755933640735561760827),(712,6419876808651683659807),(719,1425454),(720,9150666051478529433753),(721,1490998),(722,74961665642069548990152736),(723,127008962429102),(725,864771402066083904),(726,1867955),(727,579423645832217560579511640123),(728,614088990132034325002379190331),(730,1753174),(731,41210936219630553974452527005933731872),(732,80273610948698),(733,1008886590141939808),(735,4722897968105995853886),(736,1876188),(742,4501487489178541875226),(745,133605831188693),(753,133604756594739),(761,819735405792378934),(763,963870386016215063),(808,1094498968627724434),(871,35667370426252419142180911),(872,3357586677029776121878),(875,4722915986902954262575),(876,508960090113040416),(878,4722897968104921874491),(880,4722915988552222040126),(881,4722897966455654572094),(883,1058448728514674830),(885,828762948495417479),(890,1094503917571063974),(892,15704998011),(893,544997683828563985),(894,136354878636151),(895,131957100691567),(896,544983389170819097),(898,995414823251222560),(901,136354878374007),(903,968374537145409671),(904,8965991420966902775942),(905,34156212980577554080808998),(908,1044962122311065775),(909,1121523864993988761),(912,1121530463808848073),(914,12483739711),(915,1008911882130563130),(916,123158188269658),(917,1026944424931295426),(918,1117005969500332110),(919,1040432131183337622),(920,9150593984536427307062),(922,1121496924475826326),(923,14315123807345938333762),(925,1876156),(926,963872035351486494),(927,136351656632350),(928,131955220668446),(929,136905506881720),(930,16309330098),(932,1085463728604979342),(933,15302262959),(934,1116998272918937664),(935,1117015865104982112),(936,1089988770453708864),(938,136905506963634),(939,1121530463808970936),(940,4501523518525920698394),(941,136905507012824),(942,136354475286558),(943,136355549806721),(945,136354475802753),(947,15302328503),(948,1044962120432017583),(949,1040432130981970062),(950,128656685785118),(952,15503745190),(953,16309330130),(958,16711983288),(965,1094477526070542490),(966,15839494205),(967,6973445756352803045408),(969,6530723898583773806624),(971,4722911482202070376473),(972,3357699267022003896351),(974,132506923581610),(976,1058448728581857422),(977,134156593750236),(978,36876591447815424003498039),(979,35667554695511681882382361),(981,4464548950739855573017),(983,1117027414004564156),(984,128656685785135),(991,16617195862012035563948715911994859530),(995,3210012709596625584153),(996,1094498968359362743),(998,4243165518152532975642),(999,436899747295928345),(1000,1099011915513651410),(1001,4464404833902378024992),(1002,1031447474198904988),(1004,409860003831472150),(1005,869298094457725081),(1006,4243233079294843084879),(1007,2914864804417272758289),(1010,1099011914909311159),(1011,4501415426636164587551),(1013,2914864804417272725521),(1017,8966176068551893532811),(1018,450656118203935247728965500960),(1019,8596714223584733315142),(1021,4058639521273291857951),(1023,941322697374924832),(1024,9187577559523492823249),(1026,1121530462130856089),(1028,4722875442960026763343),(1029,4501419935184131153951),(1030,70126220951341723301773506),(1031,1040455772629557383),(1033,1121530463808970968),(1034,136905507045596),(1036,72544035462848368971006014),(1037,15369765020),(1039,8929309628392195866825),(1040,1121528814205984976),(1041,101167352135815),(1043,1581243),(1044,1026926830597628081),(1045,1867947),(1049,1099011914909532372),(1051,3210026236888182112281),(1052,833228057832972320),(1054,2914864803867382726673),(1055,414381199000559645),(1056,7084126219145658695712),(1057,1523770),(1059,4501537040870077489214),(1062,6825871803763126566944),(1063,576523981604839483),(1064,4722884457306039967806),(1067,436899747295928349),(1068,1026942224498704541),(1069,1121523314298642585),(1070,1085494518957662409),(1071,1085473625686147217),(1072,132506990485680),(1075,133605831139541),(1076,127008761258150),(1078,73450951463264434129584322),(1079,846779546028187787),(1080,1094477526137757831),(1083,134156593627341),(1085,9187505488733838868674),(1086,517963990832963606),(1087,9187505488733100589209),(1088,1089974476467519658),(1091,972895730300797011),(1092,27505977261052074471448593),(1093,1094478076094898330),(1094,75264598451603160558043323),(1095,508960090381475872),(1096,1121530463137759433),(1097,6604483882421463040082),(1098,1044962121035997319),(1099,133055471313042),(1100,73449401725068866288173190),(1101,4243161012903637934105),(1102,8966185097194175643860),(1104,1540275),(1117,3357586662186302021646),(1119,36876296263881447094837295),(1120,8966135548799832473746),(1122,125357346119822),(1127,1099001468609331356),(1128,15369437304),(1129,125908511481958),(1131,1121528813870399654),(1133,1121529913046163639),(1134,1121528814205796553),(1135,23878572581377886361215001),(1137,53332354015257),(1141,15302353050),(1142,30),(1145,1572928),(1146,516151),(1147,1491007),(1148,133606032556246),(1149,1572927),(1150,824256600088977543),(1154,15302320278),(1155,1116976276981891161),(1156,136905507045564),(1158,2028466291749516073564784185065478),(1159,819735405792378943),(1163,96768768688143),(1164,516155),(1165,1121522216330772632),(1169,15772459214),(1170,16175112368),(1172,1099011914909589718),(1173,4501523517975896342554),(1174,15302254734),(1175,8929233055646141317142),(1176,8892389113699277291697),(1177,16174817455),(1178,1523775),(1179,968375087236792473),(1180,227),(1184,8854874055127276453918),(1185,1094478076094898346),(1186,125356675096726),(1187,1040432681274720431),(1190,544988887400448032),(1191,1917034),(1193,549472143847800858),(1194,85765866643483),(1195,128658296397871),(1196,3948017612972643278879),(1199,134156257861819),(1201,1835104),(1202,85768014356507),(1203,6862891406993494630427),(1205,1884262),(1209,549472143847866394),(1211,532543),(1213,16711983320),(1214,869298093920878737),(1215,414381198463688730),(1217,4722659249834733010976),(1218,1085496716705767594),(1219,770182610516664346),(1222,166076738584826674059946854600265190031378),(1223,4722915986902283173935),(1225,116010960470195),(1228,4501537039220809932859),(1229,3948017612972643278874),(1233,1085494517279621265),(1234,977343248056573984),(1237,1089999766509469807),(1247,932341341542989959),(1249,131948845293658),(1253,125908444364911),(1256,7084067686645966045206),(1259,1116946039942357079),(1262,16711614643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074841,get4 s2074841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc442c893910b9 0xebc17382ed09aa 0x1d8c25c8211042e 0x268a16ac38b0742) (w 0x16b422d434b8332 0x135418683f10897 0xebc17382ed08c6 0x84425c82d50782)) (q (w 0x8461d087630716 0x42d083eb0ed1 0x216413f83ad00a6 0x19b4338847f0e5a) (w 0x167a16ac3a10716 0x21743b483bb117e 0x2164155827f07d6 0x12dc2c985970e7e))) (q (q (w 0xe2c0bb843e89ab 0x1da42c845c5819a 0xf722c8c27f07d6 0xf341e78773069a) (w 0x13542c885c4869b 0x25042db851489ab 0xe2c1a6885909aa 0xe843b182d5096a)) (q (w 0x85c10882d50b62 0x1d8c0fa86f90716 0x24e446042118742 0x118c186834f014a) (w 0x7d413f834b0b42 0x1d8c25c81710002 0x2d21a6c3a1023e 0x112a042c085014a)))) (q (q (q (w 0xd341e08463061a 0xe2c25c83bd10b2 0xe84108816f0ec6 0x16841a58000814b) (w 0x11ac083869f0a86 0x1d3c317858f10b2 0x5bc08f869d0d4e 0x168428e434d8742)) (q (w 0xd2e1d080010696 0xd2c071810f0a11 0xd341de817110b2 0x46c08f816f014a) (w 0x2961d0838b0422 0x1b40b180410b71 0x66409080850076 0x1a5c28c80010056))) (q (q (w 0xb9c17682ef120e 0x1a6c0fa894d075a 0x752020c3a10d1a 0x104c430406d814a) (w 0x29617a804e810b 0xefc1658867073d 0x12043e8411b90da 0x12741c5886d093e)) (q (w 0x1a9c2c780a502c7 0x246424e83a10ec6 0x8644c140a580da 0x2941d0868c8423) (w 0x99e1328266814b 0xbd62c482ed0b31 0xe2c20987ff07e5 0x16621a5c3a904ce))))) (q (q (q (q (w 0x98416782ed04b2 0xa441c283870646 0xd2c1d683af056e 0xe2c19c849d12ca) (w 0x9861d4811b088a 0x91e2098199048d 0x150415a8001031a 0x25543d589990fbe)) (q (w 0x1a4c2c682190856 0x19ac34d862d0ace 0x7d448c838b04c2 0xea408d881b0ec6) (w 0x11ac44786b8856b 0xc8c44786c68647 0xad423f834b0647 0x1d8c1c5881b0236))) (q (q (w 0x127440542b58752 0xefc24f83028697 0xad41ce84e710da 0xd2a181c06d014a) (w 0x2464368808d110e 0x104c14a88ed069b 0x1c416784ee87e7 0xd8415b8031002e)) (q (w 0x1b4411a834b09e6 0xbc41d782f5019a 0xfdc0fa891907e6 0x5e24e83a90ec6) (w 0xc8c20982950699 0xe2c00b82d501c6 0xe6c13783a90ec6 0x29415a839d09ce)))) (q (q (q (w 0x21200bc30300da 0x146434b80318332 0xebc00082ef05da 0x19ac1d487630916) (w 0xe6c273826f002e 0xe2c05282b5073a 0x20fc2b4401780da 0x43c07184ba80e3)) (q (w 0x246428484ba81c7 0x127c0a042cf893a 0x21b41df85a10283 0xbc407182ce85eb) (w 0xc94000803105ea 0x9bc052833702e2 0x5bc1ce839b09ce 0x5c1d08763023e))) (q (q (w 0x5e0fa891900da 0xc626184c70c71 0x5e00b897b0451 0x1b60fa89190349) (w 0x61a052c57b0e59 0x12fc3ae867b12b2 0x15b418286ac81c7 0x1a6a0c3c6910ce2)) (q (w 0x38e26784bf01c6 0x6960fa86f90af9 0xb3e4b184bf09f9 0xbd6335834b0b11) (w 0x1a3434b8179108d 0xd3c1ed803a8607 0x174c18d81b300f6 0xe840cb84f5073e)))))) (q (q (q (q (q (w 0x12e404e83068077 0xc8e0ba873e860b 0x1d3c21f80e10e5a 0x38c0368305860a) (w 0xec2cf8001099e 0xe84222838b0672 0x116a01dc1f50862 0xec1e088c109f6)) (q (w 0xee1d0826703ea 0x13400080e30125 0x13d40cd84cb032e 0xe2c01d8329073e) (w 0xee21883a1002e 0xc6c036c4fb0365 0x13e4049c39f0652 0x206c0fa803b0236))) (q (q (w 0x1d2a01dc3a104ce 0x206c183804d032a 0x1cfc08180c4809b 0x1343a780e10e5a) (w 0x40c4a6404d8ebe 0x159c34b858d05da 0x316335869b0d1a 0x31402680010609)) (q (w 0x274130404d8ebe 0x24643af86dc818b 0x1c2c1d0811b05e2 0xe2c222804d0236) (w 0x16320cdc3a10672 0x1a342b386970362 0xe2c0cd81b18cd6 0x5c01d819b8742)))) (q (q (q (w 0x49c09181528077 0xe2c0cb824b01f6 0x5c01d82250742 0x54e24f84588247) (w 0xd3c1f08023029d 0xd3a011c3eb04fe 0x116c24f807b052a 0x8c1e084551182)) (q (w 0xbd2011c77310b2 0x48c011830d0706 0x7d437c803b0716 0xe8400b838b01c6) (w 0x141402040238862 0x1a342c68859097e 0x8c348866b0d36 0xec11283a10716))) (q (q (w 0x25f40824023802e 0x1d7c0da804181f6 0x11243af857880f7 0x48c052843e8247) (w 0x294181866a814b 0x24641c586f90046 0xaca011c3a103ea 0xaca052c4131272)) (q (w 0xe740fa89390282 0x8e01d80230283 0x13d41cf85ad0635 0xee1d0881b032e) (w 0x167c26780e303ed 0x10c41d0838b0076 0x12744b289728077 0x6ce25f81f6829f))))) (q (q (q (q (w 0x2920fbc69b0d1a 0x206c01d811b09f2 0x6d201dc3a104ce 0x1d7c25c809d813a) (w 0x2512130c38b0742 0x1a3213fc0a903ca 0xe2c13f8261013a 0x2761d0875f1036)) (q (w 0x146c45d802708a1 0x3f41a687df0512 0x19b42b4858f0a86 0x9fc06289651232) (w 0x1d7c133881b0716 0x8c01d809d0236 0xec0d883a1002e 0x8c1d080170716))) (q (q (w 0xee02184b8804f 0x167c1d0823d0716 0x38c00b80231266 0x5c21883a10716) (w 0x3161ce80a4813b 0x167c062809d03ed 0x8c1d080171266 0x1ec25a409d804e)) (q (w 0xe2c020812305aa 0xe843af80230fb6 0x27400b8027044a 0x48c01d859e8247) (w 0x8c00b823d0716 0xee1d0809d0ebe 0x146a091c12712f9 0x2464336858f1112)))) (q (q (q (w 0x89409187db0082 0xe2c02081230666 0x49e3af82250fb6 0x163c0b186e112d5) (w 0x167c02186a70d46 0x246424e803b024e 0x5c0118027047a 0xee1d0809d0ebe)) (q (w 0x1a3434b89071011 0x2743af803b0cd6 0x8c01382250fb6 0x8e00b838b0742) (w 0x8c22f89390639 0x1caa00bc1f5002e 0x3a4314402386ce 0x99c08d84f8804f))) (q (q (w 0x18a43e7853c8077 0x3a627384d2813b 0xc341f385e312e5 0x1c434f80c30432) (w 0x1a9c31785690d46 0xa5c0dd4071893a 0x1cb4404819e82c7 0xec15a8070833f)) (q (w 0xd441c582170236 0xcb41cf83490ee6 0x75400b83b302de 0xa7414b830e80e3) (w 0x1d8c48c86a70972 0xd441c5852f093a 0xdbc42c83b30ec6 0xd243b98071073a))))))) (q (q (q (q (q (q (w 0xecc3b184e5002e 0x1c600b83510716 0xe2c0c380230b5d 0xe642af4187802e) (w 0xe7401d4187830e 0x46c02741b189a6 0x1d7c353849d1232 0x1a740d886a30842)) (q (w 0x5c0c383a10cda 0x13c0b18858809f 0x1a9c0d8875f0d46 0x24640c383a10d3a) (w 0xa3a027c49d002e 0xdfc0388001032e 0xcb41cf82c704ce 0x58e02783a9002e))) (q (q (w 0x9ac0b1827f0099 0xce4133839f06fe 0x5c19684450716 0x13602783a900e2) (w 0xeb407d885f0209 0xea411283510716 0xea400b838b01c6 0x1c4218804d009e)) (q (w 0x89439d839d06de 0x38e00b804d00e2 0x24640cf85770a49 0x4161d4875f093a) (w 0x414021807b0b3d 0x1cec1b780e30ebe 0xe2c026839d044a 0x1c411e801706a2)))) (q (q (q (w 0x66a026c04f0752 0xdfc135803b04fe 0x5c1968267073e 0x13402783a900e2) (w 0x10c093859e80f7 0xe74074875f0282 0x13c1d4804d00f6 0x136038823d002e)) (q (w 0xe2c1d681030b19 0x1a6c34684bf06a2 0x13434880230ace 0x238c2d2404f802e) (w 0x150434d868d097e 0xe2c027839d06de 0x13400b86910046 0x1361b485ae8047))) (q (q (w 0xf0422a830d0349 0xb1c22f838b1042 0xda4196839f0596 0x4b2027c0170046) (w 0xeb41d5802705da 0xdc41a8804f0062 0xe2c00b8023009a 0xc60f083ac804f)) (q (w 0xeb41d582ed03d5 0x149c33b40318062 0x9c09c80310986 0xdc41a8838b009a) (w 0xeb2013c0170046 0xd442b381130e52 0x15041b4868d0716 0xc600b802306e2))))) (q (q (q (q (w 0x1ab2013c02703a9 0x1a4433887730632 0xe2c37c802710b2 0x5c011836d03ea) (w 0x102c4b28986804f 0xc4026c213093a 0x233c1cf82cb0582 0xda4013845f065a)) (q (w 0x632018c0170046 0x159c08980310272 0x134335868d0a82 0xe7c46782cb0582) (w 0x117c1b4832d0716 0x9c00b802306e2 0x8943e78632804f 0x216434e85470e76))) (q (q (w 0xda41b8836d004e 0xe2c00b83510046 0x101c0bb865a802f 0x11542c380cd093e) (w 0x97412d86490c82 0x5e1c5801704be 0x115c29681110aa5 0x21bc44c402389b6)) (q (w 0x19b4029809c804f 0x187423685ec8063 0x13e3118611009b 0x222c01e80d1026d) (w 0x4dc10540539286 0x21bc013871101a2 0x60c1098038804f 0x223c30f4039847e)))) (q (q (q (w 0x1ee3ef850c80e3 0x13e3938231009d 0x186a04ec1750b01 0x1c12071c61d0946) (w 0x3a630a855b0232 0x464074881300e1 0x182c30a838b0ab6 0x2242074c45f0e4e)) (q (w 0x3a41ce885910f6 0x1c9c027845f01c6 0x184430986190462 0x13e00b83a10bda) (w 0x1874309809d0ab5 0x12fc026409d8c22 0x14a429a404d8c46 0x1854392804c81d3))) (q (q (w 0x5c30886130742 0x27600b809c809b 0x1c9443d889101c5 0x130c04e839d10b2) (w 0x13422f81390c3e 0x18443098619009e 0x5c1d086150bda 0xe2c01d8070809b)) (q (w 0x156c08c86110c32 0x1b2027c0170c2a 0xe7c194831b065a 0xe84133811b009e) (w 0x13e00b860b009a 0x188c25f87930109 0x43c038806d8c2a 0x76402788590b02)))))) (q (q (q (q (q (w 0x18641c5860b0462 0x188c2f6804d0c22 0x13e00b83a10c2a 0x24a042c1170525) (w 0x99c30c803b0362 0x5c1d0804d0236 0x156c2c0810300e2 0xe8430a86110716)) (q (w 0x4344a6403b802e 0x48c00080e88127 0x187c17680930a1a 0xec11280c50b02) (w 0x18441c58623009e 0x13400b83a10c2a 0x18da01dc04d0262 0x2644c6404d8b7e))) (q (q (w 0x3cc15b829106b2 0x1624060894d075a 0x19bc335867b0ac6 0x111419c866d0676) (w 0xe840b7838b0ec6 0x24e371894e809f 0x1d3c21f832301c1 0x13c1d087630126)) (q (w 0x1d8c371404f83aa 0x15640ba857e8127 0x17d430185f90bf6 0x13e26e83a1009e) (w 0x113c2a981150a05 0xe601c82428133 0x13e02781bd0075 0x6e353801b0d45)))) (q (q (q (w 0x88c39d8007004d 0x148c2df8518804f 0x1ec40c181891346 0x59204ec5330486) (w 0x12c40bc843f0556 0x2763d8885d013a 0x6e04e81b50035 0x6c30487f50bf5)) (q (w 0x9c2cf80010062 0x13a00dc7630446 0x152a04ec03b004e 0x24a062c59711be) (w 0x237c2a040938e16 0x31606280930b1a 0x3142fc80930c05 0x2742cf80010062))) (q (q (w 0x21641cc838b0036 0x13c01d82230e76 0x62c266858e8037 0xe6400d80270002) (w 0x82a00dc04f0076 0x6a013c15b0b5a 0x13c01d822302ba 0x1d8c278804c8037)) (q (w 0x5c446f40318e9a 0x9c2cf80010a6e 0x17bc31785830062 0x1cec00d862d0c52) (w 0xec02782230732 0x209c01d401b89ba 0xe841e5401b8036 0x106a018c03b004f))))) (q (q (q (q (w 0x1cec43d848907de 0xe74098845f0446 0x2234111873b10b2 0xc41ce839b0732) (w 0x210a00dc03b0036 0xf44a14031802e 0x9c018403b9116 0xec3878160807b)) (q (w 0xf411180531286 0xee00d8031035a 0xc4412380850b3d 0x1434038855b0b02) (w 0x156c08d80c10fbe 0x1844309803b0716 0x18542c0810f0622 0xf600b860b0742))) (q (q (w 0x2a449b8453069d 0xacc0e981e30a6a 0x104c03681b1052a 0x43c31186190036) (w 0x5c1d086150b02 0xf41ce885900e2 0x18541888581021e 0x1864308860b0742)) (q (w 0xf601d80170716 0x139c02980ab1209 0xf4013839d0446 0x12f2013c01b0076) (w 0x12fc13f853502a2 0xe2c1d086150b02 0x6c01386230c32 0x209c013403b802e)))) (q (q (q (w 0x24e446d40278076 0x6e00d80270062 0x196a013c4bf08d9 0x19344878027080e) (w 0x127c22f86670742 0x183c3e484550be6 0x4c12d86490c82 0x97c004825d001e)) (q (w 0xaf200bc0170036 0x1064137801b84be 0x9e2e0881508be 0xc62fb83fb0afd) (w 0x9a01dc377004d 0x1fa013c45f0e42 0xec013403d92f6 0x9c1368228804f))) (q (q (w 0xc5401e40278162 0xe541cb8833079a 0x1caa01dc45f0036 0xda44bd848907de) (w 0x6e22f801b0076 0x9a01dc1c30afd 0x2ea00dc0b10036 0x840be403d84b2)) (q (w 0x1f644b3402182f6 0xd7c274404d81e6 0xc04197404f86b6 0x1b6195832080a7) (w 0x204a038c08f09a1 0xb9c169408588ca 0x2760a486e68127 0x4d2055c05f0301)))))))) (q (q (q (q (q (q (q (w 0x73c0e681490356 0x3160a583e28177 0x18ea021c0430c5d 0xe5c25540e18eb2) (w 0x23ca071c3a30566 0x20f428740e982e6 0x23cc26280e48207 0x494094802c820b)) (q (w 0x21a41dc83ef0516 0xc5409a81f104de 0x44003800d08ca 0x10640a1893909fa) (w 0x13041d183a1020a 0x12a425585c111e6 0x1d2a016c0e90732 0xff4244859f0872))) (q (q (w 0x39c4a783150556 0x13f420883a30286 0x21dc252884303aa 0x130408285c10f46) (w 0x1d9a088c0e911e6 0x93421e85a3090a 0x75410f814303e2 0xe642e0802708ca)) (q (w 0x44427e84a108ba 0xb411185b5020a 0xe6447984c10742 0x130427e402781d2) (w 0xaac257892a805b 0x4461e48226820b 0x25ec08841138b82 0x9c01681130766)))) (q (q (q (w 0x155a088c0e911e6 0x1904071809b0fba 0x2400780130c8a 0x10f439583c307ca) (w 0x12ac1da88dd1042 0x1cec22283a30742 0x253c06081048137 0x26c47684130192)) (q (w 0x16d200dc02d0036 0x6c0ea402d8742 0x3a4088802d0436 0x1314072802711e6) (w 0x226c2cc401b91e6 0xb61f482ba804f 0x7c204dc7190b3d 0x2032071c82107a6))) (q (q (w 0x18ba074c3e90576 0x38a082c171020e 0x362071c813010a 0x34003841904f6) (w 0x9dc41089390022 0xfa415d83d301ce 0x12ea042c813010a 0x2c4249847112ee)) (q (w 0x1e741ae85570eaa 0x16b441588f312d6 0x24e4008800d000e 0x12ea06cc3f10036) (w 0x21406c41118036 0x6c3c788f2810b 0xcc417f82fd023e 0x1194246880103a6))))) (q (q (q (q (w 0x23ec17d897b04ee 0x81c026861281b3 0x2140a180d8809b 0x36600d8840810b) (w 0x2272042c08501cd 0xe841d1886d072a 0x88c1054113877e 0x45e47d8110822b)) (q (w 0x1e7208dc00106f9 0x7643e9412382b6 0x4a626b862c824f 0xd941a2812f0b19) (w 0x159c279855a825b 0x134c04241318aa6 0x95c1fc8658826b 0x12540ea413784a6))) (q (q (w 0x28a0a1c0b10283 0x7244ee40a3814e 0x5760a184ba82a3 0x5c42a181050b1d) (w 0x58623980b0820b 0x18aa01bc2c5006d 0x6c0ae416393a2 0x59615f82c882bb)) (q (w 0x1b644b806d0919 0x2b20b7c3bd0d39 0x246a056c001074a 0x22820b8c77d03d2) (w 0x56c20441738442 0x79c468876682eb 0xf444af417788fa 0x5ee3b3817987a6)))) (q (q (q (w 0x1d2c41582450415 0x13f40d9859e82fb 0x5e40be818192c6 0x5ce0b9817702f6) (w 0xeb20bcc3a5002d 0x5e41ab8041097e 0xe2c3d7876703ca 0x10639d84a70956)) (q (w 0x89440d88290e95 0x1bec29840418082 0x6540f280e5017a 0xf443a58767032e) (w 0x258c0bb84fd0082 0x1a3444d86a48083 0x5ee2a1867f0b1e 0x5de02081770301))) (q (q (w 0x197a0bec63300fd 0xc542484181805a 0x1061d18040830f 0x23dc47d821b02e5) (w 0x8cc020861082e7 0x246447d88f702e6 0x5ce10d81768083 0x20aa0a8c151039d)) (q (w 0x62e0d6878b0e8a 0x20aa0a8c1510395 0x12640ea418d87a2 0x3fc287419b929e) (w 0x26604c855d0b06 0x21207fc1770035 0x5e449440858272 0x67e117883682f3)))))) (q (q (q (q (q (w 0x10a0d2c42f0ff5 0xf3447c404381fe 0xb601680e281ff 0x2b2071c22d0e25) (w 0x4e409a40ad8746 0x4ce48c8132826b 0x4b2084c1090389 0x131c193412d8672)) (q (w 0x6c611682ea8357 0x902012c0170049 0x38a0d9c23d0036 0x11cc09640e38846) (w 0x196424d860c825b 0x6ee0c18202836b 0x6f62b884990acd 0xf4435880170949))) (q (q (w 0x12c476401787a6 0x248c00641c5817a 0x3fc03f41c18382 0x5dc0e7c3a10397) (w 0x7964aa820483c3 0x2c20f3c1e10285 0x3340f082ab1256 0x23b442181d5129e)) (q (w 0xe842da81e70382 0x209c0bb8173059a 0x5de1d8892e82e7 0xb0a0f0c3a50381) (w 0x8a0f3c4351056 0x3ba0f5c0fb01d6 0xce06d80d70066 0x162433580cd0c21)))) (q (q (q (w 0x36e06685cc81af 0x7aa077c36b0079 0x18207dc0fb0066 0x36a030c0050016) (w 0x39c42188c1061a 0x253c00881d511da 0xe9422280170df2 0x5cc0f9876681b7)) (q (w 0x7ac05181d083d7 0xce40ff85ad001a 0x36c1d28445002e 0xe94222801702da) (w 0x4541e440a383c2 0x5c05185ad1056 0x12ea00bc3a5088a 0x5a051c01b126a))) (q (q (w 0xcc07540179272 0x101c0c6840e8067 0x3ae16d893081b7 0x456348849d0c31) (w 0x340038011062d 0x14b40f1859c82db 0x154c10c814e831b 0x161c2c9872a829f)) (q (w 0x7864b287cc83a3 0xbc20f1c41f0d51 0x29417b41f18746 0x2960f883a3072e) (w 0x3dc0468905025d 0x1a441d0858d025f 0x19ac2c688fb0096 0x7c61cc81290746))))) (q (q (q (q (w 0x6c12181d300e5 0x7de094862d11f6 0x23ec1d08691025d 0x4a61cc81290b1a) (w 0x11c035818303ed 0x7c428c802b0252 0xe6434886490e56 0xecc1db83b5072a)) (q (w 0x4a6146890c80d7 0x4c439580550696 0x15542b685630ab6 0xe641c583a30ad6) (w 0x13ca097c3a10b6a 0x154094c83f0252 0x16a4314860b0e56 0x4bc08086330c62))) (q (q (w 0xe641c583a3009a 0x4be1d085b511f6 0x166c0a9c1530815 0x53c18983630346) (w 0x16042c1883f0186 0x22c046812f0aa6 0x3c0058035063e 0x11c0348045006e)) (q (w 0xe541cc838b0746 0xecc1db83b5072e 0x2e1d085b500d6 0xa9c2cd815502a5) (w 0xc4c1b189530346 0x8640a78387061a 0x160c078883f0186 0xd61c585530b02)))) (q (q (q (w 0xaa414687bf01f1 0x1cac1a58965055a 0x15842b1855b0262 0xe8c2b585550ada) (w 0xe842da83990716 0x27c094872a806f 0x18c42d486290c16 0x40407c86270c66)) (q (w 0xd401e803703ca 0xe841d185b50016 0x1ac47d83990716 0x20cc24f82b28017) (w 0x11dc022c3d50776 0x9431a808307ca 0xe641d18113014a 0xedc1da8397072a))) (q (q (w 0x1cac1d0862b0766 0x382034c6270c66 0xdcc31b80690286 0x157431586290182) (w 0xe641c583a10746 0x207c2b9406980d6 0x15842b1872b0842 0xe8c4e583b50732)) (q (w 0xb4433c40838742 0xe141c388bb0626 0x15c204fc0c10202 0x27c2b18083084e) (w 0xe8c0a181610976 0x1562041c3990716 0x11ec10781df10b6 0x6f439584270976))))))) (q (q (q (q (q (q (w 0xe8c2b085630ae2 0x23ec00d83990742 0x234008808a813f 0x30e060810101e6) (w 0x15bc1f282750089 0x44c0528025041e 0x15842b1809f0e56 0xe8c04180ff0186)) (q (w 0xe5c1ca83990742 0x6c1d983b7076a 0x2c034806b11f6 0x1a0c0618564804b) (w 0xe641d08069004a 0x23ec1d983b7072a 0x2e476800b00d6 0x68200ec0790039))) (q (q (w 0x216c285402587e2 0x11dc23d82af0a42 0x24b42cf40458a2e 0x23ec1d188bb06d6) (w 0x941cc809900d6 0xda034c3b50016 0x9403588fb0792 0x2c280804b076a)) (q (w 0x1a41cc83a30ac6 0x1d4106403791da 0xea025c0b500ee 0x23400e81a30392) (w 0x1cf40e988fb0096 0x1cc0e9878f00e6 0x160c04c88fb0036 0xe841d1858b006a)))) (q (q (q (w 0x1ac1d983b7072a 0x5fa00ec3990016 0x3ba01dc73b03fe 0xe6404c88fb0746) (w 0x167c113803a8097 0xdc00583990096 0x147c1e4403b803a 0x74c04c801b0476)) (q (w 0x12e1cc88f30b3e 0xe842b6809f0ac9 0x71407340698732 0x23ec1d180691176) (w 0x1cc02587a10132 0xe641ca83b70766 0x2c01b801d0076 0x1fac073401d80d6))) (q (q (w 0x23447d88ed017a 0x26400e80610116 0xe541cc83a30016 0x292005c3b3076e) (w 0xcfc2cf84bb0ed2 0xf4026838506d6 0xe842da838b0746 0x761cc8965093a)) (q (w 0x156a01bc97b03dd 0x7ba01dc0c112ca 0x10cc39582a30eb6 0x188201bc3b3006e) (w 0x20c31d403d8eb2 0x6c1c5883f0626 0x7842ba404b91f6 0xdc0a1803d0096))))) (q (q (q (q (w 0xe2c1d180350076 0x1ac1d085b50732 0x18cc39540378016 0x1584395403d8c4e) (w 0x844025c3990ada 0x1864307872a809b 0x184080804c80c3 0x6c0e8803d0096)) (q (w 0x23ec00d801c809b 0xe842da8099006a 0x184200ec3a30732 0xd401d801d00f6) (w 0xa8c015829b0132 0xe8c0e98037009a 0x2c03588fb0732 0x1ea00ec3a10b6a))) (q (q (w 0x160403080c10056 0xe641d1855b0c22 0xde005806b11f6 0x8d44bf82d10975) (w 0xe2c1d087df008a 0x259424e88fb0036 0x2c015839900d6 0xe641d180350436)) (q (w 0xdc1d085b500d6 0x10d44cd865a806b 0x116320825f12ca 0x10843a1885109ed) (w 0x1904022840d07ea 0x1cac004800f0026 0xe541c583a3079e 0x1161cc83b3072e)))) (q (q (q (w 0xfe331803f0865 0xfc39580ff0d61 0x12741d085b510a2 0xfe0e8839912ca) (w 0x2944e582bb0e55 0x12c10c8045007e 0x23ec00d83a3006a 0x741d085b500d6)) (q (w 0xac081401d806e 0x15743148583007a 0xe8c01b8965003a 0x2c03588fb0732) (w 0xf4080804a803b 0xe6404c802b03a2 0x272c42880b08057 0xe841d180ff0d06))) (q (q (w 0x4c06a88ea806b 0xe6401a872b001e 0xac00e88fb0036 0xf22007c06b0016) (w 0xac00e800f04d2 0x184a005c3990016 0x3e41389550076 0x704073852b03a9)) (q (w 0x2c007838b0746 0x1f62005c8ed0732 0x14c4064884301fa 0xc447681d5104e) (w 0x2c1cc83a102e6 0x3cc06080c8801f 0x2c007802311f6 0xa34037401d8732)))))) (q (q (q (q (q (w 0x14fc39580c10122 0x1a042d986690d12 0xe8c32286830aca 0xe64005838b0742) (w 0x207c2a64023803a 0x1b8c25d854b0842 0x151c29d853d0e56 0x740118161012a)) (q (w 0x6c00583b50746 0x23b40a1800f11f6 0x2e1d081cb03aa 0x24d41d087c70b69) (w 0x394209894e801f 0x2c25584270842 0x28a00ec3a301ce 0x74011c1610286))) (q (q (w 0x16d200ec3a10b6a 0xf0c0f340238046 0x72015c5c105ee 0x13b200ec1cf044e) (w 0x7544a7828702d2 0x4400385a31086 0x7fc49c81c1001a 0x2c2e083a30162)) (q (w 0x740b983a10b6a 0x3340ea401d839e 0xd60b985a28063 0x16d4018819f11e6) (w 0xc647685310742 0x153a01bc1730221 0x11ec3d3403b850a 0x104c3c68238807b)))) (q (q (q (w 0xf431d89ab0d8a 0x6c00583a30842 0x35c083800e807b 0x57401d803d0c52) (w 0x11ec04b81cf03b6 0x24d401883a10b6a 0x6fc3cb400f8746 0x14b42ce87410eda)) (q (w 0xe8c00d815d001e 0xc423d89350016 0x3e0e783a10b6a 0x3c112812b034d) (w 0x3e01881b9003a 0x121c0e085070771 0x92c12484ab0952 0x2c1d182250256))) (q (q (w 0xf60dc81ec8077 0x161c3ec808901f5 0x105c13780130c92 0x16d401880970b82) (w 0x119400e803b0742 0x4e00584ab001e 0xbda01fc47b02b9 0xf1401f844901d2)) (q (w 0xe842da83a30026 0xec0e78031126a 0xfa009c01d001e 0x61c1f783ed05e2) (w 0xf4009826304ca 0x16d400585c10746 0x73c01889350742 0x4e007801d0076))))) (q (q (q (q (w 0x108431c82390a99 0x6c1d1821b0e82 0x60418a802c808b 0x114218802b00a6) (w 0x4c10984a1007e 0x16d400585c10746 0x73c01889350742 0x4e00e800f0076)) (q (w 0x84c02287570055 0x2c00984a9007a 0x73c00e800f0076 0xec0ae83a30062) (w 0xc423d81cf001e 0x7449a83a10b6a 0x21c019400f9086 0x12a403f801108ce))) (q (q (w 0x17041d082250076 0x7400781250016 0x3e1d081cf0046 0x39c0e08427129d) (w 0x3e1d1800f0027 0x16b4415821f0415 0x2c0fa85c10792 0x5842da400b801e)) (q (w 0x7ec00b86fc801f 0x51c21683d6803b 0xae00b81428047 0x2aa016c17d0ea1) (w 0xe8c021859f0292 0x5cc2d581730c66 0xce0b981048063 0x59a01dc05f0139)))) (q (q (q (w 0xf60018265053e 0x206201fc3530681 0x10e0b9801b0082 0x146a022c173023d) (w 0x146428184ff0212 0x5c4003404b8a2e 0xda029c3a3009b 0x7aa01bc6ff0336)) (q (w 0xe8c0008895079e 0x9f404681b080c3 0x62411d818d0092 0x18437e89570096) (w 0xb34020859f0002 0x1401881730036 0x14c1d180450006 0xb9c01285ac8093))) (q (q (w 0x208c0b9801b02ee 0x2134046835710e2 0x960c181730036 0x5cc01281f30175) (w 0x5240bf80090006 0x2414104873a804b 0x26fc01280a711fa 0x14c024805f0292)) (q (w 0x1401882cd0082 0x961d180450006 0x5da017c3cf005d 0xb94173802f011a) (w 0x1140b9801b080a 0x41ab880f112a 0xa0c37a83a30076 0xc2a024c025029a))))))))) (q (q (q (q (q (q (q (q (w 0xa7c0b2840b086e 0x1102025c3a305ba 0x1b12029c173033a 0x108c2a68687004e) (w 0x6c02980ed0976 0x50c020859f02e6 0x1004033800106ae 0x7c024804b05ca)) (q (w 0x1141ab817b005e 0xe8c01d8001059a 0x53414186f5112a 0xf6200fc80f004a) (w 0x225400f815107d2 0xc40b9801b029a 0x1040228003000a 0xe8c012803b059a))) (q (q (w 0x402681f2800b 0x9401d887102e6 0x226c2a4401f8746 0x1a4c34286bb0b2a) (w 0x5cc00d8143131e 0x13400f86fd06ae 0xec2cf8001000a 0xb3402083a3004a)) (q (w 0xe8c00081f2800b 0x167200fc17310e2 0xb3402140258212 0x9e00f81430dfa) (w 0x5aa017c3a30065 0xeb413982b9071a 0xd5c2a183650762 0x14e42a7802f0746)))) (q (q (q (w 0x150429f85450a92 0x18c0b9801b059a 0x1652017c431000a 0xb340208701131e) (w 0x263c35d40318626 0xc616680410062 0xce0a1898f0d25 0xcc018898f0d09)) (q (w 0x5cc00d82cd0082 0xc601781430dfa 0x1a2c34d80250d4d 0x9c01783a30062) (w 0x1042cf81730036 0x400f86fd059a 0xfd200fc0610746 0x1bf401b4025807a))) (q (q (w 0x1643a48025112a 0x1402d801f0292 0x123200fc2cd0082 0x2e405b8121066a) (w 0xdec1ba811a804b 0x14014802506f2 0x73400480030176 0xe00f81e9014e)) (q (w 0x25ec2c983511135 0x1a442a387e50162 0x1c1e683d30d06 0x5b2001c003003e) (w 0x50c00b8003022a 0x50c3f281148007 0x62a002c3cd07a6 0x6b43e486510102))))) (q (q (q (q (w 0x1d1406883c88013 0x2b200fc18b035a 0x1fcc069890502b2 0x66c004801f0276) (w 0xc0d680170e8a 0x1d14008401f8286 0x5140714025835e 0xc5c0128142804f)) (q (w 0x32001c01f0006 0xe00f8003022a 0x7e0ff893911ad 0x2c423d80170b69) (w 0x5c058402588ea 0xa61668084802f 0x82017c071009d 0x5cc47940318872))) (q (q (w 0xe341c787368067 0xee43e869a806f 0x6e00d8139059d 0x6a01ec3d30b59) (w 0x130c4b1401b8016 0x6e005801b01ca 0x80447640438976 0x1261c488ec808b)) (q (w 0x90a025c4450789 0x6c241404d8036 0x16600d83ae80a7 0x8fa02dc4610161) (w 0x11141e1405f8036 0x18e40a80b080c3 0x2c2033c88d0161 0x6c42740699066)))) (q (q (q (w 0x1be3f280b080d7 0x4ca038c9090161 0x6c06f40738036 0x1de222888080eb) (w 0xa8203cc44501b9 0x6c01c407b888a 0x1fe03f80b08073 0x2c2040c75b0161)) (q (w 0x1114036408382f2 0x21e222839280db 0x3a044c7450161 0x6c36b400f888a) (w 0x2600480b08037 0xac420681e304dd 0x22e37f82f101b6 0x23ca04bc4710085))) (q (q (w 0x50402140998456 0x27e4eb868c813b 0x1a52051c4290b3d 0xbcc0c840a59386) (w 0x24d441388fa814f 0x2b621580428157 0x562dd810d0029 0x17fa058c41d0085)) (q (w 0x1c6435440b591ea 0x2e62128042816f 0x10b435681750b3d 0x2ee1e883cd084a) (w 0xf340a0802b00d1 0x1ad205ec26d07a6 0x25ac03381470a26 0x17fc2d381a30b3e)))))) (q (q (q (q (q (w 0x454002808902ea 0x9b413583cd0282 0x1600588f307a2 0xd441c588570ad9) (w 0x1c40408063043e 0x1a7447983d1079e 0x1ab424d80870016 0x4640934063800a)) (q (w 0x23ec109821f0ada 0x17fc356849b0d3a 0x1be403788f30d6a 0x141e9808700c6) (w 0x1639d800b079a 0x167c21684710086 0x1408b406391f6 0x19c407583dc80cf))) (q (q (w 0x10f449286a90d5a 0xf3405d80a3085e 0x1c62cf83d1079e 0x20604489930701) (w 0x7a42a3811d00e9 0x11a42ff86b511a2 0x24940c1806708ea 0x2c34e88f30b3e)) (q (w 0x11c4469868280cf 0x664184804308e6 0x9a4033843d124a 0x23ec1e883cf04d6) (w 0x1cea033c0050016 0x1292033c0670426 0xf4c1e680670106 0x88c3ea406787a2)))) (q (q (q (w 0x2ec05b807080eb 0x1ab2038c3cf079a 0x20e1e681f90146 0xc24044c2dd01b5) (w 0x1c644b584250d5a 0xf3403880830332 0x10f4005826b04d2 0x19c49283d1079e)) (q (w 0x10f41e6808880e3 0x164a044c3d1079e 0x16d40a281c70142 0x109435488d307be) (w 0x66418480890d5a 0xf3430c80830352 0x2c47d826b04d2 0xf441e7843d096e))) (q (q (w 0x1c42ff8067124a 0xf4c03a84a680cf 0x2c1e8826d04d6 0x1d4033808080eb) (w 0x108c04d406780e2 0x9b413483cd0116 0x19c3578653079e 0x9e01383de80e3)) (q (w 0xf4c1e6801700d1 0x23ec06c406984da 0x8dc053805880eb 0x84c10a84ad0716) (w 0xf4c0d5807506b2 0x193c2de83d1078e 0x14005869d11f6 0x1ad423a80670d5e))))) (q (q (q (q (w 0x1d60dc88f3017e 0x100a040c00b02dd 0x1d4041c97b06e2 0x1ac4b540758372) (w 0x1d42ff80710e32 0xf3c1e686830102 0x23b2035c0690c32 0x17041c5816f00e6)) (q (w 0x2c34e869100d6 0x9c354406b8c32 0x23cc1e783cd00c6 0x167c0ab80670d5e) (w 0xf34035815f0d5a 0x9e034861907a2 0x11d423880b70bfd 0x123a031c3cf079a))) (q (q (w 0x23cc1e783d31072 0x2044d280670d5e 0x1a0c35482810ce2 0x11a423984710d6a) (w 0xf3c1e983cd00de 0x1abc013800b0d3a 0x20c35a406980ce 0x17fc23d846f0d06)) (q (w 0x1a62cf806900d7 0x1a4031806f00d5 0x18e01383d3079a 0xf340ba80b10d59) (w 0x1abc00288fb07a2 0x9e031802700ce 0x1abc013801b0b3d 0x1447d806300ce)))) (q (q (q (w 0x1cec0fe85c0800b 0x141d4826d04d6 0x5cc05a80428037 0xe8c34e4027817a) (w 0xa9435a40638036 0x17fc23d846f0d06 0x6c34e800502e6 0x6c1d0869c80cf)) (q (w 0x19c01380048037 0x16031801b1396 0x13aa00dc473068d 0x143a54015802a) (w 0x18e002826e804f 0x42033c0051055 0x140064011800a 0x1e0028006801b))) (q (q (w 0x16b2034c00510fd 0x14059406b800a 0x1c600283c880df 0x24b2039c0051189) (w 0x1403f4075800a 0x206002813480ff 0x191a002c005003d 0x28c45f401f8932)) (q (w 0x6d412b82530b3e 0x33a041c60d07ee 0x9601285850142 0x9601283a50c85) (w 0xffc0aa891705b1 0x9431f84270113 0x209c0da8083032e 0xfdc12b825304a2))))))) (q (q (q (q (q (q (w 0x9440da80888107 0x109c1fb825704a6 0x94c12880888117 0x1992044c42704ae) (w 0x19420882371042 0xb64169813705ce 0x18941fb825304a2 0x190a032c4270106)) (q (w 0x20e23a847b002e 0x60c0cc80650a21 0x1612032c01f0112 0x167c1298251034a) (w 0x1612032c63f00ca 0x190c044c2df0142 0x192051c3a50137 0x104c0374025804a))) (q (q (w 0x176a012c0250cb2 0x5043d24065834a 0x1f9a037c25504ae 0x692053c25504a6) (w 0x2c631f825304a2 0xfe12a8251007d 0x222053c49d014d 0x190c012865508f2)) (q (w 0x29e05385848113 0x1ba044c0170111 0x42c01c40b388f2 0x66431285110b0a) (w 0x5d40188443032e 0xe6030824f02b6 0x6e401c806f0c19 0x224012865508f2)))) (q (q (q (w 0x5d421d80208073 0x6e4059860d02b6 0x9404480610caa 0x8c2ed40398072) (w 0x95c128803900df 0xe6012865508f2 0x11e412b82510045 0x82011c0250caa)) (q (w 0x860ad80250372 0x93c059c0690921 0x123205ac15b130a 0x5d4031806100b6) (w 0x2d40ad803107de 0x75c332853900d2 0x840cb862503b2 0x8c2ed815b130a))) (q (q (w 0x74c01281b9049e 0x2cc29c40218072 0x18940ec81d70cca 0x110c21e8197082a) (w 0x8e01c81d3049e 0x11e412b82510fed 0xc601286550856 0x94401880930045)) (q (w 0x9432a842b04a6 0xc636785da8047 0x8431f842b0046 0x195423c825704a2) (w 0x24cc3124021804a 0x20401c866503b2 0x1e643214023849e 0x1894288810b0c8e))))) (q (q (q (q (w 0x65c0cc8585074a 0x8c17c84150882 0x8e010860d0c7e 0x8c05684970111) (w 0x1834012865508f2 0x95c128806f0042 0x23d4012865508f2 0x65c413808a8043)) (q (w 0x2e2011c0210cb2 0x11e40118099003e 0x8432c80250caa 0x10c010819a803f) (w 0x8432c842508f2 0x7c02080250caa 0x8432c84250062 0x944012865508f2))) (q (q (w 0x64c325401f84ae 0x197412982510742 0x26c051863f003e 0x95412b844c803f) (w 0x7e041801e8043 0x14e2011c939081d 0x17c41a88355100a 0x24e40044025803e)) (q (w 0x2600f85f1002e 0x191c00480a70c19 0x1cd2010c0210013 0x199429c8025007a) (w 0xb7c03d803f012a 0x192c1d286470c86 0x18fc00484710b0a 0x7c2f886550856)))) (q (q (q (w 0x1f64091860c804b 0x176c012808d0c8e 0x1094216865d0cb2 0x18942c2810f083e) (w 0x192c00f85f102e6 0x9600480610caa 0x7c2f88173022d 0x19540048471004a)) (q (w 0x190a012c0090282 0x95412883a50036 0x94400d40318012 0xc200dc00904aa) (w 0x1cd43324031811a 0x2540d18539007e 0x190c239801b0042 0x192c0048031074a))) (q (q (w 0x6e00f85f10b0a 0x224a010c5850162 0x12dc004825504ae 0x1340dd80f68013) (w 0x1cbc4a3808d03a6 0x161408788fb0012 0x52c32581730c4a 0x842ed801f0be2)) (q (w 0x1d242884009804a 0x64c17780470cba 0x94c12882d305b2 0x17c4018c14b0c96) (w 0x9401085db003e 0x6c31f40098012 0x12cc01840098012 0x2401280030c7e)))))) (q (q (q (q (q (w 0x18fc032801f0be2 0x9442c280090006 0x2c00f85f104a6 0x11d400b802c8007) (w 0x2401985ee8013 0x14406580f48013 0xc04784de8037 0x5e00b83a6803f)) (q (w 0x10a010c00b0001 0xb8403940258156 0xc605581c2805b 0x132019c0ab01e5) (w 0x2ac0d940398156 0xfe05580f6807b 0x1342020c0ab00bd 0xc26440438006))) (q (q (w 0x16e0558292809b 0xda027c003009d 0xc01740378006 0xbe05580968007) (w 0x6a02fc0ab0139 0x504017401b8156 0x14c2238030805f 0x1e4012403183b2)) (q (w 0x18e49c80da80a7 0x4a032c4690049 0xac0124013874a 0x31c02640698026) (w 0x13f4002896a809b 0xe9400b846908e2 0x1b6403480e50742 0x4fc10e406f830a)))) (q (q (q (w 0xe3c027800309c2 0x1040c780590122 0x8d401f80af0072 0x106176805b0036) (w 0x77405787d90439 0xca01cc03d0072 0x4f400f8043018e 0xe3c02784e10072)) (q (w 0x10402a80510722 0xca01cc2ed00b2 0x52c4b540038006 0x167c01c818302fe) (w 0x11c4020804700ae 0xe3c02880028073 0x32c026400385ae 0xdc26c82790006))) (q (q (w 0x24401f400386be 0x1a4238800300aa 0x5c4768013030a 0x1bc19c83a1074a) (w 0x170c00285d08007 0x11c400180058b96 0x24037803908d2 0x23b40c2806902e6)) (q (w 0x1641d083a5002e 0x6c00f80328007 0x1bc00182e9009e 0xfa00dc8ed030a) (w 0x31c00f804300aa 0x13c476801b0196 0x1bc0c2800305d2 0x240378039000a))))) (q (q (q (q (w 0x11c40c288ed02e6 0xe9400b806908d2 0x1a423a85a30742 0x7541d083a5002e) (w 0x160a581508007 0x44006800709c5 0x7a400240038006 0x261d08001000b)) (q (w 0x2600480030a61 0x1b200dc02f0a91 0xdc414c834f00fa 0x2a40f486eb0e36) (w 0x5c004801b0002 0xc00983a1074a 0xac00e80248013 0x1cba00dc0090026))) (q (q (w 0xe8400080a900d6 0x1942a8401b8036 0x5c01580130012 0x6c00183a1074a) (w 0x5c23a85a28007 0xc03483a1074a 0x261d089628007 0x65402240038006)) (q (w 0x240248001004e 0xa009c0030742 0xe0098009036e 0x1e003800d0029) (w 0xc29883550b69 0x3600183a68013 0x26005800912c5 0xd0a009c2710259)))) (q (q (q (w 0xc00740158062 0x88c038400f80be 0x75200bc15b00ee 0xc2da80091136) (w 0x6e17080748013 0x23b4001800900fd 0x19c3b540098a62 0x1b9c1708022803b)) (q (w 0x40a5884302b6 0xb8c00e401f8012 0x7c00ec04b018a 0x16d200fc0090002) (w 0x168a011c003067a 0xea00fc00d003e 0x560508163002a 0xc2da8023003e))) (q (q (w 0x18a00fc00f096e 0x740a58771005a 0x27a00ec0090002 0x8e2da87310f32) (w 0x8c2d180150b69 0x7c00e8003096e 0x564b1800f001a 0x210a002c0050011)) (q (w 0x400a8005002e 0x142d140178012 0x743cc81d4803b 0x5400b80030b6a) (w 0x39200bc0090002 0x5c014894f083a 0x64007800d002a 0x142da85a30142)))))))) (q (q (q (w 0xc0048001002a 0xf741a880128033 0x6405283e9010a 0x16d416680170096) (w 0x3c0068015000a 0x23b400180090002 0x3402e8074800b 0x47c0048001001f)) (q (w 0x6c06d4005800a 0x40028061001a 0x1402940018012 0x3600080870006) (w 0x25ac0068425129d 0x60058001000a 0x1e644214005806a 0x1600185b5000a))) (q (w 0x752000c8270001 0x1a000c001000a 0x2c000800f0022 0x1fc47680090042) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2074841 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1469 u157 157),Z2732,Z4044⟩,⟨(R u65 Z450 65),Z1789,(R Z3093 u188 188),Z4116⟩,⟨Z780,Z2051,Z3896,Z780⟩,⟨(R (R Z1181 u95 95) u119 119),Z2283,(R Z3965 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),(R u126 Z1530 126),(R u63 Z2814 63),Z4062⟩,⟨Z531,(R u98 Z1839 98),(R u126 Z3221 126),Z4136⟩,⟨Z814,(R Z2115 u109 109),Z3912,Z814⟩,⟨(R (R Z1234 u84 84) u86 86),(R u127 (R u111 Z2414 111) 127),Z3983,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨Z275,(R Z1630 u160 160),(R (R Z2909 u119 119) u128 128),Z4080⟩,⟨Z622,(R u98 Z1936 98),(R u63 Z3271 63),Z4159⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2191 u47 47) u171 171),(R Z3930 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1363 u155 155),Z2537,Z4004,(R Z1363 u155 155)⟩⟩,⟨⟨(R Z348 u79 79),(R u34 (R Z1729 u2 2) 34),Z2994,Z4097⟩,⟨(R Z694 u142 142),(R u111 Z1999 111),Z3604,(R Z694 u142 142)⟩,⟨(R Z1072 u86 86),Z2242,Z3948,(R Z1072 u86 86)⟩,⟨Z1412,(R (R Z2645 u119 119) u123 123),Z4025,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1478,(R (R Z2748 u119 119) u125 125),Z4048⟩,⟨(R (R Z509 u66 66) u90 90),Z1795,(R (R Z3118 u123 123) u128 128),Z4121⟩,⟨Z784,Z2059,Z3900,Z784⟩,⟨Z1190,(R (R Z2302 u47 47) u173 173),(R Z3969 u79 79),Z1190⟩⟩,⟨⟨Z172,(R u63 Z1557 63),(R u63 Z2821 63),Z4067⟩,⟨Z548,Z1854,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4142⟩,⟨Z818,(R u98 Z2148 98),Z3916,Z818⟩,⟨Z1248,Z2435,Z3987,Z1248⟩⟩,⟨⟨Z308,(R (R Z1655 u95 95) u128 128),(R Z2934 u185 185),(R Z4084 u109 109)⟩,⟨Z632,(R u98 Z1943 98),Z3317,Z4165⟩,⟨Z960,(R u111 Z2197 111),Z3934,Z960⟩,⟨Z1370,(R u34 (R u18 Z2557 18) 34),Z4008,Z1370⟩⟩,⟨⟨Z401,(R u98 Z1737 98),(R u63 Z3019 63),Z4103⟩,⟨Z713,Z2013,Z3641,Z713⟩,⟨Z1132,Z2255,Z3952,Z1132⟩,⟨Z1430,Z2678,Z4030,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1499 u95 95) u125 125),Z2753,Z4053⟩,⟨Z517,(R u34 Z1810 34),(R (R Z3122 u123 123) u128 128),(R Z4126 u109 109)⟩,⟨Z789,Z2070,Z3904,Z789⟩,⟨Z1200,Z2333,(R Z3973 u79 79),Z1200⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z1566 63),Z2859,Z4071⟩,⟨Z597,Z1881,(R u63 Z3237 63),Z4148⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2160 98),Z3921,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1280,(R (R Z2460 u47 47) u176 176),Z3994,Z1280⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1663 1) 34),Z2948,Z4089⟩,⟨Z650,Z1974,Z3327,Z650⟩,⟨(R Z966 u84 84),Z2223,Z3938,(R Z966 u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z4013,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),Z1746,(R u63 Z3029 63),Z4107⟩,⟨Z735,Z2025,Z3691,Z735⟩,⟨(R Z1150 u151 151),Z2259,Z3956,(R Z1150 u151 151)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z2696 u84 84),Z4036,(R (R Z1444 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1503,(R u126 Z2793 126),Z4058⟩,⟨Z524,(R u98 Z1828 98),(R u63 Z3138 63),(R Z4130 u109 109)⟩,⟨Z793,Z2088,(R Z3908 u109 109),Z793⟩,⟨Z1218,(R u126 Z2371 126),(R Z3977 u79 79),Z1218⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1572 63),Z2898,Z4075⟩,⟨Z616,(R u34 Z1916 34),(R u63 Z3245 63),Z4154⟩,⟨(R u82 (R u65 Z864 65) 82),Z2170,Z3926,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1341,(R Z2487 u128 128),(R Z3998 u109 109),Z1341⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1689 65) 98),(R (R Z2961 u123 123) u125 125),Z4093⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1984 u47 47) u167 167),Z3493,(R (R Z668 u79 79) u109 109)⟩,⟨Z1063,Z2235,Z3944,Z1063⟩,⟨Z1401,Z2630,Z4019,Z1401⟩⟩,⟨⟨(R u65 Z443 65),Z1770,(R u63 Z3036 63),Z4111⟩,⟨(R (R Z750 u47 47) u143 143),Z2040,Z3823,(R (R Z750 u47 47) u143 143)⟩,⟨(R Z1155 u151 151),Z2268,(R Z3961 u79 79),(R Z1155 u151 151)⟩,⟨Z1455,(R Z2721 u181 181),(R Z4040 u109 109),Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1470 u157 157),Z2733,Z4045⟩,⟨(R u65 Z452 65),Z1791,(R Z3094 u188 188),Z4117⟩,⟨Z781,Z2053,(R Z3897 u79 79),Z781⟩,⟨Z1182,(R (R Z2297 u47 47) u173 173),(R Z3966 u79 79),Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R u126 Z1536 126),(R u63 Z2815 63),Z4063⟩,⟨Z541,(R u98 Z1841 98),(R u126 Z3222 126),Z4137⟩,⟨Z815,(R u34 Z2119 34),Z3913,Z815⟩,⟨Z1235,(R u127 (R u111 Z2416 111) 127),Z3984,Z1235⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1631 u160 160),(R (R Z2910 u119 119) u128 128),Z4081⟩,⟨Z628,(R u98 Z1937 98),(R u63 Z3272 63),Z4160⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R (R Z2193 u47 47) u171 171),Z3931,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R Z1364 u155 155),Z2538,Z4005,(R Z1364 u155 155)⟩⟩,⟨⟨Z353,(R u98 Z1730 98),(R u126 Z2997 126),Z4098⟩,⟨(R Z695 u142 142),(R u111 Z2002 111),Z3613,(R Z695 u142 142)⟩,⟨(R Z1074 u86 86),Z2252,Z3949,(R Z1074 u86 86)⟩,⟨Z1413,(R (R Z2646 u119 119) u123 123),Z4027,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4050⟩,⟨(R (R Z510 u66 66) u90 90),Z1798,(R (R Z3119 u123 123) u128 128),Z4122⟩,⟨Z785,Z2063,Z3901,Z785⟩,⟨Z1191,Z2329,(R Z3970 u79 79),Z1191⟩⟩,⟨⟨Z185,(R u63 Z1560 63),(R u63 Z2823 63),Z4068⟩,⟨Z558,Z1866,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4143⟩,⟨Z819,(R u98 Z2151 98),Z3918,Z819⟩,⟨Z1273,(R (R Z2456 u47 47) u176 176),Z3988,Z1273⟩⟩,⟨⟨Z309,(R (R Z1656 u95 95) u128 128),(R Z2935 u185 185),Z4085⟩,⟨Z633,(R u98 Z1948 98),Z3318,Z633⟩,⟨Z961,(R u111 Z2201 111),Z3935,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z4009,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z404,(R u98 Z1740 98),(R u63 Z3023 63),(R Z4104 u109 109)⟩,⟨Z720,Z2016,Z3642,Z720⟩,⟨Z1135,Z2256,Z3953,Z1135⟩,⟨Z1439,Z2679,Z4032,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,(R u126 Z2781 126),(R Z4055 u109 109)⟩,⟨Z518,(R u34 Z1811 34),(R u63 Z3135 63),(R Z4127 u109 109)⟩,⟨Z790,Z2076,Z3905,Z790⟩,⟨Z1202,(R Z2354 u62 62),(R Z3974 u79 79),Z1202⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1568 63),Z2869,Z4072⟩,⟨Z610,(R Z1900 u109 109),(R u63 Z3238 63),Z4149⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2161 98),Z3923,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1282 u90 90),(R u111 Z2462 111),Z3995,(R Z1282 u90 90)⟩⟩,⟨⟨Z317,(R u34 (R u1 Z1666 1) 34),Z2958,Z4090⟩,⟨Z652,(R (R Z1979 u47 47) u167 167),Z3328,Z652⟩,⟨(R Z967 u84 84),Z2229,(R Z3940 u79 79),(R Z967 u84 84)⟩,⟨Z1394,(R u98 (R u82 Z2587 82) 98),Z4014,Z1394⟩⟩,⟨⟨(R u65 Z434 65),Z1754,(R u63 Z3030 63),Z4108⟩,⟨(R (R Z747 u47 47) u143 143),Z2028,Z3697,(R (R Z747 u47 47) u143 143)⟩,⟨(R Z1151 u151 151),Z2261,Z3957,(R Z1151 u151 151)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z2697 u84 84),Z4037,(R (R Z1446 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1512,(R Z2802 u86 86),Z4059⟩,⟨Z525,(R u98 Z1829 98),(R u63 Z3139 63),(R Z4131 u109 109)⟩,⟨Z795,Z2093,Z3909,Z795⟩,⟨Z1228,(R u126 Z2374 126),(R Z3978 u79 79),Z1228⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1573 63),Z2901,Z4076⟩,⟨Z617,(R u34 Z1918 34),(R (R u63 (R Z3247 u47 47) 63) u191 191),Z4155⟩,⟨(R u82 (R u65 Z866 65) 82),Z2174,Z3927,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1349,Z2488,Z4000,Z1349⟩⟩,⟨⟨Z333,(R u98 (R u65 Z1692 65) 98),(R (R Z2964 u123 123) u125 125),Z4094⟩,⟨(R (R Z670 u79 79) u109 109),Z1985,Z3495,(R (R Z670 u79 79) u109 109)⟩,⟨Z1064,Z2236,Z3945,Z1064⟩,⟨Z1404,Z2636,Z4020,Z1404⟩⟩,⟨⟨(R u65 Z446 65),Z1778,(R u63 Z3037 63),Z4112⟩,⟨Z777,Z2043,Z3854,Z777⟩,⟨(R (R Z1177 u95 95) u119 119),Z2269,(R Z3962 u79 79),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1456,(R Z2722 u181 181),Z4041,Z1456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1471 u157 157),Z2745,Z4046⟩,⟨Z486,Z1792,Z3112,Z4118⟩,⟨Z782,Z2054,Z3898,Z782⟩,⟨Z1184,(R (R Z2299 u47 47) u173 173),(R Z3967 u79 79),Z1184⟩⟩,⟨⟨(R u65 Z129 65),(R u126 Z1542 126),(R u63 Z2817 63),Z4065⟩,⟨Z542,Z1850,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4138⟩,⟨Z816,(R u34 Z2132 34),Z3914,Z816⟩,⟨Z1236,(R u127 (R u111 Z2425 111) 127),Z3985,Z1236⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1643,Z2912,Z4082⟩,⟨Z630,(R u98 Z1938 98),(R u63 Z3273 63),Z4162⟩,⟨Z917,(R (R Z2195 u47 47) u171 171),Z3932,Z917⟩,⟨(R Z1366 u155 155),Z2539,Z4006,(R Z1366 u155 155)⟩⟩,⟨⟨Z362,(R u98 Z1735 98),(R u126 Z3003 126),Z4099⟩,⟨Z701,(R Z2007 u119 119),Z3632,Z701⟩,⟨(R u18 Z1081 18),Z2253,Z3950,(R u18 Z1081 18)⟩,⟨Z1426,Z2647,Z4028,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1496 u95 95) u125 125),(R Z2751 u125 125),Z4051⟩,⟨Z512,Z1799,(R (R Z3120 u123 123) u128 128),(R Z4124 u109 109)⟩,⟨Z786,Z2064,Z3902,Z786⟩,⟨Z1192,Z2330,(R (R Z3971 u79 79) u109 109),Z1192⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u63 Z1562 63),(R u63 Z2824 63),(R Z4069 u109 109)⟩,⟨(R Z560 u79 79),Z1867,(R (R u126 Z3229 126) u128 128),Z4144⟩,⟨Z820,(R u98 Z2154 98),(R Z3919 u79 79),Z820⟩,⟨Z1274,(R (R Z2458 u47 47) u176 176),Z3992,Z1274⟩⟩,⟨⟨Z310,(R (R Z1657 u95 95) u128 128),(R Z2938 u185 185),Z4086⟩,⟨Z634,Z1958,Z3321,Z634⟩,⟨Z963,(R u111 Z2207 111),Z3936,Z963⟩,⟨(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z4010,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z405,(R u98 Z1742 98),(R u63 Z3024 63),Z4105⟩,⟨Z722,Z2019,Z3668,Z722⟩,⟨Z1139,Z2257,Z3954,Z1139⟩,⟨(R (R Z1441 u84 84) u90 90),Z2681,Z4034,(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1501,Z2782,Z4056⟩,⟨Z519,(R u98 Z1826 98),(R u63 Z3136 63),(R Z4128 u109 109)⟩,⟨Z791,Z2077,Z3906,Z791⟩,⟨Z1216,(R u126 Z2367 126),(R Z3975 u79 79),Z1216⟩⟩,⟨⟨(R u65 Z226 65),(R u63 Z1569 63),Z2874,Z4073⟩,⟨Z613,(R Z1903 u109 109),(R u63 Z3240 63),Z4150⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2163 98),Z3924,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1285 u90 90),(R u111 Z2463 111),Z3996,(R Z1285 u90 90)⟩⟩,⟨⟨Z318,(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4091⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1982 u47 47) u167 167),Z3445,(R (R Z666 u79 79) u109 109)⟩,⟨Z1023,Z2230,Z3941,Z1023⟩,⟨Z1399,(R Z2615 u179 179),Z4017,Z1399⟩⟩,⟨⟨(R u65 Z437 65),Z1763,(R u63 Z3031 63),Z4109⟩,⟨(R (R Z748 u47 47) u143 143),Z2031,Z3745,(R (R Z748 u47 47) u143 143)⟩,⟨(R Z1153 u151 151),Z2265,Z3958,(R Z1153 u151 151)⟩,⟨Z1447,(R Z2699 u84 84),Z4038,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1525 u62 62),(R u63 Z2808 63),Z4060⟩,⟨Z529,(R u98 Z1836 98),(R u63 Z3140 63),Z4134⟩,⟨Z796,Z2106,Z3910,Z796⟩,⟨(R (R Z1229 u84 84) u86 86),(R u126 Z2375 126),(R Z3979 u79 79),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1606,(R (R Z2906 u119 119) u128 128),Z4077⟩,⟨Z618,(R u34 Z1923 34),(R u63 Z3269 63),Z4156⟩,⟨(R u18 Z886 18),Z2179,Z3928,(R u18 Z886 18)⟩,⟨Z1350,Z2499,Z4002,Z1350⟩⟩,⟨⟨Z336,(R u98 (R u65 Z1694 65) 98),Z2965,Z4095⟩,⟨Z671,(R u111 Z1986 111),Z3496,Z671⟩,⟨Z1069,Z2240,Z3946,Z1069⟩,⟨Z1406,(R (R Z2641 u119 119) u123 123),Z4022,Z1406⟩⟩,⟨⟨(R u65 Z447 65),Z1779,Z3071,(R Z4114 u109 109)⟩,⟨Z778,Z2045,Z3866,Z778⟩,⟨(R (R Z1179 u95 95) u119 119),Z2271,(R Z3963 u79 79),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1457,(R Z2724 u181 181),Z4042,Z1457⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1473 u157 157),(R (R Z2747 u119 119) u125 125),Z4047⟩,⟨Z498,Z1794,Z3113,Z4120⟩,⟨Z783,Z2056,Z3899,Z783⟩,⟨Z1187,(R (R Z2300 u47 47) u173 173),(R Z3968 u79 79),Z1187⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1547 u86 86) u90 90),(R u63 Z2820 63),Z4066⟩,⟨Z546,Z1852,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4139⟩,⟨Z817,(R u98 Z2145 98),Z3915,Z817⟩,⟨Z1247,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3986,Z1247⟩⟩,⟨⟨Z300,(R (R Z1654 u95 95) u128 128),Z2922,(R Z4083 u109 109)⟩,⟨Z631,(R u98 Z1942 98),(R u63 Z3274 63),Z4163⟩,⟨Z935,(R (R Z2196 u47 47) u171 171),Z3933,Z935⟩,⟨(R Z1367 u155 155),Z2541,Z4007,(R Z1367 u155 155)⟩⟩,⟨⟨(R Z377 u136 136),(R u98 Z1736 98),(R Z3015 u90 90),Z4100⟩,⟨Z704,Z2011,Z3635,Z704⟩,⟨Z1129,Z2254,(R Z3951 u109 109),Z1129⟩,⟨Z1427,Z2652,Z4029,Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4052⟩,⟨Z513,(R u34 Z1800 34),(R Z3121 u123 123),(R Z4125 u109 109)⟩,⟨Z787,Z2065,Z3903,Z787⟩,⟨Z1197,Z2331,(R Z3972 u79 79),Z1197⟩⟩,⟨⟨Z194,(R u63 Z1563 63),(R u63 Z2826 63),Z4070⟩,⟨Z575,Z1875,(R u63 Z3232 63),Z4146⟩,⟨(R Z827 u79 79),(R u98 Z2157 98),Z3920,(R Z827 u79 79)⟩,⟨Z1277,(R (R Z2459 u47 47) u176 176),Z3993,Z1277⟩⟩,⟨⟨Z314,Z1659,Z2947,Z4088⟩,⟨Z643,Z1962,Z3325,Z643⟩,⟨(R Z964 u84 84),(R Z2220 u123 123),Z3937,(R Z964 u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z4012,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),(R u98 (R Z1745 u66 66) 98),(R u63 Z3025 63),Z4106⟩,⟨Z723,Z2020,Z3670,Z723⟩,⟨Z1145,Z2258,Z3955,Z1145⟩,⟨(R (R Z1442 u84 84) u90 90),Z2690,Z4035,(R (R Z1442 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1502,(R u126 Z2787 126),Z4057⟩,⟨Z522,(R u98 Z1827 98),(R u63 Z3137 63),(R Z4129 u109 109)⟩,⟨Z792,Z2083,Z3907,Z792⟩,⟨Z1217,(R u126 Z2369 126),(R Z3976 u79 79),Z1217⟩⟩,⟨⟨(R u65 Z227 65),(R u63 Z1571 63),Z2897,Z4074⟩,⟨Z615,(R u34 Z1906 34),(R u63 Z3241 63),Z4153⟩,⟨(R u82 (R u65 Z862 65) 82),Z2166,Z3925,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1286 u90 90),(R u111 Z2465 111),(R Z3997 u109 109),(R Z1286 u90 90)⟩⟩,⟨⟨Z320,(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4092⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1983 u47 47) u167 167),Z3488,(R (R Z667 u79 79) u109 109)⟩,⟨Z1038,Z2233,Z3942,Z1038⟩,⟨Z1400,(R Z2620 u179 179),Z4018,Z1400⟩⟩,⟨⟨(R u65 Z440 65),Z1769,(R u63 Z3035 63),Z4110⟩,⟨(R (R Z749 u47 47) u143 143),Z2034,Z3756,(R (R Z749 u47 47) u143 143)⟩,⟨(R Z1154 u151 151),Z2266,Z3959,(R Z1154 u151 151)⟩,⟨Z1452,Z2700,Z4039,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1529,(R u63 Z2811 63),Z4061⟩,⟨Z530,(R u98 Z1837 98),(R u126 Z3220 126),Z4135⟩,⟨Z797,(R Z2112 u109 109),Z3911,Z797⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2377 u109 109),Z3982,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1629 u160 160),(R (R Z2907 u119 119) u128 128),Z4079⟩,⟨Z621,(R u98 Z1932 98),(R u63 Z3270 63),Z4158⟩,⟨(R u18 Z887 18),Z2186,Z3929,(R u18 Z887 18)⟩,⟨Z1357,Z2525,Z4003,Z1357⟩⟩,⟨⟨Z345,(R u98 (R u65 Z1695 65) 98),(R u126 Z2992 126),Z4096⟩,⟨Z681,(R u111 Z1995 111),Z3602,Z681⟩,⟨(R Z1070 u86 86),Z2241,Z3947,(R Z1070 u86 86)⟩,⟨Z1407,(R (R Z2642 u119 119) u123 123),(R Z4024 u109 109),Z1407⟩⟩,⟨⟨(R u65 Z449 65),Z1780,(R Z3092 u188 188),Z4115⟩,⟨Z779,Z2047,Z3895,Z779⟩,⟨(R (R Z1180 u95 95) u119 119),Z2275,(R Z3964 u79 79),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1467,(R Z2726 u181 181),Z4043,Z1467⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
