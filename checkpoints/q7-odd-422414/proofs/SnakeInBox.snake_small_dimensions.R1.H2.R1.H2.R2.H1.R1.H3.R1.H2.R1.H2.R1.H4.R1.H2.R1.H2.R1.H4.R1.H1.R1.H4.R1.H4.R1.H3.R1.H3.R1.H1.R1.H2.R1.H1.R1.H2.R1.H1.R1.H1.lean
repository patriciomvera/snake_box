import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 123157516910646) (lf 548871) (lf 548871)) (lf 11879653543) (lf 7315497035) (lf 132506722107568)) (node (node (lf 17043571204107) (lf 16643981413) (lf 17043571204107) (lf 17043571204107)) (lf 62125695688721) (lf 16309215443) (lf 4722929499901061333084)) (node (lf 30238650327059) (lf 828762948696850582) (lf 14832787611) (lf 3195205)) (node (lf 35736342749213) (lf 4362592287) (lf 958565) (lf 133051376877596))) (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 58827026554891) (lf 4058707078566841499662) (lf 68727597867123)) (node (lf 113811198697607) (lf 1466419) (lf 16443416725) (lf 1056863)) (node (lf 48929945346057) (lf 136901614297241) (lf 15101305037) (lf 3342709)) (node (lf 88521223381137) (lf 581699) (lf 108807456308923179341512744) (lf 16107044894))) (node (node (node (lf 92919001391241) (lf 868419) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 53331750395921) (lf 2040051)) (node (lf 7674638256168252850312) (lf 6863008549520194945170) (lf 118211661586583) (lf 8657969249)) (node (lf 32437673615371) (lf 103916399648923) (lf 6510338135) (lf 9664544784)) (node (lf 1466531) (lf 113812943986823) (lf 4501501008774590709802) (lf 15033720928))) (node (node (node (lf 13624254603) (lf 14362165334) (lf 13624254603) (lf 13624254603)) (lf 97318524510375) (lf 132505178579089) (lf 576527280542253112)) (node (lf 14161240211) (lf 16443220149) (lf 123709622509721) (lf 3244315)) (node (lf 121508719730829) (lf 68723839311925) (lf 123709622460577) (lf 131951596797976)) (node (lf 127005338443943) (lf 14564335817) (lf 7449960551) (lf 11677491246)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 12416589993) (lf 14832738507) (lf 67627817787443)) (node (node (lf 43433863553039) (lf 136354877866086) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446953) (lf 1744981) (lf 139104664527069)) (node (lf 47832447049751) (lf 35737953558569) (lf 120960373571738) (lf 3342667)) (node (lf 53328528793625) (lf 4228309039) (lf 61029808365607) (lf 1335326))) (node (node (node (lf 10134610055) (lf 14362001472) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 114912858300559) (lf 139104933028083)) (node (lf 1187857) (lf 63225878470707) (lf 52232775721031) (lf 1007679)) (node (lf 88520954929289) (lf 1116994424494424216) (lf 14832803997) (lf 83572547584016)) (node (lf 88521156264080) (lf 630851) (lf 132506789404841) (lf 11677319203))) (node (node (node (lf 756688309946753158) (lf 16912449603) (lf 756688309946753158) (lf 756688309946753158)) (lf 12684992653) (lf 101553901283135817486237712) (lf 1990887)) (node (lf 3422740499) (lf 4094074931) (lf 1777753) (lf 3187075)) (node (lf 102814874558603) (lf 103366643826858) (lf 6376054815) (lf 138548129792016)) (node (lf 1417379) (lf 127008023109831) (lf 139104396091597) (lf 868387))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 792729753094504590) (lf 132506252353681) (lf 16712114361)) (node (lf 99516071190675) (lf 31339772698647) (lf 136904298930389) (lf 3260709)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 123709823778976) (lf 10469228572)) (node (lf 127005338427527) (lf 14564270217) (lf 7449927727) (lf 11677769774)))) (node (node (node (node (lf 1335443) (lf 12482773050) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 15906513101) (lf 549502933931802674)) (node (node (lf 43432789794823) (lf 16643981418) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 14832804051) (lf 139104597410012)) (node (lf 100615582834823) (lf 66524279136281) (lf 14094516378) (lf 3293535)) (node (lf 35736342732825) (lf 35738222010417) (lf 495452590436827174) (lf 524318))) (node (node (node (lf 13355901063) (lf 16107044928) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 936862535504150670) (lf 139104933028053)) (node (lf 114908697059469) (lf 102816619602099) (lf 423386749323591702) (lf 576527829895462974)) (node (lf 7969822190145161576596) (lf 67624059232307) (lf 139103322218709) (lf 95667175669776)) (node (lf 123156108083344) (lf 1745101) (lf 136904835670185) (lf 12483584058))) (node (node (node (lf 1138699) (lf 13825294414) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 123709085573321) (lf 1892535)) (node (lf 10134659219) (lf 12416622771) (lf 53332287348761) (lf 3293443)) (node (lf 12550627467) (lf 102816283967642) (lf 4722803383716721393744) (lf 100065759117336)) (node (lf 1482925) (lf 1035945575462789254) (lf 138554573168844) (lf 16241279011))) (node (node (node (lf 9887797121271134789642) (lf 131956428636256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96768768655502) (lf 8855446076609772716176) (lf 1121530463204868280)) (node (lf 117108525703317) (lf 279253416822489110) (lf 123709622395033) (lf 3244331)) (node (lf 3468132018089646800910) (lf 139100905971869) (lf 106993846205060452603936802) (lf 102265050841116)) (node (lf 8486322021408760414342) (lf 12175202411205714526218) (lf 62129856716849) (lf 133052584837166)))) (node (node (node (node (lf 1543626759) (lf 126456320278586) (lf 1543626759) (lf 1543626759)) (lf 58827026571307) (lf 15906480269) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 16443449557) (lf 1139544861982818492)) (node (lf 963853893275631750) (lf 101717107974297) (lf 68725987057741) (lf 3309929)) (node (lf 53330676293661) (lf 4722659250934311747616) (lf 15503777959) (lf 15033171998))) (node (node (node (lf 84122371432583) (lf 14362001475) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 1712209) (lf 1135043461982863540)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 14564384979) (lf 8658067521)) (node (lf 1269787) (lf 4501284810151336230938) (lf 139103322218653) (lf 113259361976336)) (node (lf 417827) (lf 56630687883271) (lf 61030076801067) (lf 13825761358))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 4058562945784431853606) (lf 123709085573265) (lf 66528306077785)) (node (lf 10403111059) (lf 12685090997) (lf 136903762043093) (lf 3227913)) (node (lf 51129237069837) (lf 35738222026781) (lf 4722803382616941264928) (lf 117657945423896)) (node (lf 56628540203047) (lf 14027399367) (lf 7584211051) (lf 16912769148))) (node (node (node (lf 918828891648401546) (lf 15435874405) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622121) (lf 14430150867) (lf 8255332459)) (node (lf 1237015) (lf 12416639127) (lf 9150593986187843240088) (lf 3277107)) (node (lf 3468267126078467915790) (lf 1135011022027194524) (lf 16242204834) (lf 123155772080156)) (node (lf 2751782921) (lf 13893197963) (lf 132506789224625) (lf 12214337590))))) (node (node (node (node (node (lf 548883) (lf 12214640694) (lf 548883) (lf 548883)) (lf 12416524455) (lf 6241787981) (lf 1085497268139327664)) (node (node (lf 17043571204103) (lf 15435907174) (lf 17043571204103) (lf 17043571204103)) (lf 35737416605713) (lf 14430134419) (lf 4722929499901061333052)) (node (lf 47830836371475) (lf 1515577) (lf 14832722075) (lf 3293509)) (node (lf 53328528793629) (lf 4228341815) (lf 1892455) (lf 136349911810076))) (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 90068884478223274941366282) (lf 4058707078566841466894) (lf 68727329415253)) (node (lf 783705509597364358) (lf 32439284441139) (lf 9003002018649834406036) (lf 1056831)) (node (lf 88520954929301) (lf 136901614280857) (lf 16980386013) (lf 3252619)) (node (lf 123705863938201) (lf 614467) (lf 108807751488355205353373736) (lf 16241279006))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 62128917192777) (lf 2040039)) (node (lf 7674638256168252833928) (lf 8929043885775664726162) (lf 14430134423) (lf 8657969217)) (node (lf 10404224881745549475850) (lf 103916399583387) (lf 6510338127) (lf 131951059927056)) (node (lf 1859747) (lf 127008023060679) (lf 1941613) (lf 1335397))) (node (node (node (lf 10403045515) (lf 131955757547606) (lf 10403045515) (lf 10403045515)) (lf 97318524510351) (lf 132506252353737) (lf 576527279736946744)) (node (lf 14161436819) (lf 16443154581) (lf 136903762043081) (lf 3178789)) (node (lf 6936696433977169445004) (lf 35738221912093) (lf 123709823844560) (lf 133051108442136)) (node (lf 100616656707719) (lf 15638077641) (lf 7449960527) (lf 113261375242286)))) (node (node (node (node (lf 1335431) (lf 133053121708086) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 15906480331) (lf 64329148424243)) (node (node (lf 25840603750411) (lf 138553901154406) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446929) (lf 6241820755) (lf 139104664527037)) (node (lf 84023517438318590189256710) (lf 35737953558553) (lf 14765670554) (lf 3211601)) (node (lf 35736342749201) (lf 4228309023) (lf 495453140528414790) (lf 11677319198))) (node (node (node (lf 11208351879) (lf 15033172032) (lf 11208351879) (lf 11208351879)) (lf 837765199746654370) (lf 114912858267791) (lf 139104664576213)) (node (lf 2951695242168969052172) (lf 63225610002451) (lf 48934106488855) (lf 909407)) (node (lf 101715631349911) (lf 1531963) (lf 16980353229) (lf 85771570872336)) (node (lf 1008894837687255184) (lf 11953940565911115726914) (lf 136905372803273) (lf 11678277678))) (node (node (node (lf 900812294115631238) (lf 117661569302606) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906349229) (lf 123709085573325) (lf 1990871)) (node (lf 5570224147) (lf 7852171315) (lf 53332287348821) (lf 3195139)) (node (lf 10537361547) (lf 103366643826842) (lf 6375989279) (lf 85772107743256)) (node (lf 1482915) (lf 118211393151111) (lf 139104396091565) (lf 1335402))) (node (node (node (lf 13624369291) (lf 15033213024) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 8855446076609906966728) (lf 16712016089)) (node (lf 117108257235091) (lf 279253966913945638) (lf 123709622493337) (lf 3309861)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 123709555343520) (lf 10940022812)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 7449731119) (lf 126455514972206)))) (node (node (node (node (lf 89070240874630) (lf 113262180548666) (lf 89070240874630) (lf 89070240874630)) (lf 8560118009301034123400) (lf 14027432077) (lf 549502383035138098)) (node (node (lf 43433863667727) (lf 16912449642) (lf 43433863667727) (lf 43433863667727)) (lf 97318524493969) (lf 16443416787) (lf 139104597409980)) (node (lf 118207768879239) (lf 66524816023605) (lf 1810525) (lf 3318163)) (node (lf 53328528777241) (lf 70922862567481) (lf 15638257863) (lf 548894))) (node (node (node (lf 13356032135) (lf 16241279040) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 114363102478478) (lf 139104933028021)) (node (lf 88520417992841) (lf 102816485367955) (lf 423386749323493398) (lf 8658067577)) (node (lf 7969822186296669536392) (lf 67624059232283) (lf 123709890928797) (lf 100065222246416)) (node (lf 1335331) (lf 14228750536) (lf 1117024664621465768) (lf 1335360))) (node (node (node (lf 1812045835) (lf 131955220676686) (lf 1812045835) (lf 1812045835)) (lf 26941189349415) (lf 132505178595529) (lf 1761463)) (node (lf 10403094675) (lf 12685058227) (lf 66526426882073) (lf 3326211)) (node (lf 837755303000948874) (lf 1548349) (lf 4722803383716721393696) (lf 102264782405656)) (node (lf 98967590600866) (lf 1646665) (lf 138554573168812) (lf 16241680498))) (node (node (node (lf 86321394720907) (lf 133055940280416) (lf 86321394720907) (lf 86321394720907)) (lf 96218677297294) (lf 1728595) (lf 8389615731)) (node (lf 810733705035423890) (lf 101717107957927) (lf 136904298930329) (lf 3211569)) (node (lf 3468267126628559306774) (lf 139100905906333) (lf 106994141370980030466244642) (lf 10469507100)) (node (lf 8486322024707295297670) (lf 13893214411) (lf 132507057856721) (lf 136351119769646)))) (node (node (node (node (lf 2617368583) (lf 12483117114) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 1695823) (lf 16309182643)) (node (node (lf 113809185431687) (lf 136355683172466) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 14564368533) (lf 1139544861982818492)) (node (lf 963870386017198226) (lf 136901614297269) (lf 53332555702301) (lf 3309933)) (node (lf 35736342700049) (lf 4722659250934311682080) (lf 1044962122311188646) (lf 827422))) (node (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (lf 11879686315) (lf 62128917192783) (lf 1117027414004367540)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 14564384967) (lf 8658034801)) (node (lf 17044376608787) (lf 4501284810151336165402) (lf 139103053717661) (lf 117657408552976)) (node (lf 811043) (lf 98531217785703672605851654) (lf 4501501009324950700106) (lf 14362001443))) (node (node (node (lf 2885902347) (lf 123159664394326) (lf 2885902347) (lf 2885902347)) (lf 4058562945784431853582) (lf 132505178595473) (lf 66528306077753)) (node (lf 12013723795) (lf 12416622741) (lf 119311441764505) (lf 3293449)) (node (lf 103914654638235) (lf 68723839311931) (lf 123709890961617) (lf 123155503644696)) (node (lf 88858040197222780681601030) (lf 14564270279) (lf 7584211047) (lf 100067235512366))) (node (node (node (lf 918828892453707914) (lf 868453) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189333009) (lf 118211795902611) (lf 8255332411)) (node (lf 30238650343447) (lf 12282388647) (lf 9150562459341049888920) (lf 3309875)) (node (lf 1318945) (lf 4362592315) (lf 827491) (lf 126454307012636)) (node (lf 7046766631) (lf 113263389532298) (lf 132506990739664) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126456051843126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 7315628109) (lf 1990771)) (node (node (lf 25840603766799) (lf 131956831289446) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446957) (lf 16309182611) (lf 4722929499901061201980)) (node (lf 30238650327047) (lf 35737953558581) (lf 14161633435) (lf 3342661)) (node (lf 18144022437905) (lf 4228341807) (lf 61029942616135) (lf 138548935098396))) (node (node (node (lf 11208302727) (lf 548928) (lf 11208302727) (lf 11208302727)) (lf 102816082665643) (lf 4058707078016750108686) (lf 112434676543674628493180980)) (node (lf 927820697673220230) (lf 63225610018867) (lf 1761367) (lf 1007727)) (node (lf 84122774184073) (lf 136901614182553) (lf 15101304989) (lf 3187075)) (node (lf 123705863938193) (lf 680003) (lf 136905372803303) (lf 16643981342))) (node (node (node (lf 110512261177481) (lf 16241279043) (lf 110512261177481) (lf 110512261177481)) (lf 11879686285) (lf 53331750363153) (lf 2040023)) (node (lf 1204243) (lf 1482805) (lf 14430036119) (lf 8657838145)) (node (lf 102814874558611) (lf 102816351084699) (lf 6510338079) (lf 133050571571216)) (node (lf 10773348927599370633250) (lf 118210990497927) (lf 68727060930667) (lf 15435874339))) (node (node (node (lf 11476787339) (lf 133055269191766) (lf 11476787339) (lf 11476787339)) (lf 97318524477583) (lf 123709085524113) (lf 16712114409)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 119311441666201) (lf 3195173)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 1013430876934635680) (lf 136349643374616)) (node (lf 100617059360903) (lf 14027399305) (lf 7449960495) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 13758980237) (lf 549502933931933778)) (node (node (lf 43432789794827) (lf 16107044970) (lf 43432789794827) (lf 43432789794827)) (lf 91882494582086001678942224) (lf 7852433491) (lf 139104664395965)) (node (lf 100615582834835) (lf 66524816023607) (lf 14765605018) (lf 3277139)) (node (lf 53328528793617) (lf 4228243487) (lf 495453140528414758) (lf 12214255646))) (node (node (node (lf 13355835527) (lf 15435874368) (lf 13355835527) (lf 13355835527)) (lf 783720904639398026) (lf 113813078204559) (lf 139104664576181)) (node (lf 2951695242168969052168) (lf 92484965266054652776169490) (lf 52232641470487) (lf 909375)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 14832738461) (lf 9663922192)) (node (lf 123156108116120) (lf 1679561) (lf 136905372803241) (lf 12214255651))) (node (node (node (lf 900812294652502150) (lf 123159127523406) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218125) (lf 132505178595533) (lf 1990839)) (node (lf 3422773267) (lf 4094107701) (lf 53332287348809) (lf 3227907)) (node (lf 12550643867) (lf 103366643761306) (lf 12913153249393488019486) (lf 10200793112)) (node (lf 1417385) (lf 127007486173319) (lf 132507057627309) (lf 16107044899))) (node (node (node (lf 13624500363) (lf 126458870415456) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 8265082710607389065360) (lf 16712016057)) (node (lf 117110136283283) (lf 279253966913945622) (lf 136903762026649) (lf 3326245)) (node (lf 52228882915351) (lf 139100906021037) (lf 1013430876934635680) (lf 95667980976156)) (node (lf 8486322024707362447522) (lf 8560262142083443769480) (lf 1974385) (lf 11677810734)))) (node (node (node (node (lf 1105927) (lf 117660227125306) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 15906611405) (lf 16443662547)) (node (node (lf 96216999387275) (lf 133057014022256) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 14295916693) (lf 139104597278908)) (node (lf 118209782161559) (lf 66524816023593) (lf 68725987057749) (lf 3162467)) (node (lf 35736342732817) (lf 2398355985748246003744) (lf 15638257831) (lf 13825064990))) (node (node (node (lf 7305658333200028598407) (lf 16643981376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 114363102445710) (lf 136905641074869)) (node (lf 97317584773263) (lf 133603213615283) (lf 423386199232135190) (lf 8658067569)) (node (lf 7969822190145161576584) (lf 32439015923739) (lf 139103322218701) (lf 102264245534736)) (node (lf 319523) (lf 1630279) (lf 1117020816129196200) (lf 548899))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 26941189316623) (lf 114912858284177) (lf 1117025763931635894)) (node (lf 12013707411) (lf 12148170901) (lf 66526963769369) (lf 3350935)) (node (lf 1286173) (lf 35738222026805) (lf 4722803383716721328160) (lf 10201071640)) (node (lf 1368103) (lf 7047028807) (lf 131957301805228) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 63227757748243) (lf 8389615723)) (node (lf 954862087250813074) (lf 12416639155) (lf 136903761928345) (lf 3162419)) (node (lf 3468267126628559306766) (lf 851282596235411612) (lf 15436898466) (lf 113260167282716)) (node (lf 1384489) (lf 113813212455051) (lf 132507057856689) (lf 138550143057966)))) (node (node (node (node (lf 4764852231) (lf 131953878499386) (lf 4764852231) (lf 4764852231)) (lf 32438747488267) (lf 61028331806735) (lf 1099011914909499570)) (node (node (lf 113811198713999) (lf 138554706460786) (lf 113811198713999) (lf 113811198713999)) (lf 797232803100295312) (lf 16443482325) (lf 1056891)) (node (lf 963870386017198214) (lf 101717107875993) (lf 68725987057693) (lf 3285391)) (node (lf 53330676293657) (lf 4722659250934043246624) (lf 1908841) (lf 15435874334))) (node (node (node (lf 92919001325703) (lf 827459) (lf 92919001325703) (lf 92919001325703)) (lf 12684992683) (lf 53331750412305) (lf 1135041812513849524)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 14564384919) (lf 8658034785)) (node (lf 32437673631771) (lf 4501284809600976371738) (lf 139103053652125) (lf 123154966773776)) (node (lf 1368227) (lf 118211393167559) (lf 4501501009324950700074) (lf 14362632278))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 4058562945784431820814) (lf 132506252353741) (lf 576527280542384216)) (node (lf 14161207443) (lf 16443187381) (lf 123709622509769) (lf 3244301)) (node (lf 121506572181645) (lf 68723570860061) (lf 123709890961569) (lf 126454038577176)) (node (lf 100617059377319) (lf 15638012103) (lf 7584211023) (lf 102266258800686))) (node (node (node (lf 918828892453732493) (lf 16107044965) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622097) (lf 16309199059) (lf 8255266875)) (node (lf 47830836387863) (lf 12282388631) (lf 9150593986187843141784) (lf 3350935)) (node (lf 18144022470681) (lf 4362592311) (lf 860261) (lf 10469851164)) (node (lf 3825606697) (lf 1679437) (lf 132506990739632) (lf 113261912113206))))) (node (node (node (node (node (lf 1138823) (lf 12214681654) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 14027432139) (lf 67627817787491)) (node (node (lf 43432789811215) (lf 133056342933606) (lf 43432789811215) (lf 43432789811215)) (lf 35737416572945) (lf 1089988771796639890) (lf 4722929499900524331068)) (node (lf 47830836371463) (lf 66524279136309) (lf 14765670602) (lf 3342663)) (node (lf 35736342749209) (lf 4228341791) (lf 61029808365639) (lf 286750))) (node (node (node (lf 13355786375) (lf 13825065024) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 114912858300615) (lf 112434676557187076642734132)) (node (lf 927837190347636870) (lf 32439284424723) (lf 48934106587207) (lf 1007711)) (node (lf 101715094462613) (lf 1116994424628740264) (lf 16980353237) (lf 3219847)) (node (lf 123705863905425) (lf 811075) (lf 132506789404873) (lf 16912449566))) (node (node (node (lf 110512261243017) (lf 16643981379) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 62128917192721) (lf 2039991)) (node (lf 1812127763) (lf 3825639475) (lf 972895731106496662) (lf 3162371)) (node (lf 10537361555) (lf 846779546229620890) (lf 6376054863) (lf 136349106503696)) (node (lf 1384611) (lf 127007083520135) (lf 110016824881924623227781164) (lf 15436374118))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 96218744414351) (lf 132505178546321) (lf 16712114393)) (node (lf 86321931657363) (lf 1499191) (lf 136903762043033) (lf 3227941)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 123709823844512) (lf 138548666662936)) (node (lf 127005875364007) (lf 15638143177) (lf 7449927759) (lf 123156980039726)))) (node (node (node (node (lf 1335435) (lf 138550679928886) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 14832771277) (lf 549502933931933746)) (node (node (lf 25840603750407) (lf 16241279082) (lf 25840603750407) (lf 25840603750407)) (lf 97318524526737) (lf 14564368595) (lf 139104127525053)) (node (lf 118207768879251) (lf 66524279136297) (lf 120960373571738) (lf 3293523)) (node (lf 53330676293663) (lf 35738356260921) (lf 495453140528185382) (lf 12482723870))) (node (node (node (lf 11208417415) (lf 868416) (lf 11208417415) (lf 11208417415)) (lf 837764100167843978) (lf 114363102478534) (lf 134706483601589)) (node (lf 79724190736521) (lf 92487031319405306755432466) (lf 423386749323591750) (lf 778303)) (node (lf 7969714099905612644488) (lf 33539064487963) (lf 16980353181) (lf 10939924496)) (node (lf 123156108116112) (lf 1745097) (lf 132506789159081) (lf 12215148598))) (node (node (node (lf 900812294652559497) (lf 126457662455886) (lf 900812294652559497) (lf 900812294652559497)) (lf 8707709976289488486540) (lf 114912858316945) (lf 1892567)) (node (lf 5570453523) (lf 7852204085) (lf 66526963769431) (lf 3285391)) (node (lf 12550627475) (lf 846779546229620890) (lf 1843297) (lf 95667712540696)) (node (lf 1482921) (lf 963883583378350214) (lf 139104127393965) (lf 16107462768))) (node (node (node (lf 7453250302387237781643) (lf 15033253984) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688270) (lf 8855378520966094717072) (lf 136905641238745)) (node (lf 99516339658901) (lf 279253966913847318) (lf 136904298930377) (lf 3211559)) (node (lf 2287540397372235497486) (lf 139100906021021) (lf 63229100089443) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 1663051) (lf 62129856913457) (lf 131953073193006)))) (node (node (node (node (lf 2617319431) (lf 123157785346106) (lf 2617319431) (lf 2617319431)) (lf 32438747504683) (lf 14832738445) (lf 16443662515)) (node (node (lf 113809185431691) (lf 136355548954736) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 14832836821) (lf 139104060407996)) (node (lf 819738705199775878) (lf 66524816023577) (lf 53332555767837) (lf 3211625)) (node (lf 53328528777233) (lf 4722659250934311747632) (lf 128108608413863) (lf 14362001438))) (node (node (node (lf 9740205152083657170950) (lf 16912449600) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3020251149) (lf 113813011087502) (lf 139104664330421)) (node (lf 114908697043081) (lf 133602810945683) (lf 119311441748167) (lf 8658067553)) (node (lf 7969822190145161560200) (lf 4501284810151336230954) (lf 123709890863261) (lf 9664200720)) (node (lf 352291) (lf 56630687948871) (lf 1117024664621220008) (lf 1335363))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 61026184060943) (lf 132506252353743) (lf 2039929)) (node (lf 14161191059) (lf 16443154611) (lf 123709622509781) (lf 3211529)) (node (lf 33537051025421) (lf 35738222026797) (lf 4722803383716452892704) (lf 113259898847256)) (node (lf 30239724216359) (lf 5973286921) (lf 138554371571884) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 12470386349580669698066) (lf 8389615675)) (node (lf 954862087519248530) (lf 12416639143) (lf 9150593986187843240136) (lf 3195187)) (node (lf 3468267126628559273998) (lf 1135011022429913260) (lf 133056343859362) (lf 117658213859356)) (node (lf 3825541159) (lf 13758980235) (lf 132507057660081) (lf 102266795671606)))) (node (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 58827831894059) (lf 4058707078566841499718) (lf 2007157)) (node (node (lf 113811198697611) (lf 138555109113976) (lf 113811198697611) (lf 113811198697611)) (lf 1080961228892078224) (lf 14832803989) (lf 1056879)) (node (lf 963870385950048390) (lf 136901614297257) (lf 15101305045) (lf 3309941)) (node (lf 53330676293649) (lf 4722659249834531618848) (lf 66528037642343) (lf 868382))) (node (node (node (lf 110511187370119) (lf 15435874371) (lf 110511187370119) (lf 110511187370119)) (lf 11611234445) (lf 62127843434513) (lf 1135043461982617780)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 14430134471) (lf 8658034753)) (node (lf 32437673615379) (lf 103916399648939) (lf 9298167940976408625308) (lf 126453501706256)) (node (lf 1400995) (lf 127007486189767) (lf 4501501009324950503466) (lf 15033172003))) (node (node (node (lf 11476770955) (lf 126458199326806) (lf 11476770955) (lf 11476770955)) (lf 4058562945234340462606) (lf 123709085556881) (lf 576527280542384184)) (node (lf 12013756563) (lf 12685058197) (lf 136904298930391) (lf 3162391)) (node (lf 121508719730837) (lf 35738221977629) (lf 123709890896033) (lf 10201415704)) (node (lf 96218610196615) (lf 13490512009) (lf 7584210991) (lf 11677466670))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 14295916691) (lf 2072701)) (node (lf 47832447000599) (lf 12282290327) (lf 14832787659) (lf 3178821)) (node (lf 18144022470673) (lf 4362592303) (lf 893029) (lf 131951865233436)) (node (lf 7046897705) (lf 6241755211) (lf 132506990543024) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228639e82810fcd 0x228e140828b0fbd 0x228c398827f0e6d 0x176c2ee884e9147) (w 0xe841d3858a914b 0x22a61f083b2914f 0x22ae21b83d90865 0x22b644285df0fd5)) (q (w 0x22b42ed85e90fdd 0x22be042825a915b 0xe72458c27d0739 0x13941d948b38516) (w 0x22de2cf865c916b 0x22e61bf837d0fb5 0x155a45dc3170739 0x5da45ec18f0a8a))) (q (q (w 0x176c35848bf8702 0xdf418682ea9183 0x23160ea858c9187 0x10d4463c4071151) (w 0x113c22a83b29193 0x10a41f28034889f 0x23360ec82589197 0x155a467c2150699)) (q (w 0x9fc1ce48d18872 0x23561ac877e91a7 0x235e3fc838b0f21 0x23662ec85e11109) (w 0x96a464c8c9086d 0x62c39e48db843e 0xafc00948dd831e 0x1c9437a48df8382)))) (q (q (q (w 0xf742cb85b48deb 0x238e1ad839691c3 0x1acc472c59f0cc5 0x23a607d817691cf) (w 0x23ae11e82410d25 0x23b64158523106d 0x159c2b4848f118d 0xe6a477c50d0a16)) (q (w 0xdbc40848f18702 0x115c2b548f3906e 0x23de3de801291eb 0xe6a47cc31d0259) (w 0x118c2b548fb86f6 0x1e64362879091fb 0x1d54362875a91ff 0xe0e1c1878e9203))) (q (q (w 0x240e0a3814b0025 0x241640886c5102d 0x240a483c6b910ed 0x4a484c14d0f62) (w 0x1ecc00947d98fb2 0x24363e080129217 0xeca3d8c7b10025 0x14d4298890f88a2)) (q (w 0x10ba488c5670ad6 0x148448749138792 0x14d42258568921f 0x244427884eb0766) (w 0x14d429883b2922b 0x14ac1f9850c922f 0x22d626d88b49233 0x209c48dc44b0765))))) (q (q (q (q (w 0x1e9c2a48868923b 0x1e542a4884a923f 0x1e442a488289243 0x152c2a387969247) (w 0x198443a49219242 0x15a44638506924b 0xe1c3c849278a46 0x36408f492986f6)) (q (w 0x1ebe3d780129257 0x20a43ff830d10cd 0x24be29583b2925b 0x20043ff84cf1019) (w 0x20ac18688749263 0x147c1d949339002 0x24de3398684926b 0x1ba415786cf0df1))) (q (q (w 0x1be63de81d28d9f 0x1bb237fc6ff0755 0x143236ac1c50daa 0xdf43c646ed87f2) (w 0x24e606e850a8f7b 0x24ee2a485410f31 0x20aa49ec3890fbd 0x148c285493f873e)) (q (w 0x1e8423189169283 0x1acc41a49438f4e 0x1afc3d249458d72 0x1afc43349478f22) (w 0x1aec36188349293 0x1e6435e87a49297 0x20ac35e8834929b 0x1b1435f8874929f)))) (q (q (q (w 0x57c07b494f929e 0x1e2a0afc2df093e 0x15243f2495182ee 0x19c05149538f16) (w 0xeca4aac435085e 0x255e2b4842f0812 0xe1c3ee49598896 0xe143c7495b8f16)) (q (w 0x1e521c2c95b071a 0x152c3c5495d8846 0xfe4283495f8fc6 0x1e842ec879e92c3) (w 0x25960f3827292c7 0x259e3ce85e70f29 0x25a63ca85e30f3d 0x25ae1ad83590f09))) (q (q (w 0x1dea4b6c6730d61 0x1fd24b7c81906b2 0x1e2a4b8c76d06ca 0x1f7a4b9c79106fe) (w 0x25ce4b98381071a 0x25d63d2854b10ad 0x25de3d2854910cd 0x4a4aec17712b9)) (q (w 0x12cc41447ab8f56 0x212c2f3885e92f3 0x1ee63dc801292f7 0x24ec42d85450f2d) (w 0x21b42a2879c92fb 0x1e8c2b7879e92ff 0x260e2b7886e9303 0x26164c0854510e6)))))) (q (q (q (q (q (w 0x1e224c3c2d501ed 0x9ba4c4c7c10a8a 0x263604f898b8452 0x7ba4c7c38d04b9) (w 0xf8c2da41ef837a 0x22324c8c5ff0bfa 0x1dea4c9c5e10bb6 0x265640c879d027a)) (q (w 0x265e1f083e70c01 0x266644685e50fdd 0x26642ef85d90fd9 0x1f9426787f29333) (w 0x1f9c2f2886e9337 0x267e3108660933b 0xe624d0c3cd0869 0x1a8445849a386ca))) (q (q (w 0x11cc28849a58d5e 0x109c2fd49a787de 0xd3406f82c29353 0xaa419c49ab8692) (w 0x183a4d7c35d135b 0x26ce2b789b18d4e 0x17e02f80650171 0x1a9c4dac5c50b79)) (q (w 0x11e426349b78d56 0x7340e883269373 0x144425f84369377 0x26f62a285430f2a) (w 0x26924dfc2090539 0x22d426349c1833e 0x14441f9842d1387 0x1cb24e2c483021e)))) (q (q (q (w 0x28404d878b134a 0x2726239860c938f 0x1a9c1e58113098e 0x22d432587a30c42) (w 0x271c0cf872c9397 0x15142a187950136 0x273626a8660938f 0xfcc4e589cf8e9a)) (q (w 0x1e5435083cb086e 0x192c3d186210a86 0x171434049d18a8a 0x10d422987a113a7) (w 0x144c29483b3077a 0xfcc00984830a16 0x274448189bd07f2 0x1e544c486a70d42))) (q (q (w 0x192c3d186210a86 0x273a4dec54512fa 0x1a841fc8013138a 0x273e2a285430f2a) (w 0x273c4e8c9c90a21 0x1e8c31086a71206 0x27424eac5450c96 0x192c3d186210d4e)) (q (w 0x170c2ff87a093a3 0x9742dd82750502 0x10a435786ab0d4e 0x183a4ebc07f07de) (w 0x5343c789d98552 0x1cb40ec89d713a2 0x2754050809b0f16 0x1e544c486a7137a))))) (q (q (q (q (w 0x25fc329878d0a86 0x192c3d186210c9e 0x14fa4dec54512fa 0x131c2838497081e) (w 0xa4217860d08e6 0x1a9c03180a30796 0x1a9c4ec453f92fa 0x28404d853e93ab)) (q (w 0x53c4c480630026 0x192c3d189d50f1e 0x14fe4be86530f1a 0x54400983cb086d) (w 0x26244e8814f0a7e 0x1e8c31089d50f1e 0x25f4329878d0c96 0x64c2ac453f8f4e))) (q (q (w 0x10d43a6843909aa 0x1e5435083cb1396 0x156628e85450a86 0x273a4e5c2a10c1d) (w 0x275a4e7c009029e 0x27463c5872d03b2 0x10d24ebc20f07d9 0x192c44349db8872)) (q (w 0x192443249dd8c9e 0x27764ee885f13bf 0xd2a4f0c6a111c9 0x1a1a4f1c2d105b2) (w 0x87c12f49e586ba 0x8b24f3c6af0d56 0xd2c1a889e9847a 0xd4403289e893d7)))) (q (q (q (w 0x1c9436349e98696 0x27b60e280050dc6 0x197a4f7c2190442 0x27bc12f49f18b3a) (w 0x5fc4d2882a93e7 0x1de4486809b0e7a 0x152c0a6814f109a 0x205c4f480630f32)) (q (w 0x94403f87c113ce 0x26c00949f58542 0x26243ca872d029e 0x150c3c7835100c6) (w 0x544f749f78a8a 0x18c12887930146 0x85415081b906a2 0x27ee2a2878e93f3))) (q (q (w 0x9ec4fd879b13f1 0x97410a89f70152 0x279c15582a504be 0xa8403f86af0d56) (w 0x27d42a287a30a8a 0x21bc2a2879e8153 0x25f2054c0a904f7 0x1e92054c0a90c96)) (q (w 0x2a417549f58c42 0x273c4fd40a98d5e 0x188400989d50a7e 0x1e8c050809f137a) (w 0x1e9c3cf878b0f4a 0x26242a185450f2a 0x14fe4be864b0c8a 0xbba4dec3530695))))))) (q (q (q (q (q (q (w 0x53c4e2875b01f6 0x273e2a5884d0d5e 0x273c4ecc9d9102d 0x2134050809f121a) (w 0x21d4439854b0c42 0x14fc43b87e70f32 0x25f4322864b130a 0x21c2054c0a90d4e)) (q (w 0x8f44db85d70bfe 0xd2c1a8821504c6 0x26c415082a9102e 0x21bc28883f30852) (w 0x21dc32288750c42 0x284486848310e6 0x1e642a5884d013e 0x192c4c2853f0fce))) (q (q (w 0x26c605481d912fa 0x53c3bc89af102d 0x26c409c89af9206 0x2134050809f121a) (w 0x1f9c3cc88730a96 0x192c4c2853f10ee 0x2a40ec897d1312 0xbb2054c6af0d4e)) (q (w 0x1abc3538611095a 0x25f4327897e895b 0x194c3c640a98152 0x25f42a280a90a7f) (w 0x2004329897c9363 0x27ca054c0a91362 0x205c0a78013002a 0x1abc35582a90556)))) (q (q (q (w 0x21ac41d87bf00fe 0x1a9c30780630f82 0x1a9c4d7890c9363 0x26be09c87c10d5e) (w 0x2843f381d91361 0x21342b78063135e 0x27a440b49af8a96 0x1a9c30782a10552)) (q (w 0x1f06437856f0f82 0x1f04050809f1219 0x152c42689af138a 0xc1c188875b0f32) (w 0x21b44398621061e 0x193c325880110ea 0x21bc4be86530c8a 0x3da183c0a910ee))) (q (q (w 0x15143c847c18936 0xc1c054830d135f 0x26c61f4804a8153 0x22244dbc64f10cd) (w 0x190c322885e939f 0x1e924e7c9cf13e7 0xc1c2a2897d0c8a 0x9f412e40a98152)) (q (w 0x2244186882e93ef 0x27d64fa87a693f3 0x21924fdc3ef0b75 0x219a4fec6410c8a) (w 0x27f444d89ff8c96 0x1ffc32688649403 0x194c325880a9407 0x14fc4be4a039406))))) (q (q (q (q (w 0x2a618385450152 0xc1e36486c70009 0x280229fc3d907a1 0xbbc17883110552) (w 0x1b262b785bc8d8f 0x1a1a4e6c3111399 0x18843424a058b8a 0x28260188434940f)) (q (w 0xbba505c6210c21 0x14fc2194a0d8622 0x8ec117453f886e 0x28464968398941f) (w 0x283e1398a0f04e1 0xbb2509c2750735 0xd4c1cc4a158542 0x286613a839c942f))) (q (q (w 0x6fc1394a1b84e2 0x1d92507ca0f037a 0x170250ec30b061a 0x6f40f64a1f8ade) (w 0x208410f87f283db 0x1f6c18687de9443 0xd2c1a986849447 0x144c4e586a70d42)) (q (w 0x27224e5c6a70a16 0x191443a86210d4e 0x1f9a512c64b10e6 0xbc0b78273010a) (w 0xc444924a2781f2 0x131c26488b50eb6 0x200435786a1144e 0xf2c32288750ca6)))) (q (q (q (w 0x1cf40bf854b109a 0x8542e2887108b6 0x1aac35385c10b76 0x21cc32288750c42) (w 0x10dc1f784350c96 0xfcc2a5884d0796 0x1de448683cb086e 0x4e40a7814d02a2)) (q (w 0x191443a86211396 0x2134512864b10e6 0x1e6431089d90a96 0x21bc400887510e6) (w 0x194c05486a710ee 0x25fc32589850c8a 0x1562492c97d0c9e 0x1da41e5843707e6))) (q (q (w 0x53c0a681510026 0x183c154878f1396 0x150c3ca89890d4e 0x1e9431086530f1a) (w 0x192c2a287a30c8a 0x1e943d186211392 0x261449285450f4e 0x1914327864b12fe)) (q (w 0x2a635380a912fa 0x4a2acc4530765 0xcf2492c02901b2 0x276635786a70552) (w 0x20aa512c1d904bd 0x152c3cc4a278732 0x18842564a29909a 0x28ae0ec825c895b)))))) (q (q (q (q (q (w 0x2702516c30d0739 0x15143ca49c1861a 0x1a42514ca290a86 0xd641cc4a2f8c3e) (w 0x28ce35786a11463 0xbaa51ac8b50269 0xd4c34a4a378552 0x1d342a2875a9473)) (q (w 0x28f618687909477 0x191449985450f4a 0x1e3251fc2e712fa 0x184a520c8010a8a) (w 0x19442bb4a438552 0x149c49745778c9a 0x1442522c507125f 0x2892523c14f0906))) (q (q (w 0x1e42512c6af0d56 0x4a4e3c545138e 0xf842634a499312 0xecc1de842f1497) (w 0x74431d88ea949b 0x53c293822f149f 0x18ea528c5110a0e 0x7444758a538932)) (q (w 0x53c06c822f098e 0x2956241864b0c8a 0x1a9c2a285c10f3d 0x193c4bf89850d56) (w 0x21ba52bc97d0c96 0x1aac3538a570b82 0x192c327897f130a 0x29441f78a5792fa)))) (q (q (q (w 0x19144c480a9042a 0x29464be84830c96 0x1e643bc817d127d 0x1e2a49fc6a11266) (w 0x24fc2a2878d1456 0x1aac05180c304ea 0x25fc32286530d5e 0xd4c214807f0c9e)) (q (w 0xd4406d84c707d2 0x1ec29383b3085a 0x14bc0d683f306da 0x28a44e28a3b0152) (w 0x53c2858a51069a 0x29664be8a490906 0x1e943d08a3f11c9 0x194c35085450f1a))) (q (q (w 0x25f4327897f0c8a 0x23b446e839894b7 0x27452d89330f32 0x13241f385fb14b2) (w 0xd4c34783b3098e 0xd441a6852701b6 0x1abc350814f0a16 0x191432980a90cfe)) (q (w 0x2924528897d0906 0x28a4216842907e6 0x14bc481850a94a3 0x296607d82ec9207) (w 0x43c2634a5b8622 0xaa41764a5d916a 0x1e42530c31114bf 0x1e3c18881971466))))) (q (q (q (q (w 0x1e343d287690e5a 0x25f432286530a8a 0x27405489891206 0xaa452d49039452) (w 0x21cc3cc8a33902e 0x240c52dc80110ea 0x194c322864b1476 0x279a481c6af12fa)) (q (w 0x240c3c549e783b2 0x1e7c3c6878f13ce 0x297451d8a5b0a8a 0x1abc1f9842d14a2) (w 0x192c32286531452 0x120c03f864f12fe 0x2932481ca4912fa 0x141c06c85270a56))) (q (q (w 0x292424189030a22 0x240e514897d0152 0x10bc293852b1151 0x279c3c54a4d8a0e) (w 0x15143cf878d0f1e 0x296e3578a5b14a3 0x744169822d0699 0x140c52d89eb0586)) (q (w 0x192c32286531312 0x296e4be864f12fe 0xd244d582d70d29 0x1e9418889c69357) (w 0x20aa4e3c7990f1a 0x1f9c39e893f04fa 0x26c1a989c70a8a 0x8b249fca290142)))) (q (q (q (w 0x271e34b89ab0482 0x194c4c4814d127e 0x296c285864b0c8a 0x29341f988b51476) (w 0x28a405080a90796 0x12e403f89030012 0x28cc439493f92fa 0x1abc2a2880110ea)) (q (w 0x1e7c4e8878c9467 0x261432286531466 0x26c325864f12fe 0xfcc45a8a3b127e) (w 0x28405483cb149a 0x25f425c89031452 0x205c4f387e6927f 0x2746528886f1002))) (q (q (w 0x1e343d18a430f1d 0x290c40b4a338d4e 0x28cc2a2880110e6 0x184a519c9850d4e) (w 0xdb40e94a4d8d4e 0x27bc1a481f506d2 0x170c51741f5842a 0x7d45124a2f8c1a)) (q (w 0x293415082a50556 0x21bc40088730fce 0x15143df883b10d6 0x544c289890152) (w 0x24fc26384731466 0x240c05080290796 0x193c4bf807f1452 0x7d64be86530c96)))))))) (q (q (q (q (q (q (q (w 0x1e42152ca4f0459 0x1cb43c5886b9382 0x7d43cc878d0f4a 0x28a4481809b0142) (w 0x7d64be86450ca6 0xd34481c3690585 0x14442398a3313d2 0x18c032809f00ce)) (q (w 0x262405481f5001a 0x25fc32586531452 0x26aa0fac97d0c9e 0x13fc4f582a51206) (w 0x11e421b83f90a0a 0x191432984bf0906 0x292c21a49038c96 0x149c06d83b3077a))) (q (q (w 0x24641a8850b0586 0x175249fc64b0ca6 0x18ec1d9869108a6 0x128c08980f2930b) (w 0x21ac39649ab898e 0x2692435c5450f4a 0x1e6439e882b030a 0x15143c5486b90d6)) (q (w 0x28fc43549c18fce 0x1cf2435c97d0c8a 0x21ac51d49e9810a 0x175422d89ab116a) (w 0x10dc1f989850d22 0x192c0fa83cb086a 0x29040548a290c8a 0xbba435c97d0ca6)))) (q (q (q (w 0x21ac24c84c701f2 0xfcc2818985147e 0x29241e58437086a 0xdb4116893f029e) (w 0x1914357836f06d2 0x194c52081d90c96 0x240c327897f1382 0x25f44c48a2903ea)) (q (w 0x53c285486b8152 0xecc5248527127f 0x10d41f983bd0796 0x28a44be80a90866) (w 0x44c52449ab83ea 0x109c45a8a5d098e 0x28ce514897d07e6 0x10dc0a783cb1491))) (q (q (w 0x7d4514897d0a22 0xd3429382a4947f 0x140c4e34a4b8a16 0x194c4358a3f1496) (w 0x7d4481864b0c8a 0x2a44be89891452 0x271e1fc851090d7 0x2a4481886b02a2)) (q (w 0x7d4514898912fa 0xef4497896090d7 0x240e1fc8437097e 0x10dc28383bd125d) (w 0x1abc363878e947f 0x1b1c2a289e88d8f 0x28ec26389d101f2 0x10d451988c708aa))))) (q (q (q (q (w 0x24ec29383b3077a 0x194c52081d91206 0x21ac327897f1382 0x25f40fa8a3f07e6) (w 0x2762363ca290152 0x21cc40b893b843e 0x1e8c49d878e92ff 0x142c09c897f0a8a)) (q (w 0x194c520864b0d8e 0x21ac4e0827b12fa 0x7340e7898484f7 0x13fc1d988cb03da) (w 0x10dc21a8a4907e6 0x130c25f848308f2 0x193c322865304f6 0x28a40fa89030c96))) (q (q (w 0x1a4213dc0a912fa 0x1754363c69705c2 0x21ae1d98453130a 0x18ec13782470d21) (w 0x10d443581d1149e 0x12fc23c84ff10d7 0x232e1f9864b0c8a 0x19141d983bd10d5)) (q (w 0x91c137486b8c96 0x90c137493b8482 0x24ec34b897f847a 0x283c1a18272930b) (w 0x131c06c8a49005e 0x240c34b86910932 0x2a44be8a2903ea 0x131a4e0c50b04f6)))) (q (q (q (w 0xd0c01786950932 0x9c452a822f1492 0x27042ea85f704de 0x142c4818989084e) (w 0x28a41f9886b1196 0x7d413d898512fa 0x804137486b8152 0x8bc4e8c1f11383)) (q (w 0x10d44d583cb141e 0x194c4c4898510d6 0x9ec46589030c9e 0x2a44be8a2903ea) (w 0x80401781f090d7 0x295a481c26f04e6 0x231c2638903042a 0x149c1d983bd086a))) (q (q (w 0xfbc1f988cb10d6 0x7d432786531312 0x9ec054897d1452 0x10dc25f8a3e84f7) (w 0x25f451481f504f6 0x1a413940a98152 0x16ea13dca0f03eb 0x11cc309486b8b86)) (q (w 0x149c23e85069197 0x141c30a86909207 0x240c1d9852b0822 0x25f624984869207) (w 0x17524c4c4530869 0xa4c13849ab8bee 0x273c2b78a0093b3 0x28a64e4850a93d3)))))) (q (q (q (q (q (w 0x1702519c5a70bf5 0xe6a51dc6ab0d4e 0x127434b4a3f86a6 0x28ee1f78a3a9483) (w 0x15ac487c51f121d 0x115c2b14a498ace 0x29362ce86629497 0x27aa527ca170695)) (q (w 0x22ca4f5c351037e 0x1a52528c6af0d42 0xf741094a558c62 0x9f43a14a5787be) (w 0x134c3314a5b8fde 0x296e4518a5a94c7 0x197a532c2150b7d 0x29a634a8a678c3e))) (q (q (w 0xeca535c3111069 0x135c26e8a6d87e6 0x29c62a5879094df 0x26bc4154a73904e) (w 0x29d62408510935f 0x247253bc3c9086d 0x158a48ec82708a2 0xef425b83b30a42)) (q (w 0x11e448e842f08f2 0x14841d94a79904e 0x135c28f856294f7 0x29fe290850694fb) (w 0x1dca540c6531245 0x147c2834a8386ba 0x2a1e2cf865e950b 0x2a1620d8a851239)))) (q (q (q (w 0x26ba544c4970765 0x29fc1d94a85950a 0x26bc21783bd14fa 0x10c253fc923150a) (w 0x29ca542c02b0066 0xef42174a7f94fe 0x29fc53c89229517 0xeca53cc9af14e2)) (q (w 0x20ac53ec3f314fa 0x109c1de87910a8a 0x7ca53fca791246 0x29fc53941f393a2) (w 0x29fe327892293a3 0xfb421484650149 0x274449180a909ba 0x8141038a7900ce))) (q (q (w 0x1ecc5408a7f03e2 0x209c2148a7c94ff 0x248c2a2854b1056 0x29f653f879114f2) (w 0x147c26380d90a15 0x120c21a891d09ae 0x15142a5882b104e 0x29f44e889230f22)) (q (w 0x7ca53fc7b30026 0x2a0449187b30c9e 0x29e453f806d14fa 0x247426b89b883e7) (w 0x7cc01789d11246 0x274421a80a90836 0x7ce53981f30056 0x109c1de89350ac5))))) (q (q (q (q (w 0x24724dcc3f30976 0x26e4263843509ae 0x2a43c8854b104e 0x10d423c891c9373) (w 0x26e425f80a9104e 0x8342da44bf94e2 0x248a4dcc5fb0bfe 0x13741d944bf897e)) (q (w 0x283253cc4d713a3 0x115c2ff4a7d8d5e 0x2a0627783b294ff 0x1832546c3db0765) (w 0x29e42634a8f8c42 0x10b427f89231523 0x20b2549c3f3097e 0x38c2854a95943e))) (q (q (w 0x158c53c8922952f 0x12fc21483f31526 0x73419444bf935e 0x2a66204850a9527) (w 0x2a6e2fd85c30d01 0x2a7620484ff1521 0x247225fc4bf14e5 0x11e425c856314e2)) (q (w 0x26bc49184bf0a0e 0x24742488a90953f 0x10bc54f80a9081e 0x248c53884bf104e) (w 0x2a8628f8a7a897f 0xd4c1ae834b1021 0x248c1de8aa09547 0x29c625f8a71104e)))) (q (q (q (w 0x29c42b184bb1245 0x103c49a4a71897e 0x12fc53883d9153e 0xfcc21844bf935e) (w 0x28be51785ba935f 0x2042538c1d914f9 0x140c31089cb13aa 0x153c25f84c311da)) (q (w 0x20d432987f90152 0x193c416856f0c8a 0x1d524e5c64b1066 0x3644858a710226) (w 0x3e41fc89cb0a16 0x194c3fc84bf0986 0x193c4168645106a 0x157c2174a7d905e))) (q (q (w 0x2a45248a7d0a0e 0x12fc25e84c3098a 0x27c4924a7394e6 0x6a2492c4370a22) (w 0x9ec485814d0226 0x142c22c842901b2 0xfe441789cb0ac6 0x152c4138a49124a)) (q (w 0x12f453987df0f22 0x1ecc05484c50986 0x1a1a0f9c4bf03e6 0x248a13dc6a70d42) (w 0x114448d41f383e6 0x12fe22b842e897b 0x27b2262c61f0cc1 0x18fa3d9c2a3054e))))))) (q (q (q (q (q (q (w 0x4a31fc68d05c2 0x118c1d941c7838e 0x248e1f183b29237 0x24962b5840f0acd) (w 0xd424e5c28104b9 0xf842b34a738576 0x12643484a7d8ad2 0x1f8c2a387e4953f)) (q (w 0x2a9e3148690954b 0xe72554c1d910bd 0xf42555c6af0d42 0x1141d94a5794ae) (w 0x1adc3628836808b 0x2abe2238556955b 0x2ac6354869d0731 0x712559c5230d29))) (q (q (w 0x182616586090d9e 0x54a367ca990a21 0x5ca54cc0df0682 0xce255ac54901fa) (w 0xfea55bc38706b6 0x2ae6285850700d6 0x18ea4d1c6b91345 0xe6255dc2d70c32)) (q (w 0x6942374abd8d7e 0xec41d785630ace 0x2b0620a85d6957f 0x184a561c6c30d61) (w 0x16ea19ac5c1066a 0x2b1633a85d90b8a 0x2b1e27884eb0765 0x246a540c4e91501)))) (q (q (q (w 0x91c560491b88ba 0xd22560c6010bf6 0x5d2564c2d705c2 0x4f40b94acb810e) (w 0x13543314387870e 0x9ca567c59f159b 0x18c21949c19382 0x228c1ce4ad180d6)) (q (w 0x2b5607f84b295a7 0x21c0bb4ad78e9e 0x2b6e04388be95b3 0x2ad256ec1090965) (w 0x4240b94adf8312 0x13542a94ae18716 0x2b962ce858a95c7 0x7ba573c5130aa5))) (q (q (w 0x14742a94ae98402 0x1c1638283aa95d7 0x1f6a576c6770d61 0x22dc3f74aef8716) (w 0x2bc62cf858a916f 0x155a52cc38b14b1 0x4244a84af3831a 0x1cc43c58973010e)) (q (w 0x1f8c2b3817b034e 0x22de45b87ea95eb 0x154a57bc9a30ed9 0xb42174af9833a) (w 0x2bf622b8afb8866 0x2bfe2178afb07a1 0x12ca580c4df0ac5 0x2c163a78b0381fa))))) (q (q (q (q (w 0x141a583c4c909e6 0xcda584c4150816 0xedc2574b0b86b6 0x10542088562961b) (w 0x2c461c5878a961f 0x1f7a589c1a70e9d 0x266c2a94b15831e 0x2c660ce8556962f)) (q (w 0x2a9a58dc0fb02e5 0x1b043fa87e7122e 0x21c3c54b1d8d6a 0x1c0e38183aa963f) (w 0xc5c590c1910731 0x167c35d865c9647 0x16440fd85a2964b 0x21c21045a38b16))) (q (q (w 0x2b9657285fa964f 0x1442594c4c90aa5 0xedc2c54b2b82a2 0x2bbe577878a965b) (w 0x1f6a597c5310d21 0xedc56e4b318212 0x125c2b54b338f16 0x2c543c54b358ad2)) (q (w 0x2cde2d285fa962b 0x2af259cc6b50d61 0xc2c1ce4b3b862e 0x2cfe565878a967b) (w 0x2c7658e86bb0fe5 0x261a5a0c0870e61 0x70c2ba498781aa 0x7ae0de81ea8aeb)))) (q (q (q (w 0xb0a2bcc1c30af1 0x6fc11542c38382 0x8be0df822e8457 0x7c2116c1bf0459) (w 0x70416041f1837a 0x70e0e185768583 0x2c422bbc49d0c7d 0x6dc111463f8712)) (q (w 0x16862be85a08447 0x22f2312c5810c49 0xe8c1f848bd8d8a 0x189e2c0862687e3) (w 0xab2157c1b9055d 0x6d40ed42ad8372 0x15fe2bf85c683b7 0xeea23bc3a508ed))) (q (q (w 0x6ec2b843bb8742 0x15ce0dd85728ae3 0x238a2e3c6bd1399 0xd9455148e386f6) (w 0x2a8e3608aae939b 0x1822557c533157d 0x6dc4f746098b02 0x2afe1c582ec93df)) (q (w 0x154a588c5410965 0x19dc55b4b438d8a 0x2d162a18556956f 0x5ca5a3c54b1595) (w 0xeb44ac4b498a8a 0x2d2e35c896c92b3 0x2b3a152c1bf0549 0x134456a4acf8d7a)))))) (q (q (q (q (q (w 0x2c1e2a48b06969b 0x25424bcc1f312f1 0x24844ae4b4f92a6 0x1b46368800492bb) (w 0x12369c6d30009 0x1b3400246cb8d96 0x1b3637181c4800b 0x712371c6e50389)) (q (w 0x1ba40e246e58dce 0x71637581c48dcf 0x15321d5c7010755 0x1c9438a454d8e22) (w 0x1b7e39286de8dd3 0x1b2a375c7270ded 0x1c9c37146cb8e4e 0xeae39383aa8dc7))) (q (q (w 0x1236cc7230db1 0x1c8c37240058e46 0x1b9e38e86e68dcb 0x1c3a36dc7130db5) (w 0x1c4c36846f78e26 0x1c0638987028da3 0x1b4a2a6c7130a99 0x6f400946d38dfa)) (q (w 0x72e0e58012837b 0x4a0d9c1b30025 0x70400941bf837e 0x7260e480128383) (w 0x4a37ec7b70025 0x1e2400947038f86 0x1c463e380128e1f 0x4a389c7d30025)))) (q (q (q (w 0x1dac00947158f9e 0x1c8e3eb80128e3b 0x4a392c7cb0025 0x2c0e940138e5e) (w 0x3e00781d28017 0x15c2008c01103a5 0xe9c2b941d3874e 0x74e2bd81d28ae3)) (q (w 0x23822b8c57b0ae1 0x124c55d4573840e 0x1cbe20889aa8e4f 0x2b823b5c6b911c5) (w 0x6e430447898a92 0x1ede0c68b468c13 0x2c323e1c54915b9 0x178435847c78a8e))) (q (q (w 0x7342da86008f97 0x26e43e7c5d7048e 0x3c00581c08fa7 0x1bde37b86fa8faf) (w 0x27aa470c0690459 0x23ea471c00d01c2 0x21c5a749ab86b6 0x1bee36886fa9577)) (q (w 0x1e2c56ec1090961 0x2d4607f84b095c3 0x104422e8b1d0fdd 0x2d4e1f98afe963b) (w 0x5ec5118ad30fbd 0x3fc1888a1495a7 0x13ac24c874f0c3a 0x11643f78ad31492))))) (q (q (q (q (w 0x19343ed857508ae 0x19043f9864b0fca 0x3fc50a4ad388fa 0x13ac24c874f0c3a) (w 0x15d456985631446 0x19043f9864b0fca 0x147c23e863f1572 0x18fe32687db0766)) (q (w 0x18fc50ac6bf0fbd 0x26e231fc6410fe6 0x1fd43f78ad38b92 0x1fcc58e86b30d76) (w 0x1ac258ec63f0c82 0x240c55287f50cea 0x1fb42f084070896 0x240e3268aef0c96))) (q (q (w 0x1e2c39881091575 0x1f8c0bd84fb034e 0x240c5a985690ac6 0xec458e852115de) (w 0x19043ed87e50c7e 0x18fe3f5864d0c96 0x1ac2481c109157d 0x178c3584aa59332)) (q (w 0x2c760ba878a9577 0x17ec30082470bad 0x2d5e18b839896ab 0x17525acc0fd070d) (w 0x2d7634a8b5b8496 0x25c41cd4b2f965e 0x10825b0c8a316bf 0x2d0621c84691682)))) (q (q (q (w 0x2d8e3a788a31175 0x15a2593c43f164d 0x14dc22f8b65834a 0x2da6032822c96cf) (w 0x1eaa5b5ca190bfd 0x2db600780110016 0x5da5b7c5a51581 0xd4c55e4b718212)) (q (w 0x5343ee4b738d2e 0x268c1cc876d06b6 0x2dde0c3878a96eb 0x2a925bac31716ea) (w 0x11cc2854b798cea 0x2ad4258813916f7 0x101c2834b7d81fa 0x18fe324863e96ff))) (q (q (w 0x197a5c0c56f0c19 0x170c2ff4b838622 0x2e1e2f08b2c970b 0x19c00383d10869) (w 0x2e2e07e84b09713 0x124c34a4b8d89a6 0x2e461b78694971f 0x2d8e0d18b630fbd)) (q (w 0x6f25c9c5dd0d61 0xc5c4cf4b958056 0x2e663108b24972f 0x16ea0b8c08702e1) (w 0x19e45524b9b8ade 0x18fc3f88b9d8fda 0x2e8633c86b0973f 0x14145688afb0f55))))))))) (q (q (q (q (q (q (q (q (w 0x2e7e4b98b9e9747 0x2cfe09c817b167d 0x1e2c3f685e31681 0x2cfc28683ef0fc6) (w 0x1cc42b38a4b0fc6 0x2e7c49a856308d2 0x19ec3584b3f92e6 0xe625cfc7dd1683)) (q (w 0x1fd4559835316ee 0x142c3ef831716ea 0x2dde0c28ab496eb 0x13ac24c8b750e9d) (w 0xecc4b98b3f091e 0x1eaa59fc7f3126a 0x254c5488a5d0226 0x1d3c18b8a509523))) (q (q (w 0x1fbc39887df1522 0x257c5258459084e 0x5ec283850b00d6 0x254a4afc5630ace) (w 0x254a4afc95f08f2 0xecc59f895f09ae 0x2af24afc7f3126a 0x2bba548c31706b6)) (q (w 0x5da577c95f0c8e 0x2d743484b3f81fa 0x142a5bac63116bb 0x4e42864ba58272) (w 0x1a425d4c3ef174f 0xfbc2834bab8c62 0x3fc25a841f08e6 0x179c1db8af50e9e)))) (q (q (q (w 0x13a42b184390fc6 0x191c3ed86430fd6 0x1e2257ac6450fca 0x2dd43fa4bad8272) (w 0x2bd452588ad12da 0x18fc3f88aef0c86 0xecc4af84e9126a 0x2aee55d87ec926b)) (q (w 0x257c49a864512a5 0x257e0bd8b62926b 0x257a577c2e10c75 0x2bbc34b495f834a) (w 0x7fc2d04aef8d22 0x14ec29e83b283ff 0x168624b8a9e8a7b 0xf642fd4a9f95de))) (q (q (w 0xf8c2fe4af587ba 0xb8c0994b638bfe 0x198c1678624975f 0x102c1fd42cf8cba) (w 0x19740ff86608c4b 0x11da0ffc3ab0e2e 0x1c5e307860d019e 0xffe20283ff0b75)) (q (w 0xe62202c6490fd5 0x14045774bb1831e 0x2ed631089d29767 0x2c925dbc2d70c75) (w 0x19e43f64bb98c3e 0x155a5ddcabb0fe2 0xdb41164bbd8876 0xd0434a4bbf86a2))))) (q (q (q (q (w 0x2b8657087da9783 0x2f0e34a86190695 0xd2a5e2c6491775 0x2ccc3ed4bc7829a) (w 0x266c5e287eb0c9a 0xb0a599cbbb0fca 0xd441a68bc585a6 0x2f2e1a086969793)) (q (w 0x2cce599864b1775 0xb3e380871f059d 0x121a38fc1490699 0x15a25e6c50d01c2) (w 0x2e2c3a74bcf9236 0x2d525c5c4c909e2 0x13c45824bd187ce 0xedc56a4b058992))) (q (q (w 0x192432687eb0fb6 0x2b5626484f10e9e 0x1f7a471c0e311c5 0x25c45914b6196c2) (w 0x6545b049718eda 0x1db6398876d0fbe 0x1f7c3b689711625 0x13c456b476d92be)) (q (w 0x18fc231856b0992 0x265a4afc64d0fb6 0x25c623185631432 0x18fc4b8852515ed) (w 0x19343f98a2302f6 0x1f7c59987e70fe2 0x19243f583b712be 0x2aec33987f10fca)))) (q (q (q (w 0x257e59987e70fea 0x25c618b84c90cc5 0x1cc450ccb1f0845 0x1f9c2b5843908ca) (w 0x1fac1db8ad51666 0x18fc35287e50c92 0x1fd455d86730fe2 0x1fca56acb330fce)) (q (w 0x1fbc59987e70eda 0x159a3b6cad512be 0x24d24afcbcf09ae 0x2b562b1846308ba) (w 0x1fd43f886731575 0x2d523b6c76d0c96 0x2bba55dc3ad0b4e 0x15a449a84110762))) (q (q (w 0x1f9c3b6852314fa 0x17245ce4ad79666 0xec43f8876d15de 0x2bde59987e7126a) (w 0xd2c3c581391595 0xd4c559863b05ae 0x1f9c3ef88a30736 0x1cc43b6817b1666)) (q (w 0x2e4c33d87dd1147 0x2b542b187ef08ca 0x2ccc3f38ad70fe2 0x14323eecaf7075e) (w 0x340708acb87f6 0x1e2a589cab9090e 0x13c43a7817b16fa 0x132459987e715ee)))))) (q (q (q (q (q (w 0x1f763f28ad70fba 0x17743f888a3173d 0x2b543f783af15ae 0x1f7426e856308ca) (w 0x148c59987e715ee 0x1f7659987e70eda 0x2c12451c3030cc5 0x34407b4ad7876e)) (q (w 0x1e2a068c135026e 0x1f9455c84731716 0xeb420d8ad509ba 0x2ccc3f387dd0c7e) (w 0x1fac1db8a1895ab 0x2b543f785dd0c92 0x18fc23287310872 0x158c59987e70fba))) (q (q (w 0x1f9250ccb330fce 0x28663ee8a190c96 0x13743f28ad70f15 0x1f9c3ee863f1432) (w 0x10163ee84051666 0x10123eeca5b0739 0x2ccc3f3876d0a46 0x1db628e8554880b)) (q (w 0xeca50cc3030731 0x88a56ac52d0a52 0x1552111c6e50de2 0x172434846e58876) (w 0x11cc1f78a2e8de3 0x5d2517c50b0a1a 0x16ac1d94ad78272 0x138c26c83b295ef)))) (q (q (q (w 0x13d427683b289b3 0x11cc5d28788960b 0x125c20788a8963f 0x2cce5e685069153) (w 0x2d86056812102ed 0x1a525bec1470a15 0xb0a5c5c63306d2 0x2e4e1a4834d01be)) (q (w 0x4d231ec2e10c79 0xec449a4b9d8082 0x3fc3ed4b9f875e 0xc7e18f83250e9e) (w 0x1a525d2c19d1685 0xfbc5624bcd8496 0x103e20783b297a7 0x2e9a5eac4d11631))) (q (q (w 0x1d405c4bd78a26 0x2f6e2e5869297b3 0x24bc1d985c9154d 0x19045dd4bdd88fa) (w 0x148c2b14405880a 0x10bc1ed8afe9777 0x2c7603f8b1c97bf 0x1bca5f0c3f31665)) (q (w 0x2d42146c28d0dc6 0x2dd41d946f389a2 0x2dd61d88be096a3 0x2eae4978bab0765) (w 0x1fb45f1c6790f95 0xc4013813297cb 0x4e458e4be787a2 0x2fa656a850c963b))))) (q (q (q (q (w 0x190c5f2cbe50fd5 0x841dd4beb8fe2 0x10ca1ddc4b1095e 0x3845d14bed80ca) (w 0x2fbe07580e49747 0x1faa5f8c621126d 0x2c542a94bf38f96 0xa1414486d497eb)) (q (w 0x1fc43278be497ef 0x2fe44cd8bf497f3 0x2a225f5c7e717d6 0x2de43f64bf58812) (w 0x12140a7851096f3 0x2fee20585fa97f3 0x2d522acc44d0ab1 0x2ff61d984530b56))) (q (q (w 0x1f2a5ffc4531515 0xc1a600c7ed0cea 0x16841d94c03819a 0x244e1f98912980b) (w 0xb023e7c40b0f9d 0x2fec5aa4c0785a6 0x1f3e3e789b89813 0x2c5a4dcc2bf06a1)) (q (w 0x1f9c5f5864b0c82 0x142a58bc7e7162a 0x11f434a861d0682 0x26644b64beb8c56) (w 0x19741ea8b109817 0x17b43f087e903fe 0xf5660587f483ff 0xf3421b4c0b8fe2)))) (q (q (q (w 0x303e310865c981b 0x1fd4339864f17e5 0x7fa608c7e50fda 0x1fcc31086511662) (w 0x146428a85830c86 0x1fd460887e7162e 0x19cc5f987f11816 0x7fe3f887f50fda)) (q (w 0x5dc0b980551805 0x129c25583b90c26 0x1fac2b785e10b46 0x1bfc38087190c86) (w 0x7fc267899b099a 0x17b43f68c11094a 0x1ea43f087e91816 0x1f9c58b85190a2a))) (q (q (w 0x7fe3fa87f10ce6 0x1e2a1dcc6390945 0x12145be41ff83fe 0x7fe32481fe8957) (w 0x1fd40ff8c010fd5 0x1456320899a83ff 0x14661d885c915dd 0x19443ed87890f15)) (q (w 0x142c09c864f0fca 0x168e58b851308e6 0x2b820f5c20103d5 0x168c32787e50ca2) (w 0x168c321899a8b47 0x2f942d1c7e70c9e 0x10445ad47018fe2 0x175238cc6950d22))))))) (q (q (q (q (q (q (w 0x192c38047a98762 0x24645d185068fd3 0x2b86208899b87e6 0x187406f8341180d) (w 0x2dc43c54b318a16 0xf0421a807f16b7 0xecc28683f90f56 0x2cc423e84851746)) (q (w 0x1f8c570864d0fb6 0x23443488695080a 0x15d458b85130fce 0x1fa43f281ff0e02) (w 0x288c33045a38b46 0x18a43f9861f0c9a 0x14540ff87010b46 0x2c543f387010fd2))) (q (q (w 0x2cfc3c541ff8fce 0x168e29285688a2b 0x18841e48b6b116d 0x13243f984fb062e) (w 0x102c31f87f10e9e 0x10cc21a83db126a 0x1f8c0ff8b9f097a 0x2c1c3f24701880a)) (q (w 0x10d41da870109be 0x1f8c0ff8b9f097a 0x2cfc3f24701880a 0x1eae3f8863f09ba) (w 0x1f943f4c0fd169d 0x1fca45bc78b09be 0x158c26488b7172e 0x68c3a787df02f6)))) (q (q (q (w 0x1eac5cf84bd0ad2 0x1e2c3a7870100fe 0x15a40bd81a30fbe 0x7fc5cf84bd0ac6) (w 0x14943fa84050fc6 0x2c74284470183fe 0x10bc219817b096e 0x29e429083f30ad2)) (q (w 0x1f8c0ff8b9f097a 0x2f4449a47ab880a 0x1d3a468cb9f097a 0x15a40bd84f3116e) (w 0xfcc219807f0a42 0x288e2908be0916f 0x2e7c3d583d511a2 0x181420287e303fe))) (q (q (w 0x1fc07c89508f57 0xef421a842f153a 0x10143f18b9f097a 0x7fc290893502f6) (w 0x9d45af87de92a3 0x1972570c5ab0c02 0x15bc2c5860d094e 0x2b043f5859d0bc2)) (q (w 0x1fcc31087ed1576 0xf544a887e515c2 0x158c0bd8521126a 0x2e7c25e87ab0ad6) (w 0x1c0420287e303fe 0x14521eac7f50ce6 0x23445bc44a782f6 0xeb43fa84050fc6))))) (q (q (q (q (w 0x7fc1ea87f10c7e 0x158c4a8856a8a2b 0x1f8c5cf84bd0a2a 0x1f6a380c1ff080a) (w 0x10d4326807f16b6 0x1f945528ac107ba 0xf543f8863f0e02 0x14542b1856b02f6)) (q (w 0x10143f18b9f097a 0x19d43f643d583fe 0x2cca1eac7f507aa 0x2a0426f85158a42) (w 0x29e425387e48e03 0x10d403f8ac70e9e 0x158c4cd893507b6 0x12f41ea85230ad2))) (q (q (w 0x7fc20287e3173e 0xf56319867083ff 0x2ae2202c6670d21 0x1eae1d984a7891e) (w 0x1b143ef48d18b92 0x1fa24cdc1ff12a3 0x1f7a3f4c78b010e 0x1fa43f24aa58d72)) (q (w 0x2b8607184868fd3 0x2db414d87e90e61 0x1b0c3f786030486 0x1a44319866f0fbe) (w 0x2ccc3a7840b0d2e 0x137c27984e90c7e 0x15a40bd84ef1502 0x1f8c55287f50a46)))) (q (q (q (w 0x180e4cd87e703fe 0x148c31f88d1153d 0x1d3e50a87f28e63 0x2cca301c1ff0c06) (w 0x2a0426f84e9080e 0x1cc435d87ee8fd3 0xf8431f87e90fe6 0x2a943fa85230c06)) (q (w 0x180e0ff899b0fce 0x1adc3f388b71501 0x1fc45cd87ea8e63 0x1fa61f786410c86) (w 0x13a4291863f17c1 0x1f9c2778a8109be 0x7fc39887f512a2 0x112c540463f8c06))) (q (q (w 0x123c3f485068e63 0x2eac1d985c30fda 0x1adc3f787f5089a 0x22a439887e70d82) (w 0x1a7c34e863f07c2 0x7fc3a7860303fe 0x18fe55287f48c07 0x158c291873183fe)) (q (w 0x180c0ff89510fce 0x7fc4a887e68fd3 0x1fbc36187de8fdb 0x12d23f9c1ff0fe3) (w 0x11cc16c8b6d063e 0x1fac55c8671076e 0x2acc3f285cb0be6 0x18c43228bab0c86)))))) (q (q (q (q (q (w 0x1fcc48d845d08c6 0x180c39887ed0a46 0x7fc3a787e90fc6 0x158c291863e863f) (w 0x1fc231fc9510fce 0x25443f3863f08ae 0x1cc62918a4a8c7f 0x7fc301863f063d)) (q (w 0x1a4433785fa83ff 0x1474342431f8b92 0x1aa435186828c07 0x1d3e10a85bc8c7f) (w 0xecc07a84e5090d 0x1f9e20680788fc7 0x1fa601780dd0379 0x1ff23f5cae70a19))) (q (q (w 0xd323f6c8070bc6 0x14745a147f18452 0x22de18b880c8fe7 0x10da468c21504dd) (w 0x19dc3fb49518a0a 0x281633a8a049337 0xe6a50aca1304dd 0x5043694aa584fe)) (q (w 0xd841cc4b07827e 0x9e436643618626 0x14cc1d94b1584ee 0xb4c1a84b178a6e) (w 0x3c3d74b1d869a 0x14c434b4b318022 0x2d6e0a6834c969f 0x166a5afc5e3100d)))) (q (q (q (w 0x1924464857904ca 0x17942f087db100a 0xf9c1d78807132e 0x2d7e5af87fd07b6) (w 0x7ae015826503d5 0x17642cd88090c02 0x20225b6c8070af2 0x2d7e40385d916be)) (q (w 0x1784402864916d9 0x178c3fe8435100e 0x2b5c2854b6d900e 0x193c27b8497091e) (w 0x1aac3568801031a 0x1694399878d00fe 0x20242f0880516da 0x10d404e8b5f0bb2))) (q (q (w 0x178c3fe85e50fb6 0x2cd44ab4ad7900e 0x1ff45af8a6c96db 0x51c0d44a6d8bc6) (w 0x29b4275848f0a16 0x2745af8b6d0aba 0x17943ed80a10f5e 0x1ff421a842f00ce)) (q (w 0x29b656b88070bc6 0x9aa56bc00b1661 0x2b1c0d44b6d8b2a 0x180e4b5860296f3) (w 0x2cca5bec09904e1 0x9ba5cbc5070972 0x17e41384b9f852e 0x1ccc579878c9747))))) (q (q (q (q (w 0x200426486ab08b6 0x1ff421c869f08ae 0x201c2ec88090bc6 0x16545d14a6d94da) (w 0x2e8e04f843695e7 0x11341d9848f12c1 0x27c21988a916be 0x20242ec880697c3)) (q (w 0x9ca5f0cbe117cb 0x1a525f9c9c103e2 0xfe45f04c0185a6 0x1f6c2f2880697c3) (w 0x2c0c3a84be197c2 0x132453c8ac70ffe 0x2c0e53683b50d56 0xeca601c03304e5))) (q (q (w 0x2c0c3c645158a2a 0x145424285069607 0x2c0c1d883f30a42 0xf343d783c916be) (w 0x29b440385e1100a 0x125c53d451597c2 0x2c0e575880e94f7 0x9b62cb85f504d9)) (q (w 0x6bc02582d90259 0x180414a82971662 0x1a542e5822f04da 0x60c3a88b030b42) (w 0x24ac3c6876f15be 0x13242858139028e 0x1f6c35586ad0d3e 0x1ffc2ec88090bca)))) (q (q (q (w 0x20141e687af0792 0x20045f088070bc2 0x29b4213842d0a2a 0xecc24784990936) (w 0x123c49f8b5f07e6 0x1ebc5af83f30766 0x201c2f08805079a 0x141a025cbe114da)) (q (w 0x12c136c50d01c2 0x178440283cd0f5e 0x12e5f08a6d100e 0x22a44978b6f09ed) (w 0x2d7c28a804b092e 0x20141e485d91012 0x12e53688070bc2 0x1fb224dc29704e1))) (q (q (w 0x123c285404b8096 0x187432a4515892e 0xebc27e47db8aea 0x2f0c28544f989f2) (w 0x13f6297814d06de 0x1e32495c4590ad1 0x2b7e3fc8a6d831e 0xd2a581c1830f19)) (q (w 0x14944954b31857e 0x2d7e0bd8adf1002 0x10cc21a84091519 0x2dbe1ed8a7a951b) (w 0x1e345af817d0edd 0x2b1c5b7895896bf 0x24ac59a8b5f0ea2 0x200422c817b0ad6)))))))) (q (q (q (q (q (q (q (w 0x2d9c563495995be 0xdbc0a2816695bf 0x2dbe04e827096bf 0x7c25f0c59903e1) (w 0x25c3d74c07840e 0x7841354c0b8136 0xd3406f83489823 0x305612185fe9827)) (q (w 0x5940b3824900f1 0x30661df83b2982f 0x124c31d4c1b9232 0x1a841cc4c1d8c2a) (w 0x21ac54f4c1f8d5e 0x65e0cb876890d7 0x142a610c21f0b79 0x1aac5174c23925e))) (q (q (w 0xd943b44c258d4e 0x30a65e887ce984f 0xb0a615c453085d 0x8542e04c2d85ae) (w 0xa444c84c2f84e6 0x101c2364c31839a 0x1a8418583989867 0xb4c1bc4c358d5e)) (q (w 0xd6461a4c378486 0x30e606d81c0986b 0x14442868491081d 0x27b261dc3d9081f) (w 0x8a45e44c3d846a 0x1a8450e8398987f 0x7541784c418d5e 0x6fc0de82729887)))) (q (q (q (w 0x30d60c88c34988b 0x10dc623c3ef0b81 0x312e496839c9893 0x30ee21b8c3b0865) (w 0x1a4a626c27f11f5 0x27b2627c2c305ae 0x163a4f6c3a70af6 0x15bc2c6458f83b2)) (q (w 0xd6c3d84c5183b2 0x30e40df87d906a2 0x18f6346863c98a7 0x184a62ac21f066d) (w 0x4ca4d3c5c1134e 0x9fc12d4c578416 0x2efe5df834a98b3 0x2cac24384910a19))) (q (q (w 0x31761f785be98b7 0x121a256c2a90959 0x7644364c5f8922 0x318e18b875898c3) (w 0x308a4c4c3c11311 0x10d2632c3b308fa 0x319e2298b5507ba 0xebc2938b8f1845)) (q (w 0x15ac29984bc971f 0x283607f8a0c98d3 0x298a635c6a71701 0xf741e84a638d42) (w 0x31be1ed83d098db 0x31c635786a11175 0x2bb2639c5ab0bf5 0x24c3964aed8d6a))))) (q (q (q (q (w 0x21439c40898112 0x2482044c0890f2a 0x1fe263ac0a909be 0x2ef245cc8b9127a) (w 0x24c0bb493d8d82 0x3186630880098ef 0x31e643b83650ef1 0x20ac3c8818d0e6d)) (q (w 0x1e8409e877e98f7 0x1b0c44c4c7d903a 0x2c2e33b8b0a98ff 0x320641380930f21) (w 0x320e007800b0e25 0x3216007800b0f61 0x44007800b0e1d 0xe0e1c1878c990f))) (q (q (w 0x2c0df81bd04d5 0x53c3874c89801e 0x9ac0318b949917 0x446424b9584de) (w 0x32366098b94990b 0xd32644c0111911 0x323e1128c8d991a 0xe043de4c919912)) (q (w 0x6541cf47bd91ae 0x1a4c24e863a873f 0xbd41a448d78d2e 0x1e3c11d82431927) (w 0xe7c3b44c95990e 0x1a8c648835306d6 0xd421cfc28b190e 0x2543878c97829e)))) (q (q (q (w 0x794137839f0e5a 0xe7e643822504d6 0x1e844c8824b1921 0x9ac0f382f3073e) (w 0x321c1128303192a 0x25cc49487910f1e 0x1ef418e83210632 0x3246008890a873f)) (q (w 0x325611282290016 0x1ef418c831d1926 0xe7c1c0881112e6 0x3c6484c939252) (w 0x53c5ca4c918016 0x90c17b826a9933 0x204464a8c911926 0xc6418e839f0702))) (q (q (w 0xe7e49489730f7a 0x17f430084110bad 0x326e26788289927 0x20a264ec0e30a21) (w 0xd2264fc82d076e 0x80c1354ca185b2 0xdb45c94ca38412 0x2906520863a994b)) (q (w 0x30c25e6cbcd0d21 0x25fc1a64c318b96 0xb446504ca7844a 0x82410182689943) (w 0x18e652086389953 0x1802520c8e51061 0x10fc2114cab9236 0x32be16c8ab2995b)))))) (q (q (q (q (q (w 0x32c628886cf07f5 0x102c53c4cb381c6 0x32de161834a996b 0x1a8c3304cb993c6) (w 0x32f6032834c9977 0x1f9265fc2c306a1 0x1a4a660c7ff0712 0xedc3fe4cc38c52)) (q (w 0x331e20a85d4998b 0xd1a664c3690691 0x3746584ccb8566 0x333e1018270999b) (w 0x1952668c6490fb5 0x104c2b44cd38b36 0x1abc3518ae299ab 0x18fe2e2863e95c7))) (q (q (w 0x335e30e86490ae9 0x1a5266ccb3101c2 0x9c2663c693198e 0x77c5be4cdb83d2) (w 0x8a40df8c8719bb 0x2540de4cdf844a 0x337c137826b0132 0x77c04c826899bf)) (q (w 0x11941d94ce18526 0xbc138445f88be 0xa446434ce38052 0x2d3c48d4ce5852a) (w 0x339e4978696969f 0xda674c14b0a19 0x71200bc3d7002e 0x2b411b80170db6)))) (q (q (q (w 0x26c38740378156 0x1941174237812e 0x73465183d784e2 0x321a36dc2090406) (w 0x4ba675c2990536 0xdbc5ad4ced8086 0xebc48d8aba96b7 0x33c6362839c99df)) (q (w 0x1552679c5a50bf9 0x33d63c8819f0d8a 0x33de31983690d25 0x1ef467cc6c50d61) (w 0x16ac4974cfb8f22 0x2f5267ecb8b0c02 0x1e5c3c8874d0d8a 0x2a43cc86450646))) (q (q (w 0x17cc45489430ce2 0x33ea5eac5ed0872 0x2e9267fc54f0152 0x1e445d2c54f0152) (w 0x33fa680cb050e9a 0x1e8c3ce86790bc2 0x33fe32386410c86 0x6a403482970459)) (q (w 0xc8c4f188fd1942 0x245c27785390ce2 0x33f42fa8cff0f32 0x2e2c67b879f17aa) (w 0x19c25eac67f0c66 0x17ec30086890412 0x250c2778cfd8b5a 0x340e2f6867f122e))))) (q (q (q (q (w 0x3402682c6c50aad 0x132445485fb0b92 0x340c3cc85130b5a 0x33ac67a872c9a03) (w 0x13445d24cf58872 0x19c419287910e9a 0x33f467a85fd0d12 0x1e6432287971a02)) (q (w 0x16b42898d030152 0x19e43238cfa974b 0x1e7c2f086410f46 0x1e5c2a086430f3a) (w 0xdbc0d44cf58c8a 0x18c43388695064a 0x1e6448d84690ace 0x33d62d6860119ea))) (q (q (w 0x1e7a67dc91b0ac5 0x1e6436287a31742 0x17a43188cfb0152 0x1e2c45c87910ce2) (w 0x16b467a8ce50412 0x1e743238641174a 0x1b141cc4cf58c86 0x1e640cc830b19fb)) (q (w 0x1da43c887bd0e9a 0xd4c1b78b051502 0x199c34886950b92 0x2e94323878d19ea) (w 0x34064c0860e99eb 0x2f565ea8cf5190d 0x19ec36287cb0f3d 0x19043ce87a30f22)))) (q (q (q (w 0x191c1c1878f0c86 0x33d62a780a917aa 0x1cb404481d913ed 0x259c36d84690f16) (w 0x1e4432186010f3a 0x191c1c1878d0412 0x1e2e6818a4b0b5a 0x1e2c338863119f5)) (q (w 0x16b467a87991a06 0x3fc52f478b97aa 0xe0c3cb87a30e9a 0x190418183230f1a) (w 0x1e3c33886470c8a 0x232c25149678c66 0x260416f85c90766 0x19ec49786950d22))) (q (q (w 0x17cc34848cb8f46 0x1e8c15488ca93ef 0x16ac32386410f1a 0x18cc321879d12ce) (w 0x2f543c7878b190e 0x2a0448b86f08f17 0x2a467c87909197 0x19f42d588cb0f32)) (q (w 0x1e74337879f0bc2 0x2f543c789290b4a 0x1a3c2fd48cb8f16 0x33fc540879892cf) (w 0x18cc3cf86930b92 0x321a4b3c8a912ce 0x232c3c58967174a 0x67c3628b3c92cf))))))) (q (q (q (q (q (q (w 0x9d4675872d0f22 0x191c300878d0706 0x2c14540874d0f32 0xe0e33386910b92) (w 0x31d43cc819f1a09 0x13242d085591236 0x17dc39687910872 0x2c625d2c38319d6)) (q (w 0x2a43cc87910d8a 0x17245828a810e9a 0x10e42648ba50bfa 0x232c3c58bd50706) (w 0x18cc348438392ce 0x1e7436287ca9197 0x2a449486430f22 0x232c2e48a810f32))) (q (q (w 0x259c1c1879f0cfa 0xe0e5ea878f0f16 0x1da43c8819916ad 0x1a541a983711252) (w 0x2be23c5c6bd0f1e 0x1e4428986bd09a6 0x2c8a3c5c74d0f16 0x24a43b48791128e)) (q (w 0x148c34a835306e2 0x1e943c7878b0f32 0x1e623c5c7970e9a 0x144c2698ab315f2) (w 0x1e943cb8791128e 0x1e2c3a683690d2a 0x6a42b5478b8706 0x14c429c8cab052e)))) (q (q (q (w 0x17b433f8a791286 0x1a411685c90d2a 0x232e34983490696 0xeca4a1caf90f21) (w 0x13544a1496788ce 0xe0c3d28799129a 0xda434a85130e9a 0x1e2e1b4878b1196)) (q (w 0x1a52465c14d0a15 0xf9c2db494386e2 0x116404e8432929b 0x2ab4483882a95f3) (w 0x1d443298758920f 0x20342698750955b 0x2c8e1f185b69633 0x2e9626784d30eb5))) (q (q (w 0x2e943b284d110e9 0x216c26a8758974b 0xebc1d8846e97ab 0x2e945ea886698eb) (w 0x27d44c0860c97ab 0x21bc268875e99d7 0x33fe032826a99eb 0x20d2462c6ad1189)) (q (w 0x326e32386531936 0x23f267fccff04e1 0x222681c3ad158e 0x1e8a682c45708d2) (w 0x81c1384d078c92 0xeb46334d09841a 0x342e2d68c9298cf 0xd4258dc17d1635))))) (q (q (q (q (w 0xedc5884d0d84ce 0x343e35685909623 0xd2c1a682291871 0x1ffc1be88289a23) (w 0x3456289850a9a27 0x2374396819f0f31 0x345e21d87fc91bb 0x23ba68cc06100f5)) (q (w 0x29e42b54d1b8a4a 0x347e09e83389a3b 0x3bc09b4d2186ba 0x349604987fc9a47) (w 0x236a693c6370765 0xc8c69148db8bca 0x137453d4d29960a 0xf9c1f581369a57))) (q (q (w 0x91c3974d2d8b6a 0x18f624e863c8e5f 0x31ea3f3c0610fcd 0xcc5f04c7b91ba) (w 0x5e0fc801697c3 0x1f5a0fcc6b91355 0x114c63947d78022 0x2fc63598bf09357)) (q (w 0x2b72502c6b51409 0x1acc1b04add8a92 0x2dc62a48b7086c3 0x27b249ec5431279) (w 0x1b0437241bb8376 0x27b633e8c208dcb 0x267a5a6c5411699 0x19e45da4c218d66)))) (q (q (q (w 0x2a3624b8a8c976b 0x1fca62cc37f18b1 0x73468547f38332 0x34be35986b09a17) (w 0x2d4a698c6b50d01 0x152c5934b53875a 0x2e362a48b8c964f 0x2d5a699c6b90d09)) (q (w 0x149c5f54d358d7a 0x34de1bf825a97d7 0x2c2a59ec37d1679 0x152459f437b86f6) (w 0x2cfe2ec8b389617 0x5c269cc6bd0aad 0x13a438041718a8e 0x34ee1bf88d28e03))) (q (q (w 0x2daa19ac67b0669 0x19e45174d3d8d7e 0x46c004811c945f 0x4762a086f28237) (w 0x1b922a0c38b16e1 0xafc66c45438a86 0x1bce2f289ec8dcb 0x2a324f6c6bb1769)) (q (w 0x3461f4a8d9152 0x30fe3398d2e976b 0x1db2593c5dd164d 0x67469a46b78d6e) (w 0x2cfe33a8b3e8edb 0x175266cc6c31a75 0x185c5db4d358482 0x1c0048152976f)))))) (q (q (q (q (q (w 0x159622f85649a77 0x208c69fc3651a65 0x2bc62ed8af09a83 0x165e0198597180d) (w 0x350e42c843d0e91 0x3516395843d0ee9 0x9ac67f8241045d 0x35261d685d69a8f)) (q (w 0x352e42c83b71115 0x35360f381dd1321 0x32b26a4cd490b69 0x1b429f4cad876e) (w 0x2d1621d8b449a9f 0x1dca451c8a30601 0x2fd42b441938326 0x354e25080f49aa3))) (q (q (w 0x20d26aac51317e1 0x27c3874d578c8e 0x14e434a4d598142 0x35760508a089ab7) (w 0x226a6afc6510f39 0x31126b0c8870b3e 0x443914d638022 0x21a26b2c00b001e)) (q (w 0x2fea6b3c8650c42 0x14bc34a4d69880e 0x35b649786949ad7 0x6ae22d84570355) (w 0x2f220cc41900f5 0x15cc21a4d6f813a 0x774180457384e2 0x35ce06c834a9ae3)))) (q (q (q (w 0xc026bac8e10695 0x7be00480d903de 0x1a5a6bbca4d0c01 0x18e45ed4d798b96) (w 0x148c34b46398b96 0x35f615887d69af7 0x20326bfc56f0c25 0x1e8a6c0c80b0c42)) (q (w 0x38c1a54d8393ea 0x1e744c08b2c9b0b 0x2f7a596c6ad0f2e 0x32741a545618ac2) (w 0x2846064c9d829e 0x361e0a6850c981b 0xc026c4c15106a1 0x191c6c14d8b83c6))) (q (q (w 0x18fc3cf4d838c9a 0x35f41b5834c9b1b 0xaec1a44d8f86a2 0x364e67289729b23) (w 0x1c3a6cac0990e1d 0xa406c8d9780c6 0x1aa44c085bc9b33 0x366e3cf85c50d5a)) (q (w 0x1e9a6cecce30e1d 0x1e2c3d04d9b9b36 0x198433189f50b3e 0x24a43c786af0d46) (w 0xb743d2839f0606 0x19443ce87a305ea 0x191c3d284d30c9a 0x194c3cb839f0e9a))))) (q (q (q (q (w 0x134c18186a3149a 0xe7c3a686470f4a 0x89464386530f2e 0x1ef44b989290f1e) (w 0x17f447287a08f17 0x1aa435185bd0b86 0x1e744c0879f0d5a 0x1944181820f0412)) (q (w 0x194c3cb84d30c9a 0x1e2c3d2839f0e9a 0x328c4b9478b842a 0x191c3c58ca10652) (w 0xe7c494878f0f7a 0x235c3d4863a8f17 0x339413547a9998e 0x367e06c835091cb))) (q (q (w 0x325a6d0c6470f79 0x24a43c787bd0572 0x369615c83489b47 0x54438781e512e5) (w 0x24a43c783510f7a 0xa46cb4da79b46 0x365c13989729b2f 0x1ef43c58da70602)) (q (w 0x24a43c783511b46 0x369e5f887a69b2f 0xa4c3ca8cad0e59 0x1e743cb807f1ab2) (w 0x1944329827304d6 0x35f40ee88e50f42 0x368c35786ad06da 0x1e3c6cb87bd0562)))) (q (q (q (w 0xd4c6c64cad9252 0x1e8c65689f50f4e 0x23943d08da10576 0x1e3c3de8d970562) (w 0x34043ce48e59252 0x32b44fa88e503ce 0x1e8c1508da10d52 0x1e3c3de8d970576)) (q (w 0x18fa0f3c9731252 0x91c46b463f8c42 0xa0439648e58f52 0x365c1508d00995b) (w 0x79c6c887a30d52 0x357c494878f0f7a 0x23945ca4d018f7a 0xd346d185ed12e6))) (q (w 0x34044fa83490562 0x79c6d08d910f46 0x2396494878f0f7a 0x1e846c98b9512e5) (w 0xd241a682b111ca 0x24a43c78da303ce 0x1e78f7a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,1188999232510689289),(27,9135377725378476221837874714749569226125850320910),(34,954875282531164297),(37,119309226336310),(47,6494024117452704669832),(68,113259361722383),(84,1835103),(104,534854176828936409132123234440),(141,117659959230615),(142,436896998114123801),(175,121508719665298),(184,26297051306314062910111761),(201,702614872478982169),(203,702614870398582801),(213,8892272009660383592600),(217,80273610948643),(221,29922832695026112912244742),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,1859767),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(233,194620672491619),(237,10846928735012546469894),(243,11409023006),(245,100067437764751),(246,1035927981531660455),(247,569508035411287266775788642451),(248,1035927981128999046),(249,778304),(250,788221204657979531),(252,562985691509030944),(255,95663820357678),(273,2150183021712667094620374800023562),(277,102266259734699),(278,95669055742090),(279,102266125508746),(283,932325396946477086),(310,14765605011),(317,563009333425307708),(326,2271877479334687806636249575604240),(338,76473708765673524972314762),(342,11289668611578937106450),(343,11289920815357093109778),(352,837769598330101906),(353,1089971177462849682),(359,174245177351909003295848051172846326054978),(387,14351864145614343323654),(399,76473745654662473696542925),(410,284759458443721495151372623899),(432,4612230989720588820512),(445,562985691509047338),(449,1139547611097038878),(450,12483674175),(451,3468253615829677219862),(463,12416393279),(469,14499591248083033849922),(476,5111781311527836122423186156847252),(477,807167736690852362737047683144),(490,9335174025162094215349),(491,6862981525173181964454),(504,1486230763086635018),(511,4501501008774590865485),(514,1139547610761887961),(519,114912522731674),(524,1067447680156934282),(551,116562259992721),(559,123709286916241),(571,1522263958689046546),(589,1085463728604979342),(595,990911229328998604),(597,133605428011155),(598,309521584070567438007828676663),(606,123709286916303),(607,1085491219147604166),(610,1103452285570842680),(620,136903762043084),(636,1117015867454570648),(638,139104529899677),(650,14564368538),(652,9335169527061703000269),(670,139103053611165),(671,8486466158039661658246),(672,391843406298734606),(673,508960090381475872),(678,14942295097501538697246),(684,132505379938511),(688,69521536640073127620591777),(690,8302025743848803926161),(696,194621209395299),(697,74961997935707891241967758),(698,1884387),(699,136355885326525),(700,1982691),(703,13429788193594314162220),(711,4058752127206894788655),(715,128106460790951),(720,139104060383445),(721,123709018079389),(739,544999333096251417),(769,41873846240073453147504390578498920477),(772,37178785752499914044407826),(786,130305953980554),(787,13724936103172250435636),(796,76473708765689468830515373),(798,134706416558269),(799,37783396492999086156800060),(859,4612122919273658318877),(867,139104060407989),(868,36876480744838482845556778),(869,14499438098204019736582),(870,14315123789751604543522),(871,14094540954),(872,14942159955973048975366),(873,15089733908562725388294),(874,15089887040847405711394),(876,3252489),(877,102266997956777),(879,3186967),(881,14499591230488700059682),(882,1099011912359174291),(883,14794739135668052885538),(884,3187043),(885,3219763),(886,120960171851915),(888,1139544862318362829),(889,486447590205251631),(890,3186995),(891,2777395),(892,963869287847886934),(893,11326598117525976858630),(894,80273610948675),(895,14315123807345938333762),(896,1121529363223486666),(897,80273610948709),(898,15052993570294320398402),(903,80273610948638),(904,1035908187906162790),(905,1089951383434608754),(906,1080944184179867760),(907,102158733285470935664214100),(908,1139544862251253969),(910,702641815480746012),(911,846779545692643467),(913,1116972981198831736),(914,80273610948714),(915,136355885244595),(919,15906513073),(920,1139543211977146575),(935,6309335972843594014818),(949,562985691509096496),(950,4464548950739855573017),(964,391843406298734618),(965,12415655966),(980,76473708765688919074701484),(981,990911228859220168),(983,819735405792378934),(984,837749804301860922),(985,16616688732438838669006218255830958086),(987,3579024168757156331537),(988,927821796849270862),(990,1491007),(992,977380085656101010),(993,396364600662482975),(995,463919145969926223),(997,4722915980854969483326),(999,76171477306276165937881288),(1001,76171477306276165937889480),(1003,98968060395688),(1004,1134987379708313724),(1005,74962403863160555226710194),(1006,594263812443374558039622746144),(1009,599228571062208005620395843730),(1011,111611974123661),(1012,116009685147786),(1013,61056436064227560790884384),(1014,113261912383542),(1016,846779546028163211),(1017,4612122919274195460125),(1077,42041866003509148035487322480275374154),(1104,8264925050529462878257),(1105,453139857702416674403895803992),(1106,126457662546031),(1107,60480119693379),(1108,14832836817),(1109,113813011112078),(1110,131956831797359),(1111,33247747651866065744683025),(1112,38688024583651682209234961),(1113,38689795484596856347164689),(1114,119311441690777),(1115,9150404751430072582169),(1116,12215238719),(1117,38690090632502035163119641),(1118,436897547735801887),(1119,3468280637427441385486),(1120,4722915984153504366654),(1121,544971292731129894),(1122,752158319288533055),(1123,119311240405195),(1124,977397681265098894),(1125,120960373448861),(1126,33249260347934903160397866),(1127,103366643630123),(1128,96768768458795),(1129,38689795484596856347287584),(1130,8855139778499468304443),(1131,9335169527061367193780),(1132,131956831281259),(1133,3947882487389555646478),(1134,123154966519841),(1135,1094477525801844870),(1136,95669055742107),(1137,116011027513491),(1139,4612231016111619637304),(1140,28412044404924499361996814),(1141,139104596893867),(1142,121504357154880),(1143,123709823385754),(1144,4722659249833994616863),(1145,851266649557827642),(1146,1085491219751624864),(1147,963850593868234838),(1148,55314591967526261657600136),(1149,4722659249834732945440),(1150,1085491219751575712),(1151,15033442334),(1152,123155503915032),(1153,391843957598208031),(1154,123157785616442),(1155,16913268865),(1156,86322065752122),(1157,80273610948672),(1158,1008886590141939808),(1159,123709890896079),(1160,1139534415280070816),(1161,1040449725382910157),(1162,1139534414675706009),(1163,139103322218696),(1164,139102114128026),(1165,132506252378321),(1166,1013426478417297472),(1167,138552827412575),(1168,14362984543),(1169,128107333427404),(1170,123709555318944),(1171,9335065930524431892640),(1172,516155),(1173,1013430876330262673),(1174,1117010367546572857),(1175,16980353224),(1176,9150593984536427307062),(1177,1117015865104793657),(1178,8301953677456122576942),(1179,4722929496602459209788),(1180,120956615057555),(1181,130303873360014),(1182,508960090113040416),(1183,120960373448851),(1184,139103322128538),(1185,1139544860908757149),(1186,16644055165),(1187,16644055070),(1188,1117010363989803073),(1189,16644055153),(1190,1117024664621359272),(1191,16644833409),(1192,950373334117474446),(1193,117659421892654),(1194,7674777888649368436870),(1195,68009899709672679297040544),(1196,932345188155047969),(1197,102266258841646),(1198,4340945719726054881138126971125774),(1199,1085491220020125856),(1200,120960373612683),(1201,16107036702),(1202,1040432130981970062),(1203,1085484072456257681),(1204,13825335326),(1205,1134992872366907451),(1206,4722929496052367867966),(1207,8486340029205837258813),(1208,8006463455269682159641),(1209,1425471),(1210,136353267253343),(1211,136353804124255),(1212,963818703467053078),(1213,1035945575864721494),(1214,1103514963975757970),(1215,103915594293390),(1216,133047819984926),(1217,1008869545362612320),(1218,1139531663749259406),(1219,116560246309013),(1220,1085481323139809415),(1221,842269899086741643),(1222,932347939015483531),(1223,4058499894839288782862),(1224,9150670557827942449320),(1225,16107036775),(1226,1035930179346415643),(1227,132505715417264),(1228,16107552879),(1229,837769594638655542),(1230,123156980162656),(1231,4722929499351238246456),(1232,1040445877024571527),(1233,4611978786491785805853),(1234,3505174138770073845777),(1235,381322408580641962601415589930),(1236,8892393620597305336007),(1237,1121528814205788361),(1238,36876480528639309231087642),(1239,936862535705477262),(1240,977373487780929670),(1241,4280162597888548659250),(1242,37783433377478385054007338),(1243,136354944974934),(1244,1094477525197996179),(1245,136351858475181),(1246,102816283836477),(1247,833263249520951440),(1248,96218677321870),(1249,7933045819780329840790),(1250,7933032281490637086863),(1251,115462613713035),(1252,950326599370039394),(1253,34156212967058508257304590),(1254,801725404456394781),(1255,8053899350),(1256,1013429227600117964),(1257,38690238463189494776291420),(1258,4280162592940209168439),(1259,65289669010057027776749704),(1260,788222854663643278),(1261,113812742193233),(1262,7651246166),(1263,127007955238998),(1264,4464621029226829250616),(1265,102816753819802),(1266,38690238463185095320100893),(1267,32342566131844918475612174),(1268,65977879126102),(1269,842270998531358858),(1270,4612231017211802509404),(1271,2170465435547780508135207559380998),(1272,1049409090042626104),(1273,16710942806),(1274,1135043453391888414),(1275,9335151512112900833489),(1276,136346555850807),(1277,7489927593561005318242),(1278,16711041110),(1279,136355750281302),(1280,8053997654),(1281,7651115062),(1282,563012083009683516),(1283,38690238463192243689455676),(1284,936862532081139847),(1285,4612235524110098776114),(1286,4464503913093844484121),(1287,837765749099577482),(1288,5030567475053275954190378481451040),(1289,6530723898583773839392),(1290,433330398336668531378723717152),(1291,6973445756352803045408),(1292,6825871803763126665248),(1293,433329189410848916749548978208),(1294,1116976274834137143),(1295,36876480744837932821069866),(1296,9150422825756194070571),(1297,8929237559253554290893),(1298,3800457151388492054542),(1299,67704568697281756543778848),(1300,8117261013852812632162),(1301,33249260347934903160397838),(1302,38690090632502035633012768),(1303,76472675351635299419381858),(1304,38688024583653332080656413),(1305,1085497268072218825),(1306,64987289904618694272794760),(1307,4243030392569445408806),(1308,139104597278781),(1309,914289554805743658),(1310,66524279136286),(1311,6973445756352802979872),(1312,72540272088352805794349112),(1313,4501523521823851372599),(1314,139102315430088),(1315,118211057508499),(1316,123709555335328),(1317,1085491220020134095),(1318,1049409090042396728),(1319,463043377573878745003681316896),(1320,4169392038360845123601),(1321,1117027414004408500),(1322,1139547609688088764),(1323,569517102945257209550647640198),(1324,252231819058208793),(1325,1080959577744744497),(1326,7933045819780329840787),(1327,4243030392569445408790),(1328,36574249073735101912915990),(1329,4464580492431599271961),(1330,6309335972843594014794),(1331,1103452285570973752),(1332,76472675504764834313732152),(1333,1116927895785627673),(1334,819708462857895969),(1335,1013429227600077003),(1336,36573806500493921026777110),(1337,1094477526070542490),(1338,133605092835482),(1339,1040449725315760270),(1340,123709622509772),(1341,123709890961608),(1342,123709823721632),(1343,1085497267669557424),(1344,136904298930380),(1345,702630265642000443),(1346,936862535503896711),(1347,4722911482203815600184),(1348,121510599164104),(1349,968388282987135177),(1350,121510599188622),(1351,4612235524110098907218),(1352,37783396267791064020287513),(1353,1116994424494465176),(1354,569489294552019764384471973930),(1355,120958292803731),(1356,851278746333962378),(1357,596757224307513005136652697692),(1358,8302030246898071814294),(1359,9335169527061367455961),(1360,15101305032),(1361,4169401061505165950993),(1362,38689795484596856615723040),(1363,1139547611231781084),(1364,8486466091509342396455),(1365,427877702486589472),(1366,83568655515672),(1367,8855450584058294812829),(1368,553978492321464352),(1369,139104597319868),(1370,3210012709596625584153),(1371,4611978784842115702810),(1372,120960373604556),(1373,1135039612752363721),(1374,4464404833902378024992),(1375,252231819058208790),(1376,1135039612819579088),(1377,4501514521222471753790),(1378,563012083009732682),(1379,123709622419609),(1380,134702725243050),(1381,990905181410640010),(1382,4722911475605671706649),(1383,4464621029226963206169),(1384,114363102093451),(1385,76473708761179823231574216),(1386,14832697501),(1387,819754099772031030),(1388,28412671625748202878320657),(1389,28412671639259001760432145),(1390,396364601467789343),(1391,1013429223707320465),(1392,1089988771796639923),(1393,4464548965583329427481),(1394,72846488431793401230016582),(1395,8154037394664548139040),(1396,1035925232752582790),(1397,38690238350587407785787421),(1398,4612194985664729038907),(1399,9335169527061367455956),(1400,544997684231815238),(1401,8892380109248801398926),(1402,132506990485703),(1403,1121528814004502732),(1404,1013423729169260689),(1405,114363102478471),(1406,1085491219147604103),(1407,8486466158589753508040),(1408,1121520017039089872),(1409,819708462119526429),(1410,136903761952921),(1411,123615100291544634567647238),(1412,15906521293),(1413,3210012709596625575950),(1414,3800452665933491224655),(1415,130307229155533),(1416,3800466176732373311510),(1417,8929215041255417430220),(1418,117269494144196338226946082),(1419,123709890822301),(1420,9150404799260976144438),(1421,28412044404923949471973401),(1422,102816485294234),(1423,8116959251233207746591),(1424,38688024583653881836445721),(1425,1117024664621293736),(1426,544999334170386520),(1427,508950193568473105),(1428,8006463442074871758880),(1429,115462278439051),(1430,73148498552786471627513886),(1431,76473561182720885954093260),(1432,1094478076094660755),(1433,1089992070465749194),(1434,123709354016928),(1435,1121528814205984976),(1436,4612235519711716819006),(1437,4464404833902377828377),(1438,4722659247085215547417),(1439,563012083009699902),(1440,4722884457306241089595),(1441,3579091739248066830368),(1442,4722875442959758254112),(1443,2914864804417272758289),(1444,3578947591070816616470),(1445,4612203992863983804478),(1446,436896997308817433),(1447,9335137998564702691516),(1448,9335174029560409325768),(1449,1035945575999725773),(1450,1135039612819472588),(1451,38690090632502035968426009),(1452,28412966760142583349092377),(1453,139100771664029),(1454,1139544862251253964),(1455,76472675500278829288685715),(1456,15620234283016632912183898308027228174),(1457,132506990485680),(1458,1013430876397346961),(1459,123708816728209),(1460,95669055742095),(1461,596758433233332586776451547168),(1462,1049465718582927530),(1463,932341891634348177),(1464,3210012722241076453390),(1465,626468994618872045945668173856),(1466,1089992070465708237),(1467,3210012709046534217745),(1468,8302012226449429463184),(1469,14765211731),(1470,792729752825897095),(1471,120960373629133),(1472,4501528034771005661266),(1473,4722911482203211227161),(1474,132505111232621),(1475,3948071662766516789327),(1476,69521130771167260804972683),(1477,1139547609687875765),(1478,544983389170819097),(1479,139102516641946),(1480,1139544860908806301),(1481,8929070911221921120426),(1482,792729753094414482),(1483,1089992070667075786),(1484,4612231017211802476632),(1485,36876480744838482845556810),(1486,65288783422205408773849233),(1487,1085463728873414798),(1488,4722884457307113766974),(1489,932356186829086859),(1490,1117015863091470423),(1491,14765604891),(1492,14764564507),(1493,1139547610761756872),(1494,698105774689484831),(1495,74054676273597726984421512),(1496,38689205188786497910145055),(1497,76473708765686721662312603),(1498,8929066404873044705419),(1499,136355885252787),(1500,1103448436743397464),(1501,139103322177744),(1502,38689795628729638756933664),(1503,9334894772295564476554),(1504,9335151500564941398171),(1505,76473524199153047258488986),(1506,1089975025887764626),(1507,103366643826845),(1508,8929066404872709161106),(1509,9335115471767922434203),(1510,139104597278893),(1511,1085491220020101280),(1512,9298244499970782232777),(1513,914299451417124962),(1514,1117015867252736089),(1515,13556752411),(1516,53199119357155448965939336),(1517,1139544862318100653),(1518,9335174031211086110920),(1519,8486479672687237652682),(1520,109413622153383),(1521,4722884455657577889854),(1522,131953610055734),(1523,569517707961641409315949715604),(1524,111064097464474),(1525,1139544311555858619),(1526,936862535503929483),(1527,64383048328715367900954771),(1528,563016481593065532),(1529,8486322025257252274310),(1530,121510599155912),(1531,123616834470152191827386402),(1532,133604220297363),(1533,1085495067505434827),(1534,9298280541962209190092),(1535,1085485721589465289),(1536,1139544860908757171),(1537,896312544523829383),(1538,1139540462661107912),(1539,1049465169229701254),(1540,1135039612819472587),(1541,7637771781922016583734),(1542,1040445326933483655),(1543,4722929499351238377560),(1544,1040428282691272873),(1545,103366643761299),(1546,1085497266528559277),(1547,544755278406032920444406988938),(1548,1040448076048335047),(1549,9335092949373081411738),(1550,136355885244596),(1551,427877702755090464),(1552,563016481593032760),(1553,139102315413658),(1554,76472675351635299217981535),(1555,702630265709109278),(1556,623996742093014356311261413579),(1557,1085481323207401670),(1558,1103514961828012178),(1559,433329189410821919893816623178),(1560,9335169526511208620205),(1561,8265082710607321956496),(1562,3505174140419878133785),(1563,1135011021960126620),(1564,98416425255046),(1565,113813010727054),(1566,16616688737389691836617105506075492358),(1567,4612231017211601076286),(1568,74959009054183119290556448),(1569,752135226322731030),(1570,788210208669253766),(1571,7489927593560938135594),(1572,512567023331643174520758222890),(1573,5030567475053275954190378481352736),(1574,38689795484595757036986400),(1575,76473487377709849090875538),(1576,34760676079559146520109103),(1577,623968329015461133453560913981),(1578,36876185380734129878220847),(1579,65288783458239153595138196),(1580,4169459592354651783182),(1581,73147908202978552159813771),(1582,7489927593561005318186),(1583,1089992620221554834),(1584,8486511180284925698087),(1585,7895891077217273782329),(1586,1139544310079357082),(1587,1135039611141693582),(1588,8302030247448095752349),(1589,4280162597888548659282),(1590,1049465171377447046),(1591,1035947225669755014),(1592,4464539943539661078553),(1593,1121528814205796553),(1594,1080981022584717456),(1595,28412671625756449282711574),(1596,9298167905234494955581),(1597,15033565217),(1598,1080966175620202523),(1599,1135039056150757441),(1600,113253993013263),(1601,8929034874177625145458),(1602,837768498281513018),(1603,98967590600734),(1604,810744701695393960),(1605,842258351731556382),(1606,846779546095444138),(1607,846779546095444141),(1608,98967590600768),(1609,1135039612819210412),(1610,6899893027719043416128),(1611,102816283967635),(1612,842269899086971035),(1613,100611824230464),(1614,111063292403859),(1615,1035945567341568064),(1616,102816753819818),(1617,101716571013289),(1618,76473487157030168680571050),(1619,842269349196808334),(1620,833262149740863630),(1621,1085495068646342832),(1622,648580472037040158),(1623,1139544861244334261),(1624,115462546604170),(1625,927839939864977546),(1626,1067476821309317323),(1627,73146948904729977818398866),(1628,73146948904731627220058258),(1629,544999332492337208),(1630,846779544618786955),(1631,73146911988722732079726738),(1632,963870387493060671),(1633,1139547611231781052),(1634,7600878270131204579382),(1635,1139544862250991788),(1636,1139513522210095274),(1637,6936818044362321772691),(1638,927826195768303754),(1639,833262699832221838),(1640,74962403921707350382526642),(1641,614091408057942482793086238886),(1642,1013430876196044941),(1643,134156727763122),(1644,508942495779250208),(1645,1040428282691043463),(1646,792729753027223687),(1647,56523923687580200839815198),(1648,788223404620783751),(1649,96768768532615),(1650,1085466478122491934),(1651,139104060244156),(1652,120959836332171),(1653,623996742129421399616784056350),(1654,65289410570967669760229521),(1655,1135039612752502985),(1656,3578961118364051046432),(1657,1121528814205984944),(1658,1008889886528970839),(1659,1139547610761617589),(1660,4501501003276764061758),(1661,1085491220020134100),(1662,3578961118364319547424),(1663,96768768655499),(1665,1085491218744606873),(1666,1085491219280551951),(1667,15503081502),(1668,128104850071694),(1669,1135044011469701289),(1670,6899884020519520125071),(1671,463924642387058726),(1672,6936818041062713122950),(1673,117659958689855),(1674,14094123101),(1675,7600878275629433888822),(1676,918845935957803149),(1677,123705796829338),(1678,1013428127618662560),(1679,36874525164759746403885085),(1680,37783433147766762685849629),(1681,65288783476248604570755208),(1682,7600878243190485016591),(1683,1139545409590984885),(1684,75263159357832243644145800),(1685,123709890961623),(1686,614088687900872197106937569428),(1687,4612235524109763330110),(1688,4612235521361185701980),(1689,4612235521359776063548),(1690,131957301805227),(1691,4058576456583313965070),(1692,4464548966684519170080),(1693,102265051635847),(1694,596758433233301061579059953696),(1695,4612235521359776063517),(1696,623977999351971760929585446941),(1697,9298086833846011830353),(1698,7600761199081552486428),(1699,1067455378080784550),(1700,76171477288263418171981992),(1701,9298194954321929101383),(1702,74962293209700666021634215),(1703,69521130766643865874161798),(1704,8302012228651271651488),(1705,1103480874954039442),(1706,995364245246730300),(1707,12281905216),(1708,932341339932188702),(1709,1139544861244358813),(1710,936862533691826311),(1711,12281757726),(1712,9150675058121249792105),(1713,54408119017795615619891334),(1714,1116991675178483832),(1715,9298249001915302977622),(1716,132506722083019),(1717,139104597016733),(1718,139104597115068),(1719,62871780364736984255660168),(1720,6789226075725204103318),(1721,846779546229465235),(1722,6936818042713322913963),(1723,72845455270019982231797816),(1724,1139543211641372845),(1725,139104060448956),(1726,842273747646120104),(1727,4501523526773063172146),(1728,9150675031733708955702),(1729,138550746980382),(1730,950362888018804883),(1731,120959836577949),(1732,102816283967627),(1733,6789226075724801294471),(1735,6899906535768945041562),(1736,1094478076094898346),(1737,1085466478121574430),(1738,6457018031068129869854),(1740,85222285762590),(1741,76171255368816700399370270),(1742,6494042126903478927390),(1743,842270998262898835),(1746,846779546565165203),(1747,9297704011932618948638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x366a472c3ef0a21 0x89410a87a10f52 0x191c0f389290f1e 0x34063de86510f3a) (w 0x364c13880230425 0x35f417d870f1a02 0x1ef43c582b10572 0x1e3c0f38229044a)) (q (w 0x36641804d019252 0x79c3de878b04ce 0xfbc21b87949b1b 0x1aa425985c1076e) (w 0x79c10a86af0d5a 0x4443a68d9389a6 0x79418080f90062 0x25cc3cf87bd0f16))) (q (q (w 0x79c1148c8b1b2f 0x24a43c7834b1b1a 0x191c3d28d0112e6 0x1e744c086530f2e) (w 0x322e4b987bd0ca2 0x1c3c06c88c50601 0x1e2c1a58d8d1b2e 0x79c4b982290f7a)) (q (w 0x1e943ce89290f1e 0x2cb43ca48c58b3a 0x35f43878d090142 0x322c2ce88c50572) (w 0x194c3ce87971302 0x8943de86510c8e 0x24a43c789730452 0x26046c948c583ce)))) (q (q (q (w 0x4443ce87a50e9a 0x191c07c80290062 0x194c18087970ca2 0x1e7c3de878b03ca) (w 0x79c462833f12e6 0x324a596c9290f1e 0x1e846a68c8b9a92 0x98464383691b36)) (q (w 0x1e3c112821503ba 0x191c2c181e71252 0x23942e04d018f7a 0x79c10a86ad0d52) (w 0x1e2c680830101ba 0xd0c19f879f0f7a 0x8a4596870f118a 0x24a43c789731302))) (q (q (w 0x134c61041e783ce 0x1ef40f38d5e8f17 0x34520f3c7bd0c9a 0xac43d448c588e6) (w 0x2cb65cc87a091cb 0x341a680c3b70f29 0x15743384d158ce6 0xda41a54d498c7a)) (q (w 0x1d642a4874c9a9b 0x27b432487629abf 0x1d926c6c75f0a26 0x33bc3b08d8d0c86) (w 0x148429183b30ece 0x2fc26c6c0a90a3e 0x27543a9834b06a6 0x2ab432287650c42))))) (q (q (q (q (w 0x140c1fc80291872 0x144c2178435153a 0x15bc25285230ece 0x36343ae864b0ec6) (w 0xecc6af83bd0ebe 0x243c05485210a3e 0x152c3a649d58152 0x27564ea8a9d8eae)) (q (w 0x24a428681390679 0x3c00587249b1b 0x8946094d938022 0x4400581be9b2f) (w 0x3c00587b89b37 0x24a419d4da18022 0x31462f28c509b47 0x36a62f485e51105))) (q (q (w 0x2e1a4adc95b03fd 0x24a446d4b878ade 0x19e42a9887291b7 0x1bca6d5c0a90d3a) (w 0x24a462a4dad8ade 0x36be4638b3298ab 0x19f410f85e50b7d 0x36ce33e833a9b63)) (q (w 0xeca4d6c67b1359 0x76451b4db588c2 0x19e440d4db78712 0x3ec3ac4db98cf6) (w 0x87c4034dbb8212 0x1af42aa4dbd8fee 0x44005890c9b7f 0x24a451b4dc1801e)))) (q (q (q (w 0xac117826e946f 0x3f43ff4dc3800e 0x1c426e2cdbb0ea2 0x371e00780110016) (w 0x263a641c0111905 0x20643c7808503b2 0x116c3004dc98e6a 0x37362a584249b97)) (q (w 0xbba576c92915d9 0x4f458d4dcf8212 0x374e49483389ba3 0xe626eac1d91419) (w 0x6fa6ebc30b030e 0x253a6ecc10f0226 0x22fa6edc9070c66 0xe040f34ddd810a))) (q (q (w 0x37861c681e69bbf 0x1dda6f1c9290d61 0x1ac26f2c8691ad6 0x17944284de78152) (w 0x1afc44b4de98bd6 0x17143794deb8d86 0x1d740c3879c9bdb 0xedc2f384229bdf)) (q (w 0x2a4e0e88a929be3 0xd644348d5b0eed 0x17644314d5b86b6 0x37d62e58df390c2) (w 0x37de1268247017d 0x20a26fcc1df04e1 0x15ac13a817b03f2 0x12fc1ee83db0c02)))))) (q (q (q (q (q (w 0x37f635c88289bf7 0x37ee48d8dfb0765 0x32326ffc0850f2d 0x25b44324e018496) (w 0x380e159834a92db 0x23da702cd670d05 0x5141a54e07828a 0x382e03f84349c13)) (q (w 0x2682706c485127d 0x17645764e0f8136 0x384e04e89209c23 0x9ba4c5c0951315) (w 0x156457d4e15813e 0x2c1e58381749c2f 0x386604b83f90865 0xca66518ca10651))) (q (q (w 0x30ea4e4c9c91195 0x19045084e1b8142 0x38760a083069423 0x2af270fc27503f1) (w 0xd6c4948867125a 0xe62710c829031e 0xd6c35c8e239252 0x375e6eb87589c4b)) (q (w 0x1be2713c7ff1252 0x378a714c2950522 0x24a45d84e2b8cee 0x2bfc1d78dfa9c5b) (w 0x28447b4dfb88ae 0x19dc4948de69c5f 0xa2c3b54de78d72 0xce23b5caf90e76)))) (q (q (q (w 0x25b40b6ca5f02da 0xd6c35c86771252 0x15aa4b6c8650552 0x354457c4e3188b2) (w 0x1cec67784571c62 0x5ec0c7818b10b6 0x217c2f1884b1c4a 0x20a42ec88630bc2)) (q (w 0x190c4964d518cfe 0x217c6a8cd511c67 0x187c30e4e358bc2 0x292c28984ff1a66) (w 0x1f4c6fd8b5507ce 0x19dc33f845716a6 0x38ba6fdc57506b6 0xf6c5ef88c907f2))) (q (q (w 0x1daa717cb530766 0x12f4717856309fe 0x187c66b848508fa 0x37ec431859f0cbe) (w 0x190442f86b910ce 0x2b7c718476b9242 0x159c299845e95bf 0x2d9c5638cd78ad6)) (q (w 0x216c3b586b09bf7 0x1ae433b89291762 0x24b23b5c79706b6 0x20a43b58e378c82) (w 0x1dda3b5c7971c6a 0x1daa71ac73b1bf6 0x11da3b5c8610c92 0x184c37386230e1a))))) (q (q (q (q (w 0x374c10d813f0c1e 0xdee1ad867706f6 0x292c5a9851f17f9 0xc141bd447788ae) (w 0x17842b7896d0612 0x20a43dd885d10be 0x1ffc43282a90f2e 0xaa4494816c86f7)) (q (w 0xd6c35c86771bc6 0x1ffc43287971052 0x1dac1bd8d511c66 0x5b63cb881510c2) (w 0x62c0c08e3510b5 0x61c3ac817b031e 0x1b9e1868e248c47 0x5d419d807f11a1))) (q (q (w 0x1fc138433b9252 0x1dae2258b528e1b 0x374a468c1d504d5 0x347c3bb496d8cee) (w 0x288e1d88a229c6b 0x1fc71cc1d504d1 0x176c324885e9c77 0x1e5c6a8837a9c7b)) (q (w 0x35464948a1086f7 0x2054414835b0d72 0x375e6eb87fe9c7f 0x1e5c71f86231051) (w 0x25b61ad896c9c7f 0x25b4720c1391a35 0x38fc1bd88609c87 0x20c0bb437b902a)))) (q (q (q (w 0xc143668307020a 0x7e45d882870506 0x5041ad86b91252 0x216c39d896d027e) (w 0x20e40d181a10152 0xa843ff87bb10ba 0x25b60bd881502da 0x389e1ad86b91c4d)) (q (w 0x24a4713896d1c69 0xd6c0b682a10cee 0x25b640a87971052 0x20542a78de71051) (w 0x112c563437b86f6 0x216c7218e349bcf 0xa8433b892906f6 0x1e5c414835b02da))) (q (q (w 0x34820b6c96d102a 0x1be21bdc6771252 0x20a24b6c37106e6 0x2d8c29e4d219aa2) (w 0x37cc713c5cb0d2e 0x17840f0885e9be7 0x218a71ac8611a8e 0x38dc1ce4e3d9c7a)) (q (w 0x205449482751c7f 0x3482721c8290d8a 0x20a4362881506a6 0x1b1469088149c8b) (w 0x2d1c4254e479052 0x230c2ac832f1c93 0x351c2d781d50c02 0x172443383b30df2))))))) (q (q (q (q (q (q (w 0x1a5c314862b0c5a 0x1ffc40a89290d2a 0x391c297816d10d2 0x20a40b688691c4e) (w 0x1cec3cb8e431c8a 0xcbe0d1885b0342 0xcbc431828b1c7d 0x68442d873b0d8a)) (q (w 0x20a440a89290346 0x1a443158558865f 0x2d8c2d4853d12f6 0x38f471a85ff0bfa) (w 0x19044a58d2092f7 0xd4c4b6829510c6 0x14e4721885a9c7b 0x1be431686951c7f))) (q (q (w 0x5b44348291052a 0x1a543148c4a9c87 0x38fc41486c304ea 0x24a471e8e4310c6) (w 0x38f60b68869102a 0x118409a8ce30149 0x156448d83b309ee 0x3424108862b19fe)) (q (w 0x1a44553820f040e 0x38fe2ff85fd16c6 0x2ec442d8ac70acd 0x1904500892d0d7e) (w 0x20544948e3f0b92 0x21a430287971052 0x2d8a71fc35302da 0x25b471f853d0d1e)))) (q (q (q (w 0x218271fc16d10d2 0x354440a4e438cfa 0x38fc43186c306a6 0x38fe414832f1c7a) (w 0x4dc722c0e7023d 0x265c0238dc3026a 0xecc37c8d470db6 0x1a5c315862d0b92)) (q (w 0x5b44348e270d2a 0x391e0b688690a5e 0x219c543860513b9 0x1a54431861f0c52) (w 0x18a4496816d10d2 0x1b0c0b688690d2a 0x391c297882910c6 0x21a41978e3d1c7e))) (q (q (w 0x2f8421a432f82da 0x280435f8a2c9c7b 0x9d430288291252 0x26c271fc7ff102a) (w 0xb7c098812d004a 0x1b141cd4e4785b2 0xcea725c92910b6 0xd6419dc8610cfa)) (q (w 0x20543bb813d1052 0x393e5b1892e9c9b 0xd6409e80a90675 0xcee3cb88290eee) (w 0x351c728c02b180d 0x190430085ff0ae6 0x24a4724864908ae 0x15ce0d3873b102a))))) (q (q (q (q (w 0x15cc43186c31a41 0x4f441483590676 0x20543cb832f0eee 0xd646a8433b9c7e) (w 0x216c36288150eee 0x248472645739052 0x5b44348573122a 0xcec71f8797065e)) (q (w 0x24a4678885a865f 0xe5219dc2750616 0x1ffc185892906a6 0x1afc1ce457384ea) (w 0x15cc34a862910ce 0x21a4494833b0a72 0xcee13a87ff0616 0xcec3bb83590729))) (q (q (w 0x1ffc185892904ea 0x20544948a168677 0x15ce414885b0d8a 0x1ffc3ac830b1c45) (w 0x18a42e3886699e3 0x216c3ac87ff0c3e 0x5b443485731ad6 0x1ffc41487590616)) (q (w 0x1afc32088668ae7 0x348640a835319e2 0x25ee4bd8df30df1 0x32ac37c82071a8d) (w 0x351e29c86971c4e 0x5cc49483330d61 0x38bc2b14d519252 0x248432484ab097a)))) (q (q (q (w 0x1afc4bd8cf11aa2 0x18a4315862d10ce 0x15cc29c8d210d2a 0x1e5c6e2833b10d2) (w 0x5b4414832f0eb2 0x854468433b902a 0x4f461a8b1a8ae7 0xcbc3ac833b0eee)) (q (w 0x20a43ff88151252 0x1784430432f8f2e 0x23460f0833b90be 0xe724bdc411158d) (w 0x12f42b14cf18d86 0x24a46a88dd69a43 0x38cc42f4d519b8a 0x35ae41485db1c46))) (q (q (w 0x20a22dcc5b90c1d 0x20a26ebc2751c96 0x17dc5a74df391f6 0x13cc14a856d12da) (w 0x1afc361886710c6 0x20a46eb81a31be6 0x12343134b4f84ea 0x195c2c489ce891b)) (q (w 0xcf402b81748b13 0x40408281bb0282 0x24a4307858905e2 0x187c43282a90cf6) (w 0xe7449683090d2a 0x9d443487ff1252 0x2a41aa835706a6 0x378c414885b0d8a)))))) (q (q (q (q (q (w 0x19ec054885b0d8a 0x218202bc82910ca 0x19ec6f141418bc6 0x246a2c4c8650377) (w 0x15b437c8d5b0c6e 0x218c2798291052a 0x162435f86c310ce 0x245442589210282)) (q (w 0x21a41a980570346 0x245202bc7971052 0x50605489210346 0x15e4348057169d) (w 0x379471386330df1 0x28dc4b68863125a 0x9ac0ea88d11ad6 0x21a44948337042a))) (q (q (w 0x1ffc43282a90cf6 0x17f2313c69f02aa 0x23464b6868b0b5a 0x189e0b686271029) (w 0x217c2d384530c01 0x178c2f083b31096 0x172437c88610c6e 0x17bc32f4b4f9c6a)) (q (w 0x20a4433892d073a 0x176c42f86430d3e 0x24a46fa8b4f10c6 0x187c40a816d10d2) (w 0x2d3e49689f08bdf 0x21a434a85ef0d2d 0x17be313835302da 0x189e19285ad0ce1)))) (q (q (q (w 0x216c433886309e6 0x162436286bf0d86 0x356c4b686949ab7 0x18c44688d4692db) (w 0x216c43388630c66 0x162436286bf0d86 0x20a402b814112da 0x17bc40a816d10d2)) (q (w 0xcbc0b6881500ae 0x50633d833880af 0x19ec4948d1f0f2d 0xd643ff88650552) (w 0xd6468f43399052 0x20a449480570eee 0x2194154867b0f2e 0x15e40a87ff065e))) (q (q (w 0x2054154832f10c9 0x24a4176432f8ffe 0x1ffc3cb8dc50616 0x37443bb45898eb2) (w 0x15c2c488288bdf 0x1be202bc815065e 0xa4414a85ab07aa 0x216c431891709e6)) (q (w 0x1b143618303125a 0x24a413a88fb072a 0x148c05443d59052 0x19040a088648b13) (w 0x20a44948399125a 0x16ac6554141827a 0x219c43189170a62 0x1b1435f86c310b6))))) (q (q (q (q (w 0x14bc3bb83d50282 0x1dda0a0c7971052 0x20a40a083590a5e 0x1d6429785ee8283) (w 0xcbc02b85890282 0x21a43ff88151252 0x1e5c311879702da 0x13a42b340579052)) (q (w 0x24a44d64141979e 0x15a4275845e82db 0x18a434a432f8ace 0x19ec320886487ab) (w 0x23462f486b08bdf 0x17a44e748fb9252 0x388447d89f292db 0x19dc3f280a910b6))) (q (q (w 0x1e5c43488290d72 0x24b43118398935b 0x20a41ad86b91252 0x25b43f249f38f2e) (w 0x69c2b5496d8cae 0x218c39d84691a3f 0x354413f827d09e6 0x217a6a3c6b903f2)) (q (w 0x188c6a34d518c86 0x27cc4b687971052 0x20544d687e510d2 0x188c0fc496d80ae) (w 0x2d4c54084769a8f 0x1cec2348dcb0b4a 0x9d413f827d10c6 0x27cc4b689211a8e)))) (q (q (q (w 0x1f9440a8797135a 0x11de414886900ae 0x97c2c8821f0ae1 0x1b7c08580190042) (w 0xa8c1538b150dd2 0x76417582ef146e 0x10541d9410b9252 0x2afa151c5ff132e)) (q (w 0x75c17542a79b8a 0x169649483368ae3 0x3872187c30f0ae1 0x29fc431413f827e) (w 0x2a022b8c5c30b8a 0x23f236fce3116ce 0x14dc540496d9502 0x38b229bc5690ad6))) (q (q (w 0x42c1cb49ad8d8a 0x17a436289290eda 0x2174433892d135a 0x1ffc414885b0f76) (w 0x1b1405488fa8217 0x205408585ef10b6 0x42e41480570fca 0x20544948bb10f2d)) (q (w 0xe5a47dc85b0d8a 0x24b447d49ad84a6 0x18c42ac48fb9052 0x183c246861293e7) (w 0x1b54374872103a6 0x123618483050d9a 0x85c24689ad05d5 0x21941548c55066e)))))))) (q (q (q (q (q (q (q (w 0x24a43dd885d0c82 0x15c3f287ff102a 0x216c36284770cfe 0x42c47d85ef0cae) (w 0x2182085c829102a 0x24a435882178bca 0x1b1405480570fca 0xcde414881510b6)) (q (w 0x2774246c1d91185 0x219c19b867b0662 0x42c02b87e50ffe 0xf52198c829102a) (w 0x187c6f243378a5e 0x6436880cb0c22 0x71412c825d043a 0x28dc17883090722))) (q (q (w 0x76419b88650552 0x1eec42e88390bd2 0xd5c1a9867f1252 0x35441ac877706aa) (w 0x37943148864843b 0xd64198821d0cf6 0x2054414810b06a6 0x19fc02b87e50ffe)) (q (w 0x643d9410b88ee 0x23c04586d08033 0x87631586948117 0x36cc12f80550031) (w 0x9e413b8861043e 0x20e41cb88c305de 0x1afc49487bb10ba 0x6213bc1d90bd2)))) (q (q (q (w 0x97c177805904f2 0x218449485bf04b2 0x20e419686970b86 0x7642f487bb10ba) (w 0x1ddc29c835706a6 0x15a200cc27706b2 0x64461405988d2 0xaa44ef401983b2)) (q (w 0x20a4496801910be 0x1f9423b810b10ce 0x96640a87ff00ae 0x1f9412c8c5510c1) (w 0x219212fc81500ae 0x1ba40e986490c1e 0x217446181d70d9a 0x1a5430f885f0f76))) (q (q (w 0x2d9200cc5390032 0x31746c641d388d2 0x75e29c86970b86 0x75a13bcdc50f2d) (w 0x96400c85e5043e 0xd5c1ac83550eee 0x20a4496825f06a6 0x15c3f287ff102a)) (q (w 0x66433810b08ee 0x21820ebc4970545 0x966494833d043e 0x15a42b3897b153d) (w 0x115c300425f8a46 0x24842f58de284f3 0x68c47742a39096 0x4e409e87770a72))))) (q (q (q (q (w 0x1ffc15482a6865b 0xa9c1968258854f 0x9663ff82a90f2e 0x24540d183390eed) (w 0xe4c0b642a38546 0xc2c3ac832d0546 0x1e5c320886504b2 0x15c3f287ff102a)) (q (w 0x20a400c810b08ee 0x15e48b85668033 0x6640a8e430031 0xcea085c6c51761) (w 0x17fa12cc0190ca2 0x173457b42a3852e 0x259a153c5ff0c02 0xa9e153832d88c2))) (q (q (w 0x1be2198cc4d10c5 0x23da19bc29b0532 0x1d405f433999c6 0xb7416c869286ab) (w 0x11de4948be28727 0x24a412c8b411405 0x2a412cc2e7102a 0x173600c885b0d8a)) (q (w 0x21822f7cb6319cd 0x173441446118f96 0x1b4608688f68b9b 0x1802374c67d1bc5) (w 0x2eaa390c5a708ce 0x14f452a47b388c2 0x24a4308885e8f97 0x205443486b90cee)))) (q (q (q (w 0x184600c86511052 0x2b1c525851304f5 0x1d64490876b0ae2 0x7e41cc8275062e) (w 0xd6c35c85cd1252 0x219c414881510d2 0x38122b8c8610c22 0x15c443185c50c9a)) (q (w 0xd6c35c867710c2 0x219c414881510d2 0x15c600c86510032 0x158a308c52516c9) (w 0x191c2b848c3958e 0x96400c45718032 0x96641488670d7e 0x1dda47dc5af0765))) (q (q (w 0x191c12c496786b2 0x124c55c42598032 0x14645778a4b12f7 0x17342918a9f0d22) (w 0x31d24d6c0190c9a 0xdd44c28e130852 0x124c285850702b6 0x2bbc2b1856705c2)) (q (w 0x148c54f86970d22 0x173400c864d135a 0x2ae24d6c2590ae2 0x2a7c28c8c1d1496) (w 0x1a4417080190c9a 0xd4c19885230d2e 0x26b43f285230d2e 0x15c42e68829102a)))))) (q (q (q (q (q (w 0x2f7a198c2590d42 0x115c52589ad93f6 0x1aac430856f1242 0x148c19885c30d4e) (w 0x217c32688650b9a 0x642b882590ca2 0x9b4214856293bf 0x28455988f714a6)) (q (w 0x74449d824b013e 0x24842918a230baa 0x173400c864d13be 0xcc62b8833104b2) (w 0xe6c48a81a312cd 0x24a446983170eb2 0x964350881504fe 0x218c2b885cd10ce))) (q (q (w 0xcc43f2882913be 0x6432382591242 0xcc6540856684b3 0x14da197c1a7065d) (w 0x348a299c5331236 0x188c3cb45718632 0x96612c85cd9052 0x24ee3c086210f09)) (q (w 0x236646c89931105 0x1dba4b3c30d0731 0x1bec1574993861a 0x277e04385408df7) (w 0x28b24fdc2251925 0x2142a04a5584fa 0x1c7e114871e94ff 0x372a55fc14d1b1d)))) (q (q (q (w 0x8f41bc4af78b52 0x50a5a0c34b06a2 0x9c2002c0050dc2 0xe9425a41438142) (w 0x9c40ff46e18742 0x9d403f81d504aa 0x6e406686fa96cb 0x1bee13e88f08373)) (q (w 0x336a5d8c541100d 0xa1c1ce4c4d8142 0x27c4e042878612 0x19d4339888e98bb) (w 0x336e1498df898eb 0x33ca6a3c2a11205 0x5da6a8c24b0486 0x356e3c881ff1902))) (q (q (w 0x27026b5c0a104e5 0x1fc2a04d8d8142 0x36ce042872a9b1f 0x37462f185d910a5) (w 0x203a6ebc67510dd 0x15044004de58cea 0x16b414d86009be7 0xa3c1374df588b6)) (q (w 0x1dc1d94e05844a 0x3496692878c9c3b 0x209a710c07f1615 0x22dc3a84e23927a) (w 0x29ac3aa48b7943a 0x3fc3a64a1d943a 0x366a535c4a51b8a 0x29fc39b4d9b801e))))) (q (q (q (q (w 0x1e243fc4a7f8ff2 0x4ca716c7911c4f 0x2002717c041064a 0x17a45154e338f12) (w 0xc4c1b181c49457 0x9fc469839b062a 0x234e18688d29c6b 0x38fe428867910a9)) (q (w 0x2ca26bacd750691 0xdb46bc4b298a26 0x17ac2ef88529c87 0x1d1c18687329c93) (w 0x39362d786009c97 0x2252729c4391179 0x128407b4e558cf2 0x12844c34e5781a6))) (q (q (w 0x396e33988649cb3 0x4ca72ec30d1345 0x8b41a64e5f808e 0x146c28b87049cc3) (w 0x1e344b387a48a37 0x216c36288289cc7 0x28661a98a189ccb 0x1e72733c13d0f11)) (q (w 0xdcc6bc4e699a0e 0x39ae57587709af3 0x15f62c0857d0cb9 0x1e222c0c6d90db9) (w 0x85469b46d9831e 0xd5614c83548dbb 0x63c36283810739 0x39b6113834c9a6f)))) (q (q (q (w 0x5a2703c1491c0d 0x35f46a64e6f80ea 0x2e843924e71801e 0x39d61a9824e9ce7) (w 0x592737c3731cdd 0x224273bc52901e2 0xc3469b4a219442 0x2e7618e8b9c9cf3)) (q (w 0x2bda469c6bf11a5 0xae47044af78536 0x39ee03980ba9c13 0x1e8a73ec48d0f39) (w 0x4343874e7f8cf2 0x226433a888c9d03 0x233e46785be9d07 0x3a161b58367190d))) (q (q (w 0x1be2743c8a902c9 0x264c3c14e8986ce 0x1ff418688569327 0x2b5c1868d649d17) (w 0x3a3e1bf839a9d1b 0x3c00580110e29 0x17f41258c929d23 0xddc12481649d27)) (q (w 0xdde33c88d08493 0x2cda468c1830ee5 0x19ec4084e958b92 0x3a6611d8d9a9d2f) (w 0x36e440f867d111d 0x219433c88609d37 0x3a7e33c88929d3b 0x214251cca391b45))))))) (q (q (q (q (q (q (w 0x2242750c8130cfa 0x1e3a751c8210cfa 0x1caa752c79f0cfa 0x1e82753c183031a) (w 0x19dc40d4cad995a 0x350c5758d449d53 0x19d44114d438aae 0x19f44034d458cfa)) (q (w 0x19d43d34eab8fee 0x65c3964ead8f3e 0x19ec3d141979d4e 0x3abe0c183869d4f) (w 0x3ac633d86771139 0x3ac44118673103d 0x3ace0bf87789d63 0x1e6275ac44d0bfd))) (q (q (w 0x6243aa4eb78f12 0x6743a64eb9831e 0x24c5854ebb831e 0x39fe73f879e9d7b) (w 0x1cd275fc0d501e9 0x13444344ec1810a 0x6ac2ff4ec38ece 0x3b16268875c8357)) (q (w 0x2d22754cd451d51 0x3a7c44e4b498272 0x3aa44494c7598ea 0x2e3c5704d459a8a) (w 0x53429788cb0696 0x208c10f889295c3 0x3b1e10f8da29d3f 0x2322764cda90d61)))) (q (q (q (w 0x173c4bd4ecb8792 0x25ee34a86970c76 0x1df2766c5a91925 0xb540994ecf95d6) (w 0x1df42b78a2e9da3 0x4e44ca813d0f02 0x3b4e24a8132945f 0x3b563b084d110c5)) (q (w 0x3b5e3a584d10eed 0x174c2e884111bed 0x37de28e8bf08ba7 0x395a126c24d0831) (w 0x19fc754441985c6 0x29ae1738a6a9caf 0x37c219ec9290679 0x151475745478a8e))) (q (q (w 0x35ce06d8d728a8b 0x391a58dc38b1635 0xdfc4584df1839e 0xa1e1be82869163) (w 0x2cba4f2c67713c9 0x74431c4b2f8a62 0x7be06f81ee8c73 0x2b7a62ac67d18a9)) (q (w 0x6846fd4adf8342 0x29561bf8a549bf7 0x1bea515c3891455 0x62c6ee46fb8316) (w 0x234e1c488d29bbb 0x28b2723c6bd0cc1 0x152c63b4ea986fa 0x3abe1c482f098ef))))) (q (q (q (q (w 0xd32570c36f15c1 0x6145b04ed98a06 0x3b6e2f08a1e96c3 0x38d2731c1e71cc5) (w 0x15f41674e358d86 0x15f63398b38859f 0x373a01bc1b7006d 0x24a452f4b398716)) (q (w 0xc3e1c4830e94bf 0x29521c4c62b165d 0x1afc7544a558d7e 0x42e1c0810a965f) (w 0x31da153c299054d 0x19e476d4dcf871a 0x38d61bf8e349d53 0x2b2a76dc06718b5))) (q (q (w 0x32c424384910762 0x3b761208d9a9597 0x24bc34a85191a4d 0x3b8611d822c9dbf) (w 0x1ca2680cd010f39 0x1d4a771c74709a6 0x6ea772c75f0cfa 0x2cd427d4ee78bd2)) (q (w 0xd746d14b358ad6 0x1e9c0be87849dd3 0x1e840be877e9dd7 0x36be6d785689ddb) (w 0x3bbe2b384eb179d 0x3bc62918a9f0acd 0x20e2779c43f0a8d 0x148c2b44ef58dc2)))) (q (q (q (w 0x1b262e286c89def 0xc0277cc2b90381 0x133c40b4efb8222 0x179c4294efd902a) (w 0x221a452c8a5110a 0x222a77fc88f0bc2 0x2642780c8930bc2 0x179c4264c8b9916)) (q (w 0x21c5854f0390da 0x1e9c3a4876710b2 0x3acc3cc4f0590d2 0x1e720cbc1970e7a) (w 0x20643ae877b16b2 0x39ac40b4b5990be 0x133c4344e6b9046 0x178440c4eb390ee))) (q (q (w 0x17843be4f079036 0x2143a04f098ef6 0x3bb677687609e17 0x22ba786c4810a0d) (w 0x3b240ff48af8502 0x3b26764895a9e1f 0x308a788c5e3109d 0xf5c1354f138272)) (q (w 0x35942678dc087af 0x3a9c3c74f158df2 0x321433d8c829d4f 0x3c5e33d881c990b) (w 0x225c43184cf10e1 0x3bf677e88209e33 0x21ba78dc303159d 0x3c7e40b8f1d8cfa)))))) (q (q (q (q (q (w 0x33fa790c2251b35 0xc5c66c4f2383ba 0x3ae475d87909e4b 0x3c9e573893e9d73) (w 0x20ca794caa30e6d 0x3c9a795c8371732 0x3cac4184f2781ba 0x3cae0f38381105a)) (q (w 0x24a4796cddf1021 0x3cc66ef88309e5f 0x1ac47958ddf1935 0x3cae32688d918ea) (w 0x133c799c65304b1 0x2d0e2898b429e6b 0x39c279bc14b17d1 0x54479cc34d06da))) (q (q (w 0x142c2898ae29e77 0x1d5408c80d901ba 0x3ce2571c6531d72 0x27c62e853f00d6) (w 0x3f45888f3d904e 0x20a4416822903ce 0x77478d83009e7f 0xd446a68c949e37)) (q (w 0x3c6c7a1c14f1e83 0x2b8c79f890b0572 0x2b8e41687550ca6 0x242c58882291e79) (w 0x3e408a810d1052 0x77479d4b11905a 0x2547944f1b8452 0x3c6e1148f1b04e6)))) (q (q (q (w 0xae418081dd1e85 0xe7c5888f1b1216 0x1c7c704890a9623 0x2c445714e0986de) (w 0x2b8c0c181e695c7 0x377c70487731936 0x24a47968f2b12e6 0x23044164ae39e62)) (q (w 0x2c4433c882e9623 0x2efa588c64d1066 0x3478dc2b9029e 0x3cb615c8bbe9e53) (w 0x39c679c82271ce1 0xaec0e082270f51 0xd341a582b90562 0x2b8c5884f3186de))) (q (q (w 0xef448c83b29623 0x1b7636e83509e73 0xd341a5822711c9 0x19340ff827f147e) (w 0x23967958ae31622 0xd341a582b9037d 0x9fc4728a3f1e77 0x239657181ff1622)) (q (w 0x39cc3894a3f82a2 0x239451f814f0c9a 0x316a472cae3115a 0x4543684a3f8ca6) (w 0x3cac79887688da3 0x2c44472818f0332 0x3cc60a487689ce7 0x3cc43b481450e1d))))) (q (q (q (q (w 0x23940cc818f1ce6 0xddc44648e59622 0x2b8c0ff864d112a 0x1bb21bbc8e5110a) (w 0x2ef42a988270a26 0xfe43f548e59936 0x2b0c2ab843b1d42 0x20ba472c8e51e6a)) (q (w 0x6840964b118cfa 0x19346424bbd81ce 0x32160e381c90396 0x1ac4739c64d1d35) (w 0xdde5718377115a 0x3cc6753852f0955 0x3cf633d864d1065 0x184a468c8d10f21))) (q (q (w 0x15bc6df851316f6 0x209c417843b0cf2 0x20b4648883318ba 0x8a41a882bb0542) (w 0xe6c13a8cfe96f7 0x774114834d06a6 0xda41b68b7b1ce2 0x20425bdc229069a)) (q (w 0x19347534dbf9e7a 0x2dec46c88e49e7b 0x23961bb8ae31e56 0x39ca5bdcae30d61) (w 0x239446c8b7b02a2 0x441818d7091cb 0x35341a9836d0732 0x1d6415c8f3b0da2)))) (q (q (q (w 0x17c41ce4d7191ee 0x23645bd45f18aae 0x7040df835096f7 0x20ca642cc851e7f) (w 0x228a7a1c82f0cf2 0x77426782b91e4e 0xdb43268e9d1b36 0xae479d83511a9a)) (q (w 0x3c9e2cf8e731147 0x220c33c864d110d 0x2dec64286531e4e 0x3c9e47283771e56) (w 0x230441688d919f1 0x17c43584cf995c6 0x1c4c33c87248be3 0x53c7394f458c9a))) (q (q (w 0x23947938cf91e8a 0x6640c7876891cb 0x63c38748d191a2 0xdbc704871f19f3) (w 0x63c3ca4e0991a2 0x14bc2854e73904e 0x20b40c7879c9e4f 0x3d1e1b78f3a9e8b)) (q (w 0x4b27a4c8c11e89 0x242a4d8c1311362 0x2b8c7a44cf999f2 0x63c79e4ae391ca) (w 0x38260068e091b7e 0x3d1c798818f1b7d 0x32164688e09190a 0x36fe0a5814719f1))))))))) (q (q (q (q (q (q (q (q (w 0x239457188d1190a 0x2ea1bbc3771e56 0x193472a48e58086 0xdde1bb8b7b111a) (w 0x20d435883810f49 0xddc44b88890bb6 0x2dee0ee801095c7 0x193444d86791121)) (q (w 0x1e921bbc37715c6 0x17844174ae3831e 0x1b45f64c85905a 0x382604a8b9e97db) (w 0x1c9272ac2611915 0x35c2795c7110bc2 0xc0226ac4cf09aa 0x2b4c1d94d71821a))) (q (q (w 0x3cf678086b09e63 0x3c8a7a4c5e10ebd 0xe147644f23852a 0xe3e1c78cba870b) (w 0x32ee1d8844d1e61 0x3b2614a81dd04d5 0x3d2e036800d18b5 0x27223f8c7f11e75)) (q (w 0x2bac2a987730a26 0x20cc416882f0ade 0x20dc64d88330c42 0x9ca575cddf1393) (w 0x19c036835105f6 0x39527a6c00d18b6 0xc0c112830103ba 0xae406e8abd06a2)))) (q (q (q (w 0x272428586b11e56 0x2b9c3f8835306ee 0x27265758f0f1e9a 0x2bae79d8f4b0699) (w 0x3c3a4e4c6531391 0x144c5144e5592e6 0x21845f8856f1453 0x3acc42f88651ace)) (q (w 0x39543f883530ca6 0x27264e484cf0a9e 0x3932727c68f1c9d 0x11fc1fd83b30ab2) (w 0x393c285850d0a32 0x324414a8f231216 0x156414a8e4c9d67 0x11fc0088e4d8766))) (q (q (w 0x14641fd86b11e56 0x3d345a1850b0a1a 0xda43298eb31bbe 0x272472a8c310fe2) (w 0x377c7a684d506ee 0x1fc41b486531d66 0xddc4e48e551862 0x27260dd881089ab)) (q (w 0x39564088ee71065 0xe12759c3af0f9d 0x32144e4438589aa 0xe3c50349c99066) (w 0x18842b78a290c42 0x206440f88231036 0xf9c099438f9252 0xecc2ac8b5507d6))))) (q (q (q (q (w 0x207e06e847f01ae 0x21441f983f90e4a 0x281e2f085e70ebe 0xfcc1fc881f1e55) (w 0x220c3ae85e3109e 0xc5c285850d140e 0x154c55e85130606 0xe3c3588f0706b6)) (q (w 0x13544e4838f1e7a 0xe3e26a8f3506ee 0x3cba40fc2d71801 0xdc40b549c989aa) (w 0xc1c24486fe940f 0x1460068051090e 0xeec03f8b070e0d 0x1441fd841b086a))) (q (q (w 0x1f1440c879d0206 0x12bc01083b50742 0x1ac2010c4730962 0x6bc6f840519392) (w 0x364c21a8371013a 0xc0423f8ec90ab2 0x1d7c795822f0d2a 0xfe430f82a10606)) (q (w 0x1834309866301fa 0x161c2c2879f10a2 0x194c12c85e10bce 0x12bc1da80f908e6) (w 0x11cc32982590962 0xf6c1ef8132860f 0x142c183850c8777 0xf4c43c8020860f)))) (q (q (q (w 0xfe4795847f0766 0xc1c44185e3109e 0x154c2ab84390806 0x964267854f1dfe) (w 0x143428586ad0ca6 0xe3c61884d50a32 0x2b9c0288377070a 0x13543298259099e)) (q (w 0x14664f88268043 0x82183cf111105 0x396c43440218c9a 0xe3e63a8020870b) (w 0x12265df82b91e7d 0x13563af86790ec5 0x161626786531d39 0x842858f431686))) (q (q (w 0x221c33c88828b0f 0x11cc5868e9c8e0f 0x1e8c37d87449393 0x38fc32989c89453) (w 0x12241fc87070b0a 0x841c7850d0b0e 0x12244718a3e8b0b 0x161c2c284ff071e)) (q (w 0x39c2244c0211d36 0xa5430045859e46 0x442ac859d0b0f 0x3cfc1fd88a308fe) (w 0x142c28685190b0a 0x1fc426783691686 0x8474d8f431d3a 0x12241c786531862)))))) (q (q (q (q (q (w 0x1141f6402186ee 0x193401040458b5e 0xe3e2ac842e8043 0x1f6448583651bed) (w 0x53c0a8871d0e26 0x14743b94489829a 0x3b3c74f4585906e 0x16144b58da3043e)) (q (w 0x16162a78e6b0aa6 0x155c6a1843915a1 0x52c2c2895b1c12 0x378a2c2c13900d2) (w 0x228e63a87b11e56 0x321478486210c05 0x1ac477f8f011e0e 0x161479788a3028e))) (q (q (w 0x42a2c2c48918ea 0x3cd42c246038606 0x122601083770912 0x1c947958ddf1741) (w 0x53c0a887131216 0x179c42845858042 0x1e7a183c3070bc2 0x1ac2451c79d0bc2)) (q (w 0x27262c28e9b1e5e 0xc041038ae90c01 0x7be06c80df03de 0x81e03580630a7d) (w 0x18021ddc3bb07a1 0x27413281af1a5a 0xc6418083bb086a 0x178455a875e8777)))) (q (q (q (w 0x153c1dd8b590d5a 0x34c06c80df04b2 0x3b2409c81470022 0x256c2448c31045e) (w 0x228c1bb85851b52 0x8418382071e56 0x1cbc34840d39392 0x10a42ac826f0c6e)) (q (w 0x144c136801101a6 0x3cac1178ec90aa6 0xc1c4ad8c31040e 0xddc01089c91b52) (w 0x20ca010c4890b0a 0x20bc41688111b5a 0x3cd4329802081a7 0x392010c64d0b0a))) (q (q (w 0x23ca1ddc2b911c6 0x2bac46583531aaa 0x20cc329832b090e 0x369a244c0731cee) (w 0x232c1a9836f0a26 0x194c3d1848715d6 0x1cc73b8489031e 0x3ae42a78c7b19f2)) (q (w 0x20da244c8d102f6 0x39547a245859e4e 0x1224479c97303fe 0x6ec3c749c98042) (w 0x272451fc18f0f46 0x7fc7a285e90912 0xeea244c02112e6 0x234475c80e7021a))))) (q (q (q (q (w 0x8424488f30777 0x1e3c77381fe91e7 0xeec479818f0f46 0x844b98f450912) (w 0x844688dbf0c9a 0x20dc2b78a8e8777 0x122663a8833105e 0x12240c78ceb0f45)) (q (w 0x3d1c63a80e508e6 0x39c0868f450572 0x12264688eb919f2 0x39dc05f80431b69) (w 0x3824039809500be 0x193424448f3852e 0x153c63d88d111e6 0x840bd83bb1d72))) (q (q (w 0x30fc2c2448986ee 0x27422d84348b0b 0x96425783b500a2 0x32142c284730906) (w 0x28fc2c2cc9b1066 0x5ec4798cf91e5e 0x3ae42a78c7b11a2 0x8424483770776)) (q (w 0x3cbc2c2818f1146 0x23444798cf90912 0x5ec75c854f18f6 0x122601083bb06ee) (w 0x122424282bd01c9 0x23cc67c810d01ce 0x3ae41dd817b06ee 0x84468854f18f6)))) (q (q (q (w 0x8601088d11b7e 0x386215ec3ef143d 0xfbc6e6448988b6 0x27c53a853e8b0b) (w 0x11442b149c987f2 0x28fe52480a8943f 0x2b9e3cf854910c1 0x1d32574c3f31501)) (q (w 0x2a40bd81a318e2 0x25c43a64b078a92 0x2c365dc869492e3 0x30925a1cc471875) (w 0x92c5864b599a76 0x292477884c90baa 0x1e9c2c48b59160e 0x25dc3d0827f1bda))) (q (q (w 0x1e3c49080a91446 0x2b9c2a487a30ade 0x2c1c51d8afc960f 0x1e8c3ce821f0ade) (w 0x7cc12c85490f1e 0x191c054895315ce 0x28ee328864d1242 0x2c1e0f280a1141d)) (q (w 0x28ee49080071476 0x2d6635584a90b15 0xdb45864bb98cba 0x2d665ac8b249803) (w 0x318c66c4c2593ea 0x26046124c47958e 0x12a45864c258f46 0x5ec1cd8af106a6))))))) (q (q (q (q (q (q (w 0x12a60f986af0d42 0x3bc42648c010ba9 0x2a42c484a91492 0x1e8413f89771242) (w 0x15244c081f312a6 0x30066c18b589493 0x1e742cf89811492 0x191c4bb85490f42)) (q (w 0x19443b5864d1476 0x2c32631c0a91242 0x9741cd803706a6 0xc54189808504b6) (w 0x11641ce873b062e 0x9fc62385630872 0x1a842c481f30c46 0x24843b586ab0d5e))) (q (q (w 0x1e5c42e89530152 0x191c4bb865110be 0xab201bcc6310c6 0x122c06787170dee) (w 0x18344d989ed058e 0xdc48f8d670cbe 0x217c431856f0b3e 0x1a9c3508c631406)) (q (w 0xcac323897705ce 0x19443268ae71476 0x16244358a4a806f 0xfbc32386a70d56) (w 0x33e054892115fa 0x360c604859d1771 0x15243ce8981019e 0x2b9c32389770d42)))) (q (q (q (w 0x115c57e86510c9a 0x7ca189c9210152 0x144c29287771a7e 0x359c75983e719f6) (w 0x33c48f87d31812 0xc4c501885f0ade 0x1a9c01b8afd08ae 0x2b9c323897705ce)) (q (w 0x2484328876b0c9a 0xebc61140378152 0x2bbc1a18369183a 0x33e2c486970d22) (w 0x360c2cf898116b1 0x19342a487a10f3a 0x1b2443143138ca2 0x247c1898a0310be))) (q (q (w 0x1a9c3558d35019e 0x2b9c323897705ce 0x2a4328876b0c9a 0x28ec0f28d6b042a) (w 0x3b7a189c921006e 0xa543e9800b06d2 0x89418984571312 0x7940508d6b04e2)) (q (w 0x1934328876b006e 0x28ec49086470152 0xc4e53c80a8806f 0xc563ce854b109d) (w 0x214a245c1870ead 0x3c82311c7a10a96 0x1b2613882730412 0xda37bc14d02d5))))) (q (q (q (q (w 0x81c4e440378ca6 0x1a9c6a087708e2f 0x21ae4b58d328fa7 0x26ce3d3854b10b1) (w 0x158a3e9c86b0fa5 0x2cb43d1486b922e 0x2e6443249c98f3a 0x23dc2a4870e9477)) (q (w 0x217c2a4879c961b 0x218c2a487a0965b 0x15242cf8c2496b3 0x25c451f4bb992ee) (w 0x247c2c484a904be 0x1a844bb859f1bda 0x7cc13f80a91242 0x26043c7854912a6))) (q (q (w 0x248451185491492 0x12a65738b590152 0x2c342548f1b04b1 0x3002254c647006e) (w 0x25c62cf85491302 0x11cc289893f04b1 0x21946b38c6b13da 0x12a44b8c91f12e2)) (q (w 0x191c4bb8ae70c9a 0x2cb45ac8037161a 0x27b618b8a628953 0x283c4c2863716f5) (w 0x10a423f80eb0946 0x1d345638563097a 0x2a44908a2313da 0x2d6432389770b3e)))) (q (q (q (w 0x2cb42a4858904da 0x2c3425481f30c9a 0x34d406740eb806e 0x288c0a782b906a2) (w 0x33e32380a91242 0x193406780eb04b1 0x2b12067c037161a 0x33c4b840eb8ade)) (q (w 0x1934573864712ee 0xdc5868b59165a 0x12a64be8b5c819f 0x1626006815118b5) (w 0x1444286851f090d 0xfe410389718152 0xdc067864d001a 0x25ea067c6531242))) (q (q (w 0x2bbc2ea81d10496 0x2a42918ab908f2 0x27b62a5885492f7 0x260656289810ade) (w 0x28fe3cf854b10a1 0x31aa4f6c9ed0f45 0x29261f7850708e6 0x27b451f86211302)) (q (w 0x1f4e35387d29303 0x16ea531c56f15e1 0x2aca5bdc6a70d56 0x2a7c0e8824b14a6) (w 0x2a7c2ea8c018a46 0x30960548a230a46 0x311e1d8840b1665 0xfe4568864d12e1)))))) (q (q (q (q (q (w 0x2a422b8037161a 0x83c0f74971819e 0x265c79885b50a2a 0x10d44aa80b51b96) (w 0x35c503801083df 0x51c1178f271d92 0x384c03c81a915c2 0x3004637843503de)) (q (w 0x15a45408ac70c9a 0x2d4c01b85231496 0x3406780a908ae 0x30a42b041ef92e2) (w 0x2a422b8b531502 0x1e8c4fa87d28b6b 0x281e05485250a26 0x23d42b48bd114f5))) (q (q (w 0x23d6054845716a6 0x3b6412c8549140d 0x6ac645824b0482 0x30ac0d380b503e6) (w 0x319c63685af0146 0xecc292891f16aa 0x23d42da8a4b0a3e 0x1934054845716a6)) (q (w 0x25c400680370c8e 0x24da0d5c0cf03de 0x1e3c6c187a306b6 0x247c35082590a92) (w 0x3a46cd493783e6 0xae41a880e5044a 0x140c0d4810d126e 0x16bc7098c2b09fe)))) (q (q (q (w 0xdc5aa8c6718da 0xecc292851312e2 0x23d42da8a4b0a3e 0x193422b8b5303de) (w 0xde06780a90356 0x33e26b84dd1e61 0xda0d5c45709be 0xf9c60440378ca6)) (q (w 0x24820f7cbdf0f9e 0x5442864037806e 0x194c01b493787ee 0x1e3c548874c806f) (w 0x1abc0f982590a92 0xde328803692e3 0x281e1fc8ad10a19 0x2a7a548c483127d))) (q (q (w 0x2f4626f8a790822 0xa0465685490e75 0x15243c74c2996b2 0x152c3fe4815902a) (w 0x26ca2a5c0370f1a 0x27b43508519133e 0x2a741888a790992 0x2c044ba856309c2)) (q (w 0x267e2a589210152 0x25ea54ecb7f1571 0x25ee0548aef161e 0x152c580c30d03e5) (w 0x13245cc86228a97 0x27b40548563133e 0x193c18a864512ea 0x246c311499f9242))))) (q (q (q (q (w 0x267c54e898108f2 0xc5432289750152 0x2c224c0c9210c9e 0x2a453c8a9f0972) (w 0x246c4bd499f8c8a 0x267c2b18a9d08f2 0x191405489811366 0x26940f9497b9242)) (q (w 0x267e54386229303 0x297a543ca5103e5 0x2c042564a9d81f6 0x12b601b85490f1a) (w 0x10ba5bfc3f30625 0x25ec5bf8507096e 0x25c225bc0a90ac6 0x15243ff497182f6))) (q (q (w 0x15325ccc0370f1a 0x71423a80cb02de 0x282c18782c513de 0x15ec1a482a10586) (w 0x6dc10a8235074e 0x1a0c2df85bb06a6 0x1a9c35586af0d42 0x188401b80a90a9e)) (q (w 0x8d63508c0e8197 0x2774162c5490f45 0x2d542c1859d046a 0x8d648f84c90b6a) (w 0x198c18880cb0ec5 0xac4a9859b0b3a 0x26841e6807f0142 0x15e45cc841b0d42)))) (q (q (q (w 0x2b9c5ac85c5002a 0x2cb45dc8a3a8197 0x25c411a8b590196 0x25dc56384c9161a) (w 0x12dc48f8a231502 0x2584054856902f6 0xfbc285813912f6 0x12b43d140cb8a0e)) (q (w 0xdc00c88150a92 0x8d449f80ca846b 0x288c5408977123e 0x32e25b80a912f6) (w 0x166c21a8d0d11c5 0xf6c1f380e101c6 0x2d642a48a3a81c3 0x38459681ef1392))) (q (q (w 0x32c247848709f6 0x25dc56384c9046a 0x2a44bd8a231502 0x32e25b8579123e) (w 0x3b7c1b883691a75 0x166c2d385a90016 0x19544d083cd0056 0x30946008579006e)) (q (w 0x2a45118a810196 0x386285897b096e 0x29ac3d18a610e99 0x24fc00c88150a92) (w 0xdc35780e1161a 0x281c4bb8ac71732 0x12dc0548a231502 0x7ac66940e192f6)))))))) (q (q (q (q (q (q (q (w 0xf9c1ed8997086a 0x3094070848f09f6 0x2b1c54085790196 0x25ec25b8a23006e) (w 0x32e05485630152 0x38601b8c710ea1 0x296c0708a1d1555 0x7cc08b802f141e)) (q (w 0xdc05481530346 0x2012070c0d902f6 0x201c407880b01d6 0x5ba075c0371012) (w 0x5be3578153810a 0x15bc0b78c2f0fdd 0x221444687a10e86 0x1cfa187c6a70d56))) (q (q (w 0x2994139415382a6 0x17140a98475926a 0x1abc350879d1106 0x54e05486a70d56) (w 0x12b62e2856f16f5 0x167c2568b830ebd 0xc3c31086a102a6 0x112c228845908ae)) (q (w 0x30bc49a41538152 0x222c3b3856f14e2 0x1aac35081531126 0x2a422584510d4e) (w 0x29c42e2847482a7 0x221c3b1888f113a 0xbc0758153112a 0x1a9c35586a1022e)))) (q (q (q (w 0x112c2288457006e 0xeca08bc0f90152 0x44c09181cb0772 0x22444f48ac48247) (w 0x48c08b8897113e 0x10a421384c701b2 0x142c283813907de 0xc4c252845112c2)) (q (w 0x115c327817b0896 0x45e4bd80a90196 0x32c08b84790979 0x159c322897b0152) (w 0x25ec065844b0626 0xc343ee41178152 0x37640f987af17e6 0x38446581a90226))) (q (q (w 0x116401b86af0d42 0x2584327856702f6 0x112c22b845116a2 0x109c26380d90852) (w 0x11e42858bd10a0e 0x2a40658117097a 0x232c0d440e192f6 0xbc0b78935141e)) (q (w 0x1e943a387230226 0x131c07c80d901c2 0x2d4409c8429084e 0x11e44b0850b0a0e) (w 0x2f442b384bd02f6 0x116422b86a1022e 0x25ec065844b08a2 0x287433040e18152))))) (q (q (q (q (w 0x188416241178d42 0x2e62091c91f1ace 0x2b1c2648977022e 0x25ec05480cb0896) (w 0x45e07089770246 0xb0c56482d50945 0x1a0c10a83530692 0x141c49f83ef0b7e)) (q (w 0xdc35386ab0d42 0x2d6457385c5097a 0x2a4065845701c2 0x1624586415392f6) (w 0x16220b7c3cd084e 0x73c161430f87f2 0x166c10a8b230692 0x1fc0158c2904b6))) (q (q (w 0x1abc606843712a6 0x115c22c80370d56 0x141446743138152 0x1a0c1a9831307de) (w 0x54c23f816f161a 0x12f435386ab0d42 0x2d6457385c50af2 0xc3c05480cb08ae)) (q (w 0x12b20a9c97b01c2 0x2d645dc88651492 0x25ec05480cb08ae 0x2b9c4bb8123123e) (w 0x54c11a416f81c2 0x247c0b78b2d022e 0x45e07089770246 0x54e39d85490e59)))) (q (q (q (w 0x27f20b7c643022d 0xfbc2568235858a 0x247c22b8b590a0e 0x2a408b897b0196) (w 0x3840b78b2d15ce 0x1a9c5218814858b 0xffc1f843139732 0x1b4c1a98709140a)) (q (w 0x17415082ab0692 0x184c1d181b7042a 0x1a9c3558ac50b7a 0xc3c58680150b8a) (w 0x11fc11a856f0626 0x5bc59682c508e6 0x2d645cc841b15ce 0x32c48f84bd08ae))) (q (q (w 0x2a408b80e112f6 0x7cc1868a50802b 0x11640a98b591732 0x3094488817b12ee) (w 0x32c22b801501c2 0x545a8897b0152 0x32c22b84510896 0x192c00ac0a912f6)) (q (w 0x32e5808b9880bb 0x2d62070c6490029 0x38459681ef11ce 0x247c4bb89210196) (w 0x357a070c4c900ba 0x192459689e10622 0x115c2258b59158e 0x5405484c901c2)))))) (q (q (q (q (q (w 0x1744bb8b991242 0x32c543815281c3 0x158c2b3845902f6 0x3845258b5912ee) (w 0x38602e80a91242 0x2d7208bca6b04ed 0x26044a9416f898a 0x2c320f7c15302f6)) (q (w 0x7bc05081a90956 0xf6c4cb88c9016a 0x25dc2b480cb1e62 0x19243b58ac7140e) (w 0x158c00a805d1242 0x2a620f7c0a901c2 0x145434a87db02b6 0x9de324847d0c56))) (q (q (w 0x7bc5ac80cb13c1 0x19245038b2d04ee 0xdc2b185690992 0x248405480e1002a) (w 0x12f20f7c05d12ee 0x115c13bc44b0712 0x17449081ef0557 0x190400a80a901c2)) (q (w 0x19144ba4015802a 0x2a6a070c54b00bb 0x5428986a70d42 0x26cc31086a113e2) (w 0x267c00a80a90a46 0x1a84310864f062a 0x38429189b313da 0x17602e80a9002a)))) (q (q (q (w 0x157426e84bb12ad 0x43c4ea40e18152 0x7cc18683170f5e 0x13fc1fc84c70052) (w 0xdc1de8bff086a 0x147c29083b3002a 0x3aa0f7c0a9002a 0xef421783ef1602)) (q (w 0x148c327851f0766 0x3840f780a90a42 0x17405480150a3e 0x1c8c0878a1c81c3) (w 0x13fc1fc84c70052 0xecc1de842f086a 0x3844e88645101a 0x5428f8521006e))) (q (q (w 0x10ba070c05d0152 0x7be02e84bb16fe 0x1a844078d810cbd 0x273462042c5806e) (w 0xc4e0f987d31276 0xc4c3c28c351045 0x322c1258241069a 0x7cc0d480b50bfe)) (q (w 0x1494291851313aa 0xc56054801502f6 0x29740f98c53183d 0x5ec07082c5062a) (w 0x140c32786450ad6 0x148c60485af0b3a 0x131c21a80291872 0xfe40f783bd09fe))))) (q (q (q (q (w 0x147c29083b317fe 0x38602e80a9002a 0x273405a8b8504f5 0x1e0c391810f0352) (w 0xa461c80e1113e 0x13fc28183f9098e 0xecc1de8bff086a 0x147c29085230a26)) (q (w 0x540f7856b0a4a 0x38602e86450152 0x224c44589e70fe9 0x8b41a683131046) (w 0x16cc0e781cd06f2 0x6a404e80b307da 0xecc2b5817b0a4a 0x147c29085130a46))) (q (q (w 0x1fc00a85030152 0xfe421a80291872 0x16cc1f640b3885e 0x131c52e8129038e) (w 0xfbc05980ea8253 0x10d426380290252 0xef421784ff07f2 0x384291851f0766)) (q (w 0x1742b586450c9e 0x54054852103de 0xd741a588208167 0x22442e2827b06a6) (w 0x2cc44f8783112e 0xfe426380291872 0x10bc21a84ff0a06 0x191407083b3077a)))) (q (q (q (w 0x148c289805d03de 0x2a4292851f0a42 0x28fa02ec64b002a 0x25d43108d310b8a) (w 0x26cc48d86230c8a 0x148c28986a713da 0x54054805d0a3e 0x17400a80a9121e)) (q (w 0x15243b4405d8c96 0x5405485250eee 0x17406540b380ba 0x33bc4e98b588197) (w 0x25dc32a812315ce 0x144c01b86a70d42 0x14841d98523123e 0x17405480150a3e))) (q (q (w 0x147c2918bfc806f 0x248400a8521006e 0x10ba070c0a900ba 0x327458640eb97a6) (w 0x281440a8353061e 0x2cc28986a113ca 0x2d644908ae70b8a 0x148c02e891f01c2)) (q (w 0xf045e980150152 0x3845ac8ae70ade 0xdc11a8643165a 0x247c28f85210766) (w 0x17449080a90a46 0x2b9c2b780eb002a 0x190c59680e116b2 0x148c48f8037046a))))))) (q (w 0x2a400a8921121e 0x163c4a9403780ba 0xed41e08b0d0e2e 0xecc4908b990d56) (w 0x2a400a851f0a42 0x2d64596859f006e 0xe180ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1802335),(11,1188999232510689289),(12,117660227911766),(16,614087779472288341232139903070),(27,1982559),(34,4888595568657767060404891605606545),(37,119309226336310),(40,1035945575864393792),(43,1139534415280013472),(44,1085491220019675281),(46,1761375),(47,6494024117452704669832),(68,113259361722383),(69,122406174417886809864421391),(84,1835103),(89,778268),(101,8120950841),(103,626472622171585121259710243024),(104,534854176828936409132123234440),(105,8929260061851547861039),(112,8855473092706085838943),(133,436884902009831455),(139,963870386016411671),(141,117659959230615),(142,436896998114123801),(159,117570471193471488694116358),(160,1121528813467697312),(161,932341891634348167),(169,117657408626704),(175,121508719665298),(182,517946946456313882),(183,626470203545065493982490591288),(184,26297051306314062910111761),(201,702614872478982169),(203,123155772473377),(213,76473450457220447221768399),(217,80273610948643),(220,282270278373146871828672757766),(221,576523981604765755),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,1859767),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(233,1085491220019650705),(235,1085489020795486384),(237,10846928735012546469894),(243,516126),(245,100067437764751),(246,1035927981531660455),(248,1035927981128999046),(249,778304),(250,788221204657979531),(252,562985691509030944),(255,95663820357678),(259,8486466158036507517062),(267,117655193960495),(270,1139544311153205436),(273,2150183021712667094620374800023562),(277,102266259734699),(278,95669055742090),(279,102266125508746),(283,932325396946477086),(292,5111711970866114490478215791067284),(294,130302598029450),(300,14362820694),(303,9335169527060628766873),(310,14765605011),(315,9335147007962980688079),(316,1085495068646301872),(323,4722659247084745785361),(326,2271877479334687806636249575604240),(337,1085497266528444561),(338,76473708765673524972314762),(339,1121528812594897041),(341,1139544311488717007),(342,11289668611578937106450),(343,11289920815357093109778),(350,61357486868970853215559722),(352,837769598330101906),(353,1089971177462849682),(359,21270163250965454503833656164096737346),(387,15436726383),(391,1089988771460898955),(399,76473745654662473696542925),(404,9150427335406826897560),(406,132505379938449),(407,123709823328401),(408,1121520017038999712),(410,284759458443721495151372623899),(411,8892294512816187121750),(412,64684025391509564325707862),(413,126458199400534),(414,549471593488007194),(426,72845455256526777952116878),(432,4612230989720588820512),(443,614090803521052000414520320094),(445,562982392370028573),(449,1139547611097038878),(450,1135040161366630486),(451,3468253615829677219862),(452,9335147007962980720844),(455,1085484072322023622),(457,139104060121269),(463,12416393279),(469,14499591248083033849922),(477,5030607089438461857925034515636318),(490,1139547611231649980),(491,837766299459616934),(514,1139547610761887961),(519,114912522731674),(524,134700644655253),(551,116562259992721),(559,123709286916241),(571,4722884455657577889851),(580,132505043869835),(581,7600743148397011410975),(582,4464575972337149952047),(589,1085463728604979342),(595,990911229328998604),(596,626470808745917169124538679442),(606,123709286916303),(607,1085491219147604166),(610,1103452285570842680),(618,133051108515864),(620,136903762043084),(636,1117015867454570648),(638,139104529899677),(650,14564368538),(652,9335169527061703000269),(653,123314123386407213708361757),(665,9187564039927443488925),(667,1121520016233332893),(670,139103053611165),(671,8486466158039661658246),(672,391843406298734606),(673,508960090381475872),(674,436881601528569878),(675,463918595744325646),(684,132505379938511),(688,69521536640073127620591777),(690,8302025743848803926161),(696,65288746582760457151651976),(697,96768767647783),(698,1884387),(699,136355885326525),(700,1982691),(702,4612203994514325225534),(703,13429788193594314162220),(704,2203913),(706,7489873533320495882254),(707,1085495067505189033),(708,1089988771125354635),(715,128106460790951),(720,139104060383445),(721,123709018079389),(722,549472143847866410),(732,36876517660846277668519979),(739,544999333096251417),(742,14362001441),(745,9298240007363049431182),(759,1139543212715114672),(760,21270122666334068268258469776724525088),(769,833219261740056607),(772,37178785752499914044407826),(776,123709018054801),(786,130305953980554),(787,9187577559522083152025),(796,9335169527061702738093),(798,134706416558269),(799,37783396492999086156800060),(859,4612122919273658318877),(867,139104060407989),(868,6899915548466227757198),(869,14499438098204019736582),(870,14315123789751604543522),(871,14094540954),(872,6752197464743073595478),(873,15089733908562725388294),(874,15089887040847405711394),(876,3579060199205053390874),(877,102266997956777),(878,463043377573797680209449050126),(879,9187491972433707245713),(880,51682885525526),(881,14499591230488700059682),(882,1099011912359174291),(883,4612230989720387510304),(884,576521232624369723),(885,3219763),(886,120960171851915),(888,1139544862318362829),(889,486447590205251631),(890,3186995),(891,8117414171977022865548),(892,963869287847886934),(893,4722659249833927499793),(894,80273610948675),(895,14315123807345938333762),(896,1121529363223486666),(897,80273610948709),(898,15052993570294320398402),(899,133056343007334),(902,96768768655375),(903,80273610948638),(904,1035908187906162790),(905,1089951383434608754),(906,1080944184179867760),(908,1139544862251253969),(910,702641815480746012),(911,846779546028187787),(912,1085494517279621265),(913,1116972981198831736),(914,80273610948714),(915,136355885244595),(919,15906513073),(920,1139543211977146575),(935,6309335972843594014818),(949,1035951623716331725),(950,4464548950739855573017),(964,391843406298734618),(965,4612231017210057261081),(980,76473708765688919074701484),(981,990911228859220168),(983,819735405792378934),(984,837749804301860922),(985,76473745654671269252628625),(987,3579024168757156331537),(988,927821796849270862),(990,1491007),(992,977380085656101010),(993,396364600662482975),(995,463919145969926223),(997,9335174014715660042397),(999,76171477306276165937881288),(1003,98968060395688),(1004,1134987379708313724),(1009,599228571062208005620395843730),(1011,111611974123661),(1012,116009685147786),(1013,61056436064227560790884384),(1014,113261912383542),(1016,6936818045462168944774),(1017,4612122919274195460125),(1034,117660227199034),(1039,139102986346675),(1077,1139534415280079048),(1104,8264925050529462878257),(1105,15435948062),(1106,131956832059503),(1107,60480119693379),(1108,14832836817),(1109,113813011112078),(1110,131956831797359),(1111,34156212967058508525854737),(1112,4722659247634904252433),(1113,38689795484596856347164689),(1114,119311441690777),(1115,1116992773347090489),(1116,12215238719),(1117,38690090632502035163119641),(1118,436897547735801887),(1119,3468280637427441385486),(1120,4722915984153504366654),(1121,1013430876397731993),(1122,10335526995),(1123,119311240405195),(1124,977397681265098894),(1125,120960373448861),(1126,33249260347934903160397866),(1128,10469777441),(1129,4464621008333423632416),(1130,8855139778499468304443),(1131,9335169527061367193780),(1132,16108011631),(1133,481917598943272974),(1134,123154966519841),(1135,1094477525801844870),(1136,95669055742107),(1137,116011027513491),(1138,62871558931738411075223692),(1140,28412044404924499361996814),(1141,139104596893867),(1142,121504357154880),(1143,123709823385754),(1144,4722659249833994616863),(1145,596739995343826685928989139083),(1146,76171219002310741942599775),(1147,963850593868234838),(1148,55314591967526261657600136),(1149,1085495617529675945),(1150,1085491219751575712),(1151,15033442334),(1152,123155503915032),(1153,391843957598208031),(1154,123157785616442),(1155,16913268865),(1156,86322065752122),(1157,80273610948672),(1158,1008886590141939808),(1159,123709890896079),(1160,1139534415280070816),(1161,1040449725382910157),(1162,1139534414675706009),(1163,139103322218696),(1164,139102114128026),(1165,132506252378321),(1166,1013426478417297472),(1167,138552827412575),(1168,14362984543),(1169,128107333427404),(1170,123709555318944),(1171,9335065930524431892640),(1172,516155),(1173,1013430876330262673),(1174,1117010367546572857),(1175,16980353224),(1176,9150593984536427307062),(1177,1117015865104793657),(1179,120960037904523),(1180,120956615057555),(1182,508960090113040416),(1183,120960373448851),(1184,139103322128538),(1185,1139544860908757149),(1186,16644055165),(1187,16644055070),(1188,1117010363989803073),(1189,16644055153),(1190,1117024664621359272),(1191,16644833409),(1192,950373334117474446),(1193,117659421892654),(1194,7674777888649368436870),(1196,932345188155047969),(1197,102266259095598),(1198,4340945719726054881138126971125774),(1199,1085491220020125856),(1200,120960373612683),(1201,16107036702),(1202,1040432130981970062),(1203,38690090632502035968614432),(1204,13825335326),(1205,1134992872366907451),(1206,9187564039926302974112),(1207,8486340029205837258813),(1209,1425471),(1211,136353804124255),(1212,963818703467053078),(1214,1103514963975757970),(1215,103915594293390),(1217,1008869545362612320),(1218,1139531663749259406),(1219,116560246309013),(1220,1085481323139809415),(1221,842269899086766219),(1222,932347939015483531),(1223,4058499894839288782862),(1224,9150670557827942449320),(1225,9150404801458388541468),(1226,1035930179346415643),(1227,132505715417264),(1228,16107552879),(1229,837769594638655542),(1230,123156980162656),(1232,1040445877024571527),(1233,4611978786491785805853),(1234,3505174138770073845777),(1235,381322408580641962601415589930),(1236,8892393620597305336007),(1237,1121528814205788361),(1238,38219706691601532352730714061180592226),(1239,936862535705477262),(1240,455612715245090992391564951686),(1242,37783433377478385054007338),(1243,136354944974934),(1244,1094477525197996179),(1245,136351858475181),(1246,102816283836477),(1247,833263249520951440),(1248,96218677321870),(1249,7933045819780329840790),(1250,7933032281490637086863),(1251,115462613713035),(1253,34156212967058508257304590),(1255,8053899350),(1259,65289669010057027776749704),(1260,788222854663643278),(1261,113812742193233),(1262,7651246166),(1263,3210089283434741751825),(1265,102816753819802),(1266,4722929492202868924445),(1269,842270998531358858),(1273,9335174032310597722319),(1274,1135043453391888414),(1275,9335151512112900833489),(1276,136346555850807),(1277,76171219011303095710113963),(1278,16711041110),(1279,136355750281302),(1280,8053997654),(1281,7651115062),(1282,563012083009683516),(1283,120960239394955),(1284,936862532081139847),(1286,4464503913093844484121),(1287,837765749099577482),(1288,4929155427035017602070642225020960),(1289,6530723898583773839392),(1290,433330398336668531378723717152),(1291,6973445756352803045408),(1292,6973702496166380814368),(1293,433329189410848916749548978208),(1294,136349642858551),(1295,1013430876934627529),(1296,1116994973847191595),(1297,1089994819244777677),(1298,3800457151388492054542),(1299,67704568697281756543778848),(1300,73145325325501722249363503),(1301,463901001410535438),(1302,38690090632502035633012768),(1303,42041744279340964039070642013305298971),(1304,38688024583653332080656413),(1305,1085497268072218825),(1306,64987289904618694272794760),(1307,517946396499173414),(1308,76473561092592257751924762),(1310,66524279136286),(1312,72540272088352805794349112),(1313,4501523521823851372599),(1314,139102315430088),(1315,118211057508499),(1317,1085491220020134095),(1318,1049409090042396728),(1319,463043377573878745003681316896),(1321,1117027414004408500),(1322,4464404830053214715921),(1323,569517102945257209550647640198),(1324,252231819058208793),(1326,7933045819780329840787),(1327,517946396499173398),(1329,4464630041924447559750),(1331,1103452285570973752),(1332,76472675504764834313732152),(1334,819708462857895969),(1335,1013429227600077003),(1337,1094477526070542490),(1338,133605092835482),(1339,1040449725315760270),(1340,123709622509772),(1341,123709890961608),(1342,123709823721632),(1343,55011437846607210907697183),(1344,136904298930380),(1345,702630265642000443),(1346,936862535503896711),(1348,121510599164104),(1349,968388282987135177),(1350,121510599188622),(1351,4612235524110098907218),(1352,120960708993171),(1353,136351858401432),(1354,569489294552019764384471973930),(1355,120958292803731),(1356,851278746333962378),(1358,4243016880121228550169),(1359,9335169527061367455961),(1360,15101305032),(1361,4169401061505165950993),(1362,38689795484596856615723040),(1363,1139547611231781084),(1364,8486466091509342396455),(1366,83568655515672),(1367,8855450584058294812829),(1368,553978492321464352),(1369,139104597319868),(1370,3210012709596625584153),(1371,4611978784842115702810),(1372,120960373604556),(1373,1135039612752363721),(1374,4464404833902378024992),(1375,842273747042107549),(1376,1135039612819579088),(1377,4501514521222471753790),(1379,123709622419609),(1380,134702725243050),(1381,8929188015255713890442),(1382,4722911475605671706649),(1383,4464621029226963206169),(1384,114363102093451),(1385,76473708761179823231574216),(1386,14832697501),(1387,819754099772031030),(1388,28412671625748202878320657),(1389,28412671639259001760432145),(1390,396364601467789343),(1391,1013423726149181585),(1392,1139543760994525341),(1393,1116958684795641889),(1394,72846488431793401230016582),(1395,14362165343),(1396,1121520016837697739),(1397,73147908139928159322849414),(1398,563012083211026491),(1399,9335169527061367455956),(1400,544997684231815238),(1401,8892380109248801398926),(1402,132506990485703),(1403,1085494517682217105),(1404,1013423729169260689),(1405,114363102478471),(1406,1085491219147604103),(1407,8486466158589753508040),(1409,819708462119526429),(1410,136903761952921),(1411,7637789816663504404615),(1412,15906521293),(1413,3210012709596625575950),(1414,963850593868234847),(1415,130307229155533),(1416,8254914619),(1417,8929215041255417430220),(1418,117269494144196338226946082),(1419,123709890822301),(1420,9150404799260976144438),(1421,3468235600881277681689),(1422,102816485294234),(1423,8116959251233207746591),(1424,38688024583653881836445721),(1425,1117024664621293736),(1426,544999334170386520),(1427,508950193568473105),(1428,8154438232074015719456),(1429,115462278439051),(1430,126458199326815),(1431,544971292731113504),(1432,1094478076094660755),(1433,1089992070465749194),(1434,74961702814824861019668632),(1435,1121528814205984976),(1436,391843957598109727),(1437,4464404833902377828377),(1438,4722659247085215547417),(1439,563012083009699902),(1440,9298001285247925452954),(1441,512553725147627413599836454954),(1442,4722875442959758254112),(1443,2914864804417272758289),(1444,5718927546100824137750),(1445,4612203992863983804478),(1446,436896997308817433),(1447,614088687310567357556127072342),(1448,9335174029560409325768),(1449,1035945575999725773),(1450,1135039612819472588),(1451,38690090632502035968426009),(1452,131955757547615),(1453,139100771664029),(1454,1139544862251253964),(1455,76472675500278829288685715),(1456,1906766880251053822287523365396494),(1457,132506990485680),(1458,423372453121941519),(1459,123708816728209),(1460,95669055742095),(1461,596758433233332586776451547168),(1462,1049465718582927530),(1463,932341891634348177),(1464,3210012722241076453390),(1465,626468994618872045945668173856),(1466,1089992070465708237),(1467,3210012709046534217745),(1468,8302012226449429463184),(1470,792729752825897095),(1472,4501528034771005661266),(1475,4243233079294843084879),(1476,69521130771167260804972683),(1477,1139547609687875765),(1478,544983389170819097),(1479,139102516641946),(1480,1139544860908806301),(1481,8929070911221921120426),(1482,792729753094414482),(1483,1089992070667075786),(1484,14362075190),(1485,36876480744838482845556810),(1486,65288746528717261354746001),(1487,1085463728873414798),(1488,4722884457307113766974),(1489,932356186829086859),(1490,1117015863091470423),(1491,14765604891),(1492,14764564507),(1493,1139547610761756872),(1494,698105774689484831),(1495,74054676273597726984421512),(1496,6715092272221681606670),(1497,76473708765686721662312603),(1498,8929066404873044705419),(1499,136355885252787),(1501,139103322177744),(1502,55616380669045303061651592),(1503,9334894772295564476554),(1504,9335151500564941398171),(1505,76473524199153047258488986),(1506,1089975025887764626),(1507,103366643826845),(1508,8929066404872709161106),(1509,9335115471767922434203),(1510,139104597278893),(1511,1085491220020101280),(1512,76473487328187847724949713),(1514,1117015867252736089),(1515,13556752411),(1516,53199119357155448965939336),(1517,1139544862318100653),(1518,9335174031211086110920),(1519,8486479672687237652682),(1520,109413622153383),(1521,4722884455657577889854),(1522,131953610055734),(1523,569517707961641409315949715604),(1524,111064097464474),(1525,1139544311555858619),(1526,114363102224523),(1527,64383048328715367900954771),(1528,563016481593065532),(1529,8486322025257252274310),(1530,121510599155912),(1531,123616834470152191827386402),(1532,133604220297363),(1533,1085495067505434827),(1534,9298280541962209190092),(1537,896312544523829383),(1538,1139540462661107912),(1539,1049465169229701254),(1541,7637771781922016583734),(1542,1040445326933483655),(1544,1040428282691272873),(1545,103366643761299),(1546,1085497266528559277),(1547,544755278406032920444406988938),(1548,1040448076048335047),(1549,9335092949373081411738),(1550,136355885244596),(1552,563016481593032760),(1553,139102315413658),(1555,702630265709109278),(1557,1085481323207401670),(1558,1103514961828012178),(1560,9335169526511208620205),(1561,8265082710607321956496),(1563,1135011021960126620),(1564,98416425255046),(1565,113813010727054),(1566,16616688737389691836617105506075492358),(1567,4612231017211601076286),(1569,752135226322731030),(1570,788210208669253766),(1571,1090001416717254861),(1572,512567023331643174520758222890),(1573,5030567475053275954190378481352736),(1574,1040445325188653191),(1575,76473487377709849090875538),(1576,4243233079294842822703),(1578,481918149437308975),(1579,65288783458239153595138196),(1580,4169459592354651783182),(1582,932341341543014539),(1583,1089992620221554834),(1584,8486511180284925698087),(1586,1139544310079357082),(1587,1135039611141693582),(1588,8302030247448095752349),(1590,1049465171377447046),(1591,1035947225669755014),(1593,1121528814205796553),(1594,16913416315),(1595,2914864812663677116438),(1596,9298167905234494955581),(1597,15033565217),(1598,1080966175620202523),(1599,1135039056150757441),(1600,113253993013263),(1601,1089970077414260850),(1602,15435948096),(1603,98967590600734),(1604,810744701695393960),(1605,76171477306276163790143656),(1606,846779546095444138),(1607,846779546095444141),(1608,98967590600768),(1609,1135039612819210412),(1610,6899893027719043416128),(1611,102816283967635),(1612,842269899086971035),(1614,111063292403859),(1615,1035945567341568064),(1616,102816753819818),(1617,101716571013289),(1618,76473487157030168680571050),(1619,842269349196808334),(1620,833262149740863630),(1621,1085495068646342832),(1622,1080943078694838302),(1623,1139544861244334261),(1624,115462546604170),(1625,927839939864977546),(1626,1067476821309317323),(1627,73146948904729977818398866),(1628,73146948904731627220058258),(1629,76473708761179823164465352),(1630,846779544618786955),(1631,73146911988722732079726738),(1632,963870387493060671),(1633,1139547611231781052),(1634,7600878270131204579382),(1635,1139544862250991788),(1636,1139513522210095274),(1637,6936818044362321772691),(1638,927826195768303754),(1639,833262699832221838),(1640,74962403921707350382526642),(1642,1013430876196044941),(1643,1013428674152865937),(1644,508942495779250208),(1645,788222853254332551),(1646,792729753027223687),(1647,56523923687580200839815198),(1648,788223404620783751),(1649,96768768532615),(1650,1085466478122491934),(1651,139104060244156),(1652,120959836332171),(1654,65289410570967669760229521),(1655,1135039612752502985),(1656,4169256928722756698144),(1657,1121528814205984944),(1658,1008889886528970839),(1659,1139547610761617589),(1660,657601420891791393),(1661,1085491220020134100),(1662,3578961118364319547424),(1663,96768768655499),(1664,1035941169831927838),(1665,1085491218744606873),(1666,1085491219280551951),(1667,15503081502),(1668,128104850071694),(1669,1135044011469701289),(1671,463924642387058726),(1672,6936818041062713122950),(1673,117659958689855),(1674,127001982623774),(1675,7600878275629433888822),(1676,918845935957803149),(1677,123705796829338),(1678,1013428127618662560),(1679,1013428677374058641),(1680,1013430876934668495),(1681,65288783476248604570755208),(1682,927841582420713487),(1683,1139545409590984885),(1684,75263159357832243644145800),(1685,123709890961623),(1687,4612235524109763330110),(1690,131957301805227),(1691,436884901741330463),(1692,4464548966684519170080),(1693,102265051635847),(1694,596758433233301061579059953696),(1695,4612235521359776063517),(1698,16912957563),(1699,806192165813674015),(1700,616567288136508743590943850657),(1701,9298194954321929101383),(1702,1139513522210095258),(1703,69521130766643865874161798),(1704,1121528813870096557),(1705,1103480874954039442),(1707,12281905216),(1708,932341339932188702),(1709,62266099600464606927257622),(1710,936862533691826311),(1712,9150675058121249792105),(1713,54408119017795615619891334),(1714,1116991675178483832),(1715,9298249001915302977622),(1716,132506722083019),(1717,932341341542989959),(1718,139104597115068),(1719,62871780364736984255660168),(1720,6789226075724599992467),(1721,103366643605651),(1722,846779546229653676),(1723,72845455270019982231797816),(1724,1139543211641249949),(1725,139104060448956),(1726,842273747646120104),(1727,4501523526773063172146),(1730,950362888018804883),(1731,120959836577949),(1732,102816283967627),(1733,6789226075724801294471),(1734,932341341543014535),(1735,644062579161038879),(1736,1094478076094898346),(1737,98967590600810),(1738,6457018031068129869854),(1739,846779546028318867),(1740,85222285762590),(1741,98967590625448),(1742,6494042126903478927390),(1743,842270998262898835),(1744,927840490828922958),(1746,846779546565165203),(1748,15435948079),(1749,73148276782031671162241056),(1751,73148314112429463764107424),(1752,486447588594638895),(1753,5756032695184325312527),(1755,4243215040154167599151),(1756,12483256435),(1757,963853886832238615),(1758,837769589873303595),(1760,1008905284121591904),(1761,6862981525173181931655),(1762,963870386016215063),(1763,1035926881885814886),(1764,569508638435044727787111186479),(1765,1085495067438088337),(1767,355810211233259542),(1768,131955220668523),(1769,549472143847866394),(1770,36573806464468972835561497),(1771,123153691926624),(1772,968367938397724810),(1773,134705208270977),(1774,3468280645673778593809),(1775,532543),(1776,516143),(1777,576527829895462971),(1778,1135007169910759478),(1779,1013429227197423769),(1780,13825335343),(1781,136355549028417),(1783,1035911484024561697),(1785,67706560945655459191447566),(1786,1121528812259319953),(1787,4612231017210728382493),(1788,792729753027199111),(1789,123705595469969),(1790,117656402239574),(1791,963817602411536399),(1792,8744598960837414461610),(1793,846779546430816403),(1794,842269349196734606),(1795,7896048723000072126550),(1797,114363102445583),(1798,133605428256915),(1799,1040445877024596103),(1800,563012083009699899),(1802,932341891634380939),(1803,1085484072322023559),(1805,932356185285410951),(1806,954873082702602381),(1807,797205857883873312),(1808,5276160652335521194009),(1809,7600567518458448183328),(1810,562985691509096480),(1811,6715006691184377847834),(1812,8892294512816187367510),(1813,576529479162904635),(1814,819702965232467994),(1815,75263602025642968384438417),(1816,1013428677307007121),(1817,67706560945655459191447578),(1818,8194393095520625958989047787683869),(1819,1094492369409720377),(1820,792729753094307879),(1821,792729753093464079),(1822,7674777879852872949902),(1823,133054732394574),(1824,123705796829211),(1825,1139543211641364653),(1826,64684246671374755394920582),(1827,544999333096521784),(1828,131955220668463),(1829,9150404794861318774800),(1830,8892285520462151540905),(1831,1139543211708489904),(1832,1049465169229701263),(1833,941305654340493343),(1835,12483272827),(1836,134702188167317),(1838,37783396267791063751852061),(1839,65289410679062857111486612),(1840,6936818040514165293194),(1841,74960116007446329566691358),(1842,123159664664662),(1843,3209999211442194341917),(1844,7651246110),(1846,846779545893945483),(1847,76472675437228434505547921),(1848,9334894775043940892811),(1849,113256207859745),(1850,8707655931444491026493),(1851,7859033637662647066764),(1852,4464548950739385712671),(1853,62870046285209169762017416),(1854,69517699032671230961770526),(1855,16241352734),(1856,6752197464743073595422),(1857,138554572234864),(1858,851283145185796126),(1859,65591937173778705698422924),(1860,64684505060910222651138134),(1861,9150512902143969075257),(1862,74960116241692341310070841),(1863,4722659249833994739744),(1864,1080962878159519856),(1865,1135039612819316912),(1866,9335174030110903369933),(1867,102262836715584),(1868,98967926169768),(1869,16241868923),(1870,133055269265494),(1872,113262180917326),(1873,136351925100664),(1874,12483256350),(1875,133053390217246),(1876,517972787932512298),(1877,102266796204086),(1878,16912441374),(1879,247725470450499606),(1880,138554706968699),(1882,1085497266461581488),(1883,8264573738418553749530),(1884,10201341985),(1885,83569393803297),(1886,26297051441430848226975769),(1887,954862089062776981),(1888,6862837345655286128655),(1889,9298122867041077305433),(1890,8486186877131357364311),(1891,4501487472134567878682),(1892,1085468127255675049),(1893,8523373161384681005198),(1894,9298244507665215881385),(1896,65288783476259049662759048),(1897,65289853522526062416937096),(1898,8855401009271242760281),(1899,7895909108658951888924),(1900,995407130697097386),(1901,73147908135406415270502539),(1902,130304208887976),(1903,76473708765689469635887285),(1904,97318457401482),(1905,9150269686874108518416),(1906,102264782938136),(1908,4612235490020338933786),(1909,1134992876326101017),(1910,1080949682677350433),(1911,1085491220019675289),(1913,4169428079254035374094),(1914,117654052954134),(1915,139103322112160),(1916,842273747645841542),(1917,6789226075724599992455),(1918,9150593984536695742522),(1919,133056342933615),(1920,138553901154415),(1921,1035951073422860384),(1922,623986464931924225894860177440),(1923,126456320352314),(1924,126454307086364),(1925,648576623611994127),(1926,133605428486346),(1929,139102315413531),(1930,74961665921321318558793817),(1931,1080966173405634672),(1932,9150666047630171045977),(1933,9334894775044343488650),(1934,123153557487675),(1935,123157785567328),(1937,1085468127255666827),(1938,4464621008332886638617),(1939,139102315061402),(1940,1139513522344280211),(1941,1035908187906162799),(1942,76471457997163262328856714),(1944,76473708761179823500034248),(1945,12483747926),(1947,111064097464459),(1948,9335020891779043483802),(1952,76471457974645814887399488),(1953,16241352768),(1954,126450683093025),(1956,83570333638680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3844f28bf91029 0x17448f85130d42 0x2cc00a80a90a46 0xd940f940eb806e) (w 0x1a9c35086870247 0x148c059891f0a26 0x4a602e80a9002a 0x148c02e8123123d)) (q (w 0x48e05980150152 0xa4458682b70fad 0x7cc4d289530142 0x48c342861f0c3a) (w 0x170c2ff80b502a6 0x12fc27f83f90252 0x319c0bd83dd0b5e 0x1a9c35088f51582))) (q (q (w 0x243c291891f0a26 0x147c29083b31242 0x25dc06580a9002a 0xdc324857500ba) (w 0x140c59888148197 0x281407589e506a6 0x2cc28986a101c2 0x17144bb80370c92)) (q (w 0x247c57380cb16b2 0x54054852300ba 0x284512895281c3 0x18741a688df042a) (w 0x27941a9861f102a 0xfe403f8a050d02 0x10bc21a84ff0a06 0x32c5ac85c501c2)))) (q (q (q (w 0x1a9c3508ae70aea 0x148c48f8b990a26 0x2a44908015121e 0xdc3248b2d0166) (w 0x13fc218401580ba 0xdc320801480bb 0xde150848c802b 0x2a61d8847d1571)) (q (w 0x18041f6820b0091 0x2ce45b839c8093 0x2fca065c4e10acd 0x101c1fd40e18452) (w 0x48e181867081d7 0x2d42094c411154d 0xb6c07b415388a2 0x1ac20f7c12f026a))) (q (q (w 0x28743fc41f3802a 0x37442ee888c846b 0x62c0c0872a84f7 0xb16739884c856f) (w 0xc4e437818f105d 0xc5641581870eb5 0x1e421aec3130f3d 0xde63b9875502fa)) (q (w 0x2bb21d1c1870e95 0x542a943b9802a 0xffe00a8b2887e3 0x20ba23ace1f0bfd) (w 0x20b2255c8270bc6 0x2142256c8270bce 0x378a25bcdd104f6 0x1ae441844bb802a))))) (q (q (q (q (w 0x542aa45498d6a 0xe8e0c083a28a97 0x215a2a6c4651a3d 0x20c22a9c8270d7e) (w 0x1e622aac94b1bd6 0x234441587790302 0x21342f1886e8abb 0x5ce00a81728af7)) (q (w 0x4ba2c7c2970e41 0x33e22d9c0e7021e 0x1b1441845b5812a 0x137448b45bb8d82) (w 0x171646a88308b7f 0x251444f86bf106d 0x1d340c887688c47 0x1a1661387a68d03))) (q (q (w 0xde61bc83a30d01 0x1a063c28181106d 0x2aa343c37f1549 0x8943eb46a182ae) (w 0x73476646a7856a 0xd34353834a8d57 0x1abe0f48b7c8d4f 0x8b20bac01502e9)) (q (w 0x37e2358c07300ea 0x4e40ba46b5852a 0x152463f88368e13 0x1c5e11481be8a93) (w 0x1cae44281d91011 0x5d23a5c0151635 0x5456d47d38126 0x1f7600a88e88fb7)))) (q (q (q (w 0x1fbe3b481950e59 0x20023facae310e9 0x26401a481594da 0x23565a38732919f) (w 0xadc3f748e78f1a 0x215c2f18890856f 0xbbc13a8e3a8fdf 0x23a600a839d02ee)) (q (w 0x12ba0bbc01502ed 0x542ab44af802a 0x5e600a81788aaf 0x12ca2a8c0150aa1) (w 0x5425a44b3802a 0x12c600a84b0896b 0x108a210c0150841 0x5420f4423802a))) (q (q (w 0x109600a8424883f 0x2d2a45fc015117d 0x5455148f5802a 0x248600a8c3e923f) (w 0x34ba1c3c015070d 0x5435b4935802a 0x6ee00a81ba8d6f 0x1fca0ffc01503fd)) (q (w 0x5459f47f3802a 0x251600a8be29277 0x2e824a5c0151a71 0x543744953802a) (w 0x255e00a895a8dd3 0x11da4adc0151c21 0x542be4477802a 0x25c600a8e2a8afb)))))) (q (q (q (q (q (w 0x356a4bac01516c9 0x543704977802a 0x25ee00a8ddc8dc3 0x2d824c0c01515b1) (w 0x54561499f802a 0x230600a88c0934b 0xeea4d9c0151de9 0x5401043bb802a)) (q (w 0xdde00a83768043 0x1faa2f8c0150be1 0x17840f94015802a 0x272618f8a808fd7) (w 0x227644e86b91065 0x27362778a4b0a46 0x115c540866b17f5 0x27445508a4a93a3))) (q (q (w 0x191432189cd15fe 0x13bc5dd49cd88ae 0x274e3518ab493a3 0x274448b89c910d5) (w 0x151c443486b913a 0x215432b8a010c86 0x221e4358439139a 0x1d1444380870f45)) (q (w 0x273442a886b08d2 0x371408b878c90ab 0x21ae6fe8868822f 0x137c22b8ae917bd) (w 0x1d5435c8766910f 0x222c35c882c913b 0x274612585fe939b 0x12ca4eacdc90fed)))) (q (q (q (w 0x76475749e181fe 0x279e23984b093cb 0x5da4f4c1170965 0xedc21249ed822e) (w 0x216435c8826884b 0x1e9c35c879093df 0x2156320885493e3 0x107a502c6b91125)) (q (w 0xedc25a4a0b87de 0x28ee07c8176944b 0xfb251fc6b90e91 0x1e52524c02d0046) (w 0x294642587fd1206 0x217c3ce89031009 0x29861f7842094b7 0x11cc5124a658a0e))) (q (q (w 0xae01581f094d7 0x12ca536caa10ac5 0x2941384a71876e 0x296a543c1f119fe) (w 0x296e40288190552 0x2a6e1358e5104dd 0x22fa551cdff0e75 0x37ec3c04aa581f6)) (q (w 0x2b0e289854a9557 0x23c2562c07302c9 0x24c45f48f18516 0x2b6e550856695b3) (w 0x159a571c54310e5 0x117474a4ae78a4a 0x118c22e8baa95db 0x2c3609c81729603))))) (q (q (q (q (w 0x1a5a58dc07f02ed 0x25c21a4b298822 0x2cc60eb856a965b 0x10cc4d083f90e25) (w 0x2d2e0498422967f 0x1d125acc4390a95 0x35c0b54b618516 0x2dee0c787a296cb)) (q (w 0x4625bec4390aad 0x30f25bfc007001a 0x31c02d801f03ee 0x5dc0ba825d04b6) (w 0x7de1ce839b059a 0x3052166c5cb1905 0x147469f4b838b96 0x2e1604981f68a3b))) (q (q (w 0x7ca5ccc32d0175 0x3c45cc4ba18bbe 0x2dec4194b99824a 0x4bc45480c296f7) (w 0x2f4e4658eb09773 0x39ea5f1caa10ad1 0x6045554bf9812e 0x20cc5bd88730f46)) (q (w 0x1d140c587a29557 0x1e8a555c8331556 0x20cc5558763030e 0x123c4658e9a97f7) (w 0x1f8e06b87e297ff 0x232c0a68d85090d 0x2ffc74d8c0186de 0x10d41fd4c0998ea)))) (q (q (q (w 0x1aa45fd817700fe 0x102c1d983db118e 0x305607d8a02981f 0x2ffc25287a3181e) (w 0x2a7c20588b50ec6 0xdbc74d4c0f9812 0x303c26c840b0d2e 0x12e45e94c0f9812)) (q (w 0x2ffc5cb8c09181e 0xd3c16a87e2972f 0x123c030806d02d6 0xdbc49b88cb1b0e) (w 0x2e5c63a8e9b0292 0x26961bf89a48fc7 0x21ca026c3e90099 0x16142834b978ac6))) (q (q (w 0x2f4e792889a8b0b 0x2e5e21c843b172d 0x1a9413f8bfb1709 0x21143e8869d0d52) (w 0xdfc4194b8590fe 0x40c0458e3497ff 0x22d40b9817510ca 0x1e0409c87630f46)) (q (w 0x1f8c611889b17a6 0x1f44422887f16a2 0x2ffc24783b1075e 0x2ffc0f984970bda) (w 0x1f8e5bd85df0d86 0x1d8c1a98317072d 0x13a427586951136 0x1b0c13f87e310e6))))))) (q (q (q (q (q (q (w 0x1f8e24c849717fe 0x308c09c8ab50f45 0x13ac432876317f6 0x123c1d883af14f2) (w 0x2ffc3b64b7b97fe 0x126424b869506a6 0x362a3b6cb7b10e6 0xc0c186880b0222)) (q (w 0x25841a0871319fa 0x24fc55c8c231906 0x123c1d78e9b06d2 0xd4c348824b17fe) (w 0x21cc24c84970d2a 0x1db43b18b7b1556 0x17945ff81f30762 0x2dec43986c5111e))) (q (q (w 0x2ae46fa8a288edb 0x123c74d83691906 0x1a541a986910496 0x126424b87e3112a) (w 0x1db444d83b10d8a 0x1b140f98b7b10e6 0x223c2f28b7b10e6 0x3bfc0f9476d97fe)) (q (w 0x15b6563856c8fc7 0x2692514c52315c5 0x177c45749a58bbe 0x35f466448af9bc2) (w 0x20c2571cc831557 0x1a8c5204b7b9de6 0xbe401a4bd38606 0x262402784b3076a)))) (q (q (q (w 0x53c0b8890b104e 0x1cdc0c289e30272 0x9cc1388229052e 0x73c18d883517a6) (w 0x20444b9882d0f7a 0xe7c3aa80fd1252 0x24a440886c90f22 0xc6c364404f92e6)) (q (w 0x204402784d3106a 0x1d543de89731252 0x2c94418404f873e 0x27c0e041718c42) (w 0xae46cf42f99ad6 0x2f4e3288c9e8637 0x12ca55fcc95157d 0x6143aa4bff80a2))) (q (q (w 0x303e26984b29813 0x242c15c831b0601 0x25cc0ee8d6b18ba 0x307e49488110f7a) (w 0xd140e080a11685 0x1ab435483010572 0x8a410a87bd03ba 0x2d0e4b989291022)) (q (w 0xa54269817111d9 0x20b452b88350042 0x1d5428586510c8e 0x242c0a7810d01ba) (w 0x193441986a30062 0x20a43de897303ba 0x20b2086c9291022 0x4343288b430ade))))) (q (q (q (q (w 0x8a43de864d1066 0x4364b989291022 0x1ab435480a11891 0x14945a0417192e6) (w 0x374415850b0a46 0x5c44858021029e 0x8540e786a305fa 0x25cc49488110452)) (q (w 0x5c63de8647106a 0x2846fc820b0069 0x5c418082b90382 0x434328882d0ade) (w 0x774326882f1066 0x24a440882290f7a 0xd14565410d92e6 0x134c4bc41718572))) (q (q (w 0x20a43de81110eaa 0x53c66642fd81f2 0x25e417e890a92f3 0x5c41808647106a) (w 0x8a4086882717a6 0x1ef44b981dd0c9a 0x9ca086c9291022 0x20d20b8c1511db6)) (q (w 0x1944323882d14c6 0x307c418882717a6 0x20cc417810d1d92 0x194c3de89730c9a) (w 0x3624408410d8f7a 0x54440842fd9252 0x18846ab4a579252 0x20dc417856f0c1e)))) (q (q (q (w 0x20b43548a571ce2 0x20cc17e82a10ca2 0x4343de89730452 0x362217ec9291022) (w 0x204411482fd0576 0xbf63de89731252 0x2641488b7b0e6d 0x3254139826b00fe)) (q (w 0xae46be81c11052 0x43418086530562 0x20b4494881105fa 0x183e3de89730ca2) (w 0x20d4645863f1061 0x8941308353105e 0xd443f88647106e 0x242c15c814f1e82))) (q (q (w 0x434419860f03ca 0x1944494881105fa 0x1ef432687bd12e6 0x14460788348c1f) (w 0x4443aa86510c8e 0x194c41489791216 0x106c17e860f01f2 0x183e3de89291022)) (q (w 0x10dc32883ef1529 0x35ac0508031042a 0x209c35686a903ca 0x193441788330c1e) (w 0x14fa31fc9730f7a 0x98c328882d057a 0x209c3de86ad0d52 0xaf64b982150c1e)))))) (q (q (q (q (q (w 0x4346ab86571915 0x19444948811044a 0x20c252bc7bd12e6 0x20b42b78a57136a) (w 0x1aa410a82bd0ca2 0x20bc41987bd0d5a 0x24a44088f41106e 0x36418d8973021a)) (q (w 0x193431f890b1872 0x1ef432989291022 0x27c17f827281b3 0x24a440880d90452) (w 0x183c41387bd12e6 0x70417d8d6a81b3 0x53c0de42bd8572 0xaf4180835103ca))) (q (q (w 0x36417e860f104e 0x1ef4494881112e6 0x247423f893e85ff 0x343c1da8435121e) (w 0x99c0de80211056 0x15bc18081d503ca 0xbfc112882f1afa 0x191c32688351066)) (q (w 0x364328882d05fa 0x1a8c086860f104e 0x1ef44b989291022 0x83c13c8a4081b3) (w 0x1a8c0a789e31922 0x20d42698a930606 0x98c1cf87550c8e 0xbdc3298829009e)))) (q (q (q (w 0x24a4408897301b2 0x2ffc3de8651105a 0x20d4269879101fa 0x20a41cf87550c8e) (w 0x3643de86510ca6 0x434010882a821b 0x20d432886a30012 0xe7c3de86470652)) (q (w 0x24a4408897301b2 0x242c0508bfe821b 0x3f402784d3021a 0x191c17b8829106a) (w 0x25cc3c886510ca6 0x3641cf87550f7a 0x18c17a8350809f 0x3644b9804f0452))) (q (q (w 0x43649488110f7a 0x1fc41798c3704d1 0x54455f8e7106a2 0x43465480070f7a) (w 0x25cc02782291942 0x13e494881101b2 0x252a06cc6050b11 0x119c3d9410d8872)) (q (w 0xbd64c0873685e7 0xbf612c8b8b0df1 0x13cc26f86a31e09 0xc6e710843285ff) (w 0x1e9c17f832995d2 0x1a8c29b8b6702f6 0x13cc44e84df10d6 0x15243118a8108ba))))) (q (q (q (q (w 0x1a8c19442ff920e 0x2a0422e84df10d6 0xbfc3c281910a92 0x241c31184f3113a) (w 0x1c0217fc9f1106e 0x152431188550c0a 0x15bc5724329920e 0x222c42a869f1126)) (q (w 0xca42058b371a96 0x21ac2a48a8108ba 0xbfc483862309be 0x11741f9831a85ff) (w 0x1f7c15187368637 0x1ae45858093010e 0x5ec18d89ef05fe 0x11742778aa10ad2))) (q (q (w 0x137c43584f3113a 0x241c2a486231502 0x181426f8c470d46 0x2a042778aa110aa) (w 0x27c448385490c46 0x115c5608a4a8547 0xbfe48385490546 0xbfc18dc5ab1541)) (q (w 0x241c31185491496 0x2f841f642ff8546 0x20ba194c1f1004a 0x2b042ce8b87140a) (w 0x273417f89ef10d6 0x241c42a85630c86 0xa8e31185490546 0x1cda1cfca0b0a0d)))) (q (q (q (w 0x1a7c211460f947e 0xa8c21c82ff13de 0x273432186228847 0x21ac0438423076e) (w 0x11a430782ff13de 0x27c448385490546 0x3c0058d628547 0x6f611481bc85ff)) (q (w 0xa8a211c6a31301 0x932151c6230c8a 0x152621980bd00c2 0x3702307c2971add) (w 0x20aa311cc910d8a 0x16ee2dd88710d86 0x20b44198db70ff1 0x21cc6db88008c7f))) (q (q (w 0x1b1431f46b990da 0x1ae60ff863f8d72 0x253c2aa81ab0e61 0x1c06151864f0c8a) (w 0x1ece41086bf1021 0xa8c4a787310aa9 0x1c04f8d4e8fbf 0x353a435c22b045e)) (q (w 0x224e1168b69000e 0x227643686c51059 0x20ba483c1171635 0x38ca48ec86f0d8a) (w 0x2e4a4b9ce270d8a 0x190431f89051942 0x180231fc3030c8e 0x188a4dac5ad0412)))))))) (q (q (q (q (q (q (q (w 0x27361518b8305b2 0x21ca4f7c2a91205 0x16f4069856f0d8a 0x87c44e869f0d3a) (w 0x1fe2069c905123a 0x7fa2dec8010d8a 0x2e0c31140d381a6 0x27c615186970d8e)) (q (w 0x148c2b1876b02a5 0x1c0432182a30b76 0x45c0b94a058fbe 0x290663d88ff147f) (w 0x1ae252bc1390d46 0xc0c35189050db6 0x1b6e52b840e8d73 0x53c28280f30945))) (q (q (w 0x27ac23f8bc481e7 0x10a413880f31846 0x1ae4570830f0db6 0xb6431183250406) (w 0x191c2f985f70ce2 0x1a5438086430c82 0xec41d78bab179a 0x281439887df0c62)) (q (w 0x26d433840f38546 0x45c25a46b98b5a 0x23fa36dc435076a 0x34a4f6cc7b13da) (w 0x2e2c2fa886b1536 0x1ae44e686230ce2 0x1a545e685c301e6 0xebc1d886311756)))) (q (q (q (w 0x190432186470d46 0x281439887df0e02 0xc8c33840d38546 0x315a435cddb01e7) (w 0x18044358623136a 0x12421686da94af 0x35c00480dd14ae 0x191c2858473090e)) (q (w 0x172c2d585591cca 0x2ccc1f983b31356 0x1cc406987010c82 0x34e50282a30fbe) (w 0x4e463d897311fd 0x21cc36288328db7 0x2926524898892e7 0x1f7c32386db01a5))) (q (q (w 0xa8c50287311cca 0x27c03740d38e02 0x1b6e1fc8ad117da 0x22ac63d890711fd) (w 0x19c419186470d46 0x1a2435c86230e02 0x1f7c2d589ab0b96 0x1cc4069892f08a6)) (q (w 0x283a483ca050546 0x241c281842d13c6 0xa7419180490db6 0x1ae433886230652) (w 0x1a243008a4900fa 0x26ac22985ab0b96 0x34c497852b0a5e 0x191c3218a050e62))))) (q (q (q (q (w 0x16ea024c2a30fbe 0x15a203ec55509de 0xa8c29183e10352 0x20ba069c04909e2) (w 0x1bda194c8910d7e 0x3d446d87b306de 0xa7405181cf0012 0x9d415186a303fe)) (q (w 0x1afc64840a380fe 0x2d9428540f59aca 0xdc40e586db828e 0x28c14a80a101ea) (w 0x148c27880d30652 0xebc464899709de 0x172c3f383f907b6 0xa8c1f083e70bf6))) (q (q (w 0x2272051c04900fa 0x34e4b986431736 0x34a37bc6a313d9 0xfbc2e1869f0d3a) (w 0x17ec051894f123a 0x1241f3807d07c2 0x28e051894f0c82 0x34e4a789b51399)) (q (w 0xf6c03e80a3071d 0x2902051c049075e 0x4e438086a30c8e 0x123c58284e91846) (w 0x28c1f983b30546 0x56c0d447df8092 0x115c2b48ac702b7 0x126434a87df129e)))) (q (q (q (w 0xecc2478c23125e 0xa8c051804907e6 0x155454085ba8fbf 0x1f7e02483f30fbe) (w 0x2ccc2b4815b07a9 0x148c274850d097a 0x1c042aa85bb09e6 0x56e3ef82a30092)) (q (w 0x9b42478bdd090d 0x124380892f148a 0x56c3ef82a30146 0x71c0e580f48093) (w 0x281c13680a38392 0x253c22b852315fa 0xa8c3ef815b0092 0x1d9435f87548093))) (q (q (w 0x1e84361879082b7 0x1d84361875487ab 0xa8c09c89188e03 0x20a436188628fbf) (w 0x1c043ef89d3120f 0x137c5408aed07aa 0x69c0bd85630546 0x3b2a4dac0490ad2)) (q (w 0x17242ff84fb016a 0x30124e6c3ad0762 0x2d446449ed9466 0xecc39083db140b) (w 0x36c430781fe8e43 0x1224283824d07de 0x274c0ad460f8b86 0x1a541b482591e26)))))) (q (q (q (q (q (w 0x1c841d78499091e 0x29e44f685cb01ea 0x15544a38af7139a 0x5ec2b182a3136a) (w 0x56e0248569034e 0x34ec30781cf0099 0x69435187b306ea 0x16842e58049034e)) (q (w 0x308c24c86950652 0x158c24783af0ad2 0x1522026c5550546 0x3d404d803b0536) (w 0x13449f83690146 0x16845c486950b96 0x6941d78499091e 0xa8c0d585610092))) (q (q (w 0x56c2b485630aaa 0xf6c50289968077 0x15540d5803b09f6 0x15a40d385630546) (w 0x2ad201dc15b0092 0xf5438089070fbe 0x13bc27489c90766 0x5ec0d3803b09be)) (q (w 0x12435185630ad2 0x13644d6403b8546 0x17242e1869f0d3a 0x247432089730ade) (w 0xa8c4f88643113a 0x253c02485bb1bea 0x9c21a404d8076 0x11fc0e5809b0a92)))) (q (q (q (w 0xecc57f84a31712 0x19c42d585f50c8a 0xdc416f8643009a 0x188c6ed869501a6) (w 0x37d44f885cb0b92 0x12401d894f0b76 0x11642dd403b8546 0x18fa026c04908b6)) (q (w 0xa5c33881ff1126 0x190c300868f0d12 0x149c2d589ab054e 0x12415186a3125e) (w 0xec2dd894f009a 0x28e4a78645009a 0x72c46d8ccb1209 0x140c03f809b16d2))) (q (q (w 0xf6c1c788c9165a 0x172434783b3123a 0xa9c31182750546 0x7fc4a78df5092e) (w 0xec05181d7052e 0x1a8c2dd8049009a 0x12433585fa8093 0x1344a785bb0146)) (q (w 0x28e4a488288093 0xa8c01d85230091 0x1b14426403b809a 0x1eaa024c03b104e) (w 0x27a2026c92f063e 0x22741db84f50c8e 0x253c2718e650092 0xec151804d0992))))) (q (q (q (q (w 0x1622026c5bb129e 0x2c4a069c22d00da 0x1320adc6290d12 0x1012026c94f0c86) (w 0x16ec15188a90bee 0x129a153c04d129e 0x16ec01d832d08c2 0x2e02194c04d1152)) (q (w 0x1a4448e84730c3e 0x1044619869d0a0e 0xec320897308da 0x33cc44e894f0546) (w 0xa9c194846d0822 0x22a42dd894f0076 0x2ae2026c04d07c2 0x13422e855b0076))) (q (q (w 0xca648d804c854f 0xa9e194848f054d 0x70e30e81c319a1 0xec1d88497094d) (w 0x8d645b82348653 0x29e41bac5231625 0x101601d804d0546 0x1014236c5350a31)) (q (w 0x101602683290546 0xca401d83750545 0x125e026840509be 0xa8c24b8535063d) (w 0xc7e0268405054e 0xca415185831e61 0xa9c18f860510aa 0x20b21f3c3e7009a)))) (q (q (q (w 0x3d2202c8890d7e 0xf9c20285a91706 0x1343028855054e 0xa8c18f86970d8e) (w 0x125e585894687cf 0xf9e15383e70bf5 0xec2a98093128d 0x5ec351849689b3)) (q (w 0x29e405182a70ad2 0x215426c8ac70eca 0x1724026831f0c0a 0x1a8c0ff82a307ce) (w 0x1d54640849689b3 0x1a8c0ff84d90d7e 0xa9c2b4817b0076 0x172453c80a3158e))) (q (q (w 0x181442a82a307ce 0x1012153c04d063e 0x70c23986490f8e 0xa5407a862d103e) (w 0xecc05182a7132e 0xf9c2e585c914f2 0x154c15183290992 0xc7c30288550076)) (q (w 0x1341518523009a 0x20b436188848147 0xa9e4f38b0881eb 0x13cc38080fd13cd) (w 0x132426f890707aa 0xf5218fc555009a 0x1a8c3678139156a 0x5ec2798701120e))))))) (q (q (q (q (q (q (w 0x1f41d985351b5e 0x155426f82a309d2 0x28c18f804d0146 0xf5407e82a6863f) (w 0x241c264831f154e 0x14d4279870109be 0x1f42aa84e90766 0x136151804d0146)) (q (w 0xec41386c310a5 0x14e40d2856680fb 0xc7e1db841e8147 0x2d42194c633195d) (w 0x155415183af0762 0xf9e084842287ab 0xedc1ea8a0b1665 0x191432080f5120e))) (q (q (w 0x1a7c2b184390c86 0x3d62dd8555009a 0x3d21eac0f7025d 0x3d615185bb0a46) (w 0x2ae202bc8fd00ad 0xe4c33844058b92 0x107e02682a31bb6 0x108e006806d197d)) (q (w 0x33ea24bc2430bf9 0x1afc39b44d98a46 0x5ec38444e38e8e 0x253c02b86a3128e) (w 0x13a607a82a3009a 0x1a7c2748a610a19 0x13402b855f0872 0x2eec4a780f50546)))) (q (q (q (w 0x13a6151804d129e 0x21c27184691775 0xa8c4a7894709d2 0x1cda271c0f5009a) (w 0x3222274c73d0d8a 0x1a5433882d9199e 0x18c42e585f30bee 0x341448d8bab03fe)) (q (w 0x148c2b1845d08c6 0x48c59c44ef80fe 0xbcc19685f30c62 0x32245c58dc28247) (w 0x48c30085ad180e 0x9c42de8e6503aa 0x191c3218645130a 0x21c274829700fe))) (q (q (w 0x13bc47f809303fe 0x1a8c151804d09c6 0x16ac300412381ea 0x149c497832d05e7) (w 0x7fc27482970246 0x13bc47f8093010e 0x3d402682a30d46 0x34c115412389c6)) (q (w 0x1a3c322863f01a7 0x188c6ed841f0ce2 0xa6414d81ff0c86 0x180432086a3052e) (w 0x14ac29383b30b56 0x13407a84e30a46 0x56c57a422b8546 0x82c33883ed0c8a))))) (q (q (q (q (w 0x180401d829d137e 0x14ac29383b30b56 0xa8c02680f509c6 0x48c46d415b8456) (w 0x2414384834c853b 0x172c24b823b053a 0x48c35181ff02b6 0x2474297855d11fe)) (q (w 0xecc2d5860104ea 0x3d4271852b0a4e 0x1bda0adc2a30a46 0x188c43586470c8a) (w 0x8ac0ad82950522 0xecc2d581230c02 0x13407a852b0a4e 0x56e151852309c6))) (q (q (w 0x19142de83e71cc9 0x13a447f84e30c8e 0x15741d9815b08ce 0x148c295852f0a4e) (w 0x138a0adc2a301ea 0x15042de422b8c8e 0x8ae47f81230456 0x138c11586451cc9)) (q (w 0x3ae40c3882a8457 0xa7647f89010477 0x4dc09a802f1c89 0xc9402086450426) (w 0xf9e2d686470536 0xf9c3118ddb1285 0x31ec2ae8d79053a 0x3d4026822b02f6)))) (q (q (q (w 0x8ae0ad82a309c6 0x48c6e3854705f9 0x11e45e686430872 0x19c4194803b080a) (w 0x11742318bab0be6 0x13467d86310ac6 0x138c115815b01ea 0x151c52d429d8546)) (q (w 0xc940d4836f04b2 0x11e43238303053a 0x1a542f984050ce2 0x11a431886431756) (w 0x33ec21c845d08c6 0x8ac42a85630ace 0x13401d82a302b6 0x3d609184e301ea))) (q (q (w 0xb64091c9f70ce1 0x56e31985630d2a 0x1341518b010ac5 0x1f401d85530092) (w 0x9f41ca422b81ea 0x7fc3a78ca2853b 0x36843388303053a 0x8ac2e185cb0be6)) (q (w 0x213c42883530ade 0x18c432187390d2a 0x158c67d815b08d2 0x209c351869f0d3a) (w 0x15c0bd855310aa 0x3d403e80490076 0x12201dc2a3009a 0xa8c07a803b0a46)))))) (q (q (q (q (q (w 0x12604281748077 0x255c026cda903e5 0x3d601d81f280fb 0x5ec75c89110629) (w 0x8ae02681fe82b7 0x1f214ec9ab1755 0x3a6c33885f51536 0x2c5c582d9045e)) (q (w 0x1ae434a87bd0076 0x128a03ec5cb0c62 0xa8e16f81cb08fe 0x37040848cf902ed) (w 0x1fc1518ad70022 0xbf403e83d1086a 0xfe431886950d72 0x190457f83b3125e))) (q (q (w 0xe0c32387bd0e62 0x19145a9829d0b96 0x32443018dc080fb 0xd4c34586b90ce2) (w 0x2c3428542fd8b96 0x2434243810919f2 0xc563de88f70f5e 0x45c4ea8a2f02e5)) (q (w 0x2e4c6d481af01a2 0x31ec44981ff0db6 0x37d414a820b00f2 0x1a5433483150022) (w 0x1cc43208a0705fa 0x191c3de864516a6 0x180413a85cb0706 0x364c795895285fb)))) (q (q (q (w 0x1ae40078c830022 0x190401d82fd0d12 0xbf632387bd0b96 0xca627f850301c9) (w 0xca61948b1b0865 0x72c2438ad1138d 0x45c08d815b0652 0xb6c16c83230d2a)) (q (w 0xbf4319867105a2 0x1f41d785ab1492 0xa742e587bd0706 0x1904323864516a6) (w 0x377c027407d8c86 0x172c2a58dc082b7 0x114c01d8bab0872 0x116c22b8c7b089a))) (q (q (w 0x28c43bc429d80fa 0x152c01d882b102e 0x114c3e5855885fb 0xc0c01d82fc8653) (w 0x224c58d827085fb 0x10e419482fd1726 0x56c22d845718f6 0x80c32081cd0706)) (q (w 0x19c419281170412 0x156431886450b5a 0xe6464242fd8c8e 0xe647a143298076) (w 0xbf41a9832901ea 0x190431886710606 0xec14e85ad0ab2 0x1f422d845718f6))))) (q (q (q (q (w 0x2eaa14ec15b0c86 0x114c16c86710be6 0x18cc6b68633089a 0xa7603e8453053a) (w 0x20a426883250ea9 0xec08585571922 0x1914513810b8606 0x10e401d8bcd0706)) (q (w 0x56c22d845718f6 0x48c16c830306a6 0xa7428989f30d2a 0xec2a5407d80fa) (w 0xbf62f0886e853b 0x323a194c8b903fd 0x101434843958522 0xf9e1be81f287a3))) (q (q (w 0x1f432387fd104e 0x190c03e83070076 0x107c3208e3e883f 0x61c59e441f80fa) (w 0x1a3c1a1850c88c7 0xdfe1bf81f2892f 0x1dd2251ce8b104d 0x56c07a44e38302)) (q (w 0x13be22d85fe89d3 0x30227ac64d1c6d 0x380a29ac0990072 0x3bba2a3c8f71c0e) (w 0x23e22a4cd03162e 0x9622a9c03d0222 0xcdc0614555829a 0x1fc0ba455b90c6)))) (q (q (q (w 0x158646988628abf 0x622d0c36b1d11 0x2c474345bb829a 0x173451d812e8163) (w 0x16f603f87970f7a 0x219c2b0c32d0ac1 0xc9410480c30fca 0x71c09a8073012a)) (q (w 0x20a43ff85cd023e 0x1042de80e701e2 0xfb470e45f38342 0x83c43385610186) (w 0x1f9409a83250412 0x17cc04c8029005a 0x1ffc2e685bd01e2 0x158641480410342))) (q (q (w 0x30a2dec5a90c01 0xcb2230c07708c2 0x35dc0d080b101e2 0x11845828867125a) (w 0x16ec01d80410342 0x3a722f9c5610992 0x198c2cf885f0c92 0x219c49685cd0be2)) (q (w 0x216c3de8077160a 0x1324414803b1bf6 0x17ce2f988630ac2 0x6842f98e530185) (w 0x20a40208dfb10b6 0x15863cb85610992 0x1f9443185df03ed 0x158413a82930536))))))))) (q (q (q (q (q (q (q (q (w 0x20e43dd885d00fe 0x20a401d87bd0b9a 0x2c1462545618f2e 0x155c21c80bb00ee) (w 0x216c0d087bd0b9a 0x20a401d80411bf6 0x32da2f9c2750ac2 0x33641a9892d0c82)) (q (w 0xec00c85cd0d0e 0x4dc07385f59052 0xa4c10487e50be6 0x16ec02081cf0342) (w 0x180e72980c08be7 0x37ec42d81a10be6 0x15843cb88290082 0x218c19b86028be7))) (q (q (w 0x37ec42d81a10be6 0x1e5c4148041039e 0x2b0c0b343378ac2 0x30421c839906a6) (w 0x173409b83030412 0x37ec42d81a10f7a 0x16ec414803b0082 0x17ce19b84c90ac2)) (q (w 0x71c1d983d90069 0x80c05c807300ee 0x1040d081270412 0x248a093c0e701e2) (w 0x180e05c821300ee 0x180c14985f50fc9 0x49c09a811f005e 0x73c0d0832d10c6)))) (q (q (q (w 0x13242b085bb0082 0x17cc07380f1066e 0x17d601883ec824f 0x1dc09a81c70766) (w 0x2ec104820d00e6 0x3c407381270182 0x158419b84c90be6 0x348a093c0410342)) (q (w 0x150c425433787fe 0xcb42b0c44f10c6 0xecc02180bb0be7 0x23dc113806f0812) (w 0x5a407880e70a26 0x216c2e6807502c6 0x155400c81270b42 0x151a037c1a11bf6))) (q (q (w 0x1be4077816300e6 0x49c2d081a10aaa 0x1be2037c06f0032 0x15540b1807513c6) (w 0x6409385a10342 0x34a443386bd066e 0x58c20b80750df2 0x168442d85cd02ce)) (q (w 0x37ec2aa8019024e 0xcde03780390342 0x2ec5cc85130ac1 0x3bc37c807502d2) (w 0x216c2e6833701e2 0x155400c81270b42 0x1bc01c81a11bf6 0x2ec28985f2866f))))) (q (q (q (q (w 0x3bc37c807502d2 0x10260d085cd01e2 0x2c1443386bd07fd 0x59c0b1812f082e) (w 0x1bc01c83370812 0x49c2d0885b0b9a 0x6846fd85550032 0x1ef42e68a3a80df)) (q (w 0xcde037807f0f2e 0x13241ffc03b07e1 0x58c28980af025e 0x216c0d085cd02ce) (w 0x6409385a11bf6 0x156a057c33700de 0x212c2a584390876 0xcde2e680390136))) (q (q (w 0xec19b8cbd11ed 0x1be403a81690a26 0x16ec05780e701de 0x216c09385a100de) (w 0x1be00c81a11bf6 0xf52057c49f01ed 0x152a093c3af07c2 0xb41e74337888e)) (q (w 0xf5633a81f2879f 0x9c21f0c6c1066d 0x25d4177440983c2 0x127e68981f2882f) (w 0xae137802b04d5 0x33622aac27f08c5 0x173466c455b925a 0x7141b186868ac3)))) (q (q (q (w 0x5ca1b1c6c10116 0xc141b1813b0202 0x1bc3bb85610612 0x217441485550eb2) (w 0x33042e688390f76 0x1e5c55186c10ffe 0x13cc2ad41018fca 0x1d6422c81a70ad6)) (q (w 0x1e5c04985551096 0x216c01d88291546 0x1f943ff85cd0202 0x20a413f8a2a8203) (w 0x40608087e50ffe 0x306209dc5df1395 0x113c219843507e6 0x148c2a1885a86c7))) (q (q (w 0xb0a2aac5cd0a26 0x234c4e7455b81c6 0x20a43f287ff0b9a 0x13c42a641018202) (w 0x158619789170a9b 0x197a2ddccc103e5 0xe7414482850c12 0x32432088670b3e)) (q (w 0xbbc42f88650b9a 0x217c2ed81f305d6 0x219432484f50656 0x344c01d80190ffe) (w 0x17640f940c99052 0x1814142c8611d3a 0x326064803b1a26 0x1e5a144c1e91ad5)))))) (q (q (q (q (q (w 0x155453444f582ea 0xa2c39d8b6f1096 0xe641ce835304ea 0x20a406481d50b9a) (w 0x17640f9867510d2 0xa14324885f0b3e 0x326080803b1a26 0x1a445ae841116a5)) (q (w 0x19e40648a008203 0xec68985d903e6 0x344c01d82851c6e 0x173409c84f48193) (w 0x3260648860850b 0x9c4300842b0b35 0x38a42d481e10857 0x173459744f58df2))) (q (q (w 0xe4c46b45558ffe 0x15562aa88288727 0x2634606814f11ed 0xb7434a85030032) (w 0x26ec27a836913c6 0x17ce00c80c910c6 0xacc31b80ed05c9 0x15642e584f506d2)) (q (w 0x165447b86010bfa 0xd2a076c98d03d2 0x23dc1b482b3050a 0x89403f80a109ea) (w 0x17cc076826b04e2 0x218c32b898d1a26 0x155413a80190192 0x166c1ec83ce81db)))) (q (q (q (w 0x16a40f085bd04e2 0x212c2f181f2850b 0xec74e886101da 0xcec0f940ed9a26) (w 0xec68980ed05cb 0xec17240ed9d3a 0x219c32182e59a26 0x273a076ce9d01da)) (q (w 0x312c41443cf8b06 0x17f47008c9289eb 0x168438f85468aab 0x9d459788288a8f) (w 0x15522c1c7ff0b9a 0x218c00c8583169e 0x21a435986570192 0x20a449689a28b43))) (q (q (w 0x1ef42f9c6570b9a 0x1aac2a3877710d2 0x640648863189a 0x15260d185488a8f) (w 0x218c35585470df1 0x151e00c82250192 0x151c42585e3093d 0x359c43085a10b06)) (q (w 0xe1443483cf0d66 0xcec24f43cf81da 0xb9219dc8690d66 0x15e41e780ed070a) (w 0xb961868abc81db 0x1cea029c0530009 0x1be037838594aa 0x18c434a8a190245))))) (q (q (q (q (w 0x85c07685ba879f 0x3b674e80ed0fca 0x7ae2cd81eb0869 0x278a10bc5e503e5) (w 0x3b224fcca111c2 0x2f544a540ed8076 0x151e43385cd10b6 0xad435385010385)) (q (w 0x4bc2a34583839e 0x2bc0d78997087a 0x2acc297892f10b6 0x8c050873b1096) (w 0x23dc6718df90132 0x1be47148c8d0452 0x151e34a86e50b06 0x49e1f281af024d))) (q (q (w 0x49a287cbc30a1d 0x143c0a6814f0672 0xcb472383fb17aa 0x33ec300885b0ab2) (w 0x1a241d989970b5e 0x18ac30f88670b92 0x18b47148c8d0452 0x18b437c8e290bde)) (q (w 0x64076892d0a8e 0x3b432080c910c6 0x3b42e68a10824f 0xd4c4148d130076) (w 0x285a093c1270673 0xcb41c2450f8b9a 0x18021c2c5cd16d6 0xe7439d8275065a)))) (q (q (q (w 0xecc2d7854794aa 0x219c49683850b92 0x1ffc2e686290c56 0xec07680c910c6) (w 0x49c3f288291a26 0x16bc2e685468b07 0x1a4c34a84150766 0x16f455445478fca)) (q (w 0x2cbc21c827505d6 0x216c0e182a10a96 0x195c2a385310922 0x1f9434a85130b9a) (w 0x143c3028a01061a 0x3b401d8d131052 0x38dc3ff80c910c6 0x49c07686f90b06))) (q (q (w 0x3534470834885d7 0x3b417582b506d2 0xe12093c1270032 0x18ac3f28867125a) (w 0x172c5ed83951986 0x218c3ff812706da 0xec00c80ed0192 0x85a093c8291a26)) (q (w 0x192464542eb8cea 0x49c2f98868870b 0x1bc3bb450f9a26 0x20a43ff85cd0a1e) (w 0x296406682ae80df 0x2cc58a86f502e6 0x1eec42e8dc506c2 0x181419587ff0b9a))))))) (q (q (q (q (q (q (w 0x49c434803b01da 0x20a44338d130032 0x1bc3cb8759125a 0xe541c2406f90ce) (w 0x49c076806f03fe 0xce400c80c910c6 0x49c19d40cd9a26 0x32443185a910ce)) (q (w 0x19d443040cd819a 0x3360938869019a 0x334157c64101d9 0xce62f488cc819b) (w 0x13d2037c2af00dd 0x344c0668275055e 0x219a066c03b0b9a 0x17344148641165e))) (q (q (w 0x3b613a80ed0ffe 0x1552157c2150671 0x49c066833993f6 0x1f9407680c910c6) (w 0x322200cc01900de 0x1be673836906da 0x2564399819f0ff1 0x1b042a88d1707e2)) (q (w 0x8d41cc40c99012 0x132c2668704819b 0x49e2df8a9e81db 0x67e24184810585) (w 0x166a19dca791495 0x155a1b0c6490af2 0x111437f43858076 0x60451844418882)))) (q (q (q (w 0x251444644459bbe 0xec326889502b6 0x7ca266c651110a 0x236427444f591b2) (w 0x208418688108a1f 0xec4b181f28a8f 0x153453d455182b6 0x1e0a2aace31065e)) (q (w 0x15022c1c8350302 0x168640587a317f6 0x202c41988d31135 0x17be27e8ae08b77) (w 0x18541a585770a15 0x7022f9c6410c2e 0x2702301c3fb1b1a 0x2642301c60300ce))) (q (q (w 0x166a304c1cd0b96 0xa5460843c7878e 0x185e26989e08c1f 0x53c24285f30385) (w 0x18a626783f08c47 0x12ea31fc64f10c9 0x42425a46698bca 0xe2e1c581e68d1f)) (q (w 0x2fc05e80430359 0x148c297892f00f6 0x1a8e5fd839a8d3f 0x32c235ccf390869) (w 0x1b96006814f11c6 0x24f237ac4a51829 0x14bc6c346f7899e 0x1bfe01f81328df3))))) (q (q (q (q (w 0xe7a380c1a119d9 0x2abc2354705876e 0x37406b813288d7 0x2c141928645090e) (w 0x1c861d783ad008e 0x1cee29c81a30ad1 0x1b423a7c08503ed 0x31436946d18222)) (q (w 0x7440e78ae28da7 0x1dde19b87448eb3 0x2a223d5c30b14b1 0xfa6096813107d2) (w 0x1b723d9c14502c5 0x9fc35286a90e12 0x1c2634e88b08dbb 0x155a3ddc69d0739))) (q (q (w 0x1aa40bb47c7899e 0x1f7e1f78bd68f97 0x23c20ebc8a903ad 0x1f5a361c6c30316) (w 0x8ec3cc47e58522 0x21b211dceb90eb6 0x231425847ff9306 0x19cc3b1484b87e2)) (q (w 0x69419848558ece 0x3462198cb1716ce 0x8fc116440d881a 0x524562423f817a) (w 0x216e0bd855d18f6 0x217640c86771115 0x1b7a42fc0fd117d 0xe2c0bc46df834a)))) (q (q (q (w 0x2186302830e82f3 0x81a432c007040d 0x10d2103c06912ca 0x263a434c437080e) (w 0x21c445087990bbe 0x2147718aa290d7 0x228622b8ef6913b 0x35ea45bc09d0869)) (q (w 0x56c0f948b98482 0x122e2458794918b 0x1bfa466c1810f3d 0xdd2190c321160a) (w 0xecc2918a81143e 0x236e3548ebc91a7 0x1d12470c52b16e9 0x1aa409980390092))) (q (q (w 0xc5c3b1811117f6 0x23c65fd8cd90606 0x261413983430f51 0x23c40ff80a103ca) (w 0x24fc09c87131cfe 0x128424984991846 0x1aa444a8b5d0c6e 0x3d0c63a88e1061e)) (q (w 0xebc25286471136 0x50c0e348f19d36 0x320c49f81dd052a 0x262247cc6370926) (w 0x53c38988fd8142 0x2edc1d982e10696 0x149c47c48ff8c76 0x23e618788e111fe)))))) (q (q (q (q (q (w 0x146455c84931625 0x24165a38e7e9203 0xd2c14b81390e8a 0x24bc3448bb716c6) (w 0x24042bbc49d0aee 0x194c61888f91c7e 0x31d45fd86a90ca2 0x1aa42bb48f99d36)) (q (w 0x13522bbce9b18ea 0x1e0437f874b8e96 0x4e40a687131cfe 0xb8c1a583b300d2) (w 0x120c17082dd1592 0x1c9c24984c30972 0x146455c8901183a 0x31d45fd8e3f0aee))) (q (q (w 0xb8e47c880b1d36 0x156447f8bed1591 0x1ad417f44b98c76 0x258438980a1130a) (w 0x12e431b8493127e 0x14ac25c45778a32 0x31d41718577093a 0xa5464142e39d36)) (q (w 0x1a241ca8b63093b 0x2c4a25cc92f0c7a 0x106c25c8b331ad2 0x19943188633083e) (w 0x31d417186450cce 0x189424b42e39d36 0x48c1018ca319fe 0x19141e88b13091e)))) (q (q (q (w 0x180437886910d2a 0x3262091c5ad052a 0x107c28a82038686 0x1804091841b0ab2) (w 0x2f3464182950b5a 0x12721e8cb8b0d2a 0x16ac63986010b96 0x24bc289869d16b2)) (q (w 0x21cc29787810332 0x125e63a8f430a46 0xc8c1db8b4d09a9 0x107c33889fd0e0e) (w 0x18cc29188730c86 0x24bc2d586471016 0x13246d5432398ea 0x664289888f0646))) (q (q (w 0x148c439852f0f02 0xf4424b8c751e86 0xc8e1718e9b18ea 0xd0c13884290a19) (w 0x16f4307828503c2 0x28456543d1852a 0xd0c1388009092f 0x3c8c76481dd0042)) (q (w 0x15e434e83d10caa 0x1ad225cce9b052a 0x143438983fb0142 0xf4432a4577976a) (w 0x80c2bc85771522 0x2de445043d1852a 0xfec5b788730e62 0x194c79181dd0972))))) (q (q (q (q (w 0x146444d850d07a2 0xa54101836f0646 0xb8c34a836d1906 0x1a521e8ce9b18ea) (w 0x31d41e8836905c6 0x18a474e42e39d36 0x21cc28983231136 0x2fec63a82e30a46)) (q (w 0x127472743d18d3a 0x241224ec36906da 0x3274161834b0272 0x15643a28e3f07f6) (w 0x16bc1148601065a 0x1aa46418b93052a 0x2fec293892f0a56 0x3a6c171849d0c72))) (q (q (w 0xbb225ccc750646 0x1bfc26a8a1d0dea 0xd2c65c82a105aa 0xf441e284c70a02) (w 0x24bc19186a91cfe 0x31d474d82e3093a 0x1c4c67184b91016 0x323411481d7193a)) (q (w 0x3a6c63a82e3093a 0xacc47e81c087a3 0xf4428183fb0696 0x24bc2958c8d0452) (w 0x31d474d82e3093a 0x28b47a143d18972 0x1a7440583d104ea 0xc8c5fd889b0d52)))) (q (q (q (w 0xb9c3148a0287a3 0x148c4398bfb07a2 0xc8c44d82e30a26 0x39fa171cc750d3a) (w 0x38fc56581390fa6 0xc8e00480070d52 0x125472c8bc11845 0xecc497876d0266)) (q (w 0x44418082130b5e 0x29321e8c31d007a 0x2df4439449d8d3a 0xc5c24e82790c02) (w 0xc8c47083d109aa 0x3d0c2f780d315c6 0x1a7432886530c12 0x1aa417181ff18ea))) (q (q (w 0x2b8a191c6571d36 0x194c30481e301a6 0x31d432b86510646 0xf42191ce9b05c6) (w 0x1d8c571846d03c6 0x133c26980d310e6 0x280c3048f430bde 0x31d419186510ca6)) (q (w 0xb9c35482e303fe 0xc8e323889b1d36 0x15843a2827d0e9d 0x21143e886a50d3a) (w 0x1aa417181ff10fe 0x3cb40e343d198ea 0x38fc55a830f0272 0x39fc1e884d511b6)))))))) (q (q (q (q (q (q (w 0x3a6c35482e303fe 0x21cc0698ae318ea 0x194c50186091e86 0x2fec19186510042) (w 0x1a7417386471136 0xc8e1718c751d36 0x2efc1e8c81f0585 0x142c28688e300da)) (q (w 0xd0c31c822c893b 0x329224ec49d02a2 0x2fec55844b983a2 0x35d416b8b928aef) (w 0x15da2f7c4b90d2a 0x23ec655457786a6 0xecc4cb8cfa8c4b 0x124c3988ab88c67))) (q (q (w 0xc342bb86950eda 0x202c35482e303fe 0x11b4319889b0646 0x17ba2bbcc750a46) (w 0x15dc419449d893a 0xb8c191849c8aef 0x3d0a24ecc751d36 0x1a7424e835312ce)) (q (w 0x2fec191880b0d52 0x1a745ac449d9136 0x127c76845ef97f6 0x3e407d87631aea) (w 0x16bc1f58c8318ee 0x7fc74d85ef0c02 0xc8c40586a905c6 0x144c2bb887317f6)))) (q (q (q (w 0x393c31c892f03ae 0x70224fcc75093a 0xd3c3a282b30136 0x140c1fc8b690e12) (w 0xc34641838f086a 0x18047a185af07ba 0x3a6c24f8e3f08a6 0x202c35482e303fe)) (q (w 0x24bc44d8bfb0646 0x127472786390a4e 0x180224ec7a318ea 0x148c2d588730bde) (w 0x135224fc513125e 0x2ae40448721154a 0x16b430089f3065a 0xecc7a18bfb1016))) (q (q (w 0x1a5c2e486950c62 0xc8c24e8e7f093e 0x31d435482e303fe 0x127c5c58697059a) (w 0x22674d8c75093a 0xebc22986451625 0xecc3b683ce859b 0x18042fe8411059a)) (q (w 0x2241b68c830b5a 0x12747a1849f1716 0x31d474d869d17f6 0x22635482e303fe) (w 0x2fec35487dd1015 0xb9c5858a02859b 0x1aa40ff8093059a 0x3d0a191c2e317f6))))) (q (q (q (q (w 0xb341738a0310be 0x118c40542cd97f6 0x3b847a18c830eb2 0x1d1424482990536) (w 0xc8c71f82cd010a 0x7fc63a8e9b0d3a 0xb8c04482750d52 0xc8e73c889a859b)) (q (w 0x202c1918b05083d 0x3d0c64183f30eb2 0xa6c43984331dc2 0x158422d84890532) (w 0x24c0428e3f0e8a 0x7fc63a8e9b00fe 0xb8c04482750d52 0x2382166c2cd0ec6))) (q (q (w 0x38fc20f8b0509ce 0x133c439432398ea 0xf3e28985231b56 0x1a7416681f71e85) (w 0x21fc42287d10d4a 0x9d45fd86a903fe 0x2f22044c2e30112 0xb3637283fb00da)) (q (w 0x33ea044c0890f45 0x54438942e394f2 0xb8e29182e2893b 0x12e45e485d51765) (w 0x22d426389fd054a 0x4243b18019078a 0x2400380f901f6 0x127e17383af075a)))) (q (q (q (w 0x94424f8bfb0f95 0x127e63a8e9b0112 0x1d141e0844f0869 0x1fc04980851c7e) (w 0x225224fc3af093e 0xd222bbc089159e 0x2bbc6168d350d16 0x17be1d783ad16ba)) (q (w 0x1bd669a84b90ba9 0x1a4a188c3110aed 0xe4e1c988d7175e 0x4bc0ef88cf035d) (w 0xda41b6815f1906 0xfc45a81130726 0x14bc43983110ec6 0x27f450085ef0a46))) (q (q (w 0x127c0ff86f50012 0x3a6c04483ad0d52 0xb9c00c83c518ea 0x2d24565403f93ba) (w 0x2400386a90836 0x18f4085867082bf 0x140c1a58ca706a6 0x232421b843907c6)) (q (w 0x38fc05083c1086a 0x21cc0848bfb02be 0xfc25283af11a6 0x7fc37a8cf70586) (w 0x2241d686a9093e 0xb9c0048c751d36 0xd0c4e08c828217 0x1a5c28580a106da)))))) (q (q (q (q (w 0x1bd467b810b1626 0xb9c354849f03fe 0x31d474d8089075a 0x2401f84a5090e) (w 0x2cfc71f410b875e 0x21cc1f1807f02be 0x148c0f483c70b42 0x42408585ef0caa)) (q (w 0x127c0ff803f094a 0x31d42bc86a905ce 0x245fd80891d36 0x223c1e78c74807f) (w 0x191c44d8e9d17f6 0x2d72085c03f1016 0x1d8c0888301176e 0xebc1d68303062e))) (q (q (w 0x40c045415f9136 0x1aa471a817302ea 0x225443f88450fa2 0x286a188c89b0112) (w 0x7fc0f280a102be 0x142c3c081390622 0x3d0c0858b131802 0x1a7474e84870c8e)) (q (w 0x2fec0448c750d52 0x202c1d783ad0012 0x202c3298e9b007e 0x744161403f807e) (w 0x240038bbf045a 0xfe01f87a28217 0x308c4be8a170d31 0x245fd86a90d3a)))) (q (q (w 0xfc4978f43061a 0x39fa0afc89b18ea 0x57c188c1390f12 0x2fec0448b510dea) (w 0x202c63a803f125e 0x320a0afce9b1d3a 0xe4e1b6834319c2 0x57c5ba83111595)) (w 0x24bc004800717f6 0x3a744058c75007e 0x2bf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,7453178230496528367648),(11,1188999232510689289),(12,14362787926),(16,74961887142613322904313953),(21,8486322025807343861928),(27,6604479370572142665775),(29,129),(31,1089981619802955890),(34,4888595568657767060404891605606545),(36,2287607951916737445905),(37,119309226336310),(38,1035898291227181103),(39,524351),(40,1035945575864393792),(41,163425615864559321056148561926),(43,1139543211977146528),(44,1085491220019675281),(46,8154411254464099434638),(47,6494024117452704669832),(55,76473265854650827832418472),(62,1139547611097399503),(68,133057081204850),(69,122406174417886809864421391),(81,1139534415279661201),(84,133605428469966),(87,995394484165582994),(88,537329149327595157081480634511),(89,614073271218727776875710906400),(100,8855256863845254889526),(101,1013430876867133593),(102,614073271218727776875711004704),(103,626472622171585121259710243024),(104,534854176828936409132123234440),(105,1089988769246183595),(108,963881383482187891),(112,69520134529876093897367686),(117,114912791191690),(118,123314123386405015691821122),(121,9187577554574280925337),(122,8188182590),(128,76473561182723634733170895),(133,626470806790391138532568809607),(134,941318849084194848),(139,117659959230487),(141,117659959230615),(142,436896998114123801),(145,42041886290877161822192269071052300457),(147,76473708765686722534777047),(148,9335174031209676808397),(157,4169243409676329164814),(159,117570471193471488694116358),(160,1121528813467697312),(161,932341891634348167),(169,626472924366124016022131957964),(173,63),(175,8929188002060299100274),(182,517946946456313882),(183,626470203545065493982490591288),(184,599227663445343942683814674571),(185,279240771163602966),(186,279240771163602958),(187,279240771163570190),(188,247715023680618510),(201,702614872478982169),(203,123155772473377),(207,968389930576674995),(213,76473450457220447221768399),(217,80273610948643),(220,282270278373146871828672757766),(221,70376462598203),(222,6899870507521614692486),(223,94018043199622),(224,98416089710726),(225,9150684072474041794738),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(233,1085491220019650705),(235,132505983983792),(237,10846928735012546469894),(243,516126),(245,574474002033364376239985836209),(246,1035927981531660455),(247,534854175943384603354314457224),(248,1035927981128999046),(249,70376932360254),(250,788221204657979531),(251,1427397433564093841278444504224915328027844622),(252,562985691509030944),(255,11677450286),(257,851283145722814619),(259,529900905477604360850783690886),(267,576527829693874223),(270,1139544311153205436),(273,2150183021712667094620374800023562),(277,1035923580397764670),(278,95669055742090),(279,102266125508746),(282,136351656902713),(283,932325396946477086),(285,15033630753),(287,515036255499018370953050669192),(292,5111711970866114490478215791067284),(294,130302598029450),(300,14362820694),(303,9335169527060628766873),(310,14765605011),(315,9335147007962980688079),(316,1085495068646301872),(317,131955220668495),(322,596756922740528242234702028969),(323,4722659247084745785361),(324,1040445325121503367),(326,2271877479334687806636249575604240),(334,53332488618016),(337,604181238061297189234534334598),(338,76473708765673524972314762),(339,1067465817534947350),(341,1139544311488717007),(342,11289668611578937106450),(343,6309250378058837655599),(347,85771571175457),(350,62568811071597777008279690),(352,837769598330101906),(353,1089971177462849682),(354,123159127375905),(358,599225246221020122068079198362),(359,21270163250965454503833656164096737346),(369,9335137992516717674700),(370,4464404833902378016800),(373,576529478961315887),(377,1121528812326690992),(378,43524244379954759558488086),(380,62568515887658852229988495),(382,123152752238688),(383,810744151738220686),(387,15436726383),(391,1089988771460898955),(392,8928922257243469439008),(393,123152416120863),(394,40213690677003225768671054032872194079),(397,1121528814004609245),(399,4058747614811845681226),(400,616555802197335083473429495943),(401,9187568552318600175694),(404,12215238702),(406,132505379938449),(407,123709823328401),(408,1121520015696437393),(410,284759458443721495151372623899),(411,4722875442960026304529),(412,9298244508215709925551),(413,8892344074404871397580),(414,549471593488007194),(426,72845455256526777952116878),(430,15033253921),(432,127558852591782),(433,1040448076047851662),(442,76473487328184548854448332),(443,74962256289190918019350625),(444,10470228001),(445,562982392370028573),(447,576527829895225391),(449,1139547611097038878),(450,53332220182560),(451,265729972281516054),(452,9335147007962980720844),(453,516151),(455,1085484072322023622),(457,42041744177819906958382303034075046002),(458,1085470876840091821),(463,8117513208832459399238),(465,702645109115854879),(469,14499591248083033849922),(476,68727060938811),(477,614087779472468488516239564897),(483,8560329705973458714759),(487,5132048859500576719060334459674656),(488,9335142493365351112850),(490,576529479163011134),(491,837766299459616934),(496,508960090381090833),(499,576527829895225399),(500,66800678634040638034854036),(504,576514084792107040),(511,53332488683552),(514,9335137999114122969294),(516,1040428282691264654),(518,111611974221965),(519,114912522731674),(523,2287648496958975426575),(524,134700644655253),(527,1139547611097399374),(528,495439944778072078),(529,73147502307052189104947339),(530,4058747614811778531342),(533,596757225156504630374375481510),(544,117269494288329120636485649),(546,4722659249284775665693),(551,116562259992721),(559,123709286916241),(560,72845344589573134576918664),(561,4722659247085215539225),(565,594276508710496062912792690845),(566,9335169527061703041229),(570,72846488431801645016768544),(571,576523981403512891),(580,132505043869835),(581,927825091357057057),(582,4464575972337149952047),(587,599227663002527496126927552647),(589,1085463728604979342),(590,8929066390027691409522),(593,1117005969499996217),(595,990911229328998604),(596,626470808745917169124538679442),(597,13825335360),(598,126457662529600),(599,48384350765126),(600,48384350765078),(601,48384350666774),(602,47834259308566),(603,16107815023),(604,9335142475223409205418),(605,70376932360251),(606,123709286916303),(607,1085491219147604166),(610,1103452285570842680),(614,16107626608),(618,133051108515864),(620,1139543211977146580),(625,7600761162795520892959),(628,999534),(631,1085497266461343889),(634,1080990362997047358),(636,1117015867454570648),(638,139104529899677),(647,16108011642),(650,14564368538),(652,9335169527061703000269),(653,123314123386407213708361757),(654,4612235521360111607837),(665,9187564039927443488925),(666,62870636662092568835793031),(667,1121520016233332893),(670,139103053611165),(671,8486466158039661658246),(672,391843406298734606),(673,508960090381475872),(674,436881601528569878),(675,1116994966062047287),(676,132506251927705),(677,576514084792041504),(678,123708548259985),(680,16107126814),(681,6752269527285920596103),(682,1013423726350508177),(683,576514084523606048),(684,132505379938511),(685,1089987120515678387),(686,15033663521),(687,644048833722179610),(688,139103321661585),(690,8302025743848803926161),(694,8302025739450220544153),(696,65288746582760457151651976),(697,96768767647783),(698,1884387),(700,1982691),(701,123159127646304),(702,563013182924111934),(703,13429788193594314162220),(704,2203913),(705,1116978477548183583),(706,66498668206754957038444558),(707,1085495067505189033),(708,1089988771125354635),(711,1085494517279613073),(715,128106460790951),(720,1089971173032910862),(721,123709018079389),(722,549472143847866410),(729,65289927079803932852248712),(730,52895891710510119625957409),(732,36876517660846277668519979),(733,74962329859956496182665248),(734,1085494517749383337),(735,1139534415615697111),(738,1080949679992578107),(739,544999333096251417),(742,14362001441),(745,9298240007363049431182),(760,2596450520792732915868402887098400),(761,134706483388570),(762,70125667467947568205463687),(769,61662706984680565964611730),(772,9335169526511208628397),(775,1085494515534741673),(776,123709018054801),(779,544983388365709337),(785,9150679552929683619987),(786,8892344070006086434985),(787,9187577559522083152025),(788,4722911471757045719072),(793,8892344074404670046384),(796,9335169527061702738093),(798,134706416558269),(799,133056410042454),(820,576527829693849647),(832,1134992876326101023),(834,1134992872366907422),(835,4722875425365692899360),(839,391858252256043039),(847,5131996862092906439611052719194250),(848,198088844175441529287697637390),(849,73144734966614030524317744),(851,8965964399368870363290),(853,1135039612752101545),(855,1040428282691068039),(856,783720353943920781),(858,1085463728806281351),(859,563003285104230429),(860,76472491145454474511990926),(865,508942496047554577),(867,139104060407989),(868,6899915548466227757198),(869,14499438098204019736582),(870,14315123789751604543522),(871,14094540954),(872,824242854582894678),(873,15090098717725802184710),(874,15089887040847405711394),(876,3579060199205053390874),(877,990895282651816076),(878,3793251339715486174726322009661454),(879,1121520016166199441),(880,5839020054),(881,14499591230488700059682),(882,113262248444051),(883,4612230989720387510304),(884,70376127029307),(885,3219763),(886,120960171851915),(888,1139544862318362829),(889,486447590205251631),(890,76473487395751187111698614),(891,4464621025927757422624),(892,139101778436253),(893,4722659249833927499793),(894,80273610948675),(895,65289410679054060817121415),(896,65289410557456870878118033),(897,80273610948709),(898,66498668206768152319230031),(899,133056343007334),(900,4538191806897808736273),(902,96768768655375),(903,80273610948638),(904,1035908187906162790),(905,1089951383434608754),(906,1080944184179867760),(907,842269349062525062),(908,1139544862251253969),(910,702641815480746012),(911,846779546028187787),(912,9187568535829147361433),(913,1116972981198831736),(914,80273610948714),(915,136355885244595),(917,8855473083357954695207),(919,15906513073),(920,1139543211977146575),(925,1139534414742790297),(933,73145620450856465590362138),(935,1427397433564093841278444504224915328027844625),(949,1035951623716331725),(955,599206505066510135057548279840),(964,391843406298734618),(965,4612231017210057261081),(980,76473708765688919074701484),(981,292764215704543257),(983,819735405792378934),(984,837749804301860922),(985,56826413324833400558870668),(987,3579024168757156331537),(988,927821796849270862),(989,4538191810196947730464),(990,1491007),(992,977380085656101010),(993,396364600662482975),(995,4722911471756710117408),(997,553960348433170446),(999,76171477306276165937881288),(1001,2914864812663677116442),(1003,98968060395688),(1004,1134987379708313724),(1005,2914878315216154837009),(1007,6241738779),(1009,8929260029966650589246),(1010,8892141389879100956840),(1011,111611974123661),(1012,116009685147786),(1013,576527829694210110),(1014,113261912383542),(1015,136353267253359),(1016,6936818045462168944774),(1017,563003285641371677),(1018,1117015860943790113),(1023,1035951067315855456),(1034,1008906376451637281),(1039,139102986346675),(1061,46548366858543641076695062),(1066,1135040157205880856),(1069,8265132239754171080737),(1070,1135033562417815654),(1072,963884132261257331),(1074,1035945575932190859),(1076,113813212414094),(1077,594278925122996459962341048334),(1091,9187564042676491460815),(1097,8486466158037782855851),(1102,614082942625356764696279244815),(1104,1139543211977072800),(1105,15435948062),(1106,131956832059503),(1107,60480119693379),(1108,14832836817),(1109,113813011112078),(1110,131956831797359),(1111,508932599234945041),(1112,4722659247634904252433),(1113,38689795484596856347164689),(1114,119311441690777),(1115,936862535235526801),(1116,1139534413400744107),(1117,38690090632502035163119641),(1118,436897547735801887),(1119,292751570045681678),(1120,576527830096863294),(1121,1013430876397731993),(1122,8590934126),(1123,119311240405195),(1124,977397681265098894),(1125,120960373448861),(1126,58278478618653),(1128,10469777441),(1129,76473745659168821901689036),(1130,450653698544249363225538453530),(1131,9335169527061367193780),(1132,16108011631),(1134,123154966519841),(1135,1094477525801844870),(1136,1139543760994689229),(1137,116011027513491),(1138,62871558931738411075223692),(1139,55011437810577314846867482),(1140,29080310734359952893017435532450586646),(1141,139104596893867),(1142,121504357154880),(1143,123709823385754),(1144,4908937401801340549252927703629911),(1145,596739995343826685928989139083),(1146,563013182722416702),(1147,963850593868234838),(1152,626472622319213125841209442510),(1153,391843957598208031),(1156,86322065752122),(1157,80273610948672),(1158,1008886590141939808),(1159,123709890896079),(1161,1040449725382910157),(1162,1139534414675706009),(1163,139103322218696),(1164,139102114128026),(1165,132506252378321),(1167,508960090112655377),(1168,563016481593212990),(1170,123709555318944),(1171,9335065930524431892640),(1172,516155),(1173,1013430876330262673),(1175,16980353224),(1176,9150593984536427307062),(1177,1117015865104793657),(1178,563017031751680062),(1179,120960037904523),(1180,120956615057555),(1181,68727060914238),(1182,508960090113040416),(1183,120960373448851),(1184,139103322128538),(1185,1139544860908757149),(1186,576523981403512894),(1189,544988887132012576),(1190,1117024664621359272),(1192,950373334117474446),(1193,576523981604872254),(1194,7674777888649368436870),(1197,68727060914235),(1198,4340945719726054881138126971125774),(1199,1085491220020125856),(1200,120960373612683),(1201,16107036702),(1202,1040432130981970062),(1203,38690090632502035968614432),(1204,13825335326),(1205,1134992872366907451),(1206,9187564039926302974112),(1207,8486340029205837258813),(1208,70377133686843),(1211,7600842219892030832662),(1212,927844337710162058),(1213,292759816382890001),(1214,1103514963975757970),(1215,103915594293390),(1216,2914864804417272725521),(1219,116560246309013),(1220,1085481323139809415),(1221,842269899086766219),(1223,4058499894839288782862),(1225,9150404801458388541468),(1226,1035930179346415643),(1228,16107552879),(1229,837769594638655542),(1230,123156980162656),(1231,220377507796802436481744510990),(1232,1040445877024571527),(1233,4611978786491785805853),(1234,67077793128495),(1235,381322408580641962601415589930),(1236,8892393620597305336007),(1239,936862535705477262),(1240,455612715245090992391564951686),(1241,14361845782),(1243,136354944974934),(1244,1094477525197996179),(1246,102816283836477),(1248,96218677321870),(1249,7933045819780329840790),(1250,7933032281490637086863),(1256,1085481872090595501),(1259,65289669010057027776749704),(1260,788222854663643278),(1261,113812742193233),(1263,3210089283434741751825),(1265,102816753819802),(1266,463901001544753174),(1269,842270998531358858),(1271,4243142982560129671199),(1274,1135043453391888414),(1276,136346555850807),(1278,16711041110),(1279,136355750281302),(1280,8053997654),(1281,7651115062),(1283,120960239394955),(1284,936862532081139847),(1286,4464503913093844484121),(1287,837765749099577482),(1289,6530723898583773839392),(1290,433330398336668531378723717152),(1294,136349642858551),(1296,1116994973847191595),(1297,1089994819244777677),(1298,463918595878543382),(1300,626470808044463457229750263840),(1301,463901001410535438),(1306,64987289904618694272794760),(1307,517946396499173414),(1308,76473561092592257751924762),(1310,66524279136286),(1311,64684246648806721492082714),(1313,4501523521823851372599),(1314,139102315430088),(1315,118211057508499),(1316,72846340893923491622494343),(1317,1085491220020134095),(1319,463043377573878745003681316896),(1320,7896134305131719491634),(1321,1117027414004408500),(1322,4464404830053214715921),(1326,7933045819780329840787),(1327,517946396499173398),(1330,8117513208832459399182),(1331,1103452285570973752),(1333,950316152063123478),(1334,123709555343560),(1335,1013429227600077003),(1336,463919145969901590),(1337,1094477526070542490),(1338,133605092835482),(1339,1040449725315760270),(1340,123709622509772),(1342,123709823721632),(1343,55011437846607210907697183),(1344,136904298930380),(1345,702630265642000443),(1346,936862535503896711),(1347,569514684466392652439331405958),(1349,968388282987135177),(1350,121510599188622),(1351,4612235524110098907218),(1352,120960708993171),(1355,120958292803731),(1356,851278746333962378),(1357,8597218666330316988586),(1358,4243016880121228550169),(1360,15101305032),(1362,2398324445156013711374),(1365,76471457997167111827701928),(1366,83568655515672),(1369,139104597319868),(1370,3210012709596625584153),(1371,4611978784842115702810),(1372,120960373604556),(1373,1135039612752363721),(1374,4464404833902378024992),(1376,1135039612819579088),(1379,123709622419609),(1381,8929188015255713890442),(1382,4722911475605671706649),(1385,76473708761179823231574216),(1386,14832697501),(1387,819754099772031030),(1388,2914878323462559227926),(1389,123709555277984),(1390,396364601467789343),(1391,1013423726149181585),(1392,1139543760994525341),(1395,123709554950301),(1397,73147908139928159322849414),(1399,9335169527061367455956),(1400,544997684231815238),(1401,8892380109248801398926),(1404,1013423729169260689),(1405,114363102478471),(1409,819708462119526429),(1410,136903761952921),(1411,7637789816663504404615),(1412,15906521293),(1413,3210012709596625575950),(1414,698092029250625558),(1415,130307229155533),(1416,8254914619),(1417,8929215041255417430220),(1419,123709890822301),(1420,9150404799260976144438),(1421,644048833722179606),(1422,102816485294234),(1423,8116959251233207746591),(1424,38688024583653881836445721),(1425,1117024664621293736),(1426,544999334170386520),(1427,508950193568473105),(1428,1139531666031222972),(1429,115462278439051),(1430,936862535235281035),(1431,544971292731113504),(1432,8892344074954157195424),(1433,1089992070465749194),(1434,74961702814824861019668632),(1436,391843957598109727),(1437,4464404833902377828377),(1440,9298001285247925452954),(1442,4722875442959758254112),(1443,2914864804417272758289),(1445,4058644027621698297887),(1446,436896997308817433),(1448,9335174029560409325768),(1449,1035945575999725773),(1450,1135039612819472588),(1451,38690090632502035968426009),(1453,139100771664029),(1454,1139544862251253964),(1455,76472675500278829288685715),(1456,8928872712701510950961),(1457,132506990485680),(1459,123708816728209),(1462,1049465718582927530),(1463,932341891634348177),(1464,3210012722241076453390),(1465,626468994618872045945668173856),(1466,1089992070465708237),(1467,3210012709046534217745),(1471,117657945956491),(1474,599200157689443801897040732191),(1477,1139547609687875765),(1478,544983389170819097),(1479,139102516641946),(1480,1139544860908806301),(1482,792729753094414482),(1483,73148129626917696531210319),(1486,65288746528717261354746001),(1487,1085463728873414798),(1488,576527830096527407),(1489,932356186829086859),(1490,1117015863091470423),(1491,14765604891),(1492,14764564507),(1493,1139547610761756872),(1494,698105774689484831),(1496,6715092272221681606670),(1498,8929066404873044705419),(1500,4482848325663525781442146834940040),(1501,139103322177744),(1502,55616380669045303061651592),(1503,9334894772295564476554),(1507,103366643826845),(1508,8929066404872709161106),(1509,9335115471767922434203),(1510,139104597278893),(1511,1085491220020101280),(1512,76473487328187847724949713),(1514,1117015867252736089),(1516,53199119357155448965939336),(1519,8486479672687237652682),(1521,123709018407072),(1522,131953610055734),(1523,569517707961641409315949715604),(1524,111064097464474),(1525,1139544311555858619),(1527,64383048328715367900954771),(1528,563016481593065532),(1529,8486322025257252274310),(1530,121510599155912),(1531,123616834470152191827386402),(1532,62871780292669494613074056),(1533,16241279009),(1534,9298280541962209190092),(1537,896312544523829383),(1540,684582329947250705),(1541,7637771781922016583734),(1544,1040428282691272873),(1545,103366643761299),(1547,544755278406032920444406988938),(1549,9335092949373081411738),(1550,136355885244596),(1552,563016481593032760),(1553,139102315413658),(1557,1085481323207401670),(1558,1103514961828012178),(1560,9335169526511208620205),(1564,98416425255046),(1565,113813010727054),(1569,752135226322731030),(1570,788210208669253766),(1571,1090001416717254861),(1575,76473487377709849090875538),(1576,4243233079294842822703),(1578,481918149437308975),(1580,4169459592354651783182),(1582,932341341543014539),(1583,1089992620221554834),(1584,8486511180284925698087),(1586,1139544310079357082),(1587,1135039611141693582),(1588,8302030247448095752349),(1590,1049465171377447046),(1591,1035947225669755014),(1594,16913416315),(1595,2914864812663677116438),(1596,9298167905234494955581),(1597,15033565217),(1598,1080966175620202523),(1601,1089970077414260850),(1602,15435948096),(1603,98967590600734),(1605,76171477306276163790143656),(1606,846779546095444138),(1609,1135039612819210412),(1611,102816283967635),(1612,842269899086971035),(1614,111063292403859),(1617,101716571013289),(1619,842269349196808334),(1622,1080943078694838302),(1624,115462546604170),(1625,927839939864977546),(1626,1067476821309317323),(1629,76473708761179823164465352),(1634,7600878270131204579382),(1635,1139544862250991788),(1642,1013430876196044941),(1643,1013428674152865937),(1644,508942495779250208),(1645,788222853254332551),(1646,792729753027223687),(1647,56523923687580200839815198),(1648,788223404620783751),(1650,1085466478122491934),(1652,120959836332171),(1655,1135039612752502985),(1656,4169256928722756698144),(1658,1008889886528970839),(1659,1139547610761617589),(1660,657601420891791393),(1661,1085491220020134100),(1664,1035941169831927838),(1665,1085491218744606873),(1667,15503081502),(1668,128104850071694),(1669,1135044011469701289),(1672,6936818041062713122950),(1674,127001982623774),(1677,123705796829338),(1678,1013428127618662560),(1680,1013430876934668495),(1682,927841582420713487),(1683,1139545409590984885),(1684,75263159357832243644145800),(1685,123709890961623),(1690,131957301805227),(1691,436884901741330463),(1694,596758433233301061579059953696),(1698,16912957563),(1699,806192165813674015),(1700,616567288136508743590943850657),(1701,9298194954321929101383),(1702,1139513522210095258),(1704,1121528813870096557),(1705,1103480874954039442),(1708,932341339932188702),(1710,936862533691826311),(1712,9150675058121249792105),(1714,1116991675178483832),(1717,932341341542989959),(1719,62871780364736984255660168),(1720,6789226075724599992467),(1721,103366643605651),(1722,846779546229653676),(1725,139104060448956),(1727,4501523526773063172146),(1731,120959836577949),(1735,644062579161038879),(1736,1094478076094898346),(1737,98967590600810),(1738,6457018031068129869854),(1739,846779546028318867),(1740,85222285762590),(1741,98967590625448),(1742,6494042126903478927390),(1746,846779546565165203),(1748,15435948079),(1751,73148314112429463764107424),(1753,5756032695184325312527),(1756,12483256435),(1757,963853886832238615),(1758,837769589873303595),(1762,963870386016215063),(1765,1085495067438088337),(1767,355810211233259542),(1769,549472143847866394),(1770,36573806464468972835561497),(1771,123153691926624),(1772,968367938397724810),(1778,1135007169910759478),(1779,1013429227197423769),(1780,13825335343),(1783,1035911484024561697),(1785,67706560945655459191447566),(1787,4612231017210728382493),(1788,792729753027199111),(1789,123705595469969),(1793,846779546430816403),(1794,842269349196734606),(1797,114363102445583),(1798,133605428256915),(1799,1040445877024596103),(1802,932341891634380939),(1803,1085484072322023559),(1805,932356185285410951),(1809,7600567518458448183328),(1810,562985691509096480),(1814,819702965232467994),(1815,75263602025642968384438417),(1816,1013428677307007121),(1820,792729753094307879),(1822,7674777879852872949902),(1823,133054732394574),(1824,123705796829211),(1825,1139543211641364653),(1827,544999333096521784),(1828,131955220668463),(1829,9150404794861318774800),(1830,8892285520462151540905),(1831,1139543211708489904),(1835,12483272827),(1838,37783396267791063751852061),(1839,65289410679062857111486612),(1840,6936818040514165293194),(1841,74960116007446329566691358),(1843,3209999211442194341917),(1844,7651246110),(1846,846779545893945483),(1847,76472675437228434505547921),(1848,9334894775043940892811),(1850,8707655931444491026493),(1851,7859033637662647066764),(1854,69517699032671230961770526),(1855,16241352734),(1856,6752197464743073595422),(1857,138554572234864),(1858,851283145185796126),(1861,9150512902143969075257),(1862,74960116241692341310070841),(1863,4722659249833994739744),(1864,1080962878159519856),(1865,1135039612819316912),(1867,102262836715584),(1868,98967926169768),(1869,16241868923),(1870,133055269265494),(1872,113262180917326),(1873,136351925100664),(1874,12483256350),(1875,133053390217246),(1876,517972787932512298),(1877,102266796204086),(1878,16912441374),(1880,138554706968699),(1882,1085497266461581488),(1883,8264573738418553749530),(1884,10201341985),(1885,83569393803297),(1887,954862089062776981),(1888,6862837345655286128655),(1889,9298122867041077305433),(1890,8486186877131357364311),(1891,4501487472134567878682),(1892,1085468127255675049),(1897,65289853522526062416937096),(1898,8855401009271242760281),(1899,7895909108658951888924),(1900,995407130697097386),(1902,130304208887976),(1903,76473708765689469635887285),(1904,97318457401482),(1906,102264782938136),(1908,4612235490020338933786),(1909,1134992876326101017),(1910,1080949682677350433),(1911,1085491220019675289),(1915,139103322112160),(1916,842273747645841542),(1917,6789226075724599992455),(1918,9150593984536695742522),(1919,133056342933615),(1920,138553901154415),(1921,1035951073422860384),(1923,126456320352314),(1924,126454307086364),(1925,648576623611994127),(1926,133605428486346),(1930,74961665921321318558793817),(1931,1080966173405634672),(1932,9150666047630171045977),(1933,9334894775044343488650),(1934,123153557487675),(1935,123157785567328),(1939,139102315061402),(1940,1139513522344280211),(1941,1035908187906162799),(1944,76473708761179823500034248),(1945,12483747926),(1947,111064097464459),(1948,9335020891779043483802),(1953,16241352768),(1954,126450683093025),(1956,83570333638680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22444a8b510b75 0x7fc01f892f17f6 0x26ba24fcc750d52 0x38fc3a2844f0796) (w 0xec403f8093010a 0x57c5fd849f02ea 0x4e473f86a903fe 0x38fc5c28f42893f)) (q (w 0x308c23c83b31232 0x1aa40ff8e7f093e 0x31d401f8089112a 0x191431d449f82be) (w 0x241d88c2d1a9a 0x24bc286840b0d22 0x3a6c0af8c75007e 0x17be1c986968aef))) (q (q (w 0x193c34a8d6114cd 0xda45c5889b061a 0x24bc04488950d3a 0x57c4058c75007e) (w 0x1a8a34ccf431d36 0x1a541a9839316c2 0x225431d86a90d3a 0x31d401f892f0112)) (q (w 0x3d0c74d83b1093e 0x57c32285770d32 0x2841e588688727 0x9d46fc806e8aef) (w 0x3d0c050830d073a 0x1bd423c889b1572 0x127c1c983b316a2 0x1aa434e880b02be)))) (q (q (q (w 0x24bc5fd80891d36 0x3a72037cc75007e 0xecc0afc65311e2 0xe4e63a892f0112) (w 0x24bc1c9857716e9 0xe4e0378c75007e 0x17ba24fc65300dd 0x39fc59387450d8e)) (q (w 0x2b2c6238b3307de 0x22444a83b1093e 0xfc4978009000e 0xe4c71f8e9b18ea) (w 0x2ae423c84a8893f 0x24bc00480890766 0x127c1c98c75007e 0xd0404986dc8727))) (q (q (w 0x2b2c62386971cfe 0x22444a8e3f0ca6 0x24bc004800717f6 0x3a6c0378c75007e) (w 0x3d0c354839303fe 0x127c3298b74893f 0x1bc63a803f125e 0x38fc5c28e7e893f)) (q (w 0x1aa41c981ff112a 0xecc0af80891e86 0xfc497806f093e 0x1c4a01fc08918ea) (w 0x19441bb406f9e36 0x57e044803f0d3a 0x142c49b8c1d16b9 0x2240af88730a46))))) (q (q (q (q (w 0x1bc0a88e71039e 0x31d474d803f04a2 0x2d74393835080df 0x142c286893700da) (w 0x1ba0afc1510a46 0x53c24e406f8c8e 0x1a4c1b68c8286ef 0x304a1c9c6650b62)) (q (w 0x1aa4338863d055e 0x2c143b142af84fe 0x3364181830b055e 0x308c38386f50726) (w 0x190c1598919127e 0x22545df86e511c6 0x202c1288bfb0112 0x3a6c1bb8c7500de))) (q (q (w 0x2d42157c03f0e26 0xd3a1c9c92f126e 0x1622113c36d044e 0x175467b86450846) (w 0xeb4037803f06ee 0x3a6c04482af0726 0xb0c113434f98ea 0xabc006834f03a2)) (q (w 0x3a6c01f837718ea 0x225403785bb00de 0x1be4198bfb0112 0x2fec44a85131451) (w 0x24dc301850c844f 0xd4462e8e3f044e 0x345da82291ce2 0xfc1bb808918ea)))) (q (q (q (w 0x3a6c354806f03fe 0x1c1c5cb831e844f 0x1a9471f86430cce 0x14341f78089112a) (w 0x11fc31d8a911d3a 0x1c4c28580e31a9a 0xfc1bb8c75044e 0x47426a42af9d36)) (q (w 0xecc469872110e6 0x191c40582af1232 0x3a7423f84730c76 0xdb46a68c831522) (w 0x1c4c28580e30696 0x31d401f8377044e 0x311c348411d9d36 0x22463a811d16ba))) (q (q (w 0x89c3898e9b1522 0x2743bb411d807e 0x13fc2a18e3f0a7e 0x2fec04488950d3a) (w 0xfc354806f03fe 0x31d429188730a26 0xa4c74c42af823a 0x1bd45f9869f19ee)) (q (w 0x1d14323809d1c0a 0x152c19b889b0872 0x2254447869d079e 0x1bc0ff8bfb0112) (w 0x21cc29585130d52 0x47474e8c750a46 0xddc11382af1962 0x226a037ce9b007e)))))) (q (q (q (q (q (w 0x3a740378643079e 0x47463a8bfb111e 0x28746b08acc80df 0x27f45008a0309aa) (w 0x193c65883bd14ba 0x21cc03784a50906 0x474295892f0a46 0x22444a8c750d3a)) (q (w 0x89c3898e9b06ee 0x311c469403f807e 0x2acc31885230d2e 0x21bc289862880df) (w 0x31d434e8ab30d2a 0x2232044c03f0cf2 0x22421d85131202 0x31d4267855707e2))) (q (q (w 0xe6c1a9841b094a 0x19e4354869d1122 0x21c350411d807e 0x1df4446843f168e) (w 0x97c0d189010e82 0x21bc2918ab30ac2 0x224418b875f023a 0x129401f867918ea)) (q (w 0xe6c1a9839d0836 0x14a08ec69d0d52 0x2ac063810702ae 0x14e5a380871302) (w 0x1352083c47905c5 0x1aa408881579676 0x191c4488f4306a6 0x1d02113c03f0cf2)))) (q (q (q (w 0xd4c34e809b0df6 0xabe01f86791e86 0xecc611848f1da5 0x246401e80350782) (w 0xb8c5ab84d485c7 0xd045658e7f055e 0xd4c34e82270602 0x7fc32388911e86)) (q (w 0x71c0f186530d52 0x19e41b68d931e52 0x3a6c63a8369007e 0x1df44668f42844f) (w 0xfc33c8c7506de 0x11a43a042af9d36 0x123c08e856304fa 0x57c28583751cfe))) (q (q (w 0xfdc71f886f0a46 0x5442c4830f0776 0x3a741578227000e 0x3d0c34e86530ca2) (w 0xfc33c86471122 0x31d474d86a903fe 0xebc23c8c22823b 0xc7459084d482bf)) (q (w 0x1aa434e811d0606 0xdb46c98f4306a6 0x31d41b7877d06d2 0x47601f86791d36) (w 0x2b2a113c2b91ae1 0xc041a0833f057a 0xc7411381c70222 0x8a40b842bd83ba))))) (q (q (q (q (w 0x77418e8227057a 0x19e41b68d93023a 0x3a6c63a8369007e 0x1aa415781570ca6) (w 0x191c4488f4306a6 0x54a08ec03f0cf2 0x158c428841f16ea 0xc2c59041538a46)) (q (w 0x3d0c1a986a90d3a 0x31d474d836f0efa 0xfc33c811d100e 0x66412f886e82af) (w 0x22441868abd02f6 0x1df47a183530d52 0x201c74d8c7506de 0x19e40ab875f023a))) (q (q (w 0x1ec6b74171807e 0x2dd41498041061e 0x144c21c874110a2 0xfc42ab891f168a) (w 0xdb46c9869d111a 0xdbc3be819906d2 0x55c3af86451e86 0x31d474d803f0cf2)) (q (w 0x1a2c091407b82e2 0xc8c72785fd0836 0x364c03d85ad052a 0x1d7c74d836906da) (w 0x5c401f867902ae 0xc445e4407b98ea 0x106c74e80d30dca 0x47440383230c8a)))) (q (q (q (w 0x1df40cc836d02e2 0x3a6c63a8f4306de 0x19e40ab875f00f6 0x1a1c4464123807e) (w 0x66403d81ff0246 0x3d0c1a986a90d3a 0x31d474d836f0efa 0x257203dc03f0cf2)) (q (w 0x42420d83b7010e 0x39fc3228e9d02a6 0x1d04383817b0872 0x158432185670ac6) (w 0x1ec437852309e6 0x31d435286a902e2 0x55c3af811d100e 0x259a03dc03f0cf2))) (q (q (w 0x54e35481238d3a 0x224432285411d39 0x201c7a1835302a6 0x5c601f8679023a) (w 0x3a72113c9671121 0x190c3278891099e 0xabe03d803f0cf2 0x2d7415ec4ff098d)) (q (w 0x1ae431d8f390ab2 0x246432a8dd902be 0x2eac390850a85c7 0x107c33885d50c7a) (w 0x30ec15782e3064a 0x34241a182291232 0xdb46c988511382 0x1d7c08e8c7506d2))))))) (q (q (q (q (q (q (w 0x132401f867902ae 0x38ba157ce9b00f6 0x2ed424387e901ae 0x18f431882030a16) (w 0x10414982130ce2 0x1b4c07642e3864a 0xe7c1d883fd090e 0x22344978b510876)) (q (w 0xedc17185ad0b62 0x21ec35286451d3a 0xdb46c988410f92 0x1d7c08e8c7506d2) (w 0x3a6c03d84c902ae 0x21c3a0808d0122 0x19e40b8807f055e 0x1a743838227007e))) (q (q (w 0x201c7a183530d52 0x102401f8679023a 0xabc04387410526 0xfc33c836d1b26) (w 0x1fc74d8c7506d2 0x3074285408d82e2 0x11441a18b5d16a2 0x214439889c10896)) (q (w 0x158c2b08741010e 0x1fc046886f0a46 0xda41b68d9302e2 0x19e40ab875f18ea) (w 0x3a6c03d84c9007e 0x15843a0408d9cfe 0x1df40cc819510de 0x1d0437d8e7e8123)))) (q (q (q (w 0x7fc1a9869d0ac2 0x55c3af8091011a 0x19e474d836f1e86 0x3b63548c75007e) (w 0x47440383530245 0x55c3af80910d52 0x19e474d836f1e86 0x2242091cc75007e)) (q (w 0x19e409181718c8a 0x261c64b4195807e 0x189c5a8422781ee 0xebc1d885270c62) (w 0x38bc0d78130855f 0x31dc71f42e3864a 0x7fc1d988e11cfe 0x89c17180f90d52))) (q (q (w 0x22440ca80d3055e 0x24404680ed0246 0x1d7c03d84c91e86 0xda41b68d9302ae) (w 0x3a6c01f867906de 0x17d418a431198ea 0x39fc0d783f9089e 0x18f45998b13127e)) (q (w 0x1c84023867101a2 0xb8c18883ad0b62 0x65406982af044e 0x3b40918891064a) (w 0x1324048808d023a 0x364c0ab875f00f6 0xdbc7a1836906da 0x31d401f86791d36))))) (q (q (q (q (w 0x1aa455a84d4808f 0x1ee74e8e7f0272 0x194c03d83191df5 0x1c940e88d7503ca) (w 0x11c1a58151029e 0x23601f86791d36 0x4440f1831d0601 0x14ac190892e8123)) (q (w 0x23ac34b88d70832 0x4440488d931dba 0x53c392814d0692 0x1ea048c34b02a2) (w 0x2441a5807b8ca6 0xfc33c8047011a 0x1ad2046cc751d36 0x8b43d48653092e))) (q (q (w 0xae41a68edd0482 0x3a6c15888d7000e 0x1ec048cc75008e 0x24203dc647011a) (w 0x187c04440918c8e 0x18e44468b250113 0x19e4448804718ea 0x30ac42840d3807e)) (q (w 0x24bc28183b5076e 0x181c32d86950b16 0x19e463a86a50c3e 0x4d2076c047007e) (w 0xa6c0d785530f82 0x3b432e859d0426 0x34c6c987a9007a 0x1a7432882fb0e0e)))) (q (q (q (w 0x3a7404881110572 0xc0c323889115c2 0xac401f867900f6 0x31d40238e9b011a) (w 0x22440448660807b 0x11c01f86790d3a 0xf674e803d0c8e 0x19444468b250e0d)) (q (w 0x294c4488ab90e62 0x1bc623861f0e4e 0xf429186971566 0x11c01f867918ea) (w 0xf674d808d0562 0x3234145874f03fd 0x1cbc55c8731111a 0x2c3c2b187270e82))) (q (q (w 0x1a5c559806f0ac2 0x1a94354869d0a46 0x21043e4887b18ea 0x1ec023803f0cf2) (w 0x23474d8091068a 0x2242037c03d0992 0x1bc43784cf0c8e 0x3a7401f8679007a)) (q (w 0x2baa01ece7f0ca6 0xf439281510ca6 0x19e474d808d0572 0x1df201ec047007e) (w 0x60429188ef029a 0xf40bd8e7f0626 0x19e474d8c751e86 0x2f446d7403d807e)))))) (q (q (q (q (q (w 0x1be2b38ef70932 0xf440384e10e95 0x19e40a6877d0272 0x1ee74d8e7f007e) (w 0x117c22c84791571 0x131c1e58ab88113 0x11e467d86f4811b 0x2240d48113011a)) (q (w 0xf403d8b0f0ac6 0x53c0a88725029a 0x1a540378e9b0d2e 0x31d401f8679008e) (w 0x2263c48e9c80f7 0x4e401e880700f6 0x19e40a6877d0302 0x1ee74d8e7f007e))) (q (q (w 0x4e401e8089100d 0x39fc0a6877d0302 0x22601f86791d36 0x3e403f8951098d) (w 0x1aa409c817302ea 0x39fc0a6877d0302 0x53c0a887250796 0xfc33c80891d36)) (q (w 0x24645a874a811b 0x4e401e8807011a 0xfc33c814d0efa 0x2360448e9b1cfe) (w 0x4e401e8091100d 0xfc33c814d0efa 0x2460448e9b1cfe 0xb743af81130dfd)))) (q (q (q (w 0x187c448863b0b8e 0x11e41d980910c8a 0xf4403808d080a 0x1a5c0a781510e4a) (w 0x31d402386950832 0x1ec4378e9b029a 0x1bd4044803f0cf2 0x31d40238697007a)) (q (w 0xe40d6408d9d36 0x2d1a048c0bf017a 0xc340b840d38d52 0x2640488275073a) (w 0x15dc71f80d30e82 0x2342e784111aea 0x934616807b0112 0x1aa434e86970d2a))) (q (q (w 0xf4403804718ea 0x53c0a887250272 0x19e40a6877d0302 0x1ee74d8e7f007e) (w 0x270a044c09b1311 0x4243af8019078a 0x5cc40380f901f6 0x1ec295892f0a02)) (q (w 0x39fc3be87250302 0x4e40a7814d02a2 0x19e474d8c750d52 0x1a7a03dc03d007e) (w 0x42c31c8099052e 0x1c2958645069a 0x10ec21e888d0e82 0x11c01e8e9b0872))))) (q (q (q (q (w 0x19e463a852310de 0x245658e3f007e 0x1a742a5800700f6 0x148c43781990a26) (w 0xfc33c852f0efa 0x1bd4627408d98ea 0x14ac048c9890696 0x1d7a069c92f0012)) (q (w 0x1c245528303146a 0x26c0ff8741035e 0x1fc01180a10052 0x3a6c3548e7f01a6) (w 0x11c03d803d100e 0x148c43781990a56 0x19e463a852f0efa 0x39fa011c08d007e))) (q (q (w 0x664354807f16e2 0x14bc3be852310de 0x24401f867918ea 0x2404680231d3a) (w 0x1ec01e88071d36 0x31d4497852b008e 0x3982011c03f0cf2 0x263c04581c50462)) (q (w 0x2234383827f03b2 0x2c1403e86431cfe 0xc14186875f1122 0x21ec352830b0612) (w 0xf440388410f92 0x31d4295804700f6 0x3a6c1878725018a 0x7fc01f86790046)))) (q (q (q (w 0x6643dd408d8d52 0x14bc3be852310de 0x1aa401f867918ea 0x22342e584ee8123) (w 0x24413a827f0d3e 0x4244bd8741089e 0x2e3c01e88071cfe 0x31d4295804700f6)) (q (w 0x19e474d830f1d3a 0x23435481ff007e 0xc2c72f875e811b 0x2a346c989030606) (w 0xd2c15080d50566 0x39fc0468d111b2e 0x3a6c74e830f0e4a 0x1ec01e8807008e))) (q (q (w 0xfc33c8c75125e 0x232415e408d8046 0x24bc5c783bd1156 0xfe46b987248123) (w 0x3a6c04680911156 0x31d4497804700f6 0x236011803f0cf2 0xe3c3a0813b1119)) (q (w 0x2e3c35483f9012e 0x1fc63a804700f6 0xf440381d9011a 0xd32048c03f0cf2) (w 0x1c1c0488645054a 0x3a6c35481ff0c9e 0xef4023807b171e 0x1352048cc75125e)))))))) (q (q (q (q (q (q (q (w 0x39fc15089c50f56 0x2445da834b0e4a 0xf440380471d36 0x8c03d803f0cf2) (w 0xfa43af4091811a 0x35448187ab0606 0xd2c73f81af0542 0x11c74d809d1a22)) (q (w 0x31d429785230a56 0x2232069c03f0cf2 0x8b41208b6318b2 0x1a941a682151dc2) (w 0x1fc63a892f008e 0xc3c39280d303fe 0x2340488e9d1d36 0xf4403807b0046))) (q (q (w 0x236354803f0cf2 0x2ed41a58cb30e49 0x8c04686e50123 0x19e4023803d00f6) (w 0xd2a069ce9b007e 0x3b674d804700f6 0x162432780370e0d 0x31d4392852b059a)) (q (w 0x2440ff80d301da 0x11c03d8023011a 0xf440386a91d36 0x16240b8803f0cf2) (w 0x2440698725059a 0x31d42958023011a 0x11c01f86791d36 0xf42011c07b007a)))) (q (q (q (w 0x8c285834b01c6 0x11c74d8c7500f6 0xfc33c882f007a 0x1aa40c08c768047) (w 0xf62678e46806f 0x3bf201fcb111021 0x195c12c84cf1e3a 0x1ee5968954808f)) (q (w 0x205a046cf270ab9 0x246189818f0cfa 0x19f43a040d3807e 0x12f455c40ed8e6a) (w 0x47632680228217 0x3c342398add0031 0x3aac01188c7124e 0x351429185670992))) (q (q (w 0x11f426b81c28247 0x4ee6a280230c56 0x47409d81231d49 0x48e6a285230ace) (w 0x159c09181291501 0x48e6a280230a46 0x3a92094c6410045 0x5ec09180d381a6)) (q (w 0x34e2a780d28277 0x4ec0698ef71e3d 0x2f1a069c17b1a8a 0x5fc39b413b86de) (w 0x55e15b87730f22 0x15742918379065e 0x1e9a0b8c0d30276 0x37ec3a441958302))))) (q (q (q (q (w 0x61c0c588770ece 0x6543c28ead031e 0xc4a0cac171106e 0x5ec0a68ead1a36) (w 0x65433a817101a6 0x1df40c08eac81a7 0x65433a882f01a6 0x19d43ec40d382e2)) (q (w 0x63c43b41718e4a 0xc4c33a8195906e 0x71620d827a835b 0xe220f1c1111d01) (w 0x14ac28c42138762 0x9062f58b4a844f 0x311a010c6bd0041 0x258455c424d882a))) (q (q (w 0xa96006897884f7 0x96a157c1a70aa9 0x1b042ab425b871a 0x6de0db8222857b) (w 0x81a111c64b0c45 0x1bd42e8420780c6 0x1ee003807a859b 0x11216ec6bb0cc5)) (q (w 0xb841514045875e 0xa1614a82848547 0x25da170c3af08d5 0x1b142f842e3809e) (w 0xc3e0d088f285f7 0x7da188c37d11d1 0x1afc0f941f78702 0xc7e4978a64862b)))) (q (q (q (w 0x82190c03b0735 0x1aec46040218cae 0xcde0c587da8647 0x81a111c2bf0445) (w 0x119c0224207800e 0xb861d882e0808b 0x3d2187c14b061d 0x1e2400c434f809e)) (q (w 0xdde325801886eb 0x34c08e80230f12 0x4e408e880706fb 0x19d41be880e8703) (w 0xdf609c811d0702 0x293a1c0cde5100d 0x1aa434e8837061a 0xdf46a280d3113e))) (q (q (w 0x7fa1c4c11d0702 0x19041c443938126 0x92c2eb43898046 0x24c61d88508497) (w 0x27ac032806d16e2 0x351406986a906a2 0x19d408e838106fa 0x1df2032c2510712)) (q (w 0x19041b388911cba 0xe7e33a80230d52 0x3140b88a131bf1 0x1f24195869d000a) (w 0x366c03f82291082 0x1f2c0408083073e 0x8f4069810906a6 0x1940ff83510696)))))) (q (q (q (q (q (w 0x4741c0837d0d52 0x1e241c486751a8a 0x20bc1cf8b4102aa 0xe046a2837d0696) (w 0xe2433a80d3023a 0x2063248022800b 0x336a062c5f30c39 0x31424281710132)) (q (w 0x35141a882290046 0x5541cf8d9282ab 0x143a080810aea 0xe2433a80d3105e) (w 0xdf41a8834b047a 0x7fc6a2811d0702 0x37e2002c6a900ca 0x192c01140658142))) (q (q (w 0x47400280190103 0x5566eb8876800b 0x5c64488675113d 0x52002c0051d59) (w 0xdf641a88ed099e 0x3bda1c4c4cf0961 0x2032091c0050246 0x2c7c56e439f8f12)) (q (w 0x12f419b8ea08777 0x3b425884c90ac6 0x48c5c68ee5034e 0x11f41c48f1f0a46) (w 0x424002802308e6 0xfc08e8eab1d4a 0x158c203810a8247 0x132402385230a0e)))) (q (q (q (w 0x129409181c30c56 0x198401180050cae 0xc3409181c30c3e 0x1294011869d0cae) (w 0x11e08e8eab007e 0x8c02386411d45 0x224c01b8856808f 0x276201bc6a903fe)) (q (w 0x277c2a0874700fe 0x42c70d88568217 0xdc11481bf03be 0x35341a8836d1aca) (w 0x34c28084ff0696 0x1e940848835094a 0x1924242811d101a 0x8c00284fd0f06))) (q (q (w 0x1bc47264123808e 0x6f413741018202 0x42c03f81df0402 0x129408088570a82) (w 0x3594011847d090a 0x40634a836d06d2 0x40401b8bad06a1 0x1e0c091869506da)) (q (w 0x14069864909fa 0x42441a8047094a 0x4a408e880d0f4a 0xde01186150046) (w 0x3b82080cadd0ff1 0x17ca085cb63052e 0x1e9440681c3175a 0x47401180370c82))))) (q (q (q (q (w 0xde02384a501a6 0x1ccc2c28ce10725 0x2b5c3d78b27076e 0x2c340848809100a) (w 0x101c1b683431e62 0x2c24522869707de 0x192432b83b30a56 0x1cca091c14f02a2)) (q (w 0x20043db80c90216 0xd243c486571262 0x144c34686890a46 0x1aa409183ad1572) (w 0x106c069811d0d4a 0x4e4002862b0c5a 0x12940e185f302a2 0x11c01180370cae))) (q (q (w 0x148c01e87988193 0x2ae45848b72807b 0x1e343c8830d007a 0x34c08e86a90192) (w 0x12940e1861f0836 0x8c00280370cae 0x32651e878c807b 0x2002085c6291265)) (q (w 0xdf2091c69d0c52 0x1a744de86570732 0x11c33f80d30d52 0x13fc0028501006e) (w 0x47434e810b007a 0x144c01b865701a6 0xbd2085c0050a46 0x133c3aa882b065e)))) (q (q (q (w 0x1aa4258810909a6 0x4e452741bd8212 0x6f4354869d0f12 0x11cc01b804701a6) (w 0x239a0dec10b007a 0x158c1978407174e 0x129426489311632 0x201219bc657095e)) (q (w 0xcdc1bec3b70c92 0x47435481bd0766 0x11f4239803701a6 0x6f60858023007a) (w 0x8c19bc37d095d 0x4741bec03d08e6 0x1ccc4598808879f 0x24c458c856119f6))) (q (q (w 0x1a743fc83cf0992 0x14069811d0d52 0x11f401b8657094a 0xf3e0858023007a) (w 0x14011861516b9 0x6f41d6810b007a 0xedc324886c837b 0x11cc0de8cfb096a)) (q (w 0x42c011803d08fa 0x133c26483cf0212 0x11cc1e78add006e 0x192468041bd807a) (w 0xf3e239841b095e 0x15843d088b30e59 0x133c3a6879919f6 0x1e441e784c909a6))))))) (q (q (q (q (q (q (w 0x34c354869d037a 0xf423e8037000a 0xe6a0dec10b0046 0x202421c828b00a6) (w 0x13244988cfb0ac6 0xc343d687fb094a 0x1a7419b86571c96 0x14e186832b0d52)) (q (w 0xdc0de830d06f9 0x14c2b08931023a 0x129400280d3061a 0xf423e8473008e) (w 0x195c11a810b0046 0x47401b81bd0192 0x42e2678adc80a7 0x42417a85611056))) (q (q (w 0x8d406480530ff2 0x1aa401e8473037a 0x195c00280d3023a 0x9dc2b1403d806e) (w 0x34c58f40539496 0x23b20dec11d0ff2 0x34c34e85130c52 0x9de01b80050cfe)) (q (w 0xf0421a41bd837a 0x6f408e810085eb 0x133c029882a8203 0x209c13b81010992) (w 0xf401b80050046 0x6f61458cf08203 0x3c6417a844f0e7a 0x1aa42a0807f1312)))) (q (q (q (w 0x24c4267893301a6 0x129401b8657023a 0x319423e83f9121a 0x40448c850b0a1a) (w 0x132402980471c1a 0xdc2678023000a 0x4740298931175a 0x195c252800501a6)) (q (w 0x9de01180370992 0x246c39c81bd10a5 0x3a2c2b185610152 0x133c13b884d0eae) (w 0x8c35484c909a6 0x195c00280d3023a 0x2a6080803d006e 0x1540dc82c91579))) (q (q (w 0x12cc2a08903003a 0x8c30286a90db2 0xdc023832b01a6 0xeec3fe401d8212) (w 0x2a401e80d3023a 0x11cc26281c2837b 0x1294011869d15ba 0x2a401b82778cae)) (q (w 0x1ccc70787ae8593 0x22f421c8447140e 0x145c22182ce866f 0x167c31485570806) (w 0x8c302869d100a 0x4ec4c9867f01a6 0x1fec32b8005008e 0xdc186811d1012))))) (q (q (q (q (w 0x38340548809066e 0xc340118047037a 0xb3e08e80370202 0x8c315847d0385) (w 0xdc32b84a5000a 0x1a442088afa8387 0xb3c3304337800a 0xcdc30f80a90d3a)) (q (w 0x246409c86d90f5e 0x24dc00280370202 0x47401180471c1a 0x1ebc70b81bd07e6) (w 0x24dc48c81390db2 0x4040e1811d07e6 0x8c02381bd1c1a 0x9f40fb4337800a))) (q (q (w 0x1ccc03f80a103fe 0x281c3d780891312 0x1a94354869d0ab2 0xdf640187ad0ff6) (w 0x1a741be82cf02dd 0x40401b80d3023a 0x11c0118e0d0152 0x140e183370766)) (q (w 0xe9400e416f837a 0x5bc084830d0962 0x760548101006e 0x40401b830d0591) (w 0x4e45638a3e82df 0xb26283850b07e6 0x246421881390abd 0xed46e28ac707e6)))) (q (q (q (w 0xb2423984af0962 0x14c25e84a50d52 0x6f400e816f1002 0x34c08e80230152) (w 0x48a00ec1c3000a 0x144c01b80d3023a 0x2a6002801d0a46 0x404054830d04ed)) (q (w 0x6c0dc4123806e 0x2ce4481835f00aa 0x1de41cc85410f12 0x1a7409184cf1076) (w 0x34c01186050d52 0x14bc29180470656 0x2a41868005003a 0x112200ec0370202))) (q (q (w 0x2fdc36a870b050e 0x145c201851b0756 0x1e843248f308153 0x10e405483d30886) (w 0x1e1c32b86290aae 0xd7c267879b0f26 0x1e340e180050046 0xe641ce8239007a)) (q (w 0x32435487910d3a 0x34c08e8037003a 0xf6c11b88c8806f 0x1dac56383b30352) (w 0x12f47068ef70c92 0xdc3cc852300a6 0x743ca813b0ed2 0x14011803d0386)))))) (q (q (q (q (q (w 0x1c32002c047094a 0x141bb401d84ea 0x143201bc023023a 0xf62918127196a) (w 0x3bdc5e7845d094d 0x3b0c35b8ed6808f 0x1ffc2c640a98aae 0xc9a069c86d10e6)) (q (w 0x9240b34101841e 0x2400680a48247 0x49e07d8dce814b 0x5be0bd81690ab9) (w 0x1e920dec7f51069 0x151c3fb41c38192 0x20c418688968473 0x28ac3ce42499012))) (q (q (w 0xa1e0878bbc84ef 0x392164c8b50b65 0xd9441142cf821e 0x250a19bc96b0ee2) (w 0xa543f2435f8c5a 0x215c2f3888886ef 0xbe617c827286fb 0xe6e2868c5f0a21)) (q (w 0xd3a1d5c3f91e6d 0x20b21a7c8310bb2 0x1e721ddc8310bb6 0x202a1e7c8050212) (w 0x203a1e8c7f70cf6 0x19dc3a943d39336 0x33141e743f18ece 0x340425884af15ba)))) (q (q (q (w 0x167c16e43fd895e 0x16c11981b685bb 0x1e9202dcdd30b4a 0x321a0dbc74d062e) (w 0xde2119c28f0526 0x1864465431786de 0xdc1bc85231566 0x88a201c3170046)) (q (w 0x19cc3d18cdf0c82 0x88e11984030f4e 0x8c2b084fd0ab9 0x8ea201cea51d5a) (w 0x88e75284030446 0x3afa201c14d1a35 0x10160b3834b0942 0x2e44202814519bd))) (q (q (w 0xc5c11d83790a72 0x2d7a202c23302f6 0x337c204c0e70a5e 0x10142b082330aba) (w 0x24ec3cf440582f6 0x10563d0841183ce 0x1e9c0e6820f1926 0x1e742de84148833)) (q (w 0x1e5c26480b114e2 0x2ef4143813701f2 0x51402087a70832 0x1e540bd855d01ce) (w 0xc8c3d240b1813a 0xce4582879d0f42 0x9c4684841303c2 0x2c409b80c10172))))) (q (q (q (q (w 0x1040f38cdf01ce 0x10140bd84190aba 0x1e82058c2330446 0x153455042239276) (w 0x2c4202c32f0647 0x5ec20183788163 0x1e8420887a68827 0x14dc23283308823)) (q (w 0x104e209823a8663 0x2fd220ac02303e5 0x2be4718832f0a9a 0x104c202855c8833) (w 0x104c0e780b08847 0x10ee2a68be28163 0x1dc1598d9d07d1 0x58c1a589e302ce))) (q (q (w 0x3bc2088297029a 0x3a1438f841302f6 0x174a1f4c0b10846 0x93c6cb83951b2a) (w 0x8cc643822500ea 0x3a140bd871f07d2 0x1eca127c4230162 0x1a9c20a439581ce)) (q (w 0xec0f38963029a 0x4ea1f4c2971d0a 0xb5e0e88cc705ae 0x14d42048dd9023d) (w 0xcb402187010ae2 0x3bc29d853d03ae 0x1c3c19685348813 0x10245c88b5f0c6e)))) (q (q (q (w 0x3bc1f482d7191a 0x2f6216bce850e3e 0x365c38780990072 0x1c7c16b8233190e) (w 0x2c42118e85049e 0xb82058c17b0826 0x29e422c845f08d2 0x29b2119cb671a3a)) (q (w 0x176440d424f910e 0xb6c09742d7903a 0x23543fe42db826a 0x1cca170c1730212) (w 0x1dfa1f4c7f90316 0x2942204c7a10302 0x8c27444138946 0x108c32888d88847))) (q (q (w 0x148c1b686970b96 0x10f445c8d90887b 0x2c8c2b5443d86da 0x134c3a6443f929a) (w 0x122c41344438f4a 0x8c15a80368893 0xecc2ac82f28897 0x87629d821c85e7)) (q (w 0x20020c8c1910ef1 0x11cc347445d9d6e 0x1574191837888cb 0x14941bc432382ae) (w 0x20604081f288cf 0x20b42f4804f0076 0x62c3d0404f8c9e 0x1e32235c8310e86))))))))) (q (q (q (q (q (q (q (q (w 0x152460443e987d2 0x1524394448b8e6e 0x122e24581870316 0x125e01d87c71069) (w 0x254a086c4cf0219 0x20bc24cc03b02b6 0x19441dd449d9066 0x26c21a845b093a)) (q (w 0x126c0ff449d9216 0x105441683bb0bd2 0x56c24e83cd0066 0x1934485809b0076) (w 0x127e267894a893b 0x85e01d815b042d 0x7fa250c03f105e 0x242c0ad84a1160e))) (q (q (w 0x179432684148943 0x20bc01d815b03fe 0x1d5418c86c8894f 0xd140188b770602) (w 0xfbc1cd84370272 0x20cc328882d1d52 0x35ac10a864d0f22 0x20bc25380a103ca)) (q (w 0x242c24e87370942 0x1d7224ec15b1052 0xe72250c75f0bc2 0x1b244f1814d056e) (w 0x9c413a803b0606 0x1d7445d8888894f 0x224445d875e8953 0xfbc46e84a91d52)))) (q (q (q (w 0xc46ae843708ae 0xac414f83010222 0x85401d815b039e 0x9c413a8d6b044a) (w 0x79432386510142 0xbfc14a84f4853f 0x89401d815b053e 0x8c05082711ad6)) (q (w 0x1f8c0f2864d0ca2 0x79401d815b094e 0x193432880230142 0x7de04281f683cb) (w 0x7940ff86510099 0x8c01d815b093a 0x9f40fb404d8c9a 0x7de247812e83cb))) (q (q (w 0xec0ad845b09e9 0xa7e32686510046 0x8aa11fcee1047d 0x56c21a80330936) (w 0x8c328809b0076 0xec0ad84f50c9a 0x1934328829f0046 0xce0048007009a)) (q (w 0x1e92026c4cf095d 0x2e82115c765030e 0x63c438429f8076 0x282214fc29f0f42) (w 0x9d473a44a78052 0x7da254c39d0732 0x1c58341f7892a 0x1c04f80e0898b))))) (q (q (q (q (w 0xde4191832e81c3 0x1c72191c1570aba 0xabc2ae44d38302 0x242a26ac15706f2) (w 0x153456d44d389a6 0xadc0bd855489eb 0x1dd43b4855d0746 0xfac10885b68747)) (q (w 0x81401081f08423 0x17643be43eb804a 0x379c2b344fd8afa 0x88c3d345038ad2) (w 0x145e762886c8447 0x1466410895b1121 0x5dc0b98083027d 0x27c39140839252))) (q (q (w 0x8ce0d282328a37 0x3bba295c6cb0dad 0x2a8229bcd031542 0x14ee0a0852112da) (w 0xe722a1c03b1161 0x15a22a3c03b02b6 0x1aec462454b9662 0x78414a842a8a9b)) (q (w 0x56c18a442b8b52 0x9c42cb84348aa7 0x3bfc21145558c02 0xc3420b8b2e8aaf) (w 0x2fec40585a10212 0x226c328815b0c7e 0x155c41987a30c86 0xeb61d68ad2882f)))) (q (q (q (w 0x11cc28683ef0669 0x3c3219acf270a5e 0x1d5c26e891714de 0x1d9c33a89348aaf) (w 0x1d7c2f0815b0aae 0x155e26f87650eba 0x153626f854d0ec9 0x178465d89210ecd)) (q (w 0x1d822afc75d0eca 0x105c011855f0a9a 0x13743ae85e10aae 0x1d5c0ad8a7909be) (w 0x12f453c89130ebe 0x308a2a6c4d70eae 0x137426f803d0902 0x120649d875e807b))) (q (q (w 0x67c01e8b091795 0xdc772844b0576 0x7cc26e891714f2 0x1d7c2f184810ece) (w 0x1d943b086bb0a9a 0x231201ec15b09be 0x1d8435d854d0bc6 0xf401184df0eca)) (q (w 0x193c067403d8ebe 0x135c01e891b09be 0x194c1f38750807b 0x1d7c33a85e30eaa) (w 0x15343b287670d66 0xf5201ec4df007a 0x1acc3ae875f0bc2 0x2ab2067c7670eca)))))) (q (q (q (q (q (w 0x191425280cf0716 0xf426c80cf8c9e 0x21c23c831e833f 0x179c21c83af0e9a) (w 0x1ca43ae8a4b0eae 0x67c298856308d2 0xf6327803d019e 0x1ba2067ca75082d)) (q (w 0xec0dd419f8bb2 0x176c32584228377 0xf43b0864f0eba 0xaee29c8566807b) (w 0x105a066c03b0199 0x15cc2d2431f8c96 0x105a1eac2a9146e 0x190420b43e78c92))) (q (q (w 0x28dc12985a48903 0x3aec3ad42538552 0x13662f2897089af 0x21e39980870ff9) (w 0x1e943a3818d10e9 0x1e946ea879c831b 0x202226ec74d0f1a 0x21aa07fc76101fe)) (q (w 0x14c6630873d010a 0x5cc0bb813d1d81 0x2a5a2a6c1771b66 0x148c40f82c101be) (w 0x16fc4af40df806e 0x148c02342c180ae 0xf2023c8a100ae 0xdec44c405781f6)))) (q (q (q (w 0x3ec01e811686f7 0x155e22b8432807b 0x36ea0f5c1eb0c01 0x8c3f5405780ae) (w 0xec325815b1122 0x178407a455f9112 0x21d420c87468ae3 0x5f40c1817f0eca)) (q (w 0xe7c2b9c78302f6 0x1e940a4820710ce 0x4e414487230c9e 0x1c8c019839e840f) (w 0x81c09c84a510ca 0x1e942b98788873f 0x219a2bbc139029a 0xe7e103855f073e))) (q (q (w 0x56c03f81770f49 0xd4c0ad8a148afb 0x16162be803b106a 0x162644485e11121) (w 0x4740ad81f312ca 0x369439141f38076 0x16140f9809f0142 0x15f4621827283e7)) (q (w 0xa840f9880d02b6 0x20321a3c585068e 0x157c43381f30aee 0x81c5f98289068e) (w 0x53c5ca81f304ca 0x146c13941f3868e 0xd1c0a781f31ad6 0x20d40c5857c83e7))))) (q (q (q (q (w 0x270404e87470f4a 0x22242ed8414840f 0xa5444b89b902b6 0x284391814f04d6) (w 0x99601d89c118ba 0x19444068109136d 0x81e3d2820704ca 0x1d9409986cf1169)) (q (w 0x38c08480fb10ce 0xa8461c82f101aa 0x1e94651815b06a2 0x1c8c0a7820503aa) (w 0x203462e89c10142 0x219a103c20703ba 0x15cc32781f30212 0x90c1b587a50056))) (q (q (w 0x2c7415c8d65101a 0x81c0a78c1306a2 0x385405081c883e7 0xd346b2824312fe) (w 0x9960f98207163a 0x35941b38573073d 0x7cc5ca82070486 0x10560f9839e868f)) (q (w 0x4b4115c22b1069 0x1c7c391802f004a 0xb5420a817b0ae6 0xbe41038d6505a2) (w 0x7cc13283470692 0x1d1c0c5839e840f 0x2e54103828f106a 0x7ce3d281f304ca)))) (q (q (q (w 0x1d1c41a86c3112d 0x9cc135809506ee 0x1e941a6835306a2 0x29d44334207963a) (w 0x215c0c589810212 0x19c406838b0f4a 0x8044c5874704de 0x81c539800703e2)) (q (w 0x5c2103c83503e6 0x9960ef8d6506da 0x1fc45f810913fd 0x203458e826504d2) (w 0x3d4509834d14e6 0x20341c587a506a6 0x99601d8a73069a 0xdac3a38ce11ac9))) (q (q (w 0x20d413285830316 0x237c3d2834d163a 0x7cc1be8351040e 0x7cc1be8422840f) (w 0x237c0114207840e 0x9960068009006e 0x1214134c953082d 0x2244006814f1962)) (q (w 0xb4601d87ef02b6 0x25604c80950e45 0x6340bf84030f05 0x6363a387a502f6) (w 0xec3f7815b0101 0x56c13488908103 0x2032134c03b0fde 0x9a44c081090c9a))))))) (q (q (q (q (q (q (w 0x1d1c0c6808110ce 0x1e940ad82d1012a 0x26e420b408190ae 0xc7418c8d9a812b) (w 0x20343b282b90602 0x63607c810901fa 0x219c32787eb1111 0x1e940ad8891031a)) (q (w 0x9940f98267044a 0x20404f80a10e46 0x62c41a418d8076 0x2743a3818d02ee) (w 0x1fc0ad87a50102 0x20bc49d88308103 0x83c09b418d906e 0x209a107c2110b6e))) (q (q (w 0x13d42ae421189c6 0x99e0bd815706f2 0x55c0bd845f0875 0x2142133c26709d6) (w 0x220a134c8590cea 0xedc6a582d18cea 0x135c3aa42f984d2 0x206c49d881c8633)) (q (w 0x61c394431d9046 0x62c3a643478e5a 0x16a0cdc3470336 0x16e0fe82a9060a) (w 0x105a0fec03b0975 0xad420b43478c9a 0xdf63178416856b 0x105a1cfc61d082d)))) (q (q (q (w 0x18142bc441591be 0xe7601d839c8847 0xb0a1cbc03b072d 0xec33042c38c0a) (w 0x135e01d865e8977 0x121a23ec47d082d 0x121420b44878c0a 0x138e30d8416890b)) (q (w 0x1a0a275c619082d 0x181432a451b8076 0xafe15f84168abf 0x25f21ccc03b0731) (w 0x84c20b45738c0a 0x15de3028aee8427 0x2cca2bcc6051625 0x2fac20b457d8c0a))) (q (q (w 0x161663284168b07 0x25122c5c6051769 0xec374458d8076 0x168630286388b3f) (w 0x97a2d4c6051a91 0xec23b425f8c0a 0x16c63028a2288ef 0x398a2d9ce0d082d)) (q (w 0xec74745bb8076 0x171e3028eb08b7f 0x522e7c6051dbd 0x181412640158076) (w 0x89e3028226849b 0x2ca2e8c6051d4d 0x3c3420b40b38076 0xc4601d83108ba7))))) (q (q (q (q (w 0x11b22eac6a7082d 0x1814565446d8c0a 0x118e01d84628bdf 0xbaa222c03b0889) (w 0xec31442eb8076 0x17ce01d884a8be3 0x105a166c6050599 0xec054405380a6)) (q (w 0x17d630288e08153 0x1ba301c6051791 0x1814069406f8c0a 0x8e302802281a7) (w 0x105a303c60510a9 0x181425c40c5818a 0xe6e302839a8973 0xf421afc35f082d))) (q (q (w 0xec33443d18c0a 0x87610e84168c2b 0xdfa0f2c03b03c9 0xec254437f8076) (w 0x156e302855a8953 0x67a155c2ab082d 0xec26c419f8076 0x105e2e2881c8077)) (q (w 0x3d226cc38b01e9 0xa3c00745c58046 0x178c40d428f8526 0x172469346059026) (w 0x13a230cc6970d2a 0x17940ff461b860e 0x163440c461d8d5a 0x1fc4ed46239036)))) (q (q (q (w 0x18a646c80f48c4f 0x20b44178c510ff1 0x18b64cc80f48c57 0x171228dc5c30a35) (w 0x15f22e1c7bd0096 0xa72283c507091e 0x1fe22bec4390a26 0x61c3fc462f902a)) (q (w 0x2002318c7510f1a 0xcbc39946379606 0x60c0bf87511002 0xcbe3b7878d02fa) (w 0x13d231bc6370edd 0x5fc399817b1152 0xcbc21d817d0ea2 0x5f43a8817f0e66))) (q (q (w 0x5ec31b876f0f1a 0x5f46fd862e82fb 0xcbe1e980f482fb 0x576078815d0ac9) (w 0x15b216cc2d9064d 0x10c58b8077016e 0x5f60be83e8816f 0x4ba1e9c17b0ad1)) (q (w 0x57603b8ac702ba 0x335a0bec17d0c61 0x22a446543e9834a 0x10ee1f4845f091e) (w 0x202402583b9101d 0x3343fc43b98fee 0x10ec1dc821d06a6 0x1ef40be846908be)))))) (q (q (q (q (q (w 0x170c0d283311bf6 0x3360d285a307d2 0xee62398b8d0f19 0x20343fc80df0629) (w 0xc560ad832f02b6 0x149418a83b91195 0xc563a8880d0032 0x361c23c8a6f1a41)) (q (w 0xc7a197c5251196 0x20343fc855307a2 0x2ca18ac315065e 0x292c3fc88090516) (w 0x56c066873302fa 0x12e18a85250096 0x5f43c6815b1615 0x31a42b340b38032))) (q (q (w 0x20242ed85c48517 0x201a18ac8050f7a 0x1ef407a832f8bc2 0x158a1dcc023100a) (w 0x10821e8c5250b86 0x1ccc0438b471752 0x1ff43de878d02fa 0x1ef407a44218a4a)) (q (w 0x203c05184208877 0xf4421c843b0ce6 0x190c02540a38b86 0x170c2b383d18346) (w 0x28c2288b170772 0x170c1e8856a8843 0x28c21083d18772 0xee632783b88147)))) (q (q (q (w 0x15241dc81171301 0x33439987bd02fa 0x28c3fe85dd1012 0x115c1e843b98f1a) (w 0x28e0518be50772 0x13c458b43b98902 0x68c145c5030516 0x12e1dc804b07a3)) (q (w 0x1ef40be8e41168d 0x12c06687330ffa 0x2cc3a843b98f1a 0x21c25283b90346) (w 0x12e3c6804b019a 0x12c00c80a3063d 0xdbc594873a8097 0x175c2058430810f))) (q (q (w 0x116c6e584ef0b2e 0x12a2059c09d04e2 0xe2c173882b1266 0x7943d240cd8be2) (w 0x1d1c41a88910c3a 0x33442388810faa 0x3a6412281970652 0x74417382990522)) (q (w 0x14bc28985cb039a 0xb9c00c8b630a46 0x33618f892f0b96 0x1a5c12183e70c11) (w 0x33624085cb019a 0xa66066802309b1 0x22a419485eb083d 0xa645b185fb0522))))) (q (q (q (q (w 0x172c173892f0b56 0x106c337841e8533 0x4a407a83070bfa 0x1a5c5e68d510486) (w 0xa661c585cb0532 0x5ec0cc8047102d 0x20443b882390732 0x20bc24688828333)) (q (w 0xaa42d28c551442 0x30c419480230332 0xdb41a9838b05ce 0x33414c85a106e6) (w 0xc3412983968773 0xe2c17383291442 0x94e01182a90b4a 0x16841a9824307a9))) (q (q (w 0x1e921cbc0cd0532 0xe5c1868993027a 0xd4c173816d04a6 0xa642d0837306da) (w 0xca2129c0cd0046 0x94c4178c5516da 0x8f41a982e70552 0x90c2e583b90bfa)) (q (w 0x66406682990b42 0xdb41a9838b05ce 0x33414c85a106e6 0x6661868a5e819b) (w 0xae0e682250055 0x21b211ec30d09ad 0x5ec45082439e8a 0xa662e48eb484a7)))) (q (q (q (w 0xe1421c866b0c01 0x94c14c8a8110da 0x178c20f84c9060e 0x191c40242999106) (w 0x1ab41ce882d0616 0xa6413a830704a6 0x2d4a129c8d9105a 0x13b458284e70ab2)) (q (w 0xc1c20f82530eba 0x94e44185e311b2 0x64214cc5df03f9 0x64c4154191833a) (w 0x14bc29183190322 0x2364a0808c8323 0x20da0c9c55b1961 0x232a0cec3371506))) (q (q (w 0x131401043198a4a 0xc3426782fa8653 0xdce67c890c85f7 0x13a21cbcc7b012e) (w 0x7fc08e879d0bd2 0xee60ad80dd1ab2 0x19c6cc839b1a0d 0x193c01480dd0e1e)) (q (w 0x191c22143b98772 0x3e45bf84b103c6 0x10da1eac79708e6 0xfe425a83b50772) (w 0x78c3cb847301f2 0x10c20f1c4c307aa 0x2c6a1dcc097089e 0xbf443643d582b6)))))))) (q (q (q (q (q (q (w 0x227422c8bd485fb 0x13140ff81770962 0x191c01984a704b2 0x11cc07c815b0232) (w 0x46626181e301ba 0x12c422c86471e29 0x79403f8013086a 0x11cc0ad85e902ee)) (q (w 0x6cc38181c7093a 0x1c440e581c90dfa 0x56c58d8c448367 0x10840d981fe8843) (w 0x56c08c81110da2 0x130c0f180dd01f2 0x17602e85628233 0x184208cc6510231))) (q (q (w 0x8ec1bc819b08b2 0x243456f80128367 0x62c0d9811109a6 0x37424e8119031e) (w 0x103a088c4c303c6 0xe5c63d843108aa 0xfe426a814b0516 0x59208cc17b000e)) (q (w 0x10da035c06100d6 0x46407c815b1636 0x130c06e81e316fe 0x30ea088c11107f2) (w 0x46628083f907aa 0xf641ef8bf918f5 0x5ec26a83ab0a4a 0xc8c0b941198232)))) (q (q (q (w 0x46428681390296 0x3c2a08cc3f902b6 0x4620d9c1ff0c3a 0x46608881e301f2) (w 0xed423984b511ed 0x44426080310232 0x129a088c0f901ba 0x13a208cc8d908ae)) (q (w 0x12f423e81e38046 0x37408f8119094e 0xfcc46143ab8222 0x15321eac43109fe) (w 0x154416181ff1682 0x68c0e78d0916ba 0x16dc2b9802302f6 0x116422b85050ace))) (q (q (w 0xf9c228890f1bce 0x268421b886906c2 0x46c07c815b0756 0x47c0148031005e) (w 0x3d21d5c11101ba 0x11f401186430232 0x56c1d583d5097a 0x47c01480310236)) (q (w 0x1d0208cc11101ba 0xeae399873f18a2 0x1e343cf8c510f39 0xeae31583ab12f6) (w 0x15343c885430e59 0x4ac1618c171682 0x167433880f30606 0x1c08d80f90756))))) (q (q (q (q (w 0x1b24507412b823e 0x50a079c67101e6 0x4ac0ff80f30bf2 0xbc003811b18f6) (w 0x56c20f811f0052 0x10dc27f85050836 0x12542b9811b160a 0x129c24383af08e2)) (q (w 0xc401488690232 0x3ce08880dd023e 0x27ac11681d10585 0x116c314412b8c06) (w 0x129c0ad802301e6 0x3ce08880dd023e 0x12020a1cead01e9 0xdc07a40f381e6))) (q (q (w 0x74646c815b09c6 0x742116c4971055 0x47c253847d0ab2 0x20420e8c11101ba) (w 0x7420cec19d066e 0x3ce07981110abe 0x746448838910dd 0x8b40b989a518f9)) (q (w 0x88c0d081ff0256 0x2c8c5ae820f1a12 0xf8c21c815b08b6 0x7f477e42238046) (w 0x2bcc30e812b0962 0x640e8822308e2 0xf9c01183e30c86 0x116c60b81968257)))) (q (q (q (w 0x1254095817b041e 0xf8c2438573091e 0x3cc1b0864307ce 0x10dc434850509fe) (w 0x46c23980f9094e 0xa4018802f000e 0x46408880dd023e 0x3760ec8b388053)) (q (w 0x28aa014c4c30051 0x27c11b81ff195a 0x1572079c15b00fe 0x290a035c17b00d6) (w 0x1c9438887b10ade 0x18447283b28223 0x113c04b83b907ea 0x11e425e805c80c3))) (q (q (w 0x4662dd879080bb 0x3d2095c31f0031 0x17a473441d183ce 0x83e05882b683cf) (w 0x2ac0ba815900e1 0x31c295801680e3 0x5d405681b5003e 0x247c4cf825d02ee)) (q (w 0x88412d401f8502 0x2ae14082510c3a 0x48400b858100e1 0x2b40bb891f053a) (w 0xea412e88af0432 0x94430e838d003e 0x5e03f80ab0502 0x7e41c81091365)))))) (q (q (w 0x1c61d283a7151d 0x20e43c981090dc1 0x1c633980708157 0x7e3c9864f003d) (w 0x1361d283a10099 0x15c4011831f0155 0x210400f883f0716 0xe941d38612803f)) (q (w 0x7c1a387fa8157 0x31e2938b50815b 0x48600f86530ff5 0xe62026c04d108d) (w 0x2ac056415982f6 0x191c02688388157 0x20ec00f87fb0ca6 0x9b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,11946385495),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,909811793634459680),(11,2900664380113412069922025073008657),(12,14362787926),(14,96218407903247),(15,548919),(16,1035928528602734689),(17,1007731),(20,14161666199),(21,8486344547104082747565),(25,963884132261617799),(27,1458299),(29,68726657867823),(30,8301854571868054609943),(31,12483256384),(34,72845750544066088493457553),(35,139104395993248),(36,2287607951916737445905),(37,123707273224246),(38,1835075),(39,14428930095),(40,1035945575864393792),(41,9335065932173967745138),(43,1013393482733314071),(44,1085491220019675281),(45,166076904860040403977992385416869901115438),(46,68010047315152665858064526),(47,6494024117452704669832),(48,64080706283422559432220811),(50,932341891634372743),(53,8265132248550264102945),(55,9335156006915562274931),(56,68727597850691),(61,936862535235518603),(62,1139547611097399503),(64,1116995523670302840),(65,963137300016918435932225585169),(67,76472860116363095112392857),(68,1085481323139833991),(69,122406174417886809864421391),(70,139102315036705),(72,8264979082176897490975),(74,842266599142613106),(81,1013409982253522998),(82,113259563843727),(84,76170222544830296958304288),(85,8187830322),(86,933955),(87,995394484165582994),(88,842269347316768798),(89,623994625218235238373639159953),(91,68007981018575742002372745),(98,8338874180054748971122),(99,9335174029559939563720),(100,100063678767134),(101,1013430876867133593),(102,139104395567159),(103,118211057238130),(104,534854176828936409132123234440),(105,69521499287160636691972134),(108,963881383482187891),(110,3800421123141765816351),(111,1139534413266600059),(112,8486434621845811880075),(117,114912791191690),(118,102264246067216),(121,594273786155240949704244518942),(122,8188182590),(127,8855256894083166822423),(128,1117020813109149876),(131,9335137992516717666508),(133,4464548962835825614879),(134,941318849084186656),(136,4665414766665382679817866978148407),(139,117659959230487),(140,1116992767172804638),(141,117659959230615),(142,1499259),(144,1761347),(145,623988277582909994478114914452),(147,2914833287466285522969),(148,2039931),(149,12214747222),(157,139100771729565),(159,117570471193471488694116358),(160,1121528813467697312),(161,138545847582750),(169,4538444013425616412704),(170,138553498493024),(171,10470162465),(172,725115278295793720),(173,63),(174,557121380504172481232485064840),(175,139102651064474),(182,517946946456313882),(183,8265132240304329556001),(184,138555109105784),(185,279240771163602966),(186,279240771163602958),(187,279240771163570190),(188,247715023680618510),(190,12214255649),(198,138554571751486),(200,139103053217825),(201,62266395135742582327427187),(202,1135030259721445407),(203,123155772473377),(204,4464630015532946874390),(205,83572547919905),(206,138550948626493),(207,7584178235),(213,76473450457220447221768399),(214,1135030259654336543),(217,6420115517024321658895),(219,1116976274834137118),(220,282270278373146871828672757766),(221,7718420539),(222,136354475212833),(223,94018043199622),(224,98416089710726),(225,136351656124446),(226,16107036751),(227,92918531571846),(228,95117554827398),(229,99515601338502),(232,8188182558),(233,1085491220019650705),(235,132505983983792),(237,10846928735012546469894),(241,942190),(242,2231312664359215134748017422491665),(243,62679612252190),(245,596757225156504630926211858614),(246,1035927981531660455),(247,534854175943384603354314457224),(248,1035927981128999046),(249,9150517408498885935224),(250,788221204657979531),(251,7859263322892843270280),(252,562985691509030944),(254,8188182587),(255,11677450286),(257,851283145722814619),(259,74961887160650264221007992),(263,6899870499268431454238),(264,927827290380050463),(265,1139542662221308018),(267,8188157999),(270,1139527816330846322),(275,1139547061341495411),(277,136349643374625),(278,9150593914710593634336),(279,102266125508746),(281,123709487816849),(282,136351656902713),(284,1116994974383554617),(285,15033630753),(286,544999333566095415),(287,62870562857093628412641416),(288,360331405596942367),(289,126458870415393),(292,1117024661197946937),(293,138554371571901),(294,130306490867827),(295,75264524637605817443016904),(297,1139547610358341734),(300,14362820694),(303,9335169517710417797235),(306,12550561915),(307,123705528360993),(308,138552290533454),(310,14765605011),(315,8485749998277332549646),(316,1085495068646301872),(317,120960373588107),(322,72846304045474638944657577),(323,64986551913254707258335368),(324,1040445325121503367),(325,1013423726350540953),(326,2271877479334687806636249575604240),(327,810745251450986635),(332,67077793079343),(334,53332488618016),(335,72543813867697665189732385),(337,66498890031615083761713286),(338,113262248255635),(339,1067465817534947350),(341,1139534414810308722),(342,11289668611578937106450),(343,123708950913169),(346,102816485367922),(349,1139534415279685789),(350,508960090113048608),(351,102816350888050),(352,1139543211977138336),(353,819754100241612915),(354,123159127375905),(356,64987289796530653948436616),(358,8855504620655008465011),(359,64987511238522682488291475),(360,126452226809958),(363,131953878491194),(364,1116996623853338792),(365,7969808679346279465096),(366,544997684231733304),(368,510086307623423279368828608538),(369,927837185045168150),(370,4464404833902378016800),(373,68726657892399),(377,9187564032779678744752),(378,936862535436583047),(380,9298194954321861992519),(381,2474753587290744318060569953755168),(382,126458870489184),(383,810744151738220686),(387,15436726383),(391,8892118859784725340299),(392,433330395495545679354710450198),(393,123152416120863),(394,1080990366620868662),(395,1139514622124163105),(396,123709152518301),(397,1121528814004609245),(398,1135039059975454778),(399,1761394),(400,292768064666468384),(401,1277985),(404,69520872417657841049870433),(406,132505379938449),(407,100063008055350),(408,1121520013012082833),(410,5131838389444095528419938783420443),(412,9298244508215709925551),(413,8892344074404871397580),(414,549471593488007194),(419,1499250),(423,131949583491136),(426,72845455256526777952116878),(430,15033253921),(431,1139531664151781490),(432,127558852591782),(433,1040448076047851662),(441,1008886590141939745),(442,7896026148918587023386),(443,1085466478256726191),(444,10470228001),(445,76171181577312615805476893),(446,134704470073458),(447,67077591801903),(448,138550679920694),(449,1139547611097038878),(450,53332220182560),(451,265729972281516054),(455,1085484072322023622),(457,783669770032766991),(458,56826413324833400894414988),(459,8265073670418691309601),(460,292768064666533920),(461,963881381267652723),(462,292768064398032928),(463,1099002567986659442),(465,702604427185627164),(470,9335169526511208890573),(477,131956831281216),(483,8560329705973458714759),(487,1035927976699158551),(488,123708950945945),(489,123709823778849),(491,837766299459616934),(496,508960090381090833),(499,1892466),(500,123709554925713),(501,1035919732711039073),(504,1135009370880303128),(510,8486430115491096485970),(511,53332488683552),(513,123707608793245),(514,15100747921),(516,1080949679992610849),(518,111611974221965),(519,114912522731674),(520,16913399838),(521,9150548944142107000882),(522,842271545871089778),(523,1080966175620202557),(524,8301967174510170022033),(527,1139547611097399374),(529,1859699),(530,4058747614811778531342),(533,8892371099300633370793),(542,1139534413333717165),(543,9150666052578712027296),(544,117269494288329120636485649),(546,292766415130451997),(548,113259898847265),(549,12550840443),(551,116562259992721),(558,8264961052936457420826),(559,123709286916241),(560,72845344589573134576918664),(561,292764215570325529),(562,950307354829053983),(563,123709890428961),(565,131951059927073),(566,9335169526510873321587),(570,72846488431801645016768544),(571,63229100089403),(574,14295916658),(576,2039922),(578,14161174642),(579,963886882650996851),(580,132505043869835),(581,8892344039765488967711),(588,7718420587),(589,1085463728604979342),(591,544988887064903712),(592,126454038650904),(593,1117005969499996217),(597,13825335360),(598,126457662529600),(599,48384350765126),(600,48384350765078),(601,48384350666774),(602,47834259308566),(603,16107815023),(604,9334894774494520754291),(605,66528238829624),(606,123709286916303),(607,1085491219147604166),(610,932347389729431687),(614,16107626608),(622,614087779435475895334065266718),(625,14161436786),(628,999534),(629,134704335839346),(636,1117015867454570648),(638,5755947164180303822876),(643,990911229396074611),(647,16108011642),(650,14564368538),(651,8486511163792654278743),(652,1116994970558857329),(653,1067421839351775292),(654,4612235521360111607837),(664,4868347825001033473641364408623135),(665,9187564039927443488925),(666,62870636662092568835793031),(667,132506251952281),(669,136905372737696),(670,139103053611165),(671,8486466158039661658246),(672,391843406298734606),(674,436881601528569878),(675,35737886392352),(676,132506251927705),(677,1085491219214500000),(680,16107126814),(681,67078330368065),(682,72845455409661261185933454),(683,1085491219147604110),(684,132505379938511),(685,950359589014364275),(686,15033663521),(687,1117019165787865203),(688,139103321661585),(697,1103499570611110003),(698,1884387),(699,9335169523761758765171),(700,8117531279314518638707),(701,123159127646304),(702,121510061416480),(703,13429788193594314162220),(705,1139534964834394226),(706,1139522869333803122),(707,1085495067505189033),(708,136354877866095),(709,6899902034917157068915),(710,63229100089406),(711,1085494517279613073),(719,7382851643),(720,9335169526508390031475),(722,549472143847866410),(724,616564265563687257995042103411),(728,1013427577795747955),(729,120958829617266),(730,52895891710510119625957409),(732,36876517660846277668519979),(733,9150404751430273728542),(734,1085494517749383337),(735,292766964349526048),(737,119309226369078),(739,138550948356211),(742,14362001441),(743,76473708761163329214783603),(744,102262836715550),(745,120960709116018),(746,6936818041063652671602),(759,7896134289743120777331),(760,544988887400505376),(761,5682034072250747191318),(762,1139528367362121843),(769,6899902032168378056819),(770,113262180819002),(771,1134990677236408344),(775,1085494515534741673),(778,67077390426159),(779,544983388365709337),(780,9335137989766931775669),(781,15436726394),(782,11677851755),(785,1035930176594624570),(786,8892344070006086434985),(787,113812741693455),(790,131953073274942),(793,8892344074404670046384),(832,1134992876326101023),(834,1134992872366907422),(839,391858252256043039),(853,1135039612752101545),(855,1040428282691068039),(856,783720353943920781),(859,563003285104230429),(870,14315123789751604543522),(871,14094540954),(877,990895282651816076),(879,1121520016166199441),(881,14499591230488700059682),(883,4612230989720387510304),(885,3219763),(886,120960171851915),(889,486447590205251631),(891,4464621025927757422624),(892,139101778436253),(896,65289410557456870878118033),(898,66498668206768152319230031),(903,80273610948638),(906,1080944184179867760),(907,842269349062525062),(908,1139544862251253969),(913,1116972981198831736),(914,80273610948714),(917,8855473083357954695207),(920,1139543211977146575),(949,1035951623716331725),(964,391843406298734618),(965,4612231017210057261081),(981,292764215704543257),(983,819735405792378934),(988,927821796849270862),(993,396364600662482975),(999,76171477306276165937881288),(1001,2914864812663677116442),(1003,98968060395688),(1004,1134987379708313724),(1007,6241738779),(1011,111611974123661),(1014,113261912383542),(1015,136353267253359),(1016,6936818045462168944774),(1017,563003285641371677),(1023,1035951067315855456),(1069,8265132239754171080737),(1070,1135033562417815654),(1072,963884132261257331),(1074,1035945575932190859),(1091,9187564042676491460815),(1104,1139543211977072800),(1105,15435948062),(1106,131956832059503),(1107,60480119693379),(1108,14832836817),(1109,113813011112078),(1110,131956831797359),(1114,119311441690777),(1115,936862535235526801),(1123,119311240405195),(1124,977397681265098894),(1125,120960373448861),(1128,10469777441),(1132,16108011631),(1137,116011027513491),(1146,563013182722416702),(1153,391843957598208031),(1156,86322065752122),(1157,80273610948672),(1158,1008886590141939808),(1159,123709890896079),(1162,1139534414675706009),(1164,139102114128026),(1167,508960090112655377),(1170,123709555318944),(1173,1013430876330262673),(1175,16980353224),(1176,9150593984536427307062),(1177,1117015865104793657),(1180,120956615057555),(1181,68727060914238),(1182,508960090113040416),(1183,120960373448851),(1184,139103322128538),(1201,16107036702),(1204,13825335326),(1207,8486340029205837258813),(1220,1085481323139809415),(1225,9150404801458388541468),(1226,1035930179346415643),(1228,16107552879),(1230,123156980162656),(1232,1040445877024571527),(1233,4611978786491785805853),(1235,381322408580641962601415589930),(1236,8892393620597305336007),(1240,455612715245090992391564951686),(1248,96218677321870),(1256,1085481872090595501),(1259,65289669010057027776749704),(1263,3210089283434741751825),(1265,102816753819802),(1266,463901001544753174),(1269,842270998531358858),(1271,4243142982560129671199),(1274,1135043453391888414),(1276,136346555850807),(1286,4464503913093844484121),(1287,837765749099577482),(1298,463918595878543382),(1301,463901001410535438),(1307,517946396499173414),(1308,76473561092592257751924762),(1314,139102315430088),(1315,118211057508499),(1316,72846340893923491622494343),(1317,1085491220020134095),(1322,4464404830053214715921),(1327,517946396499173398),(1333,950316152063123478),(1335,1013429227600077003),(1339,1040449725315760270),(1342,123709823721632),(1343,55011437846607210907697183),(1344,136904298930380),(1346,936862535503896711),(1347,569514684466392652439331405958),(1349,968388282987135177),(1352,120960708993171),(1356,851278746333962378),(1357,8597218666330316988586),(1358,4243016880121228550169),(1360,15101305032),(1365,76471457997167111827701928),(1369,139104597319868),(1370,3210012709596625584153),(1371,4611978784842115702810),(1372,120960373604556),(1373,1135039612752363721),(1374,4464404833902378024992),(1376,1135039612819579088),(1379,123709622419609),(1386,14832697501),(1388,2914878323462559227926),(1390,396364601467789343),(1395,123709554950301),(1400,544997684231815238),(1401,8892380109248801398926),(1410,136903761952921),(1412,15906521293),(1419,123709890822301),(1422,102816485294234),(1425,1117024664621293736),(1429,115462278439051),(1431,544971292731113504),(1434,74961702814824861019668632),(1443,2914864804417272758289),(1446,436896997308817433),(1449,1035945575999725773),(1450,1135039612819472588),(1453,139100771664029),(1459,123708816728209),(1463,932341891634348177),(1480,1139544860908806301),(1482,792729753094414482),(1486,65288746528717261354746001),(1487,1085463728873414798),(1489,932356186829086859),(1490,1117015863091470423),(1496,6715092272221681606670),(1500,4482848325663525781442146834940040),(1501,139103322177744),(1514,1117015867252736089),(1519,8486479672687237652682),(1522,131953610055734),(1523,569517707961641409315949715604),(1524,111064097464474),(1527,64383048328715367900954771),(1528,563016481593065532),(1529,8486322025257252274310),(1534,9298280541962209190092),(1537,896312544523829383),(1541,7637771781922016583734),(1544,1040428282691272873),(1547,544755278406032920444406988938),(1549,9335092949373081411738),(1552,563016481593032760),(1560,9335169526511208620205),(1564,98416425255046),(1565,113813010727054),(1570,788210208669253766),(1587,1135039611141693582),(1590,1049465171377447046),(1591,1035947225669755014),(1596,9298167905234494955581),(1597,15033565217),(1598,1080966175620202523),(1602,15435948096),(1603,98967590600734),(1605,76171477306276163790143656),(1612,842269899086971035),(1614,111063292403859),(1617,101716571013289),(1619,842269349196808334),(1622,1080943078694838302),(1624,115462546604170),(1635,1139544862250991788),(1642,1013430876196044941),(1644,508942495779250208),(1646,792729753027223687),(1650,1085466478122491934),(1652,120959836332171),(1655,1135039612752502985),(1658,1008889886528970839),(1660,657601420891791393),(1661,1085491220020134100),(1667,15503081502),(1668,128104850071694),(1669,1135044011469701289),(1674,127001982623774),(1677,123705796829338),(1680,1013430876934668495),(1682,927841582420713487),(1684,75263159357832243644145800),(1685,123709890961623),(1690,131957301805227),(1691,436884901741330463),(1694,596758433233301061579059953696),(1698,16912957563),(1699,806192165813674015),(1702,1139513522210095258),(1705,1103480874954039442),(1721,103366643605651),(1725,139104060448956),(1727,4501523526773063172146),(1735,644062579161038879),(1739,846779546028318867),(1741,98967590625448),(1748,15435948079),(1756,12483256435),(1758,837769589873303595),(1762,963870386016215063),(1767,355810211233259542),(1769,549472143847866394),(1770,36573806464468972835561497),(1780,13825335343),(1783,1035911484024561697),(1785,67706560945655459191447566),(1787,4612231017210728382493),(1789,123705595469969),(1793,846779546430816403),(1797,114363102445583),(1799,1040445877024596103),(1809,7600567518458448183328),(1810,562985691509096480),(1814,819702965232467994),(1820,792729753094307879),(1822,7674777879852872949902),(1825,1139543211641364653),(1828,131955220668463),(1831,1139543211708489904),(1835,12483272827),(1843,3209999211442194341917),(1846,846779545893945483),(1847,76472675437228434505547921),(1851,7859033637662647066764),(1854,69517699032671230961770526),(1857,138554572234864),(1862,74960116241692341310070841),(1864,1080962878159519856),(1865,1135039612819316912),(1867,102262836715584),(1868,98967926169768),(1873,136351925100664),(1874,12483256350),(1876,517972787932512298),(1877,102266796204086),(1878,16912441374),(1884,10201341985),(1889,9298122867041077305433),(1891,4501487472134567878682),(1892,1085468127255675049),(1898,8855401009271242760281),(1900,995407130697097386),(1908,4612235490020338933786),(1909,1134992876326101017),(1910,1080949682677350433),(1915,139103322112160),(1916,842273747645841542),(1918,9150593984536695742522),(1920,138553901154415),(1921,1035951073422860384),(1923,126456320352314),(1924,126454307086364),(1931,1080966173405634672),(1932,9150666047630171045977),(1939,139102315061402),(1941,1035908187906162799),(1944,76473708761179823500034248),(1945,12483747926),(1948,9335020891779043483802),(1954,126450683093025),(1956,83570333638680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d600f86510ff5 0x761ce801d02ed 0x229a10cc0230159 0x86430684af0cb2) (w 0x48441c8647108e 0x1f840da883f0bd2 0x1fec1d283a70742 0xb02090c0ad003e)) (q (w 0x20e4156835702b2 0x1bbc25786eb0dc6 0x76c32d86591086 0x16444538af103f6) (w 0x183403882cb1092 0x20f41d383a10156 0xe9400180010f6a 0x944026801f104a))) (q (q (w 0x2102000c0ad0242 0x2001c83f0bc2 0x211c41f800302b6 0x7c3fd8647036a) (w 0x11ba000c0ad0046 0x245404385690a92 0xe29c8a7d0ac2 0x5a40b581a31aa5)) (q (w 0x1361b38e02803f 0xe4a038c32d0bfd 0x1fc3dc870f188a 0x2ae23d8bee810f) (w 0x1d5439b81850f21 0x1f0c00c40ad8336 0x1e9a090c3b50792 0x1d220acc837030e)))) (q (q (q (w 0x6240c288770466 0x620b4c7a71dd6 0x95c1ce416b8c9e 0x5ae084816a830b) (w 0x1b6a0c4c4ab09d1 0xbb20dac52f06e2 0x2aac00541db82b6 0x21c42b0874283f7)) (q (w 0x1e84776818302fe 0x193c46c42198efe 0x88e3c488628443 0x1e8410c82378c9e) (w 0x1dfc3d0837b0272 0x53c0a3881d0552 0x3c5c07a42199012 0x236412ec15b04b7))) (q (q (w 0xab60a783470503 0xa0215bc8d903f9 0xc7c1114281829e 0xab440487a10272) (w 0x10143a142238502 0x3bb40c1817f10e2 0x88c0bfc77f0f42 0x8641f34223828e)) (q (w 0x17ca10cc2230ca2 0x218c10c80ff1daa 0x20c22040ff863e 0x91474842238002) (w 0x2ec69481370412 0x1d0c0d080430182 0x31f456a80e70446 0x5cc21c84cb00fe))))) (q (q (q (q (w 0x1f3414e83ff02ee 0x2c1440e851310fa 0x1e84084815b0f42 0x142c367887101fe) (w 0xc7c43184850432 0x399c3d040ff9012 0x142c07f85250efe 0x218c40e84850432)) (q (w 0x20c207fc809063e 0x14944388223831e 0x142c07f87a102fe 0xe1a07fc4850432) (w 0x399a122c77f02fe 0x2074292877f02fe 0x3c9c44c42818f42 0x63c172841706b6))) (q (q (w 0x1e8414088711062 0x207424282190a16 0x56c44b831f10c6 0xab62f888968503) (w 0xb0628585130be1 0xd1c40480ff0501 0x3141f3857481ff 0x121407f8009082a)) (q (w 0x229207fc00d0432 0x88407a42818c9e 0x8860ad80ff1e2e 0x23640ad825b01fd) (w 0x91612287a084b7 0x21c4418818f0559 0x207412285250c86 0x1e84084850b0a26)))) (q (q (q (w 0x96c43186511012 0x88611080e30432 0x1e8212dce4909d1 0x56c2c642238446) (w 0x21c41118540855b 0x10bc61d84bd00fe 0xab444242cb8f42 0xbb607f888d0c86)) (q (w 0x11fc25a83b50595 0x42410c851108e6 0x348478c42cb8f42 0x13fc56e84c90c86) (w 0xcde431847308fe 0x5fc1bdcd8f0869 0xe263d08319121e 0x88c14e86270a81))) (q (q (w 0x144c3d0838910e2 0x2a841768f18853b 0xa741da83bf0966 0x4241658337127e) (w 0xa7640488630f42 0x1502165c59b1109 0x13fc61d42ed88d6 0x7541f182ca8713)) (q (w 0x184c17884350ade 0x11cc08484b5076a 0x22343d0848310c6 0x3fc21180e3006e) (w 0x35fc44242cb82b6 0x11cc16588090ca2 0x3fc0718037111a 0xb2e23f83f30766)))))) (q (q (q (q (q (w 0x19441c5c58d1109 0x56c07f888d071b 0x3aa419b88848727 0x20741a88337842a) (w 0xb2c1c988090552 0x1e84071848307de 0x3fc10c807f111a 0x86403f83890a1a)) (q (w 0xe24165850c873b 0xfbc19b42cb8432 0xaa440e850d06a2 0xe243d0848301c6) (w 0xb2c07f8219111a 0xb2c1c688088597 0xb2e0ad80ff111a 0x27426682ed1011))) (q (q (w 0x218c3d0839d0596 0xbb647182cb8906 0xbb478b82cb0c59 0x21c2165c15b01fe) (w 0x5dc235818f0dbe 0x1b3409f82f10036 0x1f341248309060a 0x20c43d082e710fa)) (q (w 0x297c000815b103a 0x2074446821b0552 0x8c07c8dd30b4a 0x20c41ad80ff0552) (w 0x8641658f271132 0xc2c54e401b903a 0x6c07280e70ec2 0x1e8440e80ff1062)))) (q (q (q (w 0x6e10c82cb0442 0x20740118237056d 0x1e8400d817f18fa 0x1334404401b81fe) (w 0xa741c5401b8036 0x3fc00d84cd111a 0x193c1c5401b82b6 0x56c00d888d01fe)) (q (w 0x214c0e280f48037 0x396132815b0036 0x194440e88a50375 0x3fc072825c81eb) (w 0x2de05b815c8437 0x59405b8cd5182d 0x3407381a30a4a 0x86412285251272))) (q (q (w 0x20c205bc0e5103a 0x1d8440482a90f56 0xe4c4048109016e 0x1e8407f80e5103a) (w 0x190c45240b790c6 0xe120aecf190036 0x63c0bb81a3883a 0x574418815b0212)) (q (w 0x21c443187a110a6 0x2de00d821b016e 0x6c05b80f51011 0x86a05bc0ff01ca) (w 0x2de00d80b70502 0xb92072c15b1ba9 0x22b40f240f582b6 0x3fe000815b03fe))))) (q (q (q (q (w 0xc820aec15b02e5 0x56c0bb417382b6 0x5d60ad817482ef 0xe6210cc15b05dd) (w 0x56c178421b82b6 0x8de0ad88f48443 0x2af2122c15b1569 0x56c4d1425d82b6)) (q (w 0xa760ad8d3c8503 0x7fa15bc15b168d 0x56c49d41ff82b6 0xb960ad8a0c8597) (w 0x4fa045c0010115 0x40dc413f8002 0x1260ad80488373 0xb82175c15b05d5))) (q (q (w 0x40f242e182b6 0xa7e0ad829e83cb 0x20a176c15b09f9 0x56c18e40018002) (w 0xbbe0ad87d28107 0x632178c15b09b9 0x56c17d418d82b6 0x50e0ad814285f7)) (q (w 0x6ca18ec15b0c45 0x56c00e41b382b6 0x21e0ad8086803b 0x5720adc15b0309) (w 0xa840ed41858272 0xcde11188708643 0x5021c2c5e109d1 0x176c27441418a66)))) (q (q (q (w 0xe2e08e84e88713 0x1e6203dc3bf00f5 0x21941cd438d82ee 0xd1c1fc800d094a) (w 0x31ec24581568727 0xe766d484e88733 0xe4e32883931e65 0xd1c1c9865310c1)) (q (w 0xe861fc8c3a8727 0x15740ab841906f1 0x1a45f943a582f6 0x27c1fc8a77000e) (w 0x36e428740698726 0xfe40348c3a874f 0x7d461d4069813e 0x1a429f8ba30b32))) (q (q (w 0x1a61fc8007013e 0x27e4b1810917c9 0x1cca0fac67509d1 0x1fe43d6880301fe) (w 0x7fc298879881ff 0xeae6a284e88753 0xe84003800d072d 0x25c14580ac872f)) (q (w 0x55c1cb817b0742 0x1ea145c3a1012e 0x1ee0348aa1121e 0x640bb810901fd) (w 0x1e34079879c81ff 0xfe400684bf01fe 0x25c03f80690726 0xe84376807b0516))))))) (q (q (q (q (q (q (w 0x1e34656827681e7 0xa2c03d809701fe 0x1a40ff83a100fe 0xf745aa86ed0726) (w 0x14844878aa101e6 0x243c54586ed0a46 0x1ee1fc86ed1542 0x1a40ff8da903c5)) (q (w 0x3ce32783f9019e 0x20244038447002d 0x541c640178e66 0x12040f78117174a) (w 0x1fc60d8c6f07be 0x47c00c807b0516 0xe6c1d08393000e 0x144424880f3001a))) (q (q (w 0xfe4286852f125e 0x1e841f0872c802b 0x5e6c7801681ff 0xe3c1f383a901fe) (w 0x7fc29781af002a 0xa2c1d0809700d2 0xe6c1c9801900f6 0x124428980f3001a)) (q (w 0x561fc85110a1a 0x2ff42a0893107fd 0x1fc00b855916a6 0x1ec14583a1012e) (w 0x124428980f30032 0xfe428880150a1a 0x37cc03481ff0726 0x1ec14583a100fe)))) (q (q (q (w 0x5e1c980f30032 0x1ee40782eb100d 0x341cd83e7002d 0x1e7a00bc3f901e6) (w 0x5400b87a705d6 0x1e9a00ac06903fe 0x5e3cc87690d6e 0x1243a082ad0e7d)) (q (w 0xc7c23c8a45002e 0x10cc29f84390ab2 0x12242ab81971156 0x52c09c83f9000e) (w 0x1a40ff801500c6 0x20240cf87f6802f 0x640ae8109100e 0x54400b8139063e))) (q (q (w 0x2062024c393002a 0x25e6dc8615055a 0x36e404b81fd1035 0x1a40ff8da90092) (w 0x7f2024c01502a2 0x3ce6d4878f1d4a 0x3fe00a831f10c9 0x36e414c80971035)) (q (w 0x3cc024817f01fe 0x52c03481ff002e 0x205a00bc01502a2 0x1dc439a818308b2) (w 0x1260bc81fd010a 0xfe42448557032d 0x25e00a80630296 0x54409c8db90091))))) (q (q (q (q (w 0x25c0bf85df0866 0x42403481ff0296 0x5c53b801902fa 0xe4c00a806307f2) (w 0x25e1f380168093 0x3ce2e886150f3d 0x7fc04b80490f1e 0x12600a815100d2)) (q (w 0x1e3c03480f303fd 0x5c683801502a2 0x36f451c87f681e7 0x291449785730f12) (w 0x4e403481ff001a 0x6407980491156 0x18c1fc801714ee 0x54404b8db90726))) (q (q (w 0x3ba4407400d802a 0x7fc6de876f0fee 0x1a46dc800d0f12 0x1240a8814b0272) (w 0x29dc00c809701e6 0x5403183f9002e 0x36a40ff400d8726 0x5e09484e8802b)) (q (w 0x13a2024c4e11249 0x1243b340638bd6 0x20da024c17b02d2 0x1240ca4069831e) (w 0xfa443b40498f4e 0x1e9c41b8681031e 0x1240b48767116a 0x1d240c588368093)))) (q (q (q (w 0x1263d38049012f 0x25e3d38405012d 0x25e04b81590ecd 0xc3425d860b03b5) (w 0x3fe78084e881e7 0x151a08fc07f02e9 0x26424d412984ea 0x21c46fd876082d3)) (q (w 0x1024235818f030e 0x16d20c1c8310f42 0x63c3c741958132 0x1a43d341979022) (w 0xc94582813680d3 0x14d40398cf8826f 0x234475c817b017e 0xcb42a78c7b032a))) (q (q (w 0x88205fc54f18f6 0x19cc27441958212 0x7be2f38424833f 0x18620fec35b04b9) (w 0x31ea12ec3710a7a 0xe416d42778526 0x2fc40de428b8226 0x2fe14b80be837b)) (q (w 0x2b9a14cc1d90431 0xbb43bf42eb89c2 0x191408042ed8f0a 0xf14145813507da) (w 0x2b5401c84e50ca6 0x8ec2ae8c7b0226 0x34ac2b5410182f6 0x4061e9817b0202)))))) (q (q (q (q (q (w 0x8c04d80630589 0x2ec04c81ff063e 0x5ec2ae88b500ee 0x40463d823b0072) (w 0x2c1e289d680c7 0x26e03b80750766 0x19141048653064d 0x4d4078809b0186)) (q (w 0xe4031828b025e 0x8ec2ae8c7b0226 0x205a031c17b0202 0x8cc056409b832e) (w 0x159a0cbc3790203 0x31ec0ab84e1162e 0x18c1f2817b015a 0x8ec1198378864b))) (q (q (w 0x13a2192c3250072 0xbac0cb4371896e 0x2bc2b342eb82f6 0x138416d812f05d6) (w 0x240bd81970226 0x8c14f40af864a 0x82466e81ff009e 0x194c18f8645064e)) (q (w 0x3c419681350516 0xc940bd8113025e 0x2bc63d855d0476 0x78c2e9404f80c6) (w 0x231c16281830bba 0x22a426d832d089e 0x2bc11d8c7b009e 0x51c284404f80c6)))) (q (q (q (w 0x33a41b940638906 0x18e2ae804f00c6 0x169c1e1832d07d9 0x6ec2ee8f0310e2) (w 0x31ec11d80430136 0x2fc0ff40af858a 0x6ec2ee85eb0446 0xb1463d809b015e)) (q (w 0x2b5429688b50a52 0x18c00680cf0476 0x157402783730296 0x2b5445a87008137) (w 0x14b404d810f01ce 0x31ec2ae823b00c6 0x51c046804880c7 0x21da024c55d0906))) (q (q (w 0x130c09a406980d2 0x3c02180b90412 0x3c473788b50766 0x19c1fb827b01de) (w 0x14bc039806b0296 0x5ec024806906e6 0x31ec2ae823b009e 0xb2c0c1404980c6)) (q (w 0x10c05d832d00d7 0xfdc73b835d0766 0x8ec0bd807300ce 0xb22046cc7b0aba) (w 0x26e2968ad50086 0x26c0b382d30245 0xdcc0738483059e 0x8ec027817b011a))))) (q (q (q (q (w 0x23633f8c7b0aba 0x2340a5814706e5 0x13c2ae80630092 0x14940bd80ca8093) (w 0x18e02481010092 0x18c046c26706f1 0x1a043d340498092 0x26e28c889e80c7)) (q (w 0x7fa057c18105d9 0x28ac0ff40b9813a 0x2ec13a828f00fe 0x1cc07781250186) (w 0x32e14b81fe817f 0x10406182090269 0x3bc1b381628187 0xdcc0a48e6c819f))) (q (q (w 0x5ec03a836b072a 0x157411d8049009e 0xd34024407598f6 0x40614d846081df) (w 0x40419b82cb06b9 0x1040bd88b50203 0x31ec11d8075001e 0x1574024836f00d2)) (q (w 0x8ec02081008227 0x157463d8075001e 0x4545ce410182f6 0x4060808068822b) (w 0x216c09b85130379 0x31ec11d804102f6 0x1861de80608247 0xf0c06180bf0485)))) (q (q (q (w 0x3c41d9817d07b2 0x40403481150246 0x3bc1a9836f0226 0x31ec18f8075001e) (w 0x8ec2ae8149019e 0x13a205fc17b0092 0xb1405f8045038a 0x48c07883b300c2)) (q (w 0x1a401181130202 0x31ec077835306de 0x524067800f063e 0x5ec024823b0aba) (w 0x1be4034404580ea 0x1862ae80490596 0xcda05fc2cb00d1 0x17c1ae829b00c2))) (q (q (w 0x3c020804500da 0x1240bd8149019e 0x1d463d855d0476 0xa1c1048bb8808b) (w 0x33c0b280110082 0xdcc0a2810f01ce 0x124027817b008a 0x1d463d855d0476)) (q (w 0x4415980aa808b 0x39c38080410766 0x22d41648145021e 0x114039807706e6) (w 0x8ec2ae8c7b00ea 0x106024804f02f6 0x55a022c3230466 0x12402080450806)))))))) (q (q (q (q (q (q (q (w 0x153c1ae404182f6 0x12609c85f2808b 0x7fa027c30703c5 0x8940ff405f8522) (w 0x1b665381fe80c3 0xda039c11714bd 0x6dc3c540759a8e 0x2ae4b481d080ef)) (q (w 0x12c2061c1a302ed 0x56c0bb40cf81e6 0xe4402d40ef8616 0x424061841280b7) (w 0x132061c2a90032 0x424067404d828a 0xf3c084832e819f 0xa4401540f19146))) (q (q (w 0x1e741c487a08057 0x406181812881e7 0x43e3c883590231 0x26c2038c29700e1) (w 0xd6c2dd4113835e 0x9bc0ff41158f4e 0x49614a85bc8247 0x18841ad851b08e9)) (q (w 0xb142a48210825f 0xd5405941358892 0x4de22d809d052e 0x76a0a4c64f1df9) (w 0x13a20adc23500ae 0x14e4495416585ae 0x65e30b87548307 0x1fdc32780cf04b1)))) (q (q (q (w 0x264c4f741498292 0xe1c3b941a38ede 0x115421741b78a4a 0xe40fb41bb877e) (w 0x5ec02c8398837b 0x716011837080b3 0x193c12c84cf0185 0x15ec30286510fda)) (q (w 0x78a061c1e30fde 0x30c1ae82c50bc6 0x964239810a8187 0x306c2d381ea8217) (w 0x3c9c23f85590766 0xa2439141d1828e 0x89c066822f03a2 0x76e406800d0846))) (q (q (w 0x8c414180b30e8d 0x414640b384ea 0x22042f680b30d9a 0xc1418481090faa) (w 0x227c1ad8173101a 0x15143c181db14be 0x187432782590212 0x21d4448880d0bca)) (q (w 0x30c0f186511042 0x76e61088228167 0x52605986510291 0x8bc0e882890f5d) (w 0xd4c1ac85a10ede 0x7ae113800d0846 0x3a341d982a30c31 0x17fc30085cb0b4e))))) (q (q (q (q (w 0x127c2898439024a 0x5cc13a800d0be2 0x2840f48a0e824b 0x18740f5812503ef) (w 0x24cc18688070b86 0x5243278259001a 0x30c05981e30ca2 0x27bc4034125844e)) (q (w 0x33c0f5821a8423 0x7ae3278259099e 0x1872111c9ef1001 0x494108822303d6) (w 0x19440a4864f04b2 0x49606180b303c6 0x203c011810d025d 0x193c12c8933061a))) (q (q (w 0x49405986510292 0x7f4067880e821b 0x4940868223099e 0x2cc0a4864f04b2) (w 0x176444b40b38ca2 0x6c38a410d9122 0x43418682110bb2 0xb5c4cc825903ee)) (q (w 0x19440598be50c9e 0x6e061800d03c6 0x187404e82970aa9 0x30c22d865103c6) (w 0x2ce00d835d18f6 0x2cc43885d903c5 0x6e00d835d031e 0x150421c81211c15)))) (q (q (q (w 0x193c12c822d099e 0x1fe441588350186 0x89c0e840b38036 0x11346c784328243) (w 0x1944059412587e6 0x4dc01d81fe8167 0x33e43288121106e 0x157463d845b1c1e)) (q (w 0x3421180b302f6 0x20ac41788110186 0x6c417834f0036 0x57200dc3e70046) (w 0x2f9427440498092 0x30e26780488167 0x13a2090c03f0311 0x1c6477b4149807e))) (q (q (w 0x11e291804700de 0x164037ccef1541 0x141c0a580ea8313 0x14942b485671a36) (w 0x52e1558ef681d7 0x1be00d852300dd 0xb8411c813d1325 0x3d43f641d18436)) (q (w 0x11a40e841eb8fde 0x123c559856306a6 0x2ae42bc82590926 0x6c32882270c9e) (w 0x7ac0f1406f80de 0x1be328806f033a 0x15c2748a5f0c09 0x1bc0518549046a)))))) (q (q (q (q (q (w 0xdc432880230036 0x1be09083e70046 0x8d44f780cf1041 0x170c2648ac704b2) (w 0x1bc11387310676 0x28e328801b0a46 0x194400d80df02c9 0x2f9424c40cf8146)) (q (w 0x6640864121900e 0x33c090810909d2 0x37c051864f04b2 0xd8a051c01b0ca2) (w 0x28c1f340cf813a 0x208411c81da8147 0x33bc5508a4b0992 0x194400d806f0146))) (q (q (w 0x96473381a28243 0x484154815b09c2 0x33bc5508a4b0b86 0x194400d806f0146) (w 0x5942a4815a82cb 0x292c2e181210552 0x1bc00d8cef1542 0x2ca090c6510146)) (q (w 0x48432880a31a8a 0x28c09080828167 0x924186809a82cb 0x4240b28a5f0137) (w 0x48432782590166 0x28e1f380a30ca2 0x89c3988ac702b5 0x1fe440882a900de)))) (q (q (q (w 0xd3c00d86510146 0x2ce051882f007e 0x292c09285150765 0x1dcc0a3834f19de) (w 0x96408481b7070e 0x7fc0fb890b0c9e 0x6c05988370076 0xfc408806f001a)) (q (w 0x194405187f9105e 0x297c041403b87ce 0x1042e681090136 0x11c0c4865102fa) (w 0x63400d803b02f6 0x5ec00d80470312 0x24ac056401b8076 0xf9a01dc17b07a2))) (q (q (w 0x8c30d801b8036 0x11e78384e8807f 0x2242037c01b0639 0x6c041c5890b3e) (w 0x28e19788048137 0x11cc24180a10221 0x156479c8f27086a 0x4e409e815f1e12)) (q (w 0x2ce00a800d0046 0x283c4e085f71c79 0x14bc34b811f04de 0x5b41a983591e12) (w 0x3410882590166 0x446051830d002a 0x1a5430f85b90679 0x5b41a9896f0a5e))))) (q (q (q (q (w 0x3c9a090c5e10552 0x4e405989950216 0x28c08885e10242 0x54618822f0652) (w 0x34011801b03c6 0x2ce01f806f0136 0x4e409e83350ef1 0x3a40da81128217)) (q (w 0x2e7c00882f700f2 0x8bc4868a0f1382 0x3a60068c31098a 0xd5c200871b0afd) (w 0x3b1c379808b0b82 0x1d6c07481ff043e 0x194c12c82450206 0x1efc43785ed0cfe))) (q (q (w 0x5d403f815d01f2 0x7fa045c01b05fa 0x28dc11782751c72 0x24cc0668b2f0c2a) (w 0x5d403f808b1002 0x1ffc43782fd0216 0x89c006809b0166 0x6c01f802300de)) (q (w 0x1be46c81e2807f 0x96201fc01b007e 0x171c023408b8f12 0xfc2e380fe8137) (w 0x11dc44840b38036 0xfc041809a81d3 0xca40ff40838036 0x13a4081c3071b52)))) (q (q (q (w 0x13a437380a28217 0x171c05980830216 0xfe00d803f0136 0x21bc40b847710d9) (w 0x1d7201fc01b007e 0x3d24041c77b0a92 0x12c423989408137 0x132412280fd0272)) (q (w 0x2ce29183071496 0x6ac56382590942 0x148c22b8a4b075a 0xfc00d84e9060e) (w 0x6c287801b01fe 0x3fe0cf80fd8046 0x2082085c673025d 0x3a600d888901d2))) (q (q (w 0x42a023c673008d 0x11c07f830708ae 0x3f401f801b01d2 0xfc46c80fe807f) (w 0x3a5c1c2403f8036 0xfc00d882f105a 0x117c53e8b34807f 0x14e42b08233034a)) (q (w 0x20e041886c808f 0x142a074c03f068d 0xd4c289869509d6 0x3f607a80370be2) (w 0x208407e80df102d 0xc7c07487f704b2 0x13a409c803f1046 0x424512885681bf))))))) (q (q (q (q (q (q (w 0x3a8c07a880681fb 0x37c33e833301d2 0x158439f40df89d2 0x7fa07fc86d0eba) (w 0xc7c045407180e2 0x37c27480e91d56 0x2640ff408b807e 0x319c3e785568133)) (q (w 0x395c27440df88ae 0x6c783408b8116 0xc1c04540e98116 0x3c4188410b8036) (w 0x28c18f830d04b2 0x2b1c04d40f18206 0x9643b580b3088a 0x28c18f8731061a))) (q (q (w 0x8bc078834705fa 0x42c00680151862 0x6c04580e90b12 0x6c04588d9007e) (w 0x56045801b1e02 0x16241a380f50145 0xd6c045803f0036 0x52200ac0e9002a)) (q (w 0x5600d8015190a 0xdca01fc2af0731 0x244274408b837a 0x3fc42e4091802a) (w 0x112423e87048137 0x3bdc2b080470872 0x149402085cd02f6 0x37ec1f840b38646)))) (q (q (q (w 0x8c19180ed0166 0x63c27480910136 0x6c00a818b030e 0xc8c04885250076) (w 0x16446c403b802a 0xec17e83230a4a 0xee00a801b031e 0xfac41540598292)) (q (w 0xa5c24d854b0182 0xe6422d81ff013a 0x1641dd84ad0bd2 0x5ec01d8835105a) (w 0x267200ac01b002a 0x2fca01dc61d008a 0x1552022c4371806 0x6e202cc45b013a))) (q (q (w 0x23c1108219058e 0x5740bb805503b2 0x23e18f811680ab 0x2b02048c2ad0f39) (w 0x221c12785630b56 0x7740ff409b88ae 0x2ce12881ec813b 0x7fa050c0a103fd)) (q (w 0x77c0ff40e983d2 0x3c613581fe81db 0x7fa07fc27103fd 0x9cc0ff4103852a) (w 0x44611481fe8217 0x7fa053c251014d 0x7840ff412184c6 0x4be14981fe824b))))) (q (q (q (q (w 0x266209ec26103fd 0x27040ff414784a2 0x56e57981fe8293 0x7fa0afc58b03fd) (w 0x33940ff41659822 0x6265ca81fe82db 0x7fa0c5cca303fd 0x365c0ff418f9a12)) (q (w 0x67664c81fe8333 0x7fa0cfc25105c5 0x1fc40ff41a39d92 0x6d618781fe8357) (w 0x27aa0dbc5d503fd 0x1abc0ff41b984a2 0x74612886b0837b 0x7fa0edc58f03fd))) (q (q (w 0x2a1c0ff41dd9536 0x78617f81fe83bf 0x7fa0f4c28503fd 0x2dbc0ff41eb8672) (w 0x7de30781fe83db 0x7fa0fec28903fd 0x1940ff42038406 0x2c605881fe80cb)) (q (w 0x7fa108c37703fd 0x10ac0ff421f99ba 0x38607081fe8447 0x7fa112c251047d) (w 0x2040ff4207840e 0x7ce0f981fe8103 0x7fa114c55503fd 0xac0ff422d8e2e)))) (q (q (q (w 0x6ce12881b28057 0x7fa117c3d703fd 0x740ff420f841e 0x8c62c381fe803b) (w 0x7fa119c3a503fd 0x5a40ff423984ee 0xee128803a82d3 0x7fa02cc05903fd)) (q (w 0x1140ff423f916e 0x4de09b81fe808b 0x1732067c0cf03fd 0xaec19141ff8082) (w 0x1440cb424582f6 0x2b45b3837880a3 0x65e12284f31502 0x55a122c1a50661))) (q (q (w 0x32c02c424988be 0x16e02d81f880b3 0x66c23481db1669 0x20c20cdc04102f6) (w 0xebc06341db9c46 0x246048879e818f 0x13a20c1c1a50305 0xbec43741a59b72)) (q (w 0x6c4b1424f8bb2 0xe9c32181a5074e 0x20c42ec882e8037 0x9660a384e884a3) (w 0x59c24a80e7090d 0x1202073c52f1e4e 0x3a9428741678036 0x6c1f34261802a)))))) (q (q (q (q (q (w 0x1e4200dc16704c2 0x41c55c4167802a 0x98600a878e820f 0x321c300845304b9) (w 0x33411782230b2a 0x228c00a84230036 0x1da4094801512d2 0x25a402c8c7b021e)) (q (w 0x5417381c3034a 0x43e130801b02ce 0xa742e48ac700e5 0x228c22b864f1776) (w 0x6c0b381a512d2 0xb9c0e1810f04c2 0x2aa039c0150f4a 0x54039817b1142))) (q (q (w 0x1ce0878db90036 0x228a055c5530f49 0x5475280ab07ce 0x85a039c07302ce) (w 0x1cc00a879f1d4a 0x1d7a055c01700e7 0x240c07d801909ce 0x3c1c15482e714be)) (q (w 0x178424085e7083e 0xe0c00d807304a6 0x43e00d8073019a 0x1d7c27385f51609) (w 0x107c240810f0616 0x94c18385e70bc2 0x2ac039801b190a 0xeac039c0730c86)))) (q (q (q (w 0x1cc7128f008157 0x16a087cf07190a 0x1b3202dcda910f6 0xa0c0fc40018002) (w 0x617480008253 0x884082813f156d 0x1cfc09486cd0002 0x16c2f087c510f2)) (q (w 0x228c18483050552 0x3c1c1838059021e 0x2ac7808c851b52 0x1cc6a2801b05ce) (w 0x41cc88a28003 0x2ac6d4830700b2 0x2ff2000c01b05ce 0x152a02dc55916a6))) (q (q (w 0x228a082c4690196 0x1202087c0ab002a 0x55a000c10f0002 0xb9c08a410f8a92) (w 0x25a208ac01500e6 0x5ec63d855d026e 0x45413041298076 0xb9c094811582ce)) (q (w 0x54055801b00e6 0x25a42a4823280e7 0x400d87910336 0x4540558073002a) (w 0x6c2f2879e8037 0x432180ab002a 0x6e23e850a8003 0x1e32039c3b1018d))))) (q (q (q (q (w 0x11dc3fb40ab802a 0x12040008805100e 0x31e000878d002a 0x31c00086430155) (w 0x1e7423b878e8003 0x432380150f3e 0x3c0435b8f08802b 0x400a83468157)) (q (w 0x543288000802b 0x2b40c183788003 0x1e7a00ac17b122a 0x24c449e40c7842e) (w 0xcac00041158ffa 0xd440af81928253 0x209bc001163a 0xacc000413f8562))) (q (q (w 0x60e15a800082cf 0x20c9c3690001 0x1054000419b86ce 0x5460a88000834b) (w 0x20a7c14f0001 0xd14000414d829a 0x85e1a0800083f3 0x20a2c1450001)) (q (w 0xd3400042218692 0x94e1a58000845f 0x212ec36f0001 0x184000426186a2) (w 0x446088800080c3 0x2131c2bf0001 0xcfc00042678572 0x9be1b6800084d7)))) (q (q (q (w 0x2138c36b0001 0x4a448442738686 0x9ee2c1800084ef 0x2141c93f0001) (w 0x2cac0004095812a 0x57e0af8000850b 0x2036c06d0001 0x2d6c00042879196)) (q (w 0xa2e4f180008513 0x2146cd730001 0x3534000428f993a 0x6660cc80008523) (w 0x20cec19d0001 0x3b6400042938b66 0x6ae0d58000852b 0x206cc0d90001))) (q (q (w 0x6e400041b7836e 0xa5e15280008373 0x20f5c1eb0001 0x2a44000429b859a) (w 0x4ee09d8000853b 0x2101c2030001 0x314000429f8c06 0xa8e25c8000818b)) (q (w 0x2058c0b10001 0x112c00042a5887a 0xab620180008553 0x2158c3170001) (w 0x38400042b39722 0xad6721800081c3 0x2019c0330001 0x81c000426584ca))))))))) (q (q (q (q (q (q (q (q (w 0xae658e8000840f 0x2040c0810001 0x8b400041f383e6 0xae0158000845b) (w 0x215dc3190001 0x3be4000420f841e 0xe0018000857f 0x2026c04d0001)) (q (w 0x7ec00042c7948e 0x15609480548003 0x1b4094c14903c1 0x1fc0a4c2b900db) (w 0x7863c485410272 0x3c9c69a84eb0d35 0x97409d852f1232 0x34408d41fb829a))) (q (q (w 0xebc1e080351192 0x8241058585035e 0x3b448c831f025e 0x366c0fc80a100ca) (w 0x9941548037037e 0x18403781fb0a1e 0x121406240d18222 0x20da08dc22d034a)) (q (w 0xb02104c675061a 0x7e418f801909c6 0x143c0aa803702e2 0x1bc240806f01a2) (w 0x87e097821e81a3 0x9ac65884eb198d 0x2364274803703f2 0x1bc08880d100c2)))) (q (q (q (w 0x9a437b81708583 0xb042878e8302aa 0x1bc068831f0032 0x1a5a068c06f0902) (w 0x48c1378247052a 0x69405080450252 0x236427482a9006e 0x11600680d100de)) (q (w 0x3ab418f81e10031 0x1bc022850f0702 0x1bc18f404581a2 0x45608a880882ab) (w 0x1e940e184cf05b9 0x76a0e1c7a10f3a 0x8bc267835302a6 0x70c3c48139040e))) (q (q (w 0x8ba08ac019022a 0x54c22e83530272 0x45440088751056 0x13241fe41158032) (w 0x554240811482a7 0x114068806f0a1e 0xc8c0fd8288808b 0x143c0d68eac81a3)) (q (w 0x346037804501a2 0x2c41db84651961 0x31ec12182c5029a 0x5f40ff81110646) (w 0x1a2068c0d1008a 0x344191828903ea 0x116022835d11b2 0x143a068c6530065))))) (q (q (q (q (w 0x1160228115823a 0x16220aac03709d1 0x5540518c8501ea 0x142a0e1c25306a6) (w 0xf2c23c84350afa 0x196081806483b7 0xfcc1d981db0abd 0x76e05089891876)) (q (w 0x786499821b1055 0x133c3d280fd1111 0x3f600c83fd1262 0xfec0818e4f0a19) (w 0x4440c982271b36 0x3214310851c83eb 0x13a42c48f011e12 0x20ac63c81e083f7))) (q (q (w 0x262400585cf03f6 0x11401580a100ca 0x53c0df82078c36 0x4440e18273029a) (w 0x2d4c1d941c3806e 0x86e05085591312 0x11f40f081bf01fa 0x3141a98473090a)) (q (w 0xc7c088804504a6 0xe7a062c5750386 0x86c005847d06fa 0x186c005c31f00ca) (w 0x444062814f037e 0x11401585750386 0x109c11440c5806e 0x157c0eb84c7085a)))) (q (q (q (w 0xa3c1418cb10422 0x8b461c80e302ce 0x9ac0fc8111008a 0x3140fc81db018a) (w 0xbf44d341bf808a 0x70e011886f0ffe 0x8540e181bf009d 0x6fe06281f90542)) (q (w 0x1e6442689df0e79 0x11cc00c80fd1002 0x87c0328cb1063e 0x9ac0df81a5036e) (w 0x11408880c503f2 0x3160b98e2c80cb 0x80c13a831f0032 0x88413083530272))) (q (q (w 0x774214823081fb 0x84400881290a22 0x4dc15c826101c6 0x5b20dbc02b053e) (w 0x7ea08fc129023e 0x4e4015811f0326 0x1940db819d029a 0x8c1a981e1008a)) (q (w 0x88410381c08253 0x5340a8814f0252 0x1940228023036e 0x19c27182848253) (w 0x3c409180ed038e 0x60c13182110fae 0xac032812901fa 0x29ac6584065808a)))))) (q (q (q (q (q (w 0x2c40848059058a 0x31ec121814d036a 0x7fc0be823b0aba 0x312032c04500ca) (w 0x31bc21a40ed86a6 0xbcc10d85590242 0x191448c807d0a2a 0x34e05480d280fb)) (q (w 0x4c406980ab05f9 0x2ae0cd82df035e 0x4cc0d881630151 0x94c15082d50386) (w 0x7c401780250156 0x19b421480ff03aa 0x366c21c840f0b3a 0xac68585ff0bfa))) (q (q (w 0x6dc10a80590c8a 0x3aa428b40258902 0x3c2478087f319ea 0x78c17e802f990a) (w 0x2a60cd82df0266 0x3b0c26882370ea9 0x6c40b1802f0966 0xb540e18133022e)) (q (w 0x9c05482530542 0x10d41da8c6d0062 0x18d41f786710bf2 0x48474c8c3b0516) (w 0x175c03c80250206 0x16c1d783b10a2a 0xac0db821500fa 0x3424086450032)))) (q (q (q (w 0x96022806500b2 0x13a445187890145 0x120401186450032 0x31ec012813900ca) (w 0x15e2012c04500b2 0x393c2fe826d0816 0xa4400881030b5a 0x9e12984810c8a)) (q (w 0x16ac038824d0765 0x2468581eb03be 0x32c4071847f004e 0x1204322815f0bde) (w 0x5c03240278056 0xbf200bc025060e 0xd1c0f185890042 0x8600b864701a2))) (q (q (w 0x7d41fd828f0bdd 0x186a012c2270222 0x5e00b8021023a 0x9840e080a100d9) (w 0x552010c0950572 0xc646c802f83f2 0x1163c68b2f0f21 0x16e008826f0331)) (q (w 0xd4c5f881770f4d 0x1fc04080f9051a 0x2a841de8435098e 0x25045378513121e) (w 0x5c24182c7053a 0x143a032c22d0abe 0x1960118065036e 0x157c53783cb00b9))))) (q (q (q (q (w 0x143a036c0a11282 0x28461d806d01be 0x13c00b802300ca 0x12f417a83b280cb) (w 0x6e28f801a80db 0x46c3b580a100d9 0x340108575063e 0x46a00dc0170036)) (q (w 0x138c13040218222 0x1b603285750042 0x1b428880670291 0x8404a82610382) (w 0x158a010c0650aea 0x14341fd840702a6 0x19e65884730a46 0x3ab417c868f0701))) (q (q (w 0x6400b80670c36 0x1c6588473063e 0x1e032801b0042 0x46200dc1dd04f1) (w 0xd940b9402186a6 0x1fe4025876f101e 0x11602287a48097 0x131a032c0df0c35)) (q (w 0x6427083cb00ba 0x57407c878900ae 0x2841e5843480af 0x19e0a7822c80bb) (w 0x1bc22b855f00ba 0x3ca02ec007002e 0xadc39b406d8046 0x17430d4071904e)))) (q (q (q (w 0xcec083405d8046 0x148c287846d0abe 0x72a03cc023002e 0xac06f811f0142) (w 0x4e400b819d00de 0x1c02e814f02a2 0xb2c404405d80f2 0x186a03cc807101e)) (q (w 0x3c202ec02300ba 0x1a04ac20b040a 0x2c11640318062 0xc40fc8061029e) (w 0x2e2ba805d000e 0x2b1c1ed823f0351 0x148c0a583b300a6 0x3b2018c2130556))) (q (q (w 0x15c02540a38272 0x8840d280a10822 0x6413a80310146 0x53418f819d0ed6) (w 0x1740038139002e 0x3f2018c00b01c2 0xac00d811f0306 0x4e400b800b0062)) (q (w 0x45a005c05d000e 0x64170815d0ac2 0x1e9c14087688037 0xc63d280c90f22) (w 0x1c0058307005d 0x13ac5848ab8805f 0x53454c8ab30d2e 0x82051c52302a2))))))) (q (q (q (q (q (q (w 0x4e405182210036 0x57420281168037 0x8600c813905c2 0x12e0ae81090095) (w 0x27e2051c675106d 0xc7c01040a98412 0x5c003805d0016 0x534017801b0062)) (q (w 0x1c02e800b063e 0x5341914007802e 0x3ac124856a8017 0x2b200dc04102f6) (w 0x860bd8105021e 0xc8c0bd8d1b002d 0x1e003800b000e 0x2e03985231a41))) (q (q (w 0x132426f83fd0031 0x26c03e81b6805f 0x16a202ec017000e 0x94c1458cfb0636) (w 0x11fc0718d9b005e 0x32c42f7810308e6 0x191402e81b7004e 0x57c037802b0a76)) (q (w 0x15a013c017000e 0x8b403683150142 0x5c013814f0272 0x31434287908057) (w 0xac0c482750096 0x643b58a810016 0x4e400b80070c8a 0x13c013814f029a)))) (q (q (q (w 0x26c44387308017 0x1c00580230c36 0x2e0038481002e 0x159c487851f0035) (w 0xde200dc17b0ad6 0x5ec156801b09e6 0x2e00b80070016 0x6e1bc82450159)) (q (w 0x1e003800b0901 0x15da005c0511069 0x9e291894108fe 0x1892015c115000d) (w 0x64c02d847f0206 0x4842ff402f9282 0x8b401780df0496 0xafc32982610ed6))) (q (q (w 0x1c068800d0356 0x1a017c01708ae 0xbe015802f0c8e 0xbc183838b000d) (w 0x27409e8c8a805f 0x404180404b80c2 0x34455c405181fe 0x148c559822d0ae6)) (q (w 0x9cc0038017029e 0x194c1a3846d005e 0x15e00380170056 0x1fc07c805100e1) (w 0x5a4048817502ba 0x4e40a7822d01a2 0xbc1a3802103f2 0xac00b80570096))))) (q (q (q (q (w 0x3cac274404b800e 0x8840c98011001e 0x608e82a50002 0x40ba807f00c9) (w 0x4e4048811d0346 0xac0108347005e 0x600b80070096 0x4fc13382110311)) (q (w 0x1c025802b0002 0x60038647005e 0x2f94086824f04a1 0x193c00c803702aa) (w 0x4ec05f40078002 0x2dc003835d0aba 0x55407a810c800f 0xa6c0138079031a))) (q (q (w 0x193c12985b106a6 0x8ca007c0070002 0x305a00bc17b055a 0xaec23f80d7019e) (w 0xe8a013c0010a4a 0x634013820f0302 0x4327841b0b62 0x3c088801502f6)) (q (w 0x63c2db4007800e 0x28421a859b07c6 0x8b4007c0e9079a 0x1e0008423000e) (w 0xf9a013c0f504a1 0x552003c001000e 0x1e1308007096e 0x26840e78b2306c1)))) (q (q (q (w 0xb0c07483cd0142 0x17ba015c001045a 0xbe00081110c9e 0x27c128830d0039) (w 0x78c5f2810d12c6 0x640b38d9b024a 0x184000864f0056 0x760118371000e)) (q (w 0x12e63d823903d9 0x12a028c12d0159 0x59c6cd8125002e 0xdc403080010056) (w 0xf9c0038023003a 0x9c5f240178002 0x7cc117835309d2 0x1f5a00ec023002e))) (q (q (w 0x712013c2a30572 0x9c40ab401d803a 0x52414f80110172 0x5c00e822f0572) (w 0x9c405780b08057 0xa7c00880a5031a 0xac11782b90292 0x7400b8007004e)) (q (w 0x35406d80508023 0x62c04a82c3025e 0x5ec00881cf02ca 0x5c0038001003a) (w 0x10d2003c00107ce 0xf34050859b02b6 0x27d411e401181d2 0x1fc04085410f22)))))) (q (q (q (q (q (w 0x3a4c2ce859501fe 0x1dbc6fb8800802f 0x166a00ec80d101e 0x164c21a40279352) (w 0xfcc12580270bf2 0x4090813d1876 0x13400b801c804f 0x18421182231b36)) (q (w 0x17fa015c01906a6 0xac22b85b10496 0x44116864f004e 0x94c00080070846) (w 0x41118d9b0522 0x59c03080070846 0x88c6cd8011045a 0x108c03080070002))) (q (q (w 0xae08186aa804f 0x32c0898bd515b9 0xd4c08c801d002e 0x366c16f819b05b2) (w 0x5e00c80610056 0x33ec2648add0b85 0x6400b8cef1542 0x2414b847f0906)) (q (w 0x32c40fa8473005e 0x44403080070002 0x94c01383530232 0x762d383c6802f) (w 0x1c000864f0049 0xba012c02700c2 0x940158d9b02ce 0x1c0008027002e)))) (q (q (q (w 0x1346cd401780c2 0x1640de81e9045a 0x842ae8c7b0196 0x18421180170082) (w 0x274200bc0070002 0x5c130402580be 0x14442148024804f 0xae40a4855b0fae)) (q (w 0x9c0fb8137045e 0xf9c00b8001000e 0x3c03340078002 0xdc421180070002) (w 0x3e00381f9006e 0xc200ac0150ab9 0x7a46cd85cf05c2 0x4400e81690032))) (q (q (w 0x53c11680e90c9e 0x18409c8001029a 0x3c211800704e6 0x32c0de822c8023) (w 0x842ae8c7b028a 0x1c000800f0022 0x13a2007c00107ce 0xdd438740119a2a)) (q (w 0xdc40fe864f0f5e 0x4e4000814f02a2 0x5e011800f000e 0x6740e581c9023d) (w 0x7f409c814f02a2 0x3c00b80070002 0x641708044803b 0x67413a80cb0c9e))))) (q (q (q (q (w 0x3c00b80070272 0x1c9200bc01d0002 0x5fc00a87d90596 0x7f40a6814f02a2) (w 0x1c00b800f0002 0x53c0a88086802b 0x55c058810902f2 0x760ff813904ee)) (q (w 0xd8463d820d087d 0x624085802d0132 0x5400e800901d2 0x5ec00780070002) (w 0x31ea00ac01702fa 0x5140c4401d8042 0x8400e855d0196 0x3c0038017002a))) (q (q (w 0x4328800107ce 0x8ba000c0010c86 0x413f85bf06a6 0x3e12e80e6800f) (w 0x5ec0cb855d0476 0xe7400040158082 0x6040c38082802f 0x5a00ec82d1e8a)) (q (w 0x152430340218046 0x19cc0ac806900c6 0x9e12a8218804b 0x27e41578d3710dd) (w 0x20bc23186430ebe 0x179412b8de90366 0xae010800103c6 0x84015816b02ed)))) (q (q (q (w 0xae0118001018e 0x1fe400085e50aa5 0x8c0108643101a 0x2015c02b100e) (w 0x794399402d9b9e 0xc6328802a805f 0x13a025c6530055 0xe2c01540318062)) (q (w 0x3415f81b8809b 0x53c392404f8002 0x12c019800d009e 0xc4000804d0bca) (w 0x5342ae402b8056 0x3a00ac197002a 0xab41bc400f829a 0xac0bd825f0063))) (q (q (w 0x1574007823a8067 0xac020817b0066 0x19cc04b8068801f 0x4007825b0056) (w 0x5400740338c86 0x94274400f8056 0xac09a85eb001e 0x2ea00ac0010066)) (q (w 0xa3c02180a702c2 0xe6c06c8be90012 0x7bc21c83ef0a1a 0x157411d814d0482) (w 0x7fc1db804102f6 0x14dc01840098126 0x740bd80010012 0x71409a8399002a)))))))) (q (q (q (q (q (q (w 0x6ec5f440098056 0xa40454015829a 0x2b541d9828708fe 0x157463d800d02f6) (w 0x1ac189401d8476 0x96015800f00d2 0x5ec156802b011a 0x72012c0250056)) (q (w 0x3c00a83f31576 0x94004839908b6 0x3e010802b0aba 0x3c01f84670ad1) (w 0xac0bd839908b6 0x13a2004c009004a 0xac00080230076 0x1e9403b874c801f))) (q (q (w 0x8c0048550802b 0x64400a87a6803b 0x5042a480ad03a6 0x1e44007801d011a) (w 0x2401581ff02f6 0xd1a007c4810013 0x2418f40158012 0x8600483e6803b)) (q (w 0x1e443fc8127104d 0x87402340238eaa 0x2419180ad0562 0x1d5c18587fc804b) (w 0x1d34185878c8053 0xc611d80228057 0x2b643fe8055109d 0x1e72019c0010012)))) (q (q (q (w 0x4019878d0532 0xa4016802a8067 0xc400e81170066 0xa601080010476) (w 0x3712011c0230001 0x240008dcf063e 0x213c01e8054805b 0x4004802d0ffa)) (q (w 0x862016c0210052 0x1e343ce81d9011e 0x4004802d0063 0xb401540338042) (w 0x37ba011c0230066 0xcc411a800b0532 0xc8c0be80ad022e 0x8c0bd804103fe))) (q (q (w 0xd1c00080210052 0x3ec02a400b8012 0xa61c084e88047 0x1d543fc80231059) (w 0x1cac17240238f22 0xae4048761112e 0x1fe441680e51069 0x8d466c802d8eaa)) (q (w 0x8c00040338032 0xaa011c009068e 0x4010800f0066 0x241a3801d0032) (w 0x2d341da837a8057 0x1e443aa87f91056 0x6942d78a488067 0xdfc00282a90fae))))) (q (q (q (q (w 0x160048001019a 0xd1c00280491001 0xcc178800d0012 0x6413d85591e62) (w 0x46d4802b022e 0x2c1a380210aea 0x7427c8bd50012 0x7c1594005801e)) (q (w 0x1f9c12e814d06be 0xf6c21a80b50352 0x13ec15a86330526 0x1cc413d852317be) (w 0xeb44508575003a 0x2c00480050556 0x16015800f0042 0x1411d81970049))) (q (q (w 0x2e0f384e8800b 0xdfa00fc0210045 0x64014800100ea 0x7c11a8005003a) (w 0x8e0048347001e 0x20143ae80fb01dd 0x7c00080230bd2 0x7e00483470042)) (q (w 0x2e004800b0001 0x8d4010801f0061 0x241a38001001e 0x4010802c803f) (w 0x6c004834703fe 0x37ba011c01f0476 0x7fc000802101ba 0x8ec00d823502fa)))) (q (q (q (w 0x8c0048347003e 0x440728dee804b 0x940f3874d0f4e 0x5f400d822b0046) (w 0x1400f81ff0476 0x1600483470002 0x2008c2d11115 0x21b400dc00900aa)) (q (w 0x1eb4401802e803f 0x960ca80188047 0x2014c1090255 0x128c481402b86fe) (w 0x128c0138b2e805b 0x9e6e7817710ae 0x67a018c0a902e1 0x9c00080090052))) (q (q (w 0x30c41a40278002 0x6c44440299056 0x42400f81090186 0x3c010801d0032) (w 0x7bc3ef82ee8037 0x469287fd07fe 0x6401088051002 0x6c004831f1262)) (q (w 0x614003401f801e 0x3040d0840c800f 0x2a1410081cd017a 0x1401c80010166) (w 0x2f9c14480f68067 0x14004847d09ee 0xfcc13d83b2807b 0xd41e0803d148a)))))) (q (q (q (q (q (w 0x894019800701f2 0x10e43998c0b0072 0x336415e891f0606 0x20042ba80050002) (w 0x994154831f1262 0x340048037034a 0x3cc4044802e800f 0x1c404827b0ab2)) (q (w 0x36a42ba8037034a 0x200c3d680010042 0x2400d800f0ff2 0x36a4274801f001a) (w 0xc82003c0210002 0xdfc08480370062 0x46d481090052 0x1c18f801900f6))) (q (q (w 0x3c01080010012 0xa840108e7c800f 0x154c3c68001006e 0x1e44004800103ce) (w 0x3ab4005401b8f4a 0x3c003801a8017 0x7441444007802a 0x53400ac52f02de)) (q (w 0xc8c00081ad04ba 0x5200dc00718f6 0x53463d800104ba 0x13a200ac0070646) (w 0x1c000803b0036 0x6c00a81428037 0x1e00080070076 0x20b40ec801d0049)))) (q (q (q (w 0xdc15080010ff2 0x85c6bd40158042 0x13245638919054e 0x4246e7802d00a6) (w 0x1401b82a10002 0x3c004801d0032 0x401180070a46 0x1c00285610d4a)) (q (w 0x28c4174015802a 0x1fc06f82688037 0x3a0c08485411b9e 0xc418f8cd90032) (w 0xe0400d8021001e 0x1c0048001002a 0x3c52a87a4802b 0x1e3475685610e5a))) (q (q (w 0x1400080150f22 0x29fc00c4015800e 0x2144d080128037 0x5dc00682ab00fe) (w 0x15840008109004e 0x242918293000a 0x1c007801d0032 0x1ccc2f281e4801b)) (q (w 0x343d68803100e 0x1584000801d0036 0x6a006c007000a 0x5a009c0010056) (w 0x112006c015001a 0x1e44396827d001e 0x140008561001a 0x5412c400d800e))))) (q (q (w 0x140d385370002 0x6cc5d8400f800e 0x6400780130bca 0x2c00a8001003a) (w 0xa844f2400b801a 0xc00080370022 0x14003817b0646 0x2c0ff817d0212)) (q (w 0x15240a384e90042 0x2c00380050646 0xc0a381430002 0x2c0bd83230a92) (w 0xd1c00380050002 0x12 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h79 h95 h96 h97 h109 h111 h114 h117 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4041,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z997 82),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z302,Z4149,Z302,Z302⟩,Z1192,(R u109 Z2102 109),(R Z3198 u190 190)⟩,⟨Z524,(R Z1388 u95 95),(R u109 Z2309 109),Z3633⟩,⟨Z780,(R u63 Z1563 63),(R u34 (R u18 Z2561 18) 34),Z3958⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,(R Z1982 u167 167),Z2966⟩,⟨Z345,Z1235,(R u98 Z2163 98),(R u63 Z3235 63)⟩,⟨Z574,Z1430,(R u109 Z2357 109),Z3849⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),Z2670,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z184,(R Z4093 u117 117),Z184,Z184⟩,(R u82 Z1109 82),Z2026,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z404,Z1282,Z2211,(R u63 Z3272 63)⟩,⟨Z632,Z1479,(R u63 Z2388 63),(R Z3913 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,(R Z2726 u181 181),Z4000⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4119 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1156,Z2053,(R (R Z3094 u59 59) u188 188)⟩,⟨(R u65 Z450 65),(R u82 Z1332 82),Z2256,Z3445⟩,⟨Z717,Z1513,Z2479,Z3936⟩,⟨Z950,(R u98 Z1836 98),(R u63 Z2817 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1007 82),(R u98 Z1936 98),Z2919⟩,⟨⟨Z310,Z4156,Z310,Z310⟩,Z1200,Z2117,Z3220⟩,⟨Z531,Z1399,(R (R u109 Z2324 109) u111 111),Z3670⟩,⟨Z784,(R u63 Z1571 63),Z2607,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4068 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z1988,Z2992⟩,⟨Z353,Z1248,Z2175,(R u63 Z3240 63)⟩,⟨Z596,(R Z1446 u96 96),(R u109 Z2362 109),Z3895⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1715 34),Z2680,Z3981⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4101,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1119 82),Z2034,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2223,Z3318⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),(R u63 Z2401 63),Z3917⟩,⟨(R u82 Z902 82),Z1789,Z2793,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1176 u95 95),Z2057,(R u123 Z3101 123)⟩,⟨Z488,Z1349,Z2261,Z3493⟩,⟨Z721,Z1533,(R (R Z2485 u111 111) u128 128),(R Z3940 u79 79)⟩,⟨Z962,(R u98 Z1840 98),(R u63 Z2824 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4050 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u185 185)⟩,⟨⟨Z318,(R Z4160 u117 117),Z318,Z318⟩,Z1212,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z546,Z1404,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3755⟩,⟨Z789,Z1617,(R (R Z2620 u59 59) u179 179),(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4075 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R Z2006 u111 111),Z3003⟩,⟨Z383,Z1262,(R (R Z2193 u59 59) u171 171),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z614,Z1454,Z2367,Z3900⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1739 98),Z2693,Z3986⟩⟩,⟨⟨⟨Z194,(R Z4109 u117 117),Z194,Z194⟩,Z1129,Z2042,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),Z2230,Z3325⟩,⟨(R u109 Z664 109),(R (R Z1499 u95 95) u125 125),(R Z2456 u176 176),Z3923⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),(R (R Z2800 u114 114) u117 117),Z4011⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4137,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1180 u95 95) u119 119),Z2063,(R Z3123 u128 128)⟩,⟨Z498,(R (R Z1367 u59 59) u155 155),Z2267,Z3521⟩,⟨(R Z746 u143 143),Z1545,Z2511,Z3945⟩,⟨Z967,(R Z1874 u45 45),Z2869,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4059,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,(R u98 Z1950 98),Z2948⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,Z1224,(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨(R Z560 u79 79),Z1423,Z2343,Z3799⟩,⟨Z793,(R Z1629 u160 160),(R u123 Z2640 123),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,(R u18 Z1087 18),Z2011,(R Z3013 u114 114)⟩,⟨Z400,Z1273,(R u123 Z2199 123),(R u63 Z3268 63)⟩,⟨Z618,(R Z1470 u157 157),Z2371,Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,Z2713,Z3994⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1151 u151 151),Z2046,Z3085⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),Z2252,Z3353⟩,⟨Z680,Z1503,(R Z2461 u176 176),Z3929⟩,⟨Z935,(R u98 Z1826 98),(R u63 Z2808 63),Z4016⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4141,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1187,(R u109 Z2091 109),(R u63 Z3135 63)⟩,⟨Z512,(R u123 Z1377 123),Z2272,Z3559⟩,⟨(R Z750 u143 143),(R Z1552 u96 96),(R (R (R Z2539 u97 97) u114 114) u117 117),Z3952⟩,⟨(R u18 Z973 18),(R u109 Z1893 109),Z2904,(R Z4035 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4042,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z998 82),(R u34 Z1916 34),(R Z2911 u128 128)⟩,⟨⟨Z305,(R Z4153 u117 117),Z305,Z305⟩,Z1196,(R u109 Z2103 109),(R Z3199 u190 190)⟩,⟨Z525,Z1394,(R u109 Z2311 109),Z3639⟩,⟨Z781,(R u63 Z1566 63),Z2594,Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1046,(R Z1983 u167 167),Z2971⟩,⟨(R Z347 u79 79),Z1236,Z2166,(R u63 Z3236 63)⟩,⟨Z592,Z1436,(R u109 Z2358 109),Z3854⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),Z2673,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,(R u82 Z1113 82),Z2028,(R u127 (R u123 Z3049 123) 127)⟩,⟨Z405,Z1285,(R u123 Z2212 123),(R u63 Z3273 63)⟩,⟨(R Z643 u45 45),Z1481,(R u63 Z2390 63),Z3914⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,Z2753,Z4003⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4120,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1158,Z2054,(R (R Z3096 u59 59) u188 188)⟩,⟨(R u65 Z452 65),(R u82 Z1334 82),Z2257,Z3488⟩,⟨Z718,Z1514,(R (R Z2482 u111 111) u128 128),Z3937⟩,⟨Z951,(R u98 Z1837 98),(R u63 Z2820 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1008 82),(R u98 Z1937 98),Z2922⟩,⟨⟨Z314,Z4157,Z314,Z314⟩,Z1202,(R u34 Z2122 34),Z3221⟩,⟨Z534,Z1400,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3690⟩,⟨Z785,(R u63 Z1572 63),(R (R Z2615 u59 59) u179 179),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4070 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1071 u117 117),Z1991,Z2997⟩,⟨(R Z377 u136 136),Z1251,Z2179,(R u63 Z3244 63)⟩,⟨Z597,Z1447,(R u109 Z2363 109),Z3896⟩,⟨(R Z825 u79 79),(R u34 (R Z1729 u2 2) 34),Z2690,Z3982⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4103,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1120 82),Z2039,(R u127 (R u123 Z3056 123) 127)⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2224,Z3319⟩,⟨(R u109 Z653 109),(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3918⟩,⟨(R u82 Z903 82),Z1790,Z2794,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4133,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1177 u95 95) u119 119),Z2058,(R u123 Z3105 123)⟩,⟨Z489,(R (R Z1363 u59 59) u155 155),Z2262,Z3495⟩,⟨Z722,Z1534,(R (R Z2486 u111 111) u128 128),Z3942⟩,⟨Z964,(R u98 Z1841 98),(R u63 Z2826 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4053,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1021,(R u98 Z1944 98),(R (R Z2938 u59 59) u185 185)⟩,⟨⟨Z320,(R Z4161 u117 117),Z320,Z320⟩,Z1214,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z547,Z1407,Z2329,Z3756⟩,⟨Z790,Z1619,(R u123 Z2628 123),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z3004⟩,⟨Z384,Z1267,(R (R Z2195 u59 59) u171 171),(R u63 Z3265 63)⟩,⟨Z615,Z1457,Z2368,Z3901⟩,⟨Z830,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2695 u114 114),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4110,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1130,Z2043,(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),Z2233,Z3327⟩,⟨(R Z665 u79 79),Z1500,(R Z2458 u176 176),Z3924⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1799,(R (R Z2801 u114 114) u117 117),Z4012⟩⟩,⟨⟨⟨Z275,Z4138,Z275,Z275⟩,(R (R Z1181 u95 95) u119 119),Z2064,(R u63 Z3125 63)⟩,⟨(R Z506 u66 66),Z1369,Z2268,Z3546⟩,⟨(R Z747 u143 143),Z1546,Z2513,(R Z3946 u96 96)⟩,⟨Z969,(R u109 Z1880 109),Z2897,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4060 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,Z1958,(R u123 Z2954 123)⟩,⟨⟨Z333,Z4165,Z333,Z333⟩,Z1227,(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨(R Z561 u79 79),Z1424,Z2344,Z3816⟩,⟨Z794,(R Z1630 u160 160),(R Z2643 u119 119),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z173,Z4085,Z173,Z173⟩,(R u82 Z1103 82),Z2019,(R Z3015 u114 114)⟩,⟨Z401,Z1274,(R u123 Z2204 123),(R u63 Z3269 63)⟩,⟨Z619,(R Z1471 u157 157),Z2374,Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,(R Z2721 u181 181),Z3995⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4115,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1153 u151 151),Z2047,Z3086⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),Z2253,Z3357⟩,⟨Z700,Z1504,Z2472,Z3931⟩,⟨Z938,(R u98 Z1827 98),(R u63 Z2811 63),Z4017⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4143 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1188,Z2094,(R u63 Z3137 63)⟩,⟨Z518,(R u123 Z1382 123),Z2273,Z3560⟩,⟨Z777,(R u63 Z1557 63),(R u34 (R u18 Z2551 18) 34),Z3955⟩,⟨(R u18 Z974 18),(R (R Z1901 u97 97) u117 117),(R (R Z2906 u119 119) u128 128),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4044,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u34 Z1922 34),Z2912⟩,⟨⟨Z308,Z4154,Z308,Z308⟩,Z1197,(R u109 Z2109 109),(R Z3200 u190 190)⟩,⟨Z529,Z1395,(R u109 Z2320 109),Z3641⟩,⟨Z782,(R u63 Z1568 63),Z2600,Z3960⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4065 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1051,(R Z1984 u167 167),Z2990⟩,⟨(R Z348 u79 79),Z1239,Z2170,(R u63 Z3238 63)⟩,⟨Z593,Z1440,(R u109 Z2359 109),Z3866⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),Z2678,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z186,Z4097,Z186,Z186⟩,(R u82 Z1114 82),Z2029,(R u127 (R u123 Z3050 123) 127)⟩,⟨Z406,Z1288,(R u123 Z2216 123),(R u63 Z3274 63)⟩,⟨Z650,Z1490,(R u63 Z2392 63),Z3915⟩,⟨(R u18 (R Z900 u2 2) 18),Z1781,Z2755,Z4005⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4121,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1161,Z2055,(R u123 Z3099 123)⟩,⟨Z455,Z1337,Z2258,Z3489⟩,⟨Z719,Z1516,(R Z2483 u111 111),Z3938⟩,⟨Z960,(R u98 Z1838 98),(R u63 Z2821 63),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z2933 u59 59) u185 185)⟩,⟨⟨Z315,(R Z4158 u117 117),Z315,Z315⟩,Z1205,(R u34 Z2125 34),Z3222⟩,⟨Z541,Z1401,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3703⟩,⟨Z786,(R u63 Z1573 63),(R (R Z2616 u59 59) u179 179),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4073 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1072 u117 117),Z1997,Z2998⟩,⟨(R Z378 u136 136),Z1256,Z2183,(R u63 Z3245 63)⟩,⟨Z612,Z1452,(R u109 Z2364 109),(R Z3897 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1735 98),Z2691,Z3983⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4105,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1121 82),Z2040,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),Z2228,Z3321⟩,⟨(R u109 Z654 109),(R (R Z1497 u95 95) u125 125),(R Z2404 u45 45),(R Z3919 u79 79)⟩,⟨(R u82 Z906 82),Z1791,Z2795,Z4009⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4135,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1178 u119 119),Z2059,(R u123 Z3106 123)⟩,⟨Z495,(R (R Z1364 u59 59) u155 155),Z2265,Z3496⟩,⟨Z737,Z1535,(R Z2487 u128 128),Z3943⟩,⟨Z965,Z1850,Z2859,(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4054,Z88,Z88⟩,Z1023,(R u98 Z1948 98),(R u123 Z2941 123)⟩,⟨⟨Z329,Z4162,Z329,Z329⟩,Z1215,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z548,Z1412,Z2341,Z3765⟩,⟨Z791,(R Z1627 u160 160),(R u123 Z2629 123),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z139,(R Z4077 u96 96),Z139,Z139⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z3007⟩,⟨Z387,Z1268,(R (R Z2196 u59 59) u171 171),(R u63 Z3266 63)⟩,⟨Z616,Z1464,Z2369,Z3902⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R Z2697 u114 114),Z3989⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1135,Z2044,(R u123 Z3068 123)⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),Z2242,Z3328⟩,⟨Z671,Z1501,(R Z2459 u176 176),(R Z3925 u96 96)⟩,⟨Z917,(R u34 Z1802 34),(R (R Z2802 u114 114) u117 117),Z4013⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,Z1182,Z2080,(R u63 Z3126 63)⟩,⟨(R Z509 u66 66),(R u123 Z1371 123),Z2269,Z3553⟩,⟨(R Z748 u143 143),(R Z1547 u96 96),(R (R (R Z2537 u97 97) u114 114) u117 117),Z3949⟩,⟨Z970,Z1882,Z2898,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4061,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1037,Z1968,(R Z2963 u125 125)⟩,⟨⟨Z336,Z4166,Z336,Z336⟩,(R Z1229 u96 96),(R u98 Z2160 98),(R u63 Z3232 63)⟩,⟨(R Z563 u79 79),Z1428,Z2345,Z3823⟩,⟨Z796,(R Z1631 u160 160),Z2647,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z175,Z4087,Z175,Z175⟩,(R u82 Z1107 82),Z2020,(R Z3016 u114 114)⟩,⟨Z402,Z1277,(R u123 Z2206 123),(R u63 Z3270 63)⟩,⟨Z621,(R Z1473 u157 157),Z2375,Z3909⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,(R Z2722 u181 181),Z3996⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1154 u151 151),Z2051,(R (R Z3092 u59 59) u188 188)⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),Z2254,Z3375⟩,⟨Z715,Z1510,Z2474,Z3934⟩,⟨Z948,(R u98 Z1828 98),(R u63 Z2814 63),Z4018⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4145,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1190,(R u109 Z2096 109),(R u63 Z3139 63)⟩,⟨Z519,(R u123 Z1383 123),Z2274,Z3613⟩,⟨Z778,(R u63 Z1560 63),(R u34 (R u18 Z2557 18) 34),(R Z3956 u117 117)⟩,⟨(R u18 Z981 18),Z1905,(R (R Z2907 u119 119) u128 128),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4045 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z2917⟩,⟨⟨Z309,Z4155,Z309,Z309⟩,Z1199,(R Z2114 u97 97),(R Z3201 u190 190)⟩,⟨Z530,Z1398,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3651⟩,⟨Z783,(R u63 Z1569 63),Z2606,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4067 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,Z1985,Z2991⟩,⟨(R Z352 u79 79),Z1247,Z2172,(R u63 Z3239 63)⟩,⟨Z594,(R Z1442 u96 96),(R u109 Z2361 109),Z3868⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),Z2679,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,(R u82 Z1115 82),Z2031,(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),(R Z2218 u111 111),Z3317⟩,⟨(R u109 Z651 109),(R Z1494 u95 95),(R u63 Z2399 63),Z3916⟩,⟨(R u82 Z901 82),Z1782,Z2779,Z4006⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1167,Z2056,(R u123 Z3100 123)⟩,⟨Z486,Z1341,Z2259,Z3491⟩,⟨Z720,Z1532,(R (R Z2484 u111 111) u128 128),Z3939⟩,⟨Z961,(R u98 Z1839 98),(R u63 Z2823 63),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4049,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u185 185)⟩,⟨⟨Z317,(R Z4159 u117 117),Z317,Z317⟩,Z1211,(R u98 Z2145 98),Z3223⟩,⟨Z542,Z1403,(R (R u109 Z2327 109) u125 125),Z3704⟩,⟨Z787,Z1607,(R (R Z2619 u59 59) u179 179),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4074 u96 96) u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1074 u117 117),(R (R Z2005 u111 111) u119 119),Z3001⟩,⟨Z380,Z1260,(R (R Z2191 u59 59) u171 171),(R u63 Z3246 63)⟩,⟨Z613,Z1453,(R u109 Z2365 109),Z3899⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1736 98),Z2692,Z3984⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4108,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1126,Z2041,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),Z2229,Z3324⟩,⟨(R u109 Z663 109),(R Z1498 u125 125),Z2435,Z3922⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),Z2799,Z4010⟩⟩,⟨⟨⟨Z244,(R Z4136 u117 117),Z244,Z244⟩,(R (R Z1179 u95 95) u119 119),Z2060,Z3111⟩,⟨Z497,(R (R Z1366 u59 59) u155 155),Z2266,Z3500⟩,⟨(R Z745 u143 143),Z1536,Z2499,Z3944⟩,⟨Z966,Z1852,Z2866,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,(R u98 Z1949 98),(R u123 Z2942 123)⟩,⟨⟨Z330,Z4163,Z330,Z330⟩,Z1218,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z559 u79 79),Z1413,Z2342,Z3794⟩,⟨Z792,(R Z1628 u160 160),Z2630,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4078 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),Z3010⟩,⟨Z392,Z1271,Z2198,(R u63 Z3267 63)⟩,⟨Z617,(R Z1469 u157 157),Z2370,(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R Z2699 u114 114),Z3991⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1139,Z2045,Z3071⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),Z2250,Z3352⟩,⟨Z679,Z1502,(R Z2460 u176 176),Z3928⟩,⟨Z922,(R u34 Z1814 34),(R (R Z2804 u114 114) u117 117),Z4014⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,Z1184,(R Z2086 u45 45),(R u63 Z3128 63)⟩,⟨(R Z510 u66 66),(R u123 Z1376 123),Z2270,Z3555⟩,⟨(R Z749 u143 143),(R Z1548 u96 96),(R (R Z2538 u97 97) u114 114),Z3950⟩,⟨(R u18 Z972 18),(R u109 Z1887 109),Z2901,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R Z1979 u167 167),Z2965⟩,⟨⟨Z342,Z4167,Z342,Z342⟩,(R Z1234 u96 96),(R u98 Z2161 98),(R u63 Z3234 63)⟩,⟨(R Z564 u79 79),Z1429,(R u109 Z2356 109),Z3848⟩,⟨Z797,(R Z1632 u160 160),Z2652,(R (R Z3976 u79 79) u117 117)⟩⟩,⟨⟨⟨Z176,Z4091,Z176,Z176⟩,(R u82 Z1108 82),Z2021,(R Z3017 u114 114)⟩,⟨Z403,Z1280,(R u123 Z2210 123),(R u63 Z3271 63)⟩,⟨Z630,Z1478,Z2381,Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,(R Z2724 u181 181),Z3999⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1155 u151 151),Z2052,(R (R Z3093 u59 59) u188 188)⟩,⟨(R u65 Z449 65),(R u82 Z1331 82),Z2255,Z3422⟩,⟨Z716,Z1512,Z2476,(R Z3935 u117 117)⟩,⟨Z949,(R u98 Z1829 98),(R u63 Z2815 63),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,Z1191,(R u109 Z2097 109),Z3177⟩,⟨Z522,(R u123 Z1387 123),(R u109 Z2307 109),Z3632⟩,⟨Z779,(R u63 Z1562 63),(R u34 (R u18 Z2560 18) 34),Z3957⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
