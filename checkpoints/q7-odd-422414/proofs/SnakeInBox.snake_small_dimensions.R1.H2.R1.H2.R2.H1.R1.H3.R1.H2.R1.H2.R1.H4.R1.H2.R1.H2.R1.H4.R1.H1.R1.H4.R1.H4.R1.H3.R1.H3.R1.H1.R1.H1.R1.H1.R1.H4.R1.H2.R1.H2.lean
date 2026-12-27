import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577352 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 133057014022256) (lf 548871) (lf 548871)) (lf 62126769446959) (lf 102158438002440724053245970) (lf 4722929499901061333052)) (node (lf 113809185431687) (lf 531454995955236886) (lf 51133398294557) (lf 83572547584016)) (node (lf 6107127827) (lf 35738221977629) (lf 59930564976683) (lf 13825064995)) (node (lf 127005875298439) (lf 8486430125394151096454) (lf 133605898215603) (lf 126456722931776))) (node (node (lf 10134560903) (lf 132503030800529) (lf 14564368533) (lf 1007735)) (node (lf 5570256915) (lf 35737953443865) (lf 778319) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 68727060930605) (lf 16912769148)) (node (lf 15637881001) (lf 58829979639883) (lf 139104933028053) (lf 15704342595))) (node (node (lf 5033517067) (lf 102816619585683) (lf 118761685926038) (lf 3350935)) (node (lf 3691192343) (lf 136902151184553) (lf 893029) (lf 128653061865496)) (node (lf 1581209) (lf 12953526449) (lf 1974503) (lf 102266795671606)) (node (lf 8633913991695816810658) (lf 15906480269) (lf 7986798647) (lf 133054732320846))) (node (node (lf 918820095555379338) (lf 16443154611) (lf 14564368537) (lf 3277139)) (node (lf 963870386017198214) (lf 103916399648923) (lf 1044962122311188646) (lf 128653330300956)) (node (lf 1482925) (lf 1745091) (lf 16175177937) (lf 13087752250)) (node (lf 1433647) (lf 16174948559) (lf 136905573990584) (lf 16643981402)))) (node (node (node (node (lf 1204359) (lf 138554706460786) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 133605092909203) (lf 139104664527069)) (node (lf 927837190414786698) (lf 100617327796375) (lf 14832803997) (lf 100065222246416)) (node (lf 102814874558603) (lf 68723839311901) (lf 549497984988561450) (lf 737315)) (node (lf 1384489) (lf 14027399367) (lf 1099011914909499570) (lf 136352327729216))) (node (node (lf 11208417415) (lf 8855301943827497320592) (lf 1761367) (lf 8658067577)) (node (lf 10403111059) (lf 101717107974297) (lf 1777873) (lf 10939990040)) (node (lf 6308446230) (lf 7084401006900703232156) (lf 132507057873069) (lf 11677491246)) (node (lf 32438747504683) (lf 927853687049044106) (lf 1135043461982863540) (lf 16241279043))) (node (node (lf 13624254603) (lf 6863008549520194945170) (lf 1777753) (lf 3260709)) (node (lf 3691175943) (lf 9150418326558640242840) (lf 531481937547378758) (lf 138548666662936)) (node (lf 352291) (lf 614467) (lf 1925327) (lf 113261912113206)) (node (lf 1417261) (lf 423382350740144142) (lf 66528440393785) (lf 14362124374))) (node (node (lf 43431850270727) (lf 9002857885867424759956) (lf 16711884953) (lf 3195235)) (node (lf 48932092846089) (lf 103366643826858) (lf 108807751488355205353373736) (lf 138548935098396)) (node (lf 56628003282983) (lf 116561924391106) (lf 16174948529) (lf 12483076154)) (node (lf 26391433494542) (lf 132505178579089) (lf 8389615731) (lf 16241279077)))) (node (node (node (lf 1335435) (lf 132503030849705) (lf 1089988771729391762) (lf 139104597410012)) (node (lf 360314359609671688) (lf 828762948696850582) (lf 139103053717661) (lf 13087408144)) (node (lf 1286173) (lf 139101174472891) (lf 130307900334251) (lf 15704342563)) (node (lf 3825606697) (lf 14564335817) (lf 66528306159669) (lf 14362001475))) (node (node (lf 84122371432583) (lf 32439284424723) (lf 4353854988144777773078) (lf 8658034753)) (node (lf 14161240211) (lf 136902151184567) (lf 106994141352965631956762658) (lf 105563317338136)) (node (lf 10537345169) (lf 35738222010417) (lf 139104396091565) (lf 11677679662)) (node (lf 96218878664843) (lf 14027432139) (lf 8121147507) (lf 16912449603))) (node (node (lf 11476885643) (lf 8929061901273685835922) (lf 119311441764505) (lf 3211559)) (node (lf 100615582834823) (lf 67624059232299) (lf 15638257891) (lf 100066027552796)) (node (lf 1400995) (lf 1663171) (lf 1695919) (lf 126456051843126)) (node (lf 11879686315) (lf 14027448519) (lf 4464643554372395663416) (lf 133055269191766))) (node (node (lf 3154239499) (lf 65424767508519) (lf 51133398278171) (lf 3260781)) (node (lf 14563877013) (lf 102816283967642) (lf 136905372803273) (lf 12215148598)) (node (lf 56628003266567) (lf 118211393167559) (lf 67627817787443) (lf 133053390143546)) (node (lf 11879702695) (lf 16174948497) (lf 8255332459) (lf 131956831289446)))) (node (node (node (lf 873787397950750854) (lf 132504104607917) (lf 14832804051) (lf 1139544861982818492)) (node (lf 1812127763) (lf 35737953558553) (lf 6376087631) (lf 126453501706256)) (node (lf 14832345243) (lf 139100906021037) (lf 1941613) (lf 16241279011)) (node (lf 15637749927) (lf 15638012041) (lf 136905641320661) (lf 827459))) (node (node (lf 1138699) (lf 102816619602099) (lf 119311441748119) (lf 3260675)) (node (lf 954862087519248530) (lf 106115288703129) (lf 1089997568896155810) (lf 117657945423896)) (node (lf 1286289) (lf 70373106745392) (lf 1080994218401956012) (lf 131953073193006)) (node (lf 102816082649227) (lf 14832771277) (lf 7986896999) (lf 13825253454))) (node (node (lf 15944059559947) (lf 4094107701) (lf 136903762043081) (lf 3309875)) (node (lf 118209782145159) (lf 549472143847866394) (lf 15638257831) (lf 113260167282716)) (node (lf 1384611) (lf 630851) (lf 62129722695729) (lf 136351656640566)) (node (lf 15906250925) (lf 14027448525) (lf 136905641107641) (lf 15435874394))) (node (node (lf 5301985295) (lf 65424633258007) (lf 4501428942933745877018) (lf 3252619)) (node (lf 1946378251) (lf 35738222026781) (lf 1080992019110232232) (lf 548899)) (node (lf 100616656707719) (lf 118211393151111) (lf 4501537041969656250418) (lf 13087801408)) (node (lf 1450033) (lf 63228026200147) (lf 8255266875) (lf 131957099724906))))) (node (node (node (node (node (lf 548875) (lf 136355548954736) (lf 548875) (lf 548875)) (lf 62125695688721) (lf 102158438020455122562727954) (lf 4722929499901061201980)) (node (lf 113811198697611) (lf 101717107957927) (lf 51133398229021) (lf 85771570872336)) (node (lf 6107127819) (lf 68723839311925) (lf 549498535348551754) (lf 13825761358)) (node (lf 6715398561535624495238) (lf 8486466154191170060422) (lf 134156727894226) (lf 128655746220096))) (node (node (lf 13355786375) (lf 132504104607889) (lf 16443482325) (lf 1007711)) (node (lf 10134659219) (lf 66524816023593) (lf 14832836817) (lf 138548129792016)) (node (lf 6375563287) (lf 139101174472861) (lf 110016824881924623227781164) (lf 100067235512366)) (node (lf 15637749897) (lf 50033081278475) (lf 139104933028021) (lf 15705071722))) (node (node (lf 9597722763) (lf 133603213631667) (lf 972895731106496662) (lf 3277079)) (node (lf 5838675991) (lf 136902151184537) (lf 958565) (lf 131951596797976)) (node (lf 1581201) (lf 106115490054320) (lf 1974479) (lf 105565330604086)) (node (lf 8633859947400709554314) (lf 8707854109071898132620) (lf 7986667575) (lf 136353267253326))) (node (node (lf 918828891648401546) (lf 12685090997) (lf 136903762026649) (lf 3342675)) (node (lf 1253401) (lf 103916399583387) (lf 1908841) (lf 131951865233436)) (node (lf 98967590600866) (lf 1679561) (lf 16175177905) (lf 113262180548666)) (node (lf 26941189316623) (lf 14027448465) (lf 1121530463204868280) (lf 16912449626)))) (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 106114751783085) (lf 1089988771796639938) (lf 139104664527037)) (node (lf 927837190414786694) (lf 828762948696850582) (lf 16980353229) (lf 102264245534736)) (node (lf 85772310036618) (lf 106115557187765) (lf 15906726115) (lf 1335386)) (node (lf 3288670247) (lf 14564270279) (lf 133605831098546) (lf 138551351017536))) (node (node (lf 13355901063) (lf 8855301943827497287824) (lf 65426781003799) (lf 8658067569)) (node (lf 12013723795) (lf 136901614297269) (lf 14765719760) (lf 95667712540696)) (node (lf 6308446222) (lf 9298010295745849426076) (lf 139104127639757) (lf 13087653934)) (node (lf 32438747488267) (lf 1053954476615417994) (lf 1117027414004367540) (lf 16241942642))) (node (node (lf 10403045515) (lf 8929061901273753084066) (lf 66526426882073) (lf 3309861)) (node (lf 5838921751) (lf 9150449853405299277976) (lf 531481937547378726) (lf 10469269532)) (node (lf 417827) (lf 680003) (lf 1925295) (lf 117659958689846)) (node (lf 4094009387) (lf 423382350740111374) (lf 4722911483303528562776) (lf 126458199326806))) (node (node (lf 3154255887) (lf 1499191) (lf 136903761928345) (lf 3260771)) (node (lf 12416393367) (lf 103366643826842) (lf 136905372803303) (lf 11677319203)) (node (lf 56628540153895) (lf 1630279) (lf 132507057856721) (lf 126456320278586)) (node (lf 25841342136334) (lf 16174948553) (lf 8389615723) (lf 16643981413)))) (node (node (node (lf 1597579) (lf 106114751783057) (lf 5973385299) (lf 139104597409980)) (node (lf 14026940559) (lf 101167352037526) (lf 139103053652125) (lf 113259361976336)) (node (lf 33537051025421) (lf 103916399665309) (lf 15772442827) (lf 15704809578)) (node (lf 11879653543) (lf 15638077641) (lf 68727597867093) (lf 14362894422))) (node (node (lf 900803498022609030) (lf 63225878470707) (lf 4353854988144777674774) (lf 8657969217)) (node (lf 14161436819) (lf 101717107875993) (lf 106994141370980030466244642) (lf 10201096216)) (node (lf 12953297049) (lf 35738154893360) (lf 132507057627309) (lf 11677769774)) (node (lf 102815948431499) (lf 14832738507) (lf 8121147495) (lf 16913031292))) (node (node (lf 13624369291) (lf 3825639475) (lf 14564384969) (lf 3326247)) (node (lf 118207768879239) (lf 67624059232283) (lf 128108608643271) (lf 102265050841116)) (node (lf 1466531) (lf 1728707) (lf 1080992568866095278) (lf 128655075131446)) (node (lf 12684992683) (lf 936862535504150670) (lf 4722911483302723125304) (lf 136353804124246))) (node (node (lf 5301723147) (lf 65424767508503) (lf 67626072694811) (lf 3342701)) (node (lf 7969822186296669536392) (lf 1548349) (lf 136905372803241) (lf 12482723875)) (node (lf 88859811084653856798556166) (lf 127008023060679) (lf 4501537042520553046098) (lf 136351925076026)) (node (lf 11745452199) (lf 8855378520966094717072) (lf 8255332443) (lf 133056342933606)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 16443416787) (lf 1056891)) (node (lf 3422740499) (lf 66524816023607) (lf 778331) (lf 128652524994576)) (node (lf 121508719730843) (lf 139100906021021) (lf 68727060930667) (lf 16241680498)) (node (lf 12416589993) (lf 8560262142083443769480) (lf 136905641320629) (lf 1597541))) (node (node (lf 1812062219) (lf 100617462112403) (lf 119311441649815) (lf 3285391)) (node (lf 1237015) (lf 136902151184565) (lf 1089999767919411362) (lf 10201284632)) (node (lf 1581213) (lf 70373106712624) (lf 1135037413930401964) (lf 133052584837166)) (node (lf 129205167055019) (lf 15906513101) (lf 7986896983) (lf 126457662455886))) (node (node (lf 24740957921293) (lf 12416622771) (lf 119311441666201) (lf 3350935)) (node (lf 819738705199775878) (lf 549472143847800858) (lf 128108608413863) (lf 117658213859356)) (node (lf 1417379) (lf 11953940565911115726914) (lf 70926084186161) (lf 138550679928886)) (node (lf 15906349229) (lf 114912858316945) (lf 136904835801273) (lf 15704342618))) (node (node (lf 96216999387275) (lf 531455546046693414) (lf 4501428942933745811482) (lf 3342711)) (node (lf 3959660571) (lf 68723839311931) (lf 1117020816129196200) (lf 1597475)) (node (lf 127005875314855) (lf 127008023044231) (lf 134706483716307) (lf 113262583201856)) (node (lf 35737416622125) (lf 63228026216531) (lf 8255135803) (lf 133056611369066))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554572243056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 133605092925651) (lf 4722929499900524331068)) (node (lf 783705509597364358) (lf 101717107957911) (lf 68725718605853) (lf 10939924496)) (node (lf 6107389979) (lf 35738221912093) (lf 549498535348551722) (lf 14362001443)) (node (lf 8486285992611741450374) (lf 1646665) (lf 134156727894194) (lf 131954281152576))) (node (node (lf 10134610055) (lf 8855301943827497320616) (lf 14832803989) (lf 974943)) (node (lf 10403094675) (lf 66524816023577) (lf 1810649) (lf 85772107743256)) (node (lf 1745010702) (lf 139100905971869) (lf 139104396091627) (lf 102266258800686)) (node (lf 8560118009301034123400) (lf 113813212455051) (lf 136905641074869) (lf 16107044931))) (node (node (lf 10403029131) (lf 133602945163411) (lf 118761685827734) (lf 3178789)) (node (lf 47832447000599) (lf 136901614182553) (lf 1892455) (lf 133051108442136)) (node (lf 105563586494608) (lf 1597507) (lf 1974447) (lf 12214362166)) (node (lf 8633913990596238000266) (lf 1695823) (lf 113038991888536552793096246) (lf 138552290541646))) (node (node (lf 918828892453707914) (lf 16443187381) (lf 16711885001) (lf 3318163)) (node (lf 31337759301641) (lf 102816351084699) (lf 66528037642343) (lf 133051376877596)) (node (lf 1368103) (lf 1745097) (lf 16175145169) (lf 117660227125306)) (node (lf 26391433527334) (lf 16174948557) (lf 136904768684216) (lf 15435874405)))) (node (node (node (lf 1597575) (lf 132503030849709) (lf 963886882651390098) (lf 139104664395965)) (node (lf 1187857) (lf 101167352135846) (lf 14832738461) (lf 105562780467216)) (node (lf 102265051635858) (lf 106115557187757) (lf 15906726091) (lf 15435874339)) (node (lf 3825541159) (lf 15638012103) (lf 2007157) (lf 13825065027))) (node (node (lf 13356032135) (lf 1466419) (lf 65426780905495) (lf 8658067521)) (node (lf 14161207443) (lf 106115288719529) (lf 1859683) (lf 100065759117336)) (node (lf 6308413454) (lf 9298023808193998979228) (lf 139104127639725) (lf 113261375242286)) (node (lf 58827831894059) (lf 7315497035) (lf 1135041812513849524) (lf 16643981379))) (node (node (lf 11476787339) (lf 8929043885775664726162) (lf 14564384981) (lf 3326245)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 531481937547149350) (lf 10940022812)) (node (lf 811043) (lf 811075) (lf 1892559) (lf 12214550582)) (node (lf 7315234859) (lf 423381800648753166) (lf 4722911483303528562744) (lf 128657222615126))) (node (node (lf 5301739535) (lf 31339772796967) (lf 9150562459341049888920) (lf 3228009)) (node (lf 14563877015) (lf 103366643761306) (lf 136904835915977) (lf 11678277678)) (node (lf 30239724199943) (lf 56630687948871) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 97318524510375) (lf 14027399313) (lf 8389615707) (lf 16912449637)))) (node (node (node (lf 1335443) (lf 132504104607919) (lf 6241820755) (lf 139104597278908)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 1135028616360984732) (lf 117657408552976)) (node (lf 51129237069837) (lf 139100906021045) (lf 15772442795) (lf 16107044899)) (node (lf 12416524455) (lf 15638143177) (lf 68727597867061) (lf 737347))) (node (node (lf 900812294115631238) (lf 92487031301390908245950482) (lf 4353854987594686316566) (lf 3162371)) (node (lf 954848893111279762) (lf 136901614297257) (lf 133606435250403) (lf 13087473688)) (node (lf 1286297) (lf 576496490458316848) (lf 139104127393965) (lf 126455514972206)) (node (lf 129205167038635) (lf 15906480331) (lf 8121147479) (lf 117661569302606))) (node (node (lf 13624500363) (lf 4094074931) (lf 16711885015) (lf 3162419)) (node (lf 118209782161559) (lf 270248416591036442) (lf 128108608643239) (lf 105563585773596)) (node (lf 1859747) (lf 1859779) (lf 1974385) (lf 131953610063926)) (node (lf 15906218155) (lf 1712209) (lf 136905641238745) (lf 138552827412566))) (node (node (lf 3154239495) (lf 30239992635415) (lf 67626072629275) (lf 3285391)) (node (lf 1269787) (lf 35738222026805) (lf 132506789159081) (lf 12483584058)) (node (lf 88859811120682653817520134) (lf 118210990497927) (lf 4501537042520553046066) (lf 138550948364346)) (node (lf 11745452175) (lf 1728595) (lf 8255332411) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 106114751733905) (lf 14832836821) (lf 1056887)) (node (lf 5570224147) (lf 66524279136281) (lf 6376054863) (lf 131951059927056)) (node (lf 12684861581) (lf 139101174472885) (lf 68726792478765) (lf 16643981347)) (node (lf 15637815465) (lf 1663051) (lf 139104664576213) (lf 15435874371))) (node (node (lf 2885902347) (lf 133602945179827) (lf 118211661586583) (lf 3293443)) (node (lf 1677910035) (lf 136901614280857) (lf 827491) (lf 10201374744)) (node (lf 12953264273) (lf 12953559225) (lf 1135039063399170220) (lf 136351119769646)) (node (lf 129205167022219) (lf 15906611405) (lf 7986896951) (lf 128656685744206))) (node (node (lf 95118293049483) (lf 12685058227) (lf 136903762043033) (lf 3178821)) (node (lf 963853893275631750) (lf 549471593488007194) (lf 15504007367) (lf 10469720092)) (node (lf 1417385) (lf 1646787) (lf 62129722499121) (lf 105565599039546)) (node (lf 15906218125) (lf 14027448521) (lf 136905574121688) (lf 16107044954))) (node (node (lf 113809185431691) (lf 531455546046693398) (lf 4501428942383386017818) (lf 3187075)) (node (lf 6107144219) (lf 68723570860085) (lf 1117024664621220008) (lf 1335363)) (node (lf 100617059360903) (lf 8486466157489772093634) (lf 134706483716275) (lf 117660629778496)) (node (lf 35737416622121) (lf 50033618214931) (lf 2072701) (lf 136355146301546))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 62126769446953) (lf 118211795902611) (lf 4612235521360850026556)) (node (lf 927820697673220230) (lf 101717107859607) (lf 16980353237) (lf 95667175669776)) (node (lf 102814874558611) (lf 68723839311917) (lf 549498535348355114) (lf 14362632278)) (node (lf 8486322024707295297670) (lf 7047094345) (lf 134156727763122) (lf 133053792796736))) (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 70376932425822)) (node (lf 12013707411) (lf 106115288719541) (lf 1810641) (lf 10200834072)) (node (lf 51678791516174) (lf 139100905906333) (lf 132507057873101) (lf 105564793733166)) (node (lf 1400875) (lf 129206375243915) (lf 139104664330421) (lf 16107724912))) (node (node (lf 11476770955) (lf 133603213598867) (lf 118211594469526) (lf 3195173)) (node (lf 3691175955) (lf 7084382990303170461848) (lf 65427854647335) (lf 136349643374616)) (node (lf 319523) (lf 581699) (lf 1925351) (lf 13087719478)) (node (lf 8633913991695749628042) (lf 423382350740144198) (lf 2039929) (lf 14362034262))) (node (node (lf 1171471) (lf 16443220149) (lf 14564270233) (lf 3162467)) (node (lf 48929945346057) (lf 846779546229620890) (lf 66527500754985) (lf 136349911810076)) (node (lf 30239724216359) (lf 1745101) (lf 16175145137) (lf 12482986042)) (node (lf 26391433527310) (lf 14027432081) (lf 1121530463204868280) (lf 16107044965)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 1089987672217763986) (lf 139104127525053)) (node (lf 360314359609671692) (lf 101167352135830) (lf 16980353181) (lf 9664225296)) (node (lf 102265051635850) (lf 106115557187741) (lf 15906726059) (lf 15436374118)) (node (lf 7046766631) (lf 13490512009) (lf 68727597867123) (lf 13826023502))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 4353854988144777773126) (lf 8658034801)) (node (lf 12013756563) (lf 106115288719513) (lf 63229100089443) (lf 102264782405656)) (node (lf 51678791516174) (lf 1581121) (lf 139104396091597) (lf 117659421818926)) (node (lf 102816082665643) (lf 7315529805) (lf 1135043461982617780) (lf 16644595832))) (node (node (lf 13624270987) (lf 8929061900174174208146) (lf 136903762043093) (lf 3162407)) (node (lf 118207768879251) (lf 33539064422427) (lf 531481387455791142) (lf 95667980976156)) (node (lf 1368227) (lf 1630403) (lf 1892527) (lf 12214640694)) (node (lf 4094042157) (lf 14027448523) (lf 4722911483303528431672) (lf 131955757547606))) (node (node (lf 43433863553039) (lf 31339772796951) (lf 51133398278219) (lf 3244397)) (node (lf 119307280507017) (lf 846779546229620890) (lf 136904835915945) (lf 12214255651)) (node (lf 56628540203047) (lf 56630151012359) (lf 1990771) (lf 131953878499386)) (node (lf 11879702699) (lf 132505178546321) (lf 8389615675) (lf 128658296356966)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 14564368595) (lf 139104060407996)) (node (lf 1204243) (lf 1515577) (lf 6376087639) (lf 9664413712)) (node (lf 12684861595) (lf 103916399599773) (lf 1062978719843958954) (lf 16107462768)) (node (lf 11342766217) (lf 14564270217) (lf 139104933028083) (lf 1597530))) (node (node (lf 900812294652502150) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3187075)) (node (lf 954862087250813074) (lf 136901614297241) (lf 1053968771877191842) (lf 113259898847256)) (node (lf 12953297041) (lf 70373106745400) (lf 1135039063399416012) (lf 128654538260526)) (node (lf 129204227498123) (lf 13758980237) (lf 8121147447) (lf 13825163342))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 14564384921) (lf 3277107)) (node (lf 118209782145171) (lf 549472143847866410) (lf 15638257863) (lf 13087506460)) (node (lf 10773348927599370633250) (lf 598083) (lf 62129722695761) (lf 133053121708086)) (node (lf 12685025453) (lf 62127843434513) (lf 136905641238713) (lf 827482))) (node (node (lf 5301723143) (lf 65424633258023) (lf 4501428942933745877066) (lf 3211639)) (node (lf 1946378259) (lf 35738222026797) (lf 136904835670185) (lf 12886237248)) (node (lf 100617059377319) (lf 127008023109831) (lf 4501537042520552914994) (lf 12885450816)) (node (lf 792729753094504590) (lf 50033618231379) (lf 8255266907) (lf 138553901154406)))) (node (node (node (lf 2617434119) (lf 132504104607913) (lf 16443449557) (lf 1056863)) (node (lf 3422773267) (lf 35737953542169) (lf 778327) (lf 133050571571216)) (node (lf 14832607389) (lf 106115557073053) (lf 68727060930637) (lf 16644333688)) (node (lf 12416524425) (lf 50033081294923) (lf 139104664576181) (lf 15436636262))) (node (node (lf 5033385995) (lf 133603213615283) (lf 118761685926086) (lf 3326211)) (node (lf 1677910023) (lf 106115288604825) (lf 860261) (lf 126454038577176)) (node (lf 1253521) (lf 12953559217) (lf 1974507) (lf 138550143057966)) (node (lf 6862972516324592599178) (lf 14832738445) (lf 7986798679) (lf 131955220676686))) (node (node (lf 774704907479523466) (lf 12148170901) (lf 16711885013) (lf 3342661)) (node (lf 963870386017198226) (lf 103916399648939) (lf 15504007335) (lf 126454307012636)) (node (lf 1482921) (lf 1679555) (lf 16175177961) (lf 12482797626)) (node (lf 8707709976289488486540) (lf 114912858284177) (lf 136905574121656) (lf 16241279066))) (node (node (lf 96216999387271) (lf 531455546046595094) (lf 1810525) (lf 3219847)) (node (lf 50031738724379) (lf 68723570860061) (lf 1925227) (lf 1597603)) (node (lf 127005875364007) (lf 7896134315035445444742) (lf 134706483585203) (lf 12885639232)) (node (lf 35737416622097) (lf 63228026183699) (lf 4722929499901061333084) (lf 138554169589866))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203610182090e4d 0x203434382010d19 0x203e1c88368901b 0x79a408c5b30991) (w 0x7fc19d481380d6 0x205e0b784ce902b 0xbaa40cc1050251 0x82419d481b81ea)) (q (w 0x116e22d8368903b 0x207e27285b30b95 0x1daa410c2a50675 0x189a411c7d9020a) (w 0x65414748258bf6 0x20a62d98626904f 0x132a415c29b04f5 0xf7c1b4482d82ca))) (q (q (w 0x80419d43db87b6 0x20be05d828e87bf 0x1d9a418c0d30889 0x1f2a419c5f70bf2) (w 0x1f4a41ac5b30b6a 0x20d641a87f50b7e 0x1cba41bc1050255 0x1d6241cc73d0b6a)) (q (w 0x1d2a41dc5b50b86 0x20ee41d87d30b6e 0x1f4021822b03bd 0x440b1804d0106) (w 0x16cc2db87508107 0x1d642e087f4907b 0x5ec3aa483d907a 0x6b40f3483f8fe2)))) (q (q (q (w 0x54c12380189083 0x191433e86549087 0x16ba32ac157046a 0x8040f2484584ca) (w 0xe241c88444908f 0x212e27285d29093 0x922426c0c10259 0x754309484f84b6)) (q (w 0xbec19b485183a6 0x215622e85e490a7 0x1dd242bc5970b0d 0x58a42cc78b061e) (w 0xc6c3ae485b8572 0x6242cc8590646 0x1dd242ec7930e0e 0x6242fc7670bda))) (q (q (w 0x424385c7970e16 0x62430c767020e 0x62431c7210f66 0x6237bc7790dee) (w 0x197a37ac7610dea 0x197e326835b0c82 0x2196245848706d1 0x116a42dc2bf10b5)) (q (w 0x12743e3445b88a2 0x3c08648678932 0x1544393410d821e 0xf641b4410f8ef6) (w 0x1ed2435c77b10d3 0xb62433c867093e 0x16dc3a4486d845a 0x170c3a1486f8f86))))) (q (q (q (q (w 0x1bc400c48718efa 0xa6c3e946f18e8e 0x1d6a439c77d0e96 0x11742f048758b86) (w 0x21e60cc816290ef 0xc34188872110b5 0x8dc31d865690f7 0x1c1c0b1463b8c92)) (q (w 0x5440a982e88c93 0x1c840b1470790b6 0x1d942da87728e43 0x55c320864c90b7) (w 0x19362cb85e08c83 0xc341a181d105d1 0x17942cd887890fb 0xbaa43cc14f0bc2))) (q (q (w 0x144174487f8622 0xd3c1a984469103 0x1e242d887869107 0x1d0c2db8788910b) (w 0x222610a8342910f 0x1e22445c5970b09 0x12aa446c62d0c52 0x13c4432836907ca)) (q (w 0x223e2f085e50b42 0x1f4a448c3fb08f1 0x165c2ee48938c62 0x18bc3198788912b) (w 0x226622a85e4912f 0xe0a44dc49f0e5d 0x17ec3ed4383869e 0x1cb2419c8330eda)))) (q (q (q (w 0x126c3e3489d8942 0xfec3ec489f893e 0xbe437448a18fe6 0x17a431348a385f6) (w 0x1dac17c86de914b 0x1b3c184873e914f 0x22ae24d87e09153 0x22b6376872b0031)) (q (w 0x1c0e3c787030031 0x110205cc25f0171 0x22c622888af880e 0x1f42459c14f0309) (w 0x1b7a45ac5bf0b72 0x22e63b588b781f6 0x22ee185823905d1 0xb6a45ec309066d))) (q (q (w 0xb2245fc2ff035a 0xb62460c15d02c2 0x5bc3ec48c38466 0x146c2ff48c58e9a) (w 0x23261168574918f 0x212a465c1f903cd 0xbfc16d484b8c3e 0x96c13182ea919b)) (q (w 0x234617f8604919f 0x18d2469c1ad03d5 0x1432288d58cfa 0x7e40f448d782ae) (w 0x236e184833891b3 0x18d631b86350009 0x180231bc51b0c09 0xa7413f48dd8b1a)))))) (q (q (q (q (q (w 0x23860e881c491bf 0xce2471c873066d 0xbcc19b48e583f2 0xa6414d86c691cf) (w 0x23ae257850891d3 0x23b610f832b0685 0x1cf2477c15d02be 0x1c9a478c773035a)) (q (w 0x173a479c7230536 0x5bc0f545cf853a 0x23de23f85fe91eb 0x12e247cc2ff0c05) (w 0x5bc0f444b982aa 0x23f614d833a91f7 0xcda47fc16f04f5 0x8cc13d490185f2))) (q (q (w 0x241629286109207 0x16aa483c20303cd 0x30413e4909883e 0x2436119827c9217) (w 0x243e30b82670c21 0x9ea488c2ad0685 0x108c30b4913845a 0x245e1f084aa922b)) (q (w 0x1a7248cc3110c29 0x80448dc73903fe 0x203448d491d83c2 0x212e312884a9237) (w 0x1e2248fc58d0b99 0x11341b44921853a 0x248e223844106e2 0x1112492c49b0efd)))) (q (q (q (w 0x22ca493c45306e2 0xf744354827904e 0x1b52435c77b0ef2 0x13942e6492985fe) (w 0x24b620e83689257 0x24be013802d07a5 0x1102498c02d0889 0x188c46649338152)) (q (w 0x107c1cb8368919b 0x11342298368926b 0x24e61bc8446926f 0xb2a49dc46506d1) (w 0x6b43ae493d82ba 0x250620c8368927f 0x17742f282650b59 0x23360d688cc9287))) (q (q (w 0x8a2194c25d0651 0x79a114c22b02ba 0x5bc265422b80de 0x251e1198576928b) (w 0xb1a4a4c19b058d 0x68427c494b84b6 0x140a4a6c5dd0bc2 0xf74434494f895a)) (q (w 0x2546413829490d3 0x1aa635a86a90031 0x19724a9c3d1087d 0xd6e1ad800511aa) (w 0x19762a7854b096d 0x8c6117823111ad 0x183446ac2670b5d 0x5660ac801892ab))))) (q (q (q (q (w 0x16124abc3eb06d1 0x90c14a4959895a 0x257610181e892b7 0x90c178495f8d2a) (w 0x258e18682ec92c3 0x180a32fc65f02ad 0x259e2ee89658b1a 0xda44b4c41f0c21)) (q (w 0x1cba4b5c3e50ac2 0x1b6a4b6c72d093a 0x1cb24b7c7c701fe 0x246c2a1869303fe) (w 0x25c624286049237 0xdfa4b9c4f70bb9 0x116c41849758716 0x25de21185829063))) (q (q (w 0x17724bcc61b066d 0x10344bdc4f708b2 0x17824bec41906d2 0x11024bfc5dd0342) (w 0x1a224c0c4470716 0x2616391898380d6 0x15c431dc63b02ad 0x17ec3ee425784ae)) (q (w 0x261e2fb87dc8ae3 0xefe1dc83bf0129 0x262606b80d90031 0x127c4c5c0c30251) (w 0x263e121858a931b 0x22424c8c5b10c4d 0xe8c1ad49938bf6 0x3ec4c6439f873e)))) (q (q (q (w 0x265622a84408747 0x16aa45ec62d1179 0xcda4cbc2610afe 0x4e41f949998c62) (w 0x266e1b383650956 0x189a29dc3bd0a75 0x146c281499d8c66 0x41423d499f8bd6)) (q (w 0xff41fb835a9343 0x119c230836886b7 0xff622f893a87ef 0x11ea49dc3e512ad) (w 0x255e2fb83a101fa 0x17942cd83411291 0x14224a4c5670bba 0x99c17449a38742))) (q (q (w 0x1b409549a584c2 0x26a607d8128934f 0xcea4d5c377088d 0x90c2c249ad901a) (w 0x26c62f68730935f 0x26ce343806d0799 0x4b24dac3d5078d 0x149439f49b780da)) (q (w 0x96c29481629373 0x14a62f0897f129a 0x18bc31489b90e71 0x26ee06584329373) (w 0x25824dec0cb0251 0x64c45949bf837a 0x270e18d86ce9383 0xa4a4e2c0f51319))))))) (q (q (q (q (q (q (w 0x189a4e3c1790566 0x167439f89c98bde 0x1cf44c787250b66 0x1ce24e5c5830b32) (w 0x273e48b89cd903e 0x1ce44e8c4e51021 0x15ac2ee49d38e6a 0x275e285858293ab)) (q (w 0x276e21f89d9883e 0x14a24eec5ed0c4d 0x16644eb452988be 0x278624c862693bf) (w 0xdb42df84991375 0x1cd439189bb8e5a 0x24c02b801893c7 0xfcc122810d03ba))) (q (q (w 0x162c4c7899b0a7a 0x142c29f850f0956 0x108c2ce841f06ce 0x278c4eb872b0dda) (w 0x1cac1c089db0e5e 0xfca049c7310a92 0x14f629f84ab027e 0x275c4f1c3670846)) (q (w 0x24c224844b0d56 0x276c39789df0e7a 0x24e2a4872b0702 0x4b24edc5bf0c4d) (w 0x1a1c03689df8196 0x1cd24f2c72d027e 0x143404949cf939e 0x14364e687348127)))) (q (q (q (w 0xb624e6c36d078d 0x1aaa4f3c2ff01fe 0xac22049e593ca 0x27664ec89e9887e) (w 0x108c20f858d139d 0x272a4e7c5990e7a 0x162a4e5c7350afa 0x275c4e589eb8a16)) (q (w 0x272e04989d91136 0x274c4f6c36d0e59 0x1cd44e789ba93df 0x1cbc4e5872313ae) (w 0x26ee049873113b2 0x112c355854913c5 0x275c22485990e7a 0x24e04989d90e5e))) (q (q (w 0x26ea4e5c2970b99 0x26d425540938126 0x26ee1748724936b 0x24a4e7c44b13c9) (w 0x12d429440938a8e 0x1cf42cc85830b0e 0x24e37680931372 0x14a64f48381087d)) (q (w 0x25324ecc58d0bfd 0x115425549e388aa 0x27c64ed872e93cb 0x18ac13085af13ca) (w 0x275c24c873f0bda 0x152439687350e72 0x14ac29383bd0776 0x24e049872b06d2))))) (q (q (q (q (w 0xa3c4ebc0291165 0x24c4f549f3851a 0x1aac06184328127 0xa3c0af89d693d7) (w 0x24c39849d7851a 0xbec16b40938a8e 0x27de082847893eb 0x26ee17982fb1375)) (q (w 0x1c924fcc41b1299 0xdb421749fb85da 0xef41dd84aa93fb 0x101422a836913ff) (w 0xfd4217872e9403 0x12ac224842e9407 0x1cbc1fa83bd0776 0x27e2502c54912da))) (q (q (w 0x28124fcc36907fa 0x1cbc2df854913da 0x1cac0498a0113f2 0x275425549ed8e6a) (w 0xda41fe841b0832 0x24c39589ed0a4e 0x207e2c6881e8a4f 0x26c44f6c9e10e61)) (q (w 0x1cfc502c73d0b66 0x1cf44dc85490e5a 0x126c31349b98a56 0x282609f86aa940f) (w 0x26e639a85271371 0x1aac1b6844b085d 0x16cc2a4853d0e5a 0x105c20c889b0e5e)))) (q (q (q (w 0x1cac4dc8369080a 0x149c39e809307ea 0xab414640938e6a 0x26e6056828e8a4f) (w 0x282e2cd823d0b09 0x1772049c5470125 0x106c2ee4a0d89d6 0x284607a8478941f)) (q (w 0x1842509c2b10525 0x15242944a158b2e 0x28663958455142f 0x58c15a88790519) (w 0x287606081289437 0x18ac39f88651429 0x276c39a4a1f8e56 0x15244b6872f0bda))) (q (q (w 0x24c39c8a1f1432 0x122c50a4a198e62 0x1cac1b48a190e7e 0x66427c4a198126) (w 0x1a1a511c5e51443 0x161a512c3d70272 0x281a513c59b047a 0x9842d74a078bda)) (q (w 0x281a514c5830b16 0x1ce439e85b30c5e 0x28ae50c87310e6a 0xcda408c36d1021) (w 0x11242e54a2d854a 0x18442c685490a52 0x18bc395809310ca 0x286439e84e50b66)))))) (q (q (q (q (q (w 0x28ac39f87350e72 0x16cc31785ca945f 0x18bc3134a3189ca 0xce2519c73d0b66) (w 0x12ac1f38a35901a 0xc443938a310892 0xbcc51985fb0e4a 0x219430886170b1a)) (q (w 0x1cfc3988a2f1136 0xda439a80931456 0x286439e862f0e56 0x63c2744a198e72) (w 0x14a20c7c4c9099e 0x1b41e444e988aa 0x3f44e187249457 0x14fc50c49c3820a))) (q (q (w 0xff429f894c9433 0x28642cc83670e56 0x26862fd89a0945f 0x11ea519c36d0991) (w 0x285a51bc5fb01fe 0x112c2e54a178e56 0x14f439c86ab09ca 0x1cbc2d985490a7e)) (q (w 0x28bc39e8367142e 0x108c20f858d0e6a 0x113450c453d9432 0x152429f89ee942f) (w 0x1cbc2c184ad0e6a 0x14f4517873d142e 0x1cbc272881093df 0x14fc39685290e72)))) (q (q (q (w 0x1cf439a872b0a92 0x14f42c184ad145e 0x1134294453d93de 0x27be24386109023) (w 0x18a439f8a178b3a 0x28bc39e853d1473 0x184229ec0931432 0xddc21f4a1990ca)) (q (w 0x14f62a3853c945f 0x1cd42d989ed0e59 0x18ac39885ed0a92 0x24c2bd8a190e7e) (w 0x14f429f87390e56 0x28ee315862693db 0x1cbc4b685bf13f9 0x1cf44a689e30892))) (q (q (w 0x14f41fa857b13da 0x14fc2a4872d0e6a 0x105c20c89b492db 0x26d62a4872d0a7a) (w 0xec425584491405 0x1cac4da83690766 0x16fc39884990a7a 0x1524396872f06da)) (q (w 0x26d60498517073a 0x1cd24f6c4490a19 0x6124dac96d136a 0x6161478295032a) (w 0x1cbc2df8a070e61 0x273c2e94a038e6a 0x614188872311e6 0x2400780ad037e))))) (q (q (q (q (w 0x74c39e840d09ca 0x185c50a841b0afe 0x280c39f88651432 0x1bb439785bf136a) (w 0x1cd429e80930e56 0x1cc424c853f0e72 0x1cd2479c5490e5a 0xa944cc49b5940a)) (q (w 0x1cfc40f8a18939f 0x12ac39e8449136a 0x145c1d983b113ca 0x14fc39c87350126) (w 0xda42a4872d12da 0x1cac29e88f3080a 0x26d607e8478903f 0x1cfc2f686cf0932))) (q (q (w 0xa5401681849407 0xfd45014185888a 0xda4245848d08fe 0x1cc4479872b080a) (w 0x280e29e85490e5a 0x1154502c50d0e79 0x3f44d34a3d8892 0x29062d989e0947f)) (q (w 0x278c39f873d0bda 0x1cc439a857f1432 0x6dc50d4a438e56 0x1c8c2cd81851312) (w 0x1bb42d985c10e7a 0xcea0c2c7350e56 0x28d439346ed8532 0x1c9430b831105e6)))) (q (q (q (w 0x189c2f685fb0e7e 0x1ce425583e7030a 0x1cb439884990a7e 0x16142c68a3d0a92) (w 0xda440f8a031486 0x24c39588f3080a 0x1524396853f0a7a 0x18bc39e418592da)) (q (w 0x1ce40c2881f943e 0x1a1a049c0930a7e 0xac42f0418580da 0x12e61aa84b891e7) (w 0x12da05cc0a70171 0x54c12744b782aa 0x60e0a78182849f 0x10320c3c14f030d))) (q (q (w 0x55425d440d86a6 0xdf61a7837c8977 0x9321bfc34f06fd 0xd4c207424d82a6) (w 0x6fe0a881be881f 0x7120e0c1510381 0x5440e141c582a2 0xea61a883a88387)) (q (w 0x1042205c3530815 0x54c128441186a6 0xe061a7838084a3 0x922125c1530495) (w 0x5440e3424982a6 0xeae1a883aa838f 0x2382427c153109d 0x55432e48e182a2)))))))) (q (q (q (q (q (q (q (w 0x25b61a789748cbb 0x8da4aac42312a9 0x52c11a42378296 0x148e2608522846b) (w 0x1002201c34b0805 0x51c0ba44018696 0x5ce0a3817282eb 0x12ca258c14d0961)) (q (w 0x33c458414d829a 0x22c624d88188967 0x271a48dc32f1235 0x21ec383497581a2) (w 0x19560a586548e0f 0x266a43dc5ef117d 0x130c12b49898912 0x248e441892284af))) (q (q (w 0x25aa1cfc349073d 0x17b423b496b8946 0x271e25089a69337 0x22921adc34b06b5) (w 0x170c3134a038c5a 0x287e44d812c9437 0x1231ec63d0009 0x18e4002463f8c7e)) (q (w 0x18e63228156800b 0x55a322c64702ad 0x19dc2e241578c96 0x171633d85c48c8f) (w 0x193a325c67d0ccd 0x19fc334464f8cfa 0x191633f86448ccf 0x19aa334c6790cd9)))) (q (q (q (w 0x19d4338466b8cea 0x1633a80048cdb 0x194a31ec6650c79 0x196c31f46538cb6) (w 0x53e0a780188c7f 0x620aac1550031 0x54c00c415182a2 0x56e0ad801882a7)) (q (w 0x6232dc6fd0031 0x1c6c00c46658e1e 0x19d638b80188ce3 0x6233bc6cd0031) (w 0x1c4c00c46798e3e 0x6634280188cf7 0x58a005c00b02c5 0x540b140118022))) (q (q (w 0x58e37f8162802b 0x532258c34d0961 0x12f4258414d869a 0x53625e814c8963) (w 0x265a25ec355096d 0xd540aa467d8836 0x196e1a2865a82ab 0x19c2332c79f0cc9)) (q (w 0x1e9c33a46718f56 0x19de36b86768ceb 0x19ea33cc7af0cf1 0x1a4400c467b8f46) (w 0x19fe2db882a8033 0x95a342c49f1379 0x126c4d042578296 0x1b361f5896a8d23))))) (q (q (q (q (w 0x25f237ec4971325 0xecc25546ff86a6 0x1c4e414873c8e1f 0x2732049c5470125) (w 0x226c31347178742 0x16cc39b87310bee 0x14a238dc6290e6a 0x1cf438d843f07a2)) (q (w 0x166421184ab0e7e 0x12dc2c1841f0b3a 0x189a38dc0930e56 0x20ae39b871f8bee) (w 0x1cbc2df896b8126 0x1cd43958369080a 0x18bc2b0873892fb 0x15942ee49939472))) (q (q (w 0x264c39e89f9132f 0x106c44d84ab12fa 0x1c6c20c8405082e 0x1c6e398872b06d2) (w 0xf541f087170e59 0x264e142884e92fb 0x2686008800b02a5 0x1aac4dec1051319)) (q (w 0x126c2d9896a939b 0x1cc24b5c7350e62 0x126c38f4a358936 0x25ae4b5873c9473) (w 0x24c39584b70b05 0x290e1d08476947b 0x11fc2fb85430e5a 0xfd424d83e50956)))) (q (q (q (w 0x24c39b871b129a 0x3144a88722948b 0x2405680b30862 0x226c20686ab0b7e) (w 0x112422a84690e5e 0x25ac51e83f5148a 0x1cc438d83670e6a 0x1ce42978a18947b)) (q (w 0x1cac314862f0e7e 0x1aac4858722948b 0x18b439381410562 0x10345008a190e7e) (w 0xd9c395822d0166 0x1cf42f082970c3a 0x12dc2c18585148a 0x1c6c51e80930e56))) (q (q (w 0x103405985849403 0x1cf45008455148f 0x12dc51e8583148a 0x24c38d83670e56) (w 0xf64520872c9403 0xd9c514848b0956 0x1cd439584b70e7a 0x24c39b85f70e36)) (q (w 0xf941ec8552947b 0x150c4f0872c9483 0x24c39b85f713da 0x1cd439e85b30b1a) (w 0x27863988a01147a 0x25242b685d70685 0x1c9c39281410486 0xbcc18482ff0e72)))))) (q (q (q (q (q (w 0x1b3c2ff86030a36 0x11fc1de848d0772 0x163439b87310bee 0x28044f085970e7e) (w 0x24c39584b70b16 0x1c5c39749498e36 0xf6439685290932 0x1cd44a484ab07aa)) (q (w 0x1c6c39587370e62 0x226c4ed47178126 0x1cd438b84550e5e 0x24c39b87310bee) (w 0x1440e1471793c2 0x2405689509293 0x278607e86ce93b7 0xbac4f6c0510215))) (q (q (w 0x27864f08478947b 0x291617581d30385 0x3c0588a4985e2 0x1cc42fb89e09497) (w 0x123423f83f50e6e 0xce2526c7310936 0x17043134a4f9236 0xce2529c72314a3)) (q (w 0x29042554a5585f6 0x1c5c049871b149a 0x3144ed87229483 0x103435585bf0862) (w 0x1154234872f1136 0x15fc520844912d6 0xd9c39a871707ea 0xb6238bca010e36)))) (q (q (q (w 0xc44392896b820a 0x162c30b822d05e6 0x1c9c39c848b0a5e 0x18a4318862f0e7e) (w 0x1c6c39584b70e7a 0x290604987370bee 0x1234367847f12ad 0x3040368a1e949b)) (q (w 0x50c0a086870d56 0x1c8c2a1872d09d2 0x24c39584b7131e 0x11ec2808606943f) (w 0x140617f85f705b6 0x11fc24686cf01fe 0x1cfc30f858d0e6e 0x5044e646078e4a))) (q (q (w 0x1c9430389e50e5e 0x1ce439383e5143e 0x165c39f862b0c5a 0x181e38d80931482) (w 0x4144e6c3a108f9 0x150c188872d0e4a 0x1ce4245852f0c2e 0x18c4317873f0e4e)) (q (w 0x187c2fb873d0c52 0xe8423f8476943f 0x150c206872d13ca 0x1cc42fb83671496) (w 0x29061f283f50e6e 0x1402525c63d0cb1 0x4ec3678105090a 0x1ce43938a410e4a))))) (q (q (q (q (w 0x165c39f862b0c5a 0x181c1fa857f143e 0x28042c687170c3e 0x1cc438d80930e6e) (w 0xf9440f87388a03 0x26b439346078776 0x1c6e07e86848e2f 0x162a4bbc41912ed)) (q (w 0x1cf24d6c5850836 0x16742cc873f0c52 0x287e065827c9403 0x267a4d9c1431365) (w 0x1cb439c8a418742 0x177252bc54d0a82 0x2966214883909a2 0x10fa52dc54d0e59))) (q (q (w 0x295c39b4a5d89ba 0x295e256873f0e62 0x25da52fca2f0e59 0x189a52bc48714ae) (w 0x17dc52e872f14b2 0x297641c862694b3 0x1cac52c844d07fa 0x16d43134a598bee)) (q (w 0x298e1b583c694c3 0x2996530872f087e 0x1664255873d07aa 0x17dc1d08a59083e) (w 0xda452b87370e62 0x296604985010e56 0x299e39b899f0e71 0x29662808a5914b5)))) (q (q (q (w 0x1cb439883a114c9 0x12ac1ea85990e7a 0x1cfc2f58a57083e 0x140452c85830b3a) (w 0x24c39b872b06d2 0x29945178a5c94cb 0x16742cc873f0bd6 0x1cdc52c8583083e)) (q (w 0x24c280872b06d2 0x299606189a894b3 0x1854534c1db0a71 0x266a536c9ef14d7) (w 0x29b4367873f090a 0x1c7c41c8a0d1312 0x295c39b872d0742 0x105c20d87310a9a))) (q (q (w 0xda452c83f5080a 0x295e04985010e56 0x140452b854d1139 0x2966256899e94af) (w 0x29be40688a90671 0x28324b8c2ff12e1 0x12144ab4a718b32 0xf2253ac6cf14e7)) (q (w 0x255c39b4a77830a 0x29ee2a0873894f3 0x29f6355880d1041 0x29fe39381350272) (w 0x26da540c0ad0819 0x2a0e35586870186 0x29da542c3d71455 0x29cc3678a250272))))))) (q (q (q (q (q (q (w 0x24c39b83a10e72 0x296a512c50114b6 0x10342c14a5b8742 0x18fc3314a77802a) (w 0x5400588ac8cc7 0xfd42c34a878022 0x253a545c22d1513 0x15045124a8d8a32)) (q (w 0xe845154a258a02 0xf64343872d1457 0x2a3e39b83d507ce 0x20ae04988391055) (w 0x177c26884ef14ed 0x20e62cb833d063a 0x1aac06189c30251 0x18541dd84ab08d2))) (q (q (w 0x1cbc4158597142a 0x295c512873f0916 0xba429a89489057 0x270e245861705d6) (w 0x2a3a53bc5b70c4d 0x29ea547ca570126 0x1a1c2a6872d150a 0x185a52dca5b0286)) (q (w 0x90c4e14a9191ce 0x270c48087249387 0x1b3c4738a770e46 0x1c9c15285f714fe) (w 0x1cf439b850114b6 0x2a3c25584570d56 0x289439f8a570916 0x270e04987391056)))) (q (q (q (w 0xa944e1852f1521 0x115c3558a5b0e4e 0x1cdc39e8a8f0956 0x1cfc24585010126) (w 0x270e4158a57144a 0x270c50a83bb13c9 0x289439f848b1056 0x3f44c6482b94ae)) (q (w 0x4ec35586cf1387 0x8b44ac4a258282 0x295e188861692b3 0x22b252dc5f90c4d) (w 0xa3253bc0d701b2 0x29144b04a7f8326 0x20ac3984a458486 0x29c439e482b946a))) (q (q (w 0x1cfc31586290e72 0x207a547c41d090e 0x24c39c8a6d0a6e 0x1cac1b48a8f1402) (w 0x29c2049c5011056 0x15040494a0188be 0x207c53d40938a02 0x20ac0498501077a)) (q (w 0x2a463178a7a951f 0x1c9c2cb88390c29 0x207c319873f0a6a 0x1cf422a83670c56) (w 0x2a3c25585011522 0x29ec41580930c0e 0x289439740938a02 0x181e25785728a03))))) (q (q (q (q (w 0x1cbc29f897d0e6d 0x126439a872b0a52 0xf2a40fc3e10e5a 0xe7a034c06906de) (w 0x17cc448436f87fe 0x1cdc25789d2873f 0x14a421f836b0a92 0x11fc07e839f0e5e)) (q (w 0x12243678419083a 0xda4049873b0e62 0x26d21ffc7350e56 0x126c1ff482b87f6) (w 0x150c29443ff8e62 0x106407e839f0e5e 0x122436780930e76 0x1cf41ff847f0e62))) (q (q (w 0xe7e3958369083a 0xe7c24c85430e59 0xe7e39e873107fe 0x151c1ffc8c70e6d) (w 0x11fc39f858f0be6 0x1ce4049873b0e7a 0x1cac1b484870e62 0x126452f4839873e)) (q (w 0x20e2448c7311136 0x25321cfc39f0a82 0x1cac1b48423083a 0xe844cd4839873e) (w 0x153439b872d12fb 0x10fa4cdc3fb0a8e 0x262a4dac72f09ae 0x266c39f498b81fa)))) (q (q (q (w 0x11fc41c85dd136a 0x108c20c8487083a 0x1cec39583690e62 0x278a41cc39f0126) (w 0x107441c889b1122 0x1cac1b484230832 0x17cc4154839873e 0x22462a184e89057)) (q (w 0x24c39d882b0e5e 0x1b3c398841908fe 0x107441c8a0d0912 0xe7c39583690846) (w 0xaec1608a869057 0x20ac448889a9337 0x10741cf8839141a 0x1cac1b484230832))) (q (q (w 0x20ae07f8478873f 0x15da41cc5f30c4d 0x30c2184891845a 0x4fc4c586aa9137) (w 0x106c30a498b87e6 0x274e2f98990936b 0x1c8a52fc0930e76 0xc6c30a4a7b943a)) (q (w 0x4d453e8726951f 0x297c39e4a7d8276 0x2a4609c880c94bf 0x20ba549c0bb0889) (w 0x16342b94a95845a 0x2a6607e812a952f 0x1a1c54dca3f0d9d 0x2a6a54ec13f026a)))))) (q (q (q (q (q (w 0x15042944a9b8276 0x27f61fd89fc953f 0x49a550c58f1461 0x17c43134aa380da) (w 0x2a9e14b833a954b 0x1cc2554c5f50c4d 0x49a52fca3514be 0xe841e34aab81fa)) (q (w 0x269e4d38686955b 0x147e290851f0cbd 0xfca290c309139d 0x207a32fc4ab0a7e) (w 0x15042b285dd0836 0xda422f84ab07e6 0x4ec53a481f8e56 0x283e2b28a0e955f))) (q (q (w 0x1b3c274898b0e5d 0x14fc2a3813913f2 0x117c1cf84ab0cbe 0x1cc452f872b06d2) (w 0x262e061812c8cbf 0xe7c40f813914e9 0x29a240fc72d14be 0x1684308861513aa)) (q (w 0xe7c255881f0e7e 0x1cac1b48a5f08be 0xe7e398865f0e6e 0x189a32fcaa70bc1) (w 0x153439a881f8b72 0x1cc44fcc73b0be6 0x18421cfc39f0126 0x29a62d08a5f94d6)))) (q (q (q (w 0x1102535c0f50d09 0x28d41cf4a7587ea 0x3f42428478873f 0x276e05989da954f) (w 0x2ac60a18a3f0d0d 0x29f2559c2670b55 0x8b41754a7d8272 0x2ade2f98476956b)) (q (w 0x111a53cc53f14f1 0x2acc30b4ab986d6 0x151c39b4ab38c22 0x140c0e685229577) (w 0x16cc2a08734957b 0xfd45214abf8c4e 0x11be23785729583 0x1246248849306d1))) (q (q (w 0x11da4e9c9d30e61 0x19043394ac387ea 0x2acc20e89688ce7 0x10fc056840e92d3) (w 0xfd423c4ac5888a 0x2b261c68ac4958f 0x2b2e2ce84050b05 0x8f4566c59f0b09)) (q (w 0x19a6334866e959f 0x231a337c373087d 0x16345184ad18b1e 0xbc418c81c295a7) (w 0x2b5e18882ec95ab 0x275e2d7884513ad 0x2aee39885f71575 0xda21bdc37b0889))))) (q (q (q (q (w 0x6140964ad986ea 0x2b6e08482ec830b 0x119c4f54add837a 0x4d454149eb8892) (w 0x29bc3934a838272 0x28244548a2c94df 0xcd2454c72714de 0x164c28f82a3040e)) (q (w 0xa8e30286030b2a 0xe7a454ca7d1151 0x282625583eb07ca 0x28b61b283891589) (w 0x29be1b283731589 0x2afa53ac0bb14e9 0x1cfc39e87310bda 0x2afc4548738957f))) (q (q (w 0x28fc39848a98e7a 0x4ec0a186cf0d0e 0x274c39d48a99152 0x90c14649d38e7a) (w 0x27ae1b689ea947f 0x297255fc319150d 0xe841e44a5d88a6 0x1a1c515873695bf)) (q (w 0xf541f685471457 0x189c2d987350956 0x1cc44e980930e7a 0x29764e9809314ba) (w 0x188421884731319 0x1aac061873d0896 0x11ce52e8731153a 0x212434380bb136d)))) (q (q (q (w 0x11cc39784ab07da 0x27aa239c9d30126 0x114c3978a5d0c42 0x11ce4e9809308e6) (w 0x29742398abb0e69 0x274e530873c88e7 0x3f40948a7508f1 0x123c36784a508fe)) (q (w 0x1cbc45484730e62 0x4fc4d349d393a6 0x2fc03988d693d7 0x73c1808207017a) (w 0xcdc19d81290256 0x1bac3948733054a 0x1b3c07e89eb0d56 0x1cdc29f8739091e))) (q (q (w 0x11cc39889d30bee 0x269a0e7c73d1152 0x3f40e787270286 0x11cc24786cf0e62) (w 0xa5c19b41cf9152 0x22a61ba844488e7 0x18424d3c2b10685 0x113c1b449d38a5e)) (q (w 0x3641bd444f88b2 0x11ac231836893d7 0x2976211894288c7 0x203e20e83b9101d) (w 0x29861b284f11285 0xb6a53ac4ed1285 0x16b42f04a9d81f6 0x2b8616185e49577))))))))) (q (q (q (q (q (q (q (q (w 0x39e04880e70259 0x179422284db0525 0x60a571c2b701aa 0x13840148195050e) (w 0xaac2ef4ae5888a 0xc6430b4ae78b46 0xc5430a4ae98a5a 0x2bc1264aeb8b46)) (q (w 0x182c576c2e905da 0x151c25c4aef8a1e 0x2bc62a387348973 0xe4c4a14af38b72) (w 0x207c39d4af586ca 0x1cc441c873a903f 0x2bce39d8af31073 0x178257bc2410529))) (q (q (w 0x99c2d64af98556 0x2bf615a85e495f7 0xd9c1cf4aff89de 0x11fc5084b0186ca) (w 0xec41d989e49607 0x13e40af85ac960b 0xe7c27b8a86960f 0x298a584c52b0a5a)) (q (w 0x14d430b4a6387aa 0x298e53189e49617 0x1cbc5268b0d958a 0x29d41cf88390b76) (w 0x2bcc39b83a10e76 0xe7e58081cf0e62 0xdac1b68ac50e5d 0x13242718942949b)))) (q (q (q (w 0x1cd42dc84af149a 0x2bcc39b873b073e 0x1cba1cfcb01039e 0x219441c85bb161a) (w 0xe8439d872b09da 0x2c043988af30e6e 0x298a53ac1cf073e 0x1cbc5378ae510ca)) (q (w 0x29d42f288390b76 0xe8439584bb0e76 0x73c3988af30e6e 0x19a42914839873e) (w 0xebc2ab81cd031e 0x13242818509070e 0x16e42578a4d078e 0xe7c2fe88390e6a))) (q (q (w 0x2bcc39b83a11602 0x17cc0e785c70e66 0xdba0c7c73b0e62 0x16e44fe41cd87f2) (w 0x1aac224889a86df 0x1cbc1fd85bb08d2 0x1cec0c781cf08aa 0xe3421f418f8e62)) (q (w 0x166c57c43878a7a 0x90c0da82e8873f 0xfe60ed8614875f 0xbaa264c51b13b1) (w 0x14c4309453d8486 0x19a61318abe8aaf 0x125405d81390309 0x16fc39789e5088a))))) (q (q (q (q (w 0x4ec54841859602 0x160a41cc9e5092a 0x614313489b948e 0x1cd41c9838d06c6) (w 0x63c049846509da 0xc341a149d9839e 0x291e12189f293fb 0x276639f89b113b1)) (q (w 0x6dc40689bb0671 0x6142bf8a7707da 0x11941b1843f088a 0x2a1c15887270e7e) (w 0x1cd42e08723056a 0x6162cd80930a8e 0x6141c488390675 0x170439182b10e4e))) (q (q (w 0xd8c58085470e6a 0xa5c0e7818f0126 0x1cbc2df8af0830b 0x11942f285dd030a) (w 0xffc0e7818f0126 0x27642ee858d0e7e 0x73c0c7809308ca 0x4ec38b41858c4e)) (q (w 0x1cfc4d8818487ff 0xbac1218a52830b 0x1c9c30182fb0e4a 0x63c08c813b023e) (w 0x20e61428a528e2f 0x1cd450487170929 0x14fc39b85410bd6 0x1ce427885dd0b1a)))) (q (q (q (w 0x11941b18b01030a 0x1cfc0e7818f0126 0x2794541872e830b 0x73c0c780930726) (w 0x12ac1f683fe8e2f 0x119438b85e5052e 0x1214367847f039e 0x1cfc398818f0126)) (q (w 0x119450443ff830a 0xffc39c47178126 0x63c0c2847f0e2e 0x123c4f04185839e) (w 0x17741c984ab0e62 0x24c23281850b2e 0xe1c1fa81cf031e 0x24c23285970bba))) (q (q (w 0x27c40c281cf031e 0x165c2ee84ed0e6a 0x73c0c7809308ca 0x142c2c24387830a) (w 0x19a43098b0904b6 0x17841c385fb0e4a 0x165c2ee873112fe 0x73c0c7809308ca)) (q (w 0x13c41e28553030a 0x6142cb85dd09da 0x73c0c7809308ca 0x17741c984ab08fe) (w 0x24c23281850b2e 0x13e20c2c1cf031e 0x16844a6418f833a 0x27e439641cf86ca)))))) (q (q (q (q (q (w 0x13ac4594387830a 0x14b430943ff89e6 0x1c5e53483688cd3 0x1cc24d8c3930bb9) (w 0x99c1754387870e 0xda42958ab293b3 0xd941b88ac493c3 0x139c0b584ca93e3)) (q (w 0x9b613685cc82d7 0x226a273c2530ca9 0x35c22046558b1a 0x16642c149f98812) (w 0x87c5434a09880a 0x294e12e8248949b 0x2502531c24705e1 0x105c20749418766))) (q (q (w 0xd9c2978ab294d3 0x2a0e258850894eb 0x28162c685971409 0x10c2548c3670a71) (w 0x20d43134ab387f6 0xdc4204843e957f 0x2bce42182ea95e3 0x2be62dd80c31565)) (q (w 0x1cd2584c4850c05 0x1cdc2f5854d103e 0x1cfc0c2872d0a92 0x1bfc2bf89ba903f) (w 0x1c9c041804d0672 0x15434889fa8dff 0x29dc37f83d3073a 0x2bc4493843f073e)))) (q (q (q (w 0x1704397872306e2 0x11fc1b187310b7e 0x21a404984650956 0x2034313872b1602) (w 0x4e409d8119023e 0x119429b84ab092a 0x21a440f809306c6 0x153439a872b1602)) (q (w 0x1cdc2f585430e72 0x1cfc0c2872d0a92 0x2b442378a668dff 0x150c39c84af0b1e) (w 0x1bfc39e85b30e62 0x1cdc2f5854d0e6a 0x1cfc0c2872d0a92 0x114c32a850c88df))) (q (q (w 0x12dc2a18b010892 0x1cb42a4872b0a9a 0x24c37f873d030a 0x1252286c46f0e76) (w 0xd8c28684ab14fa 0x1cf4237873b0126 0x1cac58088690dfe 0x61439685430e72)) (q (w 0x143643289e088df 0x177232ac22d0519 0x281444d46ff8c12 0x114c2a4854d096e) (w 0x614396872b0892 0xe1c049846f1602 0x161441c8926903f 0x2c042cb85e11136))))) (q (q (q (q (w 0x207c1c3809308de 0x1cac2a684b70e6a 0x1cb42a487370bee 0x17dc3898731030a) (w 0x15242a687370e6a 0x150c39881850e5a 0x17820c2c1850e5a 0x168c2ef43878b46)) (q (w 0x86410f899b150e 0x18b454d872688df 0x3fc37e4713830a 0x20e62328864903f) (w 0x271a4cdc36f0e69 0x167c30a49bb81fa 0x27ee2cf861293c3 0x1684243856b0c21))) (q (q (w 0x16842ee872b1276 0x1cda502c72b1276 0x1ce4393853f155e 0x299e0c2862b0c5a) (w 0x1cbc3558af90e75 0x119422a84690126 0x24c53a4a778892 0xdb43978453126e)) (q (w 0x18c4393872b1366 0x61439e862f0e72 0xe841fd8ab69367 0x15b410c8a4c94fb) (w 0x1cec44d859f0c12 0x114c1ca872f14fa 0x26cc23f848710ca 0x1cd439b84b70742)))) (q (q (q (w 0x1c9c39c85410a7e 0x29dc39e86310c5e 0x614533873f0e56 0x1c9a25bc7310e5a) (w 0x123c36786331562 0x299c39f84b70956 0x26ce398872d030a 0x1cbc22080eb0289)) (q (w 0x2a1c1fa83fb0436 0x15b4237819b156e 0x165c2d186090e76 0x13c439b85dd0742) (w 0x26cc39c853f111e 0x123c395886508fe 0x299c39f84b70956 0x1ce2237c7310e5a))) (q (q (w 0x11bc39e862f14f2 0x12ac23f848f0d9e 0x1cc4533873f096e 0x1a1a237c1850e5a) (w 0x18ac39c83f10e26 0x151c4cd44b7830a 0x273439b47138e76 0x1c9436780ff0e26)) (q (w 0x185c1fd83110646 0xff422a83bb0e5e 0x18bc319873d0e4e 0x1b3404987390e76) (w 0x1cac2248391101e 0x12dc39f81850c36 0x1b3c4dd86868e27 0x18cc393813b0286))))))) (q (q (q (q (q (q (w 0x1cfc3898a050e72 0x11bc398872d096e 0xfc451544b7830a 0x1cf431787390a7e) (w 0x1cb423783d5096e 0x1ce2237c731030a 0x11bc31584b78a86 0x12da389c1850e7e)) (q (w 0x2894392c7270c66 0x1cc40c284550e5e 0x18bc25b472788de 0x1c9c39e846f096f) (w 0x27c42804727830a 0x219423787270e62 0x29ea280c72b0e26 0x14042cb85e10562))) (q (q (w 0x1cc40a086ab01fa 0x1c9c255848f0d9e 0x61423787250e26 0x140425b873c8a03) (w 0x1c5a25bc46f030a 0x1ce4317873d0a92 0xf641ee83e1094e 0x1cac2378713096e)) (q (w 0xf641fe4185830a 0x12de16085e488df 0x16b2280c1d90c25 0x1c962ef8713883e) (w 0x147a393c2670bbd 0x53a28fc5950b26 0x11122c9c029015a 0x17b43a6459586f2)))) (q (q (q (w 0x203e2fb87528e6f 0x79a4cdc1b905d9 0x115c22249b3834e 0x28961528758940b) (w 0x1d6a515c05102a1 0x17ac31b4a4d8612 0x299e1d0874c8c6f 0x18f253bc2010671)) (q (w 0xda2080c1010206 0x12ac081c48d0912 0xbd414f833694f3 0x29f62dc8aa894f7) (w 0x2a6e00a80110de1 0x1b42554c4870c2d 0x2936246848b149a 0x160a54dc00b1535))) (q (q (w 0x185a557c41f082e 0x105c2064ab18636 0x2a0620b8a80956f 0xbaa580c23f05d1) (w 0x166c2c24b0d848e 0x2bc1744b0f847e 0x16ec5594b1185da 0x2c4e1d0847a9567)) (q (w 0x2c5607e849b0255 0xf4a58bc1ad0a09 0x7a2040c3790102 0x29742ee4b1982ca) (w 0x250c583894c94bb 0x2c1e130824c9287 0x2c6e49282a507bd 0x9f258ec1ad0a11))))) (q (q (q (q (w 0x2ac0a94b1f8532 0x160c13082489643 0xe2c1c04b238b16 0x235a592c4470882) (w 0x189458f4b278396 0x2ca61048a54963f 0x1112595c17f0525 0x2cb61bc8939082e)) (q (w 0x1a2a267c4ad099d 0x8043764b2f8406 0x2cc613086128ddb 0x27f2599c16f0999) (w 0xe342224b358432 0x1bc0f44b37872a 0x98c19e82c69673 0x2bea163c5e112fe))) (q (q (w 0x6b416b4afb8c1a 0x143c33e86129677 0x184259ec2ed05d6 0x2b541754b3f8baa) (w 0x2d0630f833895ab 0x79416b81650ca9 0x8bc17e82d68cab 0xbf606288de845f)) (q (w 0x181a46fc1ff0671 0x226a5a1c6230c4a 0xe0a4f7c59713de 0x77c0084b45871a) (w 0x2d2617c8998968f 0x235a410c61f1041 0x15d202cc05900b6 0x188c312805b895e)))) (q (q (q (w 0x2d2e2cb89ae91af 0x97428b82df0491 0x14ac30886130766 0xd4c227889a969b) (w 0x16142c180b3169a 0x184a5a6caaf0b2e 0x96c4d0852d0632 0x2d342f0897f109e)) (q (w 0x16142c183530166 0x18ac4e44b4d8b2e 0x1e40358692969f 0x2abc22a889a96a3) (w 0x227644e818496a7 0x3045aac0790259 0x2d663198a7696af 0x2d6e06585c30861))) (q (q (w 0x23fe2e088ff0309 0x1d8c5aec0fb0db1 0x1dbc07d86e296bf 0x1d342e187c696c3) (w 0x1f544c686c896c7 0x2d9e319880496cb 0x12525b4c0530751 0xbb45b5c4ab0232)) (q (w 0x27925b6c84f03b6 0x2db40ef8317092a 0xe4c1b28363169a 0x6d429f8547129a) (w 0x178412d89a1109e 0x160c1a980b312fe 0x2db65a985dd0b0a 0x75c28b8b6905d9)))))) (q (q (q (q (q (w 0xea25b4c1b503b2 0x2db40ee85170092 0x25341b1854916d2 0x213c0da853f0a8e) (w 0x25fc2f0825b1342 0x16142c183530166 0x25341b2889b16a6 0x2d4e5a9853f0a8e)) (q (w 0x1dea4fac5ef13e9 0x2c3384b6980f2 0x82c0054b6d8022 0x82c4d04b6f841e) (w 0x2c37a4b71841e 0x2c3854b738022 0x545b94b758022 0x2dde1fd857696e7))) (q (q (w 0x2b7a5bcc419081d 0x5437b4b7b87ae 0x6bc0dc800b16fb 0x2c0088b7c96ff) (w 0x16144d6884496fb 0x2e0e1d0877e9703 0x2e163bf83fb0ef9 0x2bb25c3c26305d1)) (q (w 0x10642064b898632 0x16aa5c6c5871717 0x151429c4915922a 0x185430981c3077a) (w 0x96c5c34b8f90a2 0x66c0ca81f6970f 0x16a648a85a89723 0x13ea48ac65d0b09)))) (q (q (q (w 0x153c5924b93966e 0x2e5e2048b24972b 0xa525ccc3f51399 0x101c1b44b9b82fa) (w 0x2e762a084bc880f 0x165c3094b9f8a7e 0x2e8e1b687489743 0x6ec5d2c3bd0a71)) (q (w 0xba25d3c6150c26 0x16345444ba9862a 0xd8c1b284949513 0x2eb625685049757) (w 0x2ebe58680b10b0d 0x2e963098ba50c29 0x2ec622089e901b5 0x2ece1f383ed06d1))) (q (q (w 0x17845dac3951441 0xd945114bb78bbe 0x107e5db85ad083e 0xd0a511c1ed0519) (w 0x13c42b64bb98622 0x2ef643286169777 0x20aa5dfc49915bd 0x150427d482b8bf6)) (q (w 0xc543094bc18ada 0xb045dc4bc38b46 0xb1418d8144978b 0x12aa5e3c5e70c2a) (w 0x3144864bc99276 0x2f362d185dc9797 0x20aa5e7c8650c29 0xfec2bc4bd187f6))))) (q (q (q (q (w 0x2f5613185de97a7 0x177a5ebcb5103cd 0x2f5430c4bd98582 0xfbc1b44bd58b46) (w 0x2f6e20d895287df 0x103c56280090701 0x2f7e2278ab697bb 0x176c0d0839509f9)) (q (w 0x2f8627683688bb7 0x25409b804700c9 0x27f2032c363071e 0xc9c30c438f8562) (w 0xac41464be38922 0x150c2a684f897cb 0x1aa4225867897cf 0x2fae15885e497d3))) (q (q (w 0x15fc5f6c0b3049d 0xd9c1f94bef84c2 0xe843ff4bf186ca 0x2fd6130828c97e7) (w 0x23cc2208bef051d 0xe342944bf78562 0xc841a14bf9887e 0x2ac1274bfb8416)) (q (w 0x18a5fec293051a 0xfc45a840638782 0xe342f243c187c2 0x6e45904bff887e) (w 0x4ba600c2eb05da 0x3ec43d4c0380f2 0x301e07d82d8980b 0x1e43a44c0985fe)))) (q (q (q (w 0x303605d812e9817 0x197225dc3550975 0xd4c2c9465d86aa 0x2a0621c8a808b27) (w 0x2de257dc42315f5 0xd4c4a04b798162 0x303e3168a549283 0x8ba4d0c0151341)) (q (w 0x18ac31b422f8bde 0x2d6e24f8b5a8c6f 0x2e6a559c4971565 0x12644ab4b9b81b2) (w 0x2a9e24d8aa692af 0x29ca4f3c5ed13cd 0xe445164a738932 0x20de24d8836945b))) (q (q (w 0x5aa1b7c49906dd 0x127c4ef416b8b6e 0x2f7e1a98bde93bf 0x2ffa58bc5f9162d) (w 0x344184bff88b2 0x25c62f789709063 0x2ca2568c5f115a1 0x18a44c84b298c66)) (q (w 0x304631585fe9323 0x180a542c4a11509 0x18ac52a4c138c5a 0x125e24b847c94ab) (w 0x2be228fc4c10a3d 0x127c4c54af98936 0x2a8e24e8aa2893f 0x22a60ac4a10c4d)))))))) (q (q (q (q (q (q (q (w 0x382044c089000e 0x2682045c0df0012 0x17b455340df82c6 0x268622c89f081c3) (w 0x2eba553c5511729 0x18bc5684b95848e 0x2ebe31986ec95a3 0x1c7a4c8c5e91321)) (q (w 0x17ac51d4c178932 0x30662dc8aa49477 0x2a9260dc63307bd 0x75429c4aa58b76) (w 0x307e1328342983b 0x3086188830b0b5d 0xeaa611c8c113f9 0x16bc2c24c2580a6))) (q (q (w 0xc2460945af935a 0x309e14b88bc9827 0xd0a614c8c10685 0xd0a615c2a7063a) (w 0xff44794c2d854e 0x4c00b86f6985f 0x30ce12e828e9863 0x30d612780091165)) (q (w 0x30de3e2836d0fed 0xa4a61cc3810889 0x5fc5db4c3b804a 0x30fe058858a987b) (w 0x9145be81b102b5 0xa4a0d8cc31047a 0x13944054c31987a 0xfcc2554c418fee)))) (q (q (q (w 0x310e1b283670832 0x177a622c4df0b09 0xfec24b4c4789d6 0x177c130828e892f) (w 0x11fc5e8877e9893 0x4400a867897a3 0x16342c44c4b8016 0x313e20d8440989b)) (q (w 0x36a628c0a90215 0xe6401b4c538152 0x31561d583d28733 0xbaa62bc219071d) (w 0x25241754c598152 0x316e18581611176 0x2405488b30515 0x317e2928a5698bb))) (q (q (w 0xa3a488c21f1221 0x11fc4ab4c6181aa 0x31961218b8098c7 0x12f2633c4a90ad9) (w 0x28fc634c5af02f6 0x16a42ab4c6b8486 0x123449b4c6d8a62 0x291c0c98a3e98df)) (q (w 0x31ce03081de98e3 0x7dc63ac28305d1 0x31e6004810a98ef 0x2c008801502a9) (w 0x31f611c80de98f7 0x4463fc015029d 0x82c4fe4c8182c6 0x321620d85ac9907))))) (q (q (q (q (w 0x321e34f83d70f81 0x2002644c4af0af1 0x1fe2645c8050b1e 0x1f743df86e314e6) (w 0x12143f04c8d900a 0x16c3704c8f8dce 0x324e0f683429923 0xd0a45dc30b1176)) (q (w 0x42a64ac2c1041e 0x14e58882ed00a6 0x2ec264bc4231285 0x121431b4c998afe) (w 0x327618486369937 0xbc4176831718f9 0x12e625c8516993f 0x328610b821d18f9))) (q (q (w 0x18da651c24305d1 0xa41474ca585e6 0xa3a653c243147e 0x32a6014817918fa) (w 0x184a655c2650b09 0x2de430a4cad8b52 0xe2c4964b798cfa 0xe2e22084471106)) (q (w 0x16aa496c48f0215 0x2a465d28cad1522 0x4640854caf84ca 0x32ce2a58ba49963) (w 0x179261dc0271875 0x37265ac3930722 0x16b265bc45508d2 0xbc22d6c2430472)))) (q (q (q (w 0x2a41474cb98152 0x32b2173c24105ce 0xa3a65dca9103b2 0x5ec63e4cbd81ae) (w 0xd0a65fc28f0526 0x2a243014cc185be 0x1c945f54a8988f2 0x1792662c4f31987)) (q (w 0x31ea663c5df0e26 0x2f662ef8bd90576 0x332615582b518f5 0xbaa665c50f0385) (w 0x27644d74ccd862a 0x333e24d86ba93b3 0x2c00880150d51 0x10b6216812c99a3))) (q (q (w 0x54008800b0cf5 0x3356036883699a7 0x54266bc1af1621 0x16ba66cc0150016) (w 0x336e15882ad18f6 0x54008800b0e05 0x1eec0b7874899bb 0x338607d86dc99bf)) (q (w 0x28ca671c12b106e 0x2c5a672c5b9095e 0x12942f24ce7895e 0x159c2b1861719d3) (w 0x2cec6694ceb8686 0x17d42a2853f150e 0xc445b982f30466 0x31ec06f888b16da)))))) (q (q (q (q (q (w 0x33ac18e8321002a 0x2a1c1468a9a950f 0x37c00a800b029e 0xc7419081630022) (w 0x1ac0f44a8799d6 0x33be2cb85de99db 0x33c62fc81ad0a0d 0x230a679c5f905b5)) (q (w 0x263435f48c38bea 0x33860828ce099eb 0x177c2f2860b18cd 0x33ac543821f09e6) (w 0x184a633c33d150f 0x129c2b64ceb8bae 0x319c67586170682 0x18245e44c67950e))) (q (q (w 0x14bc1fe85dd0b42 0xb04633853102c6 0x2f3a675ca870576 0x33ac2eb84f1067a) (w 0xaec633853102c6 0x1a42543ca870582 0xc4417446918742 0x17040b78902979f)) (q (w 0x319e18886129207 0x31ca675c5450309 0x1bc3e04c73838e 0x17d42f8876c99ef) (w 0x33ee2e087f299f3 0x33f606580c10d71 0x33fe3a081ad0ea5 0x1b4a673cce70fb1)))) (q (q (q (w 0x30c3b24d0181fa 0x30c3a54d038d5e 0x1d22682ccfd0d5a 0x6256fc75315be) (w 0x2c3324d078022 0x612684c011002a 0x545b64d0b946a 0x343603588fa96db)) (q (w 0x2c52687c68b0ed6 0x344e3698d1180d6 0x34560d6806b0d35 0x27ca225c44b15f1) (w 0x5bc3fa4d17845a 0x6b44094d198eb2 0xf3625083cc9a37 0x287268ec0cb04fd))) (q (q (w 0x80419a4d1f81f6 0x132c2c689589a43 0x2b324acc5cd0cfe 0xdb41e64d23847e) (w 0x349e0b782fc9a4b 0x542694c299066d 0x12da695c0cf01a6 0x1e40f44d2d89de)) (q (w 0x34c6035812c9a5f 0x1f424a3c3fb128d 0x2d1a699c5bd0b86 0x1e1269ac04d0086) (w 0x89248ec91d101a 0x18c440142258336 0xd845144d378c66 0x328a69cc35506a6))))) (q (q (q (q (w 0x337269dc30d0366 0x161a69ec2bd058a 0x2ac2204d3f8486 0x197428a81c29a83) (w 0x35161b683ca9a87 0x11ea49ec1611279 0x34140944d478bf6 0x352e035812a9a93)) (q (w 0x740ba4d4d820a 0x193c0bac1e503ce 0xa5c19a464f8c72 0x306a6a8ca3f1a9f) (w 0x4143e34d53852e 0x355e23485e09aab 0x356617d862d066d 0x1d2c6adcd290d71))) (q (q (w 0x227c31689c89abb 0x357e2a587cc9393 0xb626b0c96b0f8d 0x2722091c90d0246) (w 0x1df43a587cb0b82 0x358e1d085029393 0x48a4e4c54f1391 0x1d92091c6270466)) (q (w 0x9bc09449c99392 0x26b4206426f85b2 0x2e643e64d658b16 0x1ed432e854b0b16) (w 0x227c08285ef0aa2 0xafc3244b998f8e 0x2e665cc87649acf 0x35826b4cc070db5)))) (q (q (q (w 0x4cc6a44d6b8bde 0x4146b582ff0db6 0x1d2c11987c7113e 0x19c0b281f69ad7) (w 0x1d946b587d09adb 0x17825ccc9c91732 0x326a6b5c59b0576 0x17bc6044c9b85fe)) (q (w 0x35c645887c69adf 0x35c26b9c83b0c4d 0x27243b281331a0a 0x272460486da9393) (w 0x2e6411687650bde 0xc9419386489393 0x1f5450a88e29733 0x35c63be86331392))) (q (q (w 0x24526bac5fb0f8d 0xbcc3c98d710c16 0x15143e789c90faa 0x35c430689149ae3) (w 0x35c64e487d50f26 0x21cc2a7892b0f95 0x16342cb87d31076 0x18cc4e487d50c2a)) (q (w 0x35ca6bbc77d0f9e 0x35ce3be86331742 0x17ec6b986091229 0x1f3c6bb87c7113e) (w 0x1d943c98d710a8a 0x12f26b8c9c90faa 0x18c43134d738a56 0x35e6319833a9aef))))))) (q (q (q (q (q (q (w 0xff26bdc8690955 0x17d46b04d7d8a5e 0x1d943a587d10466 0x12bc2a787ca9ac3) (w 0x13cc23185e49aff 0x1f3a6c0c2c50a5e 0x75430b4d838a8a 0x360429886489b0b)) (q (w 0x17d46034d818f26 0xbe43a587d10466 0xbe46034d878efa 0x17d43be81350db6) (w 0x1d2c6b887d10466 0x238c3be4c078eca 0x160c2778d7291c7 0x25fc0598cef08c6))) (q (q (w 0xc945cc8249058a 0x238c2cb8a150c2a 0x301c3ea87931ac2 0x76c19444639392) (w 0x238c2cb8a150c2a 0x1f5423186db1b0e 0xca63b289c9180e 0xca430d81351ad1)) (q (w 0xca6603822d0eca 0x48430c813100c5 0x2bc053816104c2 0x946128824b001e) (w 0x4c4031c1dd00c5 0x3c05780a70242 0x185c2be8bef1646 0xbe436d82510c2a)))) (q (q (q (w 0x1d94603832905e6 0x7763be89c90faa 0x8b41198d710fa1 0x9f2128c74b0eca) (w 0x341414c8d5d0c3a 0x2432194c6b90e96 0x18a231c7d11a66 0x2bc05381210272)) (q (w 0x15f45f78b23001e 0x1f546b886150c2e 0xca417c86db05e6 0x272412881dd0efa) (w 0x341414c84630eca 0x1d2c3b281dd0d72 0x17ec4b540638efa 0x123c36d41dd8f8e))) (q (q (w 0x1df40ee82f90653 0x1f543b2825100c6 0x165c30a40639392 0x946433862683bb) (w 0x3522199c2990665 0x50435c44638282 0x227c2314867853a 0x1d9409d86db01f6)) (q (w 0x227c6a4406380c6 0x238e1008c0e88c7 0x9ba486c5410f9d 0x17bc3a583371aaa) (w 0x1f543be82fb0c5a 0x9fa137c89f0eca 0x8cc16b496b9a0a 0x17042a387ca9393))))) (q (q (q (q (w 0xbfc09d86da9733 0x301e6aa85ef05b6 0x6ac0b681670461 0x14fc3e741a98352) (w 0x1f342f786270c56 0x1f541378c07035a 0x6ae031872f0eca 0x6aa5cccb990e95)) (q (w 0x6b43e68b99113e 0x9bc3ea872f180e 0x2cea0d5c76500c6 0x2d3444587cd045a) (w 0x2e6603c81ea84df 0x6b40f282011219 0x1f2c13784b50f9a 0x243625a8b4c84df))) (q (q (w 0x2f62603c16f0cfd 0x25dc38b4bd989de 0x18f26aec36506ce 0x922038c07500e2) (w 0x227c313463d8166 0x1f4c3be86311ac3 0x11242554d699076 0x20ec4b5874a9ae3)) (q (w 0x15043e5496b8282 0x18bc3e7896b02de 0x1d2c41d87d31ac2 0x18c397874b10ce) (w 0x1f32433cd690fa6 0x25ae16e81ad0a7e 0x177427184cb04dd 0x1d2c6ad859708d2)))) (q (q (q (w 0xbe419481dc9ab7 0x6a416d432985e6 0x1c143e487911ab6 0x12b41948d550e96) (w 0x9ba0d4c22d1116 0x1d2c0d485c104ee 0x13c450c41a98652 0x355c15e85dd1b02)) (q (w 0x35242cb879308d2 0x6a430f86330f9e 0x355419482d91aaa 0x2c7c31341a98efa) (w 0x1b6c09a86b91a0a 0x1d2c119812305f2 0x1f3c6aa896a8247 0x1d2c11981230c66))) (q (q (w 0x4d46c386da8247 0x34cc09182990d72 0x1d2c3b281a90fa2 0x219c0d580630e5e) (w 0x1ac09241238efa 0x4940a18694824b 0x4966aa81411a0a 0x6a62a384bb09c1)) (q (w 0x48a0d5c2f31185 0x18c3978765024a 0x351a031c7651aea 0xad432441238742) (w 0xfa41f741258556 0xb5c04f84e684df 0x238c397427785b6 0x2edc130841e8653)))))) (q (q (q (q (q (w 0x994131861287df 0x219e45a862689cf 0x63a461c5b10fa1 0x63e3268cef072a) (w 0x168c27c83950bc1 0x12d456748e395ce 0x148e339852292d7 0x1792339cd5d1135)) (q (w 0x11ae15b84ed08d6 0x2c7e12e82630519 0x1ed46a3c079106d 0x355609c86949a93) (w 0xbe436d4d5b9a9a 0xff4092888e9abb 0x4963c9852f0a62 0x9424f7cb9d13dd))) (q (q (w 0x14fc4f74251906a 0x165c3c9867293df 0x2e760bb8bfc8ce7 0x35860f4816517f9) (w 0x1ae419c81351ab9 0x357610083df054a 0x33ca6b4c54104a1 0x1f34679c1ad020a)) (q (w 0xbec2a2853f0e5e 0x303c1048d549ae7 0x1f3428d89710db6 0x35cc3e7862d0a96) (w 0x1f1c6b987cf0652 0xca63be87650faa 0x4b40b280bb0525 0x17ec2a18d689aab)))) (q (q (q (w 0x1f4c31887650f8e 0x153c2a882509ad3 0x18c4128c7c70bf6 0x18c46ae4d738fa6) (w 0x1f3c6b9872f0fa6 0x35763b2877d1ad2 0x19cc3e5863310cd 0x19742a7854b0f9e)) (q (w 0x219e3e385fb0a8a 0xe840d688eb0fa1 0x1ed43e587cd13de 0x150c2a0853f024a) (w 0x1f1c2fd832900c6 0x18cc19c41258eca 0xbe46ad86da93df 0x1cbc09287cf13de))) (q (q (w 0x1df43b28d5d10ce 0x1d92092c7c70652 0x1df43e9863104a2 0x1f3c2a08abe84a3) (w 0x18c4128872f0402 0x1f1c2fd877d0fa6 0x132a128c1250eca 0x15742ac83c91ada)) (q (w 0x35fc47581a70a06 0x1f343e888b50742 0x1f3c33987cb0f6a 0x19742a785510a96) (w 0x15660fc87c70a8a 0x8043e785431a91 0x49412885590e5e 0x1df43b287c70bf6))))) (q (q (q (q (w 0xcda092c89f0652 0x17b43ed42518536 0x17a43ef43298bd6 0x16d42dd88068ab3) (w 0x19ce52582368abb 0x277a433c1ff11f9 0x6e456d48eb80d6 0x292e05d8ab293df)) (q (w 0xcb255fc109193d 0x2b6e17582f103a6 0x252544c5ed1511 0xd2c21a48e591ca) (w 0x27c3394c9f868e 0x1ac34b409f8296 0x35262f686028ce7 0x1fea2acc5ed0ab1))) (q (q (w 0x1b626adc5eb0bd2 0x16045a94d5d8612 0x170c50f4d698afe 0x35ce27b85e49adb) (w 0x35d640485f30fc5 0x4b26bfc5ed0efd 0x1a0a6c0c18516d2 0x19cc4ef4d8781fa)) (q (w 0x277c03586829b13 0x1d326c4cd890e36 0x36364c28d8b962a 0x16b22acc5591ae9) (w 0x2bec2f04d758846 0x170c2df87509b1f 0x23a451286ac9b23 0x23a449086b0944b)))) (q (q (q (w 0x58c0088cd891d3 0x168c15e85e09243 0x1d0c475868c99b3 0x364e2cb889a91d7) (w 0x165c445897f18f5 0x54008810a9b2b 0x17cc2fb87fa9b2f 0x287e14d8a1e9b33)) (q (w 0x2c426cdc29b07bd 0x1f026cec00f0386 0x1ef26cfc7bd0be2 0x8aa6d0c7b70bee) (w 0x53c146422b83fe 0x1dec037868c9b47 0x369e03c8b149b4b 0x2c5436a4da98dc6))) (q (q (w 0x1b8c18488049b57 0x36be025810a9b5b 0x36c637180fd0fb9 0xcda6d9c29b1179) (w 0x305c3704db58602 0x36e658a87e09b6f 0x36ee1768b110215 0x18d631a8db50c71)) (q (w 0x36d63ca8c170f41 0x1e46dccdb90dcd 0x36fe58c82929b7b 0x2cca6e0cb150dcd) (w 0x3ec3424b3386da 0x4b405d8dbe9b87 0x1b926e3cb511b8b 0x1ac6e24dc98b76)))))))))) (q (q (q (q (q (q (w 0x372e2f787e29b8b 0x20da6e6c17b17f9 0x20cc3134dcf80d6 0x130c25f85ca9ba3) (w 0x130e2978b3e897f 0xcec0b282970525 0x16dc3734b3f83d2 0x20dc3bf4dd38da2)) (q (w 0x17926eac75d16d2 0x32c3a64dd789d6 0x6340f24dd98f8e 0x37760bd8a3e9bb7) (w 0x1a543e38d110db5 0x1f6c2f887de9bbf 0x31f44f94d999b32 0x378e2ac86269bc3))) (q (q (w 0x36b263cc00718f1 0x33321efc33707be 0x341a6f2c01118fa 0x202a683c00b002a) (w 0x1d026f3c6e70612 0x16842f04de9820a 0x37b60ff8d1a9bd7 0x1d9a6d1c1531b45)) (q (w 0x372a689c68b1a26 0x4143f04dcb8bf6 0x23c647887fc9bdf 0x1f02138c2711a5d) (w 0xc641d74df18b62 0x366e3188d9a9be7 0xbaa50fc5b5143d 0x6b432a4df594d6)))) (q (q (q (w 0x2a5654a82d88cab 0x1f4a6fbc5ad0bc1 0x30422aec55d1186 0x73423c48c38a36) (w 0x166c2f041cd88f6 0x17dc3ff4c11857a 0x1fe2194c3290fc6 0x203c3a64df9930e)) (q (w 0x37ee11f82ea901f 0x37f600980170cc9 0x37fe40285ed0fb9 0x38063de851b0f7d) (w 0x1f524eec9dd0fb9 0x17043a5487590ea 0x19da701cd910f96 0x3816008800b002a))) (q (q (w 0xc9e193832516e5 0x22d43e585bb0fe5 0x37266e486da916b 0x4400580150ce9) (w 0x1614059884e9c0f 0x13cc677484f8b06 0x32262dd8c889c13 0x1dfa42cc8590da9)) (q (w 0x2c41754e0b8bee 0x35fe6bf878a9c1b 0x177a707c8870c4d 0x17cc3bf4e118b36) (w 0x2f4e2578bd29c27 0x248270ac1f91a5d 0x16e43a84e1783a2 0x33ec3ab4e198b7a))))) (q (q (q (q (w 0x5bc4694cfb9c32 0x1dc42fc87fa9c37 0x87c06f4cf999f2 0x1f3270ec3111522) (w 0x7a270fc7d10be2 0xc846364e2196a2 0x38962f887fe9c47 0x3592713c3a11509)) (q (w 0x1a6a714c0df002a 0x1a4a715c76d1a9a 0x20f43134d4d9a9a 0x1fe449587fc9c5b) (w 0x24ac3b94e2f8fde 0x31ea495c76b0ede 0x1d32718c321063a 0x2e92719c7e10b6e))) (q (q (w 0x1f8271ac161063a 0x1f6271bc7fd0bee 0x110a71cc7ef0bee 0x2c5436c44438af6) (w 0x38f606f8d649c77 0x1db271fc2670b09 0x3ec4e34e418bde 0x17e42f587749c87)) (q (w 0x1dbc0d687f89c8b 0x1d6c2db880a9c8f 0x392e72186a09c93 0x39360af8161044d) (w 0x1dba727c0790ec5 0x16e43f74b2f965e 0x1efc10186929ca3 0x1b4c58a87669ca7)))) (q (q (q (w 0x217e6e5885e9cab 0x372e34e8b61138d 0x395e2fa85ef1011 0x395c3ba85e90ee1) (w 0x39662f686969caf 0x1a8a72dc5ed0fb1 0x16d43e14e599cb2 0x1a2c07d86829cbb)) (q (w 0x4aa72fcb610406 0x25bc3b24e6196a2 0x38ae71587da92df 0xd0a39bc7370eb5) (w 0x17ec3b84e638432 0x17d43ef4e658be6 0x1aba732ce650ece 0x200a733c6bb0bf6))) (q (q (w 0x1afa734c7550b6e 0x1b12735c6ad0b82 0x1d02736c6bb0be6 0x4b2737c74d0bf6) (w 0x31ec71e46738ce6 0x545ba4e3d802a 0x39c6628828e96eb 0x1fc2739cb5f0251)) (q (w 0x1e424f4e7586da 0x39e62ae86269cef 0x1f72589c5f71625 0xaac1c34e7b9a8e) (w 0x39fe4908bce9cfb 0x1ac3454e8198fa 0x2d440964e83825a 0x3a1e0618d309d0b)))))) (q (w 0x2d7e35b8b5f1319 0x1a02744cd031d05 0x3a2e095898d00d6 0x1f1a6a5cd4b0d29) (w 0x330a746c6bb093e 0x57c0c9819d147e 0x3f436c4e8f855a 0x3a46096812900f2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(41,914334090999971996),(44,16616688715103144019930474951534026758),(45,36876591452328371157786674),(49,117660227911766),(50,4219238909606520932819894937985166),(52,3800452661534907310087),(56,14942159963120948363279),(64,7933036814230610911367),(65,4868362675143939162794154221756555),(68,113261375783055),(69,117659959230615),(73,133604085973038),(79,282270278373146871828672757766),(92,116560246309013),(111,98968060395688),(112,68725584314397),(115,28413040641703266052349966),(128,14942272563556993163270),(129,121509458231453),(134,12483526811),(135,105558351282222),(145,32342234076958386618327066),(146,117660630597718),(166,194621209395299),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,873793445264703622),(177,107214464712872),(181,544992186337779753),(185,10847144907794660253702),(186,88859811120687052400967720),(193,819750800968704134),(194,11677712430),(195,1035927981531652230),(199,76473745663680668939780273),(212,1089998668676251814),(213,851243555451494426),(216,4929100957977402469016370397888576),(223,837765199746654346),(224,1053944579064430763),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(230,166076904738331099237004008921442000519174),(231,9335174029561080512725),(238,1139547611231649980),(274,8855301948225745174700),(276,1080969475564880016),(277,355820107844632593),(279,562982392705753130),(280,16616688732438838669006218255830958086),(282,11289920813158069854226),(283,11289920815357093109778),(292,837769598330101906),(293,1089973376620331187),(294,1089971177462849682),(295,1089973376486105234),(296,576527277119471671),(299,37178785752499914044407826),(310,316949224417054769037235871783),(311,1085484072456175761),(312,4390680905253208326191),(315,20273039378020927273554197639621591080),(337,1427417854162601737376701989169079187713523746),(355,9187577545776375971992),(371,6936818046012461760659),(382,4464643538426188316697),(403,9334903783892463099962),(404,16913350779),(409,292766964819296281),(429,2028466291749516060052333485178886),(439,4243215057748501389391),(445,1040450275608019079),(446,1035945575865450695),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(451,1139547609419415733),(453,995413729243398294),(455,9187347846252058771629),(460,1049431082355728518),(463,1121529912375042229),(465,47832715468825),(468,113263389532298),(469,128656552321162),(471,8966176069101918019757),(479,8154384215269987958920),(480,132505177284623),(486,43435675926542),(493,954878033860771985),(495,76171181775508933567774767),(503,623997044361407791257462661287),(507,119310703411353),(508,1139544862049927341),(510,136903761952962),(511,9187564044322335940742),(512,12470512451469814947858),(513,12470512453668838203410),(515,7933050323380091764883),(517,133055269994707),(518,117661972979858),(519,133055135768722),(520,133055269986450),(527,623997044361407791257462669479),(534,535980038542647310),(545,74055672591451736891768982),(549,544998782938046489),(551,1121515618656944322),(557,977399330331181209),(561,117659959230490),(565,1121523314298642585),(567,1121515618254315714),(569,101713416036412),(584,1139532215182966941),(587,4501523517975896342554),(591,5838675982),(600,194621209362531),(601,118211795427475),(603,1121523865061171369),(604,1090000867967975594),(605,16242262243),(606,15705358563),(607,576527280676577368),(609,76473745654669620723523789),(612,74051429380895937810751580),(615,1022381993511927846),(627,139104060121269),(628,75264118741673954950840514),(640,1139544858761240749),(646,76473708765686171906408642),(655,2535600817311215543840439949131810),(656,563016478237106201),(657,2515296122368525333366585419956258),(659,869295345343209638),(660,69521204589670402503540930),(669,1135037413930541228),(670,1094478076094898330),(683,1139544862318100653),(684,16913416315),(686,136355683942519),(696,131949650640955),(713,116009685147786),(714,972895730904776839),(724,9150688575525389566132),(726,9298262511619103187123),(727,9298276039463032750258),(738,123314861355260900778098742),(743,38690090871222504912248857),(749,131957033476281),(771,36876591452328371157786706),(794,1427383816620177716956048689197448600158814214),(795,563012083009683516),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,950361788171845811),(799,15089733908562725388294),(800,15089887040847405711394),(802,14499591230488700059682),(803,118479158076802384079274038),(804,963869287847886934),(805,3187043),(806,1139547611231617208),(807,16949685320931284596141119062757670946),(809,3350823),(810,455617247314754782582188408879),(813,80273610948675),(814,1859759),(815,9187577545772281372720),(817,12507189738243388162054),(818,1035908187906162790),(819,3219811),(820,1139544861915447469),(821,3285347),(822,3285357),(823,1040450275608510665),(824,1089951383434608754),(825,648570029428039702),(826,1080944184179867760),(827,702641815480746012),(828,1116972981198831736),(829,1053922586415644778),(830,136355885244595),(831,544971292731129894),(834,5838921754),(840,481935743771074619),(852,684627416971264024),(870,1139543211440218306),(886,4722875425365357355033),(888,819735405792378934),(890,837749804301860922),(891,864771402066083904),(894,4243165518152532975642),(895,9335174027911947329752),(897,927821796849270862),(899,7121285487298574753916),(901,80273610948698),(903,118761216123083),(905,1135041812513890484),(907,626472924366164548418442690754),(909,50033617985565),(911,576525630670880859),(912,1135006073687965820),(914,76171514204269013099806900),(915,1121523863249158325),(923,138550679920694),(1030,864786795631353905),(1031,128655075270710),(1032,69521167687175055829696706),(1033,26391433527313),(1034,576496490189807633),(1035,4353895526037841174575),(1036,51683153895446),(1037,103366643826715),(1038,576522879072927761),(1039,4243165518152532975645),(1040,544987786076618777),(1041,126456320278555),(1042,576525629798441019),(1043,69519986937908557633470598),(1044,576527830633734238),(1045,3468402267056396263453),(1046,752166015937077346),(1047,101167352135703),(1048,968386083359498375),(1049,15704998011),(1050,136354878636151),(1051,6107389966),(1052,1139547609755230402),(1053,136353804632183),(1054,136354878374007),(1055,8855198355534348337206),(1056,481917598943272974),(1057,8965991420966902775942),(1058,1135043461982617785),(1059,508942495175229478),(1060,118211527385238),(1061,4464621029226829250616),(1062,51680737697806),(1063,9003105606937009922230),(1064,139104596893867),(1065,576529476142719032),(1066,1121523864993988761),(1067,1139547611231568050),(1068,7084400972808057208860),(1069,1117010367815278650),(1070,963850593868234838),(1071,16912957563),(1072,707150362641645626),(1073,1134987379708313724),(1074,139103053611202),(1075,4722911454162376318993),(1076,116562259992770),(1077,954878032853188672),(1078,806211407535628314),(1079,1117005969500332110),(1080,963875885588340800),(1081,9150548936445525671993),(1082,1135024766056366199),(1083,1121530462063755417),(1084,9187573042176412975271),(1085,4612167936026263920666),(1086,869297544769192109),(1087,1139516821147631770),(1088,846779546229497995),(1089,14430003350),(1090,1117025761380720704),(1091,1116998272918937664),(1092,1085473625686343855),(1093,1139547611231699122),(1094,136352327803005),(1095,9335174030109896622264),(1096,6604483882421530288210),(1097,1117010363989803073),(1098,1139547611231748312),(1099,136352327802993),(1100,136904768676024),(1101,1099011914909532372),(1102,13825851438),(1103,1753183),(1104,1089997560506671187),(1105,1134992872366907451),(1106,576529479699947614),(1107,8486340029205837258813),(1108,972895730502123655),(1109,16643981407),(1110,783706608773414958),(1111,972895731307430035),(1112,6107389974),(1113,1035923583082487942),(1114,133056343752823),(1115,1035913683047768091),(1116,1035930179346415643),(1117,58337570707452373950128295),(1118,68723839270941),(1119,37783433350428745716178970),(1120,1116994424628682904),(1121,4612235521361185693788),(1122,1035927975893524519),(1123,38690238463189494776291420),(1124,6604483882421530288226),(1125,97309933518862),(1126,37782879894063338901184538),(1127,102816753819802),(1128,38690238463185095320100893),(1129,481917598876090382),(1130,1135043461982617789),(1131,4280162597888548659250),(1132,97309933486094),(1133,576529476142628893),(1134,9039481125597648617532),(1135,576496490458243089),(1136,1053944579265749130),(1137,626472924366146514227314466984),(1138,515026885143185120322344460348),(1139,103912439291960),(1140,1116998270905163831),(1141,7084369458607325446191),(1142,5111763965556690314089785361506460),(1143,76171218835662161023672476),(1144,9150639005139001606187),(1145,1121530462130938039),(1146,463901001343385614),(1147,8154037410059590205548),(1148,38690238463189493366611997),(1149,463901001410535438),(1150,576527277119430704),(1151,6419930860093348175922),(1152,576496490391207965),(1153,4243215040154167599151),(1154,1139544862318485724),(1155,508932599234830350),(1156,1117027414004408500),(1157,531455546046693401),(1158,9335174031210683621558),(1159,139104060407989),(1160,1085473625686335657),(1161,806209208243904550),(1162,1099011912761753775),(1163,132505916866767),(1164,1139544860908855483),(1165,783705505234690097),(1166,8855301942176215605295),(1167,9039481123398356893752),(1168,98967590625448),(1169,968389382498779286),(1170,12885680192),(1171,118211393167510),(1172,7084252354570109820987),(1173,5030631862444568640833098671931448),(1174,1139532212162674826),(1175,936862535503896711),(1176,972895728220422279),(1177,972895731106144403),(1178,1103501219409182857),(1179,119311441690818),(1180,968389382498336903),(1181,132505379938498),(1182,1116998273120706712),(1183,7084387452663326171179),(1184,121510196502728),(1185,623997044361407791259610415304),(1186,4353900032388126662703),(1187,302093037177474007727421743159),(1188,1053937981860438171),(1189,7084382990303103352984),(1190,9187577558973267247304),(1191,1022384192871030858),(1192,8486326530506415587462),(1193,972895731106586831),(1194,136355885326525),(1195,481935743771074589),(1196,40377896820013243709394736621514317862),(1197,1094477526070509718),(1198,508932598966394894),(1199,64682844520629929244934158),(1200,1094477526070542490),(1201,869297544030929050),(1202,9039481125597648486460),(1203,616564265231226994714391314492),(1204,9335169527061367455961),(1205,9335147005214604058805),(1206,977398780709625990),(1207,963872585308356635),(1208,4722929492202801815581),(1209,1121530462131003561),(1210,100616656593031),(1211,133605831188693),(1212,67624327675960),(1213,1121530462063894697),(1214,37782879889577884168896591),(1215,136905573990569),(1216,118211594494102),(1217,819734300642893839),(1218,819750799357165583),(1219,131949650641003),(1220,1080982672120594589),(1221,51682885181454),(1222,5838684185),(1223,1094498968359362743),(1224,68727597850718),(1225,837771247530205330),(1226,136903627784342),(1227,1121530463808848081),(1228,66524816048184),(1229,846779546028163211),(1230,549504033309311041),(1231,563012083009732682),(1232,1121529362552316105),(1233,4501487493027436552234),(1234,134702725243050),(1235,1121502422705299632),(1236,51681006166038),(1237,1040449725517127830),(1238,133605831123122),(1239,1099011914909311159),(1240,1121530462131069129),(1241,94011465785358),(1242,1139531666299707580),(1243,51682348285969),(1244,950360688727310483),(1245,50033080901649),(1246,50033618018329),(1247,8966176068551893532811),(1248,1035925232752582790),(1249,50033617772569),(1250,10402586649),(1251,5301813265),(1252,4501523500931586908202),(1253,6825871834553210798184),(1254,36876185524866361928048666),(1255,66524816048153),(1256,544997684231815238),(1257,1139544862318362829),(1258,9187577559523492823249),(1259,623996742240588306150480822446),(1260,73450582312183786861117594),(1261,1035943925054292115),(1262,8855013684860284698718),(1263,5838921742),(1264,1139544311153000629),(1265,9187577558973267239112),(1266,136903963369680),(1267,562999985160208413),(1268,118761685926023),(1269,1040450275608289415),(1270,94018714427538),(1271,846779546028187787),(1272,1089989871509561545),(1273,8486331036855090659496),(1274,562985691509047338),(1275,4501428942933745877051),(1276,1094493471136735379),(1277,1139544312226742453),(1278,869297544769175725),(1279,15906570445),(1280,1121529914053157077),(1281,563014832325640257),(1282,118210788794518),(1283,70377133752411),(1284,1121529913046393045),(1285,1121529913046130869),(1286,1121530463808970968),(1287,9187564034979104710865),(1288,5719040153687721467986),(1289,1121502422369616022),(1290,1139547611231781084),(1291,139104530301141),(1292,1139544861982654658),(1293,576527828821663799),(1294,51680737706009),(1295,544983388030165042),(1296,1080992019110232231),(1297,6789226075725338370219),(1298,1116992773347090489),(1299,1121529911972389045),(1300,9298276039463033012434),(1301,873792346357121158),(1302,133055337078985),(1303,1040450275608510671),(1304,544999334170386520),(1305,4353900032388126924879),(1306,11677720622),(1307,3468402267055859392541),(1308,70376663900251),(1309,563014832191529054),(1310,6936818042713121456274),(1311,1094477526137757862),(1312,4612194984015730270287),(1313,36876185524866912287866959),(1314,73450877460088965743984778),(1315,73450729886136926427529384),(1316,8633918497494601515146),(1317,680106771759169623),(1318,8154384218563153469494),(1319,6420115526371244515388),(1320,576527829425700919),(1321,851282596369686674),(1322,563012080190840880),(1323,1139540462862344379),(1324,1022385842474016842),(1325,576525630670880827),(1326,9298280542513307295960),(1327,9335151511563212128460),(1328,9298280542513911234761),(1329,1094477525197996179),(1330,423386197688295449),(1331,819713961355730998),(1332,133055471313042),(1333,10402586679),(1334,76473561182725833756418252),(1335,1089998117913944265),(1336,9187573055923462799573),(1337,563008783400951837),(1338,9335169527061703000269),(1339,576522879072960559),(1340,972891882144678045),(1341,576496490391183385),(1342,576523981135003707),(1343,828762948696940713),(1344,14564352151),(1345,106994436554917855330123818),(1346,62127709175825),(1347,139104932995265),(1348,4929066279031579845472555744329754),(1349,134156726722611),(1350,1067477914444718154),(1351,1139544860908806301),(1352,626472622208523650349258932396),(1353,118761685827607),(1354,55617339760076063580045335),(1355,9039454100151123853394),(1356,51683153649678),(1357,819754099772031030),(1358,549472143847800861),(1359,72845750593610632733982914),(1360,4612231017211802476632),(1361,391856600035541009),(1362,576523981403439191),(1363,968389380350853254),(1364,139104060350652),(1365,423388394698227726),(1366,3948026620171965292614),(1367,133605831155925),(1368,1139540462862295197),(1369,517963990832963606),(1370,103366643630131),(1371,119311374639250),(1372,118211594076231),(1373,76171514204260216671240372),(1374,7383104141735320859482716518301739),(1375,6899906535768945041547),(1376,63775338472162517446254671),(1377,7785075489943191248970),(1378,1089989871509602502),(1379,7785075489943191248922),(1380,8929273589150286250185),(1381,1139544311555875029),(1382,1139544311555596466),(1383,1139544311555612853),(1384,4612231017211802509404),(1385,1103448436743397464),(1386,76473192009122789901680778),(1387,1139516821147566234),(1388,7933054826979652026503),(1389,76169411027718040785748122),(1390,1058449279075721355),(1391,579418204780306353283685335054),(1392,1121523865061171353),(1393,9187518998982964994201),(1394,574474002033400409435051335854),(1395,1139547610493149365),(1396,1139539913106481325),(1397,1139547609687875765),(1398,8929070911221921120426),(1399,626471715514145429128184512692),(1400,8966090515553747280019),(1401,73449401725068866288173190),(1402,9298280542512233455817),(1403,842273746773524627),(1404,517963990832963609),(1405,134706416558269),(1406,1121523865061089449),(1407,1121523315305275561),(1408,1094478076094881962),(1409,8154159005598382514258),(1410,136903627743435),(1411,1103514961828012178),(1412,38690238463189493299511325),(1413,1139531665762648237),(1414,1094478076094660755),(1415,1121529913046163637),(1416,103366643761299),(1417,3948026620722459303962),(1418,6107144206),(1419,486447590205251631),(1420,91812442529806),(1421,58033162252982753725636633),(1422,4501487493026295537711),(1423,103916131229862),(1424,873796744135131270),(1425,8966135548799832473746),(1426,8486470663288824971398),(1427,16616688737389691836617105506075492358),(1428,563012080190840849),(1429,1040432681274695830),(1430,968391031765778567),(1431,8855274904080005603375),(1432,1139540460714762419),(1433,35667149065317487917588527),(1434,1085473625619234989),(1435,128107534688406),(1436,355810761995763729),(1437,4501487472134567903279),(1438,76473708734147778764562586),(1439,55313890847087887261229070),(1440,52231164887088),(1441,4280162597888548659282),(1442,1049465171377447046),(1443,584364524697841970863217410187),(1444,544971292999614493),(1445,9335174031210079281335),(1446,9335174031210683580598),(1447,563014832191422523),(1448,113259361722383),(1449,9187577560622870315190),(1450,51682348490774),(1451,423381799373496345),(1452,62126769537071),(1453,48384350765111),(1454,927827290380263451),(1455,7600896313671134404686),(1456,1080966175620202523),(1457,117659958960218),(1458,1135024764043100186),(1459,1135039056150757441),(1460,927847080649941007),(1461,9298131907231318900891),(1462,1089970077414260850),(1463,869293696008708231),(1464,58640023505268317957251218),(1465,837768498281513018),(1466,98967590600794),(1467,36876591452328370083913778),(1468,76473708765672976156090523),(1469,34156102430733446083125262),(1470,864790096045736000),(1471,58035339234529919429312576),(1472,9298276039463032791218),(1473,864749957629435968),(1474,963875881091752000),(1475,102816753819818),(1476,76473487157030168680571050),(1477,121510397894802),(1478,9003105604190109843602),(1479,9335151508261589835914),(1480,833262149740863630),(1481,9150634525731381903510),(1482,1099011912359174291),(1483,73450730012249808406995078),(1484,43433863757862),(1485,968374537145409671),(1486,73146875104243433854066857),(1487,1974499),(1488,1139547611231781052),(1489,7600878270131204579382),(1490,9335151511563211866284),(1491,626471413208682846405227020459),(1492,1139513522210095274),(1493,138553297805468),(1494,1022384192871030826),(1495,508942495712141337),(1496,7969961829223346929810),(1497,116562259886225),(1498,1080992019110371495),(1499,9187577558973266985127),(1500,1139516821147680944),(1501,9187564045973885362352),(1502,1139540461520175292),(1503,481935193277063182),(1504,74962293209714411527602344),(1505,1139547610761617589),(1506,9335174003719671251113),(1507,42041886290874138732861959307223441552),(1508,1085488470972596418),(1509,35667554821614120783503385),(1510,1139547610493419701),(1511,1139516821147631786),(1512,547227530046654106857019760669),(1513,302093037140544497380322107442),(1514,9335174027362191507637),(1515,927820691297132586),(1516,75264635322574957832405161),(1517,9039877491848988205263),(1518,599232500218713724553526886600),(1519,1121515618388508818),(1520,9187528014428355788994),(1521,76473561164692741804105885),(1522,1121502422369714342),(1523,128106997809320),(1524,74959009283906837427200087),(1525,1121523865061171383),(1526,1089987120784113843),(1527,134704335896755),(1528,1080981022584717456),(1529,9298212923638247186507),(1530,1103483076057931942),(1531,75263602232830543892242582),(1532,70428415467721786926940354),(1533,1139516820946280621),(1534,8929061902373466046630),(1535,1121514518809747640),(1536,58639839069350577686372486),(1537,423381798836453398),(1538,563008781253206045),(1539,4464575972337149952047),(1540,563017027590438941),(1541,927841582420713487),(1542,83019436343310),(1543,68723839295536),(1544,1121529912375025817),(1545,4612235521359776063517),(1546,70376932425807),(1547,576525630670856271),(1548,576523981403512926),(1549,62126769504303),(1550,1080994218401956011),(1551,1103488024195801264),(1552,9150688559029829476539),(1553,74960522101592658407694488),(1554,128656552321179),(1555,101713214709789),(1556,74960522106096258035064984),(1557,1139516820879220912),(1558,869298094457921712),(1559,9187577539179641839799),(1560,75264635363083714307678358),(1561,851281496925184150),(1562,599232499111751435999570624679),(1563,9298194954321929101383),(1564,69521204589668203077222534),(1565,101167351849095),(1566,75264635363083714307678375),(1567,1094498966211616915),(1568,9298276032309361516649),(1569,8855410050012246818960),(1570,1099011915244781735),(1571,1121530463808970936),(1572,9187523484988258820246),(1573,1116991675178483832),(1574,1094498968359288949),(1575,1103500670391722134),(1576,85772310077578),(1577,819740354534367366),(1578,70729835225347756234227850),(1579,9187564022332975931565),(1580,846779546229465235),(1581,70729281732942006387622062),(1582,569508035411287266775788642451),(1583,9335137998014611202235),(1584,968375087236792473),(1585,995354347628519453),(1586,76171477315281164759933111),(1587,1139544861982597307),(1588,5111781311830583937523975525310631),(1589,5111781311830583955540573393682601),(1590,76473708765689468830515373),(1591,995414829090488477),(1592,73450729886136926427553966),(1593,321265438430319699119964784956359499186314),(1594,6936818046562217574567),(1595,465521978879489530049099808910),(1596,10470252679),(1597,124806650757288),(1598,842273747646120104),(1599,58639543853887556504600710),(1600,810742502202335366),(1601,869297544769167533),(1602,1135041812513841332),(1603,8929151952371149840465),(1604,36876480731324933842026546),(1605,9298249016208954138736),(1606,9298240005716869087344),(1607,1116978477884440669),(1608,4746470121423339370177796216602652),(1609,7121289990348647784615),(1610,1121502422705234089),(1611,5111783788315420822729688700616904),(1612,606664069463339737252917084306),(1613,4612194984015260246045),(1614,4612194984015327404061),(1615,531476438915244054),(1616,7121285486199533084817),(1617,1094478076094898346),(1618,851249056633938012),(1619,1094477526137757831),(1620,6899911046515666509959),(1621,1094498966681591986),(1622,9335169527061367193780),(1623,5132063722038993922395282962063532),(1624,121506437939338),(1625,9335151511560124752044),(1626,136903225057464),(1627,1121515614361501830),(1628,842270998262898835),(1629,626472622208523650349258932401),(1630,968375087236792467),(1631,8523238036351483216022),(1632,7121285486749288890539),(1633,623997044361371742119478616244),(1634,5111783787408689352836095596200105),(1635,9298280542513306992820),(1636,1121521114201645228),(1637,1067448780742549642),(1638,1139513522210095258),(1639,10201325592),(1640,810742502202212376),(1641,1053941280395296874),(1642,50033081147409),(1643,846779546028318867),(1644,1139547609419391129),(1645,623995229164649726271867469996),(1646,927840490828922958),(1647,8486430115490425069607),(1648,10469466139),(1649,85768215683086),(1650,4243233079294843084879),(1651,69517477865425720410857519),(1652,136904768725176),(1653,16174006318),(1654,26391433494545),(1655,1139547611231748280),(1656,486447588594638895),(1657,481935191934722095),(1658,1035911484024741914),(1659,8929151935873978343439),(1660,133056611958907),(1661,133056343490679),(1662,117657945169943),(1663,8633913996085943459883),(1664,837755298705260571),(1665,963872585039691799),(1666,117659959230487),(1667,810742502202146832),(1668,1035926881885814886),(1669,1425454),(1670,463901001410535441),(1671,69520097465186833368743983),(1672,50030933418001),(1673,837755302262030383),(1674,8633724777281158995983),(1675,8486331036854822174771),(1676,9150620988537844391975),(1677,481917598943272977),(1678,531472588544073766),(1679,423370804257071129),(1680,4722875425365692973103),(1681,1139544311555645621),(1682,463918595677175822),(1683,36574359938862522055385113),(1684,576496490458308633),(1685,7932973744041330139274),(1686,1121523315305357481),(1687,43433930907686),(1688,51680200802321),(1689,133055269232695),(1690,71333560143779537324466315),(1691,136355549028417),(1692,138555110088899),(1693,8965986917367544127627),(1694,9187406391946964574286),(1695,1099011913835569335),(1696,972895731106341011),(1697,124806113878154),(1698,3800452665383265624078),(1699,50033081147439),(1700,4722929496600915697724),(1701,7895855033576847695898),(1702,62264992795835028835098671),(1703,833236304170287152),(1704,601695383127017796403838025776),(1705,101712409403439),(1706,828762943058665486),(1707,136905573728409),(1708,68723839295544),(1709,133056611459195),(1710,7600761188634916823101),(1711,117659489091670),(1712,599219200853962210123991867406),(1713,4501492001575336108111),(1714,1094498968627724434),(1715,64684652625860011387723862),(1716,9187573052623585460403),(1717,1121529912375124149),(1718,47832514355250),(1719,68723436568605),(1720,14765654105),(1721,1121515067961442473),(1722,9298262516566905512115),(1723,549505682912297025),(1724,62126769504304),(1725,990910679506084034),(1726,9335174030111306096834),(1727,138551351009344),(1728,7600923345160610775062),(1729,117659489140822),(1730,1139531664621674667),(1731,702640712814125072),(1732,702640712545919023),(1733,100059182243854),(1734,819750799357165597),(1735,9187568541327712297144),(1736,126456051982423),(1737,9335174031210079502548),(1738,76473745663667471444754604),(1739,810742502202245275),(1740,16242262139),(1741,544997681681326127),(1742,8633923006042031358099),(1743,1089999766509543502),(1744,128656685883470),(1745,7158165463545855164550),(1746,7600923328665922953231),(1747,50033081049117),(1748,8855139778501213282351),(1749,864776896469532686),(1750,9298239962829606625341),(1751,85772310036623),(1752,131951865233435),(1753,563016478237319197),(1754,1053912689468366915),(1755,70727916408132433697431580),(1756,136349911810062),(1757,846779545692635274),(1758,1116978477548560431),(1759,6789226060323517489166),(1760,1116978477548658702),(1761,47832715681821),(1762,6789226029537191911441),(1763,62266468936210430566989871),(1764,1089988768037789724),(1765,8855274910682847248463),(1766,73148535320217816925634729),(1767,50031738871825),(1768,1053944575976980574),(1769,1116992773615968284),(1770,927847088837361711),(1771,1121528813870317752),(1772,117659958722583),(1773,256731570193645609),(1774,8966158054153451397289),(1775,963856091828633647),(1776,69520134538887693346373800),(1777,1135040155595227230),(1778,76471457997162163756810379),(1779,9298275991627162460221),(1780,837769592356388891),(1781,1139547609419653304),(1782,481920898216353809),(1783,136347495391259),(1784,1089984367642468430),(1785,9335147005211651268781),(1786,846779546228940855),(1787,623997043402050974995499638963),(1788,131957099815024),(1789,1094478076094881946),(1790,126456924520550),(1791,138554572234864),(1792,8855491110951476633678),(1793,126458199982199),(1794,810742502202245148),(1795,1080962878159519856),(1796,9335174031211085889705),(1797,105561371533376),(1798,950362888019001491),(1799,74960485185556822413262912),(1800,1121529913448792245),(1801,105561371598912),(1802,97312081043494),(1803,98967926169768),(1804,126456051982451),(1805,3948067134974747598862),(1806,42041866003513378390705030607846908076),(1807,1089999767046414422),(1808,927820691297132582),(1809,76473708765689469166059693),(1810,1135035757280321651),(1811,508965587872505873),(1812,8966135550998452994216),(1813,8633913975198712578095),(1814,9150620988538381877342),(1815,5030631863655117773926214287573048),(1816,1139535513248047272),(1817,136351656632410),(1818,9335151511563211907253),(1819,136355146326136),(1820,128658296496230),(1821,927827291252834318),(1822,1094492369276207272),(1823,1094498966950027442),(1824,1053944575775694954),(1825,43434668957713),(1826,138550948356203),(1827,8855491099955487432747),(1828,1135043457754038391),(1829,9150233644882278703133),(1830,1080963428250927248),(1831,927843781712404495),(1832,1053968764628787306),(1833,8855364976073895190575),(1834,102265050841102),(1835,138554706968699),(1836,138548129783824),(1837,126452226809958),(1838,1117005965272211534),(1839,72542412068313880431288347),(1840,927820694384140314),(1841,1085473625686343853),(1842,16241868923),(1843,102264782938136),(1844,1117024661198004336),(1845,1035927980054863896),(1846,133051108515864),(1847,102266796204086),(1848,6789226075723928920202),(1849,7600896313667242016790),(1850,8855473044873370263623),(1851,47834057793561),(1852,9150675049326096367710),(1853,1080925488522158127),(1854,1139547609419407541),(1855,76471679376109845498658984),(1856,76471679376111494900318376),(1857,6862837365447233757206),(1858,927820694384140310),(1859,423386196882956305),(1860,64684394222804395306205231),(1861,5608458768436930404378),(1862,117657945456654),(1863,76171513983567890065268905),(1864,7600761171593358860310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577352,get4 s2577352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4e3748da70f89 0x1f6272ece5d0f69 0x1a5a74ac7c70b7e 0x1a5c4ae87b700de) (w 0x2c7c5fe4e978fba 0x1f1470086049d33 0x3a766a3877a9d37 0xa34147818101b9)) (q (w 0x39147204e9f93e6 0x3a86035849e9c83 0x1d8c751c8b10f6d 0x3a9e06f888a9d4b) (w 0x33bc326839517cd 0x137c50580149d53 0x28fc523887d1d3e 0x291274fc2b10486))) (q (q (w 0x2a4531898f0a2a 0x5ec06e800f13b6 0x90c51f8ca7051e 0x3a965aa8ea4948b) (w 0x1dba739cb551ce5 0x388a755c7f90bf2 0xc341d74e2382c2 0x3abe012895a9d5b)) (q (w 0x356e6ad8e251011 0x1ffa712cca113e5 0x2c92720ce451c82 0x39161498447005a) (w 0x1ac758c2031081 0x3ad62d98c169d67 0x3ade15380df19b5 0x3ae63b585b30ee5)))) (q (q (q (w 0x1ac34b81050d15 0x149a75dc12d0252 0x336a634c15f18d2 0x137c25e4cdb854e) (w 0x256c1588c651d7b 0x55275fc243051e 0x263a760c0d701b2 0x21ec36c4ec39502)) (q (w 0x16c42d987f29d8b 0x3b262dc88069d8f 0x3b2e34f85b10d41 0x31261588c491985) (w 0x35363b18d4d0f6d 0x1dcc4058d6f0dcd 0x20144c888009adf 0x1dd40d687fe9d9b))) (q (q (w 0x37360af8dcc9d9f 0x37861588c571bc1 0x3b1e7638ec90fe9 0x200a62dc23918b5) (w 0xe5455d4ec99d9a 0x8e466184f906ca 0x189a55dc2b113e6 0x356c3134ecd9d8e)) (q (w 0xab40af8cc49da3 0x3b4e2d88802998b 0x37c43e14ed59002 0x3b5e2dc87f09be3) (w 0x16e43e04ed99002 0xddc2224edb8f76 0x398e1908e629dbb 0x8642b688491779))))) (q (q (q (q (w 0x2c4a84edf8a62 0xc8476f4ee181be 0x220c5cf8acf1dc2 0x2e4e2a08a871726) (w 0x31e276fc0bb1ce5 0x2c63f4ee38232 0x160a63fc01102c6 0x14045d24ee59502)) (q (w 0x165c772864c8a03 0x19a619086689dcb 0x3b9e3b185fb0f6d 0x2eda2b8c5710edd) (w 0x64c1a14ee98b2e 0x19a2775c28d13e6 0x16a6190852d0b52 0x313e4848c4f0b55))) (q (q (w 0x276c1568ca702a1 0x2b3c4c7892106a6 0x1442a98ead0a2a 0xc44651824305d6) (w 0x295c77181509ddb 0x313c1c586149dc7 0x87610e8e249ddf 0xa3c149819318f9)) (q (w 0x12f47724e259772 0x2c47714ef18a92 0x328c4c782eb03aa 0x3b8e18882431a76) (w 0x3bce00a814f17c9 0x352a77ac1d9044d 0x395c3134ef792de 0x3be62758bea9caf)))) (q (q (q (w 0x3bee34b8eb30ecd 0x1a543e78eb30ec9 0x131c1e54eb38f9a 0x3bf6101862703d2) (w 0x2ff277fc02d1165 0x196261ac9f3186a 0x22c436e407180e2 0x137c2d746599352)) (q (w 0x151c1218a3f18b6 0xbac62e89ec9e03 0xc4459a8c7d179e 0x1fbc2df87cc93db) (w 0x234e03788d298bb 0x3c0e3b586990f76 0x1d9434a88d30f69 0x23b2469cf030b7e))) (q (q (w 0x18dc3ee48ed82ba 0x1fc42df87ce9e07 0x1b7c2df86da9e0b 0x3c2672086269e0f) (w 0x2e0614a84df1701 0x3ada785c5b30ff9 0xab41588d3902b6 0x3c361fa882a9d6f)) (q (w 0x3c3e350806f0f85 0x309267bccf70d3d 0x68c1cc4c258766 0xe660f0891c8347) (w 0x3512193c31b064d 0x1264556449d893a 0x2ab65438e22923b 0x268a2d4c1610b51)))))) (q (q (q (q (q (w 0x2ac62c49a38bee 0x34762e18d1c98b3 0x10b24ecc23913b1 0x2a1c662442d8c4a) (w 0x23462f788d0998b 0x192536c48714d9 0x98c61940658712 0x31b60b08c6c9867)) (q (w 0xbf2621c4171885 0x17cc4a342fd8b6e 0x2cee2fc8b3a9a8b 0x28ca291c4c10a45) (w 0x52c1184a338b7e 0x388e2508b548463 0x3222661c2b11985 0x24945e84c898be2))) (q (q (w 0x31ae0af8c6a97a3 0xa8a0e6c5f30399 0x126458942a38c66 0x29b62ce8a6c9627) (w 0x35121c8c39115e9 0x18c44334af58b86 0x2cce2df8b3290cf 0x23f245dc2a71175)) (q (w 0x12640e648fd8c62 0x27f40e88962839b 0x35167638de28933 0x39fa788c1d51241) (w 0x12bc3324e7f81be 0xc747268c2c9e27 0x1bc2da86949e2b 0x1a8272ece5d1e1e)))) (q (q (q (w 0x1f3a78bc6950b6a 0x1ff278cc7cd1d62 0x3c642da88031d62 0x216e42d8e5d1e2e) (w 0x70a72ec50b0979 0x2fb47224eb183a2 0xab47704bed851e 0x158c5984f1797da)) (q (w 0x3c661568bb89663 0x3a1e3418e870d49 0x1b1278dcb51093d 0x1b2278ec69f1d42) (w 0x189c2f486a31d42 0x1f4278ecf1d0aba 0x157478e87d5114a 0xa3a452c1430282))) (q (q (w 0x340c12182eb067a 0x3f407d86730176 0x5047438e8b01ea 0x19ce452813b0286) (w 0x3ab466d8a45148d 0x3bdc75f85470486 0x1ac0f0812d0176 0x4ec45286730d2a)) (q (w 0x3c62339c1410286 0xbac78881d51c3a 0x22961888cad15ae 0x352e07a8e8b1a95) (w 0x3a2c74380fb1d11 0x1a7c2f986969c3b 0x189c736898b00d6 0x5040a1813b1bbe))))) (q (q (q (q (w 0x377e70e8ef69317 0x2a47718ebd0529 0x1440e1810b002e 0xc441218ca305d6) (w 0x1b042fc86ae9c3b 0x78470e8dde9d0f 0x1a2c2fd86969d7b 0x15247768dde9e33)) (q (w 0x50475e853f0a8e 0x7844c5813b0286 0x153442d498b8ce6 0x4ec0a18e1d0a82) (w 0x262c41a855d0a8e 0x372339c1e10ce6 0x70c1208e25000e 0xc4456b82eb0932))) (q (q (w 0x371a42dc1e11a96 0x2ee40fc885b0a92 0xac46f181410286 0x50409d8ddf0ce6) (w 0x291474f485b8286 0x4ec6ef498b8562 0x50442d898b0286 0x160a42dc1e10ce6)) (q (w 0x34443ef4a4586a6 0x34443e34d4b8d3e 0x50c6a585bb0d2a 0x352e42d813b1b92) (w 0x37260f0898b1d11 0x1ac34183a30d01 0x29943704ddf9082 0x37266e48ddf0d82)))) (q (q (q (w 0x6b472382030d35 0x372472f8e8a9bbf 0x262c75981e11316 0x35544694dc983c2) (w 0xac462e854316a2 0x7844c58dc90a82 0x16fc45c8e8a91a7 0x4ec46985471dee)) (q (w 0x352c4c5885b0286 0x19ce0f086730282 0x216e25c85490751 0x1ba2469c0ff0dd1) (w 0x262e35187e31a22 0x1a7c3ef8d110dc9 0x352e2258cd098bb 0x37c00580111de5))) (q (q (w 0xc2c7478d5582c6 0x6746614dc983ae 0xdb43ec4de382be 0x2dd2744c4331566) (w 0x31c2745c2db01fe 0x327c3c84e8f9e02 0x3a7e7138766993f 0x39e2511ca2305d1)) (q (w 0x163c3644e799ab6 0x3af62a581849d67 0x1b8a73cc6731cf2 0x612532c6c314ca) (w 0x1b424f4ef38a9e 0x1a8c36487c51def 0x11fc5684f1d8faa 0x16bc45d8a3e9e3f))))))) (q (q (q (q (q (q (w 0x61432e8c651e43 0x152c7204f238486 0x1f3c532876e9e4b 0x3c9e2a8876294cb) (w 0x3c8c0c28f250c4d 0x153c73c88350ce6 0x27ca73cc673030a 0x90c632854518d2)) (q (w 0x3b32791c53f097a 0x3942e94f299ab6 0xf5c073812d0122 0x173407485ca81cb) (w 0x16ba048c3d70122 0x39e12184bd18b6 0x3a63f882030d31 0x2a222e5c1431cc1))) (q (q (w 0x1b3c398873f090a 0x42417980f50b96 0x32f40a78343137e 0x336c6538a3f1d1e) (w 0x34e407385491d5a 0x172e73c8d450486 0x1622e9c4e50121 0x49c047806901ee)) (q (w 0x1b41eb80910b22 0x1a61b58a9280b3 0x3ca463282431e41 0x2462e5854b097a) (w 0x49e5fe81931869 0xa240598ab90999 0x9745fe824f02ca 0x13360488f08849f)))) (q (q (q (w 0x164646884850fb1 0x146c2c8813b0dbd 0x16cc3fb876b0fde 0x22c2266c091099a) (w 0x4ec37145918176 0x133441487f08b97 0x2342266c0911c82 0x146c3b986e7191e)) (q (w 0x4ec40588030ffa 0x3712266c091099a 0x1cfe3458185165e 0x234676380911cad) (w 0x20a2093ce4d024d 0x2a4e3b58a8990be 0x2a2e16c8a8b1055 0xbfc2f78b090fb1))) (q (q (w 0x16345454ab98dbe 0x22dc3ec8ab9090a 0x2d3c2d986df05fe 0x2444688a930bde) (w 0x22de0a18dca8bdf 0x17bc3f885b313b9 0x17bc54487f68bdf 0x57c5ce45ef8122)) (q (w 0xc7c105834293bb 0x17be09d85ee863f 0x1b9c3e181431c95 0x24426685490ee6) (w 0x1f7a048c13b0bde 0x3b2c6f887fb1c4e 0x15340a18ed10b62 0x271a266c0910a8e))))) (q (q (q (q (w 0x50c34e85ef9b62 0x153426687bf1513 0xab46e644cd8122 0x31ec69d8eb69517) (w 0x3c0406c80d70b5e 0x153c75f8c6918b6 0x1d8a549c5470486 0x2ae63b6868b1d3e)) (q (w 0x151c2a68b5119c6 0x133454981850286 0x21ea584ce790122 0x1dbc37187f916c2) (w 0x151c54981851612 0x2c2673c8091099a 0x1a8c5a7c2031025 0x2c244028ecf0286))) (q (q (w 0x133454981850a8e 0x2442a78e790122 0x2c2603c8ce2899b 0x13325cecce31a25) (w 0x19bc1b444cd8276 0x45408986368cdf 0x80c1eb89c7011e 0x50c3738b510d42)) (q (w 0x1ff42a687c30276 0x202c39e88030a8e 0x2442a784cd0122 0x45605d8e228123) (w 0x1b943b88c050ff5 0x30162a187c4899b 0x2346048854111a1 0x23b60af82ad11d9)))) (q (q (q (w 0x338c634c54316a1 0x336e04881431a26 0x61269dc9771451 0x23440488f2319b6) (w 0x234604885410276 0x23424eec2ad13b9 0x612048c0910a8a 0x2de477748d18ce6)) (q (w 0x14d47888bcf050a 0x32b465d815d13fa 0xc4462d88a51522 0x1a1c272805896f3) (w 0x1cec355872d0d9e 0x1ccc37587290e6a 0x62474287390e7a 0x35410e82270276))) (q (q (w 0x7e41a08e250176 0x2de42a485a91d8e 0x3a0202cc09111a2 0x1645dc8c2d055a) (w 0xc444688b790b52 0xd4c77140598122 0x12f40e1898f043b 0x3bb417580510a92)) (q (w 0xc4402c82431946 0x4644f640598122 0x333462d82a718be 0x24446368e8118fa) (w 0x8740e146cf8622 0x12f4175858b00a2 0x1b3c29f82431946 0x166048831100b2)))))) (q (q (q (q (q (w 0xa2c05d80f50251 0x32ec66683411176 0x164107820b18fa 0x42a10ec0910622) (w 0x335c63b804b0276 0x32b474088a51e22 0x8745dc8c2d055a 0x152c02c80910622)) (q (w 0x149c740421d80b2 0x12f456681f3035e 0x8742a582431946 0x24418880590a8a) (w 0x10fc1e884aa80b3 0x16ac20d8487043b 0xd3c432428b9212 0x129424389f1158a))) (q (q (w 0x149e2a9828b0c2a 0x1b3e02c8cf91d99 0x19540d68e5f05b5 0xd040a181268cab) (w 0x2ec09d8e72824f 0x16a40938c2d1e2e 0x61433986cf0a92 0x3c5a093c09100b2)) (q (w 0x1b3c2a485a91dbe 0xc8c02c81850ce6 0x49e0488127063a 0x27ca2d4c0591ba1) (w 0x204c35046cf94fe 0x1a62375c18511e2 0x1bac2d987ef1a36 0x7e40a185a91d72)))) (q (q (q (w 0x16a602c81850686 0xd4c142892710c9 0x1cce2c185850c2a 0x95411a868f00e1) (w 0xb74035814b0136 0x3384671865905b6 0x9ac4958e2f035a 0x20cc2c682970ade)) (q (w 0x1a8410186ea80e3 0x346a12ac1851006 0x16cc3f7869901d2 0x1ccc0388eb904aa) (w 0x154c2d4813b0286 0x1640c28673097a 0x1d8a038c091024e 0x3a63b9876f0ba6))) (q (q (w 0xd0c0fc81431b8d 0x9560c280710a92 0x19a463d80df0b09 0x2cbc074868a85bb) (w 0x1a62074cce30d5e 0x1eec2d4c8b9138e 0x3ae2074cb5101d2 0x163407485d399c6)) (q (w 0x4ec0a18b5105ba 0x95415382af055a 0x1640c280710a92 0x2cea038c091024e) (w 0x195471540e9845a 0x50c41981850e7e 0x1d8c27280e4824f 0x1dac3578b2f0d16))))) (q (q (q (q (w 0x3965a887730ede 0x39412acb5119c5 0x50c5a885d30a92 0xcf409385490282) (w 0x61403882f30646 0x1dba038c09100b2 0x1b435040e58bea 0xabe4198828824f)) (q (w 0x1a643ec8e270f75 0x389c3e142dd8fde 0x174e3fe86a10fc2 0x1642a882dd055e) (w 0xabe0a180710a96 0x1efa16ec0ff1625 0x4ec45b86558aa2 0x1bae09d88b68d1f))) (q (q (w 0x16403882af0d1d 0x2d4409d8b9c80e3 0x61403885430286 0x150c66e405980b2) (w 0x1c42a28058855f 0x1aac225873080b3 0x19cc397873d0e76 0x1642a38e1d16f2)) (q (w 0x1c60a0813b0122 0x79a225cab90edd 0x2d440d6812b1cbe 0x390c34d4673830a) (w 0x112c33987bd0dc2 0x4ec02c85470a9a 0x1642a780710286 0x32f2038c0590a82)))) (q (q (q (w 0x2ec32c444b8482 0x5c0548c008ce7 0x6bc490468f81ba 0x1cf61528c1a8e6b) (w 0x25239fc1971165 0x7cc4d2411d823a 0x245463285af147e 0x229669c82430cba)) (q (w 0x26fc25e89d90b5d 0x209c4ad48b78486 0x35c4a848b98486 0x31946d148bb8482) (w 0x2bda468cd3902aa 0x3592413c241104e 0xc646f2492b897a 0x2e4451f49d985da))) (q (q (w 0xc640258d9702ee 0x6e465182f1062a 0x382c3c149ed8486 0x27640d98de494ff) (w 0xbac120815093b3 0x90c6b24ab985da 0x1f042f987b695ef 0x1d8c40c87b69677)) (q (w 0x30062a48832973b 0x317e37a85fb0e15 0x25265dc5fb0efd 0x366239fc9c10e7e) (w 0x10142c34cdb8a96 0x4244f68cda99f3 0x1e0c2f887869a8b 0x32ee65d875c9b47)))))))) (q (q (q (q (q (q (q (w 0x1dea6e2c31b1571 0x27363c1877f139a 0x3b1a6e3c8f105b5 0x17ec3f04dcb92c2) (w 0xdb43e04dcd8ee6 0xd9420b8c389ba3 0x30643c14c39881e 0x1fca6f2c7810f0e)) (q (w 0x374655984331ba2 0x162a61ccc391649 0x20ca705c24513b6 0x266c55c4e1d8a7e) (w 0x26e605989b89337 0x234255cc2f905b5 0x373c34c48b7916e 0x30fe0578c3e91a3))) (q (q (w 0x38ae33d85f90de9 0x1eda717c3fb0c0d 0xde4250c49b0942 0x227c06c8455088a) (w 0x2d064518b409c87 0x15b2632cc65194d 0x101456c48d991b2 0x3449b89e9088a)) (q (w 0x1cce190873295b3 0x1b743f18ce11199 0x233624d87db0ece 0x2332725c49b0fb1) (w 0xab4770813b0e66 0xa54149823d0cfa 0x24c49c8e43097a 0x227c06c8ad906c6)))) (q (q (q (w 0x185c1908ee08cfb 0x126c3f14733959e 0x250439988cc9caf 0x5e4497813b076a) (w 0xf6449c84bd0cfa 0x36456c83630126 0x1cf435d467d913e 0x19f4492849b0fba)) (q (w 0xd8c72188ab0126 0x3641bc8a0515b2 0xb2a33ec551113e 0x2b540bc8c790276) (w 0x31944ad8b9b159a 0x1c33e8ca70486 0xde450284bd1c86 0x2cb40048939081e))) (q (q (w 0xde644f80d90942 0x19f61b1852b1431 0xde4399c5490941 0x23362a184a086f3) (w 0x1534250437986f2 0x1c2a1bcc379125f 0xab45a349398936 0x12402a8eeb0682)) (q (w 0x8940cf80949433 0x1cfc146893d0596 0x13c0248a19028a 0xd041568d34809f) (w 0xf4c03e81451dd6 0x25542478609009e 0x3544458acf0956 0x227c06b89390942))))) (q (q (q (q (w 0x2eac510404f86f2 0x89609d8beb17ca 0x4439fc4f715f9 0x47c09c822903be) (w 0x1244a08537092a 0x20a50ccb0500aa 0x47c53c85370e7e 0xf4c03e8145091a)) (q (w 0x27941cf82251432 0x10f4434804f13ae 0x16142c589ad1502 0x24e400984a101aa) (w 0x12f41bc889f01ae 0x1cfe24d87dc809f 0x126c3ed8efb0e61 0x1cfc56ac1431433))) (q (q (w 0x2b6625085510a92 0x2b64582c73d1249 0xa1477288ab199e 0x12f40278a350486) (w 0x128406a85490aa2 0x33e256cc89f0e7e 0x2a045144b2d8b3a 0x35ea5a3c455089a)) (q (w 0x1d9a67cc013080a 0x2d06100849b1682 0x12845a38cf90439 0x227c1bc80d71272) (w 0x1ccc25e421d95b2 0x2c6a10ec21d19f3 0x15fc2f088ab15aa 0x28d40278243050a)))) (q (q (q (w 0x333c39f861f0aa2 0x152456c8b4701aa 0x2492027c89f0942 0x154451a8ad51682) (w 0x263c21f837114f2 0x25dc4348549009e 0x24e400984a1168e 0x2b6439f837901ae)) (q (w 0x13e67c821d113e 0x22aa10ec59913c5 0x112422a858d1462 0x10244fc858715b3) (w 0x286439f4b1b848a 0x154403e88b91433 0xda41d2843707a6 0x24e44938883080a))) (q (q (w 0x13c725873f1636 0x12aa03ec379113e 0x3afc56a43a590ca 0x2d0451a44378aa2) (w 0x24941bc85511172 0xe9439f8a79086e 0x13c441892700fa 0x2b64220407d913e)) (q (w 0x1cfc2a4807d0b06 0x1f644f804f1c96 0xf6443484051245 0x10dc67c807c886f) (w 0x13e44f804f1106 0x1f612284090b15 0x128256cc5490979 0xab4127404f809e)))))) (q (q (q (q (q (w 0x18544918535002a 0x25444ed88270c22 0x50c2a88f150516 0x219402783790c4a) (w 0x227c25080d7124e 0x1cfc45584e5002e 0x1cf4667424f9c96 0x28d44ed844108ae)) (q (w 0x22ac25080d70aa2 0x5c20389229637 0x2c6c4924407924e 0x279444f873f049e) (w 0x249c432840707b2 0x128449c801701ae 0x1f7a127c89f06f2 0x392c5508b1b8936))) (q (q (w 0x2b545824aa18e7e 0x15441bc8a35104e 0xf642558457199e 0x2b5625080d7080e) (w 0x227a582c4491541 0x1f6a56ac73f15aa 0x129456a4b418936 0x11042a889da95ab)) (q (w 0xde449c80d715aa 0x250a56ac89f0942 0xd9c56a88ab08aa 0x24e406b8927080e) (w 0x13c1bc824f0942 0x2d0a127c733113e 0x2b5c50c437987ea 0x2de408681c1028a)))) (q (q (q (w 0x1cf449281430276 0x24dc4b48ccf0a6a 0x93c009804f08ae 0x12842a88a350e7e) (w 0x1842086c8ab113e 0x149c14583210a72 0xa2e2a8804f1e2a 0xce449182f31369)) (q (w 0x20344108ccf01aa 0xf64434828b124a 0x187c08684ab07c6 0x154439f824f0026) (w 0x436455889f0942 0x432145c45313e1 0xa2c127801310ca 0x436027889f0942))) (q (q (w 0x395c455804f1609 0xde421f4407821a 0x4ec62e83d10b1e 0x12841f18551146a) (w 0x4d424d86dc86f3 0x208419c8ccf0612 0xf8c1bc8925101a 0x128430f85510956)) (q (w 0x22ac027889f080e 0x1cfc0868e571c96 0x3c7c72b43799682 0x1cfc455810d06f2) (w 0x4365a0804f1636 0xde60e788690749 0x108c20d895313c9 0x11544f183791286))))) (q (q (q (q (w 0xa2c1278013021a 0x1524027889f0942 0x12bc4e8404f8942 0xd4c1a7843e821b) (w 0x4c00b8938849f 0x13e2a1804e87a3 0x128205cc0b90521 0x13e250854d009e)) (q (w 0x2492148c405145d 0x126c3a644078282 0x173c667449b809e 0x187c48b844908ae) (w 0x126c250889f0c4a 0x149e58d88ab0b1e 0x149c2a68d711541 0x235a293c8ab0942))) (q (q (w 0x139425784cb04da 0xf8439f854d1c96 0x189430f8b410a4e 0x22ac2c7849b0942) (w 0x9b672b87331636 0xa7414d8407199d 0x2f6c4a644078936 0x21a41c8892f0997)) (q (w 0x128444f8455049e 0x9b422a89e5122e 0x1cfa136c4a1113e 0x153472585431096) (w 0x12842558449080e 0x341e843919156 0x227c4f2839087a3 0x187c48f8a5e8723)))) (q (q (q (w 0x9b41ec84070c4a 0x22ac2a68e4b09ca 0x12841c883e10e7e 0x149c49783788a4f) (w 0xf841ee83d9126e 0x9b4250889f0722 0x9b6250854907a2 0x21a21bcc94f155d)) (q (w 0x3132293c3d914da 0x187c13e85cd045a 0x22ac27284070c4a 0x28bc72584bd043a) (w 0x1cfc49b84050176 0xf741ec8869086e 0x126c250839107c2 0x1524136889f07a2))) (q (q (w 0x50c5a8426d8942 0x114c3d783688723 0x1154127443788aa 0x2334568873e8b1f) (w 0x2c6c455847f1682 0x128414588651cae 0x152413683d1113e 0xdc4432428b8942)) (q (w 0x189430f85cc8b9f 0x163448985848e67 0xa2c31284070e66 0x126c0b788ab09ca) (w 0x392c25e8a350e7e 0x1284466854d0aa2 0x2532145c4a10a92 0x13244a64407992e))))))) (q (q (q (q (q (q (w 0x2d042a1854d0e7e 0x128423f86230c3e 0x395c145889f08aa 0x152413683d110ca) (w 0x19345d5449b8942 0xeaa264c13501d6 0x1c01283d30a92 0x2bc449384c901b6)) (q (w 0x126c1b1837113e2 0x1154250826d009e 0x2532027c89f0516 0x21a420c8423145e) (w 0x115402783e107ba 0x227c25083d10516 0x219c341404f84da 0x1d5460387f084db))) (q (q (w 0x252c2c2428b8e72 0x1dd21e8c5e112fe 0x1b4c3b6876f193a 0x29c420284e88937) (w 0xb1c0ee44a188aa 0x275430c461f8b2e 0x106421185888c47 0x18961c4843e8b13)) (q (w 0x2c8a399c7a706d1 0x1cf61aa8353002e 0x2d4a39fc2f30669 0x16dc3a9480d8afe) (w 0x212e02786269043 0x201244fc8e90e85 0x1f8a455c62f0c52 0x23363ff87c51626)))) (q (q (q (w 0x1f6a469c8d30fc5 0x389c35148d79e06 0x1dd453986d291d3 0x247e3b387630eda) (w 0x1e2a466c8d31199 0x1b543bf87831936 0x13c32c49238f0a 0x249651283368cb3)) (q (w 0x24be314862b1005 0x1a5a339c6730881 0x13c40c812d00da 0x27da40cc04f173a) (w 0x1b43514939809e 0x1f0c2d987ba9297 0x25a61fa8938929f 0x26d63a185c10f01))) (q (q (w 0x1f624fbc04f1485 0x383a50cc74d14a2 0x170460b4a35809e 0x1dec17d8e9a94a3) (w 0x214e152885294e3 0x115c31687c30d6e 0x2a863e2877b08aa 0x374a557c0f51625)) (q (w 0x2b463138e3305ba 0x1f1436c8b5d117d 0x13c51b48bf8f7a 0x2b567198626946f) (w 0x1b9a568c04f15a1 0x2b4431487e105ba 0x1f8c4698b1295a3 0x13c4978ad491a7))))) (q (q (q (q (w 0x1dfc17d88d6960b 0x208641087fc9637 0x14a25a0c04f00e2 0x20ac3704b439e1a) (w 0x1a5c0d6822a968f 0x3825a9c7db0efe 0x21ec44e4b7987ea 0x1b645ae87bd0a8a)) (q (w 0x13c5844b5d8f8a 0x21ee670887a973b 0x1ff43148b41140d 0x2b1c2944bdb8d22) (w 0xb3442f81050a82 0x301e027847f1756 0x301c3ed887b0db9 0x1ffa603c545113a))) (q (q (w 0x11fc5ae8c0711a6 0x246c60748d38a7e 0x20da48dc7c50ef6 0x4e448d8b5316a2) (w 0x246e2a2889d0276 0x246a5a9c0c11161 0x1fda469c8d30a7e 0x161a48dc7c514a2)) (q (w 0x16cc503486d90da 0x88410d8b7494a3 0x301e561844096bb 0x28a2626c4ad1a75) (w 0x325e25e897712d2 0x2bf264dc5c10e99 0x13c4be4ccf89e6 0x24bc23f8a7092fb)))) (q (q (q (w 0x12344b4866e99f3 0x2e747794d358912 0x11fc69a804f1ae3 0x217c67c82cd10be) (w 0x1e0267cc8d3059a 0x325a69ac7890b66 0xb3442f847f19f2 0x325e469847f1636)) (q (w 0x217c027892f0c4d 0x19ba67cc8d3059a 0x374c244848d1586 0x146c43783a112e2) (w 0x33e45a0883d1cd2 0xb3442f847f00e2 0x13c64b88d3125e 0x24bc0388b0492e3))) (q (q (w 0x217c64b8971009e 0x1b7a4b8c8d3059a 0x2eac2a385291e1a 0x25c467c85b308fe) (w 0x151c3f84b05809e 0x1e743f282a2992f 0x40c1c287810e1a 0xb3442f847f0a8e)) (q (w 0x33e42d98b05192e 0x1e02151c8d312e2 0xa8c17d8b058a8e 0xa8e4b88cf90b66) (w 0x16344b4810510d9 0x11fc301847f05f6 0x217c151878905f6 0xa8e469892f059a)))))) (q (q (q (q (q (w 0x23ea436c4090491 0x20f467c49698406 0x234c49780710a8e 0xa8e02782a312e2) (w 0x151c3ec85b319f1 0xa8e4b882a30fc2 0x12242468be10bb9 0x2f8676287bc92e3)) (q (w 0x35c4166885f14e1 0x13c469847f0a8e 0x17942a78ae494e3 0x19bc27683730af6) (w 0x12344b8c9710206 0x29c61518a710912 0x2b963c286370f05 0x325e3dd85c10e91))) (q (q (w 0x33e63f785c10ea5 0x2ffc2c580ab1325 0x2b1c27449938882 0x217c23f8bab020a) (w 0x2cda721c04f059a 0x40c4b38e4b8b22 0xb3442f847f1c86 0x15a4b3c2a314e2)) (q (w 0x17428981390112 0x1bdc2a58b6b036e 0x10fc4f489930712 0x2c4c3c18ac713f2) (w 0x392c1cf8afd16fa 0x122424681030e86 0x1e0436a81050b82 0x259c17d82ff0ef6)))) (q (q (q (w 0xa8c166885f08fe 0x15e0278a71140e 0x1e1202ec2b718c1 0x15c044c62b0c5a) (w 0x2c245f0405791a6 0x13c082854f030a 0x6de02b813b0a8e 0x144e2ee84d30b05)) (q (w 0x160c2c282bb10d9 0x2eaa4b3c8f30bc2 0x1b42538c9e30276 0x6dc7214ac78182) (w 0x15e02b813b0546 0x6de3f885c10ea9 0x10fa5f0c5c10d11 0x144e20c84230a26))) (q (q (w 0x234c23f85471635 0x25944a64b1b80ae 0xb3442f847f1756 0xbec46987dd0c56) (w 0xa8c02b8b1b0efe 0x4e4594869692cb 0x1dfc46987dd12ca 0x21ec3ed496580ae)) (q (w 0x153c36e8547030a 0x13c4b280570276 0x11fc47c86dc90f7 0x163409d82cd10be) (w 0x1f74315887b14e2 0xa8c4b288d300ae 0x11fc2a388cc80af 0x164422242a380ae))))) (q (q (q (q (w 0x1f8c151810306e6 0x2d0c37442a380ae 0xa8c3f1847f1756 0x1a8a151c04f00ae) (w 0x1f14151813919aa 0x202a02bc0570fc6 0x35c455042a39156 0x15c637804f00ae)) (q (w 0x21ee55080568b23 0x13c2a28b9d0309 0x1b0c1528d5891a7 0x1e0247cc7851006) (w 0x2596446878914a2 0x29463fe88530d81 0x294460782011d79 0x23e44b282fb0c6e))) (q (q (w 0x1154446845711a6 0x214c3bf48d3809e 0x21ec46987e10d76 0x1154446845708fe) (w 0x15c637859100ae 0xb3442f88be8b23 0x18a40388ad090a7 0x214c5ed87e10fb6)) (q (w 0x115442f847f0a8e 0x164402b854f030a 0x281a429c04f059a 0x1edc3e1894f0c52) (w 0x13c0388e2c90f7 0x1b9c16e87fc917f 0x22fc49786290a7e 0x18a441442dd90f6)))) (q (q (q (w 0x214c16e87e10fb2 0x11fc22a859118de 0x13c02b82cd10be 0x1646437862685bb) (w 0x1f62429c5b30fe1 0x22ac414487b9936 0x23342a3853f0fee 0x11fc22a8c6f1016)) (q (w 0xb7402b82cd10be 0x3ad43fb4057809e 0x1d6a16ec7ff1016 0x305c5a348ab8b82) (w 0x16cc37348bf809e 0x11e2466c8a705f2 0xfd433948d3809e 0x22fe02788bf0ce7))) (q (q (w 0x271a47ccf0b0fdd 0x22fe45f869719c2 0x25963bd86310f85 0x1b9c3fe80ff0245) (w 0x1dfa091c04f0c62 0x1e12503c7e10c62 0x61244bc8971a6e 0x20c2528c04f1a8e)) (q (w 0x2ac2c54a7186ea 0x24e2550c4411646 0x4a2568c2cd1066 0x214c4014129809e) (w 0x2096027882490a7 0x2c6e02785fb08f1 0x2332339c04f0ce6 0x41433948cd859a))))))))) (q (q (q (q (q (q (q (q (w 0x123c02b467388fe 0x2ec09446738ce6 0x2d1e1b984451687 0x399c09f89c71e31) (w 0x16cc4258901054a 0x1b746708b470fb2 0x1dfc5038865091e 0xb3433987b70fc2)) (q (w 0x41458d467380ae 0x22a606c88a89637 0xf425a3c3f51635 0x12f42648585050a) (w 0x193443284ed166e 0x19cc5edc5970bba 0x26a436e4c9b80ae 0x219459b80bb1636))) (q (q (w 0x13c2cb85dd08fe 0x151c5fc848f07ea 0x19cc2cb85dd1936 0x219402b467380ae) (w 0x6140a182549937 0x95602786730a8a 0x11042c380cf0491 0x35c60d689a29a6f)) (q (w 0x390e3e1862f0f7d 0x392e3fe862f0ff1 0x395e3f0862f0fb9 0x12f448a886d0b05) (w 0x2ac06d486d8a9e 0x11044f485871a6e 0x1edc6708c029a6f 0x13c16688331272)))) (q (q (q (w 0x12f41b984450176 0xfd420482490b0a 0xb3443681851a6e 0x12f2436c04f1c6a) (w 0xd8c2c18c038cde 0x24e472b4d3786ca 0x1c469b83f51cc3 0x11fc12a8c9b10da)) (q (w 0xb34339883300ae 0x95602b848f009e 0x21b63a6884d0d75 0x2d4455083f515a2) (w 0x15040a18141097a 0x19cc2a2818508fe 0x2ef2568c04f059a 0x15c12a89550c12))) (q (q (w 0x2ec5aa8ea29937 0x61456889111726 0x9544aa86730a8a 0x2a82568c04f00ae) (w 0x4fc45f4aa19806 0x38cc3a68d1f0d76 0x20cc49c87b70dba 0xfd4730804f059a)) (q (w 0xd8c16688331542 0x392c3488e56917f 0x326c45f80711c86 0x1674339847f15a2) (w 0x956027805704aa 0x952348c2190ad9 0x1eda12ac057091e 0x20f4412804f1612))))) (q (q (q (q (w 0x13c6068440904b 0x209472b8105168e 0x11fc2a3814316a2 0x95429f854b030a) (w 0x15c247804f0ce6 0x4145a8812e904b 0x2d1c02784410176 0x1c429f8e570286)) (q (w 0x9542a58185104a 0x956027867308fe 0x10fa412c0c10251 0x13b426983690832) (w 0x19a45d084bd077a 0x259c15d8c7b1c62 0x165c32685dd12fe 0x15c166867304aa))) (q (q (w 0x134e229886484ab 0x12f202bc05704aa 0x2ec4d4425597b2 0x3400986771106) (w 0x34e2339c04f002e 0x15c339848f0b1e 0x1d0c0608d8080af 0x293c3bd458f809e)) (q (w 0x1e0c43387528ce7 0x19cc60b87fd0d36 0x1a92339c04f030a 0x11e407e8e91158e) (w 0x1e2a45fc04f030a 0x2236446880b0c62 0x150449cceb9182d 0x259e44687630eda)))) (q (q (q (w 0x275a2c7c58f0d61 0x22fc4ebc9af0486 0x14a425e83f50a8a 0xca44b3847f0a82) (w 0x1fba45fc0571756 0x9ec66f816f182e 0x293e41e8a25149a 0x293c3bd8c170f05)) (q (w 0x11e407a82eb045a 0x13c179847f107a 0x1b4c4dd868a949f 0x255c36a4ac78ec6) (w 0x19ca568c77b0f06 0x9b43734673907a 0x2b443398a4d162a 0x15140498b5113ae))) (q (q (w 0x4fc5638541097a 0x15c23f8495117e 0x2a7a136c88d1756 0x9b65d5826d0832) (w 0x275c527892515a1 0x28a42a283f50126 0x12544b38541097a 0x11fc136841d08ae)) (q (w 0xca44468bab00ae 0x107624d875c84db 0x13c44689251c1d 0x29346cd8de68937) (w 0x148436146739b5a 0x2b9453b88030dc6 0x2b42290ce93111a 0x126e23f849b0ce6)))))) (q (q (q (q (q (w 0x5440e1893d0895 0x328c1758c7900a2 0x126c121852105e6 0x153c04984950652) (w 0x2eac23f8057083a 0x36dc36c444b84da 0x20f423c80fd0937 0x22944eb4521809e)) (q (w 0x14861fa8521117f 0x223422584bd1452 0x15c136841d0652 0x35743e2444b88fe) (w 0x2b44339833892cf 0x3182526c88d08fe 0x293412180d51702 0x4fc2a780930732))) (q (q (w 0x12f42908528949b 0xca44468bab149a 0x10742258457092a 0x9b623f826d00ae) (w 0x113421f84dd0a51 0x2eac136841912ee 0x112e42f884a84db 0x112a290c4191021)) (q (w 0x151c44680571d72 0x24c445c444b84da 0x19cc492481192b6 0xbc22c7c88d0b1e) (w 0x79c0d385170b02 0x163c09f8b510732 0xfd423f847901ea 0x13c1de83b30a96)))) (q (q (q (w 0x1454508896088f3 0x24c23f847913ae 0xfd45d584950a96 0x17b47494479809e) (w 0x129429484790b03 0x112c2a580930a7e 0x2eac13685470a42 0x22fc6d9874c84db)) (q (w 0x2eac2a084bd0a42 0x1f8402b87670fc6 0x235c136877f0dba 0x1f8c36e830908fe) (w 0x24a225c26d0efe 0x14fc3ee854b14ee 0x1b743bf83090896 0x2eac446826d0fc6))) (q (q (w 0x1d8c631876684db 0x112e02b86d30eda 0x126a23cc057123d 0x384373449b81c2) (w 0x163e749849b0c52 0x163a339cd1903d1 0x148441e8a2907ea 0x15045cf809301ce)) (q (w 0x9b423c8bab0a8a 0x10fc26e8d3a81cf 0x22fe194884a8b1f 0x163e20c844d0b1d) (w 0xe845618a591451 0x39245a08e6910de 0x163c194847f117e 0xa8a2c7c04f1526))))) (q (q (q (q (w 0x163e2c782a3925e 0xfd424d82dd0f89 0x12f4290883d1452 0x39c151858f0122) (w 0x13c13684791756 0x18a40488ad481cf 0xca407387e30fc2 0x38b2073c04f04da)) (q (w 0xa8c7164479809e 0x3f450e458f809e 0xa8c048858e917f 0x13c095491f809e) (w 0x24c2c0891e924b 0x9b45d5853f0a96 0x3a5a2c0c0e70a8e 0x152c049816f0286))) (q (q (w 0x2442c087d90e9a 0x39c2a3853f0546 0x2460278bab04da 0x1d9c3b18a430ed9) (w 0x2b6a073c04f0652 0x246c3ad426d9422 0x290c67c45818ffe 0xca42c0849b192e)) (q (w 0x286402784e907ea 0x284224dc04f0652 0x68c2b64581809e 0x12c2c08b5d077e) (w 0x204406c81450216 0x126c121805d15b6 0x2c3c24a83bd0652 0xfd420480e70a8a)))) (q (q (q (w 0x24ec2a084bd09d2 0x11fc02b84550942 0x1b52073cbab0122 0xfd4749862d01c2) (w 0x1f8c316877e8347 0x24c07381a30937 0x2eac2a084e90a8a 0x13cc6f040e78122)) (q (w 0x38436c41a397d6 0xe8407086e08943 0x160602784770942 0x344c0d1886d1d26) (w 0x50c0a0809316a2 0x13a41fa80e70a8a 0x2eac02b847f0a82 0x13c194809108aa))) (q (q (w 0x1b8c5bd868281cf 0x1a320d1c04f0dc2 0x1e0c3c2886d9c4e 0x2d4471d81a311b6) (w 0x236e74980890732 0x1adc3a489671a51 0xa643aa491b8ef6 0xc2453b88bd0d86)) (q (w 0x1b445ab86a4923f 0x1e0a48fc04f123e 0x246c48f86d514e6 0x328a48dce930112) (w 0x12c02883bf03ae 0x2b6c01b810b1b2e 0xe7c12189f913d6 0x236c09f891b15fe))))))) (q (q (q (q (q (q (w 0x11fc2a78093083a 0x12540738bab00ae 0xde04884550a26 0x1dfc3ed8c9d0fb9) (w 0xdc289c7e30dba 0x107201bc0e708fe 0xfd4194804f04da 0x25342bf859b09d2)) (q (w 0xdc28984e908aa 0x2445d5805708fe 0x2d4471d403781ce 0x13c5a88a9884db) (w 0x9b45a881a3083b 0x4ac089808e8347 0x1a5c1eb82030c6e 0x1f8c36e87db0fba))) (q (q (w 0x24c5a881a30f6e 0x23e02781430a9e 0x1f143ff88e91009 0x1f72089c3290b02) (w 0x44c3f187db1186 0x2534274858d07ea 0x39c01b8143011e 0x11545d5847f0652)) (q (w 0x2da40f340378122 0x39e29f8036811f 0x44e34c816f0d11 0x4ae0de810b15b5) (w 0x1d9c36980e10ee9 0x1d52095c0570256 0x68e02786c3109a 0x1f643a6816f1d2d)))) (q (q (q (w 0x1a8a136c62b1a92 0xbcc0d1826d120e 0x344c0de810b05d6 0x50c0a0822516a2) (w 0x152c0d380930256 0x166c2bf857b0a2e 0xef4073894d0b1a 0xfd42048941092a)) (q (w 0xdc2a384e90a42 0x11fc5d5809108aa 0x6bc06f403780ae 0x35045d84091847e) (w 0x4ae4f78af281cf 0x246176809105d5 0x256a0d1c04f180d 0x542112c18101b2))) (q (q (w 0x328c29e8051020e 0x1d8c49c876c84db 0x223419484788a27 0x151428984bd13ae) (w 0x12f44bb8057111a 0x2ec69845138a82 0x115409c868b0346 0x6141d0804f08fe)) (q (w 0xdc02b87630eda 0x13c2a285130652 0x2c3464c82ea8a2f 0x177408f81350a7a) (w 0x40c49d84f116d6 0x11da2c0c48d08aa 0x160428b4477809e 0x12f44bb80370a26))))) (q (q (q (q (w 0x20a43f045138a82 0x1604027849b0fb2 0x12f44bb85130ece 0xca401b80570a82) (w 0x2902289c0370276 0x1dbc4be83f5189a 0x11fc3b1876d0eea 0x160650882ea8a2f)) (q (w 0xbb41cc8b511365 0x61408f81190272 0x55246dc04f0a9e 0x236c28b48e9820e) (w 0x145e289803700ae 0x1224246845512e1 0x1ef4700850491b7 0x544174491b8f8a))) (q (q (w 0x27bc0958843020e 0x23a608488e88257 0x13c581491f85d6 0x33240bd828c925f) (w 0x41c38149318486 0x236c28b49398212 0x366c3a64517806e 0x38cc51d49419152)) (q (w 0x2504652804f04da 0x31bc081854f0e62 0x1f6c3bf87e308fe 0x236c3b387e10fba) (w 0x144c01b80570a2e 0x249228bc0370276 0x25f43ba494181ea 0x25c623f87630eda)))) (q (q (q (w 0xa8c0958c651c59 0x25dc51483f512e2 0xca42898517097a 0x25f60278057006e) (w 0x1c443fe851f0ff1 0xe140c486050c06 0x36d408180df182e 0x26bc41e8e9b05ba)) (q (w 0xc4c18b89550b5e 0xa8c194847f05e6 0x275c71642dd897a 0x25c416e82a312fa) (w 0x12f44bb8a2907ea 0x15c19485130a2e 0x1f8a16ec04f006e 0x16cc3ee87db1476))) (q (q (w 0xb743ec804f0fc2 0x264a16ec5170a26 0x11fc22a81031586 0x1d8c3b683a1009e) (w 0x15fc2c0451f897a 0x27a441883f507a2 0x13c25e812b06ea 0x40c246847f023e)) (q (w 0x15c28f855308aa 0xca4289851705ba 0x2d9c3c5412b806e 0x6e40a840898112) (w 0x154c08d896106eb 0x12f4454807d04da 0x147c22a81030256 0x145c02b832905ba)))))) (q (q (q (q (q (w 0xdc09d80370a26 0x2441c98b6a8257 0x235c4bd85dd05e6 0x115408188c70b1a) (w 0x25dc194847f091a 0x144c3ee862b0fb6 0x1d9c28b84bd0fc6 0xdc16e80570256)) (q (w 0x4ae28985170aa6 0x3ae431342dd8a96 0x12342a3812a891b 0x1dd43b9862910be) (w 0x4aa246c04f00ae 0x151c2c745138a7e 0x256228bc12b0a26 0x31040b7851f8536))) (q (q (w 0x1e2c3fb875b1016 0x61428b85ed1bfe 0x144c2a3883d0546 0x4ec027812b05ba) (w 0x23a445b4513806e 0x31bc08189f91152 0x1224289854713ae 0xb74246812b006e)) (q (w 0x12360fc8bd68913 0x108e20c84231a7d 0x1dbc1008e4f11f5 0x1d742a581850a7e) (w 0x1dac09d804f0e82 0xdc46d812b00ae 0x14544068bb08a27 0x4d41768b0d05d6)))) (q (q (q (w 0x144c22a811f0232 0x47e01b812b0912 0x4e434583d71df9 0x1d74316853f0ede) (w 0x1dac42f87750ec6 0x4ac2a581851c9e 0x15c244803711b6 0x26fc0a84513809e)) (q (w 0x144c136811b12c2 0x47c4fc88a90276 0x4ac01b84550206 0x5bc3aa411b8912) (w 0x304698411f8fe2 0x4d409c86bb0d2e 0xdc16e8731009e 0x1aea16ec11b0e9a))) (q (q (w 0x139428f44899216 0x145e29f87dc8a27 0x22a443089bf0e15 0x1d9c637810313f2) (w 0xdc095811b05ba 0x20cc560403780ae 0x1d9c23f8aa10eda 0x13c26984870916)) (q (w 0x14fc289876e8257 0x6142a3876b02de 0x1dcc31885b70a96 0xb76027875d0e82) (w 0x2cdc26488bf0d5d 0x1d9c16e85970bba 0x1b4c26988650e82 0xdc3b1812b091e))))) (q (q (q (q (w 0x7a216ec04f00ae 0x1a2c037853f165e 0x152c0c280570ec6 0x151c3b5816f009e) (w 0xb742a58143030a 0x1d043b180370256 0x1642095c04f00ae 0xb760278da112ca)) (q (w 0x1a5a289c8150d31 0x3f4412458190ce 0x17dc37086c10b1f 0x182446c447988f2) (w 0x19fc271822d0b0a 0x2d44289816f0a3e 0x15140c28479027e 0x13c14d883d097a))) (q (q (w 0x1aec09f858088f3 0x61423c8e230182 0x1dfa23cc04f0a8a 0x1e4492451395a2) (w 0x16466d386e68b03 0xb7428984791b79 0x1504243893b030a 0x13c01b847f0a8a)) (q (w 0x36ac3188dc088f3 0x11e4503851380f2 0x13c2a2818505ba 0x1d0c2fb8d7688f3) (w 0x11e43a687590ea6 0x11e60278541107a 0x612302c04f0259 0x111405d854f1c46)))) (q (q (q (w 0x2194269804f06e6 0x1a6a313c03705ba 0x2094360813f103a 0x305c37087f901fa) (w 0x255c3fe47118536 0x1c4456847318dce 0x11fc41e88970e62 0x1cc602789b68e23)) (q (w 0x2132405c0e70b15 0x1dc31a480d809e 0x23f41028207101a 0x1aec41280f701f2) (w 0x1f8414d87090fae 0x4fc40e869681ef 0x1dfc3ee829b01ee 0x36d438886dd0fc2))) (q (q (w 0x20f416e8479112e 0x1c7c3a940f78c4e 0x11e444b80f70e9a 0x3de0278627107a) (w 0x1eec2728cdf0a3d 0x1dec3e187490f7e 0x61207cc897107a 0x164216ec04f1b52)) (q (w 0x13c0c282dd1b36 0x1f846cd87dc85bb 0x152c0c280f905ba 0x13c07b85470a7e) (w 0x1a341cc8b3885bb 0x147e0608e2288f3 0x5bc23c813f0d62 0x61407c82dd0f02)))))))) (q (q (q (q (q (q (q (w 0x3dc2a3853f0a96 0x369c36842dd809e 0x3e416e85918e9a 0x151c29f854b030a) (w 0x111207bc04f01ee 0x123c07b40f9822a 0x147c36040f7806e 0x189e28f86ba85bb)) (q (w 0xbac0dc8c7902a1 0xc44204857f179e 0x2e942808c228c6b 0x17dc35d47118622) (w 0x219401b471f8d82 0x15fc63c82ea909b 0x504188871101b6 0x150433784450812))) (q (q (w 0xd8c49b836506e6 0x1d242c786b690cf 0x1d4a45bc7b70db2 0x22fe41e8c1705ba) (w 0x22dc45f86270e99 0x10f41d081a28c4f 0x2ee40cf839b05ba 0x16142af856301be)) (q (w 0x348c1888c670aae 0x28f45e742dd897a 0x2c54368455f8622 0xb7625e880b05ba) (w 0xb7414b84890e99 0x15fc63385631772 0x189c30d855f045a 0x2d444058409116e)))) (q (q (q (w 0x151449d81850282 0xd8c49b814306ca 0x13c43384bd107a 0x1c4431a880a85bb) (w 0x12f416e85530282 0x21341b1893710ce 0xdc07b812b08fe 0x2f3c2be8c6685bb)) (q (w 0x1a22244c5150a16 0x250459e457d938e 0x2d4424483111016 0x504027854b030a) (w 0x3dc16e84d30286 0xdc24780370256 0xb7622a8bda81ef 0x3a9a244c19b031d))) (q (q (w 0xb7407b462798f6 0x31e41774635806e 0xb1c5d080db0a22 0x2cdc2048d690992) (w 0x115443285dd17f2 0x2d342a385970256 0x18d601b80f70c6a 0x219463c80db166d)) (q (w 0xb0c7888ad71622 0x19342ee897f0576 0xc4463383bd089e 0x3dc2cb812b0c6a) (w 0x3de01b848f006e 0x4ae01b848f0895 0x14f465188a91455 0x26bc4aa886509a6))))) (q (q (q (q (w 0x2d44302407d80fa 0x67c1cd8bb30897 0x24f45d2831518f6 0x28fc44e80bb01aa) (w 0x137c26884450af6 0x219426983730cde 0x1f425e865d173e 0x3dc21180370916)) (q (w 0x144651412b8256 0x393c54c44238a7a 0x152c0c286d30ece 0x123c02780570256) (w 0x3d45a1457b806e 0x134c4b088110c6b 0x1f42a3854b0a2a 0x3dc2bd812b006e))) (q (q (w 0x50c20e81848257 0x1dbc24785450da6 0x13c3b980710c5e 0x3dc09580370ece) (w 0x3b04221441d80ae 0x1f426984bd09ba 0x108c1218bcf171e 0x4ac20e831101ee)) (q (w 0x151c776407d806e 0x90c5e781bb0a7e 0xdc095841d00fa 0xdc16e807d81ee) (w 0x2ec727812c8257 0x134c43285dd166e 0x61402b804f0b2e 0xdc03e812b0a96)))) (q (q (q (w 0x24c463d4057809e 0x55421183150632 0x34fc2048b4b044a 0x2a04147412b8b2e) (w 0x12f46f98cc90c9a 0x2d2c1218d3f0256 0x134c479412b8b2e 0x1f42cb812b00ae)) (q (w 0x93a01bc03701ee 0x2f7201bc037094a 0x15e01b85290a42 0x1f62db85bd100d) (w 0x1f43ab85b10eb1 0x40c6378a6e81ef 0x2e6c06b81508257 0x13c217412d852a))) (q (q (w 0x4be027812e830b 0x10ca16ec04f08f5 0x13c21a441d809e 0x10c60278430885f) (w 0xf22219c04f08f9 0x13c1e543c9809e 0xf1e02783c68797 0x264221ac04f1405)) (q (w 0x13c4d44443809e 0x11f60278a1a88f7 0x23fa26ec04f14f9 0x13c4154521809e) (w 0x19be0278a3a8af7 0x2a92388c04f1831 0x13c52d480b809e 0x20ae0278ade9023)))))) (q (q (q (q (q (w 0x347a426c04f19c5 0x13c6c04867809e 0x22de0278d30913b 0x20a245fc04f1339) (w 0x13c7644829809e 0x235e0278d4c918f 0x3a2246cc04f1555 0x13c53248db809e)) (q (w 0x23fe0278eba91fb 0x3a92498c04f19d5 0x13c64f4955809e 0x1c6027807092b3) (w 0x27324b8c04f1bc9 0x13c02c497b809e 0x25f60278dd080b3 0x3a424c8c04f1d05))) (q (q (w 0x3d4219404f809e 0x30c09f86c49327 0x27400286610802 0x1cc03b869f082a) (w 0x2c544e389570866 0x3f438c87a90252 0x1ce3e087df0742 0x2db204ec0fd0251)) (q (w 0x25fc2f0861504c6 0x14bc29883690b42 0x10562d086110f56 0x2f8c30c832516d9) (w 0xc963d5897f13aa 0x249225bc4f3096d 0x147c3ab499d81f6 0x12da4d4c73b1bc2)))) (q (q (q (w 0x57c27982c10e4a 0x50436289a9150e 0x15142a085430f82 0x1c9409d84cc8e4b) (w 0x20242a2873b0a7e 0x21043b844cd950e 0x1c9455782ec8e4b 0x2db40e8821b19ee)) (q (w 0x18242b681f90336 0x223c2ee826515f6 0x129425384f10fbe 0x150c3e0847f10ca) (w 0x151439d853f0ff6 0x13343c3862d1012 0xe841e647258f56 0x33dc3ef89a986da))) (q (q (w 0x1f440eb8b6d0442 0x158c4f28bd50c2e 0x150c3e085690ace 0x15043f9853f0ff6) (w 0x18b440485450e76 0x159e39284cd0f0e 0x24ec5e48d7d0ad9 0xd9422f84148ad3)) (q (w 0x15a426183fc882b 0x1c942b384151792 0x13343c3862d1012 0xd5452244158f56) (w 0x165c29783690987 0x18b43be44cd942a 0x31421845678faa 0x341421847258e86))))) (q (q (q (q (w 0x1ac431686c89367 0x1fdc3168780936f 0x275630e8184939b 0x11544ebcb9f1135) (w 0x284668787409407 0x28663d9862d0ef1 0x107250dc485146d 0xa0250ec61d018a)) (q (w 0x50c78d4a2982de 0x150c3c986b51432 0x22e470580dc9457 0x61e01981a5030e) (w 0x1b02299c5330d21 0x1a9435d86b714e6 0x1a462a18f1d1e36 0x329c51dcd050c09))) (q (q (w 0x192410f88ef030e 0x4ec5a885330d22 0x150c25e859b0286 0x286a0c3c5450126) (w 0x39dc3e246918742 0x286e5b4849e91df 0x159c4db88ef0c5a 0x28ac49d83fd030e)) (q (w 0x15042a185450126 0x1194266846908aa 0x14fc50185d90baa 0x226c2cd8e28830f) (w 0x19dc06188d891df 0x4ec1e087930d6a 0x5c12787970282 0x12ac685800d0026)))) (q (q (q (w 0xf060c385451792 0xfac49d84cd1431 0x18b43bd43c18782 0xf0425544cd8f8a) (w 0x117c2554187830e 0x117c2cc8997030e 0x36aa0c3c415030e 0x342c74980790c5a)) (q (w 0x126c2a18545099a 0xf060c38a190206 0x342a316c62d0ffd 0x150c2a284cd1cee) (w 0xf045d58135136e 0x46a1e0c567030e 0x61c20a83c10a86 0x181208dc49b1432))) (q (q (w 0x121c4eb43c18176 0x13c443249d78b2e 0x275c22a8a038bba 0x1d224ebc5970986) (w 0x1d42515c7b51ada 0x1ab2521c7cb1ada 0x293635c8a459ada 0x2d44527c84d1ca9)) (q (w 0x50c2eb8b3514b3 0x4ec24a83b90a66 0x342c01b889b11de 0x150c5cf854512ee) (w 0x61c4eb811b096e 0x61e0c384a5082a 0x1afc36f83a30ed5 0x12561b6841c8773))))))) (q (q (q (w 0x98461a44b78c3a 0xac477c88f313e6 0x1dac1198a428a67 0xe843a949778ea2) (w 0x296e6c784aa9487 0x1f1c36d89e70ec9 0x12142bd49e78faa 0x15bc2a2853294cb)) (q (w 0x4ec54388ed030e 0x1b741d186ba8a67 0x340253ec13b0282 0x4ec549c1291162) (w 0x29f653e87669533 0x30c35280e10d91 0x4ec53e83fb1532 0x29f654381870282))) (q (w 0xac4147822d13cd 0x29f4543813b00c6 0x2f242a180569533 0x1784275841b153f) (w 0x2a1c530824f0bca 0xaa188aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(27,133605495595214),(39,927827291252580374),(41,914334090999971996),(43,69521389061617488005497026),(44,1117019164378587264),(45,36876591452328371157786674),(46,1121514516997619865),(49,117660227911766),(50,497712046973484638866670493838),(52,118761684787223),(56,136352395354240),(57,8929151940276521885725),(62,136355683164215),(64,7933036814230610911367),(65,4868362675143939162794154221756555),(68,138554572800129),(69,117659959230615),(71,7600923284684384100394),(72,8965964399368870363290),(73,133604085973038),(78,6107144214),(79,282270278373146871828672757766),(92,64079857665644473118539925),(111,98968060395688),(112,68725584314397),(114,1080966173405634672),(115,7969961829223347151000),(116,806203161198420015),(123,136355683680375),(124,972895730300215343),(128,14942272563556993163270),(129,121509458231453),(134,4464630041924447559750),(135,105558351282222),(137,8486322008206566809616),(138,10134085679),(141,9298280541960866373746),(142,62871116281940435107168392),(143,8855473083357954695207),(145,5030616984796866462430324786208827),(146,117660630597718),(147,1116971880478793743),(148,213014),(149,8929264584699810431133),(150,532372856547274895651708911754),(151,1745010702),(166,194621209395299),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,873793445264703622),(177,107214464712872),(181,544992186337779753),(185,10847144907794660253702),(186,88859811120687052400967720),(193,819750800968704134),(194,531473140380483654),(195,136905371951218),(199,76473745663680668939780273),(209,65289927034748691030958154),(212,1089998668676251814),(213,851243555451494426),(216,4929100957977402469016370397888576),(219,1080990366620901488),(223,837765199746654346),(224,1053944579064430763),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(230,2332724720236450689190755142156294),(231,9335174029561080512725),(238,1139547611231649980),(270,75264598469620857803808968),(274,8966158069546815512711),(276,1080969475564880016),(277,355820107844632593),(279,562982392705753130),(280,2028404386284037923462673126735878),(282,11289920813158069854226),(283,11289920815357093109778),(292,837769598330101906),(293,1089973376620331187),(294,1089971177462849682),(295,14497276099),(296,576527277119471671),(298,75264635336085756714516649),(299,37178785752499914044407826),(310,73449401725068868234485894),(311,1085484072456175761),(312,4390680905253208326191),(315,20273039378020927273554197639621591080),(325,594280738807008908822534692914),(328,8966158070098450620623),(337,138555110064257),(343,1085466477786890318),(355,9187577545776375971992),(366,549489738181591066),(371,6936818046012461760659),(382,544983387358937113),(399,869295894897729693),(402,344407132494865709647399113278153024577650),(403,1139514620849135674),(404,16913350779),(409,292766964819296281),(429,2028466291749516060052333485178886),(439,4243215057748501389391),(442,7158178969948368552070),(444,73450250387850510396645450),(445,1040450275608019079),(446,1035945575865450695),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(451,1139547609419415733),(453,995413729243398294),(455,9187347846252058771629),(456,113262650056719),(460,1080969473349263407),(463,1121529912375042229),(465,47832715468825),(466,1139529466940817602),(468,113263389532298),(469,128656552321162),(471,8966176069101918019757),(476,8486340029209193005143),(479,8154384215269987958920),(480,1237006),(483,43985767317574),(484,43985767317518),(485,43985767284750),(486,43435675926542),(488,616567893005251421378190950552),(493,954878033860771985),(495,76171181775508933567774767),(503,623997044361407791257462661287),(507,119310703411353),(508,1139544862049927341),(510,136903761952962),(511,9187564044322335940742),(512,12470512451469814947858),(513,12470512453668838203410),(515,623997044361407791259945992392),(517,133055269994707),(518,117661972979858),(519,133055135768722),(520,133055269986450),(522,1121529364296507506),(526,531473140380385302),(527,623997044361407791257462669479),(529,1094478076094898315),(534,65426780905486),(535,531472590289027094),(536,531473140380483606),(537,549489187821797402),(538,68727396524097),(539,977399330868134008),(545,8389599347),(549,113259361722390),(551,1121515618656944322),(557,977399330331181209),(561,117659959230490),(565,1121523314298642585),(567,1121515618254315714),(569,101713416036412),(571,549489738181656650),(572,72542633375163836296192038),(573,3959660566),(574,70376932171831),(580,76473745663680668939722921),(582,927838839681441834),(584,1139532215182966941),(586,4353895520541424082966),(587,4501523517975896342554),(588,869297544769151130),(589,138551351058522),(590,463918595744325646),(591,5838675982),(592,7600761188635789377614),(600,194621209362531),(601,118211795427475),(603,4759723890163034218518),(604,1090000867967975594),(605,16242262243),(606,15705358563),(607,576527280676577368),(609,16376553667),(612,75264598384044767362359447),(613,5050914272049327507766869122212040),(614,1135020368680984654),(615,1022381993511927846),(617,1139532216323989698),(622,70376462540859),(627,139104060121269),(628,75264118741673954950840514),(640,9335151511563211866289),(646,76473708765686171906408642),(649,74960485068463779776946223),(651,15771500634),(655,43434400669721),(656,783682963769843762),(657,307042983687456028022492430370),(659,76473524289237685599068354),(660,69521204589670402503540930),(665,75264524574537828997193857),(669,1135037413930541228),(670,1094478076094898330),(683,1139544862318100653),(684,16913416315),(686,136355683942519),(687,9334921798841399476370),(691,1135024766727495766),(692,626472924403049029367143874736),(696,131953878589552),(701,414381199000559645),(702,819734302320672794),(704,5301985306),(708,1094498969097773234),(711,50031470288921),(712,819740899390439471),(713,116009685147786),(714,972895730904776839),(724,8486340029208656134223),(726,9298262511619103187123),(727,9298276039463032750258),(738,123314861355260900778098742),(741,131954348261404),(743,9335047915026075148482),(745,9150639016132104618097),(749,131957033476281),(759,1080949679992725521),(770,180238),(771,36876591452328371157786706),(783,76473745663669672883962008),(785,626472924513770026206316077244),(786,972895731106586825),(787,9335174031206992150696),(790,1135035757615726657),(794,1269911),(795,563012083009683516),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,950361788171845811),(799,15089733908562725388294),(800,15089887040847405711394),(802,14499591230488700059682),(803,118479158076802384079274038),(804,963869287847886934),(805,3187043),(806,1139547611231617208),(807,16949685320931284596141119062757670946),(809,3350823),(810,131953140301902),(812,10469466134),(813,80273610948675),(814,1859759),(815,9187577545772281372720),(817,12507189738243388162054),(818,1035908187906162790),(819,3219811),(820,1139544861915488429),(821,3285347),(822,3285357),(823,68727396507755),(824,1089951383434608754),(825,74961887138102021326233614),(826,1080944184179867760),(827,702641815480746012),(828,1116972981198831736),(829,1053922586415644778),(830,1139544861915586754),(831,544971292731129894),(834,5838921754),(839,64684468167423723425685638),(840,4612167953620597694493),(852,684627416971264024),(870,1139543211440218306),(871,8486331036855090684078),(885,1080970025924165711),(886,4722875425365357355033),(888,819735405792378934),(890,837749804301860922),(891,864771402066083904),(894,4243165518152532975642),(895,9335174027911947329752),(897,927821796849270862),(899,7121285487298574753916),(901,80273610948698),(903,118761216123083),(904,70376462573671),(905,1135041812513890484),(907,626472924366164548418442690754),(909,50033617985565),(911,128653062004760),(912,1135006073687965820),(914,475423985564206457185634877465),(915,1121523863249158325),(920,5301780497),(921,1080980472493310064),(922,842272098110234792),(923,138550679920694),(926,133603750527158),(927,851250702679736368),(1029,70376462573655),(1030,3691192334),(1031,128655075270710),(1032,70376663900219),(1033,26391433527313),(1034,576496490189807633),(1035,4353895526037841174575),(1036,927843787483865110),(1037,103366643826715),(1038,576522879072927761),(1039,4243165518152532975645),(1040,1117021362663121002),(1041,126456320278555),(1042,3691200537),(1043,69520134534379144305860742),(1044,70376932450407),(1045,70729761325719340385222670),(1046,752166015937077346),(1047,101167352135703),(1048,968386083359498375),(1049,15704998011),(1050,136354878636151),(1051,6107389966),(1052,1139547609755230402),(1053,136353804632183),(1054,136354878374007),(1055,8855198355534348337206),(1056,481917598943272974),(1057,8965991420966902775942),(1058,1135043461982617785),(1059,508942495175229478),(1060,118211527385238),(1061,8590934134),(1062,10469466126),(1063,9003105606937009922230),(1064,139104596893867),(1065,1117024664419229808),(1066,1121523864993988761),(1067,1139547611231568050),(1068,7084400972808057208860),(1069,8929287110393790283914),(1070,963850593868234838),(1071,16912957563),(1072,707150362641645626),(1073,1134987379708313724),(1074,139103053611202),(1075,32439284244505),(1076,116562259992770),(1077,954878032853188672),(1078,58033752512761016609267776),(1079,1117005969500332110),(1080,963875885588340800),(1081,9150548936445525671993),(1082,1135024766056366199),(1083,1121530462063755417),(1084,9187573042176412975271),(1085,126456051982426),(1086,869297544769192109),(1087,1139516821147631770),(1088,846779546229497995),(1089,14430003350),(1090,1117025761380720704),(1091,1116998272918937664),(1092,1085473625686343855),(1093,1139547611231699122),(1094,138555109671041),(1095,9335174030109896622264),(1096,6604483882421530288210),(1097,1117010363989803073),(1098,1139547611231748312),(1099,136355549544577),(1100,136904768676024),(1101,1099011914909532372),(1102,927847088032055318),(1103,9150449851754151936057),(1104,1089997560506671187),(1105,1134992872366907451),(1106,9298276039460415529135),(1107,8486340029205837258813),(1108,972895730502393991),(1109,1135007169977966695),(1110,783706608773414958),(1111,972895731307430035),(1112,6107389974),(1113,1035923583082487942),(1114,133056343752823),(1115,3154296849),(1116,73450729886136376067539078),(1117,69521167570066619963170950),(1118,68723839270941),(1119,67078129066049),(1120,1116994424628682904),(1121,4612235521361185693788),(1122,1035927975893524519),(1123,1135043461781520496),(1124,6604483882421530288226),(1125,97309933518862),(1126,74961887021007882399752251),(1127,102816753819802),(1128,8486150848333935501359),(1129,549489738181656602),(1130,1135043461982617789),(1131,927843787484020783),(1132,50029725401102),(1133,69517588577404914498134038),(1134,9039481125597648617532),(1135,576496490458243089),(1136,1053944579265749130),(1137,626472924366146514227314466984),(1138,515026885143185120322344460348),(1139,103912439291960),(1140,1022419930287661190),(1141,7084369458607325446191),(1142,76171218835662160956563612),(1143,75264598406561666725937320),(1144,9150639005139001606187),(1145,1121530462130938039),(1146,463901001343385614),(1147,8154037410059590205548),(1148,1117021365884346474),(1149,463901001410535438),(1150,8855401027965893673072),(1151,102264245444630),(1152,576496490391207965),(1153,4243215040154167599151),(1154,1139544862318485724),(1155,508932599234830350),(1156,1117027414004408500),(1157,531455546046693401),(1158,9335174031210683621558),(1159,139104060407989),(1160,1085473625686335657),(1161,806209208243904550),(1162,1099011912761753775),(1163,132505916866767),(1164,1139544860908855483),(1165,623994323983012571395736059946),(1166,481935193277063238),(1167,8375668589010365948038),(1168,98967590625448),(1169,76171182126824894981734459),(1170,213006),(1171,118211393167510),(1172,7084252354570109820987),(1173,8966171588593846730898),(1174,1139532212162674826),(1175,995380737988059218),(1176,1974318),(1177,972895731106144403),(1178,1103501219409182857),(1179,119311441690818),(1180,7600900817820719300686),(1181,132505379938498),(1182,1116998273120706712),(1183,7084387452663326171179),(1184,1269774),(1185,623997044361407791259610415304),(1186,4353900032388126662703),(1187,302093037177474007727421743159),(1188,1053937981860438171),(1189,1134986279256711183),(1190,9187577558973267247304),(1191,1117019165250478158),(1192,8486326530506415587462),(1193,972895731106586831),(1194,113262180294678),(1195,481935743771074589),(1196,117655663566870),(1197,1094477526070509718),(1198,508932598966394894),(1199,64682844520629929244934158),(1200,1094477526070542490),(1201,869297544030929050),(1202,1117005970171502670),(1203,9298086840439994327101),(1204,4169428061659701846030),(1205,9335147005214604058805),(1206,977398780709625990),(1207,963872585308356635),(1208,8929278100444950822976),(1209,1121530462131003561),(1210,100616656593031),(1211,69521130672074319201091640),(1212,67624327675960),(1213,70729761370772379223457818),(1214,599232499849341927386772070422),(1215,136905573990569),(1216,118211594494102),(1217,819734300642893839),(1218,819750799357165583),(1219,131949650641003),(1220,1080982672120594589),(1221,1134992877669023791),(1222,5838684185),(1223,1094498968359362743),(1224,837748699420811286),(1225,698125018559299658),(1226,136903627784342),(1227,1121530463808848081),(1228,66524816048184),(1229,58639839069354977142194310),(1230,3959660558),(1231,563012083009732682),(1232,1121529362552316105),(1233,481939042305957930),(1234,134702725243050),(1235,1121502422705299632),(1236,3948067152569081389070),(1237,1040449725517127830),(1238,133605831123122),(1239,1099011914909311159),(1240,1121530462131069129),(1241,64684246648837511576215634),(1242,1035933479626268736),(1243,1135012669415235608),(1244,116010826260627),(1245,50033080901649),(1246,50033618018329),(1247,8966176068551893532811),(1248,1035925232752582790),(1249,50033617772569),(1250,10402586649),(1251,5301813265),(1252,4501523500931586908202),(1253,6825871834553210798184),(1254,1135033562820517990),(1255,66524816048153),(1256,544997684231815238),(1257,1139544862318362829),(1258,581012736281559110),(1259,1139547611231822045),(1260,9334894775043940892811),(1261,1035943925054292115),(1262,8929093428670369226921),(1263,5838921742),(1264,1139544311153000629),(1265,9187577558973267239112),(1266,136903963369680),(1267,9298122885734922371122),(1268,118761685926023),(1269,1040450275608289415),(1270,76473524050518865519804555),(1271,846779546028187787),(1272,1089989871509561545),(1273,8486331036855090659496),(1274,562985691509047338),(1275,4501487489728901693519),(1276,1094493471136735379),(1277,1139544312226742453),(1278,869297544769175725),(1279,15906570445),(1280,1121529914053157077),(1281,76473745668184817719247042),(1282,118210788794518),(1283,136352327802970),(1284,1121529913046393045),(1285,1121529913046130869),(1286,1121530463808970968),(1287,9187564034979104710865),(1288,69520097636370898410143791),(1289,1121502422369616022),(1290,1139547611231781084),(1291,139104530301141),(1292,138551552901249),(1293,7600923297329841561625),(1294,4759656335617726799897),(1295,544983388030165042),(1296,1080992019110232231),(1297,56826413432934087280435375),(1298,1116992773347090489),(1299,1121529911972389045),(1300,4353895502396998934550),(1301,7896134305131719491634),(1302,133055337078985),(1303,1040450275608510671),(1304,544999334170386520),(1305,468430992672743503),(1306,9150449851752541798464),(1307,414381198463688733),(1308,70376663900251),(1309,117659959230478),(1310,6936818042713121456274),(1311,1094477526137757862),(1312,4612194984015730270287),(1313,8633895931661332865078),(1314,6715299437806151417880),(1315,73450729886136926427529384),(1316,8633918497494601515146),(1317,680106771759169623),(1318,7896026202246511738904),(1319,12483526670),(1320,95663619170363),(1321,851282596369686674),(1322,563012080190840880),(1323,1139540462862344379),(1324,927843788289867823),(1325,9187568538578396356792),(1326,9298280542513307295960),(1327,9335151511563212128460),(1328,9298280542513911234761),(1329,1094477525197996179),(1330,562999986703786013),(1331,819713961355730998),(1332,133055471313042),(1333,10402586679),(1334,9335147007963584700620),(1335,1089998117913944265),(1336,968386083560824967),(1337,563008783400951837),(1338,9335169527061703000269),(1339,576522879072960559),(1340,972891882144678045),(1341,576496490391183385),(1342,9187564022332908380247),(1343,128655746359360),(1344,14564352151),(1345,106994436554917855330123818),(1346,62127709175825),(1347,139104932995265),(1348,1080970023910899791),(1349,8929264569304701395113),(1350,1067477914444718154),(1351,1139544860908806301),(1352,626472622208523650349258932396),(1353,102265051111446),(1354,55617339760076063580045335),(1355,9039454100151123853394),(1356,75264524565530629742182529),(1357,819754099772031030),(1358,549472143847800861),(1359,72846267106951045410521282),(1360,75264561580628063406268600),(1361,391856600035541009),(1363,968389380350853254),(1364,139104060350652),(1366,1139543762806513837),(1368,1139540462862295197),(1369,517963990832963606),(1370,103366643630131),(1371,119311374639250),(1372,4501298320399321505818),(1373,41875732786451682312077987517155360936),(1374,7383104141735320859482716518301739),(1375,6899906535768945041547),(1378,1089989871509602502),(1379,7600896313670597566522),(1380,8929273589150286250185),(1381,1139544311555875029),(1382,1139544311555596466),(1383,1139544311555612853),(1385,1103448436743397464),(1387,1139516821147566234),(1388,15436898511),(1389,76169411027718040785748122),(1390,1058449279075721355),(1392,1121523865061171353),(1393,9187518998982964994201),(1395,1139547610493149365),(1396,1139539913106481325),(1397,1139547609687875765),(1398,8929070911221921120426),(1399,626471715514145429128184512692),(1400,8966090515553747280019),(1402,4280162589091381600311),(1403,8966135550998922846354),(1404,517963990832963609),(1406,1121523865061089449),(1407,1121523315305275561),(1408,1094478076094881962),(1410,129205502001216),(1411,1103514961828012178),(1413,1139531665762648237),(1414,1094478076094660755),(1415,1121529913046163637),(1416,103366643761299),(1417,481935743771074586),(1418,6107144206),(1419,486447590205251631),(1420,91812442529806),(1421,50583642456123),(1422,4501487493026295537711),(1423,103916131229862),(1424,873796744135131270),(1425,8966135548799832473746),(1426,8486470663288824971398),(1427,16616688737389691836617105506075492358),(1428,563012080190840849),(1429,1040432681274695830),(1430,1139544310817661106),(1431,8855274904080005603375),(1432,9335137972173470589105),(1433,3837386685927263756335),(1434,1085473625619234989),(1435,128107534688406),(1436,355810761995763729),(1437,133054732394574),(1439,55313890847087887261229070),(1441,1237018),(1442,1049465171377447046),(1444,544971292999614493),(1446,9335174031210683580598),(1447,62125561430033),(1448,113259361722383),(1449,50031738937369),(1452,62126769537071),(1453,48384350765111),(1454,1085466478122246234),(1455,7600896313671134404686),(1456,1080966175620202523),(1457,117659958960218),(1458,1135024764043100186),(1460,927847080649941007),(1462,1089970077414260850),(1463,869293696008708231),(1464,58640023505268317957251218),(1465,837768498281513018),(1466,98967590600794),(1467,36876591452328370083913778),(1468,116006866083869),(1470,864790096045736000),(1471,58035339234529919429312576),(1473,864749957629435968),(1474,963875881091752000),(1475,102816753819818),(1476,76473487157030168680571050),(1477,121510397894802),(1478,9003105604190109843602),(1480,833262149740863630),(1482,1099011912359174291),(1483,73450730012249808406995078),(1484,43433863757862),(1485,968374537145409671),(1486,85767209050159),(1487,1974499),(1488,1139547611231781052),(1489,7600878270131204579382),(1490,9335151511563211866284),(1491,626471413208682846405227020459),(1492,1139513522210095274),(1494,1022384192871030826),(1495,508942495712141337),(1496,7969961829223346929810),(1497,116562259886225),(1498,1080992019110371495),(1499,9187577558973266985127),(1500,1139516821147680944),(1501,9187564045973885362352),(1502,1139540461520175292),(1503,481935193277063182),(1504,74962293209714411527602344),(1505,1139547610761617589),(1506,9335174003719671251113),(1507,42041886290874138732861959307223441552),(1508,1085488470972596418),(1509,35667554821614120783503385),(1510,1139547610493419701),(1511,1139516821147631786),(1512,66800235601394356569202717),(1513,302093037140544497380322107442),(1515,927820691297132586),(1517,5132066197314314349865052107456704),(1518,599232500218713724553526886600),(1519,1121515618388508818),(1520,819734305005428752),(1521,76473561164692741804105885),(1522,1121502422369714342),(1523,128106997809320),(1524,74959009283906837427200087),(1525,1121523865061171383),(1526,4908912641489139218137072927146134),(1527,134704335896755),(1528,1080981022584717456),(1529,9298212923638247186507),(1530,1103483076057931942),(1531,75263602232830543892242582),(1532,70428415467721786926940354),(1533,1139516820946280621),(1534,8929061902373466046630),(1535,1121514518809747640),(1536,13893058683),(1538,138554639351886),(1540,563017027590438941),(1541,927841582420713487),(1543,68723839295536),(1544,1121529912375025817),(1545,4612235521359776063517),(1546,70376932425807),(1547,576525630670856271),(1549,62126769504303),(1550,1080994218401956011),(1551,1103488024195801264),(1552,9150688559029829476539),(1554,128657693171867),(1555,101713214709789),(1556,74960522106096258035064984),(1557,1139516820879220912),(1558,869298094457921712),(1559,9187577539179641839799),(1560,75264635363083714307678358),(1561,103916131229846),(1562,599232499111769452597506064552),(1563,9298194954321929101383),(1564,73148498557346151113310342),(1565,101167351849095),(1566,75264635363083714307678375),(1567,133605830647955),(1569,1080981022718935184),(1570,1099011915244781735),(1571,1121530463808970936),(1572,76171514204269011489185942),(1573,1116991675178483832),(1575,9150688575523980214422),(1576,85772310077578),(1577,819740354534367366),(1578,70729835225347756234227850),(1579,9187564022332975931565),(1580,103366643605651),(1581,8633945524040772264110),(1582,1089956881395236911),(1583,837749804301860987),(1586,76171477315281164759916679),(1587,1139544861982597307),(1588,132500815208463),(1589,623996742166819330510323900585),(1590,9335169527061702738093),(1591,995414829090488477),(1592,73450729886136926427553966),(1593,321265438430319699119964784956359499186314),(1594,6936818046562217574567),(1595,465521978879489530049099808910),(1596,10470252679),(1597,124806650757288),(1598,842273747646120104),(1599,98967590600871),(1600,810742502202335366),(1601,869297544769167533),(1602,1135041812513841332),(1603,8929151952371149840465),(1604,4243233078744013488178),(1605,9298249016208954138736),(1606,9298240005716869087344),(1607,1116978477884440669),(1608,4746470121423339370177796216602652),(1609,7121289990348647784615),(1610,1121502422705234089),(1611,1035941176207663182),(1614,4612194984015327404061),(1616,7121285486199533084817),(1617,1094478076094898346),(1619,1094477526137757831),(1620,6899911046515666509959),(1621,1094498966681591986),(1622,9335169527061367193780),(1623,5132063722038993922395282962063532),(1624,121506437939338),(1625,9335151511560124752044),(1626,136903225057464),(1627,1121515614361501830),(1628,842270998262898835),(1629,105565599522880),(1630,968375087236792467),(1631,8523238036351483216022),(1632,7121285486749288890539),(1633,76171514204269011489185972),(1634,9187568552321285021865),(1635,9298280542513306992820),(1636,1121521114201645228),(1637,1067448780742549642),(1638,1139513522210095258),(1639,1121528812863414441),(1640,810742502202212376),(1641,1053941280395296874),(1642,50033081147409),(1643,846779546028318867),(1644,1139547609419391129),(1645,16241778811),(1646,927840490828922958),(1648,10469466139),(1650,4243233079294843084879),(1651,69517477865425720410857519),(1652,136904768725176),(1654,26391433494545),(1655,1139547611231748280),(1656,486447588594638895),(1657,481935191934722095),(1658,1035911484024741914),(1659,8929151952371149299727),(1660,1053968768856678506),(1661,133056343490679),(1662,117657945169943),(1663,8633913996085943459883),(1665,963872585039691799),(1666,117659959230487),(1667,810742502202146832),(1668,1035926881885814886),(1669,1425454),(1670,463901001410535441),(1672,50030933418001),(1674,8633724777281158995983),(1675,8486331036854822174771),(1676,9150620988537844391975),(1677,481917598943272977),(1678,47832514355238),(1680,4722875425365692973103),(1681,1139544311555645621),(1682,463918595677175822),(1683,36574359938862522055385113),(1684,576496490458308633),(1685,7932973744041330139274),(1686,1121523315305357481),(1687,43433930907686),(1689,133055269232695),(1690,1117019164310954048),(1694,9187406391946964574286),(1695,1099011913835569335),(1697,124806113878154),(1698,76471457997163812151713915),(1699,50033081147439),(1701,445710404151770950456138489943),(1703,833236304170287152),(1704,601695383127017796403838025776),(1705,101712409403439),(1706,9187347844052834156712),(1707,136905573728409),(1708,68723839295544),(1709,138554707361915),(1711,117659489091670),(1712,599219200853962210123991867406),(1713,4501492001575336108111),(1714,1094498968627724434),(1715,64684652625860011387723862),(1717,1121529912375124149),(1718,47832514355250),(1719,9298276008122253246514),(1720,3948044634570407501871),(1721,1121515067961442473),(1722,9298262516566905512115),(1724,62126769504304),(1725,990910679506084034),(1727,138551351009344),(1729,117659489140822),(1730,1139531664621674667),(1731,702640712814125072),(1732,702640712545919023),(1733,100059182243854),(1734,819750799357165597),(1736,126456051982423),(1737,9335174031210079502548),(1738,76473745663667471444754604),(1740,16242262139),(1741,544997681681326127),(1742,8633923006042031358099),(1743,1089999766509543502),(1744,128656685883470),(1745,1089999765570019392),(1746,7600923328665922953231),(1747,50033081049117),(1751,85772310036623),(1752,131951865233435),(1756,136349911810062),(1757,846779545692635274),(1759,6789226060323517489166),(1761,47832715681821),(1762,626456299680560257235109888134),(1763,5030616993865470451630607920750618),(1764,76171513983568989845381297),(1765,74961887160654662267519095),(1766,136351925100664),(1767,50031738871825),(1769,1116992773615968284),(1770,927847088837361711),(1771,1121528813870317752),(1772,117659958722583),(1773,256731570193645609),(1774,8966158054153451397289),(1775,594281947880267333963476230187),(1777,76171514204247570341306537),(1780,837769592356388891),(1781,1139547609419653304),(1782,481920898216353809),(1783,136347495391259),(1784,1117025762320244814),(1785,9335147005211651268781),(1786,846779546228940855),(1787,623997043402050974995499638963),(1788,131957099815024),(1789,1094478076094881946),(1790,126456924520550),(1791,138554572234864),(1792,8855491110951476633678),(1793,126458199982199),(1794,810742502202245148),(1795,1080962878159519856),(1796,9335174031211085889705),(1797,8966153571994233585811),(1798,950362888019001491),(1800,1121529913448792245),(1801,105561371598912),(1802,97312081043494),(1803,98967926169768),(1804,126456051982451),(1805,3948067134974747598862),(1806,16174760059),(1807,1089999767046414422),(1808,927820691297132582),(1809,5301985302),(1810,76471679376112044857458838),(1811,508965587872505873),(1813,8633913976300372017275),(1815,302093037177474016524588769367),(1816,1139535513248047272),(1817,136351656632410),(1818,9335151511563211907253),(1819,136355146326136),(1820,128658296496230),(1822,1094492369276207272),(1823,1094498966950027442),(1824,138554170097787),(1825,1117024662808698958),(1826,69521167673662056447795350),(1827,8855491099955487432747),(1828,1135043457754038391),(1829,1117024664687747178),(1830,1080963428250927248),(1831,927843781712404495),(1832,1053968764628787306),(1833,8855364976073895190575),(1835,136355549028442),(1836,138548129783824),(1837,126452226809958),(1838,15906685155),(1839,72542412068313880431288347),(1841,1139543209829400749),(1842,16241868923),(1843,102264782938136),(1844,1117024661198004336),(1845,1035927980054863896),(1846,133051108515864),(1847,102266796204086),(1848,6789226075723928920202),(1850,8855473044873370263623),(1851,47834057793561),(1853,1080925488522158127),(1854,1139547609419407541),(1855,9334921798841533825192),(1859,1053944577587634200),(1861,445710404151635808928454230045),(1862,117657945456654),(1866,126458199466074),(1868,8929075414271926919334),(1870,7600923299528864915503),(1872,47831910129681),(1876,9335174031208804188328),(1877,1080992565912625264),(1879,8965959893569615552647),(1880,1053939631262097546),(1881,9297843626821280489496),(1889,8966135552648190288023),(1891,136355684073591),(1893,1117025758159495184),(1897,1117024656970113136),(1898,1117025764601946224),(1899,1080990362393010288),(1900,1090003066655006832),(1901,1089997567486255182),(1902,1040450275608486038),(1906,9335174031210079256727),(1907,113262180917326),(1908,76473745663680668939780263),(1909,69520355917831526730317998),(1912,76473745663675169838137495),(1914,8855504605810728960144),(1915,47834057613329),(1919,1035937327380496551),(1922,1080990368768385136),(1923,1035945572509343772),(1927,9150512881256066572303),(1928,130304208887976),(1929,69518621698681124309262435),(1930,76473413397076021429518480),(1932,102264246067216),(1938,138550948782203),(1939,102266326073402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279254fc24f153d 0x177454f84190aca 0x2a8415d8c85141a 0x2a6422a844114c2) (w 0x28360c3856f150e 0x106420d899713c9 0x2a040568411081e 0x104650681870ade)) (q (w 0x10fc53085410701 0x61c2b78a8713d2 0x265c2998062932f 0x150468b453394fa) (w 0x18c4f382b111da 0x4ec0f0853308aa 0x10444988a7d150e 0x283c5e444118a86))) (q (q (w 0x14ce274805713ca 0x61c2b78a61049e 0x150c2a08455150e 0x541858c5891db) (w 0xa3c5f28ca901ba 0xac462b8cc518fa 0x4a46c38696932f 0x1ac34a49e780d6)) (q (w 0x4ec4f3860493d3 0x5044cb8d050286 0x15bc2088d0b11da 0x1c82208c545030e) (w 0xb0415d8e070c56 0xc4415d8aec91db 0x1c6c3e749e79772 0x18ac3ee86e30eaa)))) (q (q (q (w 0x279c15d8734941b 0x1f1439acbb9178a 0x279c39886a293cf 0x50468285510c56) (w 0x1efa4f3c7350286 0x279c53ec69d0e62 0x341420881430aa2 0x341453e49e78282)) (q (w 0x2e54621840c94fb 0x15442cb83110b06 0x1cc43e24a998cba 0x29f43158a990d46) (w 0x50468284110286 0x218a4f3c9e70aa2 0x4400a8bcf0c56 0x2dbc06f89211c0e))) (q (q (w 0x2d9253ec20f0416 0x1ba43f180fd0282 0x12945758a0d941a 0xd0453e813b0bc2) (w 0x283254cc41113ce 0x4ec53e8a990b46 0x33ea4f3c9e70822 0x1e1a506c26b0a9a)) (q (w 0x117457085e51aa6 0x1504400807d1a66 0x9ac67d854f0e76 0x8041388c1a94fb) (w 0x29f426b80f89533 0x9ac67d854f0e76 0x34cc22e8a0d0f82 0x1a41e5407d80fa))))) (q (q (q (q (w 0x3e63d5812a80d3 0x283426bce230f81 0x1f603e86c50182 0x1f4506c54f1a15) (w 0xcea03ec26b19f6 0x163c3ef4a7d8c3a 0x2a8603c8a0c953f 0x150c29f80730ff5)) (q (w 0x18844f2848f0dca 0x512552c541116a 0x24ec25385a1064a 0xadc55283f107d6) (w 0x11543d58a87111e 0x1f43ab8541116a 0x24ec50784e8864b 0xc9453087ab07c2))) (q (q (w 0x283e2a088b508aa 0x2de4552cb430881 0x29e437287df01fa 0xc944048a61141e) (w 0x1eac2a088b508aa 0xf742658868864b 0x153422a83250f56 0x1eac43284068997)) (q (w 0x11544f289a1080f 0x132e192854d0996 0x342a507c0f50251 0x80c5064a798aa2) (w 0x2abe03386049557 0x22d2560ca771419 0x132e2658ac38a9a 0x2004643842d0795)))) (q (q (q (w 0x132c3e08079064a 0x4fc73b86c4885b 0x1f4426587c1085a 0xf3402081e6885b) (w 0x2f4222863f06d6 0x1e430280bb017e 0x1b1409f8c5c8083 0x1c643d480f90082)) (q (w 0x200410084cb0f82 0x171c21485c5064a 0x10b422a84c500fa 0x136c05c80f2817b) (w 0x2154222803517e2 0x11ac06a82b7027e 0x1c643d480410d8a 0x200410084cb0f82))) (q (q (w 0x171c21485c5064a 0x1d5c57f89eb098a 0x2f44f2845500fa 0x72c19c4035885a) (w 0xa7c150864102ea 0x1b1432982010676 0x10a42e28035026a 0x187438c87e9085a)) (q (w 0xc9440085c700fa 0x2ec3984035898a 0xd601a8a0c8083 0x2e61558bf50bc1) (w 0x372205ec1651a5d 0x10414940bf8622 0x3ce03c81e902ca 0x1cec0a1869f1556)))))) (q (q (q (q (q (w 0x132c3e082b10a9e 0xd43c383251002 0x103a01ac07d0eae 0x23cc20d82b11372) (w 0x1f43ab88b508aa 0x1f43ab8beb17f2 0x22d422a87ab0996 0x187419b40f9806a)) (q (w 0xa5c17980f90f0e 0x72e20d840e82eb 0x17842f28bf91372 0x1f43ab87ab02ea) (w 0xd445a84550996 0xda41dd8bbc82eb 0xa863d58cb51286 0xa844f28ac9080d))) (q (q (w 0x17842f28bf90836 0x115426583250f56 0x5d60ba8035116a 0x115420383651591) (w 0xa861928035116a 0x1fec2a58c1b0e75 0x297424786e500e6 0xc9440086210542)) (q (w 0xd445a84550996 0x3e43c38175052e 0x2124020869e80e7 0x207434f404187da) (w 0x13a44f1841b1766 0xa5c03989e50082 0x22d407c878702ea 0x1eac26587c1006a)))) (q (q (q (w 0xd619288010c3a 0x13bc57f896d09c1 0x185c4ff83f28083 0xddc43285410956) (w 0x115c502880906e6 0x1b940a2830901aa 0x1c43c38ec70f56 0x1d5c30e80350aba)) (q (w 0x2832039c2f300fa 0x201c36282a5102a 0xd403887871d8e 0x3e603e87570c3a) (w 0x5d601a854f1d8d 0x1cc0ba88df0e75 0x1e1c76580f9026a 0x1d5c30e803500e2))) (q (q (w 0x3b1a039c13f00fa 0x283207cc0350a82 0x1e1c1528ec71836 0x1f43ab861d00e2) (w 0x1cc3628035100e 0x32f201ac0f91002 0x35c45740738476 0x5d606c859481f3)) (q (w 0x37211dcb3709f1 0x2c9a150c007001e 0x26401e801f031a 0x181449281e903ce) (w 0x63619d833904b2 0x26400f803d0c7d 0x388c49281e903ce 0x276c592401f80f2))))) (q (q (q (q (w 0x376c327403d8012 0xe3451082928133 0x63212cc4450bca 0xd4425432580f2) (w 0x10b6317884a880f 0x342a265c5591095 0x3c405b45958a96 0x11c090842104be)) (q (w 0x42400782ed05d6 0x97e03c83cc81e3 0x29da1e6cd991095 0x8040c644218612) (w 0x80429f88008c7f 0x14c25c46419b32 0xf1e1ea83c680a7 0xf22327c2411971))) (q (q (w 0x9040a746539706 0x2026149828f02fa 0xa3a40eca730efd 0x5ec0204855856a) (w 0xf4c2a48c248083 0x212a479c4a7115f 0x3f442c496d8be6 0x11fc16e4859820a)) (q (w 0x28162c08d0a93b7 0x2b260928aeb0c91 0x1a72568c3a10865 0x270c4e386c3027e) (w 0x27561fd89d495ab 0x159c2248af90235 0x223423489b708aa 0x2224dbc49b0112)))) (q (q (q (w 0xecc1d44adf8a86 0xece31687828753 0x12ac24d83d51239 0xdb44db856f14ba) (w 0x27342b38adf099a 0x46c29f83b30a82 0x28ca24dc88d0112 0xecc257849b09c6)) (q (w 0x13342a0853f139a 0x22408d856715be 0x150429943b3911a 0xaf40a2449b8a86) (w 0x133615b8144857b 0x26dc1d98a610935 0x223450c811b0ade 0x2f6c56240898112))) (q (q (w 0x225c43484ab0a92 0x12ac2e78089049e 0x93c044854310d2 0xece2a681ce8237) (w 0x46c2a188970112 0x150c44b411b88aa 0x1d7208dc11b0937 0x201a299c7730c62)) (q (w 0x1cca2b3c7870c62 0x2482316c86b0c66 0x1784131897f03a6 0x16842438c1d0c32) (w 0x2241ee83d90c5a 0x201e24d8543078a 0x21ae40086330f0d 0x18cc3e783fb0fb9))))))) (q (q (q (q (q (q (w 0x98c490488d970a 0x25cc4288ba50bc2 0x219425785730b1a 0x186c3bc87830f02) (w 0x15ce25580890c3a 0x2e942f082631c0d 0x12bc54b897310a2 0x18cc39987f90fe2)) (q (w 0x187430d888d0ae6 0x224255848b090e 0x15cc6c9886a8ae7 0x150c2558487097a) (w 0x22408d849b100e 0x2bb22b9c5490a9a 0x2d141e94807970e 0x153400380430092))) (q (q (w 0x179430481df18e6 0x123c24585e114b6 0x182021c64d0956 0x178430481df008a) (w 0x8a4021831905da 0x123c24585730236 0x22424d85430956 0x2df2021c5490aa2)) (q (w 0x1cca024ce070c66 0x21924b9c6331ae6 0x1244b987791ae6 0x126c24584870086) (w 0xe1c2a184ab0112 0x126a021c0890936 0x12ac2478043057a 0x223421749738112)))) (q (q (q (w 0x2254062836b10d6 0x1d5436189b78736 0xad4162819f0342 0x1f3c39989731c0e) (w 0x126c08d861d0c66 0x150c255848b090e 0x1ac24b9c0430112 0xb140cf81a1136e)) (q (w 0x1df4021849b0c3a 0x2243bc88650236 0x1224dbc5430956 0x126c3a189b7057a) (w 0x25cc0448043091e 0x2df215ec5430956 0x25cc15e82ab056a 0x10a15ec0430936))) (q (q (w 0x224255848f099a 0x1c6c3a140438936 0x1df43bf86d50086 0x224255848f0236) (w 0x133638d87548087 0x3d43b7831905d9 0x21ac44688d30af6 0x11fc08d861b1136)) (q (w 0x123c37187dd090e 0x152425e86330112 0x15cc24d85dd09da 0x10c3198733057a) (w 0x22425584870916 0x13343ee49738a86 0x15ec3b749b78dc6 0x77c030804513b2))))) (q (q (q (q (w 0x22344db85510452 0x165c304860d10d6 0x1f3c3ee86e312e6 0xaf40ae80430c66) (w 0x12ac23f848b091e 0x15cc24d811b0112 0xecc31640438a86 0x150c02183dd07b2)) (q (w 0x10e24d83c50112 0x1e0a030c465112d 0x2df215ec7fd0c62 0x1821d9cc4b0c62) (w 0x1bda2b9c0430a86 0xda2316c6790c62 0x1cce39986330ef2 0x98c02482b50e49))) (q (q (w 0x2512392c8970c3a 0x292c149488d8c3a 0x177c271888d0e86 0x184429a8725176e) (w 0x22424588970c2a 0x12bc54b83fb0f02 0x12f46c9886b07f6 0x15243c0810f0f06)) (q (w 0x11241e2861d0c36 0x15cc22f87330112 0x1ac43bf811b0efa 0x225c02184690c66) (w 0x21aa29ac54d0a86 0x152425e8d9315f2 0x1f3c3ee86c30a9a 0x225c22f84690a6a)))) (q (q (q (w 0x112408d80890a86 0x18cc36a40438086 0x18cc3ee45358dc6 0x18cc35845738efe) (w 0x3f42b947258d86 0x1df431987ce911b 0x26324b9c98d128b 0x14d43928945111a)) (q (w 0x4fc24d84550a86 0x126e02184ab0272 0x1df2446c3e30085 0x25cc39248939126) (w 0x15cc09f80fd0236 0x126c24785430a6a 0x10e44680430112 0x46e257861b1ac5))) (q (q (w 0xaf224dc8c90d9d 0x2592446c7a307fa 0x25ce021878f07fa 0xff220ac4150acd) (w 0x1e0431887f50f3e 0x4c00b862c8acf 0x186c1bc462d801a 0x22344b98a070742)) (q (w 0xd9c29f8a170a32 0x1d0a1bcc45f0112 0x1d624dbc6b1018a 0x26dc31886c7018a) (w 0xdbc2a08566936f 0x1124226889312e6 0x117c5038379082a 0x289444f437986ce)))))) (q (q (q (q (q (w 0x224c1b78a06913f 0x259422489370ace 0x29d22b3c62d0086 0x18c43a149cd8916) (w 0x15042b34a178eb2 0x159e20a8089139a 0x15043cb836f1bf9 0x25cc1fe800d0f26)) (q (w 0x159c22a84150892 0x314149874892e7 0x2ec66e86b70326 0x3141498750939b) (w 0xdbc68486bf0326 0x18744be80bb139a 0x126c3a540c58086 0x1df43e684af0666))) (q (q (w 0x186c06286b90f96 0x3160fc85450c3a 0x2ec3db88db0f8d 0x1b3c06f81930526) (w 0x28743a6433383ae 0x75c06283330d76 0x17542b4846905e6 0x274c2c685d906be)) (q (w 0x122c48786170a8a 0x25cc04485410a5e 0xde420a856708aa 0xdb430e80430892) (w 0xccc02187b68667 0xbcc0eb80c50f8e 0x10542a0858d0bb2 0x274c2ea85690892)))) (q (q (q (w 0xd7c297890f0c2e 0x11a404489730916 0x1f641bc856708aa 0xbcc2b481d7018a) (w 0x185c2c685d50bb2 0x122c29789d3121e 0x2244b9835f0a82 0x115420a83790892)) (q (w 0x31629f856708d2 0xcce1798cf30a65 0x11242e885210eb1 0x224308858d0c3a) (w 0x3142b78187113e 0x11c02a83c2882b 0x10cc07a8a4905e2 0x1054116858b07ea))) (q (q (w 0x12f41b484e30c36 0x28fc02189650742 0x342c19981990342 0x13ec31683790a8a) (w 0x61c15e8395098a 0x31430b84a90ade 0x15bc0c38a070112 0x32c25b4333818a)) (q (w 0x3b44498293142e 0x6840cc833308ae 0x259422484c509f6 0x3142b781870086) (w 0x18c43c04333872a 0xccc2a084158fea 0xcce062856f030e 0x369420a88fb142d))))) (q (q (q (q (w 0x75c1d982210086 0x342c044890f0c2e 0x15042b681f90a8a 0x15bc0c384a90666) (w 0xf04149449b818a 0x66c0c9849b09f7 0xecc11080431b4a 0x15bc0c3861703ae)) (q (w 0x15b404480c5121e 0x12a419985451a16 0x31c442085328937 0x3c3c3398d0b03f2) (w 0x8840cd849b0c62 0x7e40eb8d0b0766 0xccc2b685410a8a 0x224021890f0c2e))) (q (q (w 0x15bc0c382bd0952 0x1e44b242bd818a 0x127c44943338086 0x18b41fb86c7126e) (w 0x3142b781870666 0x342c04482bd0a5e 0xece50d86b08667 0x10c68583330c62)) (q (w 0x14bc49b889307ee 0x61c3168089057a 0x14fc2a280c50ade 0x10c0fc808e857b) (w 0x14cc0d681230ada 0x10741fa89b7131e 0x18242a28d0b030a 0x12f420a836d1136)))) (q (q (q (w 0x281c44688930a82 0x134c233853f072a 0x11fc432848b091e 0x61c4b2862d057a) (w 0x12a41bc80c50ade 0x112402180890c3a 0x28545468d92811f 0x1e0431987f0818b)) (q (w 0x11a406187248247 0x23c44b8455128a 0x112430e83fb0862 0x23c44b8455128a) (w 0xaf4062886a857b 0x1ccc24584550c36 0x23c030889708be 0x12f2062c3a10112))) (q (q (w 0x3142b942bd89a2 0x18cc3df40c5811e 0x48a199c0430ef6 0x21ac2b9836f0a8e) (w 0x18cc3fc852b142a 0x122c22a89450892 0x18444b845f0e66 0x23c19980c50112)) (q (w 0x21ac57c877e8247 0x48c3c1852b142a 0x1ccc2458333018a 0x11a422f89450e4a) (w 0x23c44b806108aa 0x1c92030c0890892 0x4e429a813f1386 0x23c4dd868c811f)))))))) (q (q (q (q (q (q (q (w 0x4d424f8724818b 0x1a3403680c50a6a 0x26ec29a408f811e 0x3f430d88d2818b) (w 0x48c1fa8aa48247 0x11fc247853501fa 0x23c4a280610112 0x23c55289448247)) (q (w 0x1a321b7c0fd00c2 0x1de45d98379938e 0x3f403081230956 0x186c2a3897a87ef) (w 0xfd41fb81cf0086 0x225c04480fd06de 0x4e41bc436f80c2 0x1cca1bcc36f0a6a))) (q (q (w 0x774516861713fe 0x14d44c4837910b2 0x251409184ab06de 0x10c04485fd011e) (w 0xf22047c89700c2 0x23c2b9412380da 0x4d4062869c811f 0x15cc0478633027e)) (q (w 0x31477b8724818b 0xdbe04786330d3a 0x14d21bcc06f0791 0x15cc1b781391386) (w 0x16521b7c0c50e4a 0x24741e587f900de 0x15cc03084ab07aa 0x18cc34e808f0c66)))) (q (q (q (w 0x14b4024406f811e 0x1854308871704c6 0x17844bf88970112 0xfb41f38bb30b42) (w 0x12ac3d388970112 0x76c02443f780c2 0x77430f839f056a 0xdac562864d142a)) (q (w 0x1f3c1fb8bf100de 0x10c04480c506de 0x12ac0478633112e 0x36c456a404980c2) (w 0x15cc0478633128a 0x224024848f0a6a 0xfd45a1838a80df 0x18cc6d8806f0916))) (q (q (w 0x224024848f011e 0x11fc30d8db111a6 0x23c319848f0ae6 0x1e4a024c0890092) (w 0x2f74205406f849e 0x1e8a062c5a1011f 0x2c54503436f8a7e 0x1a3436a839f80da)) (q (w 0x1b9a1fbc13f026a 0x18c43508135073e 0x342a1cfc13f07ee 0x123c50385450a26) (w 0x185a1fbc0890092 0x14ca205c31b0ac2 0xfc40a2840b106e 0xe7c1fb80610956))))) (q (q (q (q (w 0x1a321cfc0890092 0x281a205c6a10c62 0xfc4205806d073e 0x18402483f70956) (w 0x12403c8930873f 0x4c00b801887ef 0x102e37f856c8033 0x341407e81350da1)) (q (w 0x18144ef89251bb2 0x18466783f7082b 0x2f1a233c39f0092 0x2f2425585a107e2) (w 0x184044806f024a 0x119c1cf804909e6 0x25fc2d08bc888cf 0x1840248467049e))) (q (q (w 0x102a233c089073e 0x15c2f28a2d0336 0x15042798895049e 0x17941628a3a8937) (w 0x126c66784f307ee 0x184024839f08ce 0x35c2233c0890086 0x2e244bb8ac7095e)) (q (w 0x3ac15b82970346 0x8340a28d0b0bca 0x11fc247821b03a2 0xfac5e4840b0a82) (w 0x186c1ae836509e2 0x61c2b780610086 0x1240448161073e 0x2c5433b420d8742)))) (q (q (q (w 0x21940068013002e 0xf541e4449b891e 0xfdc03084d18956 0x224106849b0742) (w 0x2c54370420d87ee 0xfdc247853f0937 0x144e0448049041a 0x16844828be30935)) (q (w 0xdbc2898bc906ca 0x1840448531041a 0x836024839f07ee 0x334c289c263111d) (w 0x2f242d089050c32 0x2f34669452186de 0x12ac29085250ad6 0x334c273888e8a43))) (q (q (w 0x126a1b7c36f0a7e 0x1484247836f0a4a 0x13c42b1840a86df 0x14bc5e4893b06d2) (w 0xe8424384d08937 0xfdc233820d06de 0x2240308049073e 0x150408d879e89a3)) (q (w 0xdbc28c84d10936 0xfdc2338187041a 0x2240308049073e 0x1bc692879e8237) (w 0x2f0c3b5449b8a82 0x8342a088371a12 0xe7c08d83f708ce 0x20da268c0890092)))))) (q (q (q (q (q (w 0xfac274452187ee 0x126c2a084ab1592 0xdbc26889a90742 0x1240218467041a) (w 0x224030839f07ee 0x38145e186d286df 0x18641f580c48937 0x123c19384ab06de)) (q (w 0x148449280fd0936 0x224106811b0a82 0x119c1fb80610086 0x1241cf81870ade) (w 0x12ac2898622818b 0xe7c2d18a030b46 0x18402480c50f2e 0x240c3b3411b8112))) (q (q (w 0xa5c15b874d1712 0x7444478d0b028a 0x13c4205854516ba 0x15bc2478865094e) (w 0x2dd42a087d9030e 0xe7c3cb84670236 0x31404480610092 0x2f242d08610841b)) (q (w 0x2dd4298820d064f 0x119c06287970236 0x1840448049073e 0x2243c783268093) (w 0xccc021896500c2 0xccc25585610092 0xcca062c0610092 0x2e2208dc0490a8a)))) (q (q (q (w 0x240c66e876303a2 0x177414b819b0b46 0x1d2408d8d0b111e 0x219427884a70816) (w 0x25940c3856f018a 0x22419980610f1e 0x46e02180490f76 0x337415b821b0289)) (q (w 0x46c6678ae70bca 0x13c4253840b091e 0x2594062878f10ca 0x18402483330086) (w 0x12419985410112 0x12603589248087 0x212a030c0431095 0x2a4c3b340898be2))) (q (q (w 0x239c2ab40c58cb2 0x39f466e85e1052e 0x5a40f2411b999e 0x14241d6852303fa) (w 0x212a0c3c1ad162e 0x175c4f9420d8bea 0x9bc2ba840b045a 0x12bc40a86930436)) (q (w 0x14c430b853f0f7a 0x1d8c18c85450e5a 0x165c76d87c1041a 0x1eec08d858d0b42) (w 0x1e3c6678e7d19ba 0x86c29f8d9e8437 0x2ef210dc11b0b2e 0x333c73e8cdd0a62))))) (q (q (q (q (w 0xa5c2f284f10f1e 0x10c2a0877b0436 0x151439643278a86 0xc9c18c8763030e) (w 0x2cec29f87bd095e 0x15542fe821b053e 0x1f040e487bb0e02 0x10c3bd811b0b2e)) (q (w 0x150c6678e7d19ba 0x23244f941878a82 0x14fc3de84af0a8a 0x61c35b82b71676) (w 0x3b6c2c68ccf0f76 0x1dec08d85970f82 0x46e2a180430a82 0x2cc2ab83190491))) (q (q (w 0x160c2c28cd91a7a 0x46c326859707a2 0x325c42541878a86 0x10c2a085430236) (w 0x12f40c38d9e8393 0x15042a181c90a7e 0x72672d87f6830f 0x359210dc5bf1095)) (q (w 0x18ac3e24249820e 0xadc4c686b6853f 0xcce18c8b0a864f 0x4a21b7c47f11a5) (w 0x30fc6b2439f8856 0xf464968616875b 0x24921fbc5ed1829 0x1f240c6440b80ce)))) (q (q (q (w 0x1c9a215c7910e0a 0x9cc53e446784c6 0x1f5418c8ba084e7 0x29f224dc5190a36) (w 0x15343da427184e2 0x1d2c701827109a3 0x122c1fe865e89d3 0x14263c981dd0b2e)) (q (w 0x13a670184e91419 0x126c3ea8bc30c91 0x384224dc5190a36 0x341471145138576) (w 0x15343da84690a43 0x20ec701854f1a16 0x14ce71187b48a47 0x148c5708d050a9a))) (q (q (w 0x13a43be854f1a16 0x1922291ce031076 0x79a29ac30b061a 0x3d417681a700f2) (w 0x14d42a78d0b0b02 0x380c29184ef09a2 0x13a43be80631076 0x1a5409e852089d3)) (q (w 0x80410187b50efa 0x342c2a087cf0a9a 0x380c2a78e0309d2 0x148e2a78e0289d3) (w 0x69c3ea85eb0a09 0x5842aa82e9174a 0x126c256823f0b36 0x57c58784b50f9a))))))) (q (q (q (q (q (q (w 0x17ac425449b80c6 0xc5402187d5095b 0x12d43e6849b0616 0x126e2748063161e) (w 0x1f52282c62b1095 0x158618885358cde 0x15840218a770ef9 0x153c39785470f9a)) (q (w 0x159e03184e905e6 0x17ac3ea85971749 0x15542a388bf0f9a 0x159c274877d02ba) (w 0x1f5433787cc8ad3 0x15a41608cef0a8e 0x19ba2b4c4e909de 0x20943a5456b89d2))) (q (q (w 0xbb416180f50d72 0x165c28088510686 0x18c3e6856b0faa 0x15a432485670aaa) (w 0x1f5224dc5470936 0x151c3e6866f0a12 0x126c021877d0402 0x153c2b384e90e5e)) (q (w 0x10b42fb87c68937 0x1cba216c7cd0fa6 0x13a421645099836 0x28e43e3442d8936) (w 0x159e058840c8937 0x10b21d6c3ad05d5 0x50c4f4442d8a8e 0x4fc35c45698e5e)))) (q (q (q (w 0x10c3be89e90dda 0x15a6397874b0ad2 0x1d2c3be820111f5 0x257c2b481430e5e) (w 0x1cbc3a5816f0ad2 0x1b6c58a87c68ad3 0x27a43028d050266 0x10aa2b5c1430e5e)) (q (w 0x15ac3be82010086 0x2cc126442b8e5e 0x10ac03c84d08ae7 0x10ae2b487cb0e5e) (w 0x134640381d51959 0x173215cc2b91acd 0xcec103820504ae 0x26c44587d309ca))) (q (q (w 0x9fc102c7d1045a 0x12b43ea884b04f6 0xa5c2a587cd097a 0x10c27482cd0e96) (w 0x1f4421687cb0efa 0x1f5212bc0630856 0x1f3425e85eb040a 0x9ec13f854b0f96)) (q (w 0x1932102c2cd1096 0x212c2f587d508d2 0xa6435c854b0f9a 0x10b412b820510e6) (w 0x10ac274874b0fa2 0x8163be804300c6 0x152c12bce1f1095 0x15bc021842b09d2))))) (q (q (q (q (w 0x18542d088688ad3 0x15a4102459b8956 0x18bc4f387d2840b 0x15822b4c0630856) (w 0x81403187cd09d2 0x3d455a82808b9b 0x17340a08d050252 0x18c3a584e9040a)) (q (w 0x102e07a840a840b 0x816215854b0409 0xd0a2e6c54b0855 0x1394490820f1396) (w 0x1f4c2c6859f0c5e 0x1554274888b174a 0x173421684bd0f96 0x10ac03182e9035e))) (q (q (w 0x17343e684e90a6a 0x8fc5b881f6885b 0x1e4c21682e5015e 0x8140b280630856) (w 0x15a412b42058816 0x173427482050817 0xae448586b8840b 0x2441078343052e)) (q (w 0xbac11684e90e96 0x10ac10282ed035e 0x1734274840b00c6 0x13a42e687cd0ac2) (w 0x168c5d2420580c6 0x13a424d42b982c2 0x10ac6af82050086 0xc544d28612840b)))) (q (q (q (w 0x10ae2738cac8817 0x375a216c2051b05 0x266224dcc470e26 0x14fc12b44e58536) (w 0x95e27482050f9e 0x10c31484110fa5 0x50c4f48a3a8a6b 0x10c216856a8ac3)) (q (w 0xafc2b0425784ae 0x18c18883430e5e 0x151410287cf043e 0xafe10287cf0c92) (w 0x398c2b0c1411181 0x15a610287cf150e 0x24642c38b951715 0xafc11f859f0ad7))) (q (q (w 0x18c12b83110ad2 0x2e5411f8b8c857f 0xa5c70488728ad3 0xbac4a482e88b0f) (w 0x8142c387ce8b9b 0x17322c3c2bf04ae 0x18c274874b1226 0x5bc324858711ce)) (q (w 0x14fc5cf87cb1a46 0x1d2c216872f0a82 0x18c12b82050f9e 0x10b615f877d0086) (w 0x161e2c58c3f0819 0x9bc2b645d185d6 0x5bc48985d084df 0x21cc2a08b9f0f96)))))) (q (q (q (q (q (w 0x15145d0859d0e5e 0x10b418c85310aae 0x8143e784e90e96 0x18e15f806304ae) (w 0x1f3212bc4190acd 0x14d4274853f095a 0x8143e780630faa 0x2e7c71f85cc80c7)) (q (w 0x81611f81610a7e 0x2cba15fc9850c09 0x10b60f481eb1bbe 0x2ae2256ce130f0d) (w 0x12941cd44e981fe 0x1821cdc4a710ca 0xd6c0c24535865e 0x1b432a873886b7))) (q (q (w 0x159e0a1869d00d6 0x2d8449245f58086 0x36c42fa89248c33 0xd0a2fac0430276) (w 0xe8409146239c9a 0x2c8402581f68c5b 0x1f3a32ac0d10512 0x15e41fa83fb154e)) (q (w 0x152c3ee87f9095e 0x8b44008ed91a8a 0x2c441748ca30cea 0x1e9c4cd817f0fe2) (w 0x37e4425457982fa 0x30ac15c804310a6 0x6ec0d781ed1242 0x15e60bf81770af2)))) (q (q (q (w 0x196618a83191c0d 0xa3a2bcc1770af2 0x5dc63e8e0704c6 0xb84613828e8cbf) (w 0xc343c28579100a 0x19ce32f83170dc6 0x3b6440084351009 0x74c3c2867312c2)) (q (w 0x15e40bf865f061a 0x5f43d3899a886b 0xfbc151465f886a 0xa0c2a587f90e22) (w 0x328c0bf88010fe2 0xa8a339c579086a 0x19d233bc0430562 0x31d234ac1070212))) (q (q (w 0x6bc33946b9835e 0x19ce21a86b9051e 0x2e544018c8b1825 0xa9c13282ab0f0a) (w 0x121440486e3100a 0x220433a87dd1bfe 0x1e9c3398c7d1c0e 0x10d42bc880502ee)) (q (w 0x5f432f86950dc6 0x15e664982e6886b 0x1fe232fc4350525 0x153c2a58ed90112) (w 0xac403846739002 0x10c18886768d73 0x10d44ad86730cef 0x125c3e7465f8cbe))))) (q (q (q (q (w 0x17c43ee8c390742 0x266c3df87f901ea 0x1e9c2a8854f0a96 0x3c003895b1002) (w 0x258a24bc65f086a 0x381c09d81d518f2 0x2ee418882ad195a 0x19d44ad80710546)) (q (w 0x8e41208b71092e 0x10d450987a7086a 0x125c0218672892f 0x381a24bc43512b6) (w 0xa5232fc2a90566 0x18221ac435092e 0x153c4298df9055a 0x2e1a24bce070a96))) (q (q (w 0x271446746ed8372 0x1bb45c3812d0f9e 0xa1414387a7092e 0x125e32f86c3086a) (w 0x125c15582b51c0d 0xa5c47382e8892f 0x125c0d78435050a 0x197e15887850086)) (q (w 0x19dc18c88a50ce5 0x125c0d782e90cbe 0xbc224bc435050a 0x10d432fc0bb141e) (w 0x16418882a28ce7 0x17c476a884a80b3 0x10c400854b0ff2 0x19cc121854f00b2)))) (q (q (q (w 0x19ce50782ec80b3 0x16621a80bb00b2 0x5fc2c984bd131d 0x19de0dc81bb147e) (w 0x201415183f70fb9 0x1efc11c82df1522 0x3b542a881f3051a 0x1640dd81af0cee)) (q (w 0x19d202cc497086a 0x10d465386770c9e 0x22440046ed892e 0x19d2044c6ed0ff2) (w 0x22237fc0d701b2 0x1f3c2dd854b0086 0x1bb440084350dfe 0x15e41338e068113))) (q (q (w 0x19d41468177187a 0x320c21a87a71642 0x7da2bcc49700b2 0x31f45b88c9505be) (w 0xa4012828d0472 0x1e9c64185790012 0x22402c8497086a 0x15e62f8805a8113)) (q (w 0x1fc476c854b0ff2 0x1634146822d1002 0x7da2f8c497147e 0x177c0ce86ed955e) (w 0x10d405d854f0be2 0x125c02c80890372 0x31f40eb86ec80b3 0x6e421a80bb00b2))))))))) (q (q (q (q (q (q (q (q (w 0x16624b828d0112 0x2ec02c81b90ce5 0x197a02cc089086a 0x10d414480890372) (w 0xa6c3ae405980b2 0x157403040898ee6 0x1f74082876e886b 0x15762de884a892f)) (q (w 0x25a22f8c5b90069 0xb4419c465f80d6 0x80430d807903ce 0x70c1c7824c85a3) (w 0x19ce17682eb1d62 0x1bb65b685f316e9 0x1e4382c5491675 0x1c9e2a5873a8e4b))) (q (q (w 0xc92396c5491b31 0x1fa43d487190c36 0x632192c6411676 0x1cb4192464180d6) (w 0x2492192c143095a 0x321c67b83c908ea 0x1f7c192872d1676 0x1c9c6cc853f1002)) (q (w 0x15343f943259b32 0x2be0578dae88eb 0xc4430d86b9100d 0x2dd235cc5591cca) (w 0x10aa38cc2ad054e 0xc4437682c10a1e 0x366473281b50ab2 0x1bb428784e68ddb)))) (q (q (q (w 0x1812376cd990ab2 0x336c68580c10e4a 0x204c34b47259b32 0x342c3928e6d027a) (w 0x2ee40fc81a719b6 0x1d342ac8e650dda 0x3892392c3250be6 0x50c34b88b70176)) (q (w 0x36640da86ed0e4a 0x336c68583250be6 0xbb2376c5591cca 0x399418886ed1282) (w 0x336c685806b0ab2 0x1c9619285f30d2e 0x1d3235cc6ed0d71 0x4f46508e6d104a))) (q (q (w 0x3d435c8bb90e4a 0xc4437682e905da 0xc942f985591cca 0x186c3ca818c8ab3) (w 0x1564256820100f2 0x1f5c3848cdb1a16 0x366438283250be6 0x366419285f30a2e)) (q (w 0x11546ab80dc864b 0xa4c3898025095b 0xa141208cc70332 0x296a28bc2430472) (w 0x145c4cd894317e2 0x8e41218cc709ee 0x12c0098025050a 0x1ee2a2855100f6))))) (q (q (q (q (w 0x212a28bc8b51095 0xe546fb45598be2 0x90c66384f906ca 0x151414285f38472) (w 0x153c03d46b98a9e 0x3c4c33d407b8d72 0x1bb62a5854f0d73 0x1e3c2a685490d71)) (q (w 0x15d437688ad022a 0x90c338822d0b1a 0x17822bac24102a6 0xa142ba86b9895a) (w 0x10dc03745758482 0xc942ba85bb10ba 0xd8412186710b8e 0x54e120815306be))) (q (q (w 0x1edc3e08b770f69 0x1eec5e987b486c3 0xc943db87c10f7a 0x17a43624575916a) (w 0x16ec01a46718d92 0x10c19285168ddb 0x2dc466081f68e0b 0x185c0ce839a8e4b)) (q (w 0x2b5c339850f1c2e 0x1b8c2b38b148737 0x1f72393c5050ce7 0x262c19287270a0a) (w 0x22d40a1830f1a16 0xd0c06f8cc309de 0x3644cb838f1772 0x3461d872501a2)))) (q (q (q (w 0x54c1208239050a 0x2a393c2430512 0x42c1cd8de30932 0x1c9439380bf0276) (w 0xa2411c82410486 0xac0108c3b001a 0x1cba05fc28502a6 0x1bb42a7854d0a66)) (q (w 0x2ec021884b116a 0x356c0a980d9017e 0x11bc0e7439b8486 0x122c1d5446f90d2) (w 0x219419987168933 0x6a427784ed0016 0x122c1994533801a 0xe6c29987048667))) (q (q (w 0x36414482390486 0xe6e0a980bf0056 0x18241d481b50971 0x32d427b84ab0016) (w 0x17842f281cf06d2 0x5121d4c00d07fa 0xec41db889d11ca 0xbcc16f831b0972)) (q (w 0xea4245852b0c2e 0x10c26543a98086 0x151c2a483a9116a 0x8405f839b0a96) (w 0x54c61d80d101b2 0x8e414282430176 0x342c71185748043 0x8b424d85450a86)))))) (q (q (q (q (q (w 0x36405d82390486 0x8429f8153050a 0x15b411081448737 0x185c2ea80df0636) (w 0x219429789d30666 0x223c23283fd0d9a 0x34405f80210736 0xa1411c8153001a)) (q (w 0x57450789d88043 0x150c7118eda817f 0x15e434c41538176 0x1814035869b0d3e) (w 0xfa42b642218442 0x3bc49a80330a5e 0x882019c1a5072e 0xcc1088d0b02a6))) (q (q (w 0x13cc66785df0b1a 0x90c11680bf01be 0x1c14480bb0472 0x150414280210026) (w 0x1c4c25640338a7e 0x9040108007017f 0x8e414282430066 0x388c02787b681df)) (q (w 0x342c05d8917009f 0x3bc2f08d75157e 0x331c27980df0366 0x151412182390066) (w 0x237a019c021050a 0x1fdc36f86990612 0x1f6a077c0430f02 0x1b920a9c7df00b6)))) (q (q (q (w 0x8460a980fd1922 0x84436f80fd0fb1 0x22fc3c342118252 0x3b6c10842219002) (w 0x153c5fc4397864a 0x11542f085e50396 0x37400982850486 0x342c1208021000e)) (q (w 0x22d42c682108737 0x19542a783250a02 0x2ec121822d1336 0xe6c06a8013000e) (w 0x342c010854b0372 0x6742f943a98066 0x331c03d854f03ee 0xa2414282390486))) (q (q (w 0x1ee01081b90066 0x152c45a83250421 0x2ec116831b0a9e 0x355c2c68d0b00f6) (w 0xa141cd824301aa 0x8444f783a88423 0x8460108d0b00f6 0x14a1cbce23072d)) (q (w 0x1bb43da4053837a 0xea631a82ec8737 0x13a0efc1b303bd 0x16b44c482110176) (w 0x90412180bf0bc2 0x8400382850472 0x4d405b404f8066 0x42417680470242))))) (q (q (q (q (w 0x27940208396808f 0x3c4460e84bb0776 0x2ec121822d037a 0x185c0198211000e) (w 0x18542d080470b1a 0x90411c8021009e 0x14c2a940418752 0x17842f2860909da)) (q (w 0x104247886508ca 0x840098243009e 0x8440f082850066 0x29a40e585e08083) (w 0xda41d384b8808f 0x2de57f84f70aa6 0x179205fc45f1bd5 0x1ae43058cb7016e))) (q (q (w 0xb8402789d9017e 0x8440f0804105be 0x1c14282410486 0x10601980210026) (w 0x296c642895301b9 0x1c35c8cb70282 0x90c12080210082 0x17ca027c239050a)) (q (w 0x13c1a1819d0a9a 0x1040198243198e 0x2192027c239050a 0x5042cd80dd1342) (w 0x90c0278311196e 0x8400980070482 0x20c479404f8082 0x219427b838d13b2)))) (q (q (q (w 0x21a452d84ab0c12 0x1ae465b80bf0bca 0x2762041c013000e 0x32d427b838d115e) (w 0xcc0278082816f 0x1041218239050a 0x1f62010c2410042 0xc0c18381570202)) (q (w 0x63419c812900ea 0x1e7438687e50402 0x17c476c87810fee 0x17cc0c4884b0086) (w 0x342c14280430176 0x15241218d5b009e 0xcc010807b0082 0x1a0a010c0410a9a))) (q (q (w 0x13cc66340338612 0x32fc1f74041856a 0x37c15a80410526 0x10601082390486) (w 0x1ba2027c6ed182d 0x1a9203dc775133a 0x3b1c4254083893e 0x64c2448bfc8243)) (q (w 0x8461fd8c888313 0x906376896d0f55 0x38607e839f01c1 0x328c12180511ce1) (w 0x303c17986d30a7a 0xf7c1008a77052e 0xa162a085fd0dc6 0xe5e28d85410f09))))))) (q (q (q (q (q (q (w 0x1e041cb85470f05 0x16fc58243978b7e 0x153474e8d0a873f 0xe9e2df87810a9e) (w 0x38f45bf83171945 0x5fc51f82b50556 0x69c5d68d648753 0x188429e8ca3020e)) (q (w 0xec637682430852 0x2df21dbc2b51bb9 0xec21efc5cd0626 0xea41db83df062e) (w 0x1e0c1d3875d0486 0x1d0c3c08397073e 0x170c21487890daa 0x3842da85bf0dda))) (q (q (w 0x6045a1895a872f 0x3d40838d6502aa 0x10a418b853d0846 0x342a1cfc6ed0486) (w 0x10c1cf854f050a 0xa16376839701c2 0xebc29e84bd0491 0x90c2148f07062e)) (q (w 0x92607082850dda 0x1d52142ca431509 0x15343a4439f8a82 0xea62a88748874f) (w 0xec621481351a09 0xec43028aa1074d 0x10a412486d11c06 0x148a124c0e10b86)))) (q (q (q (w 0x1d1431f43b18852 0xe7c2e1874f0dde 0x10a470183b11a16 0x1e41d3439f8b86) (w 0x10a470183b11a16 0x23ba1cfc39f0b86 0x2b44dc884510aa 0x26bc4c78d65135a)) (q (w 0x166469f43a78486 0x4744df83db0b26 0x1eec0cb826d11d2 0x291c1478c710d32) (w 0x1ac03c8a3f194e 0x12d441a8f071992 0x1bb412185bf0852 0x1b9a08ec06706aa))) (q (q (w 0xc4c13386e3188e 0xce4490820104c6 0x38f2136c2f302f6 0x256c58f82a10566) (w 0x29244b0826d147e 0x173468585b50852 0x28fa136c6ed0486 0x2a042f1431388e6)) (q (w 0x98c4d28c33144e 0x13544748e3d0dce 0xb8c189818102f6 0x173425e82f304da) (w 0x10a432e8d0b023a 0x47637682430b6a 0x90c136c3c1051d 0x60447443b18dda))))) (q (q (q (q (w 0xec466487f50dce 0xe9c08e85b50b7e 0xec621486ed0bfa 0x4741d883c112b5) (w 0x10a437685fd074e 0x65446789208763 0xbcc189826d076f 0x4741d8853d12c2)) (q (w 0x9241cf8243074e 0x17f437684290086 0x1daa070c39701c2 0x179208ec5bf0a9a) (w 0x632124c2b708d2 0x1da43af86f31c9e 0x153c685811d0402 0x16fc3b585410ede))) (q (q (w 0x3861cb804301c2 0x16fc082814119e9 0xadc41788b0823b 0x380c41a89bd0d7e) (w 0xb6411685bf0852 0x1e0417d81050c42 0x179208ec5bf023a 0x5dc63e426d87fa)) (q (w 0xc4e149828f1906 0x3bfc52b8c3b11e5 0x15344b18abb1382 0xe5e15889fd02ba) (w 0x1f143da85bf0a09 0x15443df87bb164a 0x2fbc06f8bfb1e4a 0x2cac0bb817d04c2)))) (q (q (q (w 0xac4149828f1862 0x8b4604439f80e2 0x2f9446e8c3c874f 0xbcc2a58e01074e) (w 0xd0c79287c50db2 0xac41058bfb063e 0x1d8a18fc76300e2 0x99c61682131032)) (q (w 0xac40bb8c3d19ba 0xc7c1cf80bb00e2 0xe542a784f88427 0x2dc405c82610bbe) (w 0x2ac3c782b1041e 0xcaa05cc07117ca 0x12f477283a78276 0xd0c58f8e990a96))) (q (q (w 0xc7c10980b90a9e 0x2e61cf80710562 0x16fc74a811d0fed 0x2e62a880b8823b) (w 0x1a0a109c5970a01 0x264418fc47b116e 0xec645b86a2873f 0x50c09d80bb073d)) (q (w 0x3454216439f9a16 0x33b434541e583ca 0x1c422a8bf687b7 0x1a9475086da87bf) (w 0x397c16a43e98d06 0x79216ac1e51bbe 0xb5417989a703f2 0xa3c11681651a16)))))) (q (q (q (q (q (w 0x4ec158839f0526 0x2cbc1ed442d80e2 0x342c0a1842d07b7 0x1c4158829302ca) (w 0x26721cfc549073e 0x10b609d86d916a2 0x342c1cf849b8ec6 0x59471040b98172)) (q (w 0x2e60a180b8873f 0x12b61908217134d 0x59468582d507b5 0xb56149828f045a) (w 0xc8c16a85490935 0x64c685834305e6 0xab40a1829302ee 0x126e7298e2085ab))) (q (q (w 0x80c2ad8cf10d35 0xff41e1839d03ca 0xa841ed801700be 0x57422a84a9196e) (w 0x182c24d854901da 0x2edc57e83230c1a 0x5ec0cc8d0b0686 0x5940bb81790326)) (q (w 0xb5405c82ad0286 0x33bc2778ef080bf 0x1d8c23d86d883cb 0x6741a1832303ca) (w 0x2ec02f8bfd19de 0x17e156815f05aa 0x57c14981e517f9 0xe8c3e741e5855a)))) (q (q (q (w 0x3b43618cb701ae 0xa3a076c6e30ede 0xbcc19180ed01d2 0x664685834315fa) (w 0x7940bb81790326 0x1efc3b785490ff2 0xd0a02fc2ad00be 0x5740af8193074e)) (q (w 0xc7c3b740e9855a 0x325468583b10c56 0x57c0ae813b0656 0x2e407482930176) (w 0x17e156814300be 0x2d3a074c29f0f7d 0x15242a88d0b11e2 0x1b8a076c62f0d42))) (q (q (w 0x342c035813b133a 0x3b43b7869d0aa2 0x2e402f80ed9c86 0x3b405c405f8286) (w 0x12468540ed8286 0x159c30c41e58d3a 0x3aa461a429f8276 0xb561588f150a9a)) (q (w 0x2e843de85471869 0x269c0f38ef5035a 0x3374729832116a2 0x342c78a82d50ec6) (w 0x3b4158805f0286 0xc7e2d18e3485ab 0x15441588bfb19ba 0x3b402f82d50a96))))) (q (q (q (q (w 0x144c5da8be480bf 0x1ea076c23d1ad6 0x1544685813b00d6 0x18ac02f80e90d46) (w 0x17e05c8143053e 0x2e662586290e41 0x1814681899d07d1 0xa7e68d87fa847b)) (q (w 0x10b216ac54300bd 0xb543b18d0b0286 0x1c431487c285ab 0xf0e54a81288763) (w 0x17e02f854505a9 0xa9c62d85470d9d 0x17ca16acc2b0472 0x269c7758c711bc6))) (q (q (w 0x2ffc4a143e98562 0xb9c65b804701ba 0x3b42d185a503da 0x5fc640830b185a) (w 0xa340bb8c3d02fa 0x50464183130042 0x154472140ed8562 0x7b602f80ed00e2)) (q (w 0x10ac29e8e0b0215 0x1b9a0d9c1b303aa 0x19ca173c6a11a22 0x4ec72b82e70c5e) (w 0x1c40f681431a16 0xc4e26d8a2085cf 0x2f94215c0210525 0x1364624442d8562)))) (q (q (q (w 0x126a1f7c2b107de 0x2ee40ec81d1072e 0x342c01083ef1c4a 0x5940a182b103da) (w 0xe5e02f82e7085a 0x316c2e68311083d 0x21f424d85490a9a 0xac40f68d0b072e)) (q (w 0xb9c21681650286 0x1524524439780be 0x32dc24d82a10152 0x21f4147887908aa) (w 0x5941cb8243194e 0xac40a08143085a 0x17c0f68d0b05ce 0xa3c5cf8ec28153))) (q (q (w 0x10b443c8a870082 0xac402f80a918ae 0x14fc4448c5a83db 0x7b46628c810616) (w 0xac42168c571952 0x2a20f6c0a900be 0x150c1d842a18a7e 0x2a460280a903da)) (q (w 0x244463e85cc85cf 0x2cd415082e70622 0x2a42a280a900be 0x2a455682ae8543) (w 0xa8615082ad054e 0xa842a183b10f89 0x1732150c1ed0152 0x30845e78eeb0366)))))))) (q (q (q (q (q (w 0x16144d685af0276 0x15042a28b9f18b6 0x7b415082430a7e 0x6ca02fc05f0152) (w 0x175c49e85af026a 0x328c0ea8e170ada 0x90c0ae89f30b0a 0x15b42eb85ae8153)) (q (w 0x2a40ed831903ae 0x90c2c2815d13e6 0x16bc305856c8153 0x16140cd82b50342) (w 0x31ac65b8bc88367 0x6642b6860b0a76 0x329c51f828f0d9e 0x2a42e68cdd0366))) (q (q (w 0x382c102853f00be 0x24ec2c285450a82 0x1e3c1218b9f135a 0x35c22340a98a86) (w 0x256a0d9c3770812 0x3aba0f6c02d0056 0x74c62c4027804e 0x74c1db42a18c9e)) (q (w 0xd4c4c742af92c2 0x3164173c15102aa 0x350c4c743979946 0x3c32780ad0542) (w 0xa54157853c8763 0x22e2157c243051e 0xabc61f865d09be 0x90c00483b1052a)))) (q (q (q (w 0x328c100873e8763 0x152428a87bf0ef6 0x197426f8d0b097a 0xa5c054805f0086) (w 0xede1218295051e 0x31942ec84451ac9 0x2c0f683b10632 0xa3c0ca858504ca)) (q (w 0x31e21f7c243052a 0x16bc41886170926 0x2bdc0ba85d90596 0x328c1d78f110aa6) (w 0x7b40c0800b07de 0xa540ca82af0762 0x90c147858504ca 0x1edc25087c483db))) (q (q (w 0x1534249c31907df 0x22e464084230212 0x2a402f81ed029e 0xa540ca82af0762) (w 0x9944c783f506a6 0x90c14783b70b0a 0x320449c849283db 0x7cc0be85511946)) (q (w 0x16141fa826503da 0xabc0ca83b7131e 0x7b61218295051e 0x90c18b8a0f15b5) (w 0xc5e02f81610632 0xede21e886907a5 0x22ca18bc0bb062d 0x2c7c2618915188a))))) (q (q (q (q (w 0x7b2133c15f04ce 0xedc06e44938c6a 0x37406a8d6481bb 0x12f42a9898f135a) (w 0x15400989bf0372 0x124c4b082e7009a 0x90c05481ed0762 0x8040bd8d50809b)) (q (w 0x342c3df877b19ba 0x99c026854f0a9a 0xbcc121805f0086 0x13605481ed062e) (w 0x10c3df8d210ef5 0x1df202ac29700be 0x24aa06ec6b1131a 0x1542a482678a9a))) (q (q (w 0x329c1d882431a16 0xad44cc87c280ab 0x7842a8810f19ba 0x36414b826300aa) (w 0xbcc18b804d194e 0x1360f680a900be 0x15635b898d0f69 0x34429e80f50aa2)) (q (w 0x134211839701b2 0x350c1d640a983da 0x328c211824302ba 0xb2c6a18caa821f) (w 0x152466e4317927a 0x90c13343ad8b9a 0xebc02a80d90762 0x43c18b82ab075a)))) (q (q (q (w 0x329c06880d90152 0x108c65180f5072e 0x90c0f6804d0a7a 0xc9c146404d80be) (w 0xc9c14740558052 0x1563da80550153 0x1540ad8c590151 0x14407a878f0f6a)) (q (w 0x1f3a02ac2e905d6 0x3d460d86c3131a 0xadc07a80dd0a86 0x1542a689f3052e) (w 0x574685805f05d6 0x1e1c6d1805a80ab 0x2e2202dc7830f02 0x307429c80a982c2))) (w 0x43e215828c81bb 0x7fc3fc826f0d35 0xadc7a30402 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,107212048482320),(15,15089792472952080818210),(16,1121499123834839191),(19,1094477526070321287),(25,5756032738067560767504),(26,16241320050),(27,133605495595214),(30,69521167655635012883234963),(32,9298280512273448853676),(33,1572993),(35,1121529362283692178),(36,3154329617),(38,133603213631566),(39,8928800651257706111055),(41,73148720008337135053799563),(42,5050849886472493506748261000912974),(43,69521389061617488005497026),(44,1080966727188471920),(45,599233709660938538771716505650),(46,1121514516997619865),(47,12953509966),(48,12885901430),(49,14362787926),(50,497712046973484638866670493838),(52,7969961757748177854478),(55,14497112150),(56,136352395354240),(57,968375087236817043),(61,1135009371148746766),(62,133048893849655),(64,7933036814230610911367),(65,702645110592208910),(68,9150449853946866901047),(69,117659959230615),(71,73148498561853053369696456),(72,8965964399368870363290),(73,133604085973038),(76,16949685328359529442341665865445228578),(78,6107144214),(79,282270278373146871828672757766),(84,9335142475223409205418),(87,98416760938639),(91,344407132271707200249010179025904319185035),(92,9298276004824792498305),(94,91814522912815),(95,139104932765880),(98,12483526678),(110,626470808745993741312850354358),(111,98968060395688),(112,7084112739684938604602),(114,1080966173405634672),(115,7969961829223347151000),(116,1135039061318180942),(118,9187559518733348561071),(119,76170813002772444426846255),(120,8117544776917985763467),(121,6789226021290854703121),(123,136355683680375),(124,972895731307700371),(128,14942272563556993163270),(129,121509458231453),(134,4464630041924447559750),(135,1121499123901980838),(137,8486322008206566809616),(138,10134085679),(141,76473745654660272995360846),(142,9298194958719640068155),(143,8855473083357954695207),(144,1117025763930931322),(145,43985767317521),(146,117660630597718),(147,1116971880478793743),(148,213014),(149,8929264584699810431133),(150,532372856547274895651708911754),(151,1745010702),(166,194621209395299),(167,873790146729820294),(168,873792345753075846),(169,599233705676108551377644109874),(170,124804368777350),(171,14905419600110310195234),(172,873791246241448070),(173,4787228092525699527847761972437039),(177,107214464712872),(181,544992186337779753),(185,10847144907794660253702),(186,972895730905047175),(193,819750800968704134),(194,531473140380483654),(195,9335174030109896605774),(196,42041886280970012701146392644845707433),(198,316942875637810694200416813070),(199,76473745663680668939780273),(209,65289927034748691030958154),(212,1089998668676251814),(213,851243555451494426),(216,4929100957977402469016370397888576),(217,8966158069548157690003),(219,1080990366620901488),(223,837765199746654346),(224,1053944579064430763),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(228,138553901146214),(229,134706416476306),(230,2332724720236450689190755142156294),(231,9335174029561080512725),(238,1139547611231649980),(239,71333560175304735051579531),(242,1080959577745129498),(258,1094507213153018030),(262,70376663965755),(264,4243233078744281964594),(265,76473745663680669208248497),(269,70376932302935),(270,75264598469620857803808968),(272,8929305101147296415858),(274,8966158069546815512711),(276,1080969475564880016),(277,355820107844632593),(279,562982392705753130),(280,2028404386284037923462673126735878),(282,11289920813158069854226),(283,11289920815357093109778),(285,8855486620552029077654),(286,64684394240823195217551374),(288,1089978320798048343),(292,136904768413849),(293,1089973376620331187),(294,1089971177462849682),(295,14497276099),(296,576527277119471671),(298,75264635336085756714516649),(299,121510397894811),(300,616566683599771424286001520790),(303,43435675926575),(310,1121523864255873208),(312,4390680909651254837295),(313,535964093476372503),(315,20273039378020927273554197639621591080),(322,70728875571255427971072017),(325,594280738807008908822534692914),(328,8966158070098450620623),(335,73148645676354357474746385),(336,842273747243294867),(337,138555110064257),(343,1094477526070411414),(348,9335174029561348718773),(350,15705383139),(351,819750799357165590),(355,9187577545776375971992),(360,4538407992325514420271),(362,9334921798841735225518),(366,549489738181591066),(371,73449143448125039587704966),(382,544983387358937113),(393,1080992017096958119),(395,5030639278599972398496745404956810),(399,9335174029561348759733),(402,1982587),(404,16913350779),(409,139101979762861),(429,160629894382547443879281153818676974141446),(432,599227664146081498113868677170),(439,995362593965752346),(442,7158178969948368552070),(444,360331405865377809),(445,1040450275608019079),(446,1035945575865450695),(447,963883583378350214),(448,1035941177416278150),(449,1035945575462789254),(451,1139547609419415733),(453,995413729243398294),(455,9187347846252058771629),(456,113262650056719),(459,73449180359634182921601158),(460,1080969473349263407),(461,1089988771393232974),(463,927833342123311151),(465,47832715468825),(466,1139529466940817602),(467,9298028311794029068460),(468,100067302817846),(469,128656552321162),(472,133603213631635),(473,7600923333065513107503),(476,8486340029209193005143),(479,8154384215269987958920),(480,1237006),(481,6789226044931160104986),(483,114904267309126),(484,43985767317518),(485,43985767284750),(486,133056611483766),(488,9335115454173588635786),(493,8855274904080005586982),(495,7932969248690053234816),(500,5111783786803820614661358690427054),(503,1135020366264680526),(507,576529479699750991),(508,1139544862049927341),(510,136903761952962),(511,9187564044322335940742),(512,12470512451469814947858),(513,12470512453668838203410),(515,133049497895026),(517,1139540460647653546),(518,117661972979858),(519,133055135768722),(520,136905372475521),(522,117659958697998),(526,531473140380385302),(527,623997044361407791257462669479),(528,4722929494949835956253),(529,1094478076094898315),(534,1121502422638190758),(535,531472590289027094),(536,531473140380483606),(537,549489187821797402),(538,1117025762857713786),(539,977399330868134008),(545,8389599347),(549,113259361722390),(551,1121515618656944322),(557,977399330331181209),(561,117659959230490),(563,136904768463029),(565,1121523314298642585),(567,76473745650164371090432194),(569,101713416036412),(570,133054799429734),(571,549489738181656650),(572,72542633375163836296192038),(573,3959660566),(574,70376932171831),(580,76473745663680668939722921),(582,927838839681441834),(584,1139532215182966941),(586,4353895520541424082966),(587,131953878499355),(588,1139539363417907338),(590,463918595744325646),(591,5838675982),(598,9335174003719402791057),(600,194621209362531),(601,118211795427475),(603,4759723890163034218518),(604,1090000867967975594),(605,16242262243),(606,15705358563),(607,576527280676577368),(609,16376553667),(612,75264598384044767362359447),(614,8855256872091524980765),(615,1022381993511927846),(616,5132063721130307070606631761248429),(617,1139532216323989698),(619,1089984367172116502),(622,70376462540859),(626,66524816048183),(627,139104060121269),(628,4501415417289308979229),(637,101167352037390),(640,9335151511563211866289),(644,7895990152011029422136),(646,76473708765686171906408642),(651,1089997568023199866),(655,43434400669721),(656,963870386016608303),(659,76473524289237685599068354),(660,69521204589670402503540930),(666,8188248129),(670,1094478076094898330),(683,1139544862318100653),(684,133049497895015),(686,70376932401207),(687,9334921798841399476370),(688,1116998822876594349),(692,73753441109525380510212277),(693,626471413319480407737203384498),(696,131953878589552),(697,1089987120515678387),(701,414381199000559645),(702,819734302320672794),(704,5301985306),(707,8966135551000600527003),(708,1094498969097773234),(711,50031470288921),(712,819740899390439471),(713,116009685147786),(714,1925166),(717,76473745560084681827303612),(724,8486340029208656134223),(727,9298276039463032750258),(738,123314861355260900778098742),(741,131954348261404),(742,8633923006042299809964),(743,9335047915026075148482),(744,73450582433796920188559538),(745,9150639016132104618097),(749,131957033476281),(759,1080949679992725521),(760,16241320039),(762,16107184240),(770,180238),(771,36876591452328371157786706),(783,76473745663669672883962008),(785,72542670466868099532832912),(786,972895731106586825),(787,9335174031206992150696),(790,481935193277063185),(795,563012083009683516),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,950361788171845811),(800,316942875637810694200416813073),(802,14499591230488700059682),(803,118479158076802384079274038),(804,963869287847886934),(805,3187043),(806,1139547611231617208),(807,842273747041968275),(809,7084031653450363699214),(812,9335133469124001595504),(813,80273610948675),(814,1859759),(815,508963386433069073),(817,12507189738243388162054),(818,1035908187906162790),(819,3219811),(820,1139544861915488429),(821,3285347),(822,3285357),(823,68727396507755),(824,1135040157205880856),(826,1080944184179867760),(827,73449143452635238231269527),(828,1116972981198831736),(829,1053922586415644778),(830,1139544861915586754),(831,544971292731129894),(834,5838921754),(839,64684468167423723425685638),(840,4612167953620597694493),(842,8855279414832968810608),(852,684627416971264024),(860,9187577528181639495814),(870,1139543211440218306),(885,1080970025924165711),(886,16241320023),(888,819735405792378934),(890,837749804301860922),(891,864771402066083904),(894,4243165518152532975642),(895,8855405529915917942896),(897,927821796849270862),(899,7121285487298574753916),(901,80273610948698),(903,118761216123083),(904,70376462573671),(907,626472924366164548418442690754),(908,869296445190406234),(909,50033617985565),(911,128653062004760),(920,5301780497),(922,626472924439766858985140256943),(923,138550679920694),(926,133603750527158),(1027,8929070911222122463402),(1029,70376462573655),(1030,3691192334),(1031,128655075270710),(1032,70376663900219),(1033,26391433527313),(1034,576496490189807633),(1035,4353895526037841174575),(1037,103366643826715),(1038,7084112733087063343133),(1039,4243165518152532975645),(1040,1117021362663121002),(1041,126456320278555),(1042,3691200537),(1043,69520134534379144305860742),(1044,70376932450407),(1045,70729761325719340385222670),(1046,752166015937077346),(1049,15704998011),(1050,136354878636151),(1051,6107389966),(1052,1139547609755230402),(1053,136353804632183),(1054,136354878374007),(1055,8855198355534348337206),(1057,8965991420966902775942),(1059,508942495175229478),(1060,118211527385238),(1061,8590934134),(1062,10469466126),(1063,9003105606937009922230),(1064,139104596893867),(1065,1117024664419229808),(1067,1139547611231568050),(1069,8929287110393790283914),(1070,963850593868234838),(1071,16912957563),(1072,707150362641645626),(1073,1134987379708313724),(1074,139103053611202),(1075,32439284244505),(1076,116562259992770),(1078,58033752512761016609267776),(1079,1117005969500332110),(1080,963875885588340800),(1082,1135024766056366199),(1083,1121530462063755417),(1085,126456051982426),(1086,869297544769192109),(1087,1139516821147631770),(1089,14430003350),(1090,1117025761380720704),(1091,1116998272918937664),(1092,1085473625686343855),(1093,1139547611231699122),(1095,9335174030109896622264),(1096,6604483882421530288210),(1098,1139547611231748312),(1100,136904768676024),(1101,1099011914909532372),(1103,1116998272919207993),(1104,1089997560506671187),(1105,1134992872366907451),(1106,9298276039460415529135),(1107,8486340029205837258813),(1108,972895730502393991),(1109,1135007169977966695),(1111,8154397743114857177230),(1112,6107389974),(1113,1035923583082487942),(1114,133056343752823),(1115,3154296849),(1117,69521167570066619963170950),(1118,68723839270941),(1119,67078129066049),(1120,1116994424628682904),(1121,4612235521361185693788),(1122,1035927975893524519),(1123,1135043461781520496),(1125,97309933518862),(1126,74961887021007882399752251),(1128,8486150848333935501359),(1129,549489738181656602),(1130,1135043461982617789),(1131,927843787484020783),(1132,50029725401102),(1135,576496490458243089),(1136,1053944579265749130),(1137,626472924366146514227314466984),(1140,1022419930287661190),(1141,7084369458607325446191),(1142,76171514195240371220742273),(1146,463901001343385614),(1147,8154037410059590205548),(1148,1117021365884346474),(1149,463901001410535438),(1150,8855401027965893673072),(1151,102264245444630),(1152,576496490391207965),(1155,508932599234830350),(1156,1117027414004408500),(1157,531455546046693401),(1158,9335174031210683621558),(1159,139104060407989),(1160,1085473625686335657),(1163,132505916866767),(1164,1139544860908855483),(1165,623994323983012571395736059946),(1167,8375668589010365948038),(1168,98967590625448),(1169,76171182126824894981734459),(1170,213006),(1171,118211393167510),(1172,7084252354570109820987),(1175,995380737988059218),(1176,1974318),(1177,972895731106144403),(1179,119311441690818),(1181,132505379938498),(1182,1116998273120706712),(1183,7084387452663326171179),(1187,302093037177474007727421743159),(1189,1134986279256711183),(1190,9187577558973267247304),(1191,1117019165250478158),(1192,8486326530506415587462),(1194,113262180294678),(1195,481935743771074589),(1196,117655663566870),(1197,1094477526070509718),(1198,508932598966394894),(1200,1094477526070542490),(1201,869297544030929050),(1203,9298086840439994327101),(1205,9335147005214604058805),(1206,70376663965787),(1207,963872585308356635),(1208,8929278100444950822976),(1210,100616656593031),(1212,67624327675960),(1215,136905573990569),(1216,118211594494102),(1217,819734300642893839),(1218,819750799357165583),(1219,131949650641003),(1220,1080982672120594589),(1221,1134992877669023791),(1222,5838684185),(1223,1094498968359362743),(1224,837748699420811286),(1225,698125018559299658),(1226,136903627784342),(1230,3959660558),(1231,563012083009732682),(1232,1121529362552316105),(1233,481939042305957930),(1234,134702725243050),(1235,1121502422705299632),(1237,1040449725517127830),(1238,133605831123122),(1239,1099011914909311159),(1240,1121530462131069129),(1241,64684246648837511576215634),(1242,1035933479626268736),(1245,50033080901649),(1246,50033618018329),(1247,8966176068551893532811),(1248,1035925232752582790),(1249,50033617772569),(1250,10402586649),(1251,5301813265),(1252,4501523500931586908202),(1255,66524816048153),(1256,544997684231815238),(1257,1139544862318362829),(1258,4759777935007897280582),(1259,1139547611231822045),(1261,995362593965686810),(1262,8929093428670369226921),(1263,5838921742),(1264,1139544311153000629),(1265,9187577558973267239112),(1266,136903963369680),(1269,1040450275608289415),(1270,76473524050518865519804555),(1272,1089989871509561545),(1273,8486331036855090659496),(1274,562985691509047338),(1275,4501487489728901693519),(1276,1094493471136735379),(1277,1139544312226742453),(1279,15906570445),(1280,1121529914053157077),(1282,11677589530),(1284,1121529913046393045),(1285,1121529913046130869),(1286,1892398),(1287,1269782),(1288,69520097636370898410143791),(1290,1139547611231781084),(1295,544983388030165042),(1296,1080992019110232231),(1297,56826413432934087280435375),(1300,4353895502396998934550),(1301,7896134305131719491634),(1302,133055337078985),(1303,1040450275608510671),(1304,544999334170386520),(1306,9150449851752541798464),(1307,414381198463688733),(1309,117659959230478),(1310,6936818042713121456274),(1311,1094477526137757862),(1312,4612194984015730270287),(1314,6715299437806151417880),(1316,8633918497494601515146),(1318,7896026202246511738904),(1319,12483526670),(1320,95663619170363),(1321,851282596369686674),(1322,563012080190840880),(1323,1139540462862344379),(1324,927843788289867823),(1326,9298280542513307295960),(1327,9335151511563212128460),(1328,9298280542513911234761),(1329,1094477525197996179),(1330,562999986703786013),(1331,819713961355730998),(1333,10402586679),(1334,9335147007963584700620),(1335,1089998117913944265),(1336,968386083560824967),(1337,563008783400951837),(1340,1695790),(1341,576496490391183385),(1343,128655746359360),(1345,106994436554917855330123818),(1346,62127709175825),(1347,139104932995265),(1348,1080970023910899791),(1349,8929264569304701395113),(1351,1139544860908806301),(1352,626472622208523650349258932396),(1353,102265051111446),(1356,4390834039735837974575),(1357,819754099772031030),(1358,549472143847800861),(1359,1089933785677668377),(1361,391856600035541009),(1362,118761685925914),(1364,139104060350652),(1365,127001176711185),(1366,1139543762806513837),(1367,1171478),(1368,1139540462862295197),(1369,517963990832963606),(1371,119311374639250),(1374,7383104141735320859482716518301739),(1376,1040401890250596412),(1377,133055269953655),(1378,1089989871509602502),(1381,1139544311555875029),(1382,1139544311555596466),(1383,1139544311555612853),(1384,4501487489178541875226),(1385,1103448436743397464),(1387,1139516821147566234),(1388,15436898511),(1389,76169411027718040785748122),(1390,1058449279075721355),(1393,9187518998982964994201),(1396,1139539913106481325),(1397,1139547609687875765),(1398,8929070911221921120426),(1399,626471715514145429128184512692),(1400,8966090515553747280019),(1402,4280162589091381600311),(1404,517963990832963609),(1406,1121523865061089449),(1408,1094478076094881962),(1411,1103514961828012178),(1414,1094478076094660755),(1415,1121529913046163637),(1416,103366643761299),(1417,481935743771074586),(1418,6107144206),(1420,91812442529806),(1421,50583642456123),(1422,4501487493026295537711),(1423,103916131229862),(1425,8966135548799832473746),(1426,8486470663288824971398),(1428,563012080190840849),(1429,1040432681274695830),(1430,1139544310817661106),(1431,8855274904080005603375),(1432,9335137972173470589105),(1433,3837386685927263756335),(1434,1085473625619234989),(1436,355810761995763729),(1439,55313890847087887261229070),(1441,1237018),(1444,544971292999614493),(1446,9335174031210683580598),(1447,62125561430033),(1448,113259361722383),(1449,50031738937369),(1452,62126769537071),(1453,48384350765111),(1455,7600896313671134404686),(1457,117659958960218),(1460,927847080649941007),(1465,837768498281513018),(1466,98967590600794),(1467,36876591452328370083913778),(1468,116006866083869),(1475,102816753819818),(1477,121510397894802),(1480,833262149740863630),(1482,1099011912359174291),(1483,73450730012249808406995078),(1484,43433863757862),(1485,968374537145409671),(1486,85767209050159),(1487,1974499),(1488,1139547611231781052),(1489,7600878270131204579382),(1490,9335151511563211866284),(1491,626471413208682846405227020459),(1492,1139513522210095274),(1495,508942495712141337),(1496,7969961829223346929810),(1497,116562259886225),(1499,9187577558973266985127),(1500,1139516821147680944),(1501,9187564045973885362352),(1503,481935193277063182),(1504,74962293209714411527602344),(1505,1139547610761617589),(1506,9335174003719671251113),(1508,1085488470972596418),(1509,35667554821614120783503385),(1511,1139516821147631786),(1512,66800235601394356569202717),(1515,927820691297132586),(1519,1121515618388508818),(1520,819734305005428752),(1522,1121502422369714342),(1523,128106997809320),(1524,74959009283906837427200087),(1525,1121523865061171383),(1526,4908912641489139218137072927146134),(1527,134704335896755),(1528,1080981022584717456),(1529,9298212923638247186507),(1533,1139516820946280621),(1534,8929061902373466046630),(1535,1121514518809747640),(1536,13893058683),(1541,927841582420713487),(1543,68723839295536),(1544,1121529912375025817),(1547,576525630670856271),(1549,62126769504303),(1550,1080994218401956011),(1551,1103488024195801264),(1556,74960522106096258035064984),(1557,1139516820879220912),(1559,9187577539179641839799),(1561,103916131229846),(1562,599232499111769452597506064552),(1563,9298194954321929101383),(1565,101167351849095),(1566,75264635363083714307678375),(1567,133605830647955),(1575,9150688575523980214422),(1576,85772310077578),(1577,819740354534367366),(1578,70729835225347756234227850),(1579,9187564022332975931565),(1580,103366643605651),(1581,8633945524040772264110),(1582,1089956881395236911),(1583,837749804301860987),(1587,1139544861982597307),(1588,132500815208463),(1590,9335169527061702738093),(1591,995414829090488477),(1595,465521978879489530049099808910),(1596,10470252679),(1597,124806650757288),(1598,842273747646120104),(1599,98967590600871),(1606,9298240005716869087344),(1607,1116978477884440669),(1610,1121502422705234089),(1611,1035941176207663182),(1614,4612194984015327404061),(1617,1094478076094898346),(1619,1094477526137757831),(1620,6899911046515666509959),(1622,9335169527061367193780),(1623,5132063722038993922395282962063532),(1624,121506437939338),(1625,9335151511560124752044),(1626,136903225057464),(1627,1121515614361501830),(1629,105565599522880),(1631,8523238036351483216022),(1633,76171514204269011489185972),(1636,1121521114201645228),(1637,1067448780742549642),(1638,1139513522210095258),(1639,1121528812863414441),(1640,810742502202212376),(1641,1053941280395296874),(1642,50033081147409),(1643,846779546028318867),(1645,16241778811),(1646,927840490828922958),(1648,10469466139),(1650,4243233079294843084879),(1651,69517477865425720410857519),(1652,136904768725176),(1654,26391433494545),(1655,1139547611231748280),(1660,1053968768856678506),(1662,117657945169943),(1663,8633913996085943459883),(1665,963872585039691799),(1666,117659959230487),(1667,810742502202146832),(1668,1035926881885814886),(1669,1425454),(1670,463901001410535441),(1672,50030933418001),(1676,9150620988537844391975),(1677,481917598943272977),(1678,47832514355238),(1681,1139544311555645621),(1682,463918595677175822),(1683,36574359938862522055385113),(1684,576496490458308633),(1685,7932973744041330139274),(1686,1121523315305357481),(1687,43433930907686),(1690,1117019164310954048),(1697,124806113878154),(1699,50033081147439),(1701,445710404151770950456138489943),(1703,833236304170287152),(1706,9187347844052834156712),(1707,136905573728409),(1708,68723839295544),(1712,599219200853962210123991867406),(1714,1094498968627724434),(1717,1121529912375124149),(1718,47832514355250),(1719,9298276008122253246514),(1724,62126769504304),(1725,990910679506084034),(1727,138551351009344),(1730,1139531664621674667),(1732,702640712545919023),(1733,100059182243854),(1734,819750799357165597),(1736,126456051982423),(1737,9335174031210079502548),(1738,76473745663667471444754604),(1740,16242262139),(1741,544997681681326127),(1742,8633923006042031358099),(1744,128656685883470),(1747,50033081049117),(1752,131951865233435),(1756,136349911810062),(1757,846779545692635274),(1759,6789226060323517489166),(1761,47832715681821),(1762,626456299680560257235109888134),(1763,5030616993865470451630607920750618),(1765,74961887160654662267519095),(1766,136351925100664),(1767,50031738871825),(1769,1116992773615968284),(1770,927847088837361711),(1780,837769592356388891),(1782,481920898216353809),(1783,136347495391259),(1784,1117025762320244814),(1785,9335147005211651268781),(1786,846779546228940855),(1788,131957099815024),(1789,1094478076094881946),(1791,138554572234864),(1793,126458199982199),(1794,810742502202245148),(1795,1080962878159519856),(1798,950362888019001491),(1802,97312081043494),(1803,98967926169768),(1804,126456051982451),(1805,3948067134974747598862),(1806,16174760059),(1808,927820691297132582),(1809,5301985302),(1810,76471679376112044857458838),(1811,508965587872505873),(1813,8633913976300372017275),(1815,302093037177474016524588769367),(1816,1139535513248047272),(1817,136351656632410),(1819,136355146326136),(1820,128658296496230),(1824,138554170097787),(1825,1117024662808698958),(1826,69521167673662056447795350),(1827,8855491099955487432747),(1828,1135043457754038391),(1829,1117024664687747178),(1830,1080963428250927248),(1831,927843781712404495),(1832,1053968764628787306),(1835,136355549028442),(1836,138548129783824),(1838,15906685155),(1843,102264782938136),(1844,1117024661198004336),(1845,1035927980054863896),(1847,102266796204086),(1850,8855473044873370263623),(1851,47834057793561),(1853,1080925488522158127),(1854,1139547609419407541),(1855,9334921798841533825192),(1859,1053944577587634200),(1861,445710404151635808928454230045),(1862,117657945456654),(1866,126458199466074),(1872,47831910129681),(1877,1080992565912625264),(1881,9297843626821280489496),(1891,136355684073591),(1897,1117024656970113136),(1899,1080990362393010288),(1901,1089997567486255182),(1902,1040450275608486038),(1907,113262180917326),(1908,76473745663680668939780263),(1914,8855504605810728960144),(1919,1035937327380496551),(1922,1080990368768385136),(1928,130304208887976),(1930,76473413397076021429518480),(1932,102264246067216),(1939,102266326073402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43a0f6c61b04a1 0x1852128c179056a 0x55411283290ad2 0x9944d78b95097a) (w 0xa3a132cd990846 0x173413282678cee 0x9960b08d991946 0x99613283150651)) (q (w 0x132137c61b08e5 0x26b4305815b1a5e 0x5ec0cc84bd0b0a 0x9bc51f81650326) (w 0xc4418c878319a6 0x9946cc8d0b0652 0xc64194415b85e6 0x366451f817719a6))) (q (q (w 0xca2137c15b04ca 0xc9e6cc810913da 0xeb66cc865d187d 0x2e440fb81d719a5) (w 0xeb433d802702fa 0x3664171826f064e 0x1e0a013c15b04ca 0x334c14b82ad066e)) (q (w 0xabc4b081af0cee 0x186c179815b004e 0x1f32013c2651b32 0xacc09686c1131a) (w 0x6bc1338cd302ee 0x328c21182650f46 0x3664013853d01ea 0x1f344e286c082b7)))) (q (q (q (w 0x14f41cb80d901a2 0x17a132cd990846 0x150c3de42678b02 0x211c0f587f900f2) (w 0x14f407a82670f06 0x9944ad8165034e 0x9c0ad8d0b1946 0x108c1cb40279b32)) (q (w 0x193c15081c282b7 0x263c25e815502fe 0x132132cd990b26 0x2ec0dc8d0b1c46) (w 0x329c51f828f04ca 0x2ecc04a42679b32 0x237c25e8697135a 0x342c0c9819702f6))) (q (q (w 0xc644f680110efe 0x11419483150622 0x99c4b088610096 0x56c17982650026) (w 0x186c6538a3f051e 0x9c2fb82cd1b32 0x186c19b877e812b 0xbcc19481978622)) (q (w 0x9c2fb8d991946 0x70a132c095052e 0x1c0b08acd0cba 0x19746b242679b32) (w 0x2400381c304df 0xace13280d91b32 0x75449e8cb114ad 0x2400380950566))))) (q (q (q (q (w 0x346132832901a2 0x3441288f111741 0x3664171832904ce 0x9bc52440d184ca) (w 0x1c00480d901a2 0x17dc0cb40d19b32 0x56c1798297004e 0xca404a8d9901a2)) (q (w 0x2e1c18c8b7481a3 0x2e6402641979946 0x65c0d381651a16 0x2544ad81950652) (w 0x9c2fb8d9901a2 0x248425e8acc84cb 0x256c0ca81af02fe 0xca404a8d9901a2))) (q (q (w 0x654194819704ca 0x17dc04a80d112b6 0x1e0a013cd99004e 0x20ca04ac75d0bf2) (w 0x16f403e4027804e 0x346226843680fb 0x61a0cbc5970b05 0x10440214187950e)) (q (w 0x8162a2820484cb 0x29b2133c1430085 0x2445d426f86ce 0xb8e47680428567) (w 0x29c2193c009104d 0x18cc210439786c6 0xebe1278528875b 0x25b210ec3650439)))) (q (q (q (w 0x170451443b78b76 0x10862df84948823 0x20a206ec0dd0a6d 0x11a4264442b8c5e) (w 0x15e1278056886f 0x1742239c6331581 0xc940a944938b12 0x12560218a3482a7)) (q (w 0x14a24dc31909a1 0x18c4425405395ba 0xcbc02183388943 0xb8e17182a28993) (w 0x25c2265c35f0cf9 0xaac47144d18086 0xf606b803c89ab 0x126a0a9c5f102a5))) (q (q (w 0x16ec1fb449b82c2 0x136e342806287ef 0x1a6a282c0791a15 0x13bc25e4513916e) (w 0x1e842fc875e8a47 0x14ce188856a8a53 0x2ee42a785610b99 0x14cc25e8597004e)) (q (w 0xca41888d990852 0x14ee0e88d428a6f 0xc4417580510a6e 0xbac2c38329179e) (w 0x10a4299859d0622 0x1e8a29bcd990652 0x20ca2adc7970bee 0xc5463d45378a6e)))))) (q (q (q (q (q (w 0x307417745678632 0x18545d08257077a 0x25fc25e84eb0ace 0x36644458597112a) (w 0xbbe41984290652 0x1d62275c4491c6e 0x13ac1fa802716b6 0x18541de8ba08ad3)) (q (w 0x13bc276856706d2 0x95c175456b8b2e 0x20cc2cb84290c2a 0x26ca2bacd990652) (w 0x33bc2ba8567058a 0xbbc25e84170ad6 0xfd427585691116 0x9c6cc862106a6))) (q (q (w 0xb1641984290652 0x366416288571c6d 0x149c25542c58652 0x8246bc42ef922e) (w 0xec00e809e882f 0x1a1468e8d6d0602 0x37d200ec33713be 0x1c6c37084eb8636)) (q (w 0x9c40788330652 0x1e5400e45278bee 0x36642b7861b0536 0x9c4078833059a) (w 0x149c162853714fe 0x7427586dc803b 0x9c40788330652 0x28f4174401d8a4e)))) (q (q (q (w 0x162c4198409058b 0x78c0b984c5097a 0x191431d865104f6 0x74031856f0c42) (w 0x261a0b9cd99004e 0x15bc0b5814d0a8a 0x153c71c414d9b32 0x8dc32b866b029a)) (q (w 0x81c0fe867f1a16 0x31c06481730316 0xc041828129124a 0x186c19b833b05e6) (w 0x12fc0888d990ade 0x2d2440786210c36 0x2a9403140c7804e 0x31c2248027003a))) (q (q (w 0x44417982c4818f 0x102430d83371066 0x9c00e8063018e 0x19fc37740c79b32) (w 0x9c063814b028e 0x9c14d880e818f 0x17dc36e40c7818e 0x247c2c540c98dc2)) (q (w 0x20cc6cc83290636 0x19ec08482ea8297 0x74031814b0812 0x20cc18d8d99004e) (w 0x36140e1414b8652 0x53641980c90636 0x36844e381390d35 0x1c194814d0aa2))))) (q (q (q (q (w 0x31c06485f70296 0xca4419831b05d2 0x1c7a0a6c0c70192 0x12441cb816b904a) (w 0x17dc3d1814b029a 0x203c00e80630652 0x52e06380c9004e 0x185c17481d50b99)) (q (w 0x32418d848f0aa2 0x53619480c71066 0x36844e381310d2d 0x209438f80c9029a) (w 0x31c013880f0296 0x754383816a818f 0x14ec01b8bb914ae 0x102461f84bd1356))) (q (q (w 0x17f4430870b18a2 0x203c6cc801d00c6 0xbac02882cd004e 0xca44198bcf0622) (w 0x157a064c0c714fe 0x324004816b0266 0x31c53f8027101e 0x31e2064c8330652)) (q (w 0x754383414b8266 0x14ec01b8bb914ae 0x102461f84bd1356 0x17f4695814b0cf6) (w 0x3664013801d00c6 0x2f3c18882eb00a2 0x1463d183291066 0x1c7c0138825101d)))) (q (q (q (w 0x29fc06485f700a2 0x115444a4051818e 0x222c1aa84bd0ad6 0x2cb402888331c6e) (w 0x9c00e80630652 0x146419881b1b32 0x38dc38f845d1b29 0x18c6cc829b0532)) (q (w 0xc64013880f003a 0x1441888a7f062a 0x186c19b83291066 0x1441888a7f05e6) (w 0x1ea00ec3291066 0x18bc34e40518276 0x26ec3f0407b8d42 0x1a8a063c6e70d42))) (q (q (w 0x18a43f186e91376 0x50c09d805f018e 0x18a435040c780e2 0x20c36d40c98d46) (w 0x20c58a8e8c8107 0x1d9a041c13b0282 0x24dc2978a57109a 0xdc5cf8acb1792)) (q (w 0xf143cb87dd0fbe 0x52e063813b00be 0x2f042b6819909f5 0x185c229833d067e) (w 0xf1406380370956 0x1b920a6c08300be 0x4ec0a6816b962a 0x53631780830296))))))) (q (q (q (q (q (q (w 0x130c0b1860b1221 0x5ac01b84ab126e 0x14bc29885631856 0x4ec02f83c5029a) (w 0x18bc041814b018e 0x10142a083ae829b 0x129c1278bc902d6 0x4ec0a683eb0952)) (q (w 0xf14041862f0296 0x20e31785f500be 0x4ec02f85ef00f5 0x52e29f862f0286) (w 0x5363248d4b16e9 0x50c09d81410479 0x244418889dd1a16 0x58e041856f018e))) (q (q (w 0xc440b183c117d9 0x15040af82ad1222 0x20c2b7805f078a 0xcf461a4163818e) (w 0xd0a0b5c31d0622 0x5ce61a89f31662 0xa9c38c883716e5 0x15140b58aad02e6)) (q (w 0x157a0b5c0c70a82 0x151401e816b18fa 0x2ab409d805f078a 0x8f201ec541018e) (w 0xc744448d0b18b6 0x58c01e814d054e 0x50c09d8141155a 0x52c041856f018e)))) (q (q (q (w 0x342a01ec62f0bea 0xf46dc408392ba 0x1aea01ec0710276 0x90c41940c78186) (w 0xc744f04027804e 0x1c42a2807a8297 0xf403c806d0d0e 0x341a01ec05f0286)) (q (w 0x18a43ba407180da 0x11fc2bd414d8ee6 0x18bc371416387f6 0x18bc3b9416b8dce) (w 0x127c34041738ede 0x50c0a0805f07ae 0x64c34782268317 0x2ee41888e251952))) (q (q (w 0x78e01e82b1021e 0x57c01e82b10311 0x17c0c5849c8313 0x64c0f882268317) (w 0xf4158810f1772 0x50424f86c883e3 0x342a103c62b03fb 0x33bc545423782ee)) (q (w 0x9ee01e82b109de 0x78c13d849f0d7d 0x355401e42a78852 0xab40a082a6855b) (w 0x153c78a42a78286 0xa9c0af84d50286 0x9ec0c442a7807a 0x62c15382068313))))) (q (q (q (q (w 0xac458c810e840f 0x7e45d08d61007a 0x2fec1a18d0b1dea 0x5740b084ad0642) (w 0x7f401e82b1040e 0x3b404141fd8c56 0xf4158810f02ca 0x81e63c89c08107)) (q (w 0xda456b85e509da 0xccc05f81d107fa 0x1f540f18bfb1772 0xf4158810f0f26) (w 0xa9e1c6831283c7 0x21f426c802104b1 0x1a8c22a81f10bca 0xac4087814303c6))) (q (q (w 0x5043158083007a 0x2ff41538ac48107 0x11542f28e7d0c9a 0x78e01e82b1017e) (w 0x20c0f1899d0ec9 0x154a0f1c11103fa 0x132c0e281f183ee 0x1ae461780071876)) (q (w 0x2ff405585970986 0x17c1e28be50526 0x30ac156827b0562 0x96601e89a70642) (w 0x44404181e300a1 0x1412028c1fd0c56 0xf4158805f17f6 0x9645a882368107)))) (q (q (q (w 0x62402f83c50286 0x7f60a1894a83c7 0x342c153c54f09a9 0x50c0f18b5100e2) (w 0x20c01e805f078a 0x1c6315805f03fa 0x31f473f8a2305a9 0x2ee418880830326)) (q (w 0x144038810f03fa 0xf4158805f0c56 0x444544805e80a3 0x30f478a405180a2) (w 0x1c601e82b10b46 0x2bf40c584550db5 0xab40bd81990dbe 0x17c341806d007a))) (q (q (w 0x14409d86e900e2 0x342a038c1430c56 0xc845fd83431c2a 0x17c09d86e900e2) (w 0x594028803d0562 0x1c602885cb0c56 0x2ff41a18ef51741 0x5741908bfb095a)) (q (w 0xf421682b102c2 0xf40af82a68107 0x50c39886828223 0x2ec028805f0276) (w 0xf415880710526 0x16a442f821a80a3 0x17c09d814300a2 0x62e1e083de80e3)))))) (q (q (q (q (q (w 0x1b44e3813b12de 0xbfc1e141e380be 0x1a0c10dc6a301f6 0x4ec03882b103c6) (w 0x217c01e80510286 0x62e028818a80e3 0x1b40c58d030e61 0x50402f80710d16)) (q (w 0x1bac02f40718286 0x78e1e08b2a8317 0x62c55580f31a15 0x17c038803d0562) (w 0xf4158806d03c6 0x1a2a038c05f00e2 0x217c03886830436 0x4ec0a1803d0562))) (q (q (w 0x5fc1cf8d0a80e3 0xf41588071021e 0x3ce02f83c50286 0xe3c4d3830b0559) (w 0x7e4079418b807a 0x1c4087817b0316 0xfa2079c03d0562 0x3cc038803d01da)) (q (w 0xa3c1d88cb681db 0x10420f819915fa 0xc34185818b1952 0x43c07980ed067e) (w 0x1c601e82b100e2 0x342c5a8884d07b5 0x964156816502ee 0x30ac5dc83210286)))) (q (q (q (w 0x1c409d82b1134e 0x3b602f83c5007a 0x13541568bfb1869 0xf4158818f0312) (w 0x2fec1038ad681e7 0x64c2d182ad1c2e 0x3b4079810f176e 0xf4038813b0562)) (q (w 0x129426c85e481db 0x5fc0a18ef50c2e 0xac408783110326 0x3ce0768071007a) (w 0x7e41e281431c41 0x62e0b2805f1a16 0x62c0418143044d 0x20e03880f30312))) (q (q (w 0x20c5fd81110559 0xf415880f30312 0x9ec156408380e2 0x269c6158bb90642) (w 0xac403880ed0106 0x20e2a28071807a 0x854685811500bd 0x342c5a88dbf00e2)) (q (w 0x17c1e281f9042a 0x1c401e82b10286 0xf145a8823c81db 0x50402f80831a16) (w 0x102079c13b0286 0xf40388a8718ae 0x2792079c0f30083 0x3cc088c45500ae))))) (q (q (q (q (w 0x17c1e2856d09e2 0x4ec020832b03b6 0x3b44d38a8704ba 0x1792020c03d00e2) (w 0xac402084a90aca 0x1c42a08071007a 0x32dc1d8832a8083 0x2a1c5f584671986)) (q (w 0x3b44d3813b00e2 0x104147828d0052 0xffa02fc03d0562 0xa4038805f0a8a) (w 0xac4020828f051a 0x20c4f94029807a 0x1042a0802902ba 0xa601e82b100e2))) (q (q (w 0xf62df811d0ed5 0x1d6a020c0430a2d 0x351c3ba405f8bda 0x212a038c7c50fc6) (w 0x4143b140838b6e 0x41456840ed8f6e 0x6261fc861081e7 0x162a0c5cbe10d31)) (q (w 0x1daa0c7c409048e 0x6663ec81939a8e 0x1f8a0f1c0fd0da1 0x94c04f420797e6) (w 0x96645587f68437 0x77450a81db01bd 0x2243a0427b9116 0x1e1414d88028113)))) (q (q (q (w 0x242c36142a78eaa 0x1d042e0876a855b 0x7740ed8a148563 0xb1617d8d2883b7) (w 0x1efa16acb530edd 0xc243ba42ff80f2 0x2312180c8a30da6 0x17e0e4816f00be)) (q (w 0x7265e489d3126d 0x115422b889f066d 0x185453f89ff05e6 0x186c48c8a5f0c22) (w 0xd4c49b43058652 0x38e2189c3290916 0x38da195c16f0a9a 0x306c33f82970bc2))) (q (q (w 0xe3e00e822d14fe 0xdc4057c0af115d 0x3074432886915ae 0xc4c195838f18ce) (w 0x121c01b83530afe 0x20cc00e848f0916 0xc4e6fc8027101e 0x10a403785cf087d)) (q (w 0x15fc0e483048657 0x7419482430ab6 0x242a0e4c3251066 0x1c7c14e822d0c42) (w 0x74121880f08ae 0x115471b8833064a 0x342c2a18312853b 0xc9401b85510656)))))))) (q (q (q (q (q (q (q (w 0x7b2182c29d0652 0x185c53f8e3705e6 0x90c4078a57142a 0xc94419801d060a) (w 0x150413741ed8652 0x10fc1c48369075e 0x722177c2ef0956 0x7b41dd82ef080a)) (q (w 0x156c14e83050956 0x1efa0e4c3250652 0x32c3a841ed9cea 0x4940148062853b) (w 0x13e44b5890c824b 0x2192177c15f08ce 0xc1619285970986 0x20cc155850b1699))) (q (q (w 0x19344bf8627064a 0x130c419852d07fa 0xc141b183250b2e 0xc12189c3251742) (w 0xcdc65d438f88ca 0xe3c4bf86270642 0x165c30d829709ce 0xc4c30782f3064a)) (q (w 0xe3e1ca864c8627 0xc94182831319de 0xff44bf430590be 0x20cc29585970986) (w 0xc14192885f142a 0x119c1c782ee8627 0x1494189862704c6 0x76c50a81dd1066)))) (q (q (q (w 0xbbe192830510be 0x6145ad8ba30539 0xbbc6e641858862 0x1e04210877a853b) (w 0xc4e0fa82ec860b 0x10240d984bd0b15 0x41437e4245848a 0x1d541428688871f)) (q (w 0xe56035807a850b 0xe7e0eb81d90c2d 0x11fc2a689f70f1d 0x1bc1fd87a30f2e) (w 0x2e843d58797064a 0x122c0ec836903ae 0xeee276839f090e 0x1e7c27c8ce5030d))) (q (q (w 0xd743d587a300de 0x22c4508418789c6 0x82c6858d050152 0x10c02881410286) (w 0x10a40e881f9076e 0xeec0c3886509e2 0x7645d0839f02ba 0x343468543db83ae)) (q (w 0x85c105874d0d2e 0x212c0fc804300a2 0x7645d086ed064a 0x61c43284f103ae) (w 0x5740eb81d91742 0xe7c1ed83bb0fb2 0x3fc0548770842f 0x212c16e804300a2))))) (q (q (q (q (w 0xc9423f81d10742 0x123c37287df0dda 0x270c3624051873e 0x346c50842dd827e) (w 0x8a434f80290152 0x1f042a88d0b05ba 0x1f7c0e881f900a2 0x1fec1cf848f0dca)) (q (w 0x85c0eb81d91742 0xeec0c3886509e2 0x5740eb81d91742 0x2b143e84051873e) (w 0x175c416810e842f 0x22d40318613095e 0x2e8409287cb0f9a 0x14410b8ac509c6))) (q (q (w 0xeec0c38865071a 0x7645d0848702ba 0x1d22028c39f03ae 0x61e3db876315ea) (w 0x1b443a68a370e81 0x1f644508476842f 0xc940c382171666 0x1f045998756830f)) (q (w 0x49468581870fe6 0x15245628053186a 0x13b41c6854b10b6 0xd442c685d710ca) (w 0x14425c8613073a 0x7440ae816109c6 0x122c243848f08fe 0xe7c0eb81d91742)))) (q (q (q (w 0x1f7c51b86e480a3 0x10c40887fa830f 0xa7a10bc20b0a96 0x61c34f839d0972) (w 0x7e410b873b05ba 0x1f7c376847f03a2 0x2e841cf848f0dca 0x1820c3c1d703b2)) (q (w 0xa405442178dda 0x7440c38771042e 0x75c0ec8ba1064a 0x1d345e586ba830f) (w 0x2bd43684217903e 0x163410b82298dba 0x11fc14b82c30bba 0x1bb4028839f091e))) (q (q (w 0xa40eb81d91742 0xe3c6e1874c842f 0x85c2f242298452 0x1a0210bc18700a2) (w 0x353c2f2429f9766 0x2f4417c805103f2 0x1b4216ec39f0086 0x123c16e86dd128e)) (q (w 0x17742c6839f064a 0x7645d086ed00a2 0x26f435242dd83ae 0x9241cf848f0dba) (w 0x1dfa16ec05105ba 0xa5c16e81631202 0x14410b80430bca 0xbb20b1c39f030e)))))) (q (q (q (q (q (w 0x7443b386bb138a 0x85e028824903ae 0xfec124c0fd11a5 0xe7c192847f042e) (w 0x85e0eb81d91742 0x1b7417483fb1121 0x123c0e882170da6 0x1442ee858d064a)) (q (w 0x7645d086ed073e 0x2a4369421783ae 0xc9423f824885bb 0x7645d082dd07f6) (w 0x75c0e8839f091e 0x2a43b34249842e 0x61c0b182170492 0x75c0ec8ba103a2))) (q (q (w 0x1df4021833a82c7 0x1f320c3c0630052 0xa5c0c342179626 0x1440fc81630bca) (w 0x17c419d878082c7 0xd04192804300c2 0x1794432829706e6 0x58c214806f158a)) (q (w 0x7640fc8ba100a2 0x1461cf848703ae 0x1b4a086c36d0219 0x21920b1c0fd020a) (w 0x1d9a0c3c48f0dae 0x21920b1cce102c6 0x165c4bf41d789da 0x1b6417c877a8493)))) (q (q (q (w 0xd460d687bc85bb 0x1d221b9c2970785 0x4a4065838f8afa 0xe7e6f4874c873b) (w 0x6321ddc2490c4d 0x1f9c3d280430732 0x1fea1e1c7850e2a 0x2d0a1edc7cd076e)) (q (w 0xc941b043df81fa 0x1f6423586ba86c3 0x1e5c0a98717131a 0x19c0f841538f8e) (w 0xe4c492828309c2 0xff42558cb50712 0x2ddc3d541f18e2e 0x12ec0a981f10f26))) (q (q (w 0x28120f8cd99045a 0x7c445a82838a9e 0xe6c1b041f1878a 0xe261fe859a86c3) (w 0x1eac2bb83fb02a5 0x153445a83890f26 0x8b46cc81f106c2 0x163419981cb132a)) (q (w 0x14c40ec8ae90312 0x8417680f51622 0xc6430b81d505d2 0x1fe410887f082a7) (w 0x7c63e788010fba 0x2ba46cc80290869 0x2d0c627421182a6 0x6240b081530422))))) (q (q (q (q (w 0x185c0ea82ed01ea 0xa402041538632 0x2ba020c54d064a 0x1041c5832b0876) (w 0xba4243840f0666 0x75418c8b1105da 0x1e4a020c153091e 0xcac3cb80af8482)) (q (w 0x103c02084a310d2 0xa402181d51622 0x1060a984870632 0x1e7c1fd88b50c0d) (w 0x93c03787a30f56 0xc9425188690f2e 0xe3405b8c548313 0xa5c03385e517ce))) (q (q (w 0xa40218c1b167e 0x2de2a88d0b0402 0x176400688b3021d 0x7c2108c15d07fa) (w 0x154116805b016e 0xc9c0e5832b116a 0x16340c483c502ba 0x8440148153090e)) (q (w 0x10465686130aa2 0xccc2a6831902c2 0x72c195805480b7 0x84402d82a10042) (w 0x10465686130aa2 0x54c18c833302c2 0x862a4854d078a 0x14b40da805310b5)))) (q (q (q (w 0x77a020c3190666 0x4c02283fd00a2 0xbb408583190666 0x32b42a98cd7035e) (w 0x54c247831902c2 0x1f62022c0210082 0x1f843ed87c7021a 0x2c4c1ed40538fbe)) (q (w 0xa247228c3d00a6 0x154c02c81f718ee 0x3d4174847f0086 0x103c6dd82ed0096) (w 0x7640ea84871622 0x10401080450c12 0xa418c8153091e 0x1ed405d838a80a7))) (q (q (w 0x1edc3e083b70252 0xbb420780f500a6 0x10c02281d51622 0x121c18c83330052) (w 0x29ba022c02102a6 0xedc3da4053926e 0x1f043c7886500a6 0xeda02ac3330f6e)) (q (w 0x1f3a02dc0290086 0xa5c02d877d0a12 0x16ac1fe84ed0bca 0x153c243833302c2) (w 0x54c4328029008a 0x3d41db821680b7 0xc6402d885105da 0x104022805508fe))))))) (q (q (q (q (q (q (w 0x54c01480430042 0x16c01a822080b7 0x212a02dc029064a 0xc9402d87c70dda) (w 0x1e4a02dc0290086 0x16c3cb87a3009e 0x84020804500aa 0x106014804302a6)) (q (w 0x13e44181150e55 0x104027805310c9 0x84022854f00aa 0x54c19980290086) (w 0x219449d8bba8043 0x93c0574041890e 0x84402880410f2e 0x14c42ab85410a8a))) (q (q (w 0x10c0a9802118da 0x8618c83330052 0x14f41d881d507a1 0xc640108ca30846) (w 0x3b1c5cb88348043 0x1160048b968083 0x72027c56f14c1 0x189a029cd99047e)) (q (w 0x774326824904c6 0x1014228844080ab 0x2be42785e080b7 0x1b5205bc3d7177d) (w 0x76c02a410d933a 0x54e1858dfa80ab 0x2f120c4c30b1601 0x14cc0c480df0912)))) (q (q (q (w 0x15343c041cb8b2e 0x76e082843283b3 0x19020efc02900c1 0x13456141f183fe) (w 0xc940ef4211878a 0x84610883c5009a 0xc9210bc06b0d39 0x2be435f4027804e)) (q (w 0x8863ec87cb0fe6 0x35e211fc2ef03bd 0xf40304241852e 0x153409282ef0052) (w 0x12f42c142638b2e 0x1034131854d0a92 0x150c4a642898012 0x1534144836508be))) (q (q (w 0x22d411f426384c6 0x5d211fc2630a9a 0x84411f817588aa 0xf4092417582ea) (w 0x84629f8026807b 0xaba11fc549004d 0x263c6b280b1015a 0x17b436440b18486)) (q (w 0x3bfc22242638d76 0xc44706855e8513 0xc2e1ea89e48543 0x18c193c543006d) (w 0x16f401a826b0b86 0x170c4f280628657 0x1504135883d0656 0xfac20283ae8657))))) (q (q (q (q (w 0xeba199c4551276 0xccc19543618c4a 0x20f42a185c10f3e 0x18c2de80350a82) (w 0x1b7a195c26b0b86 0xb14735438b94ca 0xe2c09d81350f02 0x18744f2836107ea)) (q (w 0xdc02a87f710f6 0x16f401a85c300c6 0x11542e0826b107a 0x9ac41e85c300c6) (w 0x115456c80ae858b 0x170c03185970717 0x20f416685bd006a 0x18a1c9c2c504d6))) (q (q (w 0x16f401a85c30716 0xb14135883d059a 0x187447b8d7a8717 0x1fdc162879f0c42) (w 0x16642c685c10726 0xd4135883d0716 0x152467c438b8b7a 0xcac0db838b0a36)) (q (w 0x17041c987f7058a 0x18c41e845504d6 0x1a8a162c26b0b86 0x356419d88050412) (w 0x1a44341432b8c3a 0xc6c651438b8d2e 0x7dc0fc8d788727 0x1e221cdc2970f12)))) (q (q (q (w 0x4c46b743d1882e 0x1a8401883bf0c2e 0xe5c02d836907a2 0x7140e981d5127a) (w 0x1514401839b11c2 0xa4c4ad822d052e 0x1c0be80d91736 0x1f82018c0290f5e)) (q (w 0xc459283f501e6 0x17e43e180791a16 0x8d202dc0670ffa 0x190c32b80cd14f6) (w 0x1eb438e809b000a 0x1e24021826b0852 0x19e416c80390052 0x1600d856f0bf2))) (q (q (w 0x91400280311b8d 0x4a403380bb00b6 0x1ff42fc82cd124a 0x17e401480430242) (w 0x4e409340058ffa 0xbe437385510f86 0x1449280290f12 0x23ec23a40059bde)) (q (w 0xe606088b68063 0x1ac01480310ead 0x147c36240318406 0x1f0401487570282) (w 0xc634f873b0062 0x304362813318b9 0x150c014875709ae 0xc639d80311002)))))) (q (q (q (q (q (w 0xa43ab8a9f0d89 0xc409e81370dca 0xc402184068063 0x6ec4d24031864a) (w 0x1cc42a887c080b7 0x1b1434f80c10062 0xd403081410286 0x152c018409b9b32)) (q (w 0x152c1e6409b8136 0x1d5c01480430062 0x323a018c0350136 0x22f414b85c90bc2) (w 0x10c300858d0cde 0xc2428d85eb065e 0x22dc3464035993a 0x14347598a308137))) (q (q (w 0x4862a486b6819b 0x1adc2a1842b0d85 0x72435f84550d8e 0x48609086b70a9a) (w 0x1b1c29582630855 0x185c131884a824f 0xce431785b305e6 0x49c2a58d0b0402)) (q (w 0x1b1c31786b5126e 0x4841e2803708aa 0x80c59c41278d62 0x24c340813182de) (w 0xa42a581430d5a 0x1afc0908453024e 0x1ad406680308127 0x114c22480930d8e)))) (q (q (q (w 0x24e22a86bf089a 0x151c049853f0d85 0xf241d086ba8127 0x49e1eb8378819b) (w 0x1a0409c8da70d49 0x1b0435d83a1024e 0x153c2a086c30d56 0x722093c1210126)) (q (w 0x16cc425813d8126 0x115436386c30c5e 0x386a0bec1270d7e 0xa40a186ad16a2) (w 0x1514355884b0086 0x1b041e286af1d0e 0x1afc2d980930242 0x5f422a86c7024e))) (q (q (w 0x295c09e80608243 0x24dc22988650a5e 0x1b1c09386bf0b66 0x48435a817d08aa) (w 0x17ac41486be8243 0x1b1c36486290d82 0x4840498127027b 0x7fc340409388aa)) (q (w 0x49e29f813c8243 0x12ac5e4840506c1 0x5f6193813d922e 0x9942f886711095) (w 0x49c04986b5027a 0xdc53042358d7e 0x49c049823500ae 0x5f202bc5410a86))))) (q (q (q (q (w 0x49e04986b50a82 0x2ec2a28e230d55 0x49c43289f10d6e 0x15c35a80931792) (w 0x14fc36083a10346 0x219423f89f10d6e 0x24c5e483250d76 0x5f609380570d6a)) (q (w 0x14643528ab10d5d 0x249428180fd020a 0x14fc36084af0742 0x49c01886bb064a) (w 0xfc4340806d0d7e 0x121c48b86b70956 0x1504049805702fa 0x1540eb889480af))) (q (q (w 0x68e2a6803682fb 0x75e01880430419 0x4e434081f11419 0x10c35e86b30d4e) (w 0xbe423942358d62 0x16e435f82350d4a 0x1ac402b86c303ae 0x1a020ebc6af0062)) (q (w 0x295411acbb30412 0x101411a8d78864f 0x9bc25a8aca846b 0x2ecc0f88680865f) (w 0x1a9c19781a30956 0x75c35a86bd0d66 0x153c35580930086 0x1b220d1c0570d62)))) (q (q (q (w 0x1aac10081a3181e 0x1b0c35786b10a9e 0x11fc58d41a380ae 0x110436383f513ca) (w 0x1a0405d85b307c6 0x399c6e788b11096 0x24c35780430d76 0xcbe53c81a30d7e)) (q (w 0x15425583270d91 0x1b1c10e832f006e 0x10c35a884b0b66 0x15c36186af0d62) (w 0x399c0d186bf0126 0x153473541a383ae 0xdc1e2804d1096 0x75e0d1804304c6))) (q (q (w 0x1b0c31b85470d81 0x1afa131c47f00ae 0x1b2402182630ab2 0x2902131c1d70ce2) (w 0x4040e64327895e 0x7a40b4817102ae 0x152c355820100f2 0x1afc35b83270d82)) (q (w 0x75c018812b13e2 0x1a9408186bb070a 0x98c18483070606 0x1af435986a70d92) (w 0x15c36180930d6a 0x732080c47f0d62 0x1adc58a81290036 0x1af4353803113e2))))))))) (q (q (q (q (q (q (q (q (w 0x21941c2809308fe 0x1a9435d80fd0d6a 0x126200dc101091e 0x51400380810a92) (w 0x2bc4493804d01b6 0x6c01b83c507ba 0x1ad4080848f10ca 0x39a00dc1a30126)) (q (w 0x21a40268b2d080a 0x12ac0d186b5078a 0xa7a040c0930036 0x39c05d8b2d0e62) (w 0x1adc25586b50882 0x8d4049801b0102 0x12ac35886b5113e 0x6c02a80570d86))) (q (q (w 0x143c60e40818126 0xc6c1c9861713fe 0x90c5968bb3028a 0x68c02b86b50102) (w 0x20600d80930956 0x2b7445482b30d51 0x14e41f9854b0a8e 0x51418d861713fe)) (q (w 0x15c35a8d7b1766 0x8400d80930956 0x169c54841018346 0xc6c54785490712) (w 0x15c35a814517e2 0x20400d80930956 0x4041b381a30042 0x313c1ef86ba82af)))) (q (q (q (w 0x14e438b8a5f121e 0x20400d80570d6a 0xd9c1b281a30042 0x55c09c86a50202) (w 0x5a658a86ba8203 0x4042a586ab00f2 0xf8c09c86b70d4a 0x24c00d84ab02ae)) (q (w 0xd8420d8a5e8203 0x1e4685854f0a96 0xf9c35b86a502d2 0x1ad41f181391766) (w 0x24c00d84ab00ae 0x212c66d8d0a82af 0x1ab4340807d03e2 0x1a9c040810102ae))) (q (q (w 0x1ac402186bd0d66 0x342c2a586c08103 0x1acc35381f10cde 0x29cc35d41018d7a) (w 0xeb4685854b0d82 0xf8c09c86b70d4a 0x1ac402181010d02 0x20436480570d86)) (q (w 0x40600d80930956 0x2ecc202854706c1 0x24c25586b507c6 0x7c435541578036) (w 0x1af435986a70a96 0x21a41488e6a82e3 0x24c35a86b7009a 0x55c0b88680839b))))) (q (q (q (q (w 0x1a920abc6b10086 0x15c3618139006a 0x24c04086c90d62 0x33201ac1570d82) (w 0x1b0401a868100da 0xf540d181cd02ae 0x24c00d81010956 0xa5c0bf810e8037)) (q (w 0x8240f8833b1a16 0x1a941848ac0806b 0x1b1c01a86810272 0x1f42d886bf0d5a) (w 0x40400d80310be2 0x10c35e86b30d4e 0x15c36181a30d62 0x1aaa00dc0810d92))) (q (q (w 0x152c35f86b70262 0xa435685470a92 0xd602b86c30036 0x6c09d81690d49) (w 0x389c35d407d80d6 0x1f468585510d6e 0xd436080570d86 0x15e0a1801a806b)) (q (w 0xd602b80350d01 0x2bac4ff8aef01b9 0xa452b89190c3e 0x35ac78882ec80af) (w 0x2bc449380db18f2 0xa401b8ba10492 0x1a4398407d8622 0x19a425e406980da)))) (q (q (q (w 0x5f42cb83bb015e 0xc2040cd6b0052 0x32bc5d24093969a 0x242c5518688815f) (w 0x34145228a2b00fe 0x3d4025822d1086 0x18c0fa831305d2 0x12e2a78e030aa2)) (q (w 0xbc29c836306f9 0x30fc249815914ae 0x348c73f831105ca 0x18c24f8a4480ff) (w 0x1a240368748819b 0x18c0668d6d01bb 0xbc1be80650052 0x1fc43f822d1086))) (q (q (w 0x1c1c01482970116 0x39fc0cf81950bfa 0x6e418883431a46 0x39fc0ca804b03ee) (w 0xd0c14b85fd0e0e 0x15142a883110a96 0xa42a7865d1a46 0x77412b8196805f)) (q (w 0xbc0d789630ac2 0xc441a180290cba 0x5745358090805f 0x1e9a025c0290e8e) (w 0x1514261879f15a6 0x12c3838be90a9e 0x4c00b81970f5e 0xbc1aa800d06a6)))))) (q (q (q (q (q (w 0x17f401480630686 0x167c5d3402f8622 0x83c1058e7f0312 0xbe188802f042a) (w 0x12e10a83111965 0x39fc02581ef1349 0x1514057404b841e 0xa439a88070376)) (q (w 0xc44017804b0686 0x12c0d780a88097 0x1a5a017c029005e 0x224443f404b916e) (w 0x341402583fb125e 0xd0c16181431a16 0x36642c68a57195a 0x6d442881d503a2))) (q (q (w 0x18c01886ed0152 0x58401783110052 0x7442cb8c2880cb 0x1fe188802910a2) (w 0x258c07a802908c5 0x1960a0806500fe 0x24345a685110395 0xa42cb8ba1174a)) (q (w 0x1fe54380650622 0x2f140ce819b19d1 0x168c045c0651cfe 0x2ee40a18ef48123) (w 0xbc045815f04b6 0x22e543809118ce 0x29621280a50169 0x179a054c2bb04d1)))) (q (q (q (w 0x2f140cd819d094a 0x46405280a91cfe 0xc44048808b05d6 0x143c2e6408b80ca) (w 0xa45768a57005e 0x22c575831100fe 0x3c665409180ca 0x2bac5768091160e)) (q (w 0x1fc045891914ae 0x19401783110052 0x1a8408982fc80cb 0xa4302806b0d02) (w 0x18c6858d05057e 0x50c0148065005e 0x1fe14b8d6c80cb 0x28ea045cd050e61))) (q (q (w 0x342c032854d16a2 0xbe01781430052 0x39fc2e682e50815 0xc4410f853f0ac6) (w 0xbe0a0802e80cb 0x24603581430d35 0x10c0148b530ea5 0x4ec43386e0814b)) (q (w 0x2a602180290ea6 0x1db405481410d81 0x209436040a98086 0x1d4c56b80f50282) (w 0x1ff205ac0430052 0x2d43ff862904ca 0x2a60d387f90152 0x2bb402a807d10c9))))) (q (q (q (q (w 0x4ec0a082b908aa 0x1f60148311005e 0x4ec37080911339 0x18ac3ff807d0eda) (w 0x1e8c05485551c96 0x1a72048c043034e 0x1d52054c6a30c56 0x10c014875b0c56)) (q (w 0x1154037807c816b 0x336021802f0852 0x40602182bb0c45 0x18ac36182171019) (w 0x46401c86c88233 0x1fb208cc0a9016a 0xd2098c7e70c56 0x5a668281578182))) (q (q (w 0x50c0a080cd0231 0x1d62066c043034e 0x10c01487550c5e 0x4640b488b68233) (w 0x5040a180cd00f6 0x1a2a066c0430052 0x5040a186af0072 0x10c01480cd19fe)) (q (w 0x2642066c091035a 0x2440d680430286 0x1b2431486c682e3 0xd20bfc0430282) (w 0x283c56b41898282 0x994064419b8086 0x5c445b819b0286 0x5c606681a70086)))) (q (q (q (w 0x19659a80651771 0x14bc49b80370955 0x201c565893b0ada 0xd045c382c90342) (w 0x2b5c2a18b9f00ca 0x18a43ad8311005e 0x1d1c0a082650eb2 0x1d04032c0430052)) (q (w 0x6220cdc0430052 0x5c406580630182 0x2440d680cd0336 0x10c01481e1034e) (w 0x7e463481e68123 0x33604880430446 0x5c63ad86290eb1 0x5fc06488b70182))) (q (q (w 0x67e021802904ca 0x10c0a188130151 0x68606681f90122 0x84c12581431c99) (w 0x1ea0d1c0430052 0x68c02181431026 0x3340fc809103c2 0x22dc03d41a38342)) (q (w 0x4640a0814302d2 0x39a0e5c0430052 0x50422a81cd8ae6 0x140413081cb0426) (w 0x10c01481a3005e 0x932066c1a1019a 0xa4125849b1b3a 0x26520d0c25b0086))))))) (q (q (q (q (q (q (w 0x15cc0d0802f18b2 0x10c014824b049a 0x1f404041a184b6 0x2e8426184a51e22) (w 0x1f6160859703ba 0x68e40982030559 0x187403e811900f6 0x50c0a082970122)) (q (w 0x49c52641cb8086 0x74630e890a824f 0xa409d8d8b0da1 0x49c0e881d58086) (w 0x6840e5854316a2 0xa5c12d81410286 0x78402180290686 0x5c2093c0cd045a))) (q (q (w 0xa430e817f1216 0x68c05441718086 0x50c0b88265016a 0x5c6021861d0282) (w 0x2440218343052e 0x33609380cd045a 0xa40a081690c09 0x1fc2093c0b50086)) (q (w 0xdfa0d0c7f70c56 0x49a011c1a50046 0x49e2a680e900f2 0x18740a081690501) (w 0x5bc05a80430052 0x8b405a81270342 0x18141408984824f 0x78402180290c3a)))) (q (q (q (w 0x33bc29181968347 0x69416b8172834b 0x8b4048861b067a 0x2cc12e824b05e6) (w 0xa4066831114a6 0x49c19080df0086 0x49e066825d0086 0xa40e5c06b1475)) (q (w 0x99409341d78086 0xc3416b814c83df 0x244021861b0172 0x33412e82f3045a) (w 0x9741d340b983de 0x3220a6c04302ba 0x50c0bf80650072 0x53416f81e10086))) (q (q (w 0x7bc09380b9019a 0x10c10f801480cb 0x118449b823c802b 0x24ec432859d084e) (w 0x2e61f883eb07ca 0x11b2064c4110771 0x15b40a0804509ea 0x182c2ce84ab0a86)) (q (w 0x150425e85830c1a 0x29c00b8a870172 0xc8c055801501be 0xc441258a530166) (w 0x19419081270052 0x56066825d0086 0x5402185430721 0x27240184015824e))))) (q (q (q (q (w 0x29e035899c80cb 0x7aa055c267033d 0x162c01840b98122 0x50c5a8880c819b) (w 0x1adc0148749024f 0x5362a180430282 0x5fe0218c1f0c29 0xb220cfc0911195)) (q (w 0x10c01483430282 0x7d60218a8703df 0x204c683420f93f6 0x83c0fc82230432) (w 0x2442b1804313f6 0x504290420f8156 0x10c014814b006e 0x7bc055814d078a))) (q (q (w 0x2ac0218a87041e 0x7be0fa80aa8297 0x1b020bfc17f0155 0x5340828b13014a) (w 0x29467387da814b 0x393c47a40a58a32 0x2942e687410ed6 0x5fc23f85410282)) (q (w 0x2440f080430052 0x14c40a683c5002a 0x52c01881ef0156 0xf140488bd6814b) (w 0x29411181f9029a 0x12341a140a58086 0x2aa430985ab09ce 0x5341e28a870122)))) (q (q (q (w 0x52c02180ab04ce 0x186c74540a5814a 0xc8418e8e0516e6 0x29417983110646) (w 0x29602180ab0122 0x5bc46288370335 0x64c0f080430052 0x24401481eb118a)) (q (w 0x1e42a0815d0382 0x78405280430622 0x8f2055c14d0156 0x1b420a5c51f006a) (w 0x752053c689014e 0x52a0bfc14d00f2 0x78400a815d0b9a 0x4ec0a1814100f2))) (q (q (w 0x294055817f0086 0xa8449940a5829a 0x2ae017887f0abe 0x173442888c10bb2) (w 0x10c09d8029179e 0x52c09d8a4e8297 0x5402183430282 0x75a0a6c19f03c2)) (q (w 0x89c054819d1132 0x5040f082e30286 0x5fe05280430546 0x64e3ff862b0ff1) (w 0x5c405c82750c09 0x2d40cf8343052e 0x2940488043029a 0x141c1d087dc8173)))))) (q (q (q (q (q (w 0x3a40c980910c36 0xc3c646414d814a 0x5bc0d0854d0086 0x2a0a0b8c0a5016a) (w 0x8c4119864b007e 0x8bc16d82d70c72 0x53428e81710ede 0x24430d87a5100a)) (q (w 0x64c09880b905e6 0x15340b68167028e 0x29405a816f0342 0x2940548091120e) (w 0x2440f580430286 0x222c15e8cee807f 0x7e401181a88263 0x11940f581e702ca))) (q (q (w 0xb04696813108aa 0x10c01f80150122 0x222c03240238a9a 0x8c5b98e311536) (w 0x5404880290c36 0xc74190831105e6 0x8e02180b9007e 0x79c0898203023d)) (q (w 0x244021802903d6 0x8c032c143014a 0x19402140238086 0x2dcc54e8e0480cb) (w 0x186c011806509de 0xc8c18882f30122 0x2e401f831d0642 0x3fc72b40238086)))) (q (q (q (w 0x8c0b9816b05b6 0xbcc01f83110646 0x244021861b0172 0x50c1ca4023814a) (w 0xfe01180a50086 0xf4c025836b13a9 0x341430b8539076a 0x115425484a500c6)) (q (w 0x4c42f280310892 0x50c0bf819d16a2 0x5401481410686 0xb040118067014a) (w 0x2a2025c03f0086 0x8cc0d1406580d6 0x1a04344868b0182 0xc44018806b0226))) (q (q (w 0x2d442a680650262 0xb0402581410286 0x29400a80430052 0x341a025c03f0046) (w 0x50c032831f00d6 0xfc01180a50086 0x50c032404b8096 0x209434040918086)) (q (w 0xa44c2806b02c6 0xd0c0a581e10086 0xc840a0813b03c2 0x24400a80430286) (w 0x5605280230096 0x3bd402884a50c2d 0x2441908143002a 0x784021804b02ba))))) (q (q (q (q (w 0x5601f8023014a 0x1cf40ee88390101 0x95431340238052 0xeba01fc88b0b2e) (w 0xd4c1ae804b88aa 0xd40e5868080a3 0x24602181430052 0x2032052c5470029)) (q (w 0xdc0e6406580ca 0x4042a480570156 0xa4017831108aa 0x10c09d814303c2) (w 0x284202bc01504ca 0x2e60218029165e 0x2ffc07fc29703a1 0x8cc00a8549075e))) (q (q (w 0x24403280570172 0x10c0a18265014a 0x9b2080c4550062 0x2b141b1838d01fe) (w 0xc405c8233011e 0x11540e7854900a2 0x5402b80230202 0x99404880a500ca)) (q (w 0x1e5a07fc0430286 0x67413686d7162a 0x14ac03f8343044e 0x78402186170a5a) (w 0x40600a854916a2 0x1fe304807f0bc1 0x1fc309858d0451 0x18c080847f094a)))) (q (q (q (w 0x8c018823301fe 0x15c05c813b0052 0x994052809100ca 0xb1a011c0430286) (w 0x10c01484a50c1a 0xc411980c880ff 0x18c05c8065142a 0x2e602180291a0a)) (q (w 0xff411084b70f1d 0x182c5a682c70892 0x341405c852b1cba 0x15c09d802900c6) (w 0x19403f80150a92 0x50c1328091014a 0x23c1b040b98086 0x11540288cb50102))) (q (q (w 0x2fc03f80b913ca 0x542a48023067a 0x244052806500ae 0x8e021814304ca) (w 0x261402b899d0e81 0xa401180b50da2 0x10c09d814303c2 0x18bc361402384ca)) (q (w 0xe403d40578d8e 0x8c02181190286 0x54011853f00ae 0x540a08042802b) (w 0x1b446c8e56802b 0x15c03d816b0182 0x15442a28e430232 0x342c0a0813b0286)))))))) (q (q (q (q (q (q (w 0x24c2011c043002a 0x55c67e4039802a 0x1154559806280af 0xaec1c340658892) (w 0x50402b809c80f7 0x4ec70240918086 0x342c0118c9500f6 0x2440328043002a)) (q (w 0xc4105802900ae 0x8c0a08a870426 0x19602180151a16 0x325401482b91535) (w 0x342c0118a870416 0x1960328043002a 0x8c15d8a8700f9 0x15c549407b8086))) (q (q (w 0xd0c03d87350586 0x19409d80230052 0x19602180151a16 0x50c03282850751) (w 0x2a1c00a8d0b0052 0x1aea032c0430046 0x1d3436e876710ce 0x1ec39a80430052)) (q (w 0x50403280290416 0x54685813b0046 0x19464a8b750086 0x342c0118a87063e) (w 0x2dca032c043002a 0x334454d8e0510ce 0x4ec0328bfb1cfe 0x2a1c64a8029063e)))) (q (q (q (w 0x5468580230282 0x113c1c340238086 0x342c2a5802280cb 0x542ca4023802a) (w 0x10c19f802280f7 0x50c04381f680fb 0x248463f80110016 0x1f400a8d0b0aa2)) (q (w 0x10c011831d0642 0x33840d5802280fb 0x10c01183230062 0xfc0598a52810f) (w 0x1f41608087034a 0xc4418e83210052 0xfe03d80430046 0xc8c0b5805708f5))) (q (q (w 0x10c01f81410046 0xfe00a8d0b0a8a 0x1fc05f8d7b071d 0xb040a0806308aa) (w 0x46407d87470286 0xc741908a9b0072 0xc8c014803f0da2 0x1ab203dc0430046)) (q (w 0x1b440a0807b0746 0x8c1918029007e 0x1cc4793403f8086 0x50402b81430d16) (w 0xfc3a080151a16 0x10c01183110052 0x154439880e88047 0x50402b80151a16))))) (q (q (q (q (w 0x10c0a180a9016a 0x212c00ac0230072 0x229201cc83d0047 0x153c41e8ec713da) (w 0x35c020403f8212 0x20d41218b9b0cf2 0xfc2a7883d1d8e 0x354165403f8aa2)) (q (w 0x153c6e5883c8083 0x38dc425403f807e 0xfe00a854b007e 0x2400e88431b31) (w 0x298c0184043801e 0x1f600a8c1680f7 0x1b22022c0450061 0x1fba03fc6c10bd6))) (q (q (w 0x19bc3b740878bd6 0x1b8a048c7750eda 0x2763ee87550b1e 0x1572052ccd50d39) (w 0x19bc35140a9802a 0x2e600a820c816b 0x19205fc0790f1d 0xc7c5e1802f0a56)) (q (w 0x5404140658576 0x3262c280308107 0xcea074c5830061 0x5419a40fb802a) (w 0x4062b7824c81ff 0xc2084c56f081d 0x167401841198b2e 0x52e20280308263)))) (q (q (q (w 0xc20a6c4090061 0x542ff41578afe 0x5ae00a860082cf 0xc20b6c0150c05) (w 0x166401841718486 0x5fe123803082e7 0x22120c9c015066d 0x15bc484419b8ade)) (q (w 0x67e4c78030833b 0xc20d0c9bf0061 0x5423e41a392b6 0x6a61378030834b) (w 0xc20d5c56f1589 0x2b2c01841c19402 0x7364d680308397 0x28b20e7ca090061))) (q (q (w 0x226c01841d18ade 0x75e4fc803083ab 0x26820f7c01509b9 0x2c3c01841f58ade) (w 0x80e2b78a5c83ef 0xc2105c56f083d 0x222c018420d961a 0x84e2d78030841f)) (q (w 0xc210ac0151015 0x329c01841b18362 0x87e65180308433 0xc2110ca3f0061) (w 0x15bc54842239742 0x8a65918030844f 0xc2117c0150e21 0x193401841dd83ba)))))) (q (q (w 0x8ce56780308463 0x22d211ac0151029 0x54414423d8ade 0x91e2b788c68487) (w 0x3b6a125c56f1d8d 0x15bc6f8424d8ade 0x95e774803084ab 0xc212dc56f09a1)) (q (w 0x27b4018421d843a 0x98e21b803084c3 0x3da132cc3f0061 0xdc01840f78ade) (w 0x8961128030806f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,614088990132466720600023302203),(5,98967590600839),(8,98967590600843),(10,129),(12,107212048482320),(13,118210386133016),(14,15704932475),(15,15089792472952080818210),(16,139100771770541),(17,999542),(19,15704973435),(20,1581239),(23,139102583791803),(24,1982578),(25,5756032738067560767504),(26,14429650968),(27,121510464962674),(28,136354878374010),(30,1135033564297379959),(31,1116995523670524024),(32,614083246332735893521032347799),(33,1053948977983152251),(34,8486470661086043594866),(35,1121529362283692178),(36,3154329617),(37,9187514494833246453960),(38,133603213631566),(39,9298280541962477576307),(40,1121522765482541251),(41,128655411290235),(42,1139547611231650008),(43,10200997911),(44,1080966727188471920),(45,1103511113872875695),(46,1121514516997619865),(47,9298194941127722131495),(48,12885901430),(49,14362787926),(50,76473745650144578807226549),(52,972895722381369361),(55,14497112150),(56,1135020368278290479),(57,968375087236817043),(61,842266599142613106),(62,64878367432783),(63,1135035759159369752),(64,76473745663667472384401594),(65,8188272695),(67,1053968765031506022),(68,9150449853955188408377),(69,963870386016608273),(71,73148498561853053369696456),(72,9298240005715526598714),(73,9335174026812032729202),(74,1053947878404218944),(76,16949685328359529442341665865445228578),(77,864770297587687446),(78,1080963976596946969),(79,282270278373146871828672757766),(82,8855085735305684836411),(83,6715317483540943650863),(84,8188223543),(85,9335025384931968041116),(87,626472622208523650349258973356),(88,1094498968627798199),(90,9297807596374725582864),(91,4169446095851568111630),(92,7919788091),(94,91814522912815),(95,113262784274447),(98,12483526678),(99,83568924221463),(100,134155586650226),(102,124258908258418),(104,119311441690744),(110,927841588460568591),(111,98968060395688),(112,7084112739684938604602),(114,1080966173405634672),(115,7969961829223347151000),(116,134155586912370),(118,113262180548635),(119,76170813002772444426846255),(120,8117544776917985763467),(121,4501487489178541875259),(123,136351656632435),(124,972895731307700371),(125,4362534960),(127,35738154893360),(128,819754100241612915),(129,121509458231453),(132,116562393710707),(134,864776894657552398),(135,1121499123901980838),(136,9187514494833112236232),(137,8486322008206566809616),(138,10134085679),(140,139104933027954),(141,76473745654660272995360846),(142,9298194958719640068155),(143,8855473083357954695207),(144,5608458752491461664792),(145,43985767317521),(146,14362820694),(147,927847629801775129),(148,213014),(149,8929264584699810431133),(150,532372856547274895651708911754),(151,1745010702),(152,139104664330354),(158,73451135908181125438824642),(165,118211795902578),(166,118211661160562),(167,873790146729820294),(168,873792345753075846),(169,1094480824873951386),(170,124804368777350),(171,134704335839346),(172,873791246241448070),(173,8965964399369407094918),(177,12483526683),(179,563017031416119388),(180,100065759125527),(181,563017031416119356),(182,563017031415988284),(184,102816619585650),(185,136905641074802),(186,136903090692231),(190,9335174031210415063234),(191,102816350888050),(193,819750800968704134),(194,69520835506119555154632786),(195,139103053611036),(196,14429986840),(197,1035927979517992976),(198,316942875637810694200416813070),(199,1094498968694907027),(201,4362567736),(203,1139547611231699154),(204,1035930175722348591),(205,1116998268691046464),(206,1117027412326383731),(207,1017928977057505394),(208,8670811988389457387634),(209,842273746773524594),(210,8187994167),(212,1139542662825287794),(213,972895731240714355),(216,3894675784061386728966843488157760),(217,8966158069548157690003),(219,1080990366620901488),(223,837765199746654346),(224,1121528813870293106),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(228,15705235579),(229,1139534964968824946),(230,124259109585010),(231,1121520566459342962),(232,118211527385203),(234,1099002568255373426),(235,972895729294139506),(236,113812339212352),(237,549489187821797435),(238,1139547609687883890),(239,12281921654),(241,819740900195745819),(242,1080959577745129498),(246,8855473096552094556231),(247,7718363195),(248,38689315873756188189671441),(250,1121514518608420979),(251,1121520564580032626),(254,1135013217291591695),(257,9298280537015010918515),(258,133606837543093),(259,1135035757279961163),(261,623997044287575753677314777203),(262,846779544618819698),(263,1139547610090455154),(264,16174735483),(265,9298276030114096889970),(266,7718395991),(267,1080943082922696719),(268,842274297670066290),(269,282270278373169389826809610246),(270,9187559539076192968818),(271,846779546565165170),(272,842274297670320242),(273,1139547610761625714),(274,8523364138790316728434),(275,626472622134709627167352127603),(276,8338874179505261527154),(277,355820107844632593),(279,7718396007),(280,1139547609419415666),(281,1139534962821079154),(282,35737886384145),(283,100616656707630),(285,8855486620552029077654),(286,126458199466099),(287,13893034107),(288,101712409403440),(289,8188272743),(290,8966171580347039801491),(291,1135043461646278768),(292,1139547611231617193),(293,136354877857907),(294,1035941171979771982),(295,14497276099),(296,1121499123834757255),(298,1117005965272440910),(299,76473745650164369412382834),(300,1135033562149388407),(301,1053968769527734336),(303,43435675926575),(304,76471457997163812218822770),(305,9187473954736193069170),(306,124255217016946),(310,1121523864255873208),(312,4390680909651254837295),(313,535964093476372503),(315,20273039378020927273554197639621591080),(317,76473745663672971687264424),(321,15502794778),(322,72544183072838549678710838),(324,69521204589650608743833750),(325,594280738807008908822534692914),(334,12483256440),(339,9150666030035837517881),(343,1094477526070411414),(344,1035930181091385402),(345,8486470650642897944723),(348,9335174029561348718773),(354,126451823632439),(360,4538407992325514420271),(362,8855274886490034200601),(366,7600923335263932358715),(371,73449143448125039587704966),(375,16711630971),(382,544983387358937113),(383,1080977167783157775),(384,1135009371148263485),(386,69520835551139058686623766),(389,136903963369553),(395,5030639278599972398496745404956810),(402,1982587),(404,16913350779),(405,76171181721460790237028408),(409,616567590700027555275953782978),(424,8634004010904221769771),(429,160629894382547443879281153818676974141446),(432,8486475169637500330190),(439,995362593965752346),(441,6752057803121543815194),(442,7158178969948368552070),(445,1040450275608019079),(448,1035941177416278150),(449,1035945575462789254),(453,47153420190272548759887888),(459,118210990121095),(460,1080969473349263407),(462,927841588460838938),(463,102266795638811),(466,1139529466940817602),(469,128656552321162),(472,133603213631635),(473,7600923333065513107503),(475,70376462442583),(477,9335174031209408135340),(480,1237006),(481,8855301925681393688590),(483,114904267309126),(485,43985767284750),(503,1135020366264680526),(507,4722929496051092742223),(510,136903761952962),(512,12470512451469814947858),(513,12470512453668838203410),(518,117661972979858),(522,117659958697998),(526,531473140380385302),(528,463919145969901590),(529,1094478076094898315),(533,67078330392679),(535,531472590289027094),(537,549489187821797402),(545,8389599347),(549,113259361722390),(557,977399330331181209),(567,76473745650164371090432194),(569,127001176842300),(571,549489738181656650),(572,72542633375163836296192038),(586,1116998272918962240),(587,131953878499355),(592,67078330433601),(600,194621209362531),(601,118211795427475),(606,15705358563),(612,4362567728),(614,8855256872091524980765),(615,1022381993511927846),(617,1139532216323989698),(618,76473745650164369345388712),(621,117659958435866),(626,66524816048183),(628,4501415417289308979229),(649,1053921484755820566),(655,43434400669721),(660,128655343706179),(666,8188248129),(670,1094478076094898330),(685,15705071739),(691,1139535512979595432),(696,131953878589552),(704,5301985306),(711,50031470288921),(712,819740899390439471),(714,1925166),(738,123314861355260900778098742),(742,8633923006042299809964),(745,9150639016132104618097),(749,131957033476281),(770,180238),(790,481935193277063185),(798,950361788171845811),(803,118479158076802384079274038),(809,7084031653450363699214),(812,9335133469124001595504),(813,80273610948675),(814,1859759),(815,508963386433069073),(817,12507189738243388162054),(818,1035908187906162790),(819,3219811),(821,3285347),(822,3285357),(823,68727396507755),(826,1080944184179867760),(829,1053922586415644778),(834,5838921754),(842,8855279414832968810608),(870,1139543211440218306),(888,819735405792378934),(890,837749804301860922),(891,864771402066083904),(895,8855405529915917942896),(897,927821796849270862),(901,80273610948698),(903,118761216123083),(920,5301780497),(923,138550679920694),(926,133603750527158),(1031,128655075270710),(1035,4353895526037841174575),(1038,7084112733087063343133),(1040,1117021362663121002),(1041,126456320278555),(1042,3691200537),(1045,70729761325719340385222670),(1049,15704998011),(1050,136354878636151),(1051,6107389966),(1053,136353804632183),(1054,136354878374007),(1055,8855198355534348337206),(1059,508942495175229478),(1060,118211527385238),(1065,1117024664419229808),(1070,963850593868234838),(1071,16912957563),(1073,1134987379708313724),(1074,139103053611202),(1076,116562259992770),(1078,58033752512761016609267776),(1079,1117005969500332110),(1080,963875885588340800),(1082,1135024766056366199),(1083,1121530462063755417),(1085,126456051982426),(1087,1139516821147631770),(1089,14430003350),(1091,1116998272918937664),(1095,9335174030109896622264),(1098,1139547611231748312),(1103,1116998272919207993),(1107,8486340029205837258813),(1113,1035923583082487942),(1115,3154296849),(1119,67078129066049),(1121,4612235521361185693788),(1126,74961887021007882399752251),(1128,8486150848333935501359),(1130,1135043461982617789),(1131,927843787484020783),(1140,1022419930287661190),(1141,7084369458607325446191),(1148,1117021365884346474),(1149,463901001410535438),(1150,8855401027965893673072),(1151,102264245444630),(1152,576496490391207965),(1163,132505916866767),(1164,1139544860908855483),(1165,623994323983012571395736059946),(1168,98967590625448),(1169,76171182126824894981734459),(1170,213006),(1171,118211393167510),(1172,7084252354570109820987),(1176,1974318),(1179,119311441690818),(1181,132505379938498),(1183,7084387452663326171179),(1190,9187577558973267247304),(1191,1117019165250478158),(1192,8486326530506415587462),(1194,113262180294678),(1195,481935743771074589),(1196,117655663566870),(1200,1094477526070542490),(1201,869297544030929050),(1203,9298086840439994327101),(1210,100616656593031),(1212,67624327675960),(1215,136905573990569),(1216,118211594494102),(1217,819734300642893839),(1218,819750799357165583),(1220,1080982672120594589),(1221,1134992877669023791),(1222,5838684185),(1225,698125018559299658),(1226,136903627784342),(1230,3959660558),(1231,563012083009732682),(1233,481939042305957930),(1240,1121530462131069129),(1242,1035933479626268736),(1249,50033617772569),(1251,5301813265),(1255,66524816048153),(1256,544997684231815238),(1257,1139544862318362829),(1259,1139547611231822045),(1261,995362593965686810),(1263,5838921742),(1265,9187577558973267239112),(1266,136903963369680),(1269,1040450275608289415),(1273,8486331036855090659496),(1274,562985691509047338),(1285,1121529913046130869),(1286,1892398),(1287,1269782),(1295,544983388030165042),(1296,1080992019110232231),(1300,4353895502396998934550),(1303,1040450275608510671),(1316,8633918497494601515146),(1319,12483526670),(1320,95663619170363),(1323,1139540462862344379),(1324,927843788289867823),(1327,9335151511563212128460),(1331,819713961355730998),(1337,563008783400951837),(1340,1695790),(1343,128655746359360),(1346,62127709175825),(1356,4390834039735837974575),(1358,549472143847800861),(1367,1171478),(1371,119311374639250),(1374,7383104141735320859482716518301739),(1387,1139516821147566234),(1389,76169411027718040785748122),(1393,9187518998982964994201),(1406,1121523865061089449),(1418,6107144206),(1422,4501487493026295537711),(1423,103916131229862),(1426,8486470663288824971398),(1428,563012080190840849),(1439,55313890847087887261229070),(1447,62125561430033),(1448,113259361722383),(1452,62126769537071),(1455,7600896313671134404686),(1457,117659958960218),(1460,927847080649941007),(1468,116006866083869),(1477,121510397894802),(1485,968374537145409671),(1486,85767209050159),(1487,1974499),(1490,9335151511563211866284),(1492,1139513522210095274),(1495,508942495712141337),(1496,7969961829223346929810),(1497,116562259886225),(1508,1085488470972596418),(1511,1139516821147631786),(1519,1121515618388508818),(1527,134704335896755),(1536,13893058683),(1541,927841582420713487),(1543,68723839295536),(1544,1121529912375025817),(1549,62126769504303),(1550,1080994218401956011),(1561,103916131229846),(1563,9298194954321929101383),(1577,819740354534367366),(1583,837749804301860987),(1591,995414829090488477),(1596,10470252679),(1598,842273747646120104),(1599,98967590600871),(1606,9298240005716869087344),(1610,1121502422705234089),(1611,1035941176207663182),(1620,6899911046515666509959),(1626,136903225057464),(1629,105565599522880),(1631,8523238036351483216022),(1636,1121521114201645228),(1638,1139513522210095258),(1639,1121528812863414441),(1642,50033081147409),(1646,927840490828922958),(1648,10469466139),(1654,26391433494545),(1660,1053968768856678506),(1666,117659959230487),(1668,1035926881885814886),(1669,1425454),(1672,50030933418001),(1676,9150620988537844391975),(1678,47832514355238),(1682,463918595677175822),(1683,36574359938862522055385113),(1685,7932973744041330139274),(1687,43433930907686),(1690,1117019164310954048),(1697,124806113878154),(1699,50033081147439),(1707,136905573728409),(1725,990910679506084034),(1727,138551351009344),(1732,702640712545919023),(1734,819750799357165597),(1736,126456051982423),(1737,9335174031210079502548),(1740,16242262139),(1741,544997681681326127),(1744,128656685883470),(1752,131951865233435),(1762,626456299680560257235109888134),(1769,1116992773615968284),(1770,927847088837361711),(1782,481920898216353809),(1785,9335147005211651268781),(1788,131957099815024),(1791,138554572234864),(1793,126458199982199),(1795,1080962878159519856),(1804,126456051982451),(1806,16174760059),(1809,5301985302),(1813,8633913976300372017275),(1815,302093037177474016524588769367),(1817,136351656632410),(1819,136355146326136),(1824,138554170097787),(1827,8855491099955487432747),(1828,1135043457754038391),(1831,927843781712404495),(1832,1053968764628787306),(1836,138548129783824),(1844,1117024661198004336),(1845,1035927980054863896),(1847,102266796204086),(1851,47834057793561),(1853,1080925488522158127),(1854,1139547609419407541),(1855,9334921798841533825192),(1866,126458199466074),(1872,47831910129681),(1877,1080992565912625264),(1897,1117024656970113136),(1899,1080990362393010288),(1902,1040450275608486038),(1907,113262180917326),(1919,1035937327380496551),(1922,1080990368768385136),(1932,102264246067216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577352 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2133c4230061 0x1cf401842699be6 0x63600a818c84df 0xc213ac015076d) (w 0x5459f429192c2 0x23e2b7808e853f 0xc2150cd930061 0x22540184197832e)) (q (w 0xab64eb80308547 0xfda15dc0151201 0x14f401842bd802a 0x8161028030857f) (w 0xc92026c04d0061 0x15bc02342c18ade 0xb0e18b8030808f 0xc2163c2e70061))) (q (q (w 0x56c01842af855e 0xb262b78d9882b7 0xc216dc3b10061 0x6cc01842e39416) (w 0xb9e1dd80308367 0xc213dc27b0061 0x91401842498492 0x63e0c78030848b)) (q (w 0xc200ac01503e1 0xccc018415382a6 0x15602a803083e3 0x4aa058c0b10061) (w 0x4f4018412b8ade 0x5f60be8030827b 0x2ba040c0810061 0x304401840af8ade)))) (q (q (q (w 0x39bc14d829c8063 0xa762df80228537 0xbb2181c5b90045 0x64a106c20d06ea) (w 0xb0401143078532 0xc4e0a08056861b 0x1d6a18bc15f09a9 0x9d43a6431d8886)) (q (w 0xc743a384d284eb 0x1d4218fc4550eb2 0x16c02983030a9e 0xc7c18e8919033a) (w 0x152c16440538eb2 0x3dc02987430942 0x3632029c4550eb2 0xb04250405b8286))) (q (q (w 0x14c368805b0e86 0x14e22a80f70eb2 0x1d0422a80f70171 0x9d4031405380a6) (w 0x15444c2405380a6 0x14c09c860501ba 0x1d0a02dc4551a0a 0x3dc3ac813b0942)) (q (w 0x4d4029805b0582 0x1cdc011405380a6 0x2e6234803080b7 0x1c8a0cece030045) (w 0x227c3448551046a 0x9d609c813b0e86 0x20f218ec0150e45 0x227c11a431f8a9a))))) (q (q (q (q (w 0x152c09d87230e86 0x1d0a190c1390d12 0x1d5409d8545063a 0x1d3c190882b07ae) (w 0x4e434487450dde 0x1b43a682750e92 0x9d43a481390d12 0xc7670c830c84eb)) (q (w 0x1d542f082090481 0x28bc2a08d7b0836 0x1a43a442098e8e 0x4ec1ea87430412) (w 0x4e409589e50d12 0xc3407b85bb00c6 0x3de18e80530e8e 0xdc5e481c10279))) (q (q (w 0x4d413a420988aa 0x1d24104808a8483 0x4d409c86890e8e 0x3de2a180f70482) (w 0x1d14377874f0029 0x1d0c09c82098d12 0x9d62a887230276 0xf5c120845500d1)) (q (w 0x3dc3aa82750e92 0x1d2404581390d12 0x4e4344813504ea 0x20f422a8e028117) (w 0x906177802281ef 0x8a13ac2c10151 0x2ec14f43219066 0xc04494878a853f)))) (q (q (q (w 0x3fe14b80fe8647 0xf4a192c23f0045 0xc9e05d8aaf07c6 0x2fba033c0670781) (w 0x1794510828d021e 0xa9435085e1196a 0x153414b88b70d02 0x35421c80bb01f6)) (q (w 0x342c04d80290732 0x19c2a183d30aa2 0x19e01480bb064e 0x1a6447f83030099) (w 0x15442a68d0b116e 0x26e05d823f078a 0x3ee0d584190955 0x3ec02681390189))) (q (q (w 0x10e405d83cf078a 0x182033c09b00ce 0x150c2a6894d106a 0xd9420d8029047e) (w 0x2b40338ab7081a 0xd942a6838280cf 0x10f4056802b081a 0x2d410b402b80ce)) (q (w 0x1d72033c60500d6 0x8a04dc3230602 0x380c52f80b58652 0xac1b3854d0a92) (w 0x2b4206841b1716 0xb1415840fb8a86 0xf4c38783aa842f 0x386403385128603)))))) (q (q (q (q (q (w 0x10642a68a5f1a16 0xf841ec814b0836 0xd4c18083e310d2 0x36c09f808480cf) (w 0x2ec2a88067004a 0x10f421c802b015a 0x182012c54901f6 0x50418f85490392)) (q (w 0xac012800701b6 0x1732030c0fb015a 0x4a40ae8163065a 0x2e4118815709f2) (w 0x21dc2f2810904c6 0x150c09a80eb0832 0x2ec2a684ab0a92 0x9400380db0282))) (q (q (w 0x3ec21c80ad0056 0x3ac023406780c2 0x18403388690296 0x1c06d80fb06a6) (w 0x1544056802b004a 0xda015c43f004b 0x4cc06d40478212 0x18a030c029000e)) (q (w 0x198c2014067834a 0x108421784130142 0x4a401d807706da 0x32a408740778c0a) (w 0x1ec2042c1610556 0x2c7468540a1933e 0x13fc294834d0692 0x9476e40ad8ebe)))) (q (q (q (w 0xd1c12f40b9945e 0x32c4ac40eb8692 0x14fc3d040fb8f22 0xd2c1a481da8213) (w 0x8c6075878c83b7 0x205a0edc5fb03b5 0x1e742e0834d068e 0x3ae075878d0a9a)) (q (w 0x1ca2131c9d10f39 0x115405c40eb81d6 0x7242a580ea8603 0x1e7207dc0fb0046) (w 0x3ac07d85c10a9e 0x3ee1e389e481d7 0xc7e1a48347006e 0x245c25583c70f19))) (q (q (w 0xd6c23b844908fe 0x1e641ac8349068e 0xd2c00180010df2 0x3ac3a2821106ae) (w 0x1e442a0879d0b7e 0x2b408440018f2a 0x8443a240038a8a 0x16cc25040ad81d6)) (q (w 0x5c45cf820f0f5a 0x1d1405680290eee 0xc2a0879d01d6 0x84c49d89e4815b) (w 0xf1410281cd006e 0x5c429f804d097a 0x150400080ad0006 0x60758745068a))))) (q (q (q (q (w 0x1d1402683c5063d 0x84050400381d6 0x12f426f82211992 0xd243d080030162) (w 0x1d1400087a5069a 0x3fc3bb400381d6 0xbcc07587450052 0x95c474832c8143)) (q (w 0xa3410c815f02ba 0x87c14880a113e6 0x151c0b880b10a2a 0xc2a587290402) (w 0x3ac3a280290eee 0xa32050c0010f4a 0x8040268171017a 0x1ddc001854b0e52))) (q (q (w 0x1e9407587450052 0x115422240ad8002 0x151c459802d050e 0xad405080030a96) (w 0xb60758745015a 0xb4050c1150529 0x134001854b0e52 0xe075874502e2)) (q (w 0x2ec016c993055d 0xd241a385b5085e 0x1eb407587450696 0x2b63ca85ed0006) (w 0x1d141a583490059 0x1e543d885ed01d6 0x1acc17989ce805b 0xb406a80d902b6)))) (q (q (q (w 0x1ddc3d880ad0f22 0x1eb407587450052 0x388c394402d8006 0x56c32d831b04c2) (w 0x3ac3a280d901ae 0x10ba056c0bb005a 0xd1c05687910b6a 0x2ec00187ad0696)) (q (w 0x3ac0268744815b 0x137c0d140ad815a 0x31fc18c8266817b 0x2f40c782330cb6) (w 0xa3c0ca802d0302 0x1d1405681a302e2 0xd341a3826301d6 0x43d280030f5a))) (q (q (w 0x99c0108d428003 0x40588567043e 0x5c41478195005a 0x3ac3a280ad0346) (w 0x40ed875e8003 0x77c3a240018f2a 0x1e7400085b901d6 0x1534000c0010582)) (q (w 0x153c39440038462 0x2482000c0010006 0x156a001c08504a2 0x2ecc4f2402d8a8e) (w 0x2f6128800a815b 0xb0401385150161 0xa540bc82c281af 0x8640b880d701b2))))))) (q (q (q (q (q (q (w 0x6d416082c70006 0x248206bc029004e 0x86406b89750552 0xb0401382c7036a) (w 0x36608b821e81af 0x12aa075c0590edd 0x72c1b440ff9766 0x35a084c52b0a22)) (q (w 0x5340a840d78566 0x116c69583970882 0xbfc302411786c6 0x1b0c060854902b7) (w 0x342c3aa87a7022e 0x35c0de82c10376 0x35e0dd81bd0a8e 0x6ec68582ff1629))) (q (q (w 0x1f7430b831b0dc6 0xb046ff8109006e 0x35e2a487a701ae 0xa0468e803b0435) (w 0x426000868513be 0x2f208bc1a90541 0xdcc0c94085810a 0x2c63e8ba8817b)) (q (w 0x15c450781a08017 0x60616086ff0176 0xb2400e81711d55 0x35c134800a832b) (w 0x68c4a881791bfe 0x6042a3817100b2 0x2e1608571032a 0x606174831b0215)))) (q (q (q (w 0x342c58a854905fd 0xbc434a86e30a96 0xbc20d0c7dd01ae 0x1c0c041a381ae) (w 0x68c6ff81a10012 0x15246fc418181ae 0xc6c58a86e28343 0x55c59241a385da)) (q (w 0xb8409786150176 0x342c17f81a301ea 0x37fc3ee85470a96 0x6840c0803701ae) (w 0x1b0a097c2c11bf2 0x342c08581330a3e 0x42e3aa854b15ae 0x604116800b0515))) (q (q (w 0x42c3c281dd1006 0xdc3df8dff0016 0x4bc2a5800702fe 0xb0406b81a10302) (w 0xb840d140079bf2 0x37fc3ee82ff000e 0x6840c0854b1a16 0x37e42a38df901ae)) (q (w 0x2e7348022800f 0x163c34e81390dc5 0x1b0c11287550e62 0x2ec069854d0f7e) (w 0x115400540d38fba 0xdec11280070017 0x7844a840d381a6 0x396072802281af))))) (q (q (q (q (w 0x13240c9819104ed 0x4be17f89de8217 0xc1a099c5490489 0x115c220418185e6) (w 0x33e3e780cf029a 0x1efc06181330f9d 0x1b0c3ee8cd50252 0x4d424b876f0d3a)) (q (w 0x8ac68541338272 0xa4402c804d034e 0x4ec3c28133020e 0x832099c1390d3a) (w 0x5c00481070302 0x1e1436188b71a16 0x15c09c869d0276 0xb5409a81330eaa))) (q (q (w 0x4d436181330eaa 0xb0405e41338fba 0x125c01487850266 0x33543df41818ede) (w 0x1dbc17d81808323 0x1a720c0c0290f0a 0x1f9c38a80150272 0x342c01487850002)) (q (w 0x37120c0c18100b2 0x3c00b8009020e 0x125c2a781e48013 0x400a8d0a820f) (w 0x152c11787f88343 0x1c5408387f10342 0xa43c281330fce 0x1a740c088050012)))) (q (q (q (w 0x9d43aa40098272 0x682004c1330012 0x153464641078a96 0x3962dd80e48267) (w 0x1a7407280590341 0x1c5406186c3027e 0x1d5401487850fce 0x246d8812904ea)) (q (w 0x1154769802281cb 0x60607287cf0582 0x246d8836f0fb9 0x1bfc22083f50582) (w 0x1d5407287cf001e 0x3e407f81a184ea 0x9d43aa80170302 0x51207cc0e50f9e))) (q (q (w 0x9d43aa80290012 0x271c3df40ff81f2 0x115c25981a11af6 0x1f3c07c869d01fe) (w 0x246d8801701ca 0x342c2a8819081cb 0x1f7416d876f0092 0x133407280091b62)) (q (w 0x1a7400486e30fba 0x33e07280cf027e 0x268a07cc58f0ea9 0x19b425883a1157a) (w 0x100207fc6610cd6 0x120424180ff131a 0x25c53989570866 0x243618db10dc6)))))) (q (q (q (q (q (w 0x1fe41d08df9098a 0x1efc3ee80e50a8e 0x1f3c05d8044812f 0x1b8c3ee89c30252) (w 0x2436180e51b62 0x75a022c0cf012e 0x6dc4298f0508aa 0xc94022409781ca)) (q (w 0x1b0c3ee80f9012e 0x25e00486e3019e 0x27416d81b311f9 0x33c3618045012e) (w 0x15c2004c0e50012 0x404f4007800e 0x25e000818c808b 0x5200fc001003d))) (q (q (w 0x403b40158002 0x1de0db80228003 0x1d54685811f04fd 0x364148409d836e) (w 0x25440bc8efe813f 0x342c08a8295088a 0x1efc03b805902e2 0xa5c08a828e819f)) (q (w 0x19d413382f30326 0x75c4f587851a16 0x1efc014805902e2 0xe8412f8a0c81b3) (w 0x1fe43df836b0fba 0x4a2072c54706ee 0x2ec00780611b62 0x3e6004867480c3)))) (q (q (q (w 0x38c0c4406180c2 0x3fe003802281c7 0x5e60148115836e 0x1534078814b008d) (w 0xc3c0728445088e 0x18407c8179001e 0xdc48c8c8c801f 0x55c00785470a9a)) (q (w 0x1840bc80e5088e 0x18443f813280c3 0x3e0bc8547001e 0xa43aa88250d85) (w 0x3e00780f501c6 0xa400780d30229 0x18642980fe801f 0xa3c41f8c330595))) (q (q (w 0x16dc0b8829504ce 0x8c401800f1cd2 0x18426280d30cea 0x115c22a8009000e) (w 0x33e00380ce80c3 0x33c1e2804d00ed 0x39a203bc061000e 0xdc1d0802301f6)) (q (w 0x2e406c87f90f7e 0x1c3ee80770a8e 0x186030844506d6 0x3fa03bc1351919) (w 0xdac26740cf9cd2 0x1174116843f019a 0xa6415386c30502 0x1544685809d023e))))) (q (q (q (q (w 0x3c3c287f1036e 0x1d5403080250176 0x3e2a683c5009a 0x36a003c0070015) (w 0x1542a380770012 0x3fc0db80d3006e 0x1840078007019e 0x1640ad8d0a800f)) (q (w 0x18405d800f000e 0x261668124800f 0x46a005c26b042d 0x11c5c5400f8052) (w 0x1662d98d26808f 0x22030c0290361 0xf842374009823a 0x33e6c8818480ef))) (q (q (w 0x8a069c3e103e1 0x16ec01140d99dae 0x132416781e681c7 0x12434d40e5924a) (w 0x3e6125802281e3 0x8a07dc2c90045 0xb0418140ff9c82 0x7a426383ca822b)) (q (w 0x47617981928237 0x1aba099c8350045 0x8a0adc7631cee 0x92411d4179847a) (w 0x24fc3c141818546 0x1f62e1807c830b 0x6262a78547038d 0x43a0b2c16503d5)))) (q (q (q (w 0x150403784fd0bb6 0x5941a7835d09c2 0x19ec10a854d017e 0xb1c0d3815d036a) (w 0x5442a78d0b0312 0x151c0e1416582aa 0x70a0b2c54f02ca 0x5860b085470a9e)) (q (w 0x5740c184fd09c1 0x6362a785410386 0xd3c1ae81550a8e 0x185a0c8c16502a2) (w 0xe840e980f513b6 0x153c38181c31492 0x151c33d8c1d0a9a 0x15040cb81010582))) (q (q (w 0xd4c0aa870b0322 0x6240b2815106be 0x115c06d410182c2 0x16f43374161849e) (w 0x626431867b0de2 0x1754037807d0e15 0x60c270818901d2 0x6340e1867502ba)) (q (w 0x153c2a087030cf6 0x1bc4080854d0a8e 0xd4c1ae815502ca 0x217203ec151069e) (w 0xa0405d88830196 0x8a074c5c102de 0x1bc42e0854b0ab6 0x54403e8665058e)))))))) (q (q (q (q (q (q (q (w 0x4040748d0a8203 0xb1c06686f1045a 0x19940a8835302aa 0x1f4332811500fa) (w 0x1f40f7866481d3 0x61a080c0e90dea 0x1ecc16b861705f2 0x334116835d13ea)) (q (w 0x9bc066806106a6 0x30740ae81d30202 0x152c2a281c51c56 0xd7c1a98155034e) (w 0x18607486f502a2 0x61c3858c5f09d1 0x1bdc4fa87b30c2e 0x9bc0668029045a))) (q (q (w 0x1bd41a9835d02aa 0x6fc28781d303de 0x3a437a8061038e 0x1f43328151034e) (w 0x1f662f802280c3 0x16cc42e804b0f5d 0x19941a9835d0b7e 0x3a62a5855a8097)) (q (w 0x4b45cd801700c1 0x4064e3869c80c3 0x1e4096c201012d 0x1d720aacd0b02a3) (w 0x1ba0aec77f020a 0x1be1af842901a2 0x3ea068c00b0045 0x26041b441659c32)))) (q (q (q (w 0x117402a41839106 0x249c1b8802a830f 0x6260cd80228057 0x724419802f0651) (w 0x2a20c8c023031b 0x6bc685419b8592 0x3a5400087d88343 0x32ec01140018e12)) (q (w 0x69e0c68a7e8347 0x22c3a681e30251 0x1f7405280ea835f 0x5240a381ea814b) (w 0x6c604586d081d7 0x6ce3b582430ee5 0x8a085c1fb0215 0x41414141b584aa))) (q (q (w 0x15043ee876f037b 0x16520dfc5410f7e 0x393c09641c385a2 0x1bcc2a78d0b038b) (w 0x71e0de81bf0ed2 0x153c3498ded1a15 0x1ef423982dd0272 0x151c0df81c70ec6)) (q (w 0x1edc2a78154838f 0x6fc0e387090fae 0x57414141558a9a 0x5562a681550ef6) (w 0x51e0a388470e29 0x1c743e181511005 0x7143b7415d8fd6 0x42a0dfc7690de6))))) (q (q (q (q (w 0x20147238c0f05f6 0xc32085c76f0fce 0x71e0aa81c58496 0x49207dc53f01f5) (w 0x31bc01541cb8d0a 0x5540d941038206 0x1f8412187d88367 0x74e0aa81b3020a)) (q (w 0x1bcc3b481071065 0x74c0b181390d16 0x75e14d8978820f 0x387407681c30fb9) (w 0x17ec16981d7047e 0x3b60e98833020e 0x152c6858e4f1249 0x12aa083c833047e))) (q (q (w 0x24dc1b48f1907da 0x18542958131138e 0xdc0c982f30c2e 0x1d843b181cb1066) (w 0x300408387410eea 0x71c07681070112 0x16043e140898366 0x41e2a285431a16)) (q (w 0x574685854b0009 0x5760838549000b 0x1a8417c81390dcd 0x5743fe8ded0992) (w 0x142a88d0b0402 0xe409981071006 0x1604480ed02aa 0x16cc4a78d470fb1)))) (q (q (q (w 0x41e2a28d0b0046 0x57635f813f0d31 0x41e0aa8543020d 0x253c0e1c0790b29) (w 0x1b7a0e3c9250046 0x57409c82a50576 0x1f641d08a850d32 0x16cc429894f11f2)) (q (w 0x41c0aa81c70046 0x71e0768089000a 0x1a6426481391199 0x8042a488f91bda) (w 0x16cc42985511a16 0x1408381550046 0x3b9a002c1c70112 0x1449288330386))) (q (q (w 0x160028c0101da 0x142fe885f0365 0x1aec09a81628113 0x4143f08193054a) (w 0x22417d80bd05f6 0xe400285fd10be 0x142fe815510be 0x1469a81a2800b)) (q (w 0x38c092400582aa 0x3ae07580968113 0x1daa076c037030d 0xaac0394105822a) (w 0x41e2a58a5080e7 0xad40bb84390525 0x45602a827b032e 0x492027c459009d)))))) (q (q (q (q (q (w 0xc4c0624155853a 0x4ec06241778276 0x1d240de8740830f 0x68e01481770e9a) (w 0x111421f814d01b5 0x1b44605899c81b7 0x68a0d9c741029b 0x94c02241a38a9a)) (q (w 0x5bc03a828104fe 0xee09486050076 0x61c01483130e81 0x1d340838748808b) (w 0x1524022802902ee 0x230a083c321008b 0x1b4412c858d090a 0x21ec015808113c6))) (q (q (w 0x6dc7018cf901ee 0x41c70c883d0016 0x1140d180291066 0x344045402b8276) (w 0x1140d180291066 0x1d3414287488103 0x5de1898128820f 0x1140148143020e)) (q (w 0xae04081630056 0x342c0bb80a70e81 0x58c01580290a8a 0x8a2015c1430276) (w 0xd4c41984bd0152 0xa43a38045002e 0x19ba015c02b0346 0x18f40cb400b8016)))) (q (q (q (w 0xbbc0684045841e 0x29e0dd8d0a8103 0x154a068c1b91a15 0x7cc685417783c2) (w 0x68e0f088b2830f 0x342a0dcc65d1a15 0x325468541bb9736 0x70e0f082b2837b)) (q (w 0x1732030c0611a15 0x78414441c783c2 0xfe01f8d0a8397 0x342a0e9c2611a15) (w 0x78404e41d786ea 0x2960528d0a813b 0x342a074c0e91a15 0x20cc0544115822a))) (q (q (w 0x6960d287928153 0x76e3a881ef0e81 0x2040efc02b0009 0x1a341eb80688103) (w 0x78622a813900d3 0x2a40f1c5470101 0x7860f0877a8153 0xae20a3c149028d)) (q (w 0x9ac107804504ba 0x1daa022c0a903c6 0x20cc3b98a0d0856 0x1154033414983c6) (w 0x19e02284bd02fa 0x2a413588330292 0x2443b781e30ec2 0x2834158409183c6))))) (q (q (q (q (w 0x1dca048c26b0122 0x9ac4198d9b00ce 0x1d740f187610152 0x19e048876f0056) (w 0x78c3ba800b0ed9 0xc0454c87628017 0x2c01185c300c6 0x19c7208d9b0ee6)) (q (w 0x1d740f1826b0122 0x2e2005c76f0056 0x283425e406788ba 0x1160ef81e3008a) (w 0xac0f180950045 0x52622a817c8123 0x24443882c5110e 0x1de400580a904d6))) (q (q (w 0x9ac24a41e58056 0x79e01581e3012a 0x248c3bd813910d9 0x21c416283010efe) (w 0x1e0c0f281e70122 0x78c135802b0f0a 0x11407f40918016 0x81c09140ff83c6)) (q (w 0xb62091c7c50d46 0x26c670812904f2 0x114720802b026a 0x78e07f800b03c6) (w 0x78c01a82990655 0x3fc13585c300c6 0x116048800b008a 0x109c4ca80a31761)))) (q (q (q (w 0x1145d981730296 0x115401b84ab03c6 0xb14031806f0602 0x77c2e380ff0b86) (w 0x11600580a904d6 0x2962048c24103bd 0xc04022813f026a 0x18c0ef800b058a)) (q (w 0x28e13580910b86 0x2552054c02b1ba9 0x2c162830100ae 0x18c051804503be) (w 0x2e13580910b86 0x2e00585410101 0x940c0404583b6 0x28e17783028103))) (q (q (w 0x11540fa80770749 0x31a03bc5c700de 0x1a92063c605106e 0xac0c240ff933a) (w 0x5ce73788be8297 0xbbc01583030f01 0x26460d418583be 0x1f9426482f505ee)) (q (w 0x16e410081ad0e1a 0x2c0488ed71ca2 0x6140828a790a92 0x2adc5c580548133) (w 0x2261808088820b 0x4e404d8a9d0da9 0x1d740a58b4f0d1a 0x77c1778a790056))))))) (q (q (q (q (q (q (w 0xbbc04480988297 0x249c4f1408983be 0x12f40cb81d5004a 0x153404cc1190352) (w 0xac0a58784830b 0x77c2a48089030a 0x40c04d8b588297 0x115410e806f1af6)) (q (w 0x29e40ef85c70056 0x26c01e80228137 0x1524044818505de 0x52c085814b03be) (w 0x61453c82ef0016 0x15340ef85490112 0x194c3bd40898a86 0x1d8a04dc02b0112))) (q (q (w 0x1322081c08906a2 0x224015876305ba 0x2ce05981048217 0x1a6a0a5c1cb0525) (w 0x28c0e241858e62 0x1a6409c88a68147 0x1e0417789c7017a 0x2243dd876b0056)) (q (w 0x71402280a31046 0xbe409f86a4808b 0x31467080c3017a 0x2b2051c2ef0272) (w 0x674056c21d006e 0x141cf89c70d12 0xac3a387491cde 0x2f602280890016)))) (q (q (q (w 0x1a343c1806d0135 0x1b6044802b0ef6 0x1d9c345862d0ed9 0x1a4a04dc0890ec6) (w 0x3cc34d40c39652 0x26c0618b290d2e 0x48c1b083f500da 0x2b408a89e50616)) (q (w 0x22422a803700a2 0x165425e82e305de 0x2f2028c0bd008a 0x1440aa406d8146) (w 0x40204dc1df05de 0x28e3df87a7015a 0x28c092806d0149 0x1e143b787bf092e))) (q (q (w 0x22401581df0136 0x1fda036c0bd008a 0x1fbc08b80090cde 0x140288595097a) (w 0xac03687f10ed6 0x2ca41c54005808a 0x11642483808013 0xac3ae8b690219)) (q (w 0x2240df40518112 0x224054406d800a 0x932051c0050137 0x29604485b90332) (w 0x1b405140bd800a 0x57473b87ba80db 0x23405681250b7e 0x77c05e80050112))))) (q (q (q (q (w 0x22446b408d8122 0x208c02486988147 0xdc18580a30236 0xe6404881df017a) (w 0x140468b510056 0x16fc46840a38112 0x23405181251d2a 0x1b6048800500da)) (q (w 0x1de43d381510f1d 0xac03686fb0f36 0x2834002c0050112 0x1d0c0b9875480db) (w 0x252046c00b0056 0x1401580230a8e 0x151c0024095917e 0x23404a80270147))) (q (q (w 0x8c0518194812b 0xf0a046c08d012a 0x22c0a640958272 0x28e044800b0e82) (w 0x293a028c13900a1 0x2e7405ec0891c9e 0x4e402882010216 0xf2c46b405180da)) (q (w 0x16ec09281ab06d6 0x2624185808916a2 0x2b8c02881450256 0xac2dd812508aa) (w 0x77c04680050112 0x246a051c06d0146 0x8040a3801f0206 0x151c33380a90962)))) (q (q (q (w 0x115432385c502fa 0x1314044800b0852 0x171c0468621000a 0x7e051806d03be) (w 0x23673b807901fd 0x22435b8ea10d25 0x30e044815a8153 0x2a473b86bd01d5)) (q (w 0x3c2054c08916a2 0x42c05e800902c6 0x1c4028809b0402 0x28c2a3808902fa) (w 0x26036800503be 0x2245a880c70185 0x7c0928009026a 0x2a2004c06d00a2))) (q (q (w 0x804028800908d2 0x1b400f81250136 0x39ec036400983be 0x224004876f0f7e) (w 0x65c17d87b28013 0x49445f85bb16b2 0x77c2e382ef00de 0x1de43b087a7141a)) (q (w 0x14004835506a6 0x262a080058056 0x4f200fc9310009 0x3540a54051806e) (w 0x22400581b280db 0xadc036400b826a 0x333c4478091007a 0x7c234800b056e)))))) (q (q (q (q (q (w 0x142005c00503be 0x77c22a8091014a 0xf6044801f000a 0xae044802b0765) (w 0x39dc07281390241 0x1a4a036c079011a 0x1ee45af80150272 0xac0ad806d0e02)) (q (w 0x494005801f0112 0x380a004c009007a 0x2e49d81c101a6 0x1f200fc105032d) (w 0x4c00b800d0096 0x142a080090112 0x39fa004c2cd000b 0x140328311037a))) (q (q (w 0xf611c80048057 0x12025c3150009 0xb940024065814e 0x1be174800480db) (w 0x12038c2ed0009 0xbc4002407d85d6 0x2360b880048113 0x12048c1a10009)) (q (w 0xc44002409b81a2 0x2960bf80048147 0x12053c2df0009 0x1ec00240a9833e) (w 0x2f652b800480f7 0x12061c1f70009 0x258c00240c595ae 0x34663e8004818f)))) (q (q (q (w 0x12069c21f0009 0x333400240d5997e 0x3ae5e7800481cb 0x12078c1c30009) (w 0xa4400240f395b6 0x40648c800481ff 0x12081c1c70009 0x240704105857e)) (q (w 0x136026800481c3 0x12085c5670009 0xabc002410d821e 0x860108004821f) (w 0x1208ac18f0009 0x2c4002411b82a6 0xbe01780048163 0x12021c0430009))) (q (q (w 0x74c002403f807e 0x2ae05580048243 0x12091c1d70009 0x21400240038006) (w 0x27e04f8004810b 0x12084c0090211 0xb6c00241258cb2 0x1600380048257)) (q (w 0x2e92003c0090075 0x2608c820f014e 0xee15a82370219 0x3e20a3c0270045) (w 0x13940d3414b804e 0x72426d414d901e 0x5462ca8023101e 0xae06280910055))))) (q (q (q (q (w 0xb040e48043003d 0x600087b68087 0x52a0a9c595028d 0xc091414b8b2a) (w 0x24400440038122 0x10c19440099262 0x48e2ca81648087 0x287a0aac0a7044d)) (q (w 0x69c4078063045a 0xe40e48e37003a 0xc24264406580ca 0x1d0c04586d10eb6) (w 0x57646a80c882b7 0x10540314163814e 0x1d6c539874882cb 0x1d3404587530da2))) (q (q (w 0xbcc0a6802282e3 0xfc41e859500e2 0x4fc682403f80ca 0x196031839d0252) (w 0x542037c15d00dd 0xfe41e803f01ea 0xfbc0c2866f03f9 0x15c09486051b62)) (q (w 0x1c609d814302e2 0x33e412c851b02d5 0xfd42c68071036e 0x29c066801d0192) (w 0x24449081bd05e6 0x16544988a790236 0x55c5d840718372 0x64470180f712fe)))) (q (q (q (w 0x1ec04480c701be 0x1654015814100e2 0xfc09189310236 0x249402b80dc8057) (w 0x15e03280ad0252 0x36a038c5950321 0x4ec63c8c53008a 0x380c07b803713ca)) (q (w 0x48c53c814100e2 0x18a015c03f0056 0x1162248455019e 0x1c60e8808f06c1) (w 0xd84038841b13c5 0x6aa038c45503a2 0x27941b28203071a 0x1c622a80710222))) (q (q (w 0x6a402a807b008d 0x29e44988009032e 0x782004c1b90b2a 0xbcc09a8035060e) (w 0x278a01ac07d01e6 0xd404540479362 0xd84023815701e6 0x67401b800513ca)) (q (w 0x30c2ca80430012 0xc744988a790372 0x1b02004c03f0056 0x11c413e88c30532) (w 0x1940d78001045a 0xfd40f68c37019a 0x16341828045083a 0x18c08b81d51a0a))))))))) (q (q (q (q (q (q (q (w 0x115422f846901ee 0xe02000c0430892 0x1114424813518f2 0x4a401b80bb13ca) (w 0x2407a806500ae 0x29e42ca81b90002 0xfc015831d1262 0x259c18386b68003)) (q (w 0x1edc71787bc8013 0x554046402b8f76 0x1840994035807a 0xd40728921046e) (w 0x2442ca8001004e 0x52c00040358136 0x4140e68162807f 0x12f4000803f011a))) (q (q (w 0x3fa01ac0350b2a 0x1654013803501f2 0x1cc0bc40358002 0x24400189210256) (w 0x401d8595004e 0x8406880888007 0x10c03881788087 0xd401d800301fe)) (q (w 0x165453c8001004e 0xa5458f8040806b 0xd2020c029051a 0x61c03040359262) (w 0x12f4000803f0162 0xd4036809b0b2a 0x53c0ac80408087 0x99409081330376)))) (q (q (q (w 0xfc04680d3013e 0x10c01a8027097a 0x1ba013c5950002 0x9c01f808d039a) (w 0x10c2ca84bd0002 0x3422001c003004f 0x8418b81470b72 0x54c00040358076)) (q (w 0x8f453c8070807f 0x16540008035007e 0x2b40a24035804e 0x27c53c80b100ba) (w 0x165425e8029006a 0xe0018001004e 0x1c401ac23d0619 0x2340688a790042))) (q (q (w 0x4013803b0006 0xaf43bd40019262 0x2d8a001c78b0efe 0x9e031887501c2) (w 0x1f0a000ca0d0001 0x97a01dcd191a5e 0x4222836b14ce 0x1062a0831c807f)) (q (w 0x2ec3a1803f005d 0x1d3c3778605025a 0x1d4c3aa87490002 0xc74020854d00a6) (w 0x854031403f8336 0x1d4c01f8c0b0172 0xc74000819b00a6 0x18a01fc31d0a8e))))) (q (q (q (q (w 0x388c000404181c6 0x66c2a3831c8087 0x1d3458a81b0808b 0x402bcc0b008f) (w 0x2e4020405d808a 0xfc3ad85e900a6 0xfe022831d00ba 0x10615a817b0219)) (q (w 0x11603c829f1c45 0x13dc51040538402 0x17615a8afd021a 0x8416083031a11) (w 0x1c422a805d062e 0x1762a3803f038a 0xd602e85470069 0x28202ec0530369))) (q (q (w 0x40c0258cdd18fe 0x1b52025c02101a2 0x1a43c18139103a 0x104025878b08aa) (w 0x1df2030c0290002 0x12c01480610006 0x401f80350082 0xe000803f00a6)) (q (w 0x11cc349813912cd 0x1ee4380877b002a 0xa4020804b0006 0x5dc01f80350002) (w 0x622001c0350002 0xc01a82c90052 0x401f805d007e 0xe00180350592)))) (q (q (q (w 0x8409282b91c0d 0x29cc04a86e28097 0x10402588050fba 0x1fe43df80010052) (w 0xa5c08e80ae8083 0x2ec123802101aa 0xa43c280410c0a 0xfc00182ff01b2)) (q (w 0xe01a82c90002 0xa412d40358a82 0x1b34297856c8083 0xad42798ccf04da) (w 0x2ec06b803d01be 0x40228e2303f2 0x4201ec021010a 0x11543328ccf1cfa))) (q (q (w 0x21411e85b901e2 0xf402040118042 0x163401540218a7e 0xff43da886513a6) (w 0x84007845508ca 0xfc29f82c90022 0x3e01a80010006 0x4441f880150d31)) (q (w 0x16e4027870d0fca 0x14fc02080fb047a 0xfc01a800f0002 0xe01a81c50006) (w 0x762007c03f064a 0xa008c5b90052 0x1dc00140158a9a 0x82c0af81a28043)))))) (q (q (q (q (q (w 0x1fc460d8297021a 0x16e400080110042 0x8f4001803f02ea 0xc2a1800f002a) (w 0x8fc00a80f8801f 0xe007803f0006 0x8d40c980330d45 0x1d0c28f877a801f)) (q (w 0x3d408740118d62 0x471189250176 0x403c8003009a 0x1eea00ac003009a) (w 0x440004021800e 0x5a404585908057 0x1a019c0011c46 0x1d243dd8c9702d2))) (q (q (w 0x151c00080030066 0x302c3024035802a 0x304003403d8b86 0x142a08020807f) (w 0xcc3a48169175e 0xac00d80010006 0x11c28f80008043 0x21ba019c00100f2)) (q (w 0x840198c970292 0x388a00dc01b0006 0x4e4004402182d2 0x5a401088b70d26) (w 0x401a801102e2 0x368429a40098036 0x341401a802b0086 0x18c682803d0012)))) (q (q (q (w 0x2600a80010012 0xab44e983fd00a9 0x142008c0030232 0x1a00dc00308aa) (w 0x1d0c3c080c10b82 0x1524004402b8d62 0x1d0c01f87808067 0x200c08f82fc807b)) (q (w 0x1e2201fc7550d86 0x1ac43a1878100b2 0x106031889f1836 0x2021c54d0011) (w 0x241e2804d0056 0x264004402b8006 0x11600180330086 0x20f4000803d0d61))) (q (q (w 0xc00483c5009a 0x13444f80011836 0x1140018009078a 0x150c00180050086) (w 0x2cc0cb403d8012 0x10c01984bd041e 0xfa022c03d0006 0x402180450082)) (q (w 0xf14026803d00c6 0x2201ec0030012 0xaa01ec03d0a86 0x1c35f402b8086) (w 0x16c0018001175e 0x1b0c14c809c807f 0x3414701803f0eaa 0x2ebc000403f8002))))) (q (q (q (q (w 0x4100815a8083 0x13405a8e6b0082 0xcc0018009078a 0x134015803f000a) (w 0xf40018009078a 0x2600485430086 0x314c63c81370895 0x3ac0ab81830176)) (q (w 0x14ac2878131018a 0x401b80bd0202 0x240148003005e 0xc01b81dc8057) (w 0x2ac0ab80e68067 0x41a01ec02f0052 0x140a185d30106 0x72405185410066))) (q (q (w 0xc0048029005e 0xf429789368067 0x2f4019810102ee 0xbc015813b006e) (w 0xae00480030002 0xce00481270001 0xa401980210d6d 0xa40b880090002)) (q (w 0x8600480350056 0x82015c0870fed 0x2f7c0c040338a9a 0x88c0cb83bd004a) (w 0x4542a180a303ba 0x240178549097a 0x15240c640258006 0x8c017c0090042)))) (q (q (q (w 0x94014883d006b 0x9601080090066 0x3041168a290055 0x4310801d00fe) (w 0x842a480250066 0x163c3ec401d8046 0x7473585c10dbe 0xcc00480290276)) (q (w 0x2ec45bc874c803b 0x1b44001811508aa 0x380c00480290116 0x12f400e875b006a) (w 0x8400480290a92 0x200ec0250066 0xe2003c003000e 0x240148033003a))) (q (q (w 0x14b41114009805e 0xc412482e70216 0x200ec0090006 0x366c01d4021825e) (w 0x7404940258402 0x4fc72c401d8006 0x17c6ff820119da 0x40048469003a)) (q (w 0x746bf853f0a8e 0x8a015c00908d2 0xac2a3802f936a 0x8c1388c968063) (w 0x400180050402 0x14fc2a385490067 0x4d409f80ee806b 0x18c01380cb000e))))))) (q (q (q (q (q (w 0x742a38001006a 0xc4015800908d2 0x12409f8688800f 0x1d3404586d101fa) (w 0x1e0048001000e 0x7600080250041 0x1dec09f853f08f1 0x151c3c0816f0012)) (q (w 0x862a480010e86 0xdc09e80250009 0xc2a3800108ae 0x14fc00e40058012) (w 0x1c2a3800500c6 0x152400080570042 0x9c0114005802a 0x117404080ec800f))) (q (q (w 0x83c0cb80a5003e 0x181200ec0090006 0x11a40be401f84e6 0x22010c0090006) (w 0x36240314025826a 0x4fc01281c9101e 0x9e00280090002 0x1dfa015c8eb00c5)) (q (w 0x434686d51a22 0x960128009027e 0x2d440118399003d 0x422b80b90a82) (w 0x94004813f004e 0xc441d85348063 0x8240128021004e 0x2409f8001004a)))) (q (q (q (w 0xe4008801c8043 0x9c0028021097a 0x7609f80088023 0x19c03580b70ef5) (w 0x1e1400e802b0d1a 0x43c1877f0a82 0x41a010c009000a 0x8c0058399003e)) (q (w 0x19c5a8803713ca 0x9c00280030002 0x1c010801d0012 0x1252003c011004e) (w 0x8a005c007004e 0x4d46e94021804e 0x38cc724886f14e6 0x115c05c80211042))) (q (q (w 0x1c00880050012 0x2c01385348043 0x1e00380211076 0x2e0038027005d) (w 0x25a00dc01b0065 0xcc434186cb00d6 0x59c0b684c10612 0x11fc14b8d570b1a)) (q (w 0x4d46bd800f1316 0x3e00484690002 0x9c007801b02e1 0x73c005801d0022) (w 0x1400384bd0006 0x7fc00f815a800b 0x422007c18b00d6 0x260c03a81130196))))) (q (q (q (q (w 0x14031816500d6 0xc00e800b001e 0xe400080070022 0x600a8027000e) (w 0x600081410011 0x34000400386aa 0x1e1a98000800b 0x2004c34f0001)) (q (w 0x5c000400b8026 0x3e37d8000801b 0x2008c79b0001 0x5842234013805a) (w 0x1c0008005001a 0x4c13581a50012 0x4409640138002 0x1d1c0148779001e))) (q (q (w 0x19d405f8013001f 0x2c0068001000a 0x2a43a34011941a 0xc00385b90b82) (w 0x50c3bc40038002 0x197c47d80190402 0x2fc00780050002 0x4008879f0cea)) (q (w 0x1600680050016 0xc01180e90001 0x400280110f3e 0x181405d8446800b) (w 0x400480070f26 0x264988004800f 0x1e00080bf000d 0xe8469285410f3d)))) (q (w 0x1e8c05f80070f2e 0x43c780050a7e 0x156c2a480058012 0x1e7c00180230002) (w 0x280010a9a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h31 h79 h80 h95 h109 h112 h114 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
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
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577352 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4162,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1191,Z2088,(R Z3199 u190 190)⟩,⟨Z333,(R (R Z1367 u31 31) u155 155),Z2336,Z3895⟩,⟨(R u15 Z631 15),Z1512,Z2710,Z3993⟩,⟨Z963,Z1795,Z2958,Z4073⟩⟩,⟨⟨(R u65 Z116 65),Z1227,(R u98 Z2158 98),(R u63 Z3237 63)⟩,⟨(R u1 Z424 1),Z1411,(R u63 (R u15 Z2402 15) 63),Z3916⟩,⟨Z722,Z1541,Z2768,Z4016⟩,⟨(R u82 Z1011 82),Z1866,Z3003,Z4093⟩⟩,⟨⟨(R u1 Z213 1),Z1273,(R (R Z2219 u111 111) u123 123),Z3328⟩,⟨(R u15 Z518 15),Z1438,(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨(R u112 (R u80 Z822 80) 112),(R u80 Z1649 80),(R u127 (R u119 Z2837 119) 127),Z4034⟩,⟨Z1071,(R u98 Z1950 98),(R u63 Z3036 63),Z4111⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1323 82),(R u112 Z2262 112),Z3703⟩,⟨(R Z563 u79 79),Z1479,(R Z2644 u123 123),Z3956⟩,⟨(R u82 Z910 82),(R u98 Z1732 98),(R u119 Z2888 119),Z4052⟩,⟨Z1129,(R u112 Z2045 112),(R (R Z3120 u123 123) u128 128),(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,Z2106,Z3220⟩,⟨(R Z350 u79 79),Z1381,(R u112 Z2368 112),Z3901⟩,⟨Z652,Z1516,(R (R Z2726 u55 55) u181 181),(R Z3997 u109 109)⟩,⟨Z970,(R u98 Z1826 98),(R Z2962 u123 123),Z4077⟩⟩,⟨⟨(R u65 Z128 65),Z1232,Z2170,(R u63 Z3265 63)⟩,⟨(R u65 Z443 65),Z1423,(R u112 (R u80 Z2479 80) 112),Z3921⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u143 143),Z1547,Z2783,Z4020⟩,⟨Z1025,(R Z1900 u109 109),(R Z3013 u114 114),Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1282,Z2223,Z3493⟩,⟨(R u15 Z529 15),Z1444,(R (R Z2615 u55 55) u179 179),Z3939⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2846 119) 127),Z4038⟩,⟨Z1076,(R (R Z1982 u55 55) u167 167),Z3075,Z4116⟩⟩,⟨⟨Z307,Z1337,(R u112 Z2268 112),Z3767⟩,⟨Z585,(R (R Z1495 u95 95) u125 125),Z2673,Z3960⟩,⟨Z924,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u119 Z2895 119),Z4057⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2053,(R u63 Z3125 63),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1215,(R Z2116 u109 109),(R (R Z3224 u125 125) u128 128)⟩,⟨(R (R Z378 u16 16) u136 136),(R Z1391 u123 123),Z2374,Z3905⟩,⟨Z671,Z1530,Z2733,Z4007⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),Z2969,Z4081⟩⟩,⟨⟨Z172,Z1247,(R Z2193 u171 171),(R u63 Z3271 63)⟩,⟨(R u65 Z450 65),Z1427,Z2512,Z3925⟩,⟨(R u80 Z814 80),Z1617,Z2794,(R Z4024 u109 109)⟩,⟨Z1052,(R u98 Z1932 98),(R u63 Z3019 63),Z4101⟩⟩,⟨⟨(R u65 Z237 65),Z1287,Z2253,Z3500⟩,⟨Z546,Z1456,(R u119 Z2621 119),Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2852 119) 127),Z4044⟩,⟨(R u82 Z1103 82),(R u119 Z1990 119),(R Z3095 u188 188),Z4121⟩⟩,⟨⟨(R u15 Z314 15),Z1350,Z2283,Z3814⟩,⟨(R u80 Z604 80),(R (R Z1499 u95 95) u125 125),Z2690,Z3984⟩,⟨Z936,Z1777,Z2919,Z4062⟩,⟨(R u119 Z1162 119),(R u112 Z2057 112),(R u63 Z3135 63),Z4154⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1223,(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨(R u1 Z417 1),Z1400,(R u63 Z2396 63),Z3912⟩,⟨(R u80 Z701 80),Z1535,Z2753,Z4011⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),Z2994,Z4087⟩⟩,⟨⟨Z194,Z1262,Z2200,Z3323⟩,⟨(R Z510 u66 66),Z1432,(R Z2538 u114 114),Z3929⟩,⟨(R u112 (R u80 Z818 80) 112),(R (R (R Z1630 u16 16) u31 31) u160 160),(R Z2802 u114 114),Z4030⟩,⟨Z1063,(R u98 Z1942 98),(R u63 Z3029 63),Z4106⟩⟩,⟨⟨Z249,(R u18 Z1299 18),Z2257,Z3560⟩,⟨Z558,(R (R Z1470 u31 31) u157 157),(R u119 Z2627 119),Z3949⟩,⟨(R u82 Z901 82),(R u34 Z1715 34),Z2872,Z4048⟩,⟨(R u82 Z1115 82),(R u112 Z2039 112),Z3113,(R Z4127 u109 109)⟩⟩,⟨⟨(R u15 Z320 15),Z1357,(R Z2299 u173 173),Z3854⟩,⟨(R u15 Z620 15),Z1503,(R Z2696 u114 114),Z3989⟩,⟨Z951,Z1790,(R Z2938 u185 185),Z4066⟩,⟨Z1182,Z2070,(R u63 Z3139 63),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4163,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1192,Z2089,(R Z3200 u190 190)⟩,⟨Z342,Z1369,Z2338,Z3896⟩,⟨(R u15 Z633 15),Z1513,(R (R Z2721 u55 55) u181 181),Z3994⟩,⟨Z964,Z1796,(R (R Z2959 u123 123) u125 125),Z4074⟩⟩,⟨⟨(R u65 Z118 65),Z1228,(R u98 Z2160 98),(R u63 Z3239 63)⟩,⟨(R u65 Z434 65),Z1412,(R u112 Z2472 112),Z3917⟩,⟨(R u15 Z737 15),Z1542,Z2779,Z4017⟩,⟨(R u82 Z1012 82),Z1867,Z3004,Z4094⟩⟩,⟨⟨(R u65 Z221 65),Z1274,(R Z2220 u123 123),Z3427⟩,⟨(R u15 Z519 15),Z1439,(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨(R u112 (R u80 Z823 80) 112),(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2840 119) 127),Z4035⟩,⟨Z1072,Z1955,(R u63 Z3037 63),Z4112⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1325 82),Z2265,Z3706⟩,⟨Z565,Z1481,Z2647,Z3957⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1735 98),(R u119 Z2889 119),Z4053⟩,⟨Z1135,(R u112 Z2046 112),(R Z3121 u123 123),(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1210,(R Z2111 u109 109),Z3221⟩,⟨(R Z351 u79 79),(R Z1388 u95 95),(R u112 Z2369 112),Z3902⟩,⟨(R (R Z666 u79 79) u109 109),Z1527,(R u119 Z2727 119),(R Z3998 u109 109)⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4078⟩⟩,⟨⟨(R u65 Z129 65),Z1233,Z2186,(R u63 Z3266 63)⟩,⟨(R u65 Z446 65),Z1424,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3922⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u143 143),Z1551,Z2787,Z4021⟩,⟨Z1037,(R Z1903 u109 109),(R Z3015 u114 114),Z4098⟩⟩,⟨⟨(R u65 Z231 65),Z1283,Z2233,Z3495⟩,⟨(R u15 Z531 15),Z1446,(R (R Z2616 u55 55) u179 179),Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2847 119) 127),Z4039⟩,⟨(R u18 Z1081 18),(R (R Z1983 u55 55) u167 167),(R Z3092 u188 188),Z4118⟩⟩,⟨⟨(R u15 Z308 15),Z1341,Z2269,Z3771⟩,⟨(R u80 Z597 80),(R (R Z1496 u95 95) u125 125),Z2678,Z3981⟩,⟨Z926,Z1746,Z2897,Z4059⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u112 Z2054 112),(R u63 Z3126 63),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1216,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u80 Z388 80),(R (R Z1392 u95 95) u123 123),Z2375,Z3906⟩,⟨Z679,Z1532,(R u119 Z2738 119),Z4008⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2977,Z4082⟩⟩,⟨⟨(R Z189 u66 66),Z1248,(R Z2195 u171 171),(R u63 Z3273 63)⟩,⟨(R u65 Z452 65),Z1428,Z2513,Z3926⟩,⟨(R u80 Z815 80),(R (R (R Z1627 u16 16) u31 31) u160 160),Z2795,Z4026⟩,⟨Z1057,(R u98 Z1936 98),(R u63 Z3023 63),Z4102⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),(R u112 Z2254 112),Z3506⟩,⟨Z547,Z1457,Z2623,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1694 65) 98),(R u119 Z2855 119),Z4045⟩,⟨(R u82 Z1107 82),(R Z2006 u111 111),(R Z3096 u188 188),Z4122⟩⟩,⟨⟨(R u15 Z315 15),Z1351,Z2295,Z3817⟩,⟨Z615,Z1500,Z2691,Z3985⟩,⟨Z940,Z1780,(R Z2933 u185 185),Z4063⟩,⟨(R u119 Z1168 119),Z2060,(R u63 Z3136 63),Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R u98 Z2151 98),(R u63 Z3232 63)⟩,⟨(R u1 Z420 1),Z1401,(R u63 (R u15 Z2398 15) 63),Z3913⟩,⟨Z707,Z1536,Z2755,Z4012⟩,⟨(R u82 Z1007 82),Z1850,Z2995,Z4089⟩⟩,⟨⟨(R u1 Z205 1),Z1264,Z2205,Z3324⟩,⟨Z512,Z1433,(R Z2539 u114 114),(R Z3930 u109 109)⟩,⟨(R u112 (R u80 Z819 80) 112),(R (R (R Z1631 u16 16) u31 31) u160 160),(R Z2804 u114 114),Z4031⟩,⟨Z1064,(R u98 Z1943 98),(R u63 Z3030 63),Z4108⟩⟩,⟨⟨Z261,(R u82 Z1316 82),Z2258,Z3613⟩,⟨(R Z559 u79 79),(R (R Z1471 u31 31) u157 157),Z2630,Z3950⟩,⟨(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),Z2874,Z4049⟩,⟨(R u82 Z1120 82),Z2041,Z3117,(R Z4128 u109 109)⟩⟩,⟨⟨Z329,(R (R Z1363 u31 31) u155 155),(R Z2300 u173 173),Z3857⟩,⟨(R u15 Z621 15),Z1504,(R Z2697 u114 114),Z3990⟩,⟨Z952,Z1792,Z2946,Z4067⟩,⟨Z1184,Z2076,(R u63 Z3140 63),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4164,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,Z2093,(R Z3201 u190 190)⟩,⟨(R Z347 u79 79),Z1370,Z2339,Z3899⟩,⟨(R u15 Z634 15),Z1514,(R (R Z2722 u55 55) u181 181),Z3995⟩,⟨Z966,Z1799,(R (R Z2960 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R u65 Z125 65),Z1230,(R u98 Z2161 98),(R u63 Z3242 63)⟩,⟨(R u65 Z437 65),Z1413,(R u112 (R u80 Z2474 80) 112),Z3918⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),Z1545,Z2781,Z4018⟩,⟨Z1021,Z1882,Z3007,Z4095⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨Z522,Z1440,Z2594,Z3937⟩,⟨(R u80 (R Z824 u79 79) 80),Z1659,(R u127 (R u119 Z2841 119) 127),Z4036⟩,⟨Z1074,Z1958,Z3042,Z4113⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1329 82),(R u112 Z2266 112),Z3756⟩,⟨Z573,Z1490,Z2652,Z3958⟩,⟨Z917,(R u98 Z1736 98),(R u119 Z2891 119),Z4054⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u112 Z2051 112),(R (R Z3122 u123 123) u128 128),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1212,(R Z2112 u109 109),Z3222⟩,⟨Z353,(R (R Z1389 u95 95) u123 123),(R u112 Z2370 112),Z3903⟩,⟨(R (R Z667 u79 79) u109 109),Z1528,(R u119 Z2729 119),Z4005⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),Z2965,Z4079⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2190,(R u63 Z3268 63)⟩,⟨(R u65 Z447 65),Z1425,Z2488,Z3923⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u143 143),Z1552,Z2788,Z4022⟩,⟨Z1038,(R u34 Z1911 34),(R Z3016 u114 114),Z4099⟩⟩,⟨⟨(R u65 Z232 65),Z1285,(R u112 Z2250 112),Z3496⟩,⟨Z536,Z1447,(R (R Z2619 u55 55) u179 179),Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2849 119) 127),(R Z4040 u109 109)⟩,⟨(R u18 Z1083 18),(R (R Z1984 u55 55) u167 167),(R Z3093 u188 188),Z4119⟩⟩,⟨⟨(R u15 Z309 15),Z1343,Z2273,Z3795⟩,⟨(R u80 Z598 80),(R (R Z1497 u95 95) u125 125),Z2681,Z3982⟩,⟨Z934,Z1763,(R Z2911 u128 128),Z4060⟩,⟨Z1156,(R u112 Z2055 112),(R u63 Z3127 63),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1217,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),(R Z2380 u109 109),Z3907⟩,⟨Z680,Z1533,(R u119 Z2739 119),Z4009⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),Z2978,(R Z4083 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),Z1259,(R Z2196 u171 171),Z3317⟩,⟨(R Z507 u66 66),Z1429,Z2525,Z3927⟩,⟨(R u112 (R u80 Z816 80) 112),(R (R Z1628 u31 31) u160 160),Z2799,Z4028⟩,⟨Z1058,(R u98 Z1937 98),(R u63 Z3024 63),Z4103⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R u112 Z2255 112),Z3553⟩,⟨Z548,(R (R Z1468 u31 31) u157 157),Z2624,Z3946⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1695 65) 98),Z2859,Z4046⟩,⟨(R u82 Z1109 82),Z2011,Z3111,Z4123⟩⟩,⟨⟨(R u15 Z317 15),Z1355,Z2296,Z3823⟩,⟨Z618,Z1501,Z2692,Z3986⟩,⟨Z941,Z1781,(R Z2934 u185 185),Z4064⟩,⟨(R u119 Z1171 119),Z2064,(R u63 Z3137 63),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1225,(R u98 Z2154 98),(R u63 Z3233 63)⟩,⟨(R u1 Z421 1),Z1404,(R u63 Z2399 63),Z3914⟩,⟨(R u80 Z711 80),Z1539,Z2762,Z4013⟩,⟨(R u82 Z1009 82),Z1852,Z2997,Z4091⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2211,Z3325⟩,⟨(R u15 Z513 15),Z1436,(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨(R u80 Z820 80),(R u80 Z1644 80),(R Z2805 u114 114),Z4032⟩,⟨Z1069,(R u98 Z1948 98),(R u63 Z3031 63),Z4109⟩⟩,⟨⟨Z281,(R u82 Z1319 82),Z2259,Z3632⟩,⟨(R Z560 u79 79),(R (R Z1473 u31 31) u157 157),(R u119 Z2632 119),(R Z3951 u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1730 98),Z2875,Z4050⟩,⟨(R u82 Z1121 82),(R u112 Z2042 112),(R (R Z3118 u123 123) u128 128),(R Z4129 u109 109)⟩⟩,⟨⟨Z330,(R (R Z1364 u31 31) u155 155),(R Z2302 u173 173),Z3866⟩,⟨(R u15 Z622 15),Z1507,(R Z2699 u114 114),Z3991⟩,⟨Z960,Z1793,Z2947,Z4068⟩,⟨Z1187,Z2077,Z3177,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1200,Z2094,(R Z3202 u190 190)⟩,⟨(R Z348 u79 79),Z1375,(R u112 Z2367 112),Z3900⟩,⟨Z650,Z1515,(R (R Z2724 u55 55) u181 181),Z3996⟩,⟨Z969,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4076⟩⟩,⟨⟨(R u65 Z126 65),Z1231,Z2166,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191)⟩,⟨(R u65 Z440 65),Z1421,(R u112 (R u80 Z2476 80) 112),Z3920⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1546,Z2782,Z4019⟩,⟨Z1023,Z1888,Z3010,Z4096⟩⟩,⟨⟨(R u65 Z226 65),Z1280,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨(R u15 Z524 15),Z1441,Z2614,Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2843 119) 127),Z4037⟩,⟨Z1075,(R (R Z1979 u55 55) u167 167),Z3071,(R Z4114 u109 109)⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R u112 Z2267 112),Z3765⟩,⟨Z574,(R Z1494 u95 95),Z2656,Z3959⟩,⟨Z922,(R u98 Z1739 98),(R u119 Z2892 119),(R Z4055 u109 109)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u112 Z2052 112),(R Z3123 u128 128),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,(R Z2115 u109 109),Z3223⟩,⟨(R (R Z377 u16 16) u136 136),(R (R Z1390 u95 95) u123 123),(R u112 Z2371 112),Z3904⟩,⟨(R (R Z668 u79 79) u109 109),Z1529,(R u119 Z2730 119),Z4006⟩,⟨(R u18 Z974 18),(R u98 Z1829 98),Z2966,Z4080⟩⟩,⟨⟨Z139,Z1236,(R Z2191 u171 171),(R u63 Z3269 63)⟩,⟨(R u65 Z449 65),Z1426,Z2499,Z3924⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),Z1606,Z2793,Z4023⟩,⟨Z1051,(R u34 Z1917 34),(R Z3017 u114 114),Z4100⟩⟩,⟨⟨(R u65 Z233 65),Z1286,Z2252,Z3498⟩,⟨Z542,Z1455,(R (R Z2620 u55 55) u179 179),Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2850 119) 127),Z4042⟩,⟨(R u18 Z1087 18),(R u119 Z1987 119),(R Z3094 u188 188),Z4120⟩⟩,⟨⟨Z310,Z1344,Z2281,Z3813⟩,⟨Z600,(R Z1498 u125 125),Z2682,Z3983⟩,⟨Z935,Z1765,Z2912,Z4061⟩,⟨(R u119 Z1159 119),Z2056,(R u63 Z3128 63),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z406,Z1394,(R u63 Z2394 63),(R Z3908 u109 109)⟩,⟨(R u80 Z700 80),Z1534,(R Z2751 u125 125),Z4010⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),Z2992,(R Z4084 u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1260,Z2198,Z3318⟩,⟨(R Z509 u66 66),Z1430,(R Z2537 u114 114),Z3928⟩,⟨(R u80 Z817 80),(R (R (R Z1629 u16 16) u31 31) u160 160),(R Z2800 u114 114),Z4029⟩,⟨Z1059,(R u98 Z1938 98),(R u63 Z3025 63),(R Z4104 u109 109)⟩⟩,⟨⟨Z244,(R u18 Z1297 18),(R u112 Z2256 112),Z3559⟩,⟨Z554,(R (R Z1469 u31 31) u157 157),(R u119 Z2626 119),Z3948⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1714 34),Z2871,Z4047⟩,⟨(R u82 Z1113 82),Z2021,Z3112,(R Z4125 u109 109)⟩⟩,⟨⟨(R u15 Z318 15),Z1356,(R Z2297 u173 173),Z3852⟩,⟨(R u15 Z619 15),Z1502,Z2693,Z3988⟩,⟨Z948,Z1789,(R Z2935 u185 185),Z4065⟩,⟨(R Z1176 u95 95),Z2065,(R u63 Z3138 63),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1226,(R u98 Z2157 98),(R u63 Z3235 63)⟩,⟨(R u1 Z423 1),Z1406,(R u63 (R u15 Z2401 15) 63),Z3915⟩,⟨(R u80 Z713 80),Z1540,Z2767,Z4014⟩,⟨(R u82 Z1010 82),Z1854,Z2998,Z4092⟩⟩,⟨⟨(R u1 Z212 1),Z1268,(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨(R u15 Z517 15),Z1437,(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨(R u112 (R u80 Z821 80) 112),(R u80 Z1646 80),(R u127 (R u119 Z2834 119) 127),Z4033⟩,⟨Z1070,(R u98 Z1949 98),(R u63 Z3035 63),Z4110⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1322 82),(R u112 Z2261 112),Z3641⟩,⟨(R Z561 u79 79),Z1478,(R u119 Z2633 119),Z3955⟩,⟨(R u82 Z907 82),(R u98 Z1731 98),(R u119 Z2886 119),Z4051⟩,⟨Z1126,Z2044,(R (R Z3119 u123 123) u128 128),(R Z4130 u109 109)⟩⟩,⟨⟨Z332,(R (R Z1366 u31 31) u155 155),Z2329,Z3868⟩,⟨Z628,Z1510,Z2700,Z3992⟩,⟨Z961,Z1794,Z2948,(R Z4069 u109 109)⟩,⟨Z1190,Z2083,(R Z3198 u190 190),Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
