import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2577348 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 114912858316945) (lf 1007711)) (node (lf 43433863536647) (lf 8929061900174174208146) (lf 136903762043033) (lf 100065222246416)) (node (lf 101715094462613) (lf 12550824107) (lf 531481937547378726) (lf 14362001443)) (node (lf 53328528744465) (lf 1646665) (lf 2007157) (lf 133053390143546))) (node (node (node (lf 10134560903) (lf 16108003440) (lf 10134560903) (lf 10134560903)) (lf 25841342136334) (lf 118211795902611) (lf 3285391)) (node (lf 7674638256168252850312) (lf 531455546046693398) (lf 53332555817037) (lf 85772107743256)) (node (lf 6107144219) (lf 16980123821) (lf 549498535348551754) (lf 16644333688)) (node (lf 1859747) (lf 58829979639883) (lf 8121147507) (lf 138551351017536))) (node (node (node (lf 900812294115631238) (lf 133057014022256) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751783081) (lf 48934106587159) (lf 3162419)) (node (lf 7748434236364146507923) (lf 66524816023605) (lf 6510338139) (lf 133051108442136)) (node (lf 10537361557) (lf 581699) (lf 139104396091597) (lf 131953073193006)) (node (lf 56628003266567) (lf 7315628109) (lf 4722911483303528431672) (lf 16241942642))) (node (node (lf 13624500363) (lf 63225878454323) (lf 1777753) (lf 3342675)) (node (lf 84023517546404981246148614) (lf 106115288604825) (lf 4722803383716452892704) (lf 128653330300956)) (node (lf 1318945) (lf 1745101) (lf 16175145169) (lf 131953610063926)) (node (lf 15637815465) (lf 423381800648753166) (lf 8255332411) (lf 14362034262)))) (node (node (node (node (lf 1597575) (lf 1876064) (lf 1597575) (lf 1597575)) (lf 8633913990596238000266) (lf 132505178579089) (lf 8658067553)) (node (lf 96216999387271) (lf 12416622771) (lf 1117012018828214424) (lf 13087408144)) (node (lf 119307280507017) (lf 12953542837) (lf 1908841) (lf 786467)) (node (lf 106113677893785) (lf 14027399367) (lf 68727597867061) (lf 13087801408))) (node (node (node (lf 11208351879) (lf 16644874360) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 5973385299) (lf 3211543)) (node (lf 3422740499) (lf 101717107957911) (lf 68725718605853) (lf 102264782405656)) (node (lf 3959644171) (lf 864793395117523100) (lf 15906726059) (lf 102266258800686)) (node (lf 1417379) (lf 99740291233316286277107722) (lf 7986896999) (lf 737347))) (node (node (node (lf 5033287691) (lf 138554706460786) (lf 5033287691) (lf 5033287691)) (lf 106114751766673) (lf 4353854988144777773126) (lf 3350935)) (node (lf 117108525703317) (lf 106115288719541) (lf 6376087639) (lf 95667980976156)) (node (lf 14832378013) (lf 1630403) (lf 8855504637150434525356) (lf 102266795671606)) (node (lf 100616656707719) (lf 14832771277) (lf 136905641107641) (lf 16913031292))) (node (node (lf 112709673787531) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3162467)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 1053967672365564066) (lf 138548935098396)) (node (lf 6509830173) (lf 1630279) (lf 67627817787443) (lf 105565599039546)) (node (lf 8560118009301034123400) (lf 936862535504150670) (lf 2072701) (lf 14362132566)))) (node (node (node (node (lf 1335443) (lf 16241279072) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 1080978823360086160) (lf 8658034753)) (node (lf 927837190414786698) (lf 1515701) (lf 67626206978123) (lf 9664462864)) (node (lf 6789122479188201341064) (lf 12550840477) (lf 136905372803273) (lf 1335398)) (node (lf 105563922071704) (lf 14564335817) (lf 136905641320661) (lf 12885688384))) (node (node (node (lf 13356032135) (lf 16107044966) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 14832804051) (lf 3260709)) (node (lf 10134659219) (lf 101167352037526) (lf 68725987057693) (lf 117657945423896)) (node (lf 102814874558603) (lf 1581121) (lf 68727060930667) (lf 113261375242286)) (node (lf 1876137) (lf 1053954476615417994) (lf 7986798647) (lf 1876163))) (node (node (lf 10403029131) (lf 132504104607913) (lf 119311441748167) (lf 3293509)) (node (lf 1677910023) (lf 106115288719513) (lf 778327) (lf 10469531676)) (node (lf 8117288054694580748428) (lf 630857) (lf 1974447) (lf 113261912113206)) (node (lf 1384489) (lf 14832738445) (lf 136905573990584) (lf 13825253454))) (node (node (lf 1171471) (lf 102816485367955) (lf 66526963769417) (lf 3309941)) (node (lf 819738705199775878) (lf 32439015923739) (lf 893029) (lf 12215148598)) (node (lf 4362346513) (lf 56630151012359) (lf 4501537041969656250418) (lf 117660227125306)) (node (lf 58827026554891) (lf 62127843434569) (lf 576529479968325724) (lf 136353804124246)))) (node (node (node (node (lf 1543626759) (lf 1876070) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 50033618214931) (lf 3162371)) (node (lf 6493974569610265067656) (lf 2007221) (lf 4501428942933745811482) (lf 131951059927056)) (node (lf 7969822190145161576584) (lf 16980074653) (lf 1080992018976014504) (lf 16107462768)) (node (lf 811043) (lf 15638012041) (lf 139104933028053) (lf 128655746220096))) (node (node (node (lf 92919001391241) (lf 131957099724906) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 16443482325) (lf 3326247)) (node (lf 14161207443) (lf 35737953558553) (lf 138553297895628) (lf 15369175064)) (node (lf 102265051635850) (lf 576496490189815840) (lf 139104396091627) (lf 11677769774)) (node (lf 1026919682631073954) (lf 6241755211) (lf 66528440164409) (lf 15705071722))) (node (node (lf 11476787339) (lf 8855301943827497320616) (lf 118761685926086) (lf 3244363)) (node (lf 3691175955) (lf 136901614297241) (lf 4722803383716721393744) (lf 10469720092)) (node (lf 51679194202134) (lf 1745091) (lf 131957100495022) (lf 12214640694)) (node (lf 11342766217) (lf 44535523139599) (lf 8389615707) (lf 131955220676686))) (node (node (lf 3154239499) (lf 133602945163411) (lf 136903762043093) (lf 83572547584016)) (node (lf 31337759301641) (lf 67074169126954) (lf 1941733) (lf 12886237248)) (node (lf 53328528777241) (lf 118211393151111) (lf 134156727894226) (lf 15369453626)) (node (lf 102815948431499) (lf 62128917192781) (lf 139104597410012) (lf 1876058))))) (node (node (node (node (node (lf 1138823) (lf 16643981402) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 132505178595529) (lf 70376932425822)) (node (lf 5301985295) (lf 3825639475) (lf 136903762026649) (lf 102264245534736)) (node (lf 119307280507029) (lf 12550824091) (lf 468430992672604198) (lf 14362632278)) (node (lf 53330676293657) (lf 5973286983) (lf 68727597867123) (lf 136351925076026))) (node (node (node (lf 11208302727) (lf 16241279077) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 133605092909203) (lf 3293443)) (node (lf 7674638256168252833928) (lf 531455546046595094) (lf 68725987057755) (lf 10939990040)) (node (lf 50031738724379) (lf 16980123805) (lf 549498535348551722) (lf 16912449571)) (node (lf 827437) (lf 50033081278475) (lf 8121147495) (lf 13826023502))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 48934106488855) (lf 3277107)) (node (lf 86321931657363) (lf 66524816023593) (lf 6510338135) (lf 136349643374616)) (node (lf 10537361549) (lf 614467) (lf 139104396091565) (lf 133052584837166)) (node (lf 88858040197222780681601030) (lf 14027432139) (lf 4722911483302723125304) (lf 16643981379))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 53332287348821) (lf 3211609)) (node (lf 100615582834835) (lf 136902151184553) (lf 1859683) (lf 131951865233436)) (node (lf 2214830105) (lf 1876173) (lf 16175145137) (lf 133053121708086)) (node (lf 12416524425) (lf 14027448519) (lf 8255266907) (lf 14362083414)))) (node (node (node (node (lf 1204363) (lf 835680) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 132505178546321) (lf 8658067521)) (node (lf 113809185431687) (lf 1482931) (lf 51133398278219) (lf 113259361976336)) (node (lf 119309428007063) (lf 12953542829) (lf 66528037642343) (lf 1335392)) (node (lf 106113677893777) (lf 14564270279) (lf 112434676543674628493180980) (lf 113262583201856))) (node (node (node (lf 13355835527) (lf 16912449637) (lf 13355835527) (lf 13355835527)) (lf 35737416622125) (lf 6241820755) (lf 3178789)) (node (lf 5570224147) (lf 100617327796375) (lf 68725987057749) (lf 105563317338136)) (node (lf 6107127819) (lf 1135012671697354924) (lf 15772442795) (lf 105564793733166)) (node (lf 1482915) (lf 113813212455051) (lf 7986896983) (lf 1597530))) (node (node (node (lf 2885902347) (lf 138555109113976) (lf 2885902347) (lf 2885902347)) (lf 132504104607917) (lf 4353854988144777773078) (lf 3178821)) (node (lf 954862087519248530) (lf 101717107974297) (lf 6376087631) (lf 100066027552796)) (node (lf 10537312397) (lf 1663171) (lf 9298226494919463764140) (lf 105565330604086)) (node (lf 100617059360903) (lf 15906513101) (lf 136904835801273) (lf 117661569302606))) (node (node (lf 112710479093899) (lf 102816619602099) (lf 66526426882073) (lf 3309923)) (node (lf 118209782161559) (lf 9150449853405433594024) (lf 1089996469384528034) (lf 11677319203)) (node (lf 2214797329) (lf 47834058006599) (lf 4501537042520553046098) (lf 12482797626)) (node (lf 1400875) (lf 1712209) (lf 4722929499901061333084) (lf 128657222615126)))) (node (node (node (node (lf 1597587) (lf 16643981408) (lf 1597587) (lf 1597587)) (lf 1450157) (lf 1728595) (lf 8657969249)) (node (lf 927837190414786694) (lf 12416622741) (lf 67626206978075) (lf 15369109520)) (node (lf 7969714099905612644488) (lf 16980074677) (lf 136905372803241) (lf 15704342563)) (node (lf 319523) (lf 15638077641) (lf 136905641320629) (lf 12885729344))) (node (node (node (lf 7305658333200028598407) (lf 16241279078) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688721) (lf 16443416787) (lf 3309861)) (node (lf 12013707411) (lf 100617260679318) (lf 105181121517887267174711324) (lf 10201284632)) (node (lf 837755303000948874) (lf 70373106712624) (lf 68727060930637) (lf 117659421818926)) (node (lf 1482925) (lf 1053955576127045770) (lf 7986667575) (lf 835651))) (node (node (lf 11476770955) (lf 132503030800529) (lf 119311441748119) (lf 3342661)) (node (lf 3691192343) (lf 136902151184567) (lf 778319) (lf 13087506460)) (node (lf 2214813719) (lf 11953940565911115726914) (lf 1925327) (lf 117659958689846)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 136904768684216) (lf 15369617486))) (node (node (lf 3154255887) (lf 133603213615283) (lf 53332287234073) (lf 3252619)) (node (lf 963853893275631750) (lf 67623924949019) (lf 958565) (lf 12482723875)) (node (lf 6509830161) (lf 98530627489893313900199942) (lf 134706483716307) (lf 12482986042)) (node (lf 90068884532266470469812234) (lf 62128917192783) (lf 16980549869) (lf 138552827412566)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 26391433527334) (lf 63228026183699) (lf 3187075)) (node (lf 7674566190327676371080) (lf 1499191) (lf 4501428942383386017818) (lf 133050571571216)) (node (lf 7969822190145161560200) (lf 12953493661) (lf 1117020815994978472) (lf 16241279011)) (node (lf 1368227) (lf 8560262142083443769480) (lf 139104933028021) (lf 131954281152576))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 91882494649641645356941328) (lf 14832803989) (lf 3244331)) (node (lf 12013756563) (lf 66524816023607) (lf 121510263619740) (lf 10201382936)) (node (lf 102264984453258) (lf 12953526449) (lf 132507057873101) (lf 15369355310)) (node (lf 1368103) (lf 7315497035) (lf 66528305946681) (lf 16107044931))) (node (node (lf 13624270987) (lf 8855234388183685070992) (lf 118761685926038) (lf 3293515)) (node (lf 5838659603) (lf 106115288703129) (lf 3579091739248066953248) (lf 10469769244)) (node (lf 51679194202126) (lf 1679561) (lf 1974385) (lf 15369420854)) (node (lf 15637749927) (lf 423382350740144198) (lf 8389615675) (lf 133054732320846))) (node (node (lf 5301723147) (lf 133603213598867) (lf 119311441764505) (lf 85771570872336)) (node (lf 48929945346057) (lf 67074169126938) (lf 2007269) (lf 1597603)) (node (lf 53328528777233) (lf 927851487757353094) (lf 134156727894194) (lf 12483084346)) (node (lf 129205167038635) (lf 62128917192777) (lf 1056891) (lf 835674))))) (node (node (node (node (node (lf 1204359) (lf 16912449626) (lf 1204359) (lf 1204359)) (lf 8633913991695816810658) (lf 114912858284177) (lf 8658067577)) (node (lf 96216999387275) (lf 7852171315) (lf 136903761928345) (lf 105562780467216)) (node (lf 119307817394327) (lf 12550758555) (lf 531481937547149350) (lf 737315)) (node (lf 53330676293649) (lf 7047028807) (lf 66528306159701) (lf 138550948364346))) (node (node (node (lf 13355786375) (lf 16242221170) (lf 13355786375) (lf 13355786375)) (lf 11745452199) (lf 963886882651390098) (lf 3326211)) (node (lf 1204243) (lf 531454995955236886) (lf 53332555816989) (lf 95667712540696)) (node (lf 3959644179) (lf 16980025501) (lf 549497984988561450) (lf 16912769148)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 8121147479) (lf 14362001475))) (node (node (node (lf 1138699) (lf 138554572243056) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 47834326425623) (lf 3309875)) (node (lf 117108257235091) (lf 66524816023577) (lf 6510338127) (lf 138548666662936)) (node (lf 14832345243) (lf 680003) (lf 132507057627309) (lf 136351119769646)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 136905641238745) (lf 16644595832))) (node (node (lf 86321394720907) (lf 63225878437907) (lf 53332287348809) (lf 3244381)) (node (lf 118207768879251) (lf 136902151184537) (lf 63229100089443) (lf 133051376877596)) (node (lf 2214830097) (lf 1876181) (lf 1085497268139327664) (lf 136351656640566)) (node (lf 15637881001) (lf 13893198023) (lf 8255266875) (lf 14362124374)))) (node (node (node (node (lf 1335435) (lf 15704342624) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 1080978823360118984) (lf 8658034801)) (node (lf 113811198697611) (lf 12148170901) (lf 67626206978131) (lf 117657408552976)) (node (lf 119307280490633) (lf 12953542813) (lf 62129454243913) (lf 1876131)) (node (lf 106113677861009) (lf 15638012103) (lf 112434676557187076642734132) (lf 117660629778496))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 7852499029) (lf 3195173)) (node (lf 3422773267) (lf 101167352135846) (lf 53332555767837) (lf 13087473688)) (node (lf 6107389979) (lf 1135009372759752860) (lf 1062978719843958954) (lf 11677491246)) (node (lf 1417385) (lf 129206375243915) (lf 7986896951) (lf 786499))) (node (node (lf 5033517067) (lf 132503030833297) (lf 4353854988144777674774) (lf 3195205)) (node (lf 1237015) (lf 136901614297269) (lf 778331) (lf 102265050841116)) (node (lf 14832345237) (lf 1728707) (lf 1974507) (lf 12214362166)) (node (lf 783718705347707014) (lf 14027432077) (lf 136905574121688) (lf 13825163342))) (node (node (lf 95118293082253) (lf 100617462112403) (lf 66526963769429) (lf 3342697)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 827491) (lf 11678277678)) (node (lf 4362346521) (lf 56630151028807) (lf 4501537042520553046066) (lf 13087752250)) (node (lf 58827026571307) (lf 53331750412365) (lf 576529479968391276) (lf 131955757547606)))) (node (node (node (node (lf 873787397950750854) (lf 16912449632) (lf 873787397950750854) (lf 873787397950750854)) (lf 1417357) (lf 50033618231379) (lf 8657969217)) (node (lf 2951695242168969052168) (lf 16443187381) (lf 4501428942933745877066) (lf 9664512016)) (node (lf 7969822190145161576596) (lf 12550774941) (lf 132506789159081) (lf 15704809578)) (node (lf 352291) (lf 15638143177) (lf 139104664576213) (lf 15369502784))) (node (node (node (lf 84122371432583) (lf 16643981414) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 14832836821) (lf 3326245)) (node (lf 10403111059) (lf 1515577) (lf 139103053717661) (lf 10201333784)) (node (lf 85772310036618) (lf 70373106712608) (lf 68727060930605) (lf 11677679662)) (node (lf 1876141) (lf 1679437) (lf 2039929) (lf 1597542))) (node (node (lf 13624254603) (lf 132504104607889) (lf 119311441649815) (lf 3162439)) (node (lf 5838675991) (lf 101717107875993) (lf 53332555800657) (lf 113260167282716)) (node (lf 2214780943) (lf 1646787) (lf 1925295) (lf 12214550582)) (node (lf 11879653543) (lf 1695823) (lf 8389615731) (lf 13825261646))) (node (node (lf 5301739535) (lf 102816619585683) (lf 66526963769369) (lf 3187075)) (node (lf 963870385950048390) (lf 67623924883483) (lf 1876195) (lf 12483584058)) (node (lf 6510092321) (lf 118211393167559) (lf 134706483585203) (lf 12483035194)) (node (lf 102816082665643) (lf 53331750412305) (lf 16980549853) (lf 786522)))) (node (node (node (node (lf 4765048839) (lf 15705350250) (lf 4765048839) (lf 4765048839)) (lf 26391433527310) (lf 102158438002440724053245970) (lf 3195139)) (node (lf 7674638247921714299016) (lf 65424767508519) (lf 1810525) (lf 136349106503696)) (node (lf 1269787) (lf 16980123829) (lf 1925227) (lf 16241680498)) (node (lf 1400995) (lf 1663051) (lf 9298262528114529304756) (lf 133053792796736))) (node (node (node (lf 110512261177481) (lf 136355146301546) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783085) (lf 16443416725) (lf 3326251)) (node (lf 14161240211) (lf 66524279136281) (lf 138553297895580) (lf 128653061865496)) (node (lf 1286173) (lf 12953526433) (lf 139104127639757) (lf 11677777966)) (node (lf 56628003282983) (lf 6241787981) (lf 4722911483303528562776) (lf 16107724912))) (node (node (lf 11476885643) (lf 1466419) (lf 118761685827734) (lf 3342667)) (node (lf 5838659591) (lf 136902151184565) (lf 4722803383716721393696) (lf 15369207836)) (node (lf 51679194169358) (lf 1745097) (lf 62129722695761) (lf 12214648886)) (node (lf 12416589993) (lf 423382350740144142) (lf 8255332459) (lf 136353267253326))) (node (node (lf 3154239495) (lf 6863008549520194945170) (lf 136903762043081) (lf 10939924496)) (node (lf 88520954929301) (lf 67074169061402) (lf 65427854647335) (lf 13825064995)) (node (lf 53330676293661) (lf 963880284776317062) (lf 134156727763122) (lf 128655343566906)) (node (lf 129204227498123) (lf 62128917192721) (lf 1056887) (lf 15704342618))))) (node (node (node (node (node (lf 1335431) (lf 827488) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 132505178595473) (lf 8658067569)) (node (lf 113809185431691) (lf 7852204085) (lf 977398781112287384) (lf 9664225296)) (node (lf 101715094462601) (lf 102816283967642) (lf 531481387455791142) (lf 1335386)) (node (lf 88521223381137) (lf 5973352521) (lf 68727597867093) (lf 12885450816))) (node (node (node (lf 10134610055) (lf 16643981413) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 1089987672217763986) (lf 3350935)) (node (lf 1812127763) (lf 101717107957927) (lf 68725718605909) (lf 100065759117336)) (node (lf 6107127827) (lf 16979959965) (lf 15906726115) (lf 100067235512366)) (node (lf 1384611) (lf 99740291179273090748661770) (lf 8121147447) (lf 14362894422))) (node (node (node (lf 1812062219) (lf 136355683172466) (lf 1812062219) (lf 1812062219)) (lf 106114751783057) (lf 65426781003799) (lf 3211577)) (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 794719) (lf 10940022812)) (node (lf 10805813389) (lf 811075) (lf 9298240007368016167084) (lf 138550143057966)) (node (lf 100617059377319) (lf 13758980237) (lf 136905641238713) (lf 16912449603))) (node (node (lf 95117487743115) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3318163)) (node (lf 100615582834823) (lf 136901614182553) (lf 106994141370980030466244642) (lf 136349911810076)) (node (lf 4362346525) (lf 1026937276964864194) (lf 1990771) (lf 138550679928886)) (node (lf 15637749897) (lf 13893165199) (lf 8255135803) (lf 15369683030)))) (node (node (node (node (lf 1597579) (lf 16107044960) (lf 1597579) (lf 1597579)) (lf 1417387) (lf 1080978823360118928) (lf 8658034785)) (node (lf 927820697673220230) (lf 16443154611) (lf 51133398278171) (lf 9664413712)) (node (lf 119309428007061) (lf 16980123835) (lf 108807751488355205353373736) (lf 835619)) (node (lf 88521156264080) (lf 13490512009) (lf 139104933028083) (lf 12885639232))) (node (node (node (lf 13355901063) (lf 15704342630) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 14564368595) (lf 3227941)) (node (lf 5570453523) (lf 101167352135830) (lf 68725987057741) (lf 113259898847256)) (node (lf 102814874558611) (lf 1135012671294636188) (lf 1941613) (lf 13087653934)) (node (lf 1482921) (lf 1053955576194228418) (lf 7986798679) (lf 1597536))) (node (node (lf 9597722763) (lf 106114751733905) (lf 4353854987594686316566) (lf 3227973)) (node (lf 1677910035) (lf 106115288719529) (lf 6376054863) (lf 105563585773596)) (node (lf 14832345229) (lf 1859779) (lf 1974479) (lf 13087719478)) (node (lf 819747502366670982) (lf 15906611405) (lf 136905574121656) (lf 13825212494))) (node (node (lf 112710479126669) (lf 133602945179827) (lf 53332287332377) (lf 3342701)) (node (lf 118209782145159) (lf 1531963) (lf 860261) (lf 12214255651)) (node (lf 6509830169) (lf 56630687948871) (lf 4501537042520552914994) (lf 113262180548666)) (node (lf 58827831894059) (lf 53331750412361) (lf 576529479968391260) (lf 133055269191766)))) (node (node (node (node (lf 1105927) (lf 835685) (lf 1105927) (lf 1105927)) (lf 1941677) (lf 63228026216531) (lf 8657838145)) (node (lf 114910844559497) (lf 1482901) (lf 4501428942933745877018) (lf 128652524994576)) (node (lf 7969822186296669536392) (lf 16980074669) (lf 136904835670185) (lf 16107044899)) (node (lf 417827) (lf 14564270217) (lf 139104664576181) (lf 12885737536))) (node (node (node (lf 92919001325703) (lf 16912449638) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446953) (lf 16443449557) (lf 3309863)) (node (lf 12013723795) (lf 31339772813337) (lf 139103053652125) (lf 10201374744)) (node (lf 102265051635858) (lf 70373106647072) (lf 110016824881924623227781164) (lf 11677728814)) (node (lf 1876149) (lf 5436448843) (lf 66528440393785) (lf 15704342595))) (node (node (lf 10403045515) (lf 7084346957107568115856) (lf 118211661586583) (lf 3211591)) (node (lf 47832447000599) (lf 136901614297257) (lf 53332287299617) (lf 117658213859356)) (node (lf 1812127759) (lf 1679555) (lf 1695919) (lf 12214599734)) (node (lf 12416524455) (lf 44535523139655) (lf 8389615723) (lf 128656685744206))) (node (node (lf 43433863553039) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3219847)) (node (lf 1253401) (lf 32438948806682) (lf 1908965) (lf 12885426211)) (node (lf 35736342732825) (lf 118210990497927) (lf 133605898215603) (lf 12483076154)) (node (lf 96218878664843) (lf 62127843434513) (lf 16980484317) (lf 827482)))) (node (node (node (node (lf 9597689991) (lf 16107044965) (lf 9597689991) (lf 9597689991)) (lf 26391433494542) (lf 133605092925651) (lf 3227907)) (node (lf 7674638256168252850316) (lf 531455546046693414) (lf 53332555817045) (lf 138548129792016)) (node (lf 3959660571) (lf 12953428125) (lf 58830516477995) (lf 16643981347)) (node (lf 1466531) (lf 50033081294923) (lf 9298276040562678857908) (lf 136352327729216))) (node (node (node (lf 900803498022609030) (lf 138554169589866) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318524526737) (lf 1761367) (lf 3244337)) (node (lf 14161436819) (lf 35737953542169) (lf 138553297830044) (lf 131951596797976)) (node (lf 10805813403) (lf 106115221553312) (lf 139104127639725) (lf 128654538260526)) (node (lf 56628540203047) (lf 7315529805) (lf 4722911483303528562744) (lf 16241279043))) (node (node (lf 13624369291) (lf 63225610018867) (lf 118211594469526) (lf 3162451)) (node (lf 5838921751) (lf 136901614280857) (lf 4722803383716721328160) (lf 10469818396)) (node (lf 51678791516174) (lf 1876169) (lf 16175177937) (lf 128655075131446)) (node (lf 11879653513) (lf 423382350740111374) (lf 8255332443) (lf 138552290541646))) (node (node (lf 5301723143) (lf 8929061901273753084066) (lf 119311441666201) (lf 95667175669776)) (node (lf 84122774184073) (lf 549471593488007194) (lf 531481937547378758) (lf 13825761358)) (node (lf 35736342700049) (lf 963883583311200390) (lf 133605831098546) (lf 131953878499386)) (node (lf 102816082649227) (lf 132505178595533) (lf 1007735) (lf 16107044954))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x213634882330e6d 0x213e11982390e55 0x213c33f82310d09 0xfcc26283da909f) (w 0x214e1c8836690a3 0x141a42ac5a309fd 0x142c4094857837e 0x11d435d48599016)) (q (w 0x2176096815890b7 0x200c3c184c102ea 0x203c23a86be90bf 0x216c40548619086) (w 0x4b43ba485b906a 0x21961c8848890c7 0x16f2433c47f06cd 0x1382434c50b0b46))) (q (q (w 0x21b60ba886b898e 0x1a52437c5e70c05 0xaba438c83107fa 0x168c301487383ae) (w 0x21de15d829e90eb 0x214a43cc1bb0a01 0x10141b3487b8786 0x6fc10d487d8802)) (q (w 0x22060f5821a90ff 0x1b8a441c2310671 0x1172442c7ff094a 0x17943b9488781d2) (w 0x16943f448898bc6 0x16bc3f8488b8b46 0x56a446c88b106a 0x16cc3b2488f825a)))) (q (q (q (w 0x169c3a948918b4a 0x1d72448c8910fe2 0x20d2449c5a30b4e 0x224e44987650b62) (w 0x225626384cd0fe9 0x1a4244bc1ef0439 0x5244cc17502e2 0x190244dc19f04f6)) (q (w 0x694133862b0cea 0x190614a859e84cf 0x117244ec2310435 0x141244fc3890722) (w 0x142c2e145058a16 0x228e069815c9143 0x1e42452c28904f9 0x12042e948a78312))) (q (q (w 0x22ae2c7857c9153 0x22b63d387030029 0x1ad2457c251067d 0x1e12458c6ab0c2e) (w 0x1dd2459c7730bb2 0x205245ac7690c2e 0x185c3c748b78c16 0x1c1c00a48b98fea)) (q (w 0x4bc09887078f56 0x1f2400a48bb8ee6 0x1be400a48bd8e4a 0x1ebc00a46f98f12) (w 0x1bd400a48bf8e16 0x84c19646f58eda 0x189c32948c1867e 0x219a461c63506a6))))) (q (q (q (q (w 0x2c09b486788f6 0x155c39541378272 0x1c3400a41398f16 0x231612e82fa8e1b) (w 0x231e27c84fb0bf1 0x23263f985a51095 0x1bc63a786f10029 0x1e343a982bb0fe1)) (q (w 0x23362d987669197 0x6e2467c4810ba1 0xaec40948d183b6 0x6e2469c7570f22) (w 0x20b43928747047a 0x235e2ea85ee91ab 0x18c413486210c85 0x235412087468c43))) (q (q (w 0x1f9c38181b88c63 0x1c0e32583528c87 0x1c9641687250371 0x23563b885a50f05) (w 0x189e0d286270c69 0x234231ac58f0ba1 0x17442e984fb0b26 0x13ec2bd48d18336)) (q (w 0xaca46dc4f511b3 0x117a46ec19b033e 0x1e7a46fc349069a 0x204a470c74b0b4e) (w 0x15ea471c7570b4e 0x18143cf48e58b1e 0x105c24b48e78c16 0x23ae2c785cc91d3)))) (q (q (q (w 0x23b630686150f3d 0x23be30486051025 0x23c630686131025 0x23ce3c8860f0f3d) (w 0x23cc30b86111025 0x1d5c307876491e7 0x205419081b891eb 0x32a385c70b1012)) (q (w 0x53614b843b029a 0xdf214bc4d10e65 0x179c3fe437d8692 0x53221dc8890efa) (w 0x4dc03140b18162 0x22262698730829b 0x23de26884cd0fc1 0x5247cc5d50c05))) (q (q (w 0x5247dc6ed0e5e 0x5246ec8df11ba 0x32a37fc7a30dfe 0x4843fa428d851a) (w 0x183c41a48fd8db6 0x13ec2bc48ff9016 0x108422d490189ea 0x66c0e6490388f6)) (q (w 0x16bc2d487ee920b 0x1dec08f86de920f 0x203c30788429213 0x13ec2e748f191e2) (w 0x9d4157490b89ee 0x119c3a2490d81c6 0x12a43fa490f8e66 0xbf2488c6db102a)))))) (q (q (q (q (q (w 0x98c17d491383de 0x14c02c8098922b 0x95e0ee825680a7 0x235a019c3790065) (w 0x6fc3fd48d78962 0x98c2b649178eaa 0x246e12e856c9233 0x152a48ec1e50735)) (q (w 0x7bc110454b89f2 0x248633a8618923f 0x18ae0d280010c56 0x1e62491c1ed03e2) (w 0x2492c83d0576 0x17c230cc61b0c32 0x16042f6461b8a62 0x249e15e82a28bdb))) (q (q (w 0x1b0a494c8cb0669 0x1492495c2b90576 0x7bc3a2492d89ca 0xaec395492f8f06) (w 0x100c1b349318e4e 0x24ce0df82208807 0x13ae0d084f509d5 0xce249ac1bf043d)) (q (w 0x98c14f49378576 0x24ee29c85f89273 0x15c249ec0730d21 0x19d432f493f8826) (w 0x8bc34c465f8c96 0x11ac2e149418e82 0x86411889409287 0x25064278940928b)))) (q (q (q (w 0x1e7a4a3c1ef0435 0x21cc48242bd857a 0xb4018845e90e7 0x252e21a83669293) (w 0x2536014803107d1 0xd9a4a7c03108b9 0x117a4a8c437072e 0x974159495386f2)) (q (w 0x255e29785ea92ab 0x16724acc43106cd 0x256e2e685d3052a 0xbfa4aec28b0651) (w 0x6fc280495f84ba 0x97418349618a12 0x17440f2851892c7 0x7842e949658b9a))) (q (q (w 0x25a60eb890492cf 0x524b5c8730565 0xcfa351c6ad0d46 0x248432546ad8522) (w 0x9f2490c3530002 0x1554274496d8516 0x17d414c859e92df 0x69e0d3801492e3)) (q (w 0x25ce2e684fb12b5 0xaca4bac4e30af5 0x8cc10f497784ee 0x25ee13b830692f3) (w 0xcfa461c8c30349 0x16042f7497d8426 0x260621b85f892ff 0x260e39884cf0e65))))) (q (q (q (q (w 0x26163f081230dad 0xd9a274c4f509d1 0x1e8201ec1b1007a 0x12fa4c3c6090c2e) (w 0x138225ec4bd06c2 0x219c44344bf87fa 0x262621c8578910f 0x13724c5c5fb0669)) (q (w 0x263630085fb08d2 0x263e28b847d0b99 0x7962e681e50ba1 0x1a024c8c9310541) (w 0x6924c9c72700e6 0x15a614285690c42 0x1ffa310c5e70ffd 0xf4404e49958bc6))) (q (q (w 0x18040ac49978792 0x3b407780148c03 0x266e08e81589333 0x267626880d502b1) (w 0x203a4cfc2770afd 0x168430149a18c2e 0x130430486029347 0x23a62f388e8934b)) (q (w 0x269e1cf83a31241 0xcd24d4c11f1339 0x184419a49ab8c16 0x26be30a8602935b) (w 0x10a4d8c5810b79 0x78c4d9c025071e 0x26de0968498936b 0x26e620c84151241)))) (q (q (q (w 0x178c1d081210931 0x26f61d085249377 0x5624dfc07502b5 0x11d42e149c1823e) (w 0x59435049c38a16 0x7c02149c58cf2 0x126200fc0a3013e 0x19724e3c5d90946)) (q (w 0x41d386250c92 0x272613b857a874f 0x272e2c0825d0af9 0xf724e6c12102b1) (w 0x274603a89cf87ea 0x11324e9c07502b9 0x37c0ac49d581be 0x27662ec874693af))) (q (q (w 0x25ea4edc06500c5 0x11d426e49dd8406 0x278625184dc93bf 0x13fa4f1c24f067d) (w 0xfd427049e58a12 0x27a60ea890493cf 0x13724f5c4a30bd5 0xc6436449ed8962)) (q (w 0x27be25184a50e8e 0x16042ca89eb0e8d 0x72416a82b093e3 0x16544ec89f093e7) (w 0x194e329835293b3 0x4424f8c5db0c05 0x21a43a049f5806a 0x27e6285885493ef))))))) (q (q (q (q (q (q (w 0xcd24fdc73d0e82 0x264439349fd8306 0x27fe038815c9323 0x1d1c500c4a309b1) (w 0x281629385789407 0x173a503c5d90c05 0x27645024a098a26 0x276639a87370a5e)) (q (w 0x572502c5af0c05 0x27dc39e4a0b81be 0x28361b783da93ef 0x116a507c12305f5) (w 0x1372508c459005e 0x4b417d4a138306 0x285e0be84dc942b 0x1d0450cc6130e6d))) (q (q (w 0x1d1c30487369437 0x27664ec8a1b0a72 0x2876508837b08b1 0x15e450fc5810bd5) (w 0x137a510c7470c0e 0x118426c4a2382e6 0x14bc2938a20944b 0x128c2ec853b0e82)) (q (w 0x27641b3853d0e8e 0x259229dc73b0e5e 0x1cda4ecc73b144a 0xb4482453b8a76) (w 0x289615682af1443 0xab415781af1441 0x27964f285d29443 0x136229dc53b0e69)))) (q (q (q (w 0x15d44ec4a2787e6 0x287a4ecc7410c26 0x27642bd4a298c26 0x1cc41f98a290a4e) (w 0x1d0429d852f0aa6 0x28a6096849693b3 0x2762515c2d90d49 0x14f43a385d90946)) (q (w 0x10cc4b249d98982 0x1cec4ec8367085e 0x180a4ecc53b0e5e 0x1d1c2ec86130982) (w 0x27643a285a30a7a 0x28b639e87410e6e 0x1cc2517c36f0891 0x243c5178a318aa6))) (q (q (w 0x28b41b3841f0e66 0x1cec4ec87450b46 0x1cf429d84130e5e 0x14ee2a687370982) (w 0x1cd24ecc4c10929 0x1334301453b8a76 0x19a433a864a945b 0xb3c156464b86a6)) (q (w 0x28d651387309467 0x15ea51bc0b9055d 0x1c9a51cc59304de 0x28ae2d984691456) (w 0x2762327c64f06a5 0xb4c15849d98946 0x28f62608a009477 0x163c2fc849d09b1))))) (q (q (q (q (w 0x130429d8a3d0e8e 0xfcc3978a1d08c2 0x28f62a987410e62 0x17e251fc12d0e51) (w 0x280e5018a418b1e 0x12dc364817909b9 0x1cd2521ca41093a 0x154c50e4a3d947a)) (q (w 0x28f651e8736948b 0xbfa523c5c9055d 0x23441564a49825a 0x562525c1b905ae) (w 0xd404d4a4d81a6 0x2946502873c949f 0x154c4c187330bb2 0x1cd43a08a19147a))) (q (q (w 0xa5c51a87369307 0x259424e84610aa6 0x260c3a3858f1482 0x1d0450c8a3d0e76) (w 0x76c28c49838a76 0xac251ac5d31433 0x3ac2444a3d9432 0xd4a529c45908be)) (q (w 0x183426c46518ca2 0x128c39a4a5587e6 0x28b252aca5514af 0xa3c2cf4a2d8bb2) (w 0x28b252cc5790afe 0x1d043a285a30c1a 0x296e4c187350e7a 0x15e252ec36f10a9)))) (q (q (q (w 0x168c30684e31362 0x297e3a0873d0a16 0x15f412e830f1321 0x180c2f387291362) (w 0xda422f8a53019a 0x28742308a5f13f6 0x1cbc39b84c10aa6 0x1d1428585a30c1a)) (q (w 0x1d1c39e87411306 0x5dc19a499194b6 0xdbc52f89fa82ef 0x1cf448785530e62) (w 0x16f24d8c7330e8a 0x27ee28585a30c1a 0x1cd44c889b10e6d 0x27bc26c49839306))) (q (q (w 0x26c60b784dc9323 0x137a52dc07507b9 0x15344c14a5f8946 0x298623084dc9307) (w 0x291232fc65f06a5 0x280a522c72f08f2 0x25941f98461086a 0x153439887411436)) (q (w 0x164429d873b0aa6 0x286e24185d09407 0x291439b82971405 0x26da14bc7351306) (w 0x48c24c49b78bce 0x15343a04a038bce 0x154c50e890f10d2 0xa5c3a2873d0e5e)))))) (q (q (q (q (q (w 0x1cdc4c184370b02 0x153452a874090d3 0x1d1439b85530e62 0x17e43a38461052e) (w 0x14ec4348983086a 0x1ccc2858a5c8a77 0x15343988a1d0e82 0x1d1439e872f0aa6)) (q (w 0x21a42bc84e3052e 0x154c444453b8a76 0x5bc4f0453b8a76 0x260e307873690d3) (w 0x127425185f90e8d 0x1d144c1853a948b 0x97417c4297852e 0x260e1b488508a77))) (q (q (w 0x73252ac6070c05 0x73615782b303ae 0x73252ec2c51359 0x73622e82b30062) (w 0xf7a4fbc9f70e89 0x7f45254a6386d2 0x1c9c2c981cd1332 0x1bb42d185b10e8a)) (q (w 0x73639e872f0e76 0x1742376c2b90671 0xd3c275499985a6 0x2ce059828c89d7) (w 0xa02146c1a109d1 0xd342124281833e 0x13a627d859c884b 0x109a1bfc34906fd)))) (q (q (q (w 0x6741024427869a 0x8260ce8208840b 0x73a103c19d040d 0xd241bd41cf8336) (w 0x9fe0cf827e86f7 0x190213ec19f04f9 0x13ec2cf459d89f6 0xec61a583b08b3f)) (q (w 0xeba2a4c4f90a91 0xd2c1d943af8696 0x19061a5887a8767 0x151a28cc4f70a31) (w 0x13dc28d454789f2 0x21ee0cf88a48a37 0x2542452c3311281 0x6844b7494189f6))) (q (q (w 0x25be21c897092a3 0x162a4b8c6151341 0x185c436458b89e6 0xea61a183a890db) (w 0x143a0f9c19503e5 0x13cc2c644ef89de 0x9a60cb82688a1f 0x14da0e1c1930385)) (q (w 0xd1420e453789e2 0x7160c981c4883b 0x139a1b9c34106e5 0x39448144e78332) (w 0x240e266885c8b1b 0x271a4d0c0e713e5 0x67c4b649c78982 0x12fe30984be92db))))) (q (q (q (q (w 0x244a133c19704cd 0x17644d249f38bb6 0x13ce2798568934b 0x248a1d3c343074d) (w 0x130c2264569832a 0x269e1a189a69247 0x1372525c5d90929 0x13142704a658c2e)) (q (w 0x26fe26989be94cf 0x26e2534c4c113c1 0x131c0ac49b9868a 0x29b630984d894d7) (w 0x2752537c4c1092d 0x182c47c49d58b66 0x270e30789c294e3 0x240a539c5b30c05))) (q (q (w 0x188c0004a7582d6 0x189631280008c47 0x230ec61d0001 0x18b40d240018c3e) (w 0x18b631781a48c3f 0xd4a0d2c6330349 0x19d433443538c9a 0x18ce33a86548c5f)) (q (w 0x187a30ec6770c39 0x19dc1a9461f8cee 0x6339800086a7 0x193a316c6730c59) (w 0x199c32d464d8ce6 0x188e33386228c9f 0x18e2328c6670ca1 0x192431e46398c92)))) (q (q (q (w 0x189632486248c7b 0x520cdc19b0029 0x68400a41ab8356 0x6760ce80148343) (w 0x520cfc19f0029 0x1c4400a41a98352 0x195638e80148c93 0x5232dc7190029)) (q (w 0x1c8400a46678d8e 0x19ce38a80148cd3 0x6e200ac67d0029 0x340dc4007800e) (w 0x4600881b8801b 0x139a0dcc6fb0371 0x1c32273c4ed068e 0xd3c14646758f62))) (q (q (w 0x19f627a89508cef 0x682363c4fb12dd 0x1ec40dc41a1869e 0x19263da86488373) (w 0x196a32ac7c10ca9 0x1b4c333465b8f7a 0x19a63e286688ccf 0x52339c7b90ce5)) (q (w 0x182c19940158d12 0x1b4e2d388768d13 0x13ca37dc4d113ad 0x13344db44f3832e) (w 0x1c460b189a88e1b 0x29a238ac173137d 0x13444ea47198c12 0x1c8626488e88e3b)))))))) (q (q (q (q (q (q (q (w 0x1d123d8c5a31385 0xe84506487790ea 0x25462f1860291d3 0xaa443d496f8e7e) (w 0x270e01189049353 0x27560068007033d 0x1b224ebc4cd12a1 0xe8424a4a0d8246)) (q (w 0x109405f857a94d3 0x1405c896a94ef 0x29ee107820694f3 0x16c43014a7d860e) (w 0x126a540c72714ff 0x188c3224a838742 0x2a162eb86028c8b 0x15fa4c4c4311311))) (q (q (w 0xa82543c57b0866 0xb1419a42a181be 0x2a2e06a89c09513 0x1092546c2170a91) (w 0xfdc52d4a8f8172 0x4400388fa94b7 0x104c2be4a91801a 0x180a54ac25d1527)) (q (w 0x9744ba4a978b4e 0x26760b1899c92eb 0xab254cc5e50c05 0x29ec4bd4a9b83aa) (w 0x292e1d08a4a94f7 0x1cec16e82e31521 0x2a7e0918496953b 0x562550c5df0c05)))) (q (q (q (w 0x4840ad4aa3819a 0x28be20b8a2e954b 0x180a553c5dd0c05 0xe841ed4aa98bc2) (w 0x14d429988c29557 0xcfc109825a8a67 0x230e06a815c84b7 0x1cf4556c5a90c05)) (q (w 0x2a342fc4aaf8bbe 0x2ac6209845a951b 0x2ace09084a9092d 0x2a4253cc0bf14f1) (w 0x5f45324a918e76 0x197e32f841c956b 0x1d1430185a30e79 0x2ae62098a68956f))) (q (q (w 0x2aee2a68a270e81 0x112424a83d709b1 0x12d425b836687af 0x2af62098494896b) (w 0x19ba55fc1e70231 0x10d44c0466f8c4e 0x2b060c186a49303 0x109a561c5830bd5)) (q (w 0x2b1622e84590172 0xf82563c2cb055d 0x269c30c8499008e 0x139c22685070036) (w 0xfb432887030cd6 0xf5c20a841909b2 0x162a00dc73d06de 0x15e2143c5c3050e))))) (q (q (q (q (w 0x16f220ac595083e 0x122c4284287850e 0x3ac22e44198892 0x162e2cb857a8917) (w 0x64312459584de 0x165e1ef83db0092 0x12ce32686650965 0xea22dec31b0019)) (q (w 0x1261ef83db0092 0x1172332c3c70135 0xee4290466b86d2 0x5d419a43b98782) (w 0x269e05981168783 0x1382536c3f314d9 0xc5c1034ac987e6 0x16745104acb860e))) (q (q (w 0xa642cf4a218b3e 0x112424684d8959b 0x1d041f9873d06de 0x178c39f85ff0a9a) (w 0x17fc224448d8e6a 0x1ccc2468ab68893 0x19c4143448d921e 0xe7c32542878ca2)) (q (w 0xfcc4fc83db09ce 0x24c40b483348c97 0xc6418786c90e56 0x192e1b4864a921f) (w 0xfcc2f389910e51 0x243e075890e9263 0x1a94487864b08b9 0x1184238846d08ea)))) (q (q (q (w 0x1cb439c873d1262 0x1d14246854d0e82 0x17643a385e30e7e 0x1cd42f387290bbe) (w 0xc6425d448d956e 0x8dc16186888c97 0x16ee2dd85ee921f 0x14cc16182370665)) (q (w 0x17c42f785890b0e 0x464058811a8587 0x14ce13b82ac8163 0x1cda2c3c3a107b9) (w 0x12c426f448d891a 0x264615a83349263 0x137a4fcc255067d 0xddc22e4ab787e6))) (q (q (w 0x2b462a085f8959f 0xacc15882890501 0x11f423c836695a7 0x12ac23184d895ab) (w 0x1214241836695af 0x2b66172833e8907 0x214e21a83c910a5 0x174256dc11f05f9)) (q (w 0xa445484add89d2 0x2b8617285d295bf 0x3ee04a80fb02b9 0x2b8e2cd82cd0b9d) (w 0x1742572c2750565 0xa642744ae7859a 0x2bae16b85d295d3 0x1caa576c0390231)))))) (q (q (q (q (q (w 0x6bc2744ac19582 0x35c3934aef8a32 0xc941938a9095e3 0x2bd625286c915e7) (w 0x28ba57bc46114c9 0x2abc39a4a2f8b52 0x153451e4aaf8e86 0x16c4399872708a6)) (q (w 0x172c39d873d0b5e 0x15ea2e5c395052e 0x118455d4a47948e 0x116255dc7350946) (w 0x2b9a57cc297071a 0x17fc24a4ae78b26 0x7340f28a9095f7 0x2b9c13b897b03f6))) (q (q (w 0x28fc39e85b10e4e 0x2be42098497023a 0x1d1c2518abb0bfe 0x1cca0e6c48d155e) (w 0x73639e81cd0b5e 0x7342ff897f0b99 0x1d1c55d848d0946 0x29ba0e6c7370e6a)) (q (w 0xc5c25b8729141a 0x2a445208a450826 0x2b8c16b853d052e 0x1ccc3938ad508fa) (w 0x173c39e85af0b62 0x17fc39d872f0b96 0xd6c25d45cb8b1e 0xc9c57c8965083e)))) (q (q (q (w 0x2a4429f8a410a9a 0x7942e6873b15ce 0x1c9c2c787370b96 0x1cf42d785b10e66) (w 0x123455781cd0e6a 0x172e55e8578839b 0x2abc506c72f051a 0x128c2e283a10bfe)) (q (w 0x299251fc48d0e7e 0x172c5574abb8306 0x9342b245cb8946 0x255c2b245458a8a) (w 0x19fc2a28a9104a6 0x17fc50083eb07ea 0x164c2518a6d0e82 0x17fc55785cb0b02))) (q (q (w 0x1234397873b15aa 0x1cbc14683a108c2 0x1cf22a2ca3f0e7e 0x15142e5c7330b5e) (w 0x151639b81cd0e8e 0x15624abc41315f5 0x15e44ab8a450a82 0xe841ea872f051a)) (q (w 0x1cec3978ad50e7e 0x172c557848d0b1e 0x151639b81cd0a8a 0x1ca42e5c12d138d) (w 0x1c9c2518957133e 0x1cbc146873d0b62 0x1d1c39f83a1155e 0xc840be872a92af))))) (q (q (q (q (w 0xa445798a910d92 0xe842ff8a0c9403 0x2abc4ab858f0e7e 0x163c0f28af5091a) (w 0x1234557854512ae 0x29aa0e6c1cd0e6e 0x73439a4545819a 0x6a4abca07039b)) (q (w 0x1ce428e82970702 0x2abc2b386eb0e5a 0x118439b83d70826 0x255c39a401b839a) (w 0x1bae542873e87af 0x255e2c982730af9 0x1a921ebc3d70e8d 0x2b54240853d1486))) (q (q (w 0x118439b873b0e5e 0x283655783d7091a 0x118439b84190035 0x1ccc0e6873d06de) (w 0x9dc5784419941a 0xa5c2be84850d4a 0x112439489230826 0x1d0214bc4610bce)) (q (w 0x6c20c849d1276 0x1cdc39e836f052e 0xf5c246858f039a 0x1cd45068733155e) (w 0x6e39a81cd12de 0x2b0214bc1cd0c05 0x10665488a9d05be 0x137a224c64b1481)))) (q (q (q (w 0xd74224853f0832 0x1cfc394896506b6 0x1cec39a85e30bce 0x163c2e881e50e6e) (w 0x1cdc1f986030ab6 0xf5c557801b039a 0x178c14b41cd891a 0x1d042a6873f0e6a)) (q (w 0x85c56f41cd839a 0x17440e6849d1482 0x6c1eb858f03ca 0x15e200dc48d155e) (w 0x9dc51241cd94ee 0xf5e0f08518852f 0x10661ae859912c9 0x143a246c5131209))) (q (q (w 0xa162b58571050a 0x2b12287c01b1461 0x2b0a325c35d06ea 0x3140604a0d8baa) (w 0x195e1a98656818b 0x99a518c35d0975 0xe448242678506 0x1174158811906f2)) (q (w 0x12040b082d901d6 0x1cf4540816f0d4a 0x1cfc2eb801b0e62 0x28fc5288732947f) (w 0x137426c83fd0cfe 0x1d1c287873f0bae 0x19fe3a287410e6e 0x12042e881e51401))))))) (q (q (q (q (q (q (w 0x163c26e816f0d4a 0x1cdc55787450cfe 0x1a961e2894a8cff 0x16bc4a5c9510e69) (w 0x1cfc33f87330e7a 0x154c4b7467f8a1e 0x1cf42d1801b0e62 0x19fe33f896f8e6a)) (q (w 0x116a500cab1092d 0x1cfa51fc42301da 0x1d042ff85530c36 0x290c28786ea9487) (w 0x1bae00d87310e8e 0x15ec39382a908b9 0x259414685b1071a 0x1cbc51587330e7a))) (q (q (w 0x17342e887370e76 0x118455786eb0b1e 0x252c28787450cfe 0xdca287c50f0e7e) (w 0x143a33fc501003a 0xffc201450f92de 0x100e06f890287ff 0x143a375c27b060d)) (q (w 0x143e00d87310a9e 0x2ab2393c3c512b1 0x295c3a3494b8baa 0x109a4acc50f0e6e) (w 0x16042b7496f885e 0x16042c789f69457 0x139c33f885493ef 0x2544285847108ce)))) (q (q (q (w 0x2abc2b3801b0e82 0x1c0c319862f0e7a 0x127c39c872d08e2 0x139e28787370942) (w 0xb5c2298a3d0b9d 0x15241ad887703ca 0xc94193842304fa 0x2bd44f785790af6)) (q (w 0x2abc24e873b0bf2 0x143c25286c912b2 0x1cf4397828d0e6e 0x139a317c73f0bc6) (w 0x163c4fb87450b46 0x139e39e8aaf12b2 0xc9c0e683610a91 0xa3427385f90c5e))) (q (q (w 0x1cc439785530a9e 0x2564557849d0036 0x143c39a84a50d92 0x105c225401b8e6e) (w 0x139e4468602851b 0x143e2d580d50519 0x17422a4c25d0559 0x129424c462f8b36)) (q (w 0xc3c36487290246 0x185c39585fb0646 0x1cfc1d086090e8e 0x1cdc30987410a9a) (w 0x1c82319c7310e6a 0x18cc00d467f8246 0x136e25284da8c67 0x6c309854f0e81))))) (q (q (q (q (w 0x174a00dc7370c66 0x10dc274463385c6 0x173a394c5cf0e43 0x5a426e472b8532) (w 0x1cee1fe84de8e73 0x1cf601680b90335 0x1d5239fc37908b9 0xc6436548558bb2)) (q (w 0x21de25184a50ece 0x29924acc5e30ebd 0x129453249ef8946 0x28f6162876493ef) (w 0x1172521c4a509bd 0x175c30d4a4594c6 0x2946041815a8c37 0x189252bc231066d))) (q (q (w 0x692531c1250252 0x2aa2536c22b045a 0xa2c1834a778b52 0x4400686f09503) (w 0x15e2542c0070eb6 0xd9c54ec437085e 0x2abe1178336955b 0x240c3a44ab1830a)) (q (w 0x2b0e21784249583 0x2a12547c42f151d 0xb8419f4a858eb6 0x26ca578c24f15bf) (w 0x2bce04d809f03be 0x2bd618f831b1509 0x28c0f38399003d 0x9cc2c9857a95f3)))) (q (q (q (w 0xa362d5828c95f7 0x126257ec12313e5 0xb845424aff8742 0x13340ad4b0185b6) (w 0x120435a4b038242 0x148a582c2b911a6 0x22c1f4452383de 0x6ec10f4b0786f2)) (q (w 0x256c57789649613 0x2bbe284850092b7 0x2c2e22c873d08b9 0xcba586c1ef0a49) (w 0x1172587c2130516 0x2dc0cf4b1192de 0x15e4147827c9627 0xe2c1bd4b158afe))) (q (q (w 0x2c6622f845b162f 0x203258dc1830d65 0x7bc4064947928e 0x2c7e2a9880c963b) (w 0x1172582cb050ead 0x2c861bc8953085e 0xaba58ecb1d0ee9 0x24140d781d70502)) (q (w 0x6f43154b2395a6 0x8cc34141bd8382 0xa940f589628c57 0x242c41449638436) (w 0xd0432b8372964b 0x195e11886ec86e7 0x2c9e1ca838d08b9 0xbe2594c5f515d1)))))) (q (q (q (q (q (w 0xac58b4b2b83de 0x152258bc45f08b6 0x152610d82f90376 0x249a596c1bf1015) (w 0x6ec4aa40d781ae 0x25561c5837c924f 0x2722597c4e50ad9 0xc0413e4b318b1e)) (q (w 0x17e41e2828b0a5a 0x2b540e64b338a7a 0x15e405f8b33069a 0x2cd654e858f0af6) (w 0x6dc27c844904f9 0x2fc5998a9d166a 0x2cce2c7857b0af2 0xa2427b831713a9))) (q (q (w 0x17440f285cd10f6 0x15e41a680bf1666 0x27c2599c58f0af6 0x1cc3454b358c0e) (w 0x222400d4b378106 0x2ce63098ac89113 0x2cee3ff8719101d 0x34c59ec08302b9)) (q (w 0x1d5a59fc7570d6a 0x185452b4b2d965a 0x2d0e118821e9683 0x2d1606f85b30895) (w 0x1a125a3ca9d0399 0x1b525a4c79102e6 0x2d363b78b4b823e 0x2d3e3bf811f0dc5)))) (q (q (q (w 0x1f825a8c1dd0b9d 0x2d225a9c7550b66 0x185442248999132 0x2d56041878a9693) (w 0x209400680070ca9 0x90411e800696af 0x90411e89d496b3 0x826107820896b7)) (q (w 0x1de400680070de9 0x34003870696bb 0x2d760088b5c96bf 0x2d8627d83650399) (w 0x1c00680110df1 0x2a1c2ce4b638f2a 0x15543cc4b658af6 0x2da627289bc96cf))) (q (q (w 0x10924e3c3a1138d 0x12ec2fc4b6b8862 0x7740eb822696db 0xfd41fe87d896df) (w 0x128c25286e896e3 0x2dd63d8879a96e7 0x1a825bbc67d0af5 0x1aca5bcc6e708ea)) (q (w 0x1b325bdc80308ea 0x2c625bec775094a 0xc45884b7f8846 0x104c5414b819292) (w 0x2e0e0e582b29507 0x2dcc36c84b11009 0x19da5c2c4dd16e7 0xe7c4dc4b878a9a))))) (q (q (q (q (w 0x9040dc439f8746 0x26e61fe8a5e8747 0x126a52fc5811525 0x2dcc4884a938826) (w 0x2e26171833e9223 0x2e2e22d8a1101e1 0x173c2e883951431 0x10dc1ae8a34971b)) (q (w 0x104251acb8d09d2 0x44a207c40f06b6 0x132c2c344118076 0x2a7e2f38a9e8b0f) (w 0x180a28dc51b0ac9 0x225455d4b8f8c2e 0x2e4e0ee85649723 0x15c24fec61713f9))) (q (q (w 0x102c1b34b95882e 0x2e5e2d484fe8817 0x109c562800506f5 0x27be44a89ee9733) (w 0xaba5cdcad51585 0x183c4254b9d96ca 0x1e42477c8ef102a 0xab245bc987116e)) (q (w 0x153c28c498785a6 0x1e0c23586a8973f 0x2e8e16985d29743 0x11ae233846b0d69) (w 0x11ac36184691025 0x1f8c23a86b088d7 0x2e9e167833e974b 0x2fc1404ba98482)))) (q (q (q (w 0x2eb614785751757 0x2ebe1c985510a31 0x11ae2358ba50fe1 0xab25d2c3a1107d) (w 0x23744564bb1851e 0x11641c68a1c9767 0xab405b8280976b 0x18245584bb78562)) (q (w 0x29360b18a4c9563 0x2ee622c838d0ba5 0x11aa5ddc36f1245 0x17325dec4610ba6) (w 0x13ec1b284f7090e 0x68c0f94bbf86be 0x196432e864d0c7a 0x136402684af0752))) (q (q (w 0x8742ec85db15ae 0xf7c1a1836b0c06 0xfcc30984c507ba 0x1d841f98750809b) (w 0xdae0b9815a8347 0x27ca1d4c11f02b5 0x47c17d463d823e 0x1966063811a8c9b)) (q (w 0x189232ec0830ea1 0x19f24f9c65300f2 0xd3439e467d869e 0x2a3e2298a8e8e7b) (w 0x286256bc4391651 0xb445804a1989ee 0x2ca60c68af09603 0x1c9a352c34b0d49))))))))) (q (q (q (q (q (q (q (q (w 0x182c19b4727869a 0x275600889d49783 0x2d1230dc6070c35 0x13241464b4589a2) (w 0x2e0e0778b829787 0x23a24ddc4cb1375 0x133455948e98996 0x223e266888e9567)) (q (w 0x6a517c4cb145d 0x13445054bc5912a 0x2c161988b049417 0x2e6a59cc4c51671) (w 0x184c55b4b9b869a 0x148e2f28522956f 0x221a5dcc47d1771 0x240452c48878012))) (q (q (w 0x197e1a2865e94b3 0x2e3220cc3650831 0x18144d14b8d9216 0x17ae30385ea9347) (w 0x296a5e3c6130c05 0x182c2f74a5b89a6 0x2a263078a889793 0x137a5e5c4c90935)) (q (w 0x13342874bcd8982 0x64e0c981bc899b 0x13820dec4d11185 0x134c30144d18c1e) (w 0x24400180928a1f 0x24e0dc89d48123 0x192a461c5d91565 0x155c58c464b88fa)))) (q (q (q (w 0x2ace2628ab693ab 0x268a32bc6150cad 0x13145e349a38baa 0x25462658950898b) (w 0xcda498c6091261 0x60c5444ab78c2e 0x29562eb8a549513 0x220a5e3c5a9154d)) (q (w 0x130c59a4bcf8c2a 0x20540b486e88987 0x2d763bc8b5c97a3 0x167e543859f0af5) (w 0x4ca5e9c1cb15a5 0x26aa099c003000a 0x82411349ab856a 0x1f7c1fa869e97ab))) (q (q (w 0x19ec1fa86d497af 0x2f6e2098b1897b3 0x2f7614080051209 0xac25efc37b08b9) (w 0x2f42bf4be1804e 0x340dc819a97c7 0x2f9e5c682b097cb 0x212a533c3f314cd)) (q (w 0x2eda5f4c8370a16 0xfdc3e74beb83aa 0x105c5e54bed8d22 0x173c14782ae9797) (w 0x34008866897df 0x1fca5f8c829000e 0x10a2c1c7ef0b06 0x3ac1574bf38732))))) (q (q (q (q (w 0x2fde24e89ba97eb 0x167a5fcc27716c9 0x2ff613b8bfb8cee 0x2ffe14b81d50a65) (w 0x682600c0050269 0x13d4003800d0022 0x301613580929807 0x34603c0110335)) (q (w 0x10cc2744c098372 0x1b9c25488029817 0x303e59786e0981b 0x186a4adc43912b5) (w 0x12c45594c118946 0x305606886249827 0x305e18383151809 0xac2275c4eb0a59))) (q (q (w 0xb41574c19805e 0xaba60dc2770a66 0x307601681c9180a 0x174a5f0c02917c1) (w 0x13a21c9c3930722 0xc1a60fc27704d6 0x3b41574c21816a 0x3096229899e9847)) (q (w 0x297e24b8a5f0bdd 0x144c394c7291745 0x30a623384dc984f 0x30ae2e787210ba5) (w 0x30b616682d71805 0x1c8427484331421 0x30be14c89c889d3 0x1a8a618c2e90ba1)))) (q (q (q (w 0x1c35c800d0022 0x1c3394c338d72 0x30d640e8011001a 0x67261bc075111d) (w 0x167a61cc011000e 0x30ee16982cf1806 0x4400680070dfd 0x6fc3a84c3d8fa6)) (q (w 0x48c3e64c3f8faa 0x179419186d505fa 0x1f5c2a8873103de 0x1cc6187876f0a9a) (w 0x223c620c11f0db1 0x13942914c4382b6 0x2a445958c34988b 0x98c2f085510a9a))) (q (q (w 0x23945ab830f16ba 0x2c940088c030126 0x311e18e83210b6a 0x66c62382ad1509) (w 0x340498011000e 0xc840dc85b5164a 0x1cc10f4c47863a 0x312e62187709893)) (q (w 0x1dbc3c08a2f0ef5 0x2cdc6258c430ee6 0xd9c204818f0902 0x15441c988950036) (w 0x1664230856507fe 0x173c2e985f30b1e 0x6c4191830f0026 0x9442898b8902c2)))))) (q (q (q (q (q (w 0x163c2e743ff988e 0x1dcc51787709897 0x1cc462187810ef6 0x12042308c4b02c2) (w 0xc3c2a8801b166e 0xc8c0c785d3112a 0x311c28982511712 0xe843fa47318a9e)) (q (w 0x179417e4c4d8f9e 0x24562f08914989f 0x15941c9840906cd 0x9440d885f30b32) (w 0x31022cccc470a26 0x28246234c41825a 0x174c23084da9413 0xfac3838667117e))) (q (q (w 0x16642b28009001e 0x22543988a090be6 0x9445c481610646 0xffe623851307fe) (w 0x2a4226dc3a10e19 0xb742a185998aa2 0x2d72398c3ff05c6 0x1cc43248c45061e)) (q (w 0x1c61a88e50caa 0x300c00680930022 0x13e429785390a86 0x1cc61ff82e305ba) (w 0x24e62d881bf1271 0x23945ab830f16ba 0x2a1415a819f0c92 0xb8c0dc8c0305a6)))) (q (q (q (w 0x2d5a504c3ff05ba 0x2a4643d88e51272 0xb4c54282b505de 0xffc16e82e31806) (w 0x311c1878778988f 0xb7450480071032 0x2d72504c3ff05c6 0x3440c830f1522)) (q (w 0xb4c54282b51412 0xffc16e82e31806 0xd8c1918b6c9413 0x282400884fb06ca) (w 0xffc16e82e30e62 0xffc17182dd0b32 0x1cc62a8801a8b33 0x17743be4a09912a))) (q (q (w 0x16c44194a918bc2 0x37c06986b096db 0x16661908598988f 0x277a628c60f09bd) (w 0x22543ba86a90c1e 0x22fc252870698a7 0x1c45f4c558cce 0x19e262bc00d0022)) (q (w 0x1b320bdc17b02f2 0x3543a94c598242 0x1a42623cc470d4e 0x5262dc16b02de) (w 0x202462b4c5d801a 0x44003864898af 0x2d5a62fc819001a 0x1cc5814b578022))))) (q (q (q (q (w 0x1cc34b4c618d9a 0x277c35e4c6383de 0x4b4039836a93bf 0x319626983e086d7) (w 0xcca526c11f1499 0x16044ba4c678462 0x25d62df86d30a02 0x31922c5c2730b15)) (q (w 0x6fc06b4c6986de 0x31b60b6833498d7 0xc16f82cd01e1 0x20c3e74c6f8016) (w 0x31ce041821e98e3 0x204263ac8fd02b1 0x57263bc81511f2 0x22543014c7980e6))) (q (q (w 0x13ec27b85cc98f7 0xdbc1d0882e98fb 0x1e6a63fc3df07ba 0xcca427c945109e) (w 0x210a199c6891692 0x962344c6150c22 0x320604f809b03be 0x2962641c16d0d75)) (q (w 0x32161a7834d06b2 0x81a643c2770af9 0xf7a644c67d0a56 0x1cc0ad4c8b86de) (w 0x12bc2558652991b 0x324607382b0991f 0x2f3a649c39d0e19 0x17643f04c95856a)))) (q (q (q (w 0x9e451b857e992f 0x326e3128c8e9933 0x17ba2dbc5b70669 0x18622dbc5b70bfe) (w 0x15543f54c9d8252 0x328650a87e0993f 0x1f8a290c3a10a41 0x98c6504ca382ea)) (q (w 0x2a1c2124ca58fde 0x2acc3f64ca78afe 0x15fc54187ea9953 0x155c3e5867d0aaa) (w 0x190a541c12d0bb6 0x23dc5414cab863e 0xb8432148f78fc2 0x62418d833f063e))) (q (q (w 0x23de47b87709507 0x190a650c5db1941 0x2a0c18d8241047a 0x1d4c1318ca09507) (w 0x32aa656c7710fde 0x23dc6564cab8636 0x1b5c54186b091ef 0x1742656c16902de)) (q (w 0x26e2657c59305ba 0x176c32649b98c0e 0x32ce48187e09963 0x32ca263c4c710b9) (w 0x2a0e3b88a83188e 0x23dc12e8ca10ee1 0xc94193864291ef 0x197e32f84969943))))))) (q (q (q (q (q (q (w 0x24a2659c9bf0f95 0x185447b87f31482 0x179c3f049298f1a 0x24a42f98b76996b) (w 0x1fb447b87f30f4e 0x17d45bb49298aa2 0x23dc3f987a71252 0x32de06180f49253)) (q (w 0xce2659c5571965 0x17843264cb98c2a 0x85c4ae4cbb84c6 0x24a43f7495d9482) (w 0x1d4c3b8825d04c6 0x1f842f38a149253 0x1e3465187711252 0x28562c78b769253))) (q (q (w 0x285265ec5e50fd5 0x32b4541495d92ba 0x1f2a50ac9290fc6 0x12942ab8c5107e6) (w 0x32b43f087e3112a 0x15443f687f10fc6 0x28564948a150dae 0x190a526ca4d0d61)) (q (w 0x2a0e120823d063a 0x32b40c68cb30d19 0xc843218b890fc6 0xc8c36b811f063a) (w 0x2a0c3a98a4d0ee2 0xc8c36b8a15112a 0x1dc449488f70fe6 0x24a6190864291ef)))) (q (q (q (w 0x13ba50ac2311781 0xe162808507070a 0x3272277caf90ac9 0x22544f84a4d824a) (w 0x1dc43f987e30c12 0x2a0c2d887e89507 0x9745954a838ea6 0x138c59988e50fd6)) (q (w 0x163c2e785090a02 0x32763a985b1037e 0x185c53fc89514fd 0x882656c7530fc6) (w 0x32d46564cb38106 0xf02656c78d0ee2 0x32b43f443c18c2e 0x32fe0df86d2995b))) (q (q (w 0x31ea494c31d1251 0x1f8c3f8860f1122 0x24a265ac771196a 0x329464e892985c6) (w 0x2a0c65687e90ea6 0x32d43b888f70e66 0x2bbe5778c4a993b 0x138c3f481bf1252)) (q (w 0x17843f587ef1666 0x32d464e85ff0bca 0x23dc39987530ee2 0x9f247bccad1506) (w 0x4b452f4929817e 0x1fb2541c5db0946 0x23145414c9d942a 0x32a2462c5db025a))))) (q (q (q (q (w 0x5d43f984a30aa2 0x1f842ab87cb0fc6 0xd4c33184769507 0x32a630b8a56994b) (w 0x5d43f9854f1939 0x327654187330fc6 0x1f2c041888f0fc1 0x5d45418733193a)) (q (w 0x102a541c7710fc6 0x9bc512440b8812 0xbe40568266993b 0x1b404f426785fa) (w 0x2a0e541878c995b 0x32d65c6828f1469 0x22b2660c5a10fdd 0x185c27348ad81c6))) (q (q (w 0xf5a661c7710bca 0xf5e31a8c4b072a 0x166c28c83950ba1 0x19bc29b4ae395c6) (w 0x19be44a84e68a6f 0x15343998ca90fd9 0x330c3f54cc58aaa 0x330e44a87e3198a)) (q (w 0x18d4663c4611671 0xc9416b81c7176e 0x32863f688f71942 0x1dc43f585e5171d) (w 0x1f8c3c68895198a 0x257424e8ab29993 0x1e9c6508cc9120e 0x330c2ab87cb0fd2)))) (q (q (q (w 0x1fb43c687e31506 0x14ec472495d8aa2 0x189c33683848a77 0xe9413282610326) (w 0x241c272892d1656 0x153c3e5853b0fde 0x8c4116822b0fda 0x1e943f48677066e)) (q (w 0x179430b87010fca 0x1ccc0f78cc30b6a 0x33143f5877112ba 0x5d43c687e31506) (w 0xab20c9c78d0fc6 0x223a130c28b0522 0xe163e582658106 0x1e321d2c1c7176d))) (q (q (w 0xb3c655453b9946 0x32aa313c8f70326 0x64c313833f049e 0x19b615d83348c4f) (w 0x1c062eb85d90ff9 0x211a496c5d51001 0x9a24aec5a50b56 0x4c460b42698c8a)) (q (w 0xc1c107832e8c8b 0x297e2ec8a5e9507 0x32861a08345089d 0x2b60cb80ad04d1) (w 0x24b20cbcab30ec1 0x175441d42698bb2 0x2acc41c492d8bae 0x32ae5eb84de9947)))))) (q (q (q (q (q (w 0x28ae2308a2b0ba1 0x330e0dd804b0441 0x331642485df1009 0x332600d8b5502b9) (w 0x1a62020c3990081 0x2dc65b8868b07e6 0x13840ae844307bd 0x9a61348cc49997)) (q (w 0x331637389cd1005 0x203a666cb3d0fb9 0x12fc3ff4ccf8c0e 0x16cc2d7875c99a3) (w 0x335615c898a99a7 0x138425183f50f99 0xe542434cd789ba 0x33662e885cf086a))) (q (q (w 0x28f64958a3d0d4d 0xaf649582bd0d55 0x2cf2495c9e11001 0x3461c4cdb81aa) (w 0xb7c2e84c398372 0x10ac2594cdd8b36 0x33862c781cc99bf 0x300a220c441092d)) (q (w 0x338e2c788e503ca 0x4d6008800d0269 0x33962ef85e31075 0x10a41db807d13e5) (w 0x125c24c8b030836 0x129426f84dd070e 0xa8220dc5df0242 0xaec44142a18576)))) (q (q (q (w 0x137422081588853 0x564247844a8883 0x2404412448f89ba 0x27ce2f1880c9107) (w 0x2d5a673c3f91241 0x282c3b04b57904a 0x33ae5b884e099d3 0x33b63e685e30fad)) (q (w 0x21b2677c9511019 0x17744204cf187d6 0x33d60cd82ac99e7 0x1a1267bc007001a) (w 0x231a67cc78b00ee 0x177440e4cfb8976 0x33fe2d889a499fb 0x1ffa680c4a31799))) (q (q (w 0x1a3a681c8450946 0x2c0a682c69f0946 0x10f40594d078106 0x2d5458186ce887b) (w 0x4843ff4d098f1e 0x30e41834d0b8dc6 0x1fdc2594d0d8126 0x1b9c58188028967)) (q (w 0x185c3c64d0f8106 0x2c241584d118fc6 0x344e1fa8c509613 0x345609685e70881) (w 0x2c2268bc0830751 0x20c584c15d019a 0x346e2d586e49a33 0x223a68ec5db1009))))) (q (q (q (q (w 0x10ec3014d1f80e6 0x348e5e087de9a43 0xac2692c4a51a29 0x87c19c81bb056a) (w 0x34a613287f49a4f 0x1da45aa888f0f1d 0x248609389209a57 0x110426f812719cd)) (q (w 0x1802673c46308ca 0x93465646018926 0x180630084dc995b 0x128426f83b70931) (w 0x12660d08ca6876f 0x33943fe85dd1001 0x34be6028a249a5b 0x3002698c2690c05))) (q (q (w 0xc4c0064c018006 0x1c0088c5c9a67 0x101e2038cac98bb 0x442656c06f02a1) (w 0x24c67b4d35818e 0x33d60cf8cf499ef 0x31863418c610ee5 0x345268ec5e71a39)) (q (w 0x34de401884b0946 0x188a497c92f1079 0x31ca661c2b11986 0xb54576429d853a) (w 0x38631480e095db 0x18a6165826f17e9 0x10a269cc2650fb9 0x169415044298c22)))) (q (q (q (w 0x15260f785488543 0x1fd269dc0650135 0x307c2e84d3d8bce 0x34fe1f58586983f) (w 0x1d7a6a0c8751015 0x33043f84d4392a2 0x14c42f5495d92ba 0xb7c2c985d09983)) (q (w 0x351e25188369a8b 0x1c0440285e3107d 0xaec23385c28e03 0x265441c4d498c2e) (w 0x25664ac8754932b 0x352e00780130c91 0x353642285d90ffd 0x353e3eb85310fb1))) (q (q (w 0x35463a882bb0fb9 0x1d4a466c8cd0fe5 0x1d4e66987e90b62 0x199a6a9c4a51565) (w 0x355600680070022 0xc96193832516b9 0x241c3f485ab1065 0x346e68d86d6920f)) (q (w 0x3400380110cb5 0x35660be86d49aaf 0x270a6adc49f0ca5 0x2fc43d49c383b2) (w 0x1fd26aec5790af6 0x312a677c7cf19de 0x178c3c74d5f8a26 0x238647086029ac3)))))))) (q (q (q (q (q (q (q (w 0x173a673cce709b9 0x177c3c74d638b26 0x18941db86529acb 0x1e403e815502ae) (w 0x359e0b486ce82ab 0x29226b4c1690751 0x13945ca4a4983de 0x35ae12e8a48972b)) (q (w 0x1d726b6c4a51375 0x1d8a6b7c5ad0b52 0x247a5b6cd6f16da 0x1b326b8c083037e) (w 0x179461a4d7382d2 0x179441d4d7596ba 0x1faa548ca910f02 0x87a6bbc7ef0bba))) (q (q (w 0x2a443014d79966e 0x35f62ee883e9af7 0x1b2a6bfc4a51405 0x166441e4d819ada) (w 0x296a6c1c83f1072 0x446534d858742 0x20c6b44d878126 0x35a63be87d70dc2)) (q (w 0x1b6404181691885 0x362e44986029b13 0x36263b98d890f99 0x37c1b784671245) (w 0xc8418e8c029247 0x2c042d38bf09b1b 0x2b6a580c2db05c2 0x169c3aa4adb83de)))) (q (q (q (w 0xc746ba4d8f9006 0x179441e4d918642 0x5cc33d4d938f06 0xc745f84d9582d2) (w 0x178c4014d978642 0x178c3fd4d99907a 0xa642bd4d9b905e 0x1b9c57e88029b3b)) (q (w 0x367e3c1883d1096 0x36226d0c5db0ef9 0x5cc3414da39606 0x17942eb87849b4b) (w 0x184c30488449b4f 0x1dfc0f788389b53 0x36b644787849b57 0x33da38ac11f0e29))) (q (q (w 0x2fd267bc1b90022 0x27e24d3c0eb134e 0x20c3b749f9831a 0x18ae315877e9b5f) (w 0x1fcc36b8c130f95 0x20ba6d8c0eb0fda 0x8cc3454db38b52 0x2c0c3b94db58fb2)) (q (w 0x34744594db78d9a 0x270268ec6031167 0x310c5be4db982d2 0x1b325bec4df1b12) (w 0x36ee6218da39b46 0x36f65ae85db0e49 0x36fe2f085db1091 0x36fc3c285d50f01))))) (q (q (q (q (w 0x2dc459b8b7c9b7f 0x17643474b7d91e2 0x370e2ec87fa9b83 0x1a7a6e2c9bf0d21) (w 0x325c3f94dc19b82 0x5960b286da992f 0x19ea6e3c5a50fb9 0x2d3c1198683023e)) (q (w 0x26164c287709b93 0x110242ac8550ecd 0xac262ccd1518b2 0x5cc63c4dcb820a) (w 0x1dc41b5868c9b9b 0x5cc2634dcf8fc2 0x1afc0c1879a9ba3 0x177c2f387809ba7))) (q (q (w 0x5d40b786aa9bab 0x1acc42e86a89baf 0x1dcc2f088009bb3 0x9943544dd59baa) (w 0x1aa26edc6af0d66 0x1aea6eec6b30bce 0x1d226efc6a70b62 0x18026f0c7550bce)) (q (w 0x354247460188d2 0x10ac259448f88d2 0x2d7e0088b5e8967 0x1dec36f8d250ff5) (w 0x1b646dc87729a4b 0x31626eccdd9091e 0x1a843598ddd094a 0x1a8262ccdd901aa)))) (q (q (q (w 0x355a6ecc16f02d2 0x2d340ac4d579042 0x1abc68b86a89bc7 0x26145284d178d42) (w 0x2b243f64de58f96 0x25743014de78f96 0x1abc23a87dc9bd3 0x2bfe2f18afe9bd7)) (q (w 0x1fc26f6cd750c05 0x2d7a6f7c6c319b6 0x11d43c14b5f8ff2 0x37ac6ed82651be3) (w 0x11d433c4ddb96f6 0x137c6f583f50d3a 0xb343174df389ba 0x1a840c0867a8c5f))) (q (q (w 0x34dc46a417b82f6 0x212a69bc43f0b4a 0x368a6fac6c508ea 0x37c43544da39b5e) (w 0x37de25886e69be3 0x37e636a84b10fbd 0x138426e84a317ad 0x341425f8d0297af)) (q (w 0x128c6fa4d0389ba 0x37dc4254dfb9be6 0x2f5e6fd8bd69bef 0x190a646cc8d0d19) (w 0x62c5c44dfb8b4a 0x62c19f4dfd849e 0x1ca2700c24f1bff 0x6bc0ea81e10a66)))))) (q (q (q (q (q (w 0x32d41584e03859e 0x381e55987fe9c0b 0x56404181210da9 0x2182704c0cd02ba) (w 0x137426f8deb07e6 0x5cc0b786789c17 0x383e16788ae9c1b 0x1fea6e3cdc70f95)) (q (w 0x1f82708c7e10b5e 0x1faa709c8030b4a 0x1a3a57ec6d715fa 0x1a3c4bc87cd00ee) (w 0x169457e4e158ffe 0x384c46488d51b3e 0x23564d18b569193 0x17c257ec261176d))) (q (q (w 0x1e6a6cfc7df1a9e 0x240c3c74e139566 0x3866247878e9c2f 0x2e1c5128a390125) (w 0x1f40928c9a9c37 0x24a64dc3fb00f2 0x369c6d04e1d964a 0x387e66d87cc9b43)) (q (w 0x2d7a434c16f10d2 0x244418f8e218636 0x388e0b784dd0946 0x38963c289031009) (w 0x388e06a816f1c46 0x389e3b789030f99 0x5640ae8c9b09c1 0x1ea43fb854f0ffe)))) (q (q (q (w 0x389c25187730e0a 0x326e0b780d5167a 0x3412714cdfd0659 0x13742f484a319a2) (w 0x153c714846902de 0x6bc0d68d3710d2 0x11a40b785e91c46 0x334604988e490d3)) (q (w 0x336e0b78cdb0fb5 0x371a692c3231a49 0xe545cf4d379bde 0x346a6e3cc4b0c6a) (w 0x371c40089cd0646 0x35421f816f05a6 0x389268dc88d0b56 0x121a6f7c0d502de))) (q (q (w 0x312c31a8a9d0a2e 0x37bc2d78d249c47 0xa5a434c16f10d2 0x86466d8d2585a6) (w 0x3dc69b88690b56 0x336e2d2843f02de 0x864692892b1091 0x21a42d5846902de)) (q (w 0x24ac21f888c9257 0x24ae21f8cdb1a36 0x1bac4cf852b14f5 0x3cc0058a79016a) (w 0x9dc60d82af14f7 0x24ac167890719b7 0x10fc07b821910d2 0x24ae59e8e2690d3))))) (q (q (q (q (w 0xc8c68dcb3d1bc5 0x137464d88049a6f 0x21a4234816f091e 0x47c259844a9937) (w 0x1ea43ff83bd07f6 0x56426e84e10ee6 0x326c2f483ff091e 0x354234816f05a6)) (q (w 0x15346c843ff90d2 0x21a42478e1e8967 0x10b41434de382de 0x142c4fd83fb077a) (w 0x1ffc3fd84d109ba 0x153c40187a90fee 0x326c2f4848f1bc6 0x21a4234816f0ace))) (q (q (w 0x2f0c3ed428787fe 0x11a40b78b3d0f9a 0x112a143c28701aa 0x4f41de83fb19be) (w 0x13843d487f70ffe 0x153c2478c5909ba 0x3dc64d85e9050e 0x21a406a846902de)) (q (w 0xa5c5c38bf8850f 0xffe0138976877b 0x10b64968d7d1091 0x112e6d38da1107d) (w 0x21a63bd85e5105d 0x24b626e830d1221 0xc3c143846902de 0xc7c36b4287850e)))) (q (q (q (w 0x190c3f987711962 0x117c0188b1888d3 0x10dc50e4c598562 0x225a64dc59d06ba) (w 0x189a66fc0730466 0x6bc19646278316 0xe143b84d7d835a 0x11f428c43858fc2)) (q (w 0x368616989990b9e 0x1184675818b1709 0x2eb45dc85191746 0x9bc049897d1b42) (w 0x864169890b144a 0x85c2964da78a9a 0x128c55941fd83fa 0x30f43928d571bc7))) (q (q (w 0x28940cf81fd16be 0x85404e41fd8432 0xc7c0c74def8492 0xd7c049897d1bde) (w 0x8c22e848910ca 0x3bc5f082b10062 0x1c942e58b5c9bdf 0x244470545cb96be)) (q (w 0xe742e5831f1c3f 0x9bc2bb8def03fa 0x32142a68219144a 0x7f620f84231b4e) (w 0x15de164831f1875 0x355c5f887b11031 0x15dc18f8e258126 0x7f415a82c91c3e))))))) (q (q (q (q (q (q (w 0xe146d3854d01ee 0x2dea0fec16f050e 0x38ae6f88577898e 0x25f470f818b19d6) (w 0x31641378093019a 0x387a716c219144a 0x33ac124809d00da 0x11842448361081a)) (q (w 0x117c22d83771366 0x300c1548b19162e 0xb2464d85790afa 0x32140fe89011c5a) (w 0xe1407b854d1b4e 0xeca0fec16f050e 0xac41e989050006 0x114c5cd8561097a))) (q (q (w 0x173c18f8215042e 0x386c5128bad1332 0x156421182d31216 0x11644888a608767) (w 0x3164077837b063e 0x2ee4485816f1c36 0xece1d9855905a6 0x30f461a83a10b95)) (q (w 0x324c3e6456196be 0x1c40418daf00c6 0x83c48881371b76 0x67c2b0831f042a) (w 0x864512826f1bde 0x25422b0c41f0846 0x2fc440c85cb8b46 0x24c5af8c3d186a)))) (q (q (q (w 0x20145bd8cd69367 0x2c5e6f98bd71a0a 0x36245ebc12d14dd 0x22cc0b789111b46) (w 0x2d742518bd69927 0x2f5e4598b5f0e4a 0x26ca64dcdad1009 0x15845b282c9063e)) (q (w 0x3dc2098c930cee 0xe140fe83b3190a 0x158610c816f050e 0x29641ae8a9d1439) (w 0xecc64285610cee 0xa1c1c2821903fa 0x33449541fd82de 0x380458b43b382de))) (q (q (w 0x2e1c2bf45619afa 0x11842298ceb1367 0xb3c0d68a3311a2 0x2eb45478998962f) (w 0x94428981e89927 0xfc22c846119d6 0xaac6498bb906f6 0x2c5e16780ef162e)) (q (w 0x31640ed8bad0b9d 0x37f458b82af0562 0x35f258bc2cf1afa 0x158266bc24f1bfe) (w 0xe140fe8b17059e 0x7f6143816f01ee 0xaba1c2c16f1205 0x1fac1c280cd1ad6))))) (q (q (q (q (w 0x22cc3f087710aa6 0x1e1409688048ac3 0x35ae18f8b84962f 0x2e7c5d18da788c2) (w 0x9bc0498c931772 0x2ee64858219144a 0x218441e8cdf0d39 0x3dc6818df108ea)) (q (w 0xe145ae4cdf82de 0x36e45bc4dad96be 0xc7c48884dd1be2 0x864512826f1b5a) (w 0x15845dc816f01ee 0x3340b781fd050e 0xc7c18d8be49773 0x21844dc869c97cb))) (q (q (w 0x3dc6fa847516f6 0x153c6d08dee9b5b 0x24144a98b21175a 0x2ee4157826f0562) (w 0xa1c07b82190ac2 0xe143b8456183fa 0x19dc5b24bb98fc2 0x154c2b082d30552)) (q (w 0x11ac4f04b6583fa 0x5bc07b87e10fe6 0x36862a781fc93c3 0x1e0a6dccdad1a05) (w 0x2e726ddc77b0b46 0x104c4804b9d8cee 0x11725ebc09317ae 0x26d602189b5072e)))) (q (q (q (w 0x10142008aad08b9 0x272556c8df07c6 0x23744da808700ce 0xcc1cb848891bb) (w 0xde4590808b08ba 0x6d41248aad11ba 0x2e7413c82a717ae 0x27846d0867719be)) (q (w 0xa1c07b855316ca 0x158416982c903fa 0x19dc229857e8067 0xb3c0d68a3311a2) (w 0x4fc03142a78aa6 0x69c1f283e7028e 0x11640f083491712 0x153c68184611746))) (q (q (w 0x154c10282a71926 0x3b40778219035a 0x1a3c0968682854f 0x15860ae815900e6) (w 0x2ee4153854f1b71 0x7f4143816f019a 0xcc1678cd71afa 0x117c1f38062854f)) (q (w 0x2e3456a8bad0756 0x6c40d6854f11a2 0x153c66f48dd801e 0x51c09f8dcf11ba) (w 0x7240ea8bb3067e 0xa9c15782b104f2 0x154c6be8cd7040a 0x6b40fe82870432)))))) (q (q (q (q (q (w 0x2fea019c033059e 0xb2461d41fd835e 0x29845d18e0a854f 0xa5c0ed830d1222) (w 0xa9c299854d0aa6 0x300a46ec2770616 0xc24692859f0616 0x3bc0d049b584ee)) (q (w 0x2a3c4cf49e181da 0xabc33b8ba316cb 0xb3c51981db17fa 0x9dc46e8309136a) (w 0x5bc07b82190066 0x26d610c8a248067 0xa2c1404b9d85a6 0xcc5ce80b71773))) (q (q (w 0x1c9446a8bf0973b 0x235418f8d1a91ab 0x168c4194bd782de 0x35ac46a4bfb8b42) (w 0x30ee18f85bc97fb 0x2e742a780cd17ad 0x2f5e4da82c90066 0x2cd2649c5a9108d)) (q (w 0x218442d88470b52 0x2ff46f88df508ea 0x3dc4da82c917ae 0x26d65ce803302de) (w 0x2dc15582610501 0x1ca24dac033136a 0x2ee25cec2d317de 0x32d410c848d000a)))) (q (q (q (w 0x242c15782b1173a 0x268c3f74b9d85a6 0x2c625dcc7f30fe2 0xacc00280bf0a9e) (w 0x2c444a44bd795a6 0x24140028b809293 0x2e7410c8bb917ae 0x2c461438033136a)) (q (w 0x1e0c4258cb10dcd 0x1dfc44787fe9703 0x138468283fd00e6 0x369c22d4bd789ba) (w 0x9b405f88d51772 0x26d45ce8ad30566 0x9b60b782870066 0x1fb43f4858313f5))) (q (q (w 0xc44a487f108d6 0x8641368905000a 0xa1c01989b5173a 0x180a136cb1101ee) (w 0x7bc41f458397f6 0x12c0ad49498f0a 0x2b243ee404b8442 0x12e03c804a936b)) (q (w 0x1f2a569c16f02b9 0x29e462c868d13ce 0x2cdc56980cd1646 0x335c143816f0432) (w 0x6bc1678bb70392 0x279e2a7803304da 0x279c0b78cd717ad 0x116a4f3c26d059e))))) (q (q (q (q (w 0x5740668b2314f2 0x2ef45d1869d00e6 0x8645db81c903b6 0x335c23082cf035e) (w 0x9b44f38475059e 0x9b6019816f01ee 0xb4c485830b1a5d 0x33345fd8d3093cf)) (q (w 0x8644f3816f019a 0xc42448b0a95a7 0x24141af83650006 0x9ac60281b90c86) (w 0x279c512830b0562 0xb2418588d49623 0xa1c07b8ad31622 0xcc10c826d13ce))) (q (q (w 0x2fec649883491ab 0x23562a788d495a7 0x30f2588cb3d1879 0x28925cecd571592) (w 0x2ee6169890b1c0a 0x14641ae839515b9 0xb4c512826b0e52 0x2ef6569860295bb)) (q (w 0x2fbe16781af184d 0x2ff642085a11085 0x2104613c5a91061 0x1f542d487da9927) (w 0x5bc496826c999b 0x2cf40668a44925b 0x29166f5808307e6 0x23e2562c4331589)))) (q (q (q (w 0x37d466fc84715a6 0x86446a8add1a07 0x11d4136803301ee 0x36cc41d48d5925a) (w 0x21242d488369a4b 0x9a430182690bde 0x17442c0830d1222 0x235468182cf08c2)) (q (w 0xcc136892d08ea 0xc84588403381ee 0x153c5c38595019a 0x235665e877084db) (w 0x25aa496c5990cdd 0xc84588c093000e 0x340e5c38595197b 0xd8c46383230975))) (q (q (w 0x12cc49684151a06 0x9b65c3821904da 0x35a2259c0cd1a35 0x9746d18d891492) (w 0xc8c259843b055e 0x153c2a6826d059e 0x1c603426d861e 0x2ef2496c00d0372)) (q (w 0x15342cc8c079522 0xc3c0b7803304da 0x2a3c2bc426d8066 0x34be0668d369a07) (w 0x18d269bc3210125 0x1fea681c58f1a06 0x331443a86df139a 0x10ec6818323198b)))))))))) (q (q (q (q (q (q (w 0x33469785530cee 0x19be46a866e9ad3 0x2fc46ab89fb0c91 0xc7c6624d6b801a) (w 0x19bc077843b1ad6 0x15ec53c858109f6 0xecc2a986770afe 0xb2416982cf0552)) (q (w 0x5bc10c80cd1ad2 0xece019826d050e 0x38746ab83f309a1 0x1f32337c2af187a) (w 0x1f72662c76f0bce 0x29bc3ff4d0f9a1e 0x35fa6b5cb4f110a 0x1bf43e686d5074e))) (q (q (w 0x13841f983f90ede 0x1dfa37ecd6b074f 0x1bf41d38d6b8c42 0xc8c49580cf01a2) (w 0x19bc0e48bb3008a 0x379c62c84130642 0x5bc10c85590a3a 0xac4019826d050e)) (q (w 0xecc157827904de 0x117c1c58488874f 0x388c6e3466f88b6 0x10ec33b8603111a) (w 0x163c5c646fd8aa6 0xd6c1d8894c9aff 0xde4585848910ca 0xdd41f448658006)))) (q (q (q (w 0x274034805506ce 0x2ab646f8aad010e 0xcfc5568323031d 0x24140d881d903aa) (w 0x10546bf88651766 0x154c33b86fd11be 0xabc1588279074e 0x9b414380f70432)) (q (w 0x1fc21d3c3b30066 0x1bf63f487ed0f62 0x2c2c244835f1979 0xacc4b580030062) (w 0x3892556c21911be 0x3dc20f8aad0642 0xcc16782c90766 0xe9c15a82d30dfa))) (q (q (w 0x1222556c28704da 0x2c441c5853f1302 0x2ab4480845b08be 0x3dc10c85590dfa) (w 0xecc019826d050e 0xb3c16982c9056a 0x2354273438b874e 0xacc432896a8a7f)) (q (w 0xd8c67d46fd91be 0x1bf419183210126 0x154c33b853f082a 0xb2416982cf0716) (w 0x3dc10c83b3074e 0x38aa1c5c033050e 0xe9e06684610c6a 0x3341d382d31c55))))) (q (q (q (q (w 0x118431a8dda874f 0xecc1698dda8767 0x9745248b7a8767 0xabc6f88d93107a) (w 0xecc2a984610c6a 0xb4c1678d968767 0xe2c23a83a70766 0xe2e019816f01ee)) (q (w 0x316453c831d0501 0xe9e10c8d2f055e 0xb2416783211739 0xa021d3cde7074e) (w 0x76c4828a25000a 0x2e8c2e8859b176e 0x2184522846a8767 0xb4c1d9453f88c2))) (q (q (w 0x8641d384610a7e 0xcc143816f01ee 0xdca1d3c38b04da 0x13fc36b81c1095a) (w 0x1a342ae86270a02 0xfec1fe83f90a46 0x1fac27084dd09ca 0x241c3f487ed0ee2)) (q (w 0x2b520e0c7e50fde 0x1c400783e90756 0x13740ae83eb18aa 0x3b422a832309c2) (w 0xecc48580cd01de 0x14fe5958780895b 0x14fc2d48b2b0ef5 0x20ea2aeca911a4a)))) (q (q (q (w 0x57229fca910a7e 0x194c31280d100fa 0x6641a384ed0856 0xfec29f856d0ade) (w 0x138426e804b110a 0xa0405283230aba 0x2b542c0859b076a 0x237c12e81bb171a)) (q (w 0x70425682af0562 0x242c1d985531522 0x12e1ea821902de 0x70656985531af5) (w 0x1f4531404b8096 0x116c066815902ba 0x194c33882850826 0x148c29283bb0ca2))) (q (q (w 0x2a44497883d09ca 0x211c3e1871f104e 0x11ac6f8885b15a6 0x11cc23a83b30aa6) (w 0x3dc025846108de 0x12e10c85e902de 0xe9c02582d30381 0x9b401982870716)) (q (w 0x1312019c033061e 0x19dc681404b8b46 0x2fbc4f341c18aa6 0xc6c18f8c3484db) (w 0x440cd89868503 0x6e40498007050b 0xa1e18d831f001a 0x1aca1c5c31b1bb1)))))) (q (q (q (w 0x2cac5ae436b86d6 0x1a4c18d8c5c874f 0x1aa21ddc1731b2a 0x32321b5c67906d6) (w 0xc6c619442b930a 0xa1a256c6a1063e 0x36fc30144ed9216 0x37dc39d869c8a47)) (q (w 0xcc1b545259086 0x1a2c2d7804c86d7 0x1a5434c869f0d1a 0x7844548ceb02e6) (w 0x6242768ad90452 0x3654270404d966e 0x2b62026cb71009a 0x13b60c484ed03c2))) (q (w 0x10f41cc84b3022d 0x36542e88a250a32 0x1342308ba309da 0x147410c854d0aa6) (w 0x43d86d6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,11677712430),(15,515043509127709532471063355532),(25,58337422881250920301453337),(30,7822338328240803946633),(32,1049431081818857606),(36,817072465930964022916178083910),(37,4501550551669362401359),(38,1544941851038377810824005400905673165434975497353897377839),(41,6494024117452704669832),(72,113261375783055),(73,1026919683100868776),(86,282270278373146871828672757766),(88,8154433759264942268552),(89,116560246309013),(98,64383048328715367900954771),(107,4464643538426188316697),(112,118477903405421912725274630),(125,232759628936833159349678514190),(153,102265051635847),(154,8412526040113757782171),(155,12483526811),(156,105558351282222),(166,61057616845031901366419595),(170,95792116369272006887319331236736997121464944734388239),(178,85768349687825),(187,576496490189660185),(189,702645114417979425),(201,117660630597718),(203,72542264228620327451017248),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,8855364996965891448886),(210,14905419600110310195234),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(220,107214464712872),(222,47830903496718),(224,9335174031208804188311),(225,10846928735012546469894),(226,10847144912192706764806),(230,1099011914909532372),(231,100066833784966),(242,136905573990569),(249,10994736881380184383498),(254,9298276039463569604777),(258,1053944579064430763),(259,1053937981860438154),(260,128655344099466),(299,7084382987553988771984),(301,72542670448848202592682128),(304,12282405030),(306,409871000759820320),(307,2474736252199783321325537279164456),(308,16913416315),(310,623997044361412274516326277294),(318,837769598330101906),(319,1089973376620331187),(320,1053948426952351850),(322,338959124386399942990484963506260068614278),(323,9187505475537551556765),(326,4243174525351855054870),(331,8965959894120512471208),(334,4390680905253208326191),(336,544983388030165042),(339,76171292622637906039029932),(350,1116998270905163831),(353,174245343525708219894616942037241111781410),(402,1139512971581694010),(409,1135039051855233072),(425,14499591248083033849922),(437,3914965622513351259440496014770223),(441,247614002861602096447494873094),(445,113263121064070),(446,117661167575174),(447,117661570228358),(450,436899195593629718),(453,869294244086161441),(457,136903225057464),(463,2028466291749516073564784185065478),(465,7195099482442733838508),(466,73146875104243433854066857),(467,460568102622480753746210340911),(468,423370802713567246),(471,128656686547147),(472,128656552321162),(473,5132066197011418686057456948666542),(475,316949525873647335261576888346),(476,549497984988717133),(477,7121217923956435853345),(478,623996742166850855707648311464),(480,6510092344),(491,9335174031211018780849),(511,8965959893569615552647),(513,409875398806396960),(515,72845418363038630533013646),(517,8892357580805304238225),(519,131955422773392),(520,65289410570967669760229521),(522,1139544311555875029),(524,1139547611030290645),(525,174243681544441050604823563028229368578077),(526,12470512451469814947858),(530,117661972979858),(531,133055135768722),(532,4464621008333423632416),(533,529894557620787558939988713504),(534,138554707361915),(541,15704998011),(542,23021427550636434328353427591435058373904179118127),(544,2596450515956918974974137769132058),(548,76473745663678468708729019),(549,138554170097787),(564,623986464452462022159904718898),(565,136353804386393),(577,9187505488733100589209),(581,972895730301067417),(582,9187564044322335940742),(583,316948316947827720633073270809),(588,8966081488009433268358),(598,869287097260015640),(601,62266542601593383756881952),(602,9335079443521531822237),(606,16913244316),(607,4169401061505165950993),(609,4612217505312334864443),(610,549504033309335631),(611,436899195593687062),(614,517963990832963609),(616,4464548966684519170080),(621,481935743771074619),(627,1117010363922989150),(628,9298262528113656627335),(629,1090000867967975594),(630,75264229323044910210982041),(631,596758433233548811791408177292),(633,37178785752499914044407826),(642,4464643552723060965414),(647,70376932425807),(652,131957033337000),(653,74962293209714411527602344),(656,4501492001575336108111),(657,9298248986522609959006),(658,41875712499064927887921383764405239840),(665,1094477526137757862),(667,2515296122368525333366585419956258),(669,117660629778465),(674,83019637719066),(675,1135039063399415980),(676,55617339760101902103478319),(677,1135037413930401964),(688,6862837365446495436822),(692,2170465435547780508135207559380998),(699,74959009063203512617533462),(705,1089941486756110430),(707,481935193277063182),(709,1139544311555645621),(710,118211795427475),(714,1139544311555612853),(715,8295738284802350148030596496154642),(716,139104932995265),(718,1135043461982617785),(719,9298276039463032750258),(731,38690238458687543006732320),(733,38690238463192242145927225),(734,8412584586908913606795),(741,4722911477255342088271),(757,4612235521361185701980),(758,1103452285839556716),(768,2596452991836997541228885225709590),(780,14351864145614343323654),(781,68727060914268),(782,14499438098204019736582),(783,14499591230488700059682),(784,131949650640955),(785,14942159955973048975366),(786,15089733908562725388294),(787,7896075760540889260118),(788,1094492919233421465),(789,8855274904080005603375),(790,14647165183078376472610),(791,1139547609419407541),(792,9298028306845622304814),(793,1121523865061171369),(794,1139547611231617208),(796,3350823),(798,563008781253206045),(800,1026940026280878283),(801,963869287847886934),(802,68915671624569631903293579),(804,80273610948710),(805,1121529362552316105),(806,67074169126941),(807,3318091),(809,15052993570294320398402),(810,1089951383434608754),(811,4169256924873861890073),(812,65288783476248604570755208),(813,1080944184179867760),(814,927841582420713487),(815,1360500642486940681195683245894506461473751058),(818,62871706699349633019265160),(819,702641815480746012),(820,1116972981198831736),(821,118761685434439),(822,576527277119430688),(823,9150553451042148909206),(825,1053922586415644778),(826,125903880405126),(827,1917155),(830,1859759),(831,4243165518152532975645),(836,136355549028417),(849,684627416971264024),(850,1026942225639629000),(854,106115020226720),(867,16645005533),(873,544971292731129894),(885,1094477525197996179),(886,4722659247085215547417),(888,819735405792378934),(890,837749804301860922),(892,864771402066083904),(893,47832447057946),(895,927821796849270862),(896,16913350779),(897,14315123807345938333762),(899,80273610948698),(901,869293695404310624),(902,50583642390587),(904,47832715468825),(906,436892598523895825),(908,563003285842886688),(910,48384350666807),(912,1135041812513890484),(914,1135006073687965820),(915,1026942225236975816),(916,623997044361371742119478616244),(917,136904768422069),(920,16174006318),(924,4722803383716721393693),(926,116009685147786),(927,972895730904776839),(937,14362787959),(984,4464621029226963206169),(1062,783705507583754289),(1063,8855301942176215605295),(1064,508960089509019718),(1065,1026942225639678146),(1066,138550679920694),(1067,4353895526037841174575),(1068,136347026006112),(1069,136349643227225),(1070,423388396711575574),(1071,9150422796067836272662),(1072,1117024659184681049),(1073,102261024579611),(1075,8412692696941886718105),(1076,128655343706214),(1077,576514084523606048),(1078,53332220182593),(1079,576525629798441019),(1080,1080943082252017745),(1081,6752310067380087865478),(1082,576527830633734238),(1083,6899901992032109551670),(1084,752166015937077346),(1085,837771247731761298),(1086,8412670175645416308881),(1087,463901001410535466),(1088,94011465785382),(1089,15369650290),(1090,1080949679992873053),(1091,8412683683694915035271),(1092,13825851438),(1093,14362288247),(1094,16644751479),(1095,50031738748942),(1096,136353804632183),(1097,16644489335),(1098,95),(1099,481917598943272974),(1100,12886081569),(1101,8965991420966902775942),(1102,508942495175229478),(1103,118211527385238),(1104,38690090871220856651710520),(1105,423368603690278926),(1106,1080959577744744497),(1107,725165861937872960),(1108,1121523864993988761),(1109,1139547611231568050),(1110,64684283546847403920375894),(1111,1085473625417785504),(1112,105563317870616),(1113,16912957563),(1114,105565599572026),(1115,16913006721),(1116,12885958746),(1117,707150362641645626),(1118,1134987379708313724),(1119,80273610948704),(1120,76169447916704787734986908),(1121,68725584314397),(1122,73446966471074878052851771),(1123,16980418780),(1124,623996741834687864639369175087),(1125,9150548936445525671993),(1126,1135024766056366199),(1127,1121530462063755417),(1128,9187573042176412975271),(1129,1116998272918749241),(1130,1053959973032124502),(1131,4722929496602459250717),(1132,133606032556210),(1133,16309330098),(1134,2810224688525493012300284910544418710242443296),(1135,14430003350),(1136,74960485185556822413262912),(1137,136351656632416),(1138,1139547611231699122),(1139,136352327803005),(1140,3948067152569081397327),(1141,1139547611231748312),(1142,136352327802993),(1143,16913465473),(1144,16644964481),(1145,16644571265),(1146,136351656714294),(1147,117660227911766),(1148,576529479699947614),(1149,783706608773414958),(1150,10469769243),(1151,16644055142),(1152,16309330130),(1153,50031738748950),(1154,95668787273862),(1155,16242098295),(1156,102265051201563),(1157,16711983288),(1158,842274297670213779),(1159,563016481458626601),(1160,16912711773),(1161,549497982371094554),(1162,63225878470682),(1163,100061598310439),(1164,36876591452328370553446455),(1165,6604483882421530288226),(1166,65289669010057027776749704),(1167,481917598876090382),(1168,16617195854582279560451134473835200518),(1169,36574359938868021761269815),(1170,9150639008432972570679),(1171,100615380688935),(1172,950361788171845811),(1173,7600896279579227062294),(1174,1026919682631073959),(1175,9150639005139001606187),(1176,4612122919273658318877),(1177,463901001343385614),(1178,463901001410535438),(1179,4722911454162376327200),(1180,4243215040154167599151),(1181,1139544862318485724),(1182,79171280035855),(1183,7785075503138874343474),(1184,1103501219409182857),(1185,38690090871215907775381529),(1186,1080943079768596527),(1187,8633508604499112353830),(1188,9298212957725321977899),(1189,576529479498522718),(1190,936862535503896711),(1191,972895728220422279),(1192,576525630670856271),(1193,968389382498336903),(1194,119311374540934),(1195,1121529911972421813),(1196,128655075270710),(1197,5111783788315420822728589188989128),(1198,136355683942519),(1199,806211407468380186),(1200,8596714219736106721327),(1201,463036122690466711801891700758),(1202,9187577558973133029576),(1203,1121515066820534441),(1204,101716503879814),(1205,824256600021844102),(1206,102266796662930),(1207,133055471313042),(1208,16107184193),(1209,9298280542513307254996),(1210,40377896820013243709394736621514317862),(1211,1094477526070509718),(1212,508932598966394894),(1213,1094477526070542490),(1214,106115221528736),(1215,1103452285839556700),(1216,139104060383445),(1217,896278454763905098),(1219,1121502422369714342),(1220,133605831188693),(1221,67624327643168),(1222,4538335941879778246681),(1223,1121530462063894697),(1224,101713416036384),(1225,819750799357165583),(1226,131957099815024),(1227,8154384215269987958920),(1228,1121530462130938039),(1229,85218459648022),(1230,47830702178329),(1231,1094498968359362743),(1232,100616656593031),(1233,68727597850718),(1234,68727396376667),(1235,534855084556336815274632355976),(1236,837771247530205330),(1237,101713214709792),(1238,66524816015392),(1239,549504033309311041),(1240,4722803383716721393689),(1241,133606837731506),(1242,5030547651691853797018091156865056),(1243,423388948615217211),(1244,37783101264018667076845585),(1245,481935743771074589),(1246,4501487493027436552234),(1247,43432856993809),(1248,423370802713567254),(1249,11678310537),(1250,702645114417455128),(1251,4612167956919938048026),(1252,1099011914909311159),(1253,133604756594739),(1254,423388394899611670),(1255,3579091732100301332494),(1256,436900846203650065),(1257,423381797829787665),(1258,968389380350853254),(1259,70376663900251),(1260,4612235510914348630090),(1261,61057026490673648194666635),(1262,8966176068551893532811),(1263,4746460219716524451976090560987168),(1264,1022435325195247754),(1265,869295894494970001),(1266,75263602093177718186983494),(1267,9187347846252058755240),(1268,97318457368710),(1269,38690238463189494440665179),(1270,38690238350587407785787421),(1271,4612122917624928018464),(1272,576529479699775547),(1273,128651115626587),(1274,55616491349509745386070151),(1275,29319919523416563847004189),(1276,1085473625417654417),(1277,544999334170386520),(1278,53330676482073),(1279,78621389881366),(1280,534855082268661278025188073498),(1281,3468402267055859392541),(1282,576527829425700951),(1283,576529479699775579),(1284,1974318),(1285,47832447057934),(1286,4722929499351238410332),(1287,549489186278096925),(1288,118761685926023),(1289,38689205319407381657427993),(1290,563012080190742560),(1291,38689205319407381657427997),(1292,131957033336999),(1293,1121530461929537689),(1294,7969961829224957935810),(1295,9039481125597648617564),(1296,76171477324280667164786862),(1297,4722803383716721328145),(1298,828762948696916136),(1299,38689795628729639025442895),(1300,4501428942933745877051),(1301,616549754653358691810852618290),(1302,70377133752411),(1303,4243215057748501389391),(1304,121509726724252),(1305,869295345343209638),(1306,623997044361407790157951041703),(1307,950360688727310483),(1308,1121529913046130869),(1309,1121502422369616022),(1310,1116992773347090489),(1311,1094493471136735379),(1312,1139547611231781084),(1313,38689205319406831364472861),(1315,75264598406563314047271062),(1316,4501487489176998133807),(1317,37782879889577884168896591),(1318,14351864159359312551942),(1319,62870046267194771252543623),(1320,423381798836502554),(1321,74961333870937287085834423),(1322,563014832191529054),(1323,576522879072854048),(1324,9298276039463033012434),(1325,62127709175825),(1326,66524815818777),(1327,601692661014597149105536589850),(1328,8006463442074871758880),(1330,3579091739248066830368),(1331,4722875442959758254112),(1332,36876185524866912287866959),(1333,53328461643798),(1334,122105197422654854925770786),(1335,4501442453732627988506),(1336,563014832325640257),(1337,576527828821663799),(1338,409860003361636369),(1339,576523981135003707),(1340,116010759078035),(1341,601703543523950734228715659398),(1342,8633918497494601515146),(1343,70376932302903),(1344,102816485294234),(1345,76169411027718040785748122),(1346,819754099772031030),(1347,133605831123122),(1348,66526963572761),(1349,3468379731462717677593),(1350,9335151511563212128460),(1351,14564352151),(1352,133056611958907),(1353,7785075489943124000794),(1354,134156726722611),(1355,576527830633660471),(1356,576525630670880827),(1357,828762948696940713),(1358,133605831155925),(1359,3468402267056396263453),(1360,576525631207751771),(1361,83019436392474),(1362,423388394899611662),(1363,576525631207858270),(1364,576525631207751739),(1365,3948026620171965292614),(1367,576496489585704977),(1368,563003284097720337),(1369,508960090381475872),(1370,3579091739248066830365),(1371,53330676416544),(1372,63775338472162517446254671),(1373,3579091739248066830361),(1374,7785075489943191248970),(1375,70427898814747242860322966),(1376,6863008500583537836054),(1377,119311374639250),(1378,9039994585989189886150),(1379,824258249557745814),(1380,38689795628729638756933664),(1381,76473192009122789901680778),(1382,138555110105300),(1383,972895730502123655),(1384,1139544862318362829),(1385,16644980855),(1386,9187505488733838868674),(1387,16443654365),(1388,1121502421899804825),(1389,549497982371094557),(1390,5111783787408652459349597444489384),(1391,869291496448458905),(1392,1121523865061171353),(1393,76473745650139080577949864),(1394,842273746773524627),(1395,1121529912375042229),(1396,138554908754132),(1397,1121523865061089449),(1398,65288746528717261354746001),(1399,626472924476619776797459628070),(1400,869287647553724561),(1401,62871485144761566481203340),(1402,869294794916208694),(1403,8006323828837021392928),(1404,70427603630808318149271692),(1405,1121529913046163637),(1406,1089973376754573478),(1407,3948026620722459303962),(1408,9150454357004389654647),(1409,50029926785038),(1410,8006855301971831169081),(1411,7933036814230610911367),(1412,55617339633968676138647566),(1414,4501487493026295537711),(1415,1135012671227568284),(1417,873796744135131270),(1418,8966135548799832473746),(1419,138550948364315),(1420,968389382431228038),(1421,684600475714592801),(1422,1053944573828915243),(1423,13892403296),(1424,968391031765778567),(1425,73146875099734884410867846),(1426,15369437304),(1427,128107534688406),(1428,106114214731921),(1429,549497982371119151),(1430,100062000963623),(1431,36876591452328371157786674),(1432,9335174031210079281335),(1433,9335174031210683580598),(1434,563014832191422523),(1435,113259361722383),(1436,508960090113040416),(1437,1080932637562568736),(1438,423381798836502550),(1439,55011733035061281728880672),(1440,62126769430560),(1441,508942495175196686),(1442,48384350765111),(1443,1099011914909556950),(1444,1135039056150757441),(1445,927827290380263451),(1446,927843788289327131),(1447,1080966175620202523),(1448,1121530463204548777),(1449,117659958960218),(1450,927847080649941007),(1451,1089970077414260850),(1452,8412584591307564245127),(1453,564559297937638673671957897362),(1454,837768498281513018),(1455,98967590600794),(1456,133606032556246),(1457,864790096045736000),(1458,8966135552648190288023),(1459,105564861186112),(1460,36876480731324934110437418),(1461,121510397894802),(1462,16241836151),(1463,833262149740863630),(1464,1080977169931051089),(1465,138548934877277),(1466,594269251760900024081905549337),(1467,1099011912761753775),(1468,9150287705671201398812),(1469,1116976276981891161),(1470,41210936157724785453141242400406364192),(1471,8966086007002491936902),(1472,9298276008122253246514),(1473,968374537145409671),(1474,76168082596386720312918048),(1475,1974499),(1476,1121502421899878560),(1477,7969961829223346929810),(1478,1121530463741477031),(1479,549504032235569217),(1480,436899747295928345),(1481,8892393620597372297385),(1482,302093037140544497380322107442),(1483,517971138665267270),(1484,73147982048515389874880712),(1485,9187505488733570433170),(1487,128106997809320),(1488,9150422813659485626426),(1489,1121523865061171383),(1490,9298212923638247186507),(1491,869295345208991904),(1492,869295345141883040),(1493,1089987120784113843),(1494,134704335896755),(1495,128107131822248),(1496,1103483076057931942),(1497,6752183951195412414550),(1498,8597155634079757615298),(1499,8929061902373466046630),(1500,5111783787408652459347397817204886),(1501,35667112144808293027143702),(1502,1117025757085778014),(1503,136904567341208),(1504,68723839205408),(1505,517963990832963606),(1506,1425454),(1507,576523981403512926),(1508,563017031415988289),(1509,4501523517975896342554),(1510,4722803382617142591520),(1511,508942495779250208),(1512,138548935098401),(1513,73146875099735434166681735),(1514,70729023428980979499384970),(1515,41875550106086947063842642368355754016),(1516,7600761199081552486428),(1517,968387179649744979),(1518,73146875086226835918618791),(1519,7969961827025531617414),(1520,101167351849095),(1521,1094498966211616915),(1522,68915892917942872001626246),(1523,9187577558970179969174),(1524,1135043453861634153),(1525,73146875104243433854083241),(1526,927820695659610193),(1527,76171514204273959291510953),(1528,1116991675178483832),(1529,1049431082355728518),(1530,968375087236792473),(1531,995354347628519453),(1532,76171477315281164759933111),(1533,16241336439),(1534,1117025764601946224),(1535,8965959894120512495790),(1536,10470252679),(1537,124806650757288),(1538,8412557571359201657000),(1539,9150675060325105008734),(1540,8412526040113757872262),(1541,1135041812513841332),(1542,1116978477884440669),(1543,4746470121423339370177796216602652),(1544,563012083009724507),(1545,4612194978516896579613),(1546,123615100178949695544115210),(1547,68915671624569631903293594),(1548,896317493198766215),(1549,1094477526137757831),(1550,68915671629080378624761991),(1551,623997043402050974995499638963),(1552,842270998262898835),(1553,968375087236792467),(1554,73450582447309368270971031),(1555,131949382230128),(1556,38690090776634818378260512),(1557,9298280542513306992820),(1558,1121521114201645228),(1559,1094498966815826101),(1560,616567892008974100318041473176),(1561,810742502202212376),(1562,1053941280395296874),(1563,409871000759697425),(1564,1026919682631098536),(1565,1026926829188128907),(1566,927840490828922958),(1567,927841584031326247),(1568,10469466139),(1569,702613222875987982),(1570,4243237584543737667631),(1571,117659959230487),(1572,26391433494545),(1573,1139547611231748280),(1574,113256879095883),(1575,58827831853082),(1576,4464548966684787605536),(1577,6862873409089941487648),(1579,98967590600800),(1580,7933045820878902190230),(1581,9663946777),(1583,98967590600806),(1584,6862891436130552897568),(1585,8633724777281158995983),(1586,43435675926542),(1587,576522879072927791),(1588,463918595677175822),(1589,36574359938862522055385113),(1590,70373106712601),(1591,1121498024188764299),(1592,113256140496911),(1593,43433930907686),(1594,702614324736426006),(1595,9298248954636101484638),(1596,423364205643743249),(1597,8590934134),(1598,16711983320),(1599,70725628845217064331894798),(1600,4868293345967603203088656224075916),(1601,83569729347617),(1602,138555110088899),(1603,1099011913835569335),(1604,124806113878154),(1605,3800452665383265624078),(1607,123315045737123898500644930),(1608,828762947891437703),(1609,133057014063216),(1610,833228057832972320),(1611,138552827404374),(1612,1094498966614499475),(1613,1135009369000509454),(1614,8965946382771740328104),(1615,117659489091670),(1616,531476438915244054),(1617,72544182730539139542409248),(1618,2434136767347830231678982132613144),(1619,1094498968627724434),(1620,508960088569274400),(1621,5111677294942458954617172114767904),(1622,66498483964537087903039633),(1623,1121529912375124149),(1624,68723436568605),(1625,43433863757862),(1626,623997044361407790157951033511),(1627,64684246671374755394920582),(1628,508942495779258400),(1629,63225878470685),(1631,4464575972337149952047),(1632,4612235521361185693788),(1633,551288010367875723304795123988209699241990),(1634,113262180917326),(1635,977343248056573984),(1636,62266764043555723469389846),(1637,316941969976562748142406336526),(1638,133054732361806),(1639,131950053400672),(1640,626472924476817994559859818664),(1641,12214788183),(1642,553978491985723417),(1643,9298028310144627318929),(1644,9187577548526832779416),(1645,73450139590326567721877656),(1646,1139547609419391129),(1647,9150675002046895030366),(1648,9335174031210079502548),(1649,76473745663667471444754604),(1650,133056611442779),(1651,95792116514230934564692798379218934797241341391749126),(1652,8855256872091256094734),(1653,594273483849931492667354185760),(1654,128656685883470),(1655,1053955571093258336),(1656,114905475383361),(1657,1090003059474301035),(1658,7158165463545855164550),(1659,8412544060560386654376),(1660,7600923328665922953231),(1661,1139536614034866332),(1662,128658229387379),(1663,563006584780447799),(1664,4722929486155488034848),(1665,9335174031210079256727),(1666,1134986277444886544),(1667,409870999954391069),(1668,7600923335262992719904),(1669,131951865233435),(1670,8412557569709464420506),(1671,9150512887853136338976),(1672,117660630130774),(1673,36573585135081779997442065),(1674,316941969976585272188394233888),(1675,510087516992257503336004321304),(1676,55617339633985718636109856),(1677,62266542601562044521250838),(1678,1135009369269649502),(1679,409860004838113297),(1680,1053944575976980574),(1681,9298086797558168289312),(1683,453131393819343972443988688910),(1684,432388998896672800),(1685,7600923351755667136544),(1686,16242262139),(1688,1135040155595227230),(1689,9335079424827954888843),(1690,55617266144289887205113992),(1691,9335079428127026733224),(1692,74961001415147364190380064),(1693,62870046285209169762017416),(1694,8255176763),(1695,941311152100073486),(1696,576527830633676894),(1697,70728875638824266594115638),(1698,1121529912375025817),(1699,1134963187700703323),(1700,36574359943371621388525623),(1701,13087326310),(1702,138554572234864),(1703,8855491110951476633678),(1704,9150512902143969075257),(1705,4169401059855294529565),(1706,8412526040113757782044),(1707,1080962878159519856),(1708,7600761173241754034209),(1709,1010189298781447905144931418178),(1710,9003105606937009922230),(1711,9335174031211085889705),(1712,105561371533376),(1713,1121529913448792245),(1714,105561371598912),(1715,864776896872185889),(1716,42041764470132728840346716875014922272),(1717,131953878589552),(1718,481938492550144029),(1719,12214788211),(1720,3948067145970132377647),(1721,837755299107913761),(1722,8633913994994351669371),(1723,1089999767046414422),(1724,927820691297132582),(1725,8929278076251399962718),(1726,138550948733084),(1727,9335174031211018780839),(1728,55011880658555117379379254),(1729,8633945489401927565418),(1730,508965587872505873),(1731,73450656274817509529845928),(1732,62266542601563696943284271),(1733,1116992771736944734),(1734,139103456207016),(1735,136351656632410),(1736,9335106449725193519227),(1737,1117021362931589240),(1738,85771571437601),(1740,136355146326136),(1741,15704481894),(1742,133605830860978),(1743,623994323983012574695881670734),(1746,837748702038147105),(1748,138554572284001),(1749,8855491099955487432747),(1750,5111781310920568771522882997321753),(1751,927843781712404495),(1752,41875550155616336695268997042327437344),(1753,128650847346794),(1754,8855364976073895190575),(1755,837755296490455054),(1757,136351925067834),(1758,9297996781647895527547),(1760,138548129783824),(1761,8389615718),(1762,648571128201347098),(1763,9335174031208804188328),(1764,72542412068313880431288347),(1765,8006715690937836904601),(1766,436900844055740433),(1768,436899195593605137),(1769,8855301930079440609313),(1770,16241868923),(1771,105563317608481),(1772,85772108308513),(1774,102264782938136),(1775,100065759649816),(1776,102266796204086),(1777,4612194978517702271008),(1778,529900603356744319703963787296),(1780,9150675049326096367710),(1781,9150512885652569923662),(1782,579412160077772626948327915614),(1788,9298086840441269624910),(1789,7896017206049890050167),(1790,1121502421430018193),(1793,76171513983567890065268905),(1795,8854874055128015036448),(1796,62265435774399626764214304),(1797,5030631855189759344536765025976352),(1798,83572548182049),(1799,1085473625350676640),(1800,14362271834),(1801,72542633163501801642131488),(1802,8855364976074700480550),(1803,864726316786909206),(1804,3894539592218068549116304753426457),(1806,6789212565475876470904),(1808,869289297358069850),(1809,626472924476808980763803721880),(1811,927843783054458902),(1812,623997042553383650165452513425),(1813,74960263689502904432197654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577348,get4 s2577348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b421e81ad0659 0x1342308ba315ce 0xdac2a6851d0aa6 0xc6c2768728809b) (w 0x242c51a8bb6887b 0x96c082899889db 0x13b40d782991772 0x8641b5854d009a)) (q (w 0x97465884ac809b 0x1aa43628cd7144a 0x14fe1458a24895b 0x93c1248287065a) (w 0x134256818d15b2 0x13601982191216 0x1b0c35d85db10e9 0xa1e01986a90d8a))) (q (q (w 0xac401880bf1645 0x3ac5fa845d08b6 0x1a0c261868c8abb 0x22340b986990d3e) (w 0x75415880eb19d6 0x8642a9825b067e 0x130e2a6804d050e 0x117c15883791209)) (q (w 0x130a1bcc0eb18b2 0x130e02682870312 0xeb41e9852900c5 0x5041bf839b06ce) (w 0x3ac58980c90296 0xac415680b10236 0x26840f081d503be 0xcfc20780910362)))) (q (q (q (w 0x11840c4855304b6 0x8642a682870986 0x2df2058c04d190a 0x153402685531b2a) (w 0xc448240b18162 0x52e22e82b10283 0xac420f81d9134d 0xcfa1bfc0eb08b6)) (q (w 0xc6c12d84c397d6 0x36545eb45298312 0x153402682870a52 0x14922b7c0b10432) (w 0x14a46ca842b08ce 0x2c42b784610aba 0x13414382190a9a 0x1b9c03983a88163))) (q (q (w 0xa1a1d4c7830d3a 0x21d440c4287809a 0x36f45128bf10126 0xc7c18d833f049e) (w 0xcb2215c219031a 0xcfc4be824f193a 0x13410c842b0a4b 0x1360588287031a)) (q (w 0x10ae5128bdd176d 0x14a60c6831b13c6 0x35f4512828b0855 0xa1c02685290abb) (w 0xdaa026c0b10432 0x2c60198219095a 0x974140831f074d 0x864512826f0503))))) (q (q (q (q (w 0x2cac34b42878896 0x33412e8dcd0d06 0xcfc0ea82b1055a 0xa1e14381890896) (w 0xcfc12782811449 0xa1c0c482190636 0xa06058804d0896 0x1dec41b8cb10dbd)) (q (w 0xde45d685d0850f 0x11a21b5ca250902 0x134225836b140a 0x974143826f0162) (w 0xdae1408219144a 0x112c1b588751701 0x289412e8287009a 0xa046be82810432))) (q (q (w 0x112c21e8bbc8503 0x13614080b1009a 0x13414082190ab9 0x168c50386b2809b) (w 0xb4c36286c30d76 0x136019804d05a2 0x168c63d40b18646 0x1af435d85e50503)) (q (w 0x1342cc86c30a9a 0xac2143c0330d52 0x1342c78b8d1ad2 0xa1e14380b11bb2) (w 0xdae36185a30d75 0x345a143c033050e 0xcc0588dd90aa6 0xde454c86bc86f3)))) (q (q (q (w 0xcc354828706f3 0x7bc2a986bc850f 0x97404182ff0d5e 0x56406682af02b6) (w 0x2c4350811f1bb2 0x1aa414386c10bc2 0xb4c1b542878066 0x1aa41bc8033050e)) (q (w 0x372c56c42878066 0xb4431a83d71afe 0x15342a98d0f05ff 0x1f7438a869c86d7) (w 0x27e42a787830dce 0x2fd21bcc2d10b32 0xdac497888d12be 0x1b9c08f85ff0432))) (q (q (w 0xb441bc82ff0f06 0xde417f86e702d2 0xde66c9860286d7 0x1f721d3c5990a9a) (w 0x1b9c0b4855314a2 0x1e0c373811f06f2 0x2c41b583a705fe 0x1b5a17fc04d050e)) (q (w 0x1344665846106fe 0x2d3436e8bd91aaa 0x36540ad8d95023e 0x365459b85951b6e) (w 0x27e41908b870a9e 0x13414382d10162 0x2c0c3fd436b85fe 0x154c36f87d50106)))))) (q (q (q (q (q (w 0x7bc4af43798b46 0x24244178bf5074f 0x2c41bc888b0ef6 0x168c2ff828705a2) (w 0x5a436f437985fe 0xbfc05885a306f2 0xc741278c3c86f3 0x33ac0c6833f12fa)) (q (w 0x25f41278092887b 0xfcc0c68821067e 0xabc13784e116e2 0x2c421e8d1b019a) (w 0xdac026828705a2 0x10f42338de4887b 0x10f62a982ff0162 0x44412780351209))) (q (q (w 0x2cc5be818d067e 0x2fd41588c59083e 0x10f4168821901d6 0x16d414380b10aa6) (w 0xde4690836b05fe 0xbfe1278d548167 0xcfc4be86dd063a 0xdae0b081691b2a)) (q (w 0xb44058804d0166 0x27e41d440b3850e 0xeca1bcc2d10b32 0xb4456989070902) (w 0xc740ea8e1c8753 0x87a1d9c33f12fa 0x63459b815b1b92 0xabc15881bb0766)))) (q (q (q (w 0xde41688d1b019a 0x154c02680b1050e 0xa1c05983a91af6 0x160a1bcc219009a) (w 0xdac05983791baa 0xa1c16880b1009a 0x2342058c30d009b 0xabc66d8677184a)) (q (w 0x9dc29988dd0616 0x252c36040b385a6 0x1b1436186bb0166 0x2ce02680330432) (w 0x2e8c0fe85531a1d 0xabc0ed833f020a 0x9dc299829717fe 0x2cc168830d0432))) (q (q (w 0x241c6984287809a 0x6bc51a82b101d6 0x864485826d15ba 0x212a136c04d05a2) (w 0x2cc143826d19be 0x9b61868dd88167 0xc241858e031aa9 0xb44186890b15b2)) (q (w 0xa1c18686e6850f 0x2cc0b0816904da 0x7f461940b3809a 0xa1e13b83090616) (w 0xa1a1b5c8f90d81 0x13410c836b11ba 0x1aec2d186c50b6a 0x3762019c0b30066))))) (q (q (q (q (w 0x33aa019c0330162 0x15340c68db108ce 0xabc0fe833f0aa6 0x86413b829717fe) (w 0xb4418680b30b6a 0x2ef4058c04d0066 0x2c413480b30b6a 0x2ce0c689e28163)) (q (w 0x3652143c6dd1aa9 0xdae02680b1061a 0xcfc184830b05fd 0x5a417fc30d0dba) (w 0xb44058816106d6 0x132019c04d0066 0x2062019c033061e 0x186c3ff404d8b46))) (q (q (w 0x20c42d787ec8163 0x1b7c2d786d686d7 0xea6225860286f3 0x2fca1d9c5a31079) (w 0x864427443d83ce 0x12b61728b0088d3 0x64a192c3190649 0x133c64545298c4e)) (q (w 0x15762658aaa899f 0x26f22b7c30f1b21 0x13044dc45838bc6 0x19462d38d488c4f) (w 0x17c2338c59917dd 0x169c06b46938bb6 0x1bf62f28b2a81af 0x31e238ac171155d)))) (q (q (q (w 0x178c524473b82e2 0x13c627885368fcb 0x170217fc18d05fd 0x132463f45378c1e) (w 0x1fbe26089cc8993 0xa32269c4d31679 0x168c2e1428d8982 0x1ca616987289077)) (q (w 0x16da427c90b1469 0x242c65a45b78bfa 0x3ee0b580fa90cb 0xb0a462c4c11189) (w 0x130420d42c38c2a 0x13062658afe8837 0x1fba265c611126d 0x5a458147ef82d2))) (q (q (w 0x231630488c491bb 0x34c220dc1690835 0x139432448f995a6 0x2d745548b569213) (w 0x1dbc03b89ce9297 0x37ec5f8495f8d06 0x8361068206930b 0x31624d3c24f174d)) (q (w 0x26e619e82af1756 0x1bf417d81230dc1 0x273e298880c939b 0x133a4f1c5090ac9) (w 0x2fb44058a0580ee 0x31da51ac5530f9e 0x1b6a522c03312ba 0x35408f86b5114e))))))) (q (q (q (q (q (q (w 0x133626687fe9493 0x31d4039818b0d21 0x58435a80d502ba 0x1dd2528c0330fc6) (w 0xabc0ad8277023e 0x1cc531c15d019a 0x63445386910db6 0xcc1988a5105a2)) (q (w 0x229e1878a4502c2 0x62c35a80d518e9 0x29240ad4a45831a 0x1a42524c16102ba) (w 0x1dd45248073148a 0xcc19887e3114e 0x179435448a782c2 0x179c3474a518d7a))) (q (q (w 0xcc63b4a998d06 0x2044553880c9553 0x1f8c3488a350066 0x229c5548599101e) (w 0x1f8c0b08a450066 0x41466d4a358066 0x14cc157830b11a2 0x2922522c2d304ee)) (q (w 0x1f8c198869100e6 0x229c51a8a450eea 0x1b6a524c0330432 0x6340c586b51516) (w 0x86452287751492 0x229c51a87e302c2 0x16bc40548a78066 0x229e01987e3114e)))) (q (q (q (w 0x1a5a51ac34d0af1 0x29160f78dab0466 0x37a24a1cbe91285 0x5ac33d4a4984d2) (w 0x2a2e18d8bf08cf7 0x19ee4e281630cf5 0x3874003800d0509 0x16d41848e030372)) (q (w 0x6e610982d31216 0xa160d781e10e51 0x2edc003801117c9 0x242c10c853f065a) (w 0xcfc14281b90426 0xa1652488a705a6 0x130e187831d0985 0xa1229fc36f0ff5))) (q (q (w 0xc844a588a70986 0x2574142831d061e 0xc3c190894a8987 0xa1418e84c3059e) (w 0xcc62b44c392ba 0x48c5af47298642 0x24b24aec1ef05fa 0xc3c1908bb703aa)) (q (w 0x130c169890b067e 0xa164538285063a 0x130e6ab8b3516b9 0x22865d088a10ef5) (w 0x1b124e2c3f7099d 0x176c3f9884b1286 0x27c442249438c06 0x203437e8774954f))))) (q (q (q (q (w 0xcec5ff83a89553 0x2322555c219050a 0x2aaa556c9850636 0x1dc4e24aab911a) (w 0x1a0c3bd876f15bb 0x1e9257fc7710efe 0x223459a4b019942 0x20dc56e87de9617)) (q (w 0x2bfc58587f30d3e 0x2aac2a988a7134e 0x864142833b17fe 0x229c4d38aff154e) (w 0x154c10c833b17fe 0x2a9e1428aab111a 0x2c242098153089d 0x24041b782fb0106))) (q (q (w 0x24c61e8dbd1032 0x974137852916ba 0x2a9c12d8a250a4a 0x2ffc5558553111a) (w 0x864114833b0426 0xa9a0a9c285114e 0x232219dc2770616 0x1e0a292c985063e)) (q (w 0x250c44687711142 0xcfc19d82d1056a 0xa1444688a702a6 0x21144f8877e9143) (w 0xcfc19d888d1142 0x54e14288a702a6 0xcfc1098aad0751 0x229c70783bd0a9a)))) (q (q (q (w 0xcee10c828502a6 0x229c70783bd0751 0xa140a9854d0432 0x153419d82c90a4a) (w 0x54c4538e0f077a 0x2aa20a9c219050a 0x28cc12e8033061e 0x229c167833f03aa)) (q (w 0x27343fe433b82a6 0xa1a1dec6fd0876 0x15bc5ae8c3512ba 0xcec18783210646) (w 0x1a4219dc153063a 0x202c3e78bed140a 0xcc4d387e3101e 0xcee19d8553114e))) (q (q (w 0xcec292c32118ad 0xcee0a9831d0066 0x383c5c38b611b0d 0x54c18e833b0642) (w 0x37a20a9c285114e 0x119c3ba4285885a 0x155400d433b8ee2 0xa160a982850adf)) (q (w 0x5966ca81650d21 0x13363f684cd0d7d 0x19f43b8c3090b3d 0x112a450c2770036) (w 0x6c30188a78aaa 0xa1444681531142 0x228643a8836850b 0xcfc120823d1515)))))) (q (q (q (q (q (w 0x8f418d8d569193 0x18c24a1c33f0482 0x7f451244c38986 0x19dc13b8bf90aa2) (w 0x170c3c141fd8a9a 0x25762168bbc8c63 0x57404a80f90b85 0x1b6a04ac3f701f6)) (q (w 0x19dc3b840f982c6 0x168c50340fb84ee 0x202c40988150fea 0x12a452f43f78066) (w 0xfdc36487350e8e 0x66c4ee8131023a 0xa9c60d85331846 0x9dc64280fb0616))) (q (q (w 0x294a153c28511f2 0x89a1fbc34906b2 0x9dc3b845c3810a 0xa9c2aa867712ba) (w 0x2edc0ea842a854f 0x90410c84c28d93 0x2b4c1d444c3847a 0xa9c1d44747854e)) (q (w 0x1a4c25487fa8753 0x25762a4801a8ee3 0x202c4c2c4a30ff5 0x168c41b882f0c36) (w 0x33453a49cd8752 0x1a6415787ff0d7e 0x130c123826f0c52 0x130e41885a30efe)))) (q (q (q (w 0x130c00d8033101d 0x6342ab8b708987 0x12c43a0886109be 0x2114407803313da) (w 0x2cea258c6e302c2 0x584258818910c2 0x273442284c3067e 0xa163a382a7050a)) (q (w 0x19e2258cb790db5 0x1b7a261c47507fa 0x14c462f831f0ee2 0x168c41b877b105e) (w 0xb3c16482a70752 0x21d44184285850a 0xa9c22582850753 0x1e0c6068692850b))) (q (q (w 0x212c421883d0a62 0x1a746d684be8d27 0x62440986c31086 0x257225fc1610316) (w 0x12fc19f88c90452 0xc7c5f844bf8f06 0x1a4c25f82c9059e 0xa9c2258285107a)) (q (w 0x2b4c1538522850b 0x112e2ed8d408593 0x12fe17d8a95153d 0x5721d2c1af0749) (w 0xac434180cd02d6 0x2d746d781d5049e 0x168c59a45238d52 0xac40ea8c568d27))))) (q (q (q (q (w 0x112c3ba474181d6 0xa142aa801b0066 0x6c0198815054e 0x204a153c2850aaa) (w 0xa142aa801b0066 0x18f44064285854e 0xcc40a86db0eea 0x33426942a78036)) (q (w 0x1a4468f87f48897 0xa9a31ec18b0eea 0xb2414281fd0a9a 0x6c019863d054f) (w 0x58414282c903fa 0x1f9412e859e8c7b 0xc6c5ae8c3516be 0x18f470782a7063e))) (q (q (w 0x15340fe86770036 0xe920fec2850592 0x15440fe42a7859e 0xa1618781fd850a) (w 0x12cc4dc42c9980e 0x54c164855302c2 0xc7419182850036 0x1b2419f42c983fa)) (q (w 0x12cc167894a8967 0x2b4c190831d0592 0x3482164c28503fa 0x2a6c51244b3850a) (w 0x1d1e12e87e48c7b 0x16fc2c0857b0fea 0x204c40688590b46 0x19dc3ba880f1016)))) (q (q (q (w 0x179c3fd45bf856a 0x26fc34a47718ef6 0x252e12e86fc9193 0x203436d85e515b5) (w 0x257600d80330eea 0x1f3c36d808314c5 0x142c04a49b982c2 0x1aa431586830ede)) (q (w 0x2cdc3c1877f0ef6 0x273659b8c42812b 0x26e204ac553012a 0xc8c19e895d0aa6) (w 0xb24142801b0066 0x93c630433d83fa 0x1aa43668b5d02c6 0x310417d43bd877a))) (q (q (w 0x1d0412e83bc92bb 0xcfc4be83230c7a 0xa1400d81530066 0xcc2df81fd063a) (w 0xcf416482850036 0x93c68c8c3c8593 0x1d041918229012a 0x154c19f897d0066)) (q (w 0x7f419e831d0592 0x256142801b02a6 0x93c6198163050d 0x17fc4ae43bd8cf6) (w 0x97429183bd012a 0x25f4191863d0e82 0xcf418e8033067e 0x54c164855303fa)))))))) (q (q (q (q (q (q (q (w 0x1ca204ac2850036 0x6c04a82cf063a 0x119c62b409583fa 0x35ea0a9c64317e2) (w 0x2542aa888d050a 0x1dd42f088108593 0x1dd45dd876e877b 0x1f5c5dd880c8a47)) (q (w 0x35d2291c5230bca 0xb4419082b1038e 0x148c06680d514a2 0x223427388d510d2) (w 0x1e0a291c6770b2a 0x27fc113433b8676 0x16fe0b082f903d6 0x23542f284671019))) (q (q (w 0x33419d85bf1b26 0x71c51982b104ba 0xb4419081530482 0x19dc2ca852308d6) (w 0x7f416485550aae 0xcfa0a9c095050a 0x15546f642c98482 0xc845d48285111a)) (q (w 0x7f40a9831d012a 0x2542aa84b282a7 0x155c56487d48677 0x148e04a81610967) (w 0x155c29185a31369 0x148e19d809502c2 0x148c40585a31025 0x62c442433b8676)))) (q (q (q (w 0x203c26e84e116e2 0x2540b085570676 0x317c43a8bf08677 0xc741908ba91aea) (w 0x2542aa82850676 0x97449f433b83fa 0x3ac1688bf508b6 0x1dec3be86a909ca)) (q (w 0x13fa291ca910f02 0x270427280cd0cd6 0x118425886c10d7a 0xda40dd85048963) (w 0x3ac168845d0562 0x3344e983728b7f 0x74628845d0772 0x1404261867906d2))) (q (q (w 0x12c4272818b09fe 0x16fc36086bd0d6e 0x584230843f0a16 0x76238846d08ea) (w 0x21c436f8a430ff5 0x7442d818d0312 0xcec23084750a46 0x15545488ad302c2)) (q (w 0x76142809502a6 0x3341b9c9030fe9 0x139427f836908ba 0x202c40688591022) (w 0xcec230801d0eea 0x54c2aa8ad302c2 0x141a00ec285012a 0x104c1b48571124e))))) (q (q (q (q (w 0x15da1dcc45b08ba 0x13941dc80cd01d6 0x211c41e87831026 0x2b4c548801d106a) (w 0x2540a98555050a 0x760b0833b08c2 0x6245fa837f1a6d 0x118440c885b05a2)) (q (w 0xee62aa8d2086ff 0x1b9c0c58a5b0d39 0x1f7440183a11aa6 0xee42d1883d1026) (w 0x742ca855706fe 0x54c2aa8677050a 0x58419d81fd012a 0x355c2ca8840803b))) (q (q (w 0xc8415881c7178e 0x20e443080eb05a2 0x30ca142c6771062 0x2fc423a85a30b7e) (w 0xc845d4870b18be 0x1184142801d063a 0x54c2aa85e90676 0x1f5200ec1fd012a)) (q (w 0x252c15740958aae 0x383c18e852482a7 0xcc00e81fd067a 0x7600e85510036) (w 0x21e20fec2751845 0xd341fb428589c6 0x9e461142d186aa 0xcf628586308677)))) (q (q (q (w 0x3b42be84370cdd 0xdfe2118a3f04f2 0x2f3a1dcc3f3099d 0x196c35183f7858a) (w 0x51c04e44718df2 0x60c35441478142 0xa642cf44b18ed2 0x321413b867d16ee)) (q (w 0x19dc617859e8987 0x25da27fc27713ba 0x29ec280c27710e6 0x1ec2283ca490986) (w 0x141c68e4523858a 0x3b44b54507911a 0x4c45c2452584ea 0x11c6238857189fe))) (q (q (w 0x11d4351899b09fd 0x25ac066801b08e2 0x9dc6eb84c306fe 0x3474283801d11f2) (w 0x1e5c54486ba88e3 0x11c600e84710b46 0x38c486896915c9 0x15de0758bb28a0f)) (q (w 0x5a427f81310d9d 0x33d22dfc1750df2 0x18c664281a117f2 0x154c6d884670ae2) (w 0x13fc0988ca70cee 0x141c07585bf0c62 0x23e413b84c30a02 0x1da2238c471003a)))))) (q (q (q (q (q (w 0x15c63cb87a10d26 0x15c40ba801d1952 0x15c6238801b003a 0x16da337c8750f2d) (w 0x228430185a3130a 0x15c4453866f02ea 0x2692238c01d08e2 0x211441887ff0b46)) (q (w 0x19dc653447188e2 0x34ca33dc9dd0ae3 0xad441d4693862e 0xa343c746b7855e) (w 0x71c5b78532851b 0xc4c18b8057026a 0x1ca613b81ff060e 0xa363c6828d0f39))) (q (q (w 0xa3433dc2770cf5 0xfec03e8920851b 0x5740ac85850942 0x1e3c4fd84dd09a2) (w 0x6c37b87930f0e 0x1e622c2c045019a 0x21d44ee87419ac2 0x1e3a2c2c5850f3a)) (q (w 0x1e0609886cf0fde 0x1aac23a86f90b0a 0x38643c64585819a 0x1e5c2d1858501da) (w 0x359433745858d56 0x375c2c285010f3a 0x1ec618c86ce8b0b 0x38c37c87810519)))) (q (q (q (w 0x1ec2146c0cd01d6 0x1bdc3c987870836 0x106e280879d0f1e 0x106a146c01b051a) (w 0xa34233878d01d6 0x11c400e85850036 0x106e005867a851b 0x161600d8a570519)) (q (w 0x329a33dca570035 0x33f4412478184ee 0x1ec607588ac8f0f 0xa3614681750b09) (w 0x1ffc3f783190dc5 0x2a843ff4585819a 0x161428088410b46 0xa36146883108e2))) (q (q (w 0x21d22c2c5dd1071 0x154c21d483b8bce 0x18941fd8d5a90b3 0x11d406784e109ba) (w 0x1da441d878e90c3 0x3312439c7971077 0x13841f988798aa6 0x16e45e748a18876)) (q (w 0x5d443948ad8c06 0x1e5c00e883a90e7 0x1c1a41dc28d003a 0x44246ac6f50bce) (w 0x20ea47cc0c3030e 0x19ee41d81750cf6 0x25aa41dc5e70f1d 0x116c0c943a7874e))))) (q (q (q (q (w 0x21d2486c46108ce 0x20c4146877f0c42 0x148c6ee428d8cf6 0x18862aa8d2c8a47) (w 0xc1c13b8ad30c06 0x3ac715467b83fe 0x26441584921819a 0x2182282c5050376)) (q (w 0x2186096815901a2 0x317a493c0390019 0xad415881c7064e 0x2fec31485a30672) (w 0x249c04c493f9116 0x1a540328187064e 0x249e40c82290472 0x18a42d18071127e))) (q (q (w 0x1aec447888b17f6 0x128425286df10c2 0x1fec0968aa309ba 0x205c3d9870f008a) (w 0x21434a48618b46 0x1b7c19c8239124e 0x24342098a29094a 0x16e442d80eb0c52)) (q (w 0x36ec2d187fb10c2 0x19bc301888b17f6 0x2d9a430c67b003a 0x1412493c7690bca) (w 0x3774075845d06d2 0x11d40c985ff0ee2 0x1416450846108ce 0x7433d8861124e)))) (q (q (q (w 0x25233dc28d08e2 0x1294628809587e6 0x4c443a86df0ff6 0xdec44f809e90c3) (w 0x8e434a8557030e 0x16e419c81370452 0x64c075845d0c06 0x1344230846710b6)) (q (w 0x21843378875012a 0x15c028828d003a 0x1ca431040958cf6 0x1e5449382398262) (w 0x15544e48ce489a3 0x8e427a84fb0ff2 0x8e428284d08473 0x74238828d012a))) (q (q (w 0x15dc35140958cf6 0xdfc08780c089a3 0x9e42118a3f0676 0x139c076860317f6) (w 0xdfe04a88750c92 0x14161008275060d 0x1c1c2ef87810ca9 0x3dc17645778342)) (q (w 0x134467a81a70356 0x15dc07bc43f05a2 0x71c61c41ab91aa 0x272405c84fb15ca) (w 0xc5c69682d1933e 0x141418383130cee 0x20ec3b444d184ea 0x1adc07185228aef))))))) (q (q (q (q (q (q (w 0x142c6ea82790aee 0x1346268819308ce 0x71c61c82d10f0d 0xc1c1898677062e) (w 0x3b413a850515ca 0x148c2aa843a8a47 0x177416888328b73 0xc4c33b882f062e)) (q (w 0x19be13a8505060e 0x1344337855510d1 0x741bf81ab0b72 0xdfe04a828d08e2) (w 0x1fa2268c8750c91 0x298422d45b99852 0x1fec36f84a50b72 0x2f405a812f10ea))) (q (q (w 0x16e61bf809509a2 0x2f405a890d0965 0x16e443a837f09a2 0x12ce00e828d012a) (w 0x2f4310867d133d 0xacc142857e89a3 0x1dc42ff850b1baa 0x2ec05a80bd09a2)) (q (w 0x2541bf84b30356 0x359a04ac28d003a 0xa1618c81ab82ea 0x1e5a1bfc1750f15) (w 0x16e643a84b382ea 0x16e2337c1750df1 0x249a2dcc095003a 0x15da142c28502ea)))) (q (q (q (w 0xa142dc467b82ea 0xa34238801d012a 0xa1611c8d6a812b 0xa1432d84d11ad5) (w 0x16e601d809a850b 0x16121d4c0950751 0xc1c13b88410aaa 0x33ca2c2cd6b03fe)) (q (w 0xc1c33b883905a2 0x9d42828313062e 0xea42c28d6b0cb6 0xb4604a828d08e2) (w 0x11c416882850751 0x1d1204ac095051a 0x210c00e879f14ae 0x2e3c3cf4285812a))) (q (q (w 0x2b4a146c095003a 0x7fc14682d192f6 0x71c008428d850a 0x1bac4bb829103ea) (w 0x223456980ed03fa 0x20a414686690c06 0x28020fec285012a 0xa3626e84610a8a)) (q (w 0x11da1d4c5570509 0x194c3318625019e 0x11741bd838106a6 0x217c44780cd00fe) (w 0x1f0c38f84e108c2 0x11400e879f104e 0x12841f988350b5e 0xea43ee8ab3093e))))) (q (q (q (q (w 0x7f43c18603111a 0x7f604a88031086 0x71c149810f05d9 0xcec51f82b30182) (w 0x43e07682790846 0x7f433484e7177a 0x7f604a801d050a 0x177c3c1841b108d)) (q (w 0x27da142c8030bce 0xc6428386e708d6 0x17643c1884b0a0a 0x19a44018d990bce) (w 0x7404a879f050a 0x2774423428583fa 0x36642f385df0f06 0x43c21642ed9006))) (q (q (w 0x43e29285050a46 0xcee3c185e71005 0xa141768669021e 0x43e00e809503fa) (w 0x1fc40ac80dd19cd 0xa3441387c30e3e 0x4c43738803094a 0x11408e80951086)) (q (w 0x1d1c4b540dd821e 0x1e0c3a2885f019a 0x1e7c06e8803107a 0x116a0fec095003a) (w 0x217c23080cd1526 0x200c1d083f309c2 0x20f40fe85570fba 0x1e7c06e84e7023a)))) (q (q (q (w 0x2540878843003a 0x1e0c2a98d3883fb 0x15543a242859006 0x25406e81fd050a) (w 0xa3422087f081bb 0x4bc3738803094a 0x25406e8669023a 0x55444741fd821e)) (q (w 0x138442e849f07f6 0x1f0c38f8745051a 0x1184052811d104e 0x139c05a80bd08b6) (w 0x19a43c188031086 0x43c0fe809501ba 0x2b4c33e857e816b 0x2f405d80b50c06))) (q (q (w 0x25408780dd0cd2 0x154c6878744816b 0x212c6cc82390262 0x141a06ec8030bb2) (w 0x1b0c06e866909a2 0x43c2ff87f1091e 0x55604a80b51006 0x37433484d10a49)) (q (w 0x25408780b502aa 0x5d404a80b50676 0x25600e80950f3e 0x109c1ae842f17bd) (w 0x14042a78e08816b 0xc1c18c81ff0036 0x2545de827709fe 0x43e43a87fa81bb)))))) (q (q (q (q (q (w 0x149407b40dd81ba 0x1e745e3879882ab 0x153410341fd8f2e 0x9dc183820f0aa2) (w 0x37606e8095177a 0x1aea05ac0b51631 0x8e606680eb070a 0x2542a782650fa9)) (q (w 0x6c3018dbb0b46 0x37604a855101ba 0xa1613c8a790afd 0x1e12146c54d0129) (w 0x374087433b8e32 0xd4e2a68d2c81bb 0x1b121d4c54d0f31 0x55428387f30c02))) (q (q (w 0x176400e84ff117a 0x2542a88501019a 0x3ac54486bc82ab 0x5542a68acb0836) (w 0x9dc2a885010752 0x5562f18095003a 0x2541fdc54d0875 0x2541a98155085f)) (q (w 0x1534380415581ba 0x3ac52e86b28883 0x11042a68acb0836 0x10bc13b85510a02) (w 0x3740aa878f06a6 0x28da06ec095003a 0x13fc3184155817e 0x1e5c2db88368837)))) (q (q (q (w 0xf41cd442f8b46 0x24840c9403d8a2a 0x2ef21cdc467121a 0x110604a854d1a5a) (w 0x2ffa235c55112d5 0x145401e856504ae 0x1af201ec3d306ce 0x2dec42d8deb0b96)) (q (w 0xf41f584e108ea 0x4d40758a8f08ae 0xc5c2f9854f08d6 0xa64363859f0e52) (w 0x3dc02f80510262 0xd3405e84fb084a 0x9dc4cf89c9150e 0x110406e8095003a))) (q (q (w 0x2234690403d8cee 0xf469040f7807a 0x20bc11c83a684af 0x47412b8dbb0b46) (w 0x43c00d80f701ba 0x1fea01ec03d0876 0x3762d1842f1a8e 0xf604a85510079)) (q (w 0xf205dc0bb17c5 0x60c33c403d851a 0xc642df40f7830a 0x43e0d58dd70a0e) (w 0x43c01e801d10e5 0xf6220803d003a 0x1e3c3cc8b690f15 0x154401e410f8f3a))))) (q (q (q (q (w 0xbb45de403d812a 0x1f720c2c03d0cd2 0x33426982398a9e 0x8e212bc7450a02) (w 0x25412b878304ca 0x1d1400e879f02ea 0x154401e8803030a 0x123c3614185812a)) (q (w 0x1494283888d0fe2 0x34e42a780948473 0x200c11c87830e8a 0x743cf8175030a) (w 0x61604a8551007a 0x254a11ccbf91835 0x95e0028b21084e 0xa3613c84230afd))) (q (q (w 0x1162176c5530ced 0x2e5a1d3c34d0692 0x256c4b2442f89ca 0x1d8465f88308883) (w 0x6c4174890a88d7 0x4c58a42e9836e 0x672238c34f069a 0x169c3af44758406)) (q (w 0xaf615e874a88ef 0x134630686051089 0x20fc3ef84c11009 0x125c05887fc8983) (w 0x1172058c8950982 0x2012015c02b004e 0x138641f87df09b6 0x139e30286071085)))) (q (q (q (w 0x207227fc9bf0d3d 0x28a2282c7d309b6 0x169c4a84507912a 0x1f742d187d48a2b) (w 0x151620985068a47 0x16163a585b10f2d 0x23822dbc89514d1 0x16c44a845bf912a)) (q (w 0x1d5c54b88128c03 0x2034626870c8cc7 0x383462d86b48d6f 0x1c7e1dd8c568dd7) (w 0x1e621bfc37f0f9d 0x1e3a3a3c80d02ea 0x1adc3fa478182ea 0x1f0e0b386d88f0f))) (q (q (w 0x1fa636781630d55 0x280a350c16d0d41 0x225459a4827912a 0x377c0c185849067) (w 0x20ee58d878e8b0b 0x20f242dc89509b9 0x136c3ff447788ee 0x21a60ba8ab290c3)) (q (w 0x12e2439c3a1136d 0x1a42450c35b06ba 0x3de07b86b502fe 0x20da0bfc2511711) (w 0x1e7a46ac7df0c02 0x1e2c3c886851a26 0x99c19a48e1912a 0x12742a28a1c921b))))))))) (q (q (q (q (q (q (q (q (w 0x248645082ef1166 0x225426e85bb0781 0x8ac499890c8783 0x7bc041821d045a) (w 0x1f343fd85511112 0x159c49087f70ffa 0x16ee45b82ef1166 0x1e3c3c584db0f31)) (q (w 0x1d1a2ddc49d0b76 0x16ec1bf849d10e6 0x1e043fa4873912a 0x15342dd8873121b) (w 0x21ce1ec870c8b77 0x116a493c5a31459 0xcc398493f957a 0x26242a28a588e63))) (q (q (w 0xbbc459849d0cee 0x256e493880a8a8b 0x2254398495d9026 0x317c12a86ac8e63) (w 0x1cc457a85b10d2a 0x1d52356c17f063e 0x154400e88891ae2 0x22543fe87cd0ff6)) (q (w 0x159456c8af88e63 0xf3c1e482550316 0x16c43aa496987a2 0x1a3c1fa8a22930b) (w 0x19dc4c484b912d2 0x1fd425e849d0e62 0x18242a688950f9a 0xfd62dd89210fea)))) (q (q (q (w 0xbbc26f88731935 0x2baa2ddc895100a 0x127426047318a26 0xfd4402812d0a9a) (w 0x4b427f87de87eb 0x21ce44a8a4a89ff 0x266e3cf85a30f2d 0x22cc44a84e70c05)) (q (w 0x3724dac3f505de 0x31ec2d1880b0966 0x37627382ef1166 0x3744dbc8c51025) (w 0x108c13e40dd87ea 0x8ce11989349373 0x139c00e88931369 0x37644a80dd07ea))) (q (q (w 0x23260b0818b1191 0x1fec327836d0091 0xfc429a8589034a 0xb0c2f885ef06a2) (w 0x1ea428e849d121e 0x22543e687050fee 0x1ffc27382ef1166 0x168c4da40499006)) (q (w 0x37606e88030ff6 0x6963ea85b10ea1 0xb0e41785b10ebd 0x25921a8c2d917e9) (w 0x182c3cd43f198fa 0x34c1c245358c0e 0x16260b78ab2870b 0x15e42bd82dd1371))))) (q (q (q (q (w 0x1d82327c9990ba2 0x2e22487c8310b62 0x1a024b2c2e312ce 0x26fc4d289678b62) (w 0x5840968dc51192 0x25fc1f848c98316 0xbbc459849d1142 0x24843ff860701ba)) (q (w 0x5d426f40dd87ea 0x212a1fac81507e6 0x248440244d189a2 0xc6c39240dd81ba) (w 0x225426f49219652 0x248618f892089bf 0x15ba350c1670d41 0x273c407497f8462))) (q (q (w 0x26e60c18ab6936b 0x141a4dfc5a31061 0x13724e7c2ef1166 0x104c4e787f50f02) (w 0x22dc230867714b2 0x249c25949cf912a 0x26dc45b895b0e32 0x1534024492788c2)) (q (w 0x12744e789270f1e 0x1372024c0dd086a 0x118435b89279bae 0x1fd24adc895093a) (w 0x256c359878f1576 0x120445b8461093a 0x256e44a80dd0092 0x2f042a6897f101d)))) (q (q (q (w 0x12043c886b502da 0x12044ad8927112a 0x118424e88b70092 0x1c32024c89501ba) (w 0x1f3c40683a1093a 0x28a4bfc7f512b7 0x1a3c12a851b0072 0x131426e87ff02e6)) (q (w 0x6242a287cd1b1e 0x22cc24e8489003a 0xf2445084bd08c2 0x10d425c83d1079e) (w 0x12406e897f0c12 0x1aba2a2c89505de 0x118424e89b79362 0x13724e7c8950c12))) (q (q (w 0x27b624e89690dd6 0xe143b049f1912a 0x22543048a270d7e 0x289c0a48942870b) (w 0x22541698609093a 0x27c41c280330036 0x12f4230849d139e 0x25fc30484350972)) (q (w 0x1aca1c2c8950902 0x151424083851362 0x118424e897f0c12 0xe1644a804901ba) (w 0x1516477895d0fe9 0x250e3e683f30ffd 0x1ffa4aec8931459 0x15344ae87cd098a)))))) (q (q (q (q (q (w 0x23bc00e88930a8a 0x151644a82ef1166 0x20c04f82470035 0x217462d815f00e2) (w 0x4b4464875701a6 0x30dc34848c9912a 0x25fe0b0895d8316 0x37f434886eb186d)) (q (w 0x25fc18d897d18ae 0xf441e488c905a6 0x12043fa87cf0d6a 0x12f425c83850a8a) (w 0x232602480dd086a 0x25fe44a846113d9 0x22544d8c0330add 0x26de44a89b6939f))) (q (q (w 0x1374262816f0d7d 0x16246ef49ed912a 0x26dc4bf89ed121e 0x127423084810c12) (w 0x232430488b3139e 0x10d425e84b90a8a 0xbbc024838501ba 0xb2617082c88093)) (q (w 0x1fea1c2c8611071 0x172c41b4545930a 0x2112430c83f1096 0x20dc2d184c50a9a) (w 0x22cc24e884b09c2 0x12440a87df05de 0x120450986c489c3 0x12743d088b709c2)))) (q (q (q (w 0x374024881508c2 0x16c43b348c9912a 0x36a44b484fe92ff 0x1204362816f0b76) (w 0x205425c88c909c2 0x1243ef8805097a 0x12624e80dd086a 0x1e6a06ec3b3105d)) (q (w 0x6a1d9c8ed0d12 0x221a270c89504ca 0x154427044ff86ee 0x20344ef883c8b77) (w 0x1372344c89512a2 0x221e44a87f516f6 0x280a464cabb0d5d 0x225440686db189a))) (q (q (w 0x1f0e3e1878e91db 0x382a41dc83b110d 0x59c36d4985912a 0x1fd20d5c1ab0f22) (w 0x2dc2bf49b79c0e 0x141a4efc45b162a 0x33224f8c2ef0876 0x3342a8839b10be)) (q (w 0x27c4209845b13be 0x127435b84dd0cee 0xe6e44a88f305de 0x104c22d80eb13bd) (w 0x27de33b89f110bf 0xbbc24e86b71bae 0x168c3fd439b8736 0x10ec1cd880318f6))))) (q (q (q (q (w 0x382a1cdc8f305de 0x225417786b713ee 0x217c6eb49f7893a 0x19dc17786b713e2) (w 0xe6c479849d13ee 0x1ffc3c08ab28d6f 0x1adc3e687f510bf 0x5621cdc49d0736)) (q (w 0x26fc42146b7912a 0x30c0728112937f 0x21be44a886e93ef 0x21724ffc54d0765) (w 0x125c209845b019a 0x217644a812d0bce 0x125e44a85e7092d 0x225440988f31a81))) (q (q (w 0x33435b4a018bce 0x280650087f49407 0x125a502c35b1461 0x15347034497825a) (w 0xe6c24e885d0f9a 0x381c3e6485d9402 0x1360268828940f 0x1b6a509c0ef159d)) (q (w 0x1b62511c895153e 0x180a514c78f02fa 0x5d444a85e71336 0xe6c42e8a0113fe) (w 0xe6e42e8a010f02 0x6c109801f1399 0xb642a883290322 0x21ec14483c907a2)))) (q (q (q (w 0x10542bd84230976 0x18d433b8a1d07e2 0xe6c502858f03ca 0x6ac44a82ef0092) (w 0x15ec21189a8803f 0x12d45938677176a 0x31f431a82ef003e 0x1241cd858f0b9a)) (q (w 0x28142a683f0803f 0x32e4407485d8b1e 0x185c3cd49a98f22 0x33448149cd8c26) (w 0xdce0668373140e 0x1fd24ffc5b10ead 0xc9c6014a01892e 0x375c16f82d91666))) (q (q (w 0x144459383731402 0x2ed4209885d096a 0x31f431a849d003e 0xe6c2c785cd03ca) (w 0x136c6c1401f8092 0x183c401860f0fba 0xc7413e801d0f0e 0x108c2bd855b0bd2)) (q (w 0x7c17786770af2 0xdce44a849d0092 0x116c2be80e504f9 0x200c30687fe8737) (w 0xe6c05b80f08f0f 0xe6e22d8a110afa 0x108c13e86770af5 0xe6e18e82ef0736))))))) (q (q (q (q (q (q (w 0x1e1a42ec6770af1 0x7442e84130a0e 0x12424e83730736 0x2254177801f0876) (w 0x1f3c30787dc86e7 0x315c3078bf08737 0x24bc307880c8a0f 0x2254177801b03de)) (q (w 0xdce363837290bb 0x1fd2437c8f110dd 0x1534449886f1b12 0xbbc1b985550036) (w 0x12400f8323112a 0x28062a688f090df 0x7c1b9886f003a 0x34c35b4373912a))) (q (q (w 0x7946c6864e90df 0xbbc00f83730b1e 0x35643c5401f8092 0x23b40d584dc86e7) (w 0x7c4798461093a 0x285c36c464f912a 0x1534327878f0fea 0x7c230849d11e6)) (q (w 0x25443e7464f912a 0x168c4054a07901a 0x281e4798813140e 0x285e3c58b910d5d) (w 0x118424e8867124d 0x141444a88f3096e 0x7c024849d140e 0x219c41d45058c9e)))) (q (q (q (w 0x141441dc7f90fea 0x193c25b88f30a9a 0x141600f8049093a 0x13143cd817d0dc5) (w 0x193e44a84dd06e6 0x104c4fd89cb05f5 0x203c511880b0246 0x272e2f388130db6)) (q (w 0x281e4df8a270a45 0x12742f389cb0c9e 0x7c28283b308c2 0x2ad436c49cb912a) (w 0x12744e5878f0fea 0x272e44a801f08c2 0x14141d98d411025 0x1e2a511c8950bce))) (q (q (w 0x13746e984c51192 0x232644a83b308c2 0x219c3e984c51041 0x127450348c99192) (w 0x232444a83b308c2 0x7c24e85e71446 0x1244e584b70a0a 0xecc4e584b71076)) (q (w 0x7c024849d0a0a 0x204c2f38d408a0b 0x22544ad854d11e2 0x104c2fa85789077) (w 0x12433b849d13e2 0x1b5426286e28beb 0x7444984dd02d2 0x12742a6889511e2))))) (q (q (q (q (w 0x179c282801f08c2 0x12419185f51076 0x127439c45058a0a 0x200c3fa860f08c2) (w 0x225400f85050db2 0x183c0b788868e73 0x219c35988030fea 0x1fe424e8739096e)) (q (w 0x14162828049003e 0x13641b983f31ba5 0x1ce644a89cd09ba 0xb0c0d28ab90af1) (w 0x12fa41dc8950cee 0x22e426e48878246 0x127423086d902f2 0x232624086b30fea))) (q (q (w 0x256e44a801f0a0a 0x7c28285f51191 0xac43aa48c9912a 0x1fec33b85b11a06) (w 0x13141718c4b03b6 0xc7419087ff16be 0x1f343fa88c90b32 0x10ec02485050bea)) (q (w 0x2ae440e45f585de 0x12d43fc87d31202 0xbbc24e843b0bea 0x7c282847d0092) (w 0x221c36d45f5912a 0x1f4e44a85e70b1e 0x179c5a584bf0da9 0x179c44344bf912a)))) (q (q (q (w 0x153439c4887912a 0x232624084610fa6 0xcc480c5b10d95 0x1b7c3718613098a) (w 0x22542f384bf110e 0x272e1278b88897f 0x16643e984bf0add 0x12fe44a858f1192)) (q (w 0x127402485f512b6 0x381a2b7c01f0a0a 0x1b640bc856f0b32 0x12fc3e687f50d66) (w 0x14142408049093a 0x1e5225fc5f5003e 0x202435c83231576 0x120423e84bf096a))) (q (q (w 0x12400f84610a0a 0x12e200fc895093a 0x294a024c35706b2 0x11c42bc80490b1e) (w 0xd541a6834906b2 0x7e177801f069e 0x239c42586110f41 0x12fe6dd895086ab)) (q (w 0x14164e482771441 0x1e2c3cc89bb0d9d 0x17d635087e88adf 0x1a864bb894f0a01) (w 0x1df43b78bf70ee5 0x31ea3e9c01f0d9a 0x139c26847e98e02 0x139e44a8d8a89a3)))))) (q (q (q (q (q (w 0x232644a84d11b15 0x1d9a437c16310dd 0x1e3a46ac83f11aa 0x279a473c8050c16) (w 0x1b524a7cba30a26 0x6fc340495b9186 0x24cc3a549bb8d2a 0x285a4f8cb550f2e)) (q (w 0x2742503c7cf1bd6 0x238c4a849d1912a 0x1f72471c7cf101a 0xe8423b43c18782) (w 0x1a0223bc9d1134a 0x11dc34b869d0a2a 0xf0647088e30782 0x32aa23bc8950cc5))) (q (q (w 0xf0644a88b70782 0x1d220adc89502b5 0x29f2331c77d0a2a 0x1b410348e19136) (w 0x225449f49d180ca 0x334510c461127f 0x5d43ba4a2389ba 0x172c4054a278ed2)) (q (w 0x1df22e5c80d1026 0x139a518c76f097e 0x19dc28283550e02 0x7c1aa85511462) (w 0x2cf2273c6771312 0x182c3ba81751446 0x1e143b4801b0742 0x7c24e876f0efa)))) (q (q (q (w 0x182e44a85510e02 0x203440586010ead 0x28c60d286029447 0x1252519c895116e) (w 0x298450e4495912a 0xb0c1d084950826 0x28cc51187e9112a 0x228424e88b70e02)) (q (w 0x1d1c300874a8fd3 0xdfc51184b302ea 0x291a3f4c8b70fd2 0x3453e4a33951e) (w 0x28cc3988145062a 0xd8c3f48277133e 0x15443058afb0972 0x19dc4c484bd09ce))) (q (q (w 0x1fec43a880289cf 0x2d7a305c89511ce 0x267c5198731062a 0x2bec53f875504ee) (w 0x1dcc3fd88e70c16 0x12f400f867709ce 0x181425f44e78e02 0x1dbc3be87850f06)) (q (w 0x23bc30144bf803e 0x1c0425f80fb1126 0x257a07dc89509ce 0xe843ba84b912d2) (w 0x22543b7877d0036 0x182e4ff880a897f 0x1fa63e786090fbd 0x19dc4c4830d097d))))) (q (q (q (q (w 0x12f400f855101f6 0xc343b940fb89ce 0x12f4273801f01f6 0x12fe36389c881f7) (w 0x238a273c12f0341 0xd561aa88990782 0x26a21e0c3f31071 0x195a43ac791160a)) (q (w 0x1f643a886af0306 0x139a471c7cf0f16 0xe841e044e78262 0xf0644a83e107be) (w 0xf86098812f0dfd 0x1ad40b68895167d 0x239e47189270f22 0x249e13b8a33133d))) (q (q (w 0x1dbc3be88730f09 0x14146c54873893a 0x61c0448a4e8a0b 0x375c344435586aa) (w 0xd5450388930b96 0x172a1aac6770472 0x224c6cf8861134a 0x12741aa81450836)) (q (w 0x104c439842309a2 0x12f438080fb14b2 0x12e41e883c9003e 0x134428286771312) (w 0x262452c841310e6 0x7c38080fb0cee 0x7c439830d112a 0x262452c8413097a)))) (q (q (q (w 0x295440243558cee 0x200c2d187ff0ffa 0x3ec1aa87fb112a 0x1274434876886ab) (w 0x106e3ba877f0ede 0x141630386010e91 0xc7c5ae81491751 0x141451c80330036)) (q (w 0x1dec30387750836 0x1dbc3be87850efe 0x1e8220dc8950cee 0x672282c5351692) (w 0x1414518453583fe 0x1c0441d45cb912a 0x25444878531143e 0x27b2344c5050e02))) (q (q (w 0x131241dc80d0586 0x20543b388618b62 0x20ec3448837108a 0x141438084610902) (w 0x16dc16189a48d13 0x287446a84131446 0x172c28288a10d12 0x127438080fb06aa)) (q (w 0x1e841fa88448b97 0xc1a1fac8950a0a 0x9dc5c181450a6a 0x19dc14685590a0b) (w 0x3ec1aa841b0b96 0x106c186801f097a 0xd5407d84bd003e 0x106e430875486ab)))))))) (q (q (q (q (q (q (w 0x1fd420d828d0a09 0x1ffc3e68701097a 0xd543b987fb01f6 0x3ec2ac8677003e) (w 0x180a1aac55501f7 0x1e0c30288b31b76 0x106e44a801f0f0a 0x12c63ba84b118a5)) (q (w 0x2324282c54d01f5 0x180e15d89748b97 0x1d9c4258be9037e 0x17646a687a1106e) (w 0x224c268801b0b96 0xd5644a83550a0a 0x172e21884351439 0xc1c188852b0b3d))) (q (q (w 0x1a260b98dc08b3f 0x12f420d830d06a9 0x12f40a2859e86ab 0x321a2cfc27701f6) (w 0xd5241dc4310872 0x22721aac41b0b3e 0xfd220dc7d9187e 0x7ac4f8841b0bde)) (q (w 0xfc42c085730a5a 0x1d821fac8b7143a 0x239a20dc831037e 0x12741fa84610902) (w 0xfd644a801b116e 0x15ce50e857307e1 0x8c42b988810a59 0x17be0c18ab28b3f)))) (q (q (q (w 0x17bc36284810b3d 0x20dc40a8767037e 0x17646a687df0f42 0xd5424e854d07ea) (w 0x155400d83c5079e 0x3ec45085cb0972 0x13143bf43f5912a 0x1d243ba85b10a9a)) (q (w 0x7c3b788b30ef6 0x333c40a44c581f6 0xc34262459f9b52 0x30c21fac4bd07ea) (w 0x10c421c895703ca 0x1414434877e8873 0x12743b787690eea 0x11d429644c5803e))) (q (q (w 0x1a842b98a3f01de 0x14ac0a2897a88eb 0x228425e8475124e 0x15342aa83c5079e) (w 0xd541fa883b0972 0xd56262814581f6 0x26c223acab30efd 0x22543c287750c12)) (q (w 0x7c1fa8355028a 0x153442f414581f6 0x1fd407d87cd093a 0xb847104355828a) (w 0x3854359831f05fe 0x1cd43ff81bf0b12 0x1f3409e85550a9a 0x12741aa87f50ff6))))) (q (q (q (q (w 0x7c3b980fb097a 0xca17fc1450eaa 0x155439a83550c12 0x51440282ff0fea) (w 0x1dea07dc89501f6 0x22d40a2c77d0c02 0x7c3a4876f0ee6 0x1e0c307866285ff)) (q (w 0x7c3b787730eea 0x1dfc309814486ab 0x3ec17f83550b32 0x1dd43a4876f0ee6) (w 0x153423a4145803e 0x1dbc24e876902ea 0xbfe00f8775028a 0x155400d8daf11b9))) (q (q (w 0x7c36687750ee6 0xbfc1918145112a 0x15bc3c7414581f6 0xd56041815a85ff) (w 0x228a1fac89513a5 0x36432f4475912a 0x5641db838708da 0x48444a8c5109ba)) (q (w 0x1f443e687dd0daa 0x180a0acc7cf19da 0xe1e265822913c6 0x1d443ea8c3f06e6) (w 0x23cc3e7878b0fba 0x5f43cc43b79126 0x350c3aa446d8dc2 0x254468386e08973)))) (q (q (q (w 0x1fec0df8386898b 0x6ac17f84c51006 0x154400d83b70972 0xf2424e889311e6) (w 0x19dc20a84bb079e 0x56217fc89501f6 0x10fc3e7875106e6 0x23cc511415991e6)) (q (w 0xdcc4a88ca286e7 0xe1e4db889311e6 0x23cc4a8846d06e5 0x5641c387c31126) (w 0x56624e856705fe 0x1f6217fc0d309a5 0x265a1b9cd51179e 0x11741bd80250056))) (q (q (w 0x193c27985c0870f 0x334054838708c2 0x8b4115846b0546 0x6fc49b822908d2) (w 0x210c418880f0576 0x2a64798893093a 0x2a42148ab31025 0xdcc502801f093a)) (q (w 0x2a40cb87568153 0x12ec00d854d06e6 0x56424e85cb0aaa 0x2a60d58895140a) (w 0x1e2c24e854d1c25 0x56405481ab0f22 0x5660ba88128153 0x5120cbc1750ead)))))) (q (q (q (q (q (w 0x2a607d80a90632 0xdce35e85e30d65 0x3ec0a2830f0151 0xe1e12080928153) (w 0x1f3a1dbc1dd07ad 0x361434843cf942e 0xf5e3fa880d101e 0x312a1e7c3cf0e72)) (q (w 0xf3c0518af903c6 0x12040498191076e 0xd8c1e483d108c2 0x2bec25d83f1062e) (w 0x154433b8b77082a 0x28142c78145093a 0x10e21e7c0fb0152 0x2e4c6254429886a))) (q (q (w 0x19dc47280930a26 0xc4c18b83c90ab2 0xba421484bb0bee 0xf3c07d80a9028a) (w 0x10a66018cd0879f 0x18d40f282df062e 0x5141e7848118fa 0xb7e07d80a90b1e)) (q (w 0xf3e3c880f710e9 0xf3c0bd8a651c25 0x225423088e308d2 0x25c407b8336879f) (w 0x10e639c84690f22 0x10e21e7caf9079d 0xf3c62581e30146 0x12040c8854d076e)))) (q (q (q (w 0xf4460181e508c2 0x12ec18983170792 0x155400d8a050b96 0x2ccc2c78145093a) (w 0x225407d80a905be 0xc6407d8145061e 0xf2054c0fb028a 0x12c20a2c8951426)) (q (w 0x1da4308814508fe 0x1f4c25a87750f06 0x3ec00f849d0ef2 0x22540ae41458152) (w 0x51433b84be82bb 0x59c55241458152 0x1b343b487731b5e 0x7c0a285550036))) (q (q (w 0xb1419e42df912a 0x11842a686a90efe 0x1dec6dd8a1309fe 0x12dc25a8775007a) (w 0x51405480fb05be 0x1e0c3b486110ef2 0x1ada16fc895003e 0x295c407433d8bea)) (q (w 0x1a8407780950f22 0x225444483b30912 0xb5400385008767 0xecc075862917ea) (w 0x12ec1b185550356 0xc5c41d8277140a 0xb7c0a280fb0a9a 0x3ec16f83190152))))) (q (q (q (w 0xb7e3078774828b 0x51444a8783003a 0x514187801f0152 0xaa4472414581f6) (w 0x18d42e68b270cee 0x1f4c25b84b515aa 0x3ec0a2858f0152 0xfc21d9c01f0ef2)) (q (w 0x28140be854d15ee 0x163c24e86cd0eea 0x5141d9801f0ed2 0x2d721d9c89501f6) (w 0x12d456a898f15ce 0x1de42c784b7064e 0x514054801f0766 0x2a3c15743b381f6))) (q (q (w 0x321c18b8c2d0c6a 0xf262c78b3104ee 0x6c5f3867d1a05 0x1dfc3ba86130066) (w 0xf241d982d30b32 0x3ec05481450b1e 0x1cba00dc895003e 0x1ee42aa8d4b197e)) (q (w 0x1bc43c486110a2a 0x240078013133e 0xd3c1a6857f04ba 0xc3425d40a98f8a) (w 0x163c054835706b2 0x1e8c3b680490af2 0x6c1a7834d0f56 0x1b803e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,133605495595214),(14,1116998822741934174),(15,1094496219915993147),(21,118761685377159),(25,7121267441558950232111),(30,74960152927990713460465758),(32,1049431081818857606),(37,4501550551669362401359),(38,16644874359),(41,6494024117452704669832),(72,113261375783055),(73,1026919683100868776),(74,74962256077494797095149662),(86,282270278373146871828672757766),(88,623994323983012571395333439514),(89,869295894494912657),(90,8929192518855072825478),(93,133605830647955),(98,64383048328715367900954771),(107,544983387358937113),(110,136355146293354),(112,118477903405421912725274630),(123,83572547919905),(124,85768349687833),(135,599233708775494825431808868394),(153,102265051635847),(154,8412526040113757782171),(155,12483526811),(156,105558351282222),(160,109413085282471),(163,7674638254518985408648),(165,65289927187904618969759894),(166,61057616845031901366419595),(169,6789226060327477010479),(170,116010826260627),(172,136347495440417),(173,2147696654),(174,2147663886),(178,10470162465),(187,576496490189660185),(189,702645114417979425),(191,1121528811319795872),(194,74960153018066005012521054),(201,117660630597718),(203,100059920646177),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,8855364996965891448886),(210,113261912449102),(211,873791246241448070),(212,873793445264703622),(213,12886179873),(220,9298280515572252205233),(222,47830903496718),(224,9335174031208804188311),(225,10846928735012546469894),(226,10847144912192706764806),(230,1099011914909532372),(231,100066833784966),(242,136905573990569),(249,10994736881380184383498),(254,8929278079549934649408),(258,1053944579064430763),(259,1053937981860438154),(260,128655344099466),(262,1053939631262097546),(281,4169428061659701846030),(284,76171477315281164759916679),(299,1089989321216409735),(301,72542670448848202592682128),(304,12282405030),(306,409871000759820320),(307,2474736252199783321325537279164456),(308,16913416315),(310,869297542621044769),(318,837769598330101906),(319,1089973376620331187),(320,70376932450407),(322,1094498966547316883),(323,810742502202245148),(326,1094498968694874259),(331,8965959894120512471208),(334,4390680905253208326191),(336,544983388030165042),(339,8929093428670369226921),(350,9150449851754151936057),(353,128655075237994),(356,869290946692645017),(360,9150427334306979594359),(367,102263239417914),(372,1121522214183026840),(374,1859791),(383,355814610286411801),(402,139099496489018),(409,1135039051855233072),(413,76169189261416255499747360),(414,864776900562862102),(424,1121514516997619865),(425,16242319483),(426,43433863675930),(437,131955757604976),(441,128653062004760),(444,117658214129692),(445,113263121064070),(446,117661167575174),(447,113262583201825),(450,8855491059272215289915),(451,68915892971992665942253740),(453,869294244086161441),(457,136903225057464),(461,136353267327054),(463,2028466291749516073564784185065478),(465,7195099482442733838508),(466,8929061902373466005673),(467,14497276099),(468,132504036917312),(471,128656686547147),(472,128656552321162),(475,9335174031211018723497),(476,4169428084752130891790),(477,7121217923956435853345),(478,133053390217312),(480,72544182690003443488702478),(491,1080992563093831759),(496,7600900817820719300686),(504,1121530463741739208),(506,43432856961041),(507,4464621008332886638617),(509,16174760059),(511,8965959893569615552647),(513,409875398806396960),(515,72845418363038630533013646),(517,8892357580805304238225),(519,131955422773392),(520,65289410570967669760229521),(522,1139544311555875029),(524,1139547611030290645),(525,1080963973643624487),(526,12470512451469814947858),(530,117661972979858),(531,133055135768722),(532,76473745663674068514472104),(533,73146875104243433854058664),(534,138554707361915),(535,517972787999858758),(541,15704998011),(542,128103306305670),(544,623997044361407790160434364616),(548,76473745663678468708729019),(549,83018429882400),(564,1080969473349263407),(566,8633941003393546592289),(568,133603750527158),(570,30238717452302),(571,1116992771736944736),(577,9187505488733100589209),(581,972895730301067417),(582,9187564044322335940742),(583,316948316947827720633073270809),(586,549489738181656650),(587,50583642456123),(588,8966081488009433268358),(598,869296444452053111),(601,105559962165281),(602,9335079443521531822237),(606,16913244316),(608,9298212968720438624282),(609,9298276039460415529135),(611,436899195593687062),(612,8633486101896286035982),(614,8855401009271444209752),(615,463918595744325646),(616,138555110064257),(617,43433863675926),(621,481935743771074619),(623,576514084792041504),(624,783676368243613728),(627,1022419930287661190),(628,9298262528113656627335),(629,1090000867967975594),(630,623997044361407767068206882996),(631,596758433233548811791408177292),(632,307042983687456028022492430370),(639,8412683683695116361863),(640,8965959893570152480902),(643,1116991675178483841),(647,70376932425807),(652,131957033337000),(653,74962293209714411527602344),(656,4501492001575336108111),(657,136353267245134),(658,7932942225442417565830),(660,963872585375948886),(665,1094477526137757862),(666,7158178969948368552070),(667,4464643554371925901368),(669,117660629778465),(671,49483862368327),(674,12214788186),(675,1135039063399415980),(676,55617339760101902103478319),(677,1135037413930401964),(686,481935193277063238),(688,6862837365446495436822),(692,2170465435547780508135207559380998),(696,1094503366674235538),(699,105565599522880),(705,481939042305957930),(706,7084369463007519711265),(707,481935193277063182),(708,508960090381475865),(709,1139544311555645621),(710,118211795427475),(714,1139544311555612853),(715,8295738284802350148030596496154642),(716,139104932995265),(718,1135043461982617785),(719,16913399937),(731,4501487489728901693519),(732,62871558931738411075223692),(733,1085417543277436960),(734,8412584586908913606795),(735,9150449851752541798464),(737,6494042137350181625995),(741,8154429271611320893634),(757,4612235521361185701980),(758,1103452285839556716),(762,105563586494497),(773,12214788192),(780,14351864145614343323654),(781,68727060914268),(782,14499438098204019736582),(783,14499591230488700059682),(784,16241778811),(785,14942159955973048975366),(786,15089733908562725388294),(787,4612194978517701885969),(789,8855274904080005603375),(790,14647165183078376472610),(791,1139547609419407541),(792,623996742166607659126263726214),(793,1121523865061171369),(794,1139547611231617208),(796,3350823),(798,828762948696940718),(800,1026940026280878283),(801,963869287847886934),(802,68915671624569631903293579),(804,80273610948710),(805,1121529362552316105),(806,67074169126941),(808,4464580493531110973495),(809,15052993570294320398402),(810,1089951383434608754),(811,4169256924873861890073),(812,65288783476248604570755208),(813,1080944184179867760),(814,927841582420713487),(818,62871706699349633019265160),(819,702641815480746012),(820,1116972981198831736),(821,118761685434439),(822,576527277119430688),(823,7084207325725359611937),(824,9187568552321285021865),(825,1053922586415644778),(826,125903880405126),(827,1917155),(829,864793391291703329),(830,1859759),(831,4243165518152532975645),(836,1134986279189749793),(841,1139536062601035915),(849,684627416971264024),(850,1026942225639629000),(854,5050916736744775950500329912279056),(859,2147696662),(867,16645005533),(868,73146875104243433854083246),(873,544971292731129894),(885,10201727009),(886,4722659247085215547417),(890,837749804301860922),(892,864771402066083904),(893,47832447057946),(894,58827831918639),(895,927821796849270862),(896,16913350779),(897,14315123807345938333762),(899,80273610948698),(901,869293695404310624),(902,50583642390587),(904,47832715468825),(906,70373106638865),(908,563003285842886688),(910,48384350666807),(911,7121253954954089070625),(912,1135041812513890484),(914,1135006073687965820),(915,1026942225236975816),(916,626471110534501579180253347979),(917,136904768422069),(920,1121528812863414441),(925,423374102255026193),(926,116009685147786),(927,972895730904776839),(928,128655746359360),(931,128655746220065),(937,14362787959),(952,12483256422),(960,105559626563617),(963,136355549028442),(984,6752197464743073595478),(993,105563585986593),(1010,481935191867539503),(1012,138552290582606),(1015,53332421091350),(1043,414381198463688733),(1049,68727396507707),(1062,783705507583754289),(1063,76171514204273408931692711),(1064,508960089509019718),(1065,1026942225639678146),(1066,138550679920694),(1067,4353895526037841174575),(1068,13893058683),(1069,576514084792107040),(1070,9150638998538911440939),(1073,102261024579611),(1074,76171514204273408931684519),(1075,8412692696941886718105),(1076,508960090381475905),(1077,576514084523606048),(1078,53332220182593),(1079,30238516133913),(1080,1080943082252017745),(1083,6899901992032109551670),(1084,129205099520078),(1085,837771247731761298),(1086,8412670175645416308881),(1087,463901001410535466),(1089,15369650290),(1090,1080949679992873053),(1091,9003105533263354486813),(1093,14362288247),(1094,16644751479),(1095,50031738748942),(1096,136353804632183),(1097,16644489335),(1098,95),(1099,481917598943272974),(1100,12886081569),(1101,8965991420966902775942),(1103,118211527385238),(1106,1080959577744744497),(1107,138550948782203),(1108,1121523864993988761),(1109,1139547611231568050),(1110,2596450523211174877942812047171616),(1111,1085473625417785504),(1112,105563317870616),(1113,16912957563),(1114,105565599572026),(1115,16913006721),(1116,12885958746),(1117,707150362641645626),(1118,1134987379708313724),(1119,80273610948704),(1120,76169447916704787734986908),(1121,68725584314397),(1122,1094443435438071867),(1123,16980418780),(1125,9150548936445525671993),(1126,1135024766056366199),(1127,1121530462063755417),(1128,9187573042176412975271),(1129,1116998272918749241),(1131,4722929496602459250717),(1132,133606032556210),(1133,16309330098),(1135,14430003350),(1136,601709588411321238805166506118),(1138,1139547611231699122),(1140,3948067152569081397327),(1141,1139547611231748312),(1142,70729761208628499658268731),(1143,16913465473),(1144,16644964481),(1145,16644571265),(1146,136351656714294),(1147,117660227911766),(1148,55616380669045303061651592),(1149,783706608773414958),(1150,10469769243),(1151,16644055142),(1152,819740902075195420),(1153,50031738748950),(1154,95668787273862),(1155,16242098295),(1156,5387070839946763657315),(1157,16711983288),(1158,12885639201),(1159,131953610121328),(1160,16912711773),(1161,549497982371094554),(1162,63225878470682),(1163,100061598310439),(1164,36876591452328370553446455),(1165,6604483882421530288226),(1166,65289669010057027776749704),(1167,481917598876090382),(1168,9298028294199628144764),(1169,36574359938868021761269815),(1170,9150639008432972570679),(1172,950361788171845811),(1173,7600896279579227062294),(1174,1026919682631073959),(1175,9150639005139001606187),(1176,4612122919273658318877),(1177,463901001343385614),(1178,463901001410535438),(1180,4243215040154167599151),(1181,1139544862318485724),(1182,79171280035855),(1183,65289927034748691030958154),(1184,1103501219409182857),(1185,1080977166776877137),(1186,1080943079768596527),(1187,8633508604499112353830),(1188,9298212957725321977899),(1189,98413471817775),(1190,936862535503896711),(1191,75264524574537829064302766),(1192,576525630670856271),(1193,968389382498336903),(1194,119311374540934),(1196,128655075270710),(1197,7600761188635789377614),(1198,477893520221106309677451796512),(1200,8596714219736106721327),(1201,463036122690466711801891700758),(1202,1121515067424448672),(1203,819734305005428752),(1205,824256600021844102),(1206,102266796662930),(1207,133055471313042),(1209,9298280542513307254996),(1211,1094477526070509718),(1212,508932598966394894),(1213,1094477526070542490),(1214,106115221528736),(1215,1135007169977966695),(1216,139104060383445),(1217,896278454763905098),(1218,614090802635468669987398058016),(1219,1121502422369714342),(1221,67624327643168),(1222,4538335941879778246681),(1224,101713416036384),(1225,819750799357165583),(1226,131957099815024),(1228,1121530462130938039),(1229,136352327721024),(1230,47830702178329),(1231,1094498968359362743),(1232,100616656593031),(1233,68727597850718),(1234,68727396376667),(1235,869295344739156113),(1237,101713214709792),(1238,66524816015392),(1239,549504033309311041),(1241,133606837731506),(1242,1080992561818869856),(1244,53330676416537),(1245,819734300173066256),(1246,4501487493027436552234),(1247,136355548946544),(1248,423370802713567254),(1249,11678310537),(1250,4169428079254035374094),(1251,4612167956919938048026),(1252,1099011914909311159),(1253,1121502421430042769),(1254,131954281291873),(1255,1058452027586117729),(1256,8633859946850014077069),(1258,968389380350853254),(1259,70376663900251),(1260,4612235510914348630090),(1261,61057026490673648194666635),(1262,8966176068551893532811),(1263,73450582442805770187129014),(1264,1022435325195247754),(1266,75263602093177718186983494),(1267,9187347846252058755240),(1268,97318457368710),(1269,38690238463189494440665179),(1271,4612122917624928018464),(1273,128651115626587),(1274,55616491349509745386070151),(1275,65289927079803932852248712),(1276,1085473625417654417),(1277,544999334170386520),(1278,53330676482073),(1280,16644923521),(1281,10133700634),(1282,14832705692),(1284,1974318),(1285,47832447057934),(1286,4722929499351238410332),(1287,549489186278096925),(1288,118761685926023),(1290,563012080190742560),(1292,131957033336999),(1293,1121530461929537689),(1294,7969961829224957935810),(1296,64985297376998169187655754),(1298,828762948696916136),(1299,105565598990369),(1300,864776896872398881),(1301,616549754653358691810852618290),(1302,70377133752411),(1303,4243215057748501389391),(1306,134156727894211),(1308,1121529913046130869),(1309,1121502422369616022),(1310,1116992773347090489),(1312,1139547611231781084),(1314,594281947880267333963476230187),(1318,14351864159359312551942),(1322,563014832191529054),(1323,576522879072854048),(1325,62127709175825),(1326,66524815818777),(1327,601692661014597149105536589850),(1330,3579091739248066830368),(1331,4722875442959758254112),(1333,53328461643798),(1334,122105197422654854925770786),(1335,4501442453732627988506),(1336,563014832325640257),(1337,576527828821663799),(1339,576523981135003707),(1342,8633918497494601515146),(1344,102816485294234),(1345,76169411027718040785748122),(1346,819754099772031030),(1347,133605831123122),(1350,9335151511563212128460),(1356,102264246067216),(1358,133605831155925),(1367,576496489585704977),(1368,563003284097720337),(1369,508960090381475872),(1370,3579091739248066830365),(1375,70427898814747242860322966),(1376,6863008500583537836054),(1377,119311374639250),(1378,9039994585989189886150),(1379,824258249557745814),(1382,138555110105300),(1384,1139544862318362829),(1385,16644980855),(1386,9187505488733838868674),(1387,16443654365),(1388,1121502421899804825),(1391,869291496448458905),(1392,1121523865061171353),(1393,76473745650139080577949864),(1396,138554908754132),(1397,1121523865061089449),(1398,65288746528717261354746001),(1399,626472924476619776797459628070),(1400,869287647553724561),(1401,62871485144761566481203340),(1402,869294794916208694),(1405,1121529913046163637),(1406,1089973376754573478),(1408,963835197752107030),(1409,50029926785038),(1411,7933036814230610911367),(1414,4501487493026295537711),(1415,1135012671227568284),(1417,873796744135131270),(1418,8966135548799832473746),(1419,138550948364315),(1420,968389382431228038),(1422,1053944573828915243),(1423,13892403296),(1426,15369437304),(1427,128107534688406),(1428,106114214731921),(1430,100062000963623),(1431,36876591452328371157786674),(1432,9335174031210079281335),(1433,9335174031210683580598),(1435,113259361722383),(1436,508960090113040416),(1440,62126769430560),(1441,508942495175196686),(1442,48384350765111),(1443,1099011914909556950),(1447,1080966175620202523),(1448,1121530463204548777),(1449,117659958960218),(1450,927847080649941007),(1451,1089970077414260850),(1452,8412584591307564245127),(1453,564559297937638673671957897362),(1454,837768498281513018),(1455,98967590600794),(1457,864790096045736000),(1458,8966135552648190288023),(1461,121510397894802),(1462,16241836151),(1463,833262149740863630),(1464,1080977169931051089),(1465,138548934877277),(1466,594269251760900024081905549337),(1467,1099011912761753775),(1471,8966086007002491936902),(1473,968374537145409671),(1475,1974499),(1476,1121502421899878560),(1477,7969961829223346929810),(1478,1121530463741477031),(1482,302093037140544497380322107442),(1484,73147982048515389874880712),(1485,9187505488733570433170),(1487,128106997809320),(1489,1121523865061171383),(1490,9298212923638247186507),(1494,134704335896755),(1495,128107131822248),(1496,1103483076057931942),(1497,6752183951195412414550),(1498,8597155634079757615298),(1499,8929061902373466046630),(1503,136904567341208),(1504,68723839205408),(1505,517963990832963606),(1506,1425454),(1508,563017031415988289),(1509,4501523517975896342554),(1510,4722803382617142591520),(1511,508942495779250208),(1512,138548935098401),(1513,73146875099735434166681735),(1514,70729023428980979499384970),(1517,968387179649744979),(1520,101167351849095),(1523,9187577558970179969174),(1526,927820695659610193),(1530,968375087236792473),(1532,76171477315281164759933111),(1533,16241336439),(1534,1117025764601946224),(1535,8965959894120512495790),(1536,10470252679),(1537,124806650757288),(1538,8412557571359201657000),(1540,8412526040113757872262),(1541,1135041812513841332),(1543,4746470121423339370177796216602652),(1544,563012083009724507),(1545,4612194978516896579613),(1546,123615100178949695544115210),(1547,68915671624569631903293594),(1548,896317493198766215),(1549,1094477526137757831),(1550,68915671629080378624761991),(1551,623997043402050974995499638963),(1552,842270998262898835),(1555,131949382230128),(1557,9298280542513306992820),(1558,1121521114201645228),(1561,810742502202212376),(1562,1053941280395296874),(1564,1026919682631098536),(1565,1026926829188128907),(1566,927840490828922958),(1567,927841584031326247),(1568,10469466139),(1570,4243237584543737667631),(1571,117659959230487),(1572,26391433494545),(1573,1139547611231748280),(1574,113256879095883),(1575,58827831853082),(1579,98967590600800),(1580,7933045820878902190230),(1583,98967590600806),(1585,8633724777281158995983),(1586,43435675926542),(1587,576522879072927791),(1588,463918595677175822),(1589,36574359938862522055385113),(1590,70373106712601),(1591,1121498024188764299),(1592,113256140496911),(1593,43433930907686),(1597,8590934134),(1598,16711983320),(1600,4868293345967603203088656224075916),(1601,83569729347617),(1603,1099011913835569335),(1604,124806113878154),(1607,123315045737123898500644930),(1608,828762947891437703),(1609,133057014063216),(1610,833228057832972320),(1611,138552827404374),(1612,1094498966614499475),(1615,117659489091670),(1618,2434136767347830231678982132613144),(1619,1094498968627724434),(1622,66498483964537087903039633),(1623,1121529912375124149),(1625,43433863757862),(1627,64684246671374755394920582),(1628,508942495779258400),(1629,63225878470685),(1632,4612235521361185693788),(1633,551288010367875723304795123988209699241990),(1634,113262180917326),(1635,977343248056573984),(1638,133054732361806),(1641,12214788183),(1642,553978491985723417),(1644,9187577548526832779416),(1646,1139547609419391129),(1648,9335174031210079502548),(1649,76473745663667471444754604),(1652,8855256872091256094734),(1654,128656685883470),(1655,1053955571093258336),(1656,114905475383361),(1658,7158165463545855164550),(1659,8412544060560386654376),(1660,7600923328665922953231),(1661,1139536614034866332),(1663,563006584780447799),(1664,4722929486155488034848),(1665,9335174031210079256727),(1666,1134986277444886544),(1668,7600923335262992719904),(1669,131951865233435),(1670,8412557569709464420506),(1672,117660630130774),(1674,316941969976585272188394233888),(1681,9298086797558168289312),(1683,453131393819343972443988688910),(1684,432388998896672800),(1685,7600923351755667136544),(1686,16242262139),(1690,55617266144289887205113992),(1693,62870046285209169762017416),(1694,8255176763),(1695,941311152100073486),(1698,1121529912375025817),(1701,13087326310),(1702,138554572234864),(1703,8855491110951476633678),(1707,1080962878159519856),(1710,9003105606937009922230),(1711,9335174031211085889705),(1713,1121529913448792245),(1714,105561371598912),(1717,131953878589552),(1718,481938492550144029),(1719,12214788211),(1721,837755299107913761),(1722,8633913994994351669371),(1723,1089999767046414422),(1724,927820691297132582),(1727,9335174031211018780839),(1728,55011880658555117379379254),(1729,8633945489401927565418),(1731,73450656274817509529845928),(1738,85771571437601),(1740,136355146326136),(1741,15704481894),(1742,133605830860978),(1746,837748702038147105),(1749,8855491099955487432747),(1751,927843781712404495),(1753,128650847346794),(1754,8855364976073895190575),(1760,138548129783824),(1761,8389615718),(1763,9335174031208804188328),(1764,72542412068313880431288347),(1768,436899195593605137),(1770,16241868923),(1771,105563317608481),(1772,85772108308513),(1774,102264782938136),(1775,100065759649816),(1776,102266796204086),(1777,4612194978517702271008),(1788,9298086840441269624910),(1790,1121502421430018193),(1799,1085473625350676640),(1800,14362271834),(1802,8855364976074700480550),(1803,864726316786909206),(1806,6789212565475876470904),(1809,626472924476808980763803721880),(1811,927843783054458902),(1812,623997042553383650165452513425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c50e85cb1731 0x169c2d688468093 0x1d8c2d087648153 0x22540af40a98152) (w 0x51644a84d881f7 0x113a0afc8950899 0x225424d4357912a 0xece44a83dc86b3)) (q (w 0xf6a1e4c89507bd 0x225453843cf912a 0xf6e44a8a6487a3 0x27021eec8951345) (w 0x225453943df912a 0x113644a85968873 0x29da227c8951261 0x225452a446b912a))) (q (q (w 0x126e44a8ab48913 0x3452258c89514bd 0x225439d44b9912a 0x123e44a848e897f) (w 0xca262c895135d 0x22542b04033912a 0x136644a892a8997 0x7226ec8951601)) (q (w 0x225401e401d912a 0x7f644a81fc807b 0x22b204ac8950129 0x22540c244f3912a) (w 0x21042cc8848830b 0x1ada282c6130c12 0x144c31945158242 0x14b608f815a8a57)))) (q (q (q (w 0xd9c2b0c34f1469 0x231c520858f0a82 0x15ce1378e1c8adf 0xa922cbc0311831) (w 0x164c6c345c1837e 0x48c17e4593839a 0x1736066815c8b97 0x1faa0afc36f02bd)) (q (w 0x572264c3a10992 0xc2400845ef80e6 0xabc4c38c1d01e6 0xc2c338890b180a) (w 0x1cc34645f785a6 0x4d609a8d0c8c03 0x2f3a301c1751021 0x542308c231053a))) (q (q (w 0xad4199462980ca 0x11bc23986528667 0x11ce090886e88df 0x1ada319c29b16d9) (w 0x155c5e2464f823a 0x198e0ae80730cbf 0xfd2350c07102b9 0x2ec42e843f5819a)) (q (w 0xfd415846a9859a 0xfd6041821f0376 0x1e72378c433084d 0x1d8c2fe80330462) (w 0x572397c8110c66 0x1cfa39ac07302e6 0x64404c473981de 0x1cfe04183c88e77))))) (q (q (q (q (w 0x5d43e2c5fd066d 0x20442fe80330f3a 0x137a3e8c6330ec6 0x2d5a3e9c3ed0942) (w 0x173c14c87210642 0x156c483847d0a32 0x18cc3b1879d05a6 0xc3c1d28b568e43)) (q (w 0x17f40198bc50642 0x20ee40886330ec6 0x20ec60585571769 0x17f40198bc50f82) (w 0x2e8c4cc82d31022 0x266414c86330ec6 0x241c31987630f3a 0xc042e1818e9077))) (q (q (w 0x41418680ef1626 0xe9448382b1055a 0x1c840e382411712 0x2f143e082d31076) (w 0x1d8c2fe879d0066 0xe9656988110c66 0x2f141d285511081 0x1d8c2fe879d0066)) (q (w 0x21b21d2c8110c66 0x154442085c387e6 0x20441d285570fb6 0x2ed422b8ac48e43) (w 0x1c8423085d30ba2 0x1c863e089070aae 0x72c48385570169 0x18cc3b187210562)))) (q (q (q (w 0x5544ea483b8016 0xac40e5883b0336 0x1d8c3e089070e42 0x2c9c28c419b8c66) (w 0x1b0415a89fc8e43 0x18cc3b1819b05b2 0x18920cdc3a51022 0x66c56947c1819e)) (q (w 0xc00580f28337 0x180e30183a49077 0x1f460cd87d10e85 0x1f423e2c7c50749) (w 0x66c3a1872f8e5e 0x1f442a788408fa3 0x66c3a180830fb6 0x180e30180cd02ba))) (q (q (w 0x1f461d285fd0669 0x2fec16380d11985 0x208c536861f0c8e 0x18cc3b1871b0f7e) (w 0x1d0c115822d0c06 0xe9415a80a70336 0x1204289814a814f 0x211c36089071152)) (q (w 0xad405382c1057e 0x18cc3b184d30fa2 0x1d0c0418603074a 0x20c0ad87db0336) (w 0x1f143ed819b0e86 0x52e2fe885a814f 0x21aa053c54f014d 0xafe2ff85fd09e6)))))) (q (q (q (q (q (w 0x1d0c053872f1081 0x286415840a78336 0xb6422e85d3071a 0x5d4053419b8902) (w 0x46a053c811074a 0x3ea160c15110a6 0x214c05142c7825a 0x183463d438d8226)) (q (w 0x13ce04180fa874b 0x13aa301cba30039 0x21c69d44eb8796 0x54408680a28c3f) (w 0x15545e2410d80de 0x191e1cb80428c67 0x2102360cd2d18f5 0x1c6e69682310a9a))) (q (q (w 0x1cbe3078505108d 0x12c23a1c2751841 0xf43cf44a98952 0x1d8e16b82ae8963) (w 0x31ea3dfc39d06b1 0x85405147c58bbe 0xd545e247d18426 0x21261d083589047)) (q (w 0x212e5b1861718ad 0x273440786150f21 0x1d2a430c54f10bf 0x21b63cb879d1272) (w 0x202c40889390ead 0x21bc30b886c90df 0x6c40da884a90db 0x185c3c4486f836e)))) (q (q (q (w 0xc5c42547898f5e 0x1b6a439c8b70626 0x19fe30b88110cfe 0x1e5a43ac51310e5) (w 0x1b3a440c80b0c2e 0x1e6233fc67f104e 0x1d2a413c80d0c2e 0x1e72444c7570c2e)) (q (w 0x212a44ac8110c2e 0x21b643682d7059a 0x12dc4768617021d 0x22dc2fd8ad5003e) (w 0x1e2443788f310c2 0x209c0f7849d1172 0x1e2c30b87ce803f 0x185c3c9410f90c2))) (q (q (w 0x185c367489d900e 0x22542c78b468d9f 0x118445b88b9145e 0x2286688810f11e6) (w 0x21ea451c54115aa 0xa2405f884b05ae 0x23cc45b88e50af2 0x23cc2e782b510da)) (q (w 0x217c2a88bc5170e 0x2d44439486d916a 0x84c436487391e6 0x2b5400f8ad090db) (w 0x21bc47988b71142 0x15344408b870f12 0x22d442f8551178a 0x163c622889490f7))))) (q (q (q (q (w 0x23cc45b88b510f6 0x2f142a688271102 0x148243dc85f0aa2 0x43c45c84e50bf6) (w 0x217c440854d104e 0x23cc45b858f112a 0x217c2b188728a43 0x23cc43a856490e7)) (q (w 0x21cc451887590be 0x23cc45b887b0a42 0x22045c3878910de 0x338433f452190be) (w 0x22e400f83a11a22 0xd9c24e84b7116a 0x17141ca85f910ea 0x1e2443788f30aca))) (q (q (w 0x209c4408b87021e 0x217c2a88bc50a9a 0x22dc290852f1302 0x158c439886c803f) (w 0x17ec48c44b790be 0x1b24444452f8bfa 0x225427288b50a5e 0x185c348452f9102)) (q (w 0x246a2e2c07719f2 0x222230bc5fd0bf6 0x2f1430b863d10fe 0x17242c082290aa2) (w 0x12dc2c7889509ca 0x220447988b7003e 0x185e42f854d104e 0x20456a84cf1a21)))) (q (q (q (w 0x13c42b483b5077e 0x15b41a280af04be 0x17a42fe85fb0ad6 0x43c2ad878910de) (w 0x220444a84e5113a 0x22245e281ed032a 0x185c18b884b03a2 0x16042c785c90a5e)) (q (w 0x217c2a8854d104e 0x148400f84b70b36 0x1712040c8b711e6 0x18f2057c10f10c2) (w 0x225427280811236 0x12dc2c0858f0b92 0x15444408827003e 0x22dc2fe85fb0a9a))) (q (q (w 0x22e200fc85f11e6 0x209c1f5810f0b0e 0x20600f885f0a9a 0x260442f855f003d) (w 0x1e24437801f0816 0x204057885f116e 0xaf200fc85f1412 0x1d41d94081947a)) (q (w 0x97e1d387a6815f 0x282215ec161111d 0xefe42f83b58106 0x12de6eb816d0f21) (w 0xb465b44f19162 0x22a40f4811b0232 0x1cc412982e70072 0x11d444445218a26))))))) (q (q (q (q (q (q (w 0xefc2e982e71162 0x7c42f85130e62 0x1484278447591e6 0x217c00f88990356) (w 0x11d623a816111e6 0x13c41938cdd1095 0x23cc00f88b70356 0x223c45a401f88ea)) (q (w 0x22dc193884b0626 0x22e400f8475077e 0x48436788fc88eb 0xefc23a815b1172) (w 0x31ec00fc10f003e 0xefe2ee8c7a821f 0x11d600f83350f21 0x1e42278c8fd0d6d))) (q (q (w 0x1b520bdc17b01ee 0xb6419386af02ee 0x18bc61e85d1056a 0x178463d45218e62) (w 0x157e2e38a248a5f 0x1f6c29783170edd 0x30f4290858f199a 0x7c3c587310c5e)) (q (w 0x5b437645218a9e 0x15a66e188368a5f 0x3192223c4470d6d 0xeca222c0fb088a) (w 0x58c35844c98992 0x1f8a0b1c6d705c2 0x14a629486d702d2 0xc340b1456b8612)))) (q (q (q (w 0x15ac321824f067e 0x14ec0b085290616 0x1a340b987e282c7 0x127442d416382c6) (w 0x14ee0b183368a53 0x9622b5c2910e55 0x137a2c3c1af0366 0xb746b1459b87fa)) (q (w 0x171e62384d28b8b 0x1786184830b0c85 0x31ea30bc0830439 0x181c63d462f8bae) (w 0xc3c24487f28cff 0x166e309859a8d63 0x1f82364c75318f5 0x8c429746cf93ae))) (q (q (w 0x23dc12785e08a5f 0x1b5c62385148bc3 0x178419f830d031a 0x2f3a28ac16311ee) (w 0x2c0c3f045e182c6 0x23dc0b1830d0dae 0x1f82300c7330c02 0x14ea28ac6010a2a)) (q (w 0x14543c68231003e 0x178439945158e66 0x1e3228ac515056a 0x145647b8515061e) (w 0x181c364453b992e 0x145629d85150fe6 0x2b229dcd7718f5 0x155428a42b7856e))))) (q (q (q (q (w 0x178435887ea8bc3 0x1b3a2f0c8f70ea6 0x327c2f0801f0ea6 0x10d424345158a2a) (w 0x178615d89ac886b 0x14543f6854d0a75 0x18243f1453b8ea6 0x1fc430787e28c03)) (q (w 0x1fb430087f30b32 0x14ee29d801f0a2a 0x1fac3f1860f0d9d 0x16643f887530a9a) (w 0x232a358c5150fda 0x14543f682b51abe 0x190c19a86b10a76 0x1fb40b18b870b16))) (q (q (w 0x7c47b853b0a2a 0x159229dc6b10f1a 0xc5c29d458b8816 0x18bc3f5453b91ee) (w 0x1fcc30087530a9a 0x145628a87ed0a76 0x14ee1398b871b39 0x87c1108a450c55)) (q (w 0x190e6b2879c8c03 0x118e23184650ca5 0x43a358c5990ecd 0x25f400f46c98662) (w 0xc4c18b8d568d9f 0xa4415746d7838e 0x71c4108c051aae 0x59c4d582ae8ddb)))) (q (q (q (w 0x1e6c36b88450606 0x1bb418a86e30616 0x21041e888448e57 0x1e6c395897b1926) (w 0x1b5c376830b041e 0x7c16984d087a3 0x4bc098865a8daf 0x324c1df88388ddb)) (q (w 0x1b5a395c8410aaa 0x7236bc01f061e 0xf4451d873391e2 0x1e2400f872a8f13) (w 0x43a1e8c3d112ee 0x15544df8995059e 0x5b40ae47899aae 0x1e2614887888f3b))) (q (q (w 0x1e2416682d71aad 0x7c15a8c6c8f13 0xb6435f82d30f36 0xc5c261872a8fd7) (w 0x1b5e3c487eb0dae 0x59c35b472b855a 0x355a3f5c79b0f13 0x1b8c3f583090616)) (q (w 0x1cac0e381cb0dda 0xf440668307023a 0x7418784d08ddb 0x17745fe8c7a89a3) (w 0x7c42085551072 0x1346376827709a2 0x1bb639e8677133d 0x1cae0ff82010a66)))))) (q (q (q (q (q (w 0x134411283010559 0x11844f244d18dae 0x1fae1b784e502be 0x306c39587430cb5) (w 0x21023f8c6d707a2 0xefe3f88839077e 0x209e07680ef0cb5 0x16ac2aa801f077d)) (q (w 0x21041e888270fda 0xa646ab43bf8fe2 0xab40e387f1971a 0xc2c1e887bd1626) (w 0x89a425c6d709a2 0x9ac42fcb5b0602 0x140168027055a 0xf4441087bd1096))) (q (q (w 0x2cba1dfc3bf0dae 0x155441c85dd8bba 0x97442088311926 0x1b5c2998581055a) (w 0x1e6c0b8815c9083 0x63e082818e9097 0x1a64425830d1712 0x7841138071010a)) (q (w 0x33442085d10b9e 0x13441df81ff07a2 0x59c35048418dae 0x84c371879b044e) (w 0x21046028c170616 0xf4406688210606 0x1b5c15683bf03fe 0x4c43c486e29083)))) (q (q (q (w 0x7fc0668307023a 0x21041e882ab077e 0xc2c3f843bf8f36 0x134442081c7077e) (w 0xaec3b443bf8dae 0x69c12c43d18f06 0x4b43bf42598352 0x375c3c844d18ffe)) (q (w 0x1fc603889348daf 0xcfa420c5ad18f5 0x29a0dcc2d30372 0xe5428c484b8b52) (w 0x8ce039823290c3 0x21b611885fb066d 0x1042332c3c30cc9 0x7241584411830e))) (q (q (w 0x5d419b486f85ae 0x17ec3108bc50e36 0xc3c321471b9022 0x1c6e6ea82690e36) (w 0x9a6134830f1ba9 0x1ffc3fa878110d9 0x190c38d85df06a6 0x9a63108bc504d2)) (q (w 0x2721a9c18d0145 0x57221ec43d175e 0x1c42e646219132 0x6e40b0815c8c87) (w 0x1c6e03880cd061e 0x31ea439c90718f5 0x226432148759096 0x307a321c71b010a))))) (q (q (q (q (w 0x30ac28c835d072a 0x1eba43dc26b04ee 0x1c6c0ae88818cde 0x1c413a819f019a) (w 0x105c5158bc29113 0x1ef244ac5ab0e0e 0x242433947bd8b32 0x1ec2450c555113b)) (q (w 0x134c0b686a3112a 0x154c44e47b1819a 0x228447d87b10f46 0xaa412e85810ada) (w 0x1be40cf82770caa 0x33c445f456d84ea 0x17443d1846107d2 0x97437c856d0f62))) (q (q (w 0xd2413b86550552 0x67c47d88890696 0x1ef43e4434b84ea 0x22fc01986090c26) (w 0x67c47d834b0adb 0x26f4383434b84ea 0x170c45f47b183d6 0x1be43f5825f08c2)) (q (w 0xc2c1c3425f819a 0x196c3d8822704be 0x1bfc45085510c92 0xd2c2aa85570ce6) (w 0x195415582a904d6 0x9d40cf867504ee 0x212c6a5425f9112 0x67c13b826904be)))) (q (q (q (w 0x19c44f3419f84ea 0xd2e1348c7a84bf 0x1f2a1c3c16109a5 0x1f6c3eb87d5172a) (w 0x170e48382690f9a 0x1956405816f0d75 0x12de6eb84b70d69 0x29a33ac4d30f9d)) (q (w 0x9a443947b18b56 0x9dc0cf80ef003e 0x20443e287f48f7b 0xc3c2cf8033120e) (w 0x9dc2fb8bc504ee 0x242c42f80e701de 0x67c0048be10f7a 0x9d413582a90556))) (q (q (w 0x2741088206833f 0x8461e184ea840f 0x13ae48581ad0d25 0x320c2a784d31999) (w 0x212c483879701d6 0x22622fbc599019a 0x177434a47bd8b32 0x57403986970d36)) (q (w 0x15922eec2530f7a 0x250401f85410812 0xfe0f483970212 0x9145e285f70bb9) (w 0x1cc42e78581007e 0x97427580930a26 0xaac066826b04ee 0x242c0cf800f0006)))))))) (q (q (q (q (q (q (q (w 0x3ca01fc54d0552 0x216a0f4cad50906 0xc540d586751222 0x97c5e2801f019a) (w 0x153c289809308c2 0xfc615890b0aa2 0x91613582a904ee 0x334269854f0b85)) (q (w 0x2cbc34a4409978a 0x85404c86970d36 0x13ae0ae807100e6 0x20dc40588d70dbd) (w 0x644275884b014e 0x6ac20480eb0086 0x7c2898511019a 0x1534216825f178a))) (q (q (w 0x19142b185d10b02 0x7e4001825d048a 0xfc61585130126 0x242c2a8827704d6) (w 0x1ff201fc19f0552 0x1b92122c801165e 0x9161228121181e 0x91436f81210ff5)) (q (w 0x167c01942458d6e 0x299c1eb425f861e 0x333463d43d7803e 0x90c2e9846107ae) (w 0xefc109809303c2 0x7c01f827704d2 0xaa4007890b10be 0x7fc113827504d6)))) (q (q (q (w 0x2f121ebc2ab033e 0x9ac13a871b10be 0x242c0cf800f0556 0x78443d44098552) (w 0x9dc6158643044e 0xfc15582a904d6 0xf5a275c19f03fe 0x13c1e943d78aaa)) (q (w 0x2b5c2f983d700b6 0x174c2e7840f03d2 0x9d413b81e10486 0x1a4c01f800f0006) (w 0x6ac0cf82a91216 0x10245e284eb0632 0x13c3508226809f 0xaac06683190356))) (q (q (w 0x2f14275819f03fe 0x1bc42e8404f8812 0x1fbc3ff43d792de 0x3422204c80f0dc6) (w 0x3340d5840914ae 0x102601f804f0b3e 0x97c0dc83870f9d 0xfc02780cd0812)) (q (w 0x1f3c3f787cc84bf 0xc3c0d584d30daa 0x97e02780cd04be 0x2acc3c58ccd0989) (w 0x102626987d8870f 0x1f343e784a3070d 0x9a420484d30fbe 0x1564108840c870f))))) (q (q (q (q (w 0x58444c80650146 0x145c0f381e1070e 0xc3418c8c171856 0x242c066826b04be) (w 0x13c10c83010606 0x9dc154819f007e 0x22640988628809f 0x262108c1610356)) (q (w 0x305c03281e703c2 0x5840d588990262 0x2fb4407425f89ee 0x26444c438796e2) (w 0x21c12f440982c2 0x9ac13b8c2b1132 0xc04027819f0552 0x97c18c81aa84bf))) (q (q (w 0x6e618781b884bf 0x13c212fc16104be 0xc342cf8bc50066 0x217c12f803f019a) (w 0x67c007890b0e36 0x9ac15482750556 0x212c122440d861e 0x13c622a837c848b)) (q (w 0x13c403183cd07d1 0xc0f4835b0756 0x1c5434a41e9801e 0x1a4122801f0f2e) (w 0xd9c13483ab00c6 0x174c20c85810a2e 0x3342a981e90ba2 0x155c5e28319001e)))) (q (q (q (w 0xc04181890b0d26 0x13c206825f04ba 0x9d4154819f007e 0x97c06686a104ee) (w 0x324c52b8796833f 0x97c63d801f1096 0x10b42068bc5003e 0x13ac027855304ee)) (q (w 0x30aa01fc03f033e 0xac2027c2d70a26 0x24c16b804f10ca 0x13e01f826b04ee) (w 0x67e48582d9177d 0x1b6a122c26f158d 0x2c9467b425f87be 0x2eda135c5b505a6))) (q (q (w 0x141213ac1d5076e 0xc060198613099a 0xb7e497885d05bd 0xc0e1cd85990fd1) (w 0xede09084471185 0x1e5a206c4a30971 0xc541bc442d8b5e 0x1d42223c3b7087e)) (q (w 0x164a266c7571bc6 0x2e40aa859d0ec6 0x267c6538a8709f6 0x321a0aac2771392) (w 0x277443e873d0b22 0x1f540ec84e7028e 0xa5c1578bff0d2a 0x1cc04185331836)))))) (q (q (q (q (q (w 0x10fc4468379185a 0xd3c3d882770b5e 0x2f1433b807109ea 0x173415741478cfa) (w 0x20d21bcc7b104ee 0x16942d78379185a 0x1ec42f48155028e 0xa4461c4147887e)) (q (w 0x51c669415583ae 0x2f120a3c3b7088e 0x16bc3bd437994ae 0x10344054147828e) (w 0x30121dbc5af0bfa 0xac4157830b038e 0x1f2c2d7867e888f 0x1f643ea8b190fbe))) (q (q (w 0x387419088a70aae 0x71c0e5828f175a 0x16d415882af17ce 0x1932278c01d05a6) (w 0x17b45c6450584ba 0x15546a78505130e 0xc7c45387df0daa 0x1dbc00e82d30642)) (q (w 0x2e3414c8c3c8a0b 0x141400e82d3038e 0xa3c43085ce8a0b 0x9045ad85118d52) (w 0x2dc3d182d31216 0x389a2a0c01d130e 0x14142a0833f02c2 0x13c4066801d05a6)))) (q (q (q (w 0x38441db883689e3 0x155c27843b78b5e 0x37f412f877489e3 0x1f8a282c33f02c2) (w 0x21344a345418b5e 0x14145e28775101e 0xb4c2a989e9144a 0x3345e28033003a)) (q (w 0x1416155802d0376 0x158e407884d043d 0x269c19f82131811 0x2bf410985728b27) (w 0xb4c2da89a7067e 0x1bf458f459d930e 0x170e12e80330eea 0x2f14282801d130e))) (q (q (w 0x86c63186008a0b 0x177662486828437 0xbda2f6c2131c39 0x86e10d8a451b92) (w 0x96e19f81d504b5 0x17b217bc62b0bb9 0x16d419f89a70516 0x170c15745dd85a6)) (q (w 0x2f1400e82d30a0a 0x13c45e280330f9e 0x141618e859289e3 0x164e3ec86130f9d) (w 0x1416169890b0a09 0x33d20f4c08703d1 0x242c09b81e90ada 0x1c443f1413785a6))))) (q (q (q (q (w 0xc043ba86db0d6a 0x2bac230813701da 0x76c5e282051afe 0xc741908c09038e) (w 0x154c1918505031a 0xabc01685930b3e 0x13c4169890b130e 0x1dfc5a782fa805b)) (q (w 0x17740c5825d0bf6 0x4de27888f1005a 0x184c3ba864d0db5 0x9742ee818b026e) (w 0x13c42fd88f1005a 0x2f1410d82f6805b 0xac4157825d0376 0x4dc2a987ce826f))) (q (q (w 0xb415881c70646 0x4de2788613059e 0x20320f4cdb51af1 0x154c42687750a92) (w 0x6ec0e38bc503d2 0x184c167802d0bf6 0xf7c36a41e989e2 0x58419181c10ede)) (q (w 0x2edc62581e1067e 0x6bc09b80cd03d2 0x7045db4137859e 0x70616781af0562) (w 0x2bac191818f02a5 0x71c0ed8bc504b6 0x1dfc2a988390382 0xb3c01681370fb2)))) (q (q (q (w 0x13c447884f10b3e 0x4de47884f0805b 0xc740a9cdc70855 0xc8461e418f85a6) (w 0x4dc016831d031e 0xc8418e8c3c826f 0xb601681370aae 0x17144c383951431)) (q (w 0x167a09bc26f195e 0x72016c4f1005a 0xc74283418f91de 0x7062cc8e0f0642) (w 0xca0f0c54f0059 0x2f140f087cf0606 0xb60168551005a 0x114c2a041e1861e))) (q (q (w 0x213c301899f0cfe 0x13c3b182ad03b6 0x202c33b830b18ae 0x63c169890b0612) (w 0x154c40685d7101e 0x167c5e28033102a 0x167c5e280330f9e 0x30220f4c02d03c2)) (q (w 0x71c0e582058612 0x7a4185804f055a 0x7840c782d31216 0xfc15841e1805a) (w 0x86e169898703d3 0x13c1578b8716c9 0x86c468890b0b32 0xb4c01681e10616))))))) (q (q (q (q (q (q (w 0x96c338820484b7 0x242c10d830b183a 0xb60f0802d05a6 0xb400e854f0735) (w 0x37e45e4402d83c2 0xc5c3ef85d7062a 0x1e2c3e7854d0fae 0x15ec2c0802d0a9e)) (q (w 0x1d8a0f0c277170e 0x148c3e5873108a6 0x30f408787d50b5e 0x2e1c4cf853b03c2) (w 0x8162a7802d04ee 0x1f7c5988a5d0fb9 0x1f5c0c182050bae 0x1534016878b0f9e))) (q (q (w 0x329a102c54f170e 0x81435782d517ea 0x14ec14281e1187a 0x9dc2a8854f170e) (w 0xc4017897683c3 0x81601483fe8063 0x1b5212dc20f0e85 0x300c46c426f8f12)) (q (w 0x25ec1078155050b 0x55614881d704ee 0x6740d0834d133d 0x96c644899e833b) (w 0x68600587430172 0x9dc15781550565 0x2ec33e850082ab 0x68600281a102aa)))) (q (q (q (w 0x96e3ec8c670f15 0x19f45e286770aa6 0xad40f0802d003e 0x329a17bc277055e) (w 0xc5c11c85c908ba 0x13ec00380310342 0xabc0eb857b052a 0x1f7a018c2770566)) (q (w 0x8e618b87cd12b6 0xbee17b80310a01 0x155c60483e10471 0x13ec14a82fb0396) (w 0xbdc4cf857b0826 0xacc157815503ae 0x9bc3c5423984ee 0x9dc18a8a83023a))) (q (q (w 0x9be01681b3062e 0xfa443e8a6b1279 0x17c02b845702b6 0x17d460081a901e6) (w 0x2a1c5fc834d05b2 0x2f1433b8a25133e 0x68413785570aa6 0x4740da81ad019a)) (q (w 0xc5c13b83151506 0x2412137c02d0366 0xa64130856116ee 0x9dc24c4295835e) (w 0x2543e742f78342 0x154c16a85331afe 0xcbc65386771806 0x7c07982f70262))))) (q (q (q (q (w 0x8e413781a1005a 0xa5613b829503c2 0x33401681310679 0x8e414a80eb023a) (w 0x155c0b6837885ef 0x1be432d86ff0d46 0x7c14a80eb05ee 0x8e40d081e1005a)) (q (w 0xcdc2f78684852b 0xfa443e84690dd6 0x33400f80f308ae 0xbdc0758ca685ef) (w 0x267c2bd8a8709f6 0x7fc33b8bc50ab2 0x164030800f13ba 0xb414a897b033a))) (q (q (w 0x9dc0f082390342 0xb400f825a852b 0x154c2b8425b856a 0x68413b8bc504b6) (w 0x26b43ee425b9836 0x30f435782d702da 0x96c10c85570272 0x39c07782b50522)) (q (w 0xb413782951836 0x157a09cc23903c2 0x7a415641e18a2e 0x20e42c5869683d3) (w 0x8e63dc8231045e 0x7a212dc5fb0cd9 0x642137c1c905ae 0xa5604f809d006a)))) (q (q (q (w 0x1c0217bc3130e01 0x5dc35e42fb861e 0xc062fd82b505aa 0x17cc11c8c730271) (w 0x76c33b857b150e 0xc0429981bb03aa 0xc643cc8c350dc2 0x2f14380830f062e)) (q (w 0x76e17b881d1a5a 0x71c61a83170e01 0x76c17b8d2d0a66 0x4c439487008473) (w 0x19f405d43019a5a 0x84c61a40bb9a5a 0x8140e58b6f044e 0x8e418080bb0ce6))) (q (q (w 0xbdc40e8d2d060a 0x31b435e40bb83b6 0xad416782d50f32 0x25ec0fa872b186a) (w 0x17ec0ed80bb02aa 0x34b205dc2f71a5a 0x59c26941db8dda 0xc6436c878f0272)) (q (w 0x7fc5e282fb0e02 0x76c06680bb0bc6 0x59e6968533055e 0x329c04c80eb0321) (w 0x76438a86770d1e 0x343c78bc503aa 0xc4c18783170e52 0x15c02887010ff2)))))) (q (q (q (q (q (w 0x2c0b3897b1176 0x306c29982af03b6 0x178c1778d2d0bf6 0x1f0c19a41678176) (w 0x1c0418785fb0f1e 0xcf20ecc2ef1176 0x267436241db861e 0x175c0ed86e90fe6)) (q (w 0xc6438041db8176 0x76407780e703b6 0x178c696897b023a 0x3340b382b50176) (w 0x76e1428c3883b3 0x1b641b981770f1d 0x178c18783190bf6 0x76c16a82b50176))) (q (q (w 0x34b40ec8291041e 0x14da0bbc70102ce 0xc5c5af41db88ce 0x25dc0eb87010522) (w 0x178c696817702ce 0x17943cc40bb8176 0x263423a41678ed2 0x2ee05d843a82ef)) (q (w 0x83e51485e308d9 0x1d1a11cc9f30fe9 0x8e4142c7810bc6 0x1c0421d830f059f) (w 0xc06397801e85ef 0x7a182c58f0af1 0x1429243038606 0x7060e0801e865f)))) (q (q (q (w 0x13fa01ec60f0079 0x154404a433d86b6 0xe6e0dc859c86f3 0x2ed21efc3a71439) (w 0x184c43543e1874e 0x10ae2d587c487ff 0x1702236c01f0961 0x16bc0af44998b62)) (q (w 0x12c630a852e82bf 0xa02247c16f091d 0xe9c02444f18c1a 0x4360c3810c8093) (w 0x2c227fc01f0b7d 0x31f422040b18e02 0x14162fe86ac8883 0xcde198801f066d))) (q (q (w 0xcf201ec5b50079 0x7c0fe433d86be 0x141e3028a0c83fb 0x66a28bc2cd15c5) (w 0x1bec28a419b81d6 0xb8416d80068a4b 0x1edc2f2876a8a5f 0x1eac2f187b88a6f)) (q (w 0xbee17d843a8a77 0x150618b83131805 0x34b4472858f03ca 0x11846cc843b0e02) (w 0x2ec5a287648a93 0x23922a4c5490826 0x34b42a4855f8cee 0x22ac6cc45498e02))))) (q (q (q (q (w 0x15263808d2d0a92 0x15b63b08b390ead 0x2ec4ac82f704b5 0x15262a482fb0e82) (w 0x36641b9848119c5 0x145469682bb0572 0xc5c05d89590a92 0x10ec18787410626)) (q (w 0xbdc2fd83350e02 0x1c0421d830f0e82 0xb7c2e586da85ef 0x154418783230eea) (w 0x63c00e85fb0a9a 0x74478860f0fea 0x200c04182bc8a93 0x7043c185510e8a))) (q (q (w 0xc3c016801d031e 0x762a48733031e 0x13e4412801b0bf1 0x14fc3f0418f89f6) (w 0x10ea0e0c4c90792 0x13ba05dc0bb04ee 0x1b8a15ec215042e 0x1e0a264c6e70c1a)) (q (w 0x9d2277c77f0c1a 0x9d60d7801d05a6 0x7229fc1c71789 0xc7413a826b84d6) (w 0x167a2a4c33f04eb 0x14b43ba4571861e 0x15e62b881610c26 0xcfc36782751029)))) (q (q (q (w 0x7416985790372 0xac213ac6070c26 0x71c33e85799a06 0xb40418737054e) (w 0x9aa2c5c01d05a6 0x2054190858b063a 0x15222c5c6070c26 0x20522a4c01d05a6)) (q (w 0x181c13a858b061e 0x71c2bc42758c26 0x15e61358677054e 0x20c5e28555063a) (w 0xb4c016830f0642 0x15542bc458b803a 0x15e600e82d30642 0x149c520801b19b1))) (q (q (w 0x2edc2c785591a06 0xb4c01683d50562 0x5842964593803a 0xc3c13a877f0b16) (w 0xa645c642758b3e 0x152446082610a5b 0x4f413a81b90d9e 0x1b6a09ec01d05a6)) (q (w 0x4f4309859f0646 0x1b8c191859e84eb 0x164a09ec13d04ea 0xac45db8635020a) (w 0x86c190854905a6 0xc241354275803a 0xef443a45498616 0x9d40198d7f1016))))))))) (q (q (q (q (q (q (q (q (w 0xc3c18e813d178a 0xc3c2bc801d05a6 0x16bc4194275863a 0xaac22f87750fc6) (w 0x28940a082970aea 0x203c0d981ad109e 0x2f14019880b102a 0xb4c5c6813d04ea)) (q (w 0x15cc4324297803a 0x7416985b5144a 0x257419642ab84ea 0x22fc0d081610eea) (w 0x7540e4884f067e 0xb414b82ab035e 0x2f14019801d05a6 0xcc3fa813d04ea))) (q (q (w 0x1baa0eac13d178a 0x39c26981610736 0x261c15880cd1626 0x74169802d03aa) (w 0x4f45e280330f5e 0x144214bc55503ab 0x9d416984ed054e 0x7410d898703aa)) (q (w 0xa5c5ac8bd4854f 0xb4c2da8b2517c2 0x75415381370436 0x86c5ea4297803a) (w 0x8f41d1421b803a 0x23c0c586668557 0xcfc10d8161089e 0x22f432d83f30556)))) (q (q (q (w 0xa5c2aa8cf5117e 0xac405b82a7026e 0xb4c01683d5130e 0x23e0ea8275003a) (w 0x2de00e82d31931 0x22f432d8c130ccd 0x23040b080b7117e 0x4dc135831f0616)) (q (w 0x9d400e82d3005a 0x19dc04781cb038e 0x14b442740b783aa 0xb4c13a808f016e) (w 0x23e0ea8555003a 0x1dd205bcbad1719 0xfd209bc8150bb6 0xb4c2aa8bc5109a))) (q (q (w 0xb4348880f003a 0xf5462680ae83ab 0x1a445f681d5101a 0x2be01683d5101e) (w 0xabc58c8bad17cd 0x74169802d07aa 0x17340eac08f0006 0xf545b889cf0382)) (q (w 0xb403a813d015e 0x3340ea868c80eb 0x1a3c68284c70972 0x9d409e80af00ea) (w 0x1dfc313877280eb 0x1d434182750f0a 0x2cdc2b14075815e 0xb41ea8bc50066))))) (q (q (q (q (w 0x1d40f481bb027a 0x17aa057c01d05a6 0x24445598815136a 0x71c0ec826b0622) (w 0x111c18584eb0aaa 0x2c9405781ff077e 0xb404782750b6a 0x1d40f48b8d0b02)) (q (w 0x140203ac01d05a6 0x24140d7884f0896 0xc13a802d178a 0x7416981e9011e) (w 0x2bc0e38548815f 0x2be00e82d303d2 0x191c04e86410299 0x894033843d1746))) (q (q (w 0xa64276826b0b22 0x16d45928b8d038e 0x214057800304ea 0xcfc0c6818b011e) (w 0x1d400e82d3048e 0x89c0fb832c80cf 0xcfc0c5806704c2 0x741698247010a)) (q (w 0x2bc03a808f04ea 0x3340c5825e80cf 0x7416982b10736 0x6b4714414d8eea) (w 0xcc0a68905035e 0x1d40578067178a 0xc13a813d003a 0x88c4f44067811e)))) (q (q (q (w 0x12043f140758006 0x202c03b89c50dd6 0x2594019880f0d22 0x9845ad826b178a) (w 0x84c03a89870736 0xb40338161067e 0x7416985b5164a 0x23c005800f027a)) (q (w 0x152c31e856480cf 0x1664169835b0726 0x2ba203ac01d00ce 0x1d424384531366) (w 0x123408285cf086e 0x153460e8219129e 0x13c15781b903d2 0x2c9403385990616))) (q (q (w 0x13e00e82d30b6a 0x2f1203ac55100cd 0x19a027c075009e 0x247c41f40758a9a) (w 0x16643c2808300ea 0x74016804f00ce 0x1dd4041891e80ef 0xce3048032811f)) (q (w 0xcc016808f1019 0x1d402781bb00ee 0x1d437e883e805b 0x19c2cc80330f0a) (w 0xb44c3825d009e 0x252c4c34033803a 0xb400e804f0eea 0x1534406401d8066)))))) (q (q (q (q (q (w 0x28240338033003a 0xf0c1d7401d80ce 0x1a5c558880c805b 0x1dca019c6fd107e) (w 0xcc3ba878513de 0x16bc1db877a8067 0x376407c86b4809f 0x1d62ec876680cf)) (q (w 0x1de35980d30ea9 0x1302047c4a309b5 0x122440740af962e 0x4161368dd681f3) (w 0x212209ec5a718f5 0x259c34a414d825a 0x4ee02b813a8317 0x1e842518ab30f15))) (q (q (w 0x20120dcc79b0f1e 0x167c67741c1974a 0xa8c14180ac83ab 0x25fc41b41d9854a) (w 0x86e6f1854483ef 0x24a111ce170ed1 0x8964728a41042e 0x1d220acc1590f3d)) (q (w 0x2dd4355425f87a2 0x9863c887970f3e 0x9ae3a485b10ef5 0x2902136c9010dbd) (w 0x2f0440a4275842e 0xa9e07288f8852f 0xeca155c86713ed 0x33fc3cb42d38922)))) (q (q (q (w 0x1e443d0874b0f1e 0xe6e25187de865b 0x20521d1c0830fb1 0x3021d7c7f50bb2) (w 0x1d448b40c181ca 0x1f321dec569037e 0x6fc6cd439b8736 0x1fe42f1881c8787)) (q (w 0x1d04107825a87a3 0x2564380830f0632 0x10ec13482f704ee 0xaec1878740841f) (w 0x83e1078d9884b7 0x8e413487011482 0x25641e18bc487eb 0x10ec13482f704ee))) (q (q (w 0x17cc0f2820e886f 0x1c0418b809307ea 0x10ec13482f704e6 0x3662107c23907a2) (w 0xa7c15a863504b6 0x9dc4ac825d0bfe 0x9a438082f70876 0x96c1e1865e84b7)) (q (w 0x9dc4ac820f0036 0x83e21d826905ee 0x8e4676825b998e 0x154412d899484e7) (w 0xa1212dcced0472 0x10ec380825b061e 0x10da12dc4370472 0xdca12dc25b0aae))))) (q (q (q (q (w 0xaec15c8d990902 0x25643a08285179e 0x10ec13482f704ee 0x9ca1b9c20f0472) (w 0x8e414283730cbe 0x15ba139c99505f6 0x1d043698d9908fa 0x153c20a801b05f6)) (q (w 0x1c0412e8273170e 0x9a417b827712b2 0x83e12d820f0876 0x2b8212dc31b02c9) (w 0x7428a42738906 0x179c3bc41938326 0xb8c57742858ff2 0x300c3b884e3037e))) (q (q (w 0xc745998de1178a 0x10ec2ff801d0aaa 0x14642b5437384d2 0xdcc19443c3835e) (w 0x163c2b08285096a 0xdce13483fb0786 0x15dc1f884610935 0x1b641b983d18642)) (q (w 0xfec24e85e70fea 0x163c2b08285096a 0x163c1e8437384d2 0x138c4b043d184d2) (w 0x2f14625877107eb 0x15541718b331bc2 0xf441948b5d003a 0xf0c1b986cd0eea)))) (q (q (q (w 0x10ec1fd849d0bfe 0x163c2b08285096a 0x3dc4c5437384d2 0x5240a785770146) (w 0x10a417181dd0652 0x52614882b504d2 0x11f40c982b502ed 0x5843e8817a829f)) (q (w 0x53c19a86aa82ef 0x524193832102ee 0x17ec2428391072e 0xad41b9835f093a) (w 0x10a41938a048293 0x163c148814903ca 0x5261b9835f04d2 0x312c0a7c3950c69))) (q (q (w 0x52613483730292 0x5de3cd83f30f15 0x1dfa0a4c1491165 0xb2444c417b87e6) (w 0x176c34f432982c2 0x12dc66a43738d06 0xb5c6ee8de10aee 0x14f40f2848305c6)) (q (w 0x163c2b08a410876 0x22cc0a488c704d2 0xe442938e228723 0x231c0f2848315aa) (w 0x10ec29e858f0ac2 0x52413488b31482 0x15ac0a783c28723 0x14e41c884290522))))))) (q (q (q (q (q (q (w 0x9d452088c70876 0x52613481491166 0x216c43583ef191d 0xe4660d8500829f) (w 0x3302194c3290dd5 0x19dc2bf43958b02 0x44a13cc2790846 0x1b32149c1190526)) (q (w 0x31043b98121025a 0x7962c781e48787 0x10a21e8c74109fd 0x11141ac441583ca) (w 0x10de04185e30742 0x10f65698b7f1119 0x10a2222c00516fd 0x18d40f28c7d0522))) (q (q (w 0x107c23d845a8853 0x113e6ae85d0888f 0x102242c2750851 0xb64648404183ce) (w 0x74216878c890f 0x123600e84b6885b 0x10b400f85530d81 0x59c63d4491803a)) (q (w 0x7c1ea81390aa6 0x59e2168491003a 0x105c216c12d06b1 0x124600e810e882f) (w 0xac2103c20d040d 0xfa4017820d929a 0xf5409c89068983 0x138e00e889889b7)))) (q (q (q (w 0xf5409c82690921 0x9c10644db89b6 0x1cc34c420d8982 0x2ee05d82688983) (w 0x31ea1fbc3f70d69 0x1dca1dbc193076e 0xa5e14b83b70676 0x2514045810d0529)) (q (w 0x1184019408b8452 0x21f45cf84e30ba6 0x242c5e280090726 0x229414b40338aa6) (w 0x136c0b3801d003e 0x4cc0458296821b 0x7c0868665030e 0x2f1426d8167003a))) (q (q (w 0x22e23083c7078a 0x22c0b0809b09c5 0xd6c1e38b9f0ba6 0x83401180290292) (w 0x54c42785910066 0x9742a78b8d051e 0x121c0e480e7055e 0xb642ab816709b6)) (q (w 0x1644019820d0762 0x9741478153109e 0x154c2a782af171a 0x39c16c84870392) (w 0x155c26d800302ce 0x16bc50a88368047 0x1242019c19306d6 0x43626d808b8292))))) (q (q (q (q (w 0x64a099c00517a5 0x3bc12b404f809e 0x7400f899082a7 0xac405b82ae841b) (w 0x2de2a780ef12a6 0x54a147c20d1215 0x8920a9c4db1836 0x163c711859519b2)) (q (w 0x8c08689070066 0x19dc1478153016e 0x2f142a7820d0aa6 0x21bc11240338aae) (w 0x29bc24e84a30f42 0x154c33b8a39025a 0x212c09c87690f1e 0x1e443ca83d50bfe))) (q (q (w 0x254c209801d0f2e 0x22c019816701de 0x22c01882568117 0x59c07785530cee) (w 0x120439c40318066 0x8e018848d0046 0x35d2018c2cb1a69 0x2ea019c1b1036a)) (q (w 0x3bc4a9408b8a9a 0x43669e8774816f 0xa120a9c5530175 0x13d427d82691392) (w 0x2f405c815482cf 0x83613b899f194e 0x95e35985d90d89 0x7c30786091b05)))) (q (q (q (w 0xa560a0845c851f 0x19420a5c4610295 0x16841d242978a16 0x15f2165c5d50dce) (w 0x6a19dc96d0d8e 0xa6c2d985150a9e 0x16da1b5c5ad014e 0x277c20985450946)) (q (w 0x20dc2a68b870586 0x16b405385ff090a 0x202c2a787d505de 0x224c1b585b30a2a) (w 0x52a1d2c5b10536 0x15bc41b85450946 0x11f42d680a708f2 0x16cc28a880b074a))) (q (q (w 0x16c414d889306d6 0x5e428286de8297 0x52c0b081810b0a 0x202c1d284811bbe) (w 0xa6c44985b30a2a 0x128c24b414b8b62 0x121441b85451016 0x16c42d985150036)) (q (w 0xa6c44985ad014e 0x195413984b282f3 0xf84066835b098e 0x5e4209845b07be) (w 0x14542a287b51032 0xa6c40588930b66 0x16c432a41798b62 0x16cc28a88930902)))))) (q (q (q (q (q (w 0x202c59c81818536 0x243c3ea817908c2 0x5e62d8829b0296 0xc142bd842312d9) (w 0x14a452042738b1e 0x17f413986770a7a 0x11842d680a705de 0x20642d9851515aa)) (q (w 0xa6c44985b10f6a 0xbb6176844e86d7 0x163c0bc82ef06d6 0xa6c44985ad014e) (w 0xdac0c082ec86d7 0x29c2c7817905de 0x202c14d88930b5a 0xbb4053436b8b62))) (q (q (w 0xa6c44982ef0b5a 0x60442d42ed82f2 0x202c25182ed08c2 0x20dc14d85450bfa) (w 0x202a0c0c5b106d6 0x160414d854513d6 0x16c41b588370302 0xb0a0c0c5fd0bfe)) (q (w 0x243c0c085310aa6 0xdac41b81790296 0x1e3a0a5c29b0b62 0xc7c00841799bc6) (w 0x160c38941818636 0x204a0ccc1950332 0xbb63ab86b501ae 0x210a1b5c6091a01)))) (q (q (q (w 0x200c1d08a5b0aa2 0x23404287dd0d3a 0x19dc41e828d0cd2 0x5c4447408d908e) (w 0x81434e87831006 0x1e7c038808d0112 0x32e2046c847003a 0x24c11f869d02e2)) (q (w 0x20a41138b6f0452 0x82415a82890f3e 0xac44bb85511086 0xc0e580ef1706) (w 0xde44094093803a 0x24a0b8c01d003e 0x2362b38171011a 0xd2a049c1df067d))) (q (q (w 0xc0440840a7814e 0xfbc32940a7814e 0x11bc42d886b093e 0x2ac1ac41718fa6) (w 0x11ba0e5c1270d6e 0x5ac2f742098f82 0xe7c1e7416b8d0a 0x57c1ab846509ae)) (q (w 0x1284381415f86de 0x5d435a4289893e 0xc0659980a6851b 0x29a1a5cdfd1865) (w 0x184c3ab4357918a 0x5cc40943798ec2 0x184c3fa439f8d3a 0x2cb417643a58ffe))))) (q (q (q (q (w 0x1a44039856285db 0x184c58e43b7965a 0x2f1416f85991b56 0xa3e309828e85bf) (w 0x20321e2c12d09e5 0x18244a4428f851e 0x86400f82df0eea 0x1c9216fc28f03de)) (q (w 0xc241efcc570c12 0x7c185859902fe 0x5fc18788ee82ff 0x7c16f8571003e) (w 0xb7c2b8801e82ff 0x202c304883687c3 0x20ac304880687df 0x5fc0b085ee88cb))) (q (q (w 0x11e6187801e82ff 0x7a23ec1bf07dd 0x31cc3f444878612 0x18b431f854f0476) (w 0xa0c24383df03a2 0xc2c23e82a3054a 0x65400f83310bfa 0x11942ad828f03da)) (q (w 0xf8416f817f08f2 0x23d430486b082ff 0x74600f801d0eae 0xda457d842f014d) (w 0x117433b81ed87be 0xc2c2848513106e 0x1b1417288a90902 0xfba11dc8ef003e)))) (q (q (q (w 0x144c22e867703da 0x22a4240830b0a12 0x8ec30486b505ca 0xc3c0f6c01f11de) (w 0x37c28a80d3019a 0xa3c1f081d102fe 0x5fe16f801f003a 0x743ab86090ecd)) (q (w 0x153c18141d1803e 0x1fa216fc0830477 0x1e0a181c0830a9e 0xbe21efc7750c1e) (w 0xf7c2fd825d02fe 0xf7e00f830f0b32 0xf860e8847d123d 0x10be3ba86090f09))) (q (q (w 0x34c06f81ed0a29 0x741f78499019a 0x744147825d003e 0x7b41f0842e83db) (w 0x7b614782df07be 0x9fc05f86770609 0x23c42cf830f12da 0x9fe145801f003a)) (q (w 0xc0c11041ed83da 0x5fc0e883ef037e 0x30f42c18b5e83a3 0xb7e2bf80a6851f) (w 0x23d447f81bf1965 0x16640bf823b003a 0x1dd20e8c01f03a2 0x1b6a11dc77f0c26)))))))) (q (q (q (q (q (q (q (w 0x167a181c6e30c26 0x157c05343df83a2 0x315a17cc2f904c6 0x8ea1f0cd570c26) (w 0x742fd837905f2 0xc3c0e881ed02fe 0x1e1a0f6c01f07be 0x13bc26482fd0246)) (q (w 0xf7c187832303da 0x7440bf801f0bf6 0x202c309883082ff 0x48e09183a483a3) (w 0xf820f6c54d02fd 0xc842cf42f985ba 0xbe217ec01f03da 0xc0a17cc01f05c6))) (q (q (w 0x8ec1918263141e 0x167c1d285fb061e 0x7c00e81ed06f2 0xf7e00d8a40874b) (w 0x2ccc62583f503a1 0xde42fe83a5014e 0x7c2cf801d02fe 0x28040f682fd05f2)) (q (w 0x1544478417f82fe 0x28220e8c17f178a 0x2b043aa41ed82fe 0xbf60bf863285f3) (w 0x9fc2af8915014d 0x7c17e81d10b32 0x7442cc83030246 0xde2091c01f0646)))) (q (q (q (w 0x7c00e88f50b32 0x166411d41238246 0x74600f830f0246 0x48c0e8855109dd) (w 0x7c0bf8bc5061e 0x7c0f6859e803f 0x224c091cc7b003f 0x2b4c39484c282ff)) (q (w 0x74641481311126 0x2e0c33480ed0879 0x224c569888d04ee 0x224a0e8c55703a2) (w 0x31ea0e8c1d105a2 0x7c2aa81d11b32 0xbdc44d8d2c83a3 0x2542002c00b000a))) (q (q (w 0x111405341ed803e 0x9fe00f8a2c8477 0xb4635e85d70d89 0xbf63ef85d70fad) (w 0x19a181c5d7105d 0x15a21bcc6d7063e 0x83428a43a5899e 0x2144ed43e18326)) (q (w 0xfd600f884087df 0x1f7a217c4890d3d 0x20c3d1443d8bb2 0x4f600f813c888b) (w 0x29a232c57b014d 0x226c05344798afa 0xce600f833888fb 0x21aa213c567084d))))) (q (q (q (q (w 0x7c42d4487803e 0x12362c780a68913 0x29a20fc41f014d 0x15d405344238846) (w 0x130e00f85f0893f 0x512263c01f09bd 0x9dc0534145803e 0x13262c880a684ef)) (q (w 0xcd213dc27b014d 0x159c4b94335803e 0x135e4cf80a6899f 0x29a26fc9dd014d) (w 0x25dc05344e39482 0x10e600f843889d7 0x29a276c01f0a1d 0x112405344ef950e))) (q (q (w 0x7360e680a68893 0x2f32235c01f08d5 0x2a7405344ff803e 0x14262b3864a8a0b) (w 0x213a285cafb014d 0x2394053450f8ace 0x14a65fc80a68a23 0x29a296cc1b014d)) (q (w 0x14cc05345399392 0x13a62b384e88a67 0x29a2a4cb15014d 0x7c25c454b994e) (w 0x156e00f87148973 0x123a2afc01f1309 0x159c483448f803e 0xa0600f82808ac7)))) (q (q (q (w 0x33322b4c56715a5 0x159c0fe456b8ace 0x140628080a683fb 0x2d204ac01f0129) (w 0x18c405340b58ace 0x15c639480a68adf 0x2a20c2c01f0309 0x6c05340a98ace)) (q (w 0x15ce4ef80a68037 0x29a2bac887014d 0x159c220447188e2 0x15e647080a68883) (w 0x29a215c01f0855 0x7c693457b92f6 0x15fe67080a68afb 0x29a182c305014d))) (q (q (w 0x23ac05345618ac2 0x161665780a68b07 0x10322c5c01f0c5d 0x4e4053440d803e) (w 0x9a62b382688273 0x12a21ebc56707ad 0x29a254c0a7003e 0x554053419d833a)) (q (w 0x163e2b38d2c82ab 0x29a0d0c1a1014d 0x236c0534205840a 0x164e51c80a68b23) (w 0x29a13ac275014d 0x105405344298852 0x89611280a6882b 0x29a23bc01f08ed)))))) (q (q (q (q (q (w 0x7c0a741e583ca 0x9e613c80a6829f 0x29a1c8c391014d 0x7c557427384e6) (w 0xcee19d80a68b2b 0x5c2046c08d014d 0x159c099401f803e 0x5c624280a68267)) (q (w 0x29a223c447014d 0x834053444f889e 0xf7e1ef80a6841b 0x29a242cd45014d) (w 0xf840534245848a 0x1da43f28798814f 0x16bc09143e18f1e 0x16662d481228acf))) (q (q (w 0x8fe121823f0019 0x145a121c2690245 0x60c1464517835e 0xa3623084888307) (w 0x90a2cecd6f0245 0x5bc3ab459f8b56 0x5a43ab45ab8d4e 0x16fe0b987568b6f)) (q (w 0x1a022dbc5b70d95 0x215409145bf8b7e 0x1d2c5948af48b87 0xcaa0cbc5b7032e) (w 0xa44175432b8426 0x16ac0cb85be8523 0xbae3a98122832f 0x2a644880a90035)))) (q (q (q (w 0x224a2d5cd6f0485 0x153c1ef45b78536 0x14542d685430b6e 0x48a1efc29b0b66) (w 0x282c28a45b78292 0x17161ef82428b7f 0x146a2e4c3270355 0x6b415e87d10076)) (q (w 0xc842e442bd8426 0x3c00988808b93 0xaec0ed45cb8012 0x83c11c87410a2a) (w 0x9a41fa41db8536 0x131c46984748577 0x113a23ac29b093a 0x113e5c3848908c2))) (q (q (w 0x175613a849d091a 0xcd22edc3271881 0x153448983a9124a 0xc842e48551178a) (w 0x244c5e243a98bb6 0x15342a8844f101a 0x9d424e848d05de 0xa6c2ed83fb0752)) (q (w 0xea617785c50b92 0x76e09181db1b31 0x76a12fc25f0669 0x76e19083df0a9a) (w 0x76c18b85d50ee9 0x17142e4829b0752 0x97c18b85d483b7 0x97e18b87690eea))))) (q (q (q (q (w 0x6b428d83eb08e9 0x17e41938a050426 0xc840ed85810a86 0x15d436d41ad8b92) (w 0x17e424e825f0fea 0xc5c0d685d50a86 0x172414d81db0b02 0x6b62e28321064e)) (q (w 0x22620edc4b31015 0x4c155425f84b6 0x93403680a28557 0xb6c170800c849b) (w 0x22fc0b48666864f 0x22fc0b980148753 0x113e2a9801a87bf 0x26c579839708b1))) (q (q (w 0x3c00983a8872f 0x5a43fa44758012 0x15b43a844b38db2 0xdc088451b832e) (w 0x20b422788c6806f 0x1fe413485d9041e 0x13ec27a8269039a 0x1b4c414454386ca)) (q (w 0x2f1462f8449037e 0x15543ad882d04ba 0xa140b385d90b22 0xd941b187f904d2) (w 0x6dc0d88b6309f2 0x126c36e4167836a 0x138c1928461093a 0x2d8c27c84f70b06)))) (q (q (q (w 0x163c40481b50362 0x175c41685e5036e 0x1782142c167103a 0x202419286dd02fa) (w 0x20742eb882d0bca 0x14e45b188290eb6 0x163c0db82850066 0x6d427a816709f6)) (q (w 0x59e08780338362 0xb6423081830e31 0x1d6c4148b25099e 0xd940b385ad0b42) (w 0x1c944048b6309ee 0x1fe40db81b50362 0x1b4c15a8b2482fb 0x317c2d881bf053e))) (q (q (w 0x6c45b18551178a 0x9743ad81b5036e 0x13d40be85910a72 0x24a4441417d89f6) (w 0x16420c1c1b70b22 0xa3a142c7791296 0x7bc142828f89ca 0x15342a7881d18be)) (q (w 0x5f43bc8551178a 0x5f60da81b70362 0x6dc2a7828f18bd 0x20740f781b50362) (w 0xa162a88bc50a9a 0x1534147c6fd1039 0x164412e8551178a 0xc6467d4285850a))))))) (q (q (q (q (w 0xd941b182850ef2 0x113c147417d82fa 0x13d45e285f9039a 0x1de427c836509f6) (w 0x732142c59104ba 0x13ec27a8557031e 0x4ca0c7c28506ca 0x1204174428581de)) (q (w 0x16a440c428f98fa 0x63c019810f053f 0x12044dc86b88067 0x60c02683f1033e) (w 0x59c40484fb06be 0x6c45b18bc50462 0x5f441081b5036e 0x16841998b24809b))) (q (q (w 0x20845e28231009a 0x6c45b1803302fa 0x15540b381b5036e 0x202460887f8809b) (w 0xcc392817d1042 0x20740da81b70362 0xa7c29c4033809a 0xce01984fb09ea)) (q (w 0x169c3f3828f1051 0x59c019875b0b66 0x1362a181228067 0x743ad85b11031) (w 0x22fa019c04d0066 0x2264043804d8cde 0x5f60a9812282cf 0x60e043887d07d1)))) (q (q (w 0x15a440a80f91019 0x10c41f88a8d012a 0x10142a9841f0866 0x153c1f4887d0802) (w 0x2560198739069a 0x21c37c879d0d45 0x2e4066809500e2 0x3ac2298739003a)) (q (w 0x740668620812b 0x2eb207cc071012a 0x174c50c82ad03d2 0xb1434e85d10726) (w 0xce415a84bf0cf2 0x3ac22980cd01ee 0x7bc01d08d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(2,1053948977983152251),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,121510464962674),(14,1581239),(15,1010189298781438891347935494169),(17,136903090692231),(21,118761685377159),(22,128656887890123),(24,55315034689386229911437448),(25,229),(27,55616823422429918951276679),(30,100614307520609),(31,1121499123834839191),(32,128102769434758),(36,995414279334772936),(37,4501550551669362401359),(38,864771402066083873),(39,1135024766324760608),(41,6494024117452704669832),(51,10470228001),(58,1135007169910628406),(59,100065759412247),(64,1116998272919207993),(69,16174735483),(70,74962034860708041845571698),(71,4612167956919938048059),(72,113261375783055),(73,869295894494969993),(74,532377995367560072400005685393),(83,124259176169558),(84,1117014217448669303),(86,282270278373146871828672757766),(87,9298212968724599636060),(88,76171182126832587268309018),(89,869295894494912657),(90,7933027775691516592243),(91,968389382498607239),(93,15704973435),(96,64987511238522682488291475),(98,64383048328715367900954771),(107,544983387358937113),(110,136355146293354),(112,118477903405421912725274630),(123,4868310682871842163201801091293231),(124,532377995367560072400005685391),(125,1745010702),(130,102814538539041),(134,12483256416),(135,12885901430),(145,999542),(153,6863013050369096867955),(154,8412557569709464420508),(155,138550948356192),(156,102816619053134),(157,102264984453263),(158,8188272695),(160,109413085282471),(162,53332488683600),(163,4612221996816663003168),(164,16711630971),(165,7986438199),(166,4501487489178541875259),(167,1010196854678518973768973959200),(169,13893034107),(170,842273745968218226),(172,136352327729185),(173,2147696654),(174,2147663886),(175,160630393025609833785637342896454925205510),(177,14362001441),(178,10470162465),(179,7637816817918155997217),(181,7084198277838335582230),(184,1139547609688113266),(187,8855365002463449587776),(188,58033051536480717282738208),(189,8855274878243026100282),(190,13893034102),(191,16644489338),(192,1026926829188128915),(193,564564738620434863205414740107),(194,1116993323237687393),(197,100065222778896),(201,14362820694),(203,12214255649),(204,128648968003619),(205,1121528263040491673),(206,56524034345510701504708722),(208,102816619323506),(209,8855364996965891448886),(210,113261912449102),(211,873791246241448070),(212,873793445264703622),(213,12886179873),(214,139104395567159),(220,76171182000724101455937568),(222,47830903496718),(224,1135035757279961163),(225,10846928735012546469894),(226,10847144912192706764806),(229,549489187284582419),(230,1099002568255373426),(231,100066833784966),(232,1116995523670524024),(234,9298240005716868776032),(236,19608425295947942055127092274273533958),(237,12885737505),(240,75264672225056010184048814),(242,1139547609419292786),(244,1121499123901980838),(246,64878367432783),(249,10994736881380184383498),(251,138550679928951),(254,128655746293824),(258,842273745229897842),(259,579418808948415062281202778248),(260,16617317561419301641822431885672923142),(262,1017931176080760946),(263,15705235579),(264,8117432186374928293921),(269,55010737014474539411300384),(273,864793387331747862),(274,626472923923406661850783613042),(281,508963386433069073),(284,15704481888),(285,968387179649851506),(287,8412526042863006523531),(289,966771),(290,824258247879999602),(294,72845455256526777952116872),(299,138548666654744),(300,594269858843580798572375916678),(301,106115019964449),(303,12147884065),(304,9150666030033823858744),(306,409871000759820320),(307,2474736252199783321325537279164456),(308,1007731),(309,102266796171322),(310,100066028085276),(311,1121499123834757255),(313,76473745587105728426328178),(314,1139547609687761010),(315,102816619585650),(316,1053960522586808434),(317,102816350888050),(318,837769598330101906),(319,8389574747),(320,8188272743),(322,7932937721842857205875),(323,810742502202245148),(324,117269494288334069109948482),(326,119303521927200),(328,1116998273120780456),(329,7969808679346279465096),(330,7969961809431198228630),(331,36574175471427284665638967),(334,4390680905253208326191),(336,544983388030165042),(339,64986551913254707258335368),(341,564565645203929936007949082760),(347,18942837722587165978532398015749111814),(349,942135),(350,74962293209714409715531921),(351,299617459219596615550576746528),(352,310372248648528833011484091986929035346056),(353,128655075237994),(355,50031738667022),(356,869290946692645017),(357,9150287690829002579996),(359,128655746359329),(360,1135035759159369752),(361,4538317926931043573774),(367,124258908258418),(373,14362787962),(374,9150404799261445906479),(379,15704932475),(380,837769589873180694),(381,15705055355),(382,1135035762783248462),(383,355814610286411801),(384,9335174026812032729202),(385,128651250065510),(386,1139547610090717298),(403,8412584594056007590027),(404,96218610008097),(405,1135012671697354929),(406,138551351492672),(407,968376736504201363),(410,4362534944),(411,4362469408),(413,74961555222845776997793906),(414,118210990121095),(421,616552476876518354750654259224),(424,1121514516997619865),(425,62871263855890825760309384),(426,43433863675930),(427,563012632094400571),(428,549489187821797402),(437,563003285842821152),(441,1135009370343432208),(444,95117956874273),(445,113263121064070),(446,117661167575174),(447,113262583201825),(450,8855491059272215289915),(451,131955220938833),(453,869294244086161441),(454,310374242490502703344517289643383903584392),(456,6899911046515800588402),(458,9039467613148895076444),(459,4361238062473167932601977978077324),(461,1135020362305347662),(463,136349106503713),(465,1080977167783157775),(466,9297713003737905750030),(467,14497276099),(468,702641815480746017),(471,16912441440),(472,128656552321162),(473,43985767317518),(474,16173883407),(475,8855256906179942285359),(476,4169428084752130891790),(477,7121217923956435853345),(478,1135007169910267943),(479,1080966727188471920),(480,72544182690003443488702478),(481,12483526683),(482,409871000759820310),(484,43985767284750),(487,43985767317574),(488,1117021363334725696),(491,1121512318041210995),(493,436899747295928352),(494,8389599347),(495,657604719695413281),(496,8633941019883402051631),(503,61057211016662830317445259),(504,1121530463741739208),(506,8188223543),(507,45943645766381285163786272),(509,16174760059),(511,508960090113048608),(513,409875398806396960),(515,72845418363038630533013646),(516,7084342435913606955041),(517,8892357580805304238225),(518,4612122917624860860448),(519,131955422773392),(520,65289410557456870878118033),(522,76473745596113477034147954),(523,4501523517975896342587),(524,1139547611030290645),(525,1080963973643624487),(526,12470512451469814947858),(527,118211795902578),(529,118211661160562),(530,117661972979858),(531,116562393710707),(532,1139547609419317362),(533,7718264919),(534,549489187821797435),(535,9297807596374725582864),(538,995414829023428760),(539,3948013107173992554522),(540,8187994167),(541,15704998011),(542,1135020364050161742),(544,76171514195255766464135283),(546,113262784274447),(547,968391028141899890),(549,83018429882400),(550,1012659133566734209357168435218),(551,129207449084018),(561,123314123386405015691821122),(562,134155586650226),(565,7718363195),(566,9150449852302700060736),(567,123314123386405014953541657),(568,107214867447922),(569,50031470288921),(570,13087506465),(571,136351656656992),(572,134154512908402),(574,7158178972145177116786),(577,9187505488733100589209),(578,1121515066619011186),(579,53332220182560),(580,53332488683552),(581,972895730301067417),(582,139104933027954),(583,531478088451285017),(584,12281921654),(586,549489738181656650),(587,50583642456123),(588,463901001544753174),(589,436899747295928349),(591,134704335839346),(596,6567603902872291614746),(598,869296444452053111),(600,508942495712141337),(601,10469720097),(602,9335079443521531822237),(603,12886147105),(604,3579082731498989117472),(606,16913244316),(608,1080943082922696719),(609,68727664902236),(610,67078129066049),(611,53332488618016),(612,136905641074802),(613,837748698682490902),(614,62266394888008314709786656),(616,131953878499355),(617,43433863675926),(619,1017928977057505394),(620,927843780974084118),(621,117661637238967),(622,117655663566870),(623,8670811988389457387634),(624,783676368243613728),(625,1139547610761887858),(627,1022419930287661190),(628,9298262513267900473459),(629,842273746773524594),(630,8188248143),(631,124259109585010),(632,67078330392679),(633,43433863626774),(639,436899747497377824),(640,6899906537966760149106),(642,124259378307186),(643,563016481593196636),(644,1121514518608420979),(645,1121520564580032626),(647,76171514195235423082831987),(648,1139547610090455154),(650,14362787926),(651,1139547611030020277),(652,131957033337000),(653,1080977172481114166),(656,76473745654660272995360846),(657,136353267245134),(658,963870379506663450),(660,76171477238698530483658866),(661,1121528812863496361),(662,842274297670066290),(663,8412584594056007590023),(665,842274297670320242),(666,7158178969948368552070),(667,128655343706179),(668,1099002566443196530),(669,15705071739),(671,100616656707630),(672,139103456157864),(674,12214788186),(675,1135039063399415980),(676,8338874179505261527154),(677,1017931175476478066),(685,4362461201),(686,481935193277063238),(687,74962256181087482048905248),(688,16376160370),(689,14362271859),(691,8188125271),(692,16643973235),(693,113257684557902),(695,623996740100554288130782445682),(696,626466575550026991478833766514),(697,68312278770055771986509938),(699,105565599522880),(700,579414578187675272741955616882),(701,842273747041992818),(702,55313890563351764820819982),(703,9335174021863425343602),(705,1139547610493419634),(706,1121515067424546930),(707,1080969475833340078),(708,508960090381475865),(709,8389574763),(710,118211795427475),(711,15704481907),(713,1121520564311597170),(714,35737282281489),(715,109413756493959),(716,8188223591),(717,508960090381090833),(718,12214812787),(719,942167),(725,1491059),(731,16711630966),(732,62871558931738411075223692),(733,1085417543277436960),(734,8412584586908913606795),(735,963870379506663438),(736,4353895502396998934550),(737,138550679879734),(739,7896026202248055218208),(741,13087801377),(742,10133700622),(752,66524816007200),(759,25840670916625),(773,12214788192),(776,35969712453515984687718432),(779,43433930907690),(780,14351864145614343323654),(781,68727060914268),(782,14499438098204019736582),(783,62871780292669494613074056),(785,14942159955973048975366),(786,15089733908562725388294),(788,66496823744058005491163275),(789,8855274904080005603375),(793,1925166),(796,3350823),(804,80273610948710),(807,10402136086),(811,4169256924873861890073),(812,65288783476248604570755208),(813,1080944184179867760),(814,927841582420713487),(815,1695790),(817,113801601138705),(818,7564079388915934544008),(820,1116972981198831736),(821,118761685434439),(825,1053922586415644778),(827,1917155),(829,864793391291703329),(830,1859759),(836,1134986279189749793),(841,1139536062601035915),(849,684627416971264024),(850,1026942225639629000),(859,2147696662),(868,8188248129),(885,10201727009),(890,837749804301860922),(892,864771402066083904),(893,47832447057946),(895,927821796849270862),(896,16913350779),(897,14315123807345938333762),(899,80273610948698),(901,869293695404310624),(902,50583642390587),(908,563003285842886688),(910,48384350666807),(911,7121253954954089070625),(912,1080992018103337110),(914,1135006073687965820),(915,1026942225236975816),(922,53329468243985),(924,972895730905047175),(925,475422173577717847109814812808),(927,43985767284783),(928,128655746359360),(931,128655746220065),(937,14362787959),(952,12483256422),(991,914297800673083418),(1016,644071375254192175),(1041,95662813478938),(1043,8855405529915917942896),(1049,68727396507707),(1053,117657945956491),(1064,508960089509019718),(1065,1026942225639678146),(1067,4353895526037841174575),(1068,13893058683),(1073,102261024579611),(1075,8412692696941886718105),(1076,508960090381475905),(1078,554004880936001568),(1080,1080943082252017745),(1083,6899901992032109551670),(1084,129205099520078),(1086,8412670175645416308881),(1087,463901001410535466),(1090,1080949679992873053),(1093,14362288247),(1094,16644751479),(1095,50031738748942),(1096,136353804632183),(1097,16644489335),(1099,481917598943272974),(1100,12886081569),(1103,118211527385238),(1108,1121523864993988761),(1111,1085473625417785504),(1113,16912957563),(1119,80273610948704),(1126,1135024766056366199),(1127,1121530462063755417),(1135,14430003350),(1140,3948067152569081397327),(1150,10469769243),(1153,50031738748950),(1154,95668787273862),(1158,12885639201),(1159,131953610121328),(1160,16912711773),(1162,63225878470682),(1163,100061598310439),(1166,65289669010057027776749704),(1168,9298028294199628144764),(1169,36574359938868021761269815),(1172,950361788171845811),(1174,1026919682631073959),(1177,463901001343385614),(1178,463901001410535438),(1181,1139544862318485724),(1183,65289927034748691030958154),(1185,1080977166776877137),(1194,119311374540934),(1196,128655075270710),(1201,463036122690466711801891700758),(1205,824256600021844102),(1206,102266796662930),(1212,508932598966394894),(1217,896278454763905098),(1225,819750799357165583),(1226,131957099815024),(1229,136352327721024),(1232,100616656593031),(1234,68727396376667),(1242,1080992561818869856),(1245,819734300173066256),(1247,136355548946544),(1249,11678310537),(1251,4612167956919938048026),(1253,1121502421430042769),(1256,8633859946850014077069),(1260,4612235510914348630090),(1264,1022435325195247754),(1268,97318457368710),(1274,55616491349509745386070151),(1276,1085473625417654417),(1277,544999334170386520),(1281,10133700634),(1282,14832705692),(1284,1974318),(1285,47832447057934),(1288,118761685926023),(1290,563012080190742560),(1293,1121530461929537689),(1296,64985297376998169187655754),(1299,105565598990369),(1318,14351864159359312551942),(1342,8633918497494601515146),(1344,102816485294234),(1346,819754099772031030),(1350,9335151511563212128460),(1356,102264246067216),(1369,508960090381475872),(1375,70427898814747242860322966),(1377,119311374639250),(1382,138555110105300),(1384,1139544862318362829),(1386,9187505488733838868674),(1388,1121502421899804825),(1391,869291496448458905),(1392,1121523865061171353),(1398,65288746528717261354746001),(1400,869287647553724561),(1409,50029926785038),(1411,7933036814230610911367),(1414,4501487493026295537711),(1415,1135012671227568284),(1417,873796744135131270),(1420,968389382431228038),(1428,106114214731921),(1430,100062000963623),(1435,113259361722383),(1436,508960090113040416),(1440,62126769430560),(1441,508942495175196686),(1449,117659958960218),(1450,927847080649941007),(1454,837768498281513018),(1455,98967590600794),(1461,121510397894802),(1465,138548934877277),(1473,968374537145409671),(1477,7969961829223346929810),(1485,9187505488733570433170),(1487,128106997809320),(1497,6752183951195412414550),(1506,1425454),(1509,4501523517975896342554),(1511,508942495779250208),(1512,138548935098401),(1517,968387179649744979),(1536,10470252679),(1537,124806650757288),(1544,563012083009724507),(1546,123615100178949695544115210),(1550,68915671629080378624761991),(1555,131949382230128),(1561,810742502202212376),(1564,1026919682631098536),(1565,1026926829188128907),(1566,927840490828922958),(1567,927841584031326247),(1571,117659959230487),(1574,113256879095883),(1575,58827831853082),(1579,98967590600800),(1580,7933045820878902190230),(1583,98967590600806),(1588,463918595677175822),(1589,36574359938862522055385113),(1591,1121498024188764299),(1592,113256140496911),(1600,4868293345967603203088656224075916),(1610,833228057832972320),(1618,2434136767347830231678982132613144),(1622,66498483964537087903039633),(1629,63225878470685),(1632,4612235521361185693788),(1634,113262180917326),(1635,977343248056573984),(1652,8855256872091256094734),(1654,128656685883470),(1658,7158165463545855164550),(1663,563006584780447799),(1669,131951865233435),(1681,9298086797558168289312),(1684,432388998896672800),(1685,7600923351755667136544),(1695,941311152100073486),(1702,138554572234864),(1717,131953878589552),(1718,481938492550144029),(1719,12214788211),(1721,837755299107913761),(1728,55011880658555117379379254),(1738,85771571437601),(1740,136355146326136),(1741,15704481894),(1746,837748702038147105),(1749,8855491099955487432747),(1751,927843781712404495),(1753,128650847346794),(1760,138548129783824),(1768,436899195593605137),(1772,85772108308513),(1774,102264782938136),(1775,100065759649816),(1776,102266796204086),(1777,4612194978517702271008),(1800,14362271834),(1802,8855364976074700480550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1407b816b0d55 0x3e42a783e90aae 0x3ac00e80cd012a 0x2f145e78826812b) (w 0x1a8c0b685570a9e 0x1ce400e80b90df2 0x3de15a80eb08a6 0x7411182b50669)) (q (w 0x17c00e84b7060e 0x3dc15480eb019a 0x25407b8061012a 0x1e441fb880e81ef) (w 0x741eb81851026 0x13c440540f98e72 0x5ae0c28813101e 0x17442e9849f03c1))) (q (q (w 0x3e420f836702d6 0x2f1439c8153069a 0x155c2a784b70066 0x7405c83ab00be) (w 0x3dc04a80eb08a6 0x114c39c80f719ea 0x43a04ac0b9069a 0x54c2a783f1111a)) (q (w 0x10941ae8433003a 0x25605c80951586 0x18a207bc0330305 0xd741be40f9830e) (w 0x115c05c802f084a 0x10bc260402f812a 0x20ba04ac15d00e6 0x20e43af86970466)))) (q (q (q (w 0x60e380812282d7 0xd842a98753151a 0x10942198b6b005e 0x18aa0c2c54f0172) (w 0x6240a8418f858e 0x1a5439a880a833f 0x6d610781228363 0x154c0c281b79ade)) (q (w 0x26ec0ec41e1805e 0x264c039807d0d0e 0xbbc0228557178a 0x48c331818a83b3) (w 0x83c066813101f2 0xc07881850aa6 0x62a111c0b9005e 0x7640ae428f8bde))) (q (q (w 0x2f1414781d98d6e 0x2a34587429f8aae 0x17c18342a9893e 0x26c04e818d0552) (w 0x18402a83670076 0x21f404380f70756 0x18614f8033069a 0x153c2a980cd0446)) (q (w 0x61422b81e1083e 0x2e4017800301e2 0x107c2a78060831b 0x2542ad818a80c3) (w 0xc3418c816b065a 0x153c2ab8095978a 0x5ac43e861e82d7 0x63407e80ff00c2))))) (q (q (q (q (w 0x154c22b834d019a 0x3c40c281e1083e 0xcc05c802f0006 0x61c2dc872680c3) (w 0x21f404380f700ca 0x76207ec033069a 0x3f40b5418b9126 0x12341f840fd883e)) (q (w 0x28141d580f70316 0x18407e84bd0976 0x153c2a98453019a 0x61422b81e1083e) (w 0xbc00180f1069a 0x240c2a240618172 0x3f6107812304d6 0x3f20b5c4cb0cbd))) (q (q (w 0x6142a980cd00c2 0x154c0da4061805e 0x16e41b340fd830a 0x21c07b83ab00aa) (w 0x2264186816480ab 0xcc43e80548317 0x6360a5826a80ab 0x65c02a818b01fa)) (q (w 0xc078806102c2 0x115c01780b9069a 0x1560c281e1083e 0x1861ef80e90dd5) (w 0x15403080cd02d5 0x5207ec0b9030a 0xadc15140158cc6 0x6fc3438679054a)))) (q (q (q (w 0x574023899300e6 0xa3c5e281b10d6e 0x5c0748557178a 0x18407e82ef002a) (w 0x15401780b9019a 0x300200ac18503c2 0xbe424f8307027e 0x18644985b107e2)) (q (w 0x1d5c17c88770929 0x1dac05640fd8eaa 0xa8c4b182f10506 0x3f40df887f054a) (w 0x1adc0ae811d008e 0x5e00b841300c2 0xc1c24f83f102fd 0x1fec481877b0c9e))) (q (q (w 0x199404e8229002e 0xec45e2835b078e 0x2c1c2ab8207073a 0x33401080270a9e) (w 0x154c1078453005e 0xd3400a887d00aa 0xcc0c281e1083e 0x1bd42ab8578802f)) (q (w 0x1c1c35b8903023a 0x154c05c80cd002e 0x5e0f0834d00aa 0x119457083231599) (w 0x3c458983a9173e 0x27c01081df04b2 0xec41ad83c70cca 0xbc05c83e90a9e)))))) (q (q (q (q (q (w 0x15433b845708a6 0xd3400a887d0aa6 0x5840c281e1083e 0x1bd200ac033002e) (w 0xea449981ef061a 0x9c0b386730c92 0x2e45e2801500e2 0x5c0cb80550aa6)) (q (w 0x320200ac557005e 0x19400bc06303f2 0x4c40b0830d1132 0x61c18680168043) (w 0x25200bc13100ca 0x845c58017019a 0x28441d382df08fa 0x154c2ab86770ae6))) (q (q (w 0x11641f183e707ca 0x5e2a981b7002a 0x1fec3bd8dd10d29 0x36943ba40219016) (w 0x65c0df82a504c6 0x9e6b781b10996 0xbe200bc01d002d 0x153c00b402f832e)) (q (w 0x5e00e800301ea 0x67c18680270675 0x1560358bc5003a 0x154c01386770a91) (w 0xeac07b80550262 0x40c240886708f6 0x155c5e2801708aa 0x3d400780cd002a)))) (q (q (q (w 0xcc00e800301e2 0x25b45668478802f 0x16f202ac01d0646 0x1ac18f8099049e) (w 0x151a030c03300ae 0x2561e98323063e 0x5144da85071025 0x25424e84b5015e)) (q (w 0x740138bc50aaa 0x1540198387081e 0x17c0358461001e 0x12040c480610262) (w 0x3c433847f08f6 0x63c3fa40278066 0x18c0f5821d028a 0xe1c5e28091166e))) (q (q (w 0x15540a281d480ab 0x1274230838700aa 0x1a9400e84810152 0xc34191819f08fe) (w 0xcc007886700d6 0x154127835280ab 0xb0418d831f001a 0x424433806b004e)) (q (w 0x33422981030216 0x3c40c480f5001e 0xcc00b801d0006 0x41c0c48092804f) (w 0x15600e800301e2 0x6a02fc0331875 0x15402f4061884e 0x46c18f832680ab))))) (q (q (q (q (w 0xc078818900aa 0x9e0198027003a 0x24d40df818f1c29 0x2f1459b802f0042) (w 0xb2418680cd003a 0xc07880170312 0x17c059805f003a 0xc07880270202)) (q (w 0x144c4544017803a 0x9e17088ae8043 0x3c400b805f0312 0x6a200bc01d0006) (w 0xd9a017c0e9074e 0xcc43340558066 0x46019801080bf 0x1a006c0330019))) (q (q (w 0xcc56a40078066 0x246019885280d7 0x12d204ac0330905 0xcc5cd409d8066) (w 0x2be0198c1c8153 0x1a4a059c0331871 0xcc20540b98066 0x3d6019838c81e3)) (q (w 0xb0207ec0330269 0xcc43e41018066 0x426019892c8207 0x1052085c0330a5d) (w 0xcc112411b8066 0x5160198180826b 0x8fa0b5c0330ae1 0xcc15541818066)))) (q (q (q (w 0xce0198326830b 0x740c3c60b0245 0x62e00e84768313 0x5c20c7c2390311) (w 0x6a6230819f893a 0x6cc16680af03d1 0x2a61d580a8815f 0x2f120d8c45112a9)) (q (w 0x14dc1a38343161a 0x13720d9c76b0a3a 0x1eda0dbc7a501be 0xd0c21641d58a9a) (w 0xd0c4ec41d9868a 0x179c0ec41e1868a 0xd1c1a0885683b3 0x2142103c7b30b62))) (q (q (w 0x1cb2111c3430682 0x48c1078555040e 0x7843e341b7836e 0x6dc2d887b283c3) (w 0x81e33e8528836f 0xc642a881b303a9 0xd0c24a84a50da2 0x1aa0d9c7a9068a)) (q (w 0x756246817115a2 0x1ea40f081b30f59 0x22c3a641b38f5a 0x1eb2045c1b3036e) (w 0x4e404587bb0446 0x1daa045c1b70e9a 0x22e3d4808b03b2 0x16a40db84910e99))))))) (q (q (q (q (q (q (w 0x22c13487b30116 0x2bc13780b28117 0x1ec095815a8167 0x22c0678c148367) (w 0x75600d81d4836f 0x3ea0ecc26f000d 0x3344f084db166e 0x78c5e284eb0132)) (q (w 0x81c29481c903ba 0x81429681d9000e 0x2ecc0b68a0283c3 0x152c1a8843f0d46) (w 0x47427386f90ade 0x9dc00e8131025e 0x50c188831503c2 0x4c408e8319027e))) (q (q (w 0x117c1ba823a827f 0x6ac58141438846 0x31621080c483c3 0x250a0f1c5050afd) (w 0x8162448487094a 0x15720ecc0af03b1 0x22c26a82890706 0x88e2a98994840f)) (q (w 0xc3c18c81e10dc5 0x2f146a687ff0746 0x7864ca82230aaa 0xcdc19a81d304cd) (w 0x88e1d18ce883a7 0x8961f582290145 0x3020f0c1e11ad5 0x22c00040c18846)))) (q (q (q (w 0x8fe04586228003 0x1c0a127c08b0c49 0x22c30c42598116 0x99e045861c84c7) (w 0x2932144c08b0899 0x22c056428f8116 0xa7e045846e815b 0x118a154c08b1949)) (q (w 0x22c0a742ab8116 0x7e045801e829f 0x1e6a045c08b0411 0xc3c37188850936) (w 0x82638c88450632 0xa8a156c90f0245 0x243c3b08bc50836 0x4fe09f857a856f))) (q (q (w 0x11744b581c90281 0x2f140b6844b0566 0x741df82770f36 0x48a0a0c7d9055a) (w 0x72600e890f03c2 0x502159c9bf0245 0x4e4156414183c2 0x5d43cd42ad87aa)) (q (w 0x78415642c1901e 0x243c13b8350855b 0xacc0b88845134a 0x7843ff81410d7e) (w 0x506156801b101e 0x1ffc0a084610411 0x5060e482c1101e 0x5a0c6c29b0319))))) (q (q (q (q (w 0x7429040178016 0x1860308b6a8393 0x48a0f0c5a318d5 0xff43414209984e) (w 0xace2b48122855b 0x2f12162c58f0245 0xfd40cb42c7876e 0xdcc0b981368593)) (q (w 0x5d449087a085d3 0x1a7c0b786c517a2 0x2052178c81502e6 0x205217cc7a102ea) (w 0x1662192c69f02e6 0x13f41e4432784d2 0x2234091432d843e 0xcd606682a48667))) (q (q (w 0xce62c181e50e41 0xcee0cb813d0d85 0x58418f80270775 0xcd446f43418dd6) (w 0x4ae095824e866b 0x48a1a1c5550a75 0xc9c3ea43458ad6 0x1fc093824e868f)) (q (w 0x7c0db815d0d6e 0x49e0d986ef0eb2 0xf221a8cb411789 0x3821a9c3c11286) (w 0x223c481807f04ce 0x166440540e18366 0x3a401a829284cf 0x52e0a581228527)))) (q (q (q (w 0x741aec2bb032d 0x1bac1c5834a86bf 0x376418f816f1bb2 0xd2c00e833a8697) (w 0x5bc0828ddc8677 0xa92082c16f0676 0x62219dc60b165a 0xc341918137020a)) (q (w 0x1b8a033c067020a 0x69a082c6e90596 0x19a0c4c0e9002e 0x1c920d3c16115e2) (w 0x48a165c31b063e 0x2d721a5c33f095a 0x22cc1a54363892e 0x19c0b08323063e))) (q (q (w 0x3a44fa434b861a 0xd8c20982de86cb 0x315c5af84a306be 0x5144b682cb1806) (w 0x92418683230636 0xb2e00e81a70696 0xa1e143816918ad 0xc6e16581a7834e)) (q (w 0xd2e36d8cbb0ee9 0xd2c6b983c31229 0xb2c185801d032e 0x4dc0c5431b8636) (w 0x19c124832115b2 0x2ca4143413782c2 0xb2c03381370317 0x65c0c68832826f)))))) (q (q (q (q (q (w 0x2f440b486e3003a 0x4dc0c58d730642 0x62a09bc2cb00ce 0xb2c03381370616) (w 0xc2c0138286826f 0xf0c07d402782c2 0x334083809900e2 0x2b6415e80f1088e)) (q (w 0xc6c23a816113f2 0x19c09b802704aa 0x62c1658217042a 0x27e2013c2cb00ce) (w 0x41e033802705b6 0x35cc08283570965 0x1fd2082cbd102d2 0x1dd408f89150952))) (q (q (w 0x740cb81050db6 0xa6414588cf17a2 0x19c01382db063a 0x9c18482cb020e) (w 0xf7a082c25b004f 0x41e004800f0026 0x3a40858037000d 0x39400b83de806f)) (q (w 0x42e013816500ce 0x59418f82e10e3d 0x5141708092823f 0x584033802702ca) (w 0x120409e839e8127 0x24c1ef8033022a 0xc8c459801d032e 0xc7c01b810b061a)))) (q (q (q (w 0x19c082802702ca 0x47c088403382c2 0xc7c01b810b0066 0x9c0b2806702c2) (w 0xd0462b4033820a 0xde12881650496 0x24e003800d07bd 0x24a085c13d032d)) (q (w 0x30c0b0803715be 0x9c0b280670066 0x9c0b2831f020a 0xb940c48abe806f) (w 0x102088c48115c2 0x9608c845d004a 0x24c0128017005d 0x12041728ae10222))) (q (q (w 0x30c082810702c2 0x9c0b280670066 0xba400e810a802f 0xc3400b839f0bd2) (w 0x1a42012c02702ca 0x740cb880b0466 0xbe01b880f004e 0xbc5e283290e15)) (q (w 0xbe0138025020a 0x169c0b98a990245 0x740cb8017073e 0x94192802f061e) (w 0x6340914017804e 0x2841e68098804b 0x7741098006804f 0x2472019c0a3005f))))) (q (q (q (q (w 0x1b402a800706ee 0x26a01bc00900de 0x22640b080350056 0x10600b84b7002e) (w 0xda033c017096d 0xa4c08c81130192 0x19c0748899006a 0x6ac00b81610082)) (q (w 0xa441b24037802e 0x94c00380c70062 0x28c24080e9049a 0x17c0378161006a) (w 0xdc44c81ab0012 0xcc1584007802e 0x22405185870052 0x6ac03781610136))) (q (q (w 0x1fc40ed40299132 0x3a40038029032e 0x2245e280a30452 0x1bc0b080350136) (w 0x22640d5800900be 0x5c25b8037002e 0xa600b8898800f 0x5c0148035096d)) (q (w 0xa4c01781188053 0xac19e8055004e 0xa407481130192 0x226400481ab096e) (w 0x13c2013c161002e 0xb0424081591166 0x12dc013847b01e2 0x5c00380091132)))) (q (q (q (w 0x2441e585f903b6 0x24013805f000e 0x432014c017096e 0x27ec0ed402b8cf6) (w 0x56423080290b02 0x11ec07882c10902 0x2444c84b7004e 0x76a014c017000e)) (q (w 0xb04240815909e2 0x2444c80f1005f 0x12dc003802708f6 0xbc448685d9002e) (w 0x5c0d580290632 0x3e4063832a800f 0xf24112821e804f 0x27c0ef80428053))) (q (q (w 0x1c1bd40318136 0x12040b840338712 0x5c01784b6806b 0x12dc23d889901e2) (w 0x107c22c402f802e 0x31bc32c40378576 0x89a020c181012e 0x3fc0a8805d039e)) (q (w 0x21402080990072 0x6ac03284b702c2 0x5641e28bc51132 0x243403081230b4e) (w 0x12dc245819706fe 0x3345138007009a 0x172c017845908ba 0x65c01b8033002e)))))))) (q (q (q (q (q (q (q (w 0xcc2e5802f0916 0x117201bc017096e 0xcc017803701ca 0xbe00b85cb096e) (w 0x111c075814b032d 0x172c25b8103144e 0xc9c00b802f1132 0x562017c01703b6)) (q (w 0xce00b81db0502 0x76a01bc42308b5 0x8ea020c017064e 0x24d45e2404381ca) (w 0x26c114818100e2 0x19406380ff0146 0xfc41ca82c080bb 0x3404e840705f2))) (q (q (w 0x187c3a380390076 0x12dc0b080870aa6 0x12742e588990356 0x134072803680c3) (w 0x1c00d848500c2 0xde00b84b70902 0x142404e854f0881 0x12dc24085cb0356)) (q (w 0xd72030c037002e 0xec0c280b501d6 0xdc030804906b6 0x120444c81ab000e) (w 0xde00b8161096e 0x116c02a80bd1959 0xee07280c30b1a 0x59c032832b013d)))) (q (q (q (w 0x22640d58161009a 0x3940a1803a8093 0xcac09d809e8077 0x65a030c06501f2) (w 0x1760b080eb00ba 0x28c04d813b004d 0x17422e837b071e 0x134024806500c2)) (q (w 0x1040b884850076 0x22640d58007006e 0x12dc24081db0b96 0xcc00b8161005e) (w 0x12041ee8158804f 0x5c0158026805f 0x4bc06180c0804f 0x9c003804d08fa))) (q (q (w 0x5c2e581ab096e 0x4c410183068067 0x5c01381ab0066 0xa9406c8000806f) (w 0x6540f983710c76 0x24d449980290416 0x1c40ed81bf0b62 0x5841f78063178a)) (q (w 0x22640d58065008a 0x33fc0ed40018a3a 0x2f1444f80cd0676 0x16c02a85550136) (w 0xdc12e8001075a 0xdfc17c800d0072 0x154c18c83150622 0x172c25b82ef02c2))))) (q (q (q (q (w 0x80c44c8065121a 0xcc09884df032e 0x601380170356 0x4064844f0421) (w 0x6ac0198027096e 0x24d40ed4001802e 0x65c0b080a30452 0x1c41f78bc5027e)) (q (w 0xc54188800d0072 0xcc032813100c6 0x226425b80270356 0x1d1c4868d3f002e) (w 0x59c1bf80710002 0x4c4005800700c6 0x9c44c803300ca 0xdfa005c0170356))) (q (q (w 0x40406481030c2e 0x14c04d822903ba 0x1645e2800d0072 0x172c0f581f903fe) (w 0x4c444c80650622 0x5c25b81ab0066 0x40201bc161004e 0xb40ee81030192)) (q (w 0xb601c809b0132 0x16c01683150019 0x418880370016 0x584019813100ca) (w 0x22640d584b7004e 0x9a000c0170b96 0x2e00b81ab062a 0xbe425b802f0001)))) (q (q (q (w 0x5c0d580270632 0xb240758aec805b 0x444c8269005a 0x12dc0d58311001a) (w 0x2c0b08027002e 0xa9c0ee80f48003 0xc440a880110072 0x13409780e50186)) (q (w 0x9c00381610002 0x172c44c81ab096e 0x312000c00b002e 0xe402a801104e2) (w 0x4bc07280c30822 0x1bc026805f030a 0x172c005800100ca 0x58425b81ab1132))) (q (q (w 0x60138007002e 0x138a003c2b90545 0xe5c018400b8a7a 0xb0c17d8122801b) (w 0x110c1444017803a 0x7d45e2402781b6 0xbe2bb8122805b 0x48a018c2390245)) (q (w 0xbec3a040339b32 0x1fd413f8814806f 0xee43187f48073 0x1e12020c1ed0fe9) (w 0x11640287670806 0x1e0a008c0110125 0x76a024c77b0502 0x9c155404d8ace)))))) (q (q (q (q (q (w 0x14e11581d2804f 0x58a02cc43d0f99 0x14c10e405b8872 0x10ac0c9405383de) (w 0x11844c1845c80bb 0xe8459c8903019a 0x36bc169886880bf 0x18e436863280c3)) (q (w 0x1961f684af098d 0xd42033c29f029d 0x2d04421406d8aaa 0x2165a0877e80df) (w 0x9a43fa8c4d1795 0x2262b48242810f 0x1fea048c54d0589 0x12409688030502))) (q (q (w 0x2acc2a9876e8127 0x124c1fd84d10876 0x25e3ba80930ee6 0x179c1fd80630ffd) (w 0x18e049843b012e 0x18cc3b783f300c1 0x1dd43bf843b0ee6 0x12421d854d10b2)) (q (w 0x2f141aa87dc8093 0x232030c5510a9e 0x1be0378bc50aaa 0x1ba046c55706a1) (w 0x2240bf833300c2 0x9943fd406180c6 0x2f1409185a30a46 0x18ca037c54f0aa2)))) (q (q (q (w 0x48c29180938106 0x17c405409782b6 0x26fc29180dd0ff6 0x1bc04b81230b46) (w 0xccc031804900c2 0x21c43df8b0680bf 0x104c5e282bf07d6 0x222c01e80b70aae)) (q (w 0x1fec40585a3137e 0x18403781230b46 0x5fc02f80630092 0x107412786608093) (w 0x10ec0498cc480bf 0x2164031804902b6 0x266c01740498092 0x4199402f8092))) (q (q (w 0x2f12015c02f0056 0xdac3c2402f9a52 0x1860bd876e8093 0x1dea01ac01b0069) (w 0x2f6c0c94063864e 0x105c1ac806f8266 0xd5406683d9178a 0x4b40a48903111e)) (q (w 0xac0a483448127 0xe841da83b2812f 0x25c04981231b66 0xac0a4854d00c6) (w 0xe842a6877c80c7 0x1dec3b78daf18d2 0x24ec33b81e28127 0x24c25c849d02e2))))) (q (q (q (q (w 0x15445e281d50326 0x24fa049c48d0ac2 0x136404bc0cd051a 0x1df41d08551178a) (w 0x128c3b781490a9a 0x48c049804f0f0a 0x16ec3ef404f8292 0x26e2aa84e08133)) (q (w 0x13c1ab80930131 0x1fea027c02b00c6 0x24e0278063864e 0x14a04ec0ed0475) (w 0x5242a88bc50106 0x1dcc3e687f70536 0xac049854d0ffa 0x214319404f809e))) (q (q (w 0x24e1a3809b00a7 0xdc40e581b304c5 0x157426383a1040e 0x1dbc030877d090e) (w 0x27e3bb86f30ef6 0x93c0a6881b003d 0x2c64052841301c2 0x6403d8199016a)) (q (w 0x10fc481888f019a 0xac0a4809f0536 0xac0a48285068a 0x1f642b584c48033) (w 0x27c00c8bc504ca 0x13c01581490126 0x5c200cc06300ba 0x348c02ec00b00d6)))) (q (q (q (w 0x9943ec87a30462 0x18e00d8555178a 0xfcc48180271671 0x1034422882b0e46) (w 0x1aba013c4b90942 0x2c0b8848f012a 0x1f543d187df0b5e 0x103425c849d0136)) (q (w 0xac02980630326 0xac2029c019009e 0xc1416b81c708a6 0x124031c171026a) (w 0x23a45e281930036 0x1dbc030877d010a 0x12633b85930ef6 0x2ce40e5808b01c1))) (q (q (w 0x128403d807f1206 0x1c8c1f9870d0766 0x10fc0e088451056 0x128c5598384810b) (w 0xa6c0a48063010a 0x6c02486770b26 0x216024812d1046 0x1f643ef839b0c35)) (q (w 0x18c1a840938fae 0x6c04287d90126 0x5c2042c6770b26 0x9c3ef409383c6) (w 0x103425c849d0126 0x19dc02480850326 0x64027802b00a6 0x12603687fe804f))))))) (q (q (q (q (q (q (w 0xf3c0e9851f0a05 0x18dc286836d0386 0x2d04147823f04b2 0x4a419b8235046e) (w 0xdc41a94053824a 0x165c1bd406d80fe 0x1acc15482d90702 0x2ce4230808b08ba)) (q (w 0x1adc066815b00f6 0x12bc255806d00a6 0x6c0318805098e 0x1dcc14d85b5087e) (w 0x1f343ff8b41178a 0x1fec38287f71286 0x19dc2c987fd0292 0x48a024c02b0092))) (q (q (w 0x6401380491c22 0x660158149009e 0x1f3c3ba8555005d 0x1bc0a640278032) (w 0xd540668bc5010e 0x1fd43e787750d6e 0xba01dc80d0076 0xbe3e787750aa2)) (q (w 0x1fc0a680ab00bd 0x129c481888f0366 0x1c2403188150c36 0x8c444b4049887e) (w 0x6c024404f98e2 0x1262c987f50f9e 0x1240c985af09d9 0xbc407804f178a)))) (q (q (q (w 0x9c33b880d0076 0x643ba880b0f9e 0x167200cc02b0292 0x9e00c802b0292) (w 0x524017c26b0245 0x11840cf87848077 0x18459c836b098e 0x1263b9876f0efe)) (q (w 0x174364835703ed 0x11840b8404f8036 0x127406f80450a36 0x64c20684b91206) (w 0x1242388149009e 0x14e2a286c8809f 0x524013854d009e 0x262027c0190056))) (q (q (w 0x4b416181a5138e 0x52413981230076 0x24c022405f8cee 0x64c20684b9093a) (w 0x19dc01d805f008b 0xec2a281228077 0x23c0fb403b8292 0x9cc36482c3034a)) (q (w 0xec02486770292 0xec0248677008a 0x524027802700a6 0x640c380190056) (w 0x286a00cc02b0292 0x402d40278992 0x8f412f80108077 0x58419f8241048e))))) (q (q (q (q (w 0x42cf81628023 0x1262f28016808b 0xc14288842304f9 0x14e0248122809f) (w 0x63c25180490985 0x5c3b385310eaa 0x13a02dc01d0ec2 0x224c3a9805b063a)) (q (w 0x743ae80530b52 0x13e02480250cee 0xb8c16e83791865 0x46008833105ca) (w 0x14e000801d05d5 0x223a02dc555009d 0x2f142a987550cba 0x74012804f00b6))) (q (q (w 0x55c48b822080bf 0x1b624c877080c7 0x179c17982f500c6 0x154c1aa87cc80c7) (w 0x2f1402f80630bce 0x378400e804f00b6 0x14c02fc01d00be 0x16c0368bc480c7)) (q (w 0x65c000816301be 0x18c179805f003a 0x3ec041887880b7 0x65c000816301be) (w 0x15545e2805b003a 0x13e027805f00c6 0x153c32e405b8aa2 0x2f140128755111e)))) (q (q (q (w 0x14c027801d00b6 0x14c2a6804880a7 0x740174049809e 0xa0c056402f8092) (w 0x6fc03e82a50546 0x155417d4047808e 0x331c22e404f805e 0x36bc1e4836900a7)) (q (w 0x64c2a9876f00c2 0x1dfc3ba80cd01be 0x743a4804f178a 0x11c0ae405b8092) (w 0x2f1413480478d6e 0xbc135805b0ef6 0x12400e8749009e 0x22ca027c02f05f6))) (q (q (w 0x1dd40278d730646 0xbec2a6802f0092 0x378c41b402f805e 0x6a426340498ff6) (w 0xdac3aa404f9672 0x24a4182405b8ece 0x524012405f8a22 0x1861008bc4804b)) (q (w 0x2412031c2190ab1 0x2e0c5e2406d8432 0x1ee10c850080df 0x27a203ec219065d) (w 0x8644e140858432 0x22e10c8a7c810f 0x2f12047c21913a1 0x8641c84093877e)))))) (q (q (q (q (q (w 0x26e10c82948133 0x2f1204fc1d11789 0x14d45e240a182d6 0x29610c82b68147) (w 0x2f12055c219058d 0x445e240ad8686 0x2de00081628023 0x9405ec02f0055)) (q (w 0x17600d805c804b 0x1424035841900a9 0x37c03f815e80ab 0x1e4c3c8879b0772) (w 0x75c084406b816e 0xbc00c876880ff 0x30e0dc87908183 0x17a062c4610cd5))) (q (q (w 0x13a02fc5110516 0x62027c78b02ee 0x16dc05e40c7805e 0x3660178d2a8193) (w 0x131206dc0150671 0x52433b805f1ade 0x1d84017874b017a 0x154c50a80250ece)) (q (w 0x1d8401781970e96 0x962a7865f004a 0x52401785990f2d 0x11ac3cb405f817a) (w 0x3245a08c2681bb 0x106202fc05f0cbe 0x9741f040e18a0a 0x17c33b865f0a22)))) (q (q (q (w 0x39601780bd0aa6 0x14c4074c4a30985 0x1e3c07287a101db 0xbc3cd87990f22) (w 0x3962a980bd0292 0x2a41ff80f70559 0x5419c84610362 0x1db433b830501c2)) (q (w 0x64c13c86f50efe 0x2f4011877b0b5e 0x2a407687848153 0x1df43bf87750ee6) (w 0x2a606480bd0292 0x313a046c08d01c9 0x2346d5883909a2 0x154c012865f0152))) (q (q (w 0x2dac0b8402580be 0x13405b405f9586 0x524046c02f009b 0x962a78025017a) (w 0x94060802f01b9 0x2a6012802f0032 0xbc3cd8025009d 0x13c0bc87a0809f)) (q (w 0x643cd878b0f22 0x2a4012802f0056 0xae05f805e8033 0x362027c09b0561) (w 0x214204409b804a 0x1c40144085810e 0x5840dd8087010a 0xa605b81db06de))))) (q (q (q (q (w 0x2f40a4808d0031 0x9406340199412 0x1204010804e804b 0x9404d404f85b2) (w 0x19403340198032 0x5240268018804b 0x22fa00cc02f017a 0x17c182402f807a)) (q (w 0x1361778018807b 0x62008c16f0021 0xc4c00c40658612 0x216188801880cf) (w 0x62046c1fb0031 0x18400c409b8406 0x2a6098801880c3 0x6205ec30d0031))) (q (q (w 0xc1c00c40bf8632 0x31e13b80188183 0x62016c02d0031 0x9ec00c40c9861e) (w 0x37618b801881b3 0x62070c3150031 0x13ac00c40e589ae 0x3d6285801881e3)) (q (w 0x6207bc30b0031 0x14cc00c40f98a72 0x1ee03d801881f7 0x6203ec07d0031) (w 0x22c00c40b98172 0x3fe2bd80188117 0x6207ec0fd0031 0x1340a340938126)))) (q (q (q (w 0x40e09c80188203 0x62082c5410031 0x7a400c410784de 0xfe01f80188217) (w 0x62086c19d0031 0x26400c411182aa 0x44e10680188133 0x62002c0050031)) (q (w 0x2a0400c409f813e 0x2860508018822b 0x6208cc52d0031 0x2bc00c40a38146) (w 0x2ce0598018815f 0x6208fc1d90031 0x68400c4125827e 0x660a080188253))) (q (q (w 0x42a023c04d008d 0x48a026c2d70a7e 0xbc334412d8176 0x4be134817e805f) (w 0x83c6cd8297014d 0x5fc4ca8959006e 0x224c01980610cee 0x224c030803100c2)) (q (w 0x248c0534033825e 0x3664676820f1b36 0x4bc449817f12b2 0x4be03086770cbe) (w 0x4bc3e780411019 0x10632f889300c2 0x18cc4ac85e1006d 0x3240d5809f02fe))))))))) (q (q (q (q (q (q (q (w 0x16a01bc041017e 0x2ca41c340418346 0x2dcc07e855f098e 0x197c01b80bd01ee) (w 0x30a02dc033022a 0xdc020805b0bc2 0x16e019809f0cbe 0x2f407b81a71b29)) (q (w 0x17640254061822a 0xb040ed890d06fe 0x27c02d806105f2 0xe432f80370066) (w 0x29a019c893006e 0xde3b080190df6 0x48c4ac820f0a49 0xcc08e88930c66))) (q (q (w 0x119c1b7871c8067 0x2dc0ac81db06fe 0x5fc31982fa8097 0x197c01981970096) (w 0x18cc44980308067 0xc631980308097 0x1b52019c0330095 0x2fc23082051672)) (q (w 0x6400d82750852 0x144418280d900be 0x197c31986770b3a 0x83c002803c8037) (w 0x19dc00d800584d2 0x7da00dc0330c66 0x60c48781a50436 0x6e00d865f0c66)))) (q (q (q (w 0x1bdc035865f06fd 0x440ba81db121a 0x6c00081970ea6 0x182c01840118066) (w 0x4b2008ca090022 0x6e2b480110c66 0x28c09280a11599 0x13bc037809d005e)) (q (w 0x31c08980f907aa 0x18cc33b801b0206 0x2cc051401b8022 0x474060402d805a) (w 0xbe066803f0d6e 0x16a4018c0dd18bd 0xce02685170486 0x48c2d480490ad5))) (q (q (w 0x197c13480930066 0xce50480110036 0x41bf856309d9 0xcc133404984d2) (w 0x74134865f0092 0x244405840338022 0xb407f8125023a 0x44c072809d0826)) (q (w 0x31c31986770a22 0xcc504810307aa 0x1c02008c0110036 0x6e0918005800a) (w 0xb628a825d0541 0x1462019cd0b006d 0x19dc00d403783ce 0x1262b182428037))))) (q (q (q (q (w 0x12e07080850211 0x1d843b384cd0ea9 0x23340808b52809b 0x8cc34f405b8a2a) (w 0x8202fc767106e 0x134c008402185ce 0x1ae5a0879080c3 0x2ce439f80cd0189)) (q (w 0x1e44037c3f309a6 0x1bfa042c79b0f16 0x47a049c8bf00de 0x27603e809301ba) (w 0xc04d802f0169 0xe008807d013a 0x3443ff812b003d 0x1afc0ae8355019e))) (q (q (w 0x1c5c1d187d9101e 0x16ac0cd8003103e 0x32542e740038022 0x2bc07784e90e42) (w 0x26c017401f820e 0x1f400f80b50126 0x16ac00e8003010a 0x22413482090022)) (q (w 0x18c00840038092 0x17342be40038006 0xbe00e81fc803f 0xb5c11081bb0215) (w 0x192406080b903d6 0xfe03e80ef007e 0x1f4024c3d718b1 0xb3401840638022)))) (q (q (q (w 0xfc031403185ae 0x158c04180310022 0x16ac00180910b52 0x14439d403f8022) (w 0x3ac32480a900ae 0xfc024801d01de 0x1a54018810b010e 0x1f42d48229045e)) (q (w 0x153401780910ac6 0x7c00885ab0006 0xc2a6802f0106 0x1592018c0110b56) (w 0x144c12985cf0be6 0x3740338c3d05ae 0x1654243868b07d6 0xc40e487cf08c2))) (q (q (w 0xc2d5854d005e 0x7c411040318022 0x34431c81b7038a 0x20c269822d004a) (w 0x112c02786bb003e 0x1c3c40b88371016 0x2442b18db30b52 0xd142a6829b0106)) (q (w 0xc42a6858f005e 0x22400185ab0022 0x3405f81908007 0x16ac0be8002801b) (w 0x16a400e8796804b 0x20c4118801e805f 0x1004213800c803f 0x1540cd836100d2)))))) (q (q (q (q (q (w 0x16ac03e8023003a 0x1b2006c0030022 0xad4085850f035e 0x1a540068831179e) (w 0xbc00f807100e6 0x16a4008807d0c92 0x158c00185ab0046 0x36001854f004a)) (q (w 0x16ac00181530565 0x11b43c84003801a 0x114001400d803a 0x2f407b82868007) (w 0xb64085401f80ca 0x5844e5801e8047 0x7c05e8164803f 0x30fc00386ae803f))) (q (q (w 0x46c5028434800f 0x149c06e80bf09c6 0xc180805d00ce 0x47c079807a804b) (w 0x4406e812900ba 0x982012c0250006 0x2040018019179e 0xbe00884b7004a)) (q (w 0x2041308bcf0445 0x440178515096e 0x1e2a017c54d004a 0xc6355874b05fe) (w 0x3413082b50231 0xfe5e78010801b 0xfc15a844b0131 0xfe00181030022)))) (q (q (q (w 0xe8c35f81bd0fd9 0x12dc006803f0032 0x442006c0030022 0x134c0ad80cd023a) (w 0x20c00181030022 0xfe00181030022 0x94017854d0019 0x1abc15c8750801b)) (q (w 0x445e78030804b 0xbe0018019096e 0x1d2022c4b70185 0x18412b80770572) (w 0x1d740d1832c8093 0x124091829d0c16 0xc00c82310106 0xbc02280250022))) (q (q (w 0x48a006c4b7001a 0x1534006402584ae 0xbe02387d4801b 0x4400184d30ea2) (w 0x34022cc470ea6 0xc4008400d896e 0x12dc01f800c8063 0xc625b8030801b)) (q (w 0xc0ea8b410031 0xbf409140498022 0x14600681b4809f 0x224a02ac0d3008d) (w 0xc425b80510092 0x34c16881228093 0x1d52028c01109a6 0x1443538757024e))))) (q (q (q (q (w 0xe8404b84d280a3 0x7dc30585450946 0x4402885ff0586 0x1440d2804e80a3) (w 0x12625b800d0092 0x1d42027cc4700c1 0x311c3a9804f000e 0xc425b80110092)) (q (w 0x1c000803e800f 0x44441d808a8063 0x12600180c70022 0x1aac3c680d509e5) (w 0x47400181030022 0x3400380310092 0x40c1aa8010809f 0x10dc35940518006))) (q (q (w 0x14405b816d0d7a 0x47400181030022 0x3400380310092 0x16c40234007809e) (w 0x1aac3a5879701a6 0xc62a98006801b 0x1263a580550f2d 0x1afc421841b01ad)) (q (w 0x7843cf404f8ec2 0x2f3c355874b0f2e 0x42028c5150102 0x1c1ea8103001a) (w 0x2fc136400d8006 0x182c2a283db094a 0xce4230800d098a 0x40c1828015041e)))) (q (q (q (w 0x19dc00c800707aa 0x1aaa00ac0030062 0x40c44980110092 0x2f3c001800707aa) (w 0xf5408180810022 0x6400a8003000e 0x56003854f0006 0x19dc288802b0609)) (q (w 0xae00a80030062 0x440158051009d 0xf5408180150a2a 0x1a00ac003000e) (w 0x5625b80150a9e 0x4425880470d75 0x292015c5c30006 0xac3b086bf0572))) (q (q (w 0xae0088c470ea6 0x1d5a024c6570021 0x1514024853101d2 0x60c16181f71bbe) (w 0xc00383d50206 0xac00c80310e02 0x1c1ea8103001a 0x1c2a780150006)) (q (w 0x360648007896e 0x4400184d3005d 0x1622015c0d3002b 0x7dc2a2860b0946) (w 0x3400e802b034a 0xc003854d0032 0xbc6ef8024805f 0x134003800d003a))))))) (q (q (q (q (q (q (w 0x1c2a6800d003a 0x96003801d008a 0x128c1d08a210e31 0x34c03b86c50d6a) (w 0x7417d84d3019a 0x9400b8011001a 0x1c00e85c7000e 0xc0c41b40258022)) (q (w 0x1abc0d2802a805f 0x96003801d004a 0x743aa801d024d 0x943a886a70eae) (w 0xba012c007003a 0xb44069825d0b82 0x3400885ff05ee 0xae09180250aa6))) (q (q (w 0x1fec23980bd0dbd 0x740158ddf0b62 0x2f4365402b800e 0x13fa017c01d0242) (w 0x6dc38c829f07f2 0xbc35b815b00f2 0x1d6437780110946 0x1d843aa8757003a)) (q (w 0x153c01586a70ece 0x340128007003a 0xc0238010801b 0x33041fe869e804b) (w 0x5bc12b402b898e 0x32400882ed0246 0x740cb80b70b66 0x1e0068007003e)))) (q (q (q (w 0x3600181e50209 0x2cb46388b43101d 0xe6401b402f8f22 0x445aa8a0a8063) (w 0x145406f8014806f 0xf6c01740158ea6 0x146c28a8011006e 0x2542a9800b093a)) (q (w 0xc0400684610902 0x48a005c0070006 0x36008806f00b2 0x6e400686110349) (w 0x10400180190022 0x44001801900d6 0x3400a804c801b 0x37c012400b8016))) (q (q (w 0x563a58797001b 0x14a005c5530015 0xf241b4815d019a 0x154c5aa878b02ee) (w 0x37c02340258022 0x1e443cb80250a2a 0x224c00880030e96 0x21b408740258016)) (q (w 0x2c4498011004a 0x20c40068514804b 0x224c00180190ec2 0x1e3c13f87a0801b) (w 0x2c012800c805f 0x6aa005c54d007e 0xba006c00b017e 0x65c00680b70b66))))) (q (q (q (q (w 0x16cc01c40258016 0x5d40cb80b7001a 0x432006c00b004a 0x1c00180e301ce) (w 0xabc122807e804b 0x26c046802501e2 0x1c00180c7024a 0x2e00581ab001a)) (q (w 0xd2006c05b0245 0x36401e848101b6 0x1c0018511060a 0x151460881f6804b) (w 0x6409182c30c16 0x19dc01280050006 0x19dc0028025001a 0x1204561400d8016))) (q (q (w 0x1444182811b01b2 0xc07a8007035a 0x6e005801a805f 0x1b7c2a78d6d0349) (w 0x15142d88c5f01c2 0x8400d82c30c16 0x3400180f5000e 0x5200dc00b0cee)) (q (w 0x6c28a805b0d92 0x19dc002800d005e 0x3b43b340058016 0x363aa8761004a) (w 0x360200ac9590245 0x153c3aa875101c2 0x543a98021150a 0x256433b80f5001a)))) (q (q (q (w 0x1c00287570ebe 0xf44002c0030016 0xb417b400d8016 0x343648d99041e) (w 0x5400288930016 0xfc00288930016 0x1400582ce800b 0x2dc0cb85b30246)) (q (w 0xa407d400d800a 0x40c00389a105aa 0x440068125011e 0x226400181ab0016) (w 0x12c0114015800a 0x2dc00385a502b2 0x5400680050356 0x2c00680bb0246))) (q (q (w 0xc92005c0c9000b 0x2cdc505400d8b16 0x19407b80fc802b 0x6e00380051652) (w 0x6a010c0590075 0x45a00dc005017a 0x161406580310b9a 0x2f424080431152)) (q (w 0x1400382e5004e 0x5402640238006 0x7400f80230a2a 0x4459b800b000a) (w 0x37041de8978802b 0x48c002801d0022 0x224c59b80030032 0x2c008801b002a)))))) (q (q (q (q (w 0x1342df8005003a 0x6c0088b370016 0x48a011c005003a 0x2dc0cb8021074a) (w 0xe1c00a88930046 0x2cdc0058005003a 0xd5200ac0110036 0x52010c7cf11fa)) (q (w 0x122401040158a9a 0x3dc07e852b08c2 0x4405e80f51222 0x1401186770016) (w 0x740bf80150006 0x1400580150e02 0x5c00d800c8043 0x7c00e80011122))) (q (q (w 0x2c00a80050042 0x233c1ca805e801b 0x2c00e80110032 0x5c00382e50036) (w 0x1400680030aa6 0x16040158032802b 0x19dc00a81cd0156 0x154c01380170e02)) (q (w 0x1c001801105ca 0x6c0068005003a 0x3702001c00b1222 0x353400583af0b36) (w 0x48c00589110036 0x1400e80031126 0xeba001c005017a 0x7c44881230d12)))) (q (q (q (w 0x7400d80030002 0x32000c00b000a 0xd3c000c0010a9e 0x1600480008007) (w 0x2003c34d0001 0x3c00040098692 0x3600980008017 0xf241b783350f4d)) (q (w 0x1d3c16f81bf04ba 0x1e8c2ff85df01ca 0xc00087ab0f6a 0x3943a7400f800e) (w 0xc00385a90b62 0x3c09140038002 0x196c3d187af07e6 0x2c00087b50006))) (q (q (w 0x4222800d000a 0x48c0568000800b 0x400287b50006 0x574066845e800b) (w 0x2400387a7016e 0x282400240078002 0x422280068013 0xe8463487b4800f)) (q (w 0x1ee422280070f56 0x43d180050a9a 0x429d85530012 0x43da80030246) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h31 h79 h94 h95 h109 h112 h115 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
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
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577348 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4130 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,Z2041,(R u63 Z3239 63)⟩,⟨Z319,Z1286,Z2259,Z3901⟩,⟨Z594,(R u94 Z1478 94),(R (R Z2616 u55 55) u179 179),Z3995⟩,⟨Z795,Z1799,Z2965,Z4062⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2094,Z3324⟩,⟨Z404,(R (R Z1364 u31 31) u155 155),Z2331,Z3918⟩,⟨(R u15 Z622 15),(R u94 Z1541 94),(R (R Z2721 u55 55) u181 181),Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,(R u63 Z3019 63),Z4078⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4162,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1213,Z2174,Z3553⟩,⟨Z455,Z1407,(R u63 Z2385 63),Z3937⟩,⟨(R u94 Z703 94),(R u34 (R u1 Z1663 1) 34),Z2793,Z4030⟩,⟨Z936,(R u34 Z1922 34),(R Z3094 u188 188),Z4098⟩⟩,⟨⟨(R u65 Z239 65),Z1242,Z2223,Z3706⟩,⟨Z536,Z1437,(R Z2460 u176 176),Z3956⟩,⟨Z777,(R u98 Z1739 98),(R u119 Z2891 119),Z4046⟩,⟨(R u82 Z1009 82),(R (R Z1984 u55 55) u167 167),(R u63 Z3137 63),(R Z4114 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4134 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1074,Z2053,(R u63 Z3267 63)⟩,⟨Z332,(R u82 Z1316 82),(R Z2275 u112 112),Z3905⟩,⟨Z600,(R u94 Z1527 94),Z2647,(R Z3999 u112 112)⟩,⟨Z815,(R u98 Z1826 98),Z2978,Z4066⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u34 Z2119 34),Z3424⟩,⟨(R u1 Z420 1),Z1370,Z2339,Z3924⟩,⟨(R u15 Z632 15),(R u94 Z1547 94),(R u119 Z2730 119),Z4018⟩,⟨(R u82 Z902 82),Z1877,(R u63 Z3029 63),(R Z4083 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4166,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1222,(R Z2191 u171 171),Z3613⟩,⟨Z498,Z1421,(R u63 Z2394 63),Z3943⟩,⟨(R u94 Z713 94),(R u98 (R u65 Z1689 65) 98),Z2802,Z4034⟩,⟨Z951,(R u98 Z1942 98),Z3113,Z4102⟩⟩,⟨⟨Z277,Z1260,Z2230,Z3765⟩,⟨Z547,Z1441,(R Z2537 u115 115),Z3960⟩,⟨(R u15 Z781 15),Z1746,Z2919,Z4050⟩,⟨Z1021,(R Z2006 u111 111),Z3177,(R Z4118 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4138 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),(R Z2062 u112 112),(R u63 Z3271 63)⟩,⟨(R Z350 u79 79),(R u94 (R u82 Z1325 82) 94),Z2284,(R Z3909 u112 112)⟩,⟨Z612,(R u94 Z1532 94),Z2690,(R Z4006 u115 115)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1836 98),Z2994,(R Z4070 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4154 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,(R u98 Z2148 98),Z3493⟩,⟨(R u65 Z434 65),(R (R Z1392 u95 95) u123 123),Z2345,Z3929⟩,⟨Z652,Z1606,Z2755,Z4022⟩,⟨(R u82 Z909 82),(R Z1903 u109 109),(R u63 Z3036 63),Z4090⟩⟩,⟨⟨(R u65 Z225 65),Z1226,Z2198,Z3639⟩,⟨(R u15 Z517 15),Z1426,(R u63 (R u15 Z2401 15) 63),Z3947⟩,⟨Z719,(R u34 Z1719 34),(R u127 (R u119 Z2841 119) 127),Z4038⟩,⟨Z970,(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4106⟩⟩,⟨⟨Z300,Z1267,Z2240,Z3848⟩,⟨(R Z559 u79 79),Z1464,(R u34 (R u18 Z2560 18) 34),Z3984⟩,⟨(R u15 Z785 15),Z1765,(R Z2938 u185 185),Z4054⟩,⟨Z1039,Z2017,(R (R Z3201 u30 30) u190 190),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4142 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,Z2077,Z3317⟩,⟨Z400,(R u94 (R u82 Z1332 82) 94),(R Z2300 u173 173),Z3914⟩,⟨Z616,(R u94 Z1536 94),(R Z2696 u115 115),Z4010⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z3003,Z4074⟩⟩,⟨⟨⟨Z184,Z4158,Z184,Z184⟩,Z1202,(R u98 Z2160 98),Z3506⟩,⟨(R u65 Z447 65),Z1400,(R (R Z2376 u109 109) u112 112),Z3933⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1631 u31 31) u160 160),Z2781,Z4026⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z3081,Z4094⟩⟩,⟨⟨(R u65 Z232 65),Z1230,(R (R Z2217 u111 111) u123 123),Z3665⟩,⟨(R u15 Z524 15),Z1430,(R Z2456 u176 176),(R Z3951 u109 109)⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),(R u98 Z1732 98),(R u119 (R Z2855 u115 115) 119),Z4042⟩,⟨(R u82 Z999 82),Z1962,(R u63 Z3127 63),Z4110⟩⟩,⟨⟨(R u15 Z314 15),Z1277,Z2252,Z3895⟩,⟨Z573,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u98 (R u82 Z2586 82) 98),Z3988⟩,⟨Z790,Z1790,(R (R Z2959 u123 123) u125 125),Z4058⟩,⟨Z1057,Z2025,(R (R Z3224 u125 125) u128 128),(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4131 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2043,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191)⟩,⟨(R u15 Z320 15),(R u18 Z1290 18),Z2265,Z3902⟩,⟨Z595,(R u94 Z1479 94),(R (R Z2617 u55 55) u179 179),Z3996⟩,⟨Z796,(R u34 Z1801 34),Z2966,Z4063⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u119 Z1162 119),Z2106,Z3325⟩,⟨Z405,(R (R Z1366 u31 31) u155 155),Z2332,Z3921⟩,⟨Z628,(R u94 Z1542 94),(R (R Z2722 u55 55) u181 181),Z4015⟩,⟨(R u18 Z896 18),Z1867,(R u63 Z3023 63),Z4080⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,Z2179,Z3559⟩,⟨Z486,Z1412,(R u63 Z2388 63),Z3938⟩,⟨(R u94 Z705 94),(R u34 (R u1 Z1666 1) 34),Z2794,Z4031⟩,⟨Z938,(R u98 Z1932 98),(R Z3096 u188 188),Z4099⟩⟩,⟨⟨Z244,Z1248,Z2224,Z3726⟩,⟨Z541,Z1438,Z2488,Z3957⟩,⟨(R u15 Z778 15),(R u98 Z1740 98),(R u119 Z2892 119),Z4047⟩,⟨(R u82 Z1010 82),(R u119 Z1990 119),(R u63 Z3138 63),(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4135 u112 112) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),Z2056,(R u63 Z3268 63)⟩,⟨Z333,(R u94 (R u82 Z1319 82) 94),Z2281,Z3906⟩,⟨Z601,(R u94 Z1528 94),Z2652,(R Z4000 u112 112)⟩,⟨Z817,(R u98 Z1827 98),Z2990,Z4067⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1184,(R u34 Z2122 34),Z3488⟩,⟨(R u1 Z421 1),Z1381,Z2341,Z3925⟩,⟨(R u15 Z633 15),(R u94 Z1548 94),(R u119 Z2739 119),Z4019⟩,⟨(R u82 Z903 82),Z1882,(R u63 Z3030 63),(R Z4084 u109 109)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4167,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1223,(R Z2193 u171 171),Z3632⟩,⟨(R Z510 u66 66),Z1423,(R u63 Z2396 63),Z3944⟩,⟨(R u94 Z714 94),(R u98 (R u65 Z1692 65) 98),Z2804,Z4035⟩,⟨Z960,(R u98 Z1943 98),Z3117,Z4103⟩⟩,⟨⟨Z282,Z1262,Z2233,Z3773⟩,⟨Z548,Z1442,(R Z2538 u115 115),Z3981⟩,⟨(R u15 Z782 15),Z1751,(R Z2933 u185 185),Z4051⟩,⟨Z1023,Z2011,(R Z3198 u190 190),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4139 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2064,(R u63 Z3272 63)⟩,⟨(R Z351 u79 79),(R u82 Z1328 82),Z2286,Z3911⟩,⟨Z613,(R u94 Z1533 94),Z2691,Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z2995,Z4071⟩⟩,⟨⟨⟨Z139,(R Z4155 u115 115),Z139,Z139⟩,Z1192,(R u98 Z2151 98),Z3495⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),Z2354,(R Z3930 u109 109)⟩,⟨(R Z665 u79 79),(R (R (R Z1628 u30 30) u31 31) u160 160),Z2767,Z4023⟩,⟨(R u82 Z910 82),(R Z1904 u109 109),(R u63 Z3037 63),(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2200,Z3641⟩,⟨(R u15 Z518 15),Z1427,(R u63 (R u15 Z2402 15) 63),Z3948⟩,⟨(R u15 Z725 15),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2846 119) 127),Z4039⟩,⟨(R u18 Z981 18),Z1955,(R (R Z3122 u123 123) u128 128),Z4107⟩⟩,⟨⟨(R u15 Z308 15),Z1268,Z2241,Z3854⟩,⟨(R Z560 u79 79),Z1466,(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨(R u15 Z786 15),Z1768,Z2946,(R Z4055 u109 109)⟩,⟨Z1048,Z2019,(R u94 Z3221 94),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2083,Z3318⟩,⟨Z401,Z1341,(R Z2302 u173 173),Z3915⟩,⟨Z617,(R u94 Z1538 94),(R Z2697 u115 115),Z4011⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z3004,Z4075⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,Z1208,(R u98 Z2161 98),Z3521⟩,⟨(R u65 Z449 65),Z1401,(R (R Z2377 u109 109) u112 112),(R Z3934 u115 115)⟩,⟨(R (R Z670 u79 79) u109 109),(R u94 Z1643 94),Z2782,Z4027⟩,⟨Z917,(R u34 Z1911 34),Z3087,Z4095⟩⟩,⟨⟨(R u65 Z233 65),Z1231,(R (R Z2219 u111 111) u123 123),Z3668⟩,⟨(R u15 Z525 15),Z1432,(R Z2457 u176 176),(R Z3952 u112 112)⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R u98 Z1735 98),Z2859,Z4043⟩,⟨(R u82 Z1000 82),(R (R Z1979 u55 55) u167 167),(R u63 Z3128 63),Z4111⟩⟩,⟨⟨(R u15 Z315 15),Z1280,Z2253,Z3896⟩,⟨Z574,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u98 (R u82 Z2587 82) 98),Z3992⟩,⟨Z792,(R Z1795 u115 115),(R (R Z2960 u123 123) u125 125),(R Z4059 u115 115)⟩,⟨Z1058,Z2028,(R u63 Z3232 63),(R (R Z4127 u109 109) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4132 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1071,Z2044,(R u63 Z3265 63)⟩,⟨Z329,(R u18 Z1297 18),Z2269,Z3903⟩,⟨Z598,(R u94 Z1481 94),(R (R Z2619 u55 55) u179 179),(R Z3997 u109 109)⟩,⟨Z797,(R u34 Z1802 34),Z2968,Z4064⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 Z1168 119),(R Z2112 u109 109),Z3327⟩,⟨Z406,(R (R Z1367 u31 31) u155 155),Z2333,Z3922⟩,⟨(R u15 Z630 15),(R u94 Z1545 94),(R (R Z2726 u55 55) u181 181),Z4016⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,(R u63 Z3024 63),Z4081⟩⟩,⟨⟨⟨Z194,Z4164,Z194,Z194⟩,Z1215,Z2185,Z3560⟩,⟨Z489,Z1413,(R u63 Z2390 63),Z3939⟩,⟨(R u94 Z707 94),(R u34 (R u1 Z1668 1) 34),Z2795,Z4032⟩,⟨Z941,(R u98 Z1936 98),Z3111,Z4100⟩⟩,⟨⟨Z275,Z1254,Z2228,Z3745⟩,⟨Z542,Z1439,Z2499,Z3958⟩,⟨(R u15 Z779 15),(R u98 Z1742 98),(R Z2911 u128 128),Z4048⟩,⟨(R u82 Z1011 82),(R u119 Z1996 119),(R u63 Z3139 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4136 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),(R Z2058 u112 112),(R u63 Z3269 63)⟩,⟨Z342,(R u82 Z1322 82),Z2282,Z3907⟩,⟨Z606,(R u94 Z1529 94),Z2653,Z4004⟩,⟨Z820,(R u98 Z1828 98),Z2991,Z4068⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,(R u34 Z2134 34),Z3489⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2342,Z3927⟩,⟨(R u15 Z634 15),(R u94 Z1551 94),(R Z2751 u125 125),Z4020⟩,⟨(R u82 Z906 82),Z1888,(R u63 Z3031 63),(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),Z1224,(R Z2195 u171 171),Z3633⟩,⟨Z512,Z1424,(R u63 (R u15 Z2398 15) 63),Z3945⟩,⟨(R u94 Z716 94),(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2834 119) 127),Z4036⟩,⟨(R Z966 u115 115),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),(R Z4104 u109 109)⟩⟩,⟨⟨Z287,Z1264,Z2235,Z3800⟩,⟨Z554,Z1446,(R u34 (R u18 Z2551 18) 34),Z3982⟩,⟨(R u15 Z783 15),Z1752,(R Z2934 u185 185),Z4052⟩,⟨Z1027,Z2013,(R (R Z3199 u30 30) u190 190),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4140 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u94 (R u82 Z1119 82) 94),Z2065,(R u63 Z3273 63)⟩,⟨(R Z378 u136 136),(R u82 Z1329 82),(R Z2297 u173 173),(R Z3912 u115 115)⟩,⟨Z614,(R u94 Z1534 94),Z2692,Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2997,Z4072⟩⟩,⟨⟨⟨Z172,(R Z4156 u115 115),Z172,Z172⟩,Z1197,(R u98 Z2154 98),Z3496⟩,⟨(R u65 Z443 65),Z1394,Z2374,(R Z3931 u112 112)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1629 u30 30) u31 31) u160 160),Z2768,(R Z4024 u109 109)⟩,⟨(R u82 Z912 82),Z1905,Z3071,(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1228,Z2205,Z3642⟩,⟨(R u15 Z519 15),Z1428,Z2446,Z3949⟩,⟨(R u15 Z729 15),(R u98 Z1730 98),(R u127 (R u119 Z2847 119) 127),(R Z4040 u109 109)⟩,⟨(R u82 Z997 82),Z1958,(R u63 Z3125 63),(R Z4108 u115 115)⟩⟩,⟨⟨(R u15 Z309 15),Z1273,Z2242,Z3866⟩,⟨(R Z564 u79 79),Z1467,(R u98 (R u82 Z2577 82) 98),Z3986⟩,⟨(R u15 Z787 15),Z1777,Z2948,(R Z4056 u112 112)⟩,⟨Z1051,Z2020,(R u94 Z3222 94),(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2088,Z3319⟩,⟨Z402,Z1350,Z2329,Z3916⟩,⟨Z618,(R u94 Z1539 94),Z2700,Z4012⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z3016,Z4076⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,Z1210,(R u98 Z2163 98),Z3525⟩,⟨(R u65 Z450 65),Z1404,(R (R Z2378 u109 109) u112 112),Z3935⟩,⟨Z671,(R u94 Z1644 94),Z2787,(R Z4028 u115 115)⟩,⟨Z924,(R u34 Z1916 34),(R Z3092 u188 188),Z4096⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨(R u15 Z530 15),Z1433,(R Z2458 u176 176),Z3954⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R u98 Z1736 98),Z2871,(R Z4044 u115 115)⟩,⟨(R u82 Z1007 82),(R (R Z1982 u55 55) u167 167),(R u63 Z3135 63),Z4112⟩⟩,⟨⟨(R u15 Z317 15),Z1282,Z2257,Z3899⟩,⟨Z592,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2614,Z3993⟩,⟨Z793,(R Z1796 u115 115),(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨Z1059,Z2031,(R u63 Z3233 63),(R Z4128 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4133 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,Z2047,(R u63 Z3266 63)⟩,⟨Z330,(R u18 Z1303 18),(R Z2271 u112 112),Z3904⟩,⟨Z599,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u179 179),(R Z3998 u109 109)⟩,⟨Z814,(R u34 Z1810 34),Z2977,Z4065⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1176 u95 95),(R Z2115 u109 109),Z3328⟩,⟨(R u1 Z417 1),Z1369,Z2335,Z3923⟩,⟨(R u15 Z631 15),(R u94 Z1546 94),(R u119 Z2727 119),Z4017⟩,⟨(R u82 Z901 82),Z1875,(R u63 Z3025 63),Z4082⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4165,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1216,Z2186,Z3582⟩,⟨Z497,Z1418,(R u63 (R u15 Z2392 15) 63),Z3942⟩,⟨(R u94 Z711 94),(R u34 (R u1 Z1669 1) 34),Z2801,Z4033⟩,⟨Z948,(R u98 Z1938 98),Z3112,Z4101⟩⟩,⟨⟨Z276,Z1259,Z2229,Z3756⟩,⟨Z546,Z1440,Z2513,Z3959⟩,⟨(R u15 Z780 15),(R u98 (R Z1745 u66 66) 98),Z2912,Z4049⟩,⟨(R u82 Z1012 82),(R u119 Z2003 119),(R u63 Z3140 63),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4137 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 (R u82 Z1107 82) 94),(R Z2061 u112 112),(R u63 Z3270 63)⟩,⟨(R Z348 u79 79),(R u82 Z1323 82),Z2283,(R Z3908 u109 109)⟩,⟨Z607,(R u94 Z1530 94),Z2673,(R Z4005 u115 115)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1829 98),Z2992,(R Z4069 u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4153 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,(R u98 Z2145 98),Z3491⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2343,Z3928⟩,⟨Z650,(R u94 Z1552 94),Z2753,Z4021⟩,⟨(R u82 Z907 82),(R Z1899 u109 109),(R u63 Z3035 63),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),Z1225,(R Z2196 u171 171),Z3635⟩,⟨(R u15 Z513 15),Z1425,(R u63 Z2399 63),Z3946⟩,⟨(R u94 Z717 94),(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2840 119) 127),Z4037⟩,⟨(R Z967 u115 115),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),(R Z4105 u112 112)⟩⟩,⟨⟨Z288,Z1265,Z2236,Z3817⟩,⟨Z558,Z1447,(R u34 (R u18 Z2557 18) 34),Z3983⟩,⟨(R u15 Z784 15),Z1763,(R Z2935 u185 185),Z4053⟩,⟨Z1038,Z2016,(R (R Z3200 u30 30) u190 190),Z4121⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4141 u115 115),Z88,Z88⟩,(R u94 (R u82 Z1120 82) 94),Z2076,(R u63 Z3274 63)⟩,⟨Z398,(R u94 (R u82 Z1331 82) 94),(R Z2299 u173 173),Z3913⟩,⟨Z615,(R u94 Z1535 94),Z2693,Z4009⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2998,(R Z4073 u115 115)⟩⟩,⟨⟨⟨Z175,(R Z4157 u115 115),Z175,Z175⟩,Z1200,(R u98 Z2157 98),Z3505⟩,⟨(R u65 Z446 65),Z1397,Z2375,Z3932⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1630 u30 30) u31 31) u160 160),Z2779,(R Z4025 u112 112)⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),Z3075,Z4093⟩⟩,⟨⟨(R u65 Z231 65),Z1229,Z2211,Z3644⟩,⟨Z522,Z1429,Z2453,Z3950⟩,⟨(R u15 Z735 15),(R u98 Z1731 98),(R u127 (R u119 Z2852 119) 127),(R Z4041 u112 112)⟩,⟨(R u82 Z998 82),Z1959,(R u63 Z3126 63),Z4109⟩⟩,⟨⟨Z310,Z1274,Z2247,Z3868⟩,⟨Z565,(R (R (R Z1468 u30 30) u31 31) u157 157),(R u98 (R u82 Z2583 82) 98),Z3987⟩,⟨Z789,Z1781,Z2958,Z4057⟩,⟨Z1052,Z2021,(R u94 Z3223 94),(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4145,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2093,Z3321⟩,⟨Z403,(R (R Z1363 u31 31) u155 155),Z2330,Z3917⟩,⟨(R u15 Z621 15),(R u94 Z1540 94),Z2719,Z4013⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,Z3017,Z4077⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4161,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1211,Z2170,Z3547⟩,⟨(R u65 Z452 65),Z1406,(R (R Z2379 u109 109) u112 112),Z3936⟩,⟨(R u94 Z700 94),(R (R Z1657 u95 95) u128 128),Z2788,Z4029⟩,⟨Z935,(R u34 Z1917 34),(R Z3093 u188 188),Z4097⟩⟩,⟨⟨(R u65 Z238 65),Z1239,(R (R Z2222 u111 111) u123 123),Z3697⟩,⟨(R u15 Z531 15),Z1436,(R Z2459 u176 176),(R Z3955 u115 115)⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R u98 Z1737 98),(R u119 Z2888 119),Z4045⟩,⟨(R u82 Z1008 82),(R (R Z1983 u55 55) u167 167),(R u63 Z3136 63),Z4113⟩⟩,⟨⟨(R u15 Z318 15),Z1283,Z2258,Z3900⟩,⟨Z593,(R (R Z1473 u31 31) u157 157),(R (R Z2615 u55 55) u179 179),Z3994⟩,⟨Z794,(R Z1798 u115 115),(R (R Z2964 u123 123) u125 125),Z4061⟩,⟨Z1063,Z2040,(R u63 Z3237 63),(R Z4129 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
