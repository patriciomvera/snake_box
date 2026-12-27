import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2457765 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279088) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 1761367) (lf 3490135)) (node (lf 99516339626131) (lf 100617327796375) (lf 6376054863) (lf 11678122000)) (node (lf 120407194820755) (lf 581699) (lf 68726792478765) (lf 128653464518686)) (node (lf 1417385) (lf 14832738507) (lf 3547567) (lf 15369453626))) (node (node (lf 5033287691) (lf 11879653521) (lf 8120885273) (lf 3342691)) (node (lf 100615582834835) (lf 101717107875993) (lf 1089999767986790562) (lf 86871619387416)) (node (lf 18144022454287) (lf 43435608825863) (lf 64329148424243) (lf 14630469667)) (node (lf 819750800968704162) (lf 113813078204559) (lf 3260709) (lf 117661569302606))) (node (node (lf 113810124972175) (lf 133603213598867) (lf 121510733439179) (lf 3408241)) (node (lf 101715094462601) (lf 102816351084699) (lf 127558852821190) (lf 10201530392)) (node (lf 2214846493) (lf 663625) (lf 68727597867093) (lf 12215238710)) (node (lf 12416524425) (lf 114912858284177) (lf 3506487) (lf 133055269191766))) (node (node (lf 5570224147) (lf 12148170901) (lf 6241755165) (lf 3375485)) (node (lf 32437673615379) (lf 12685107357) (lf 1630362445917470794) (lf 10469900316)) (node (lf 10805813393) (lf 99740291233316286277107722) (lf 1711436585663037500) (lf 113261912113206)) (node (lf 4094009387) (lf 133605361344659) (lf 3342661) (lf 1876080)))) (node (node (node (node (lf 2617368583) (lf 16241361010) (lf 2617368583) (lf 2617368583)) (lf 96768768655502) (lf 118211661586583) (lf 3490139)) (node (lf 1237015) (lf 101167352037526) (lf 761937) (lf 113259361976336)) (node (lf 1286173) (lf 630857) (lf 110016824868412175078228012) (lf 10604216350)) (node (lf 1876141) (lf 15906513101) (lf 3211543) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 63225878454323) (lf 991305) (lf 3457383)) (node (lf 118209782161559) (lf 1531963) (lf 893029) (lf 100065759117336)) (node (lf 86441664369572614550765582) (lf 98530627489893313900199942) (lf 1666395641519685682) (lf 15435874339)) (node (lf 3825541159) (lf 113813011087502) (lf 3309863) (lf 126457662455886))) (node (node (lf 113261375783055) (lf 8929061901273685835922) (lf 120960977551514) (lf 3506545)) (node (lf 828750302635278484) (lf 103366643761306) (lf 66528037642343) (lf 10940022812)) (node (lf 18143888220177) (lf 13490512009) (lf 134706483601589) (lf 14362722390)) (node (lf 58827831877675) (lf 50033618214931) (lf 3506491) (lf 15369715802))) (node (node (lf 10134659219) (lf 16443187381) (lf 121510733389981) (lf 3506557)) (node (lf 50031738740763) (lf 851282596235411612) (lf 130307900334283) (lf 10603487262)) (node (lf 417827) (lf 129207314800843) (lf 25636356158) (lf 15369420854)) (node (lf 7315365933) (lf 696403) (lf 3162443) (lf 1876088)))) (node (node (node (lf 4765048839) (lf 62125695639569) (lf 14430027926) (lf 3375457)) (node (lf 30238650327059) (lf 66524279136297) (lf 1859683) (lf 15369109520)) (node (lf 103914386186389) (lf 1876169) (lf 62129722695729) (lf 12215148598)) (node (lf 56628540153895) (lf 1695823) (lf 3408159) (lf 14362001475))) (node (node (lf 17043571204107) (lf 102816619602099) (lf 1794139) (lf 3391851)) (node (lf 118209782210711) (lf 11584834534455804051498) (lf 1941733) (lf 117657945423896)) (node (lf 88521357582479) (lf 127008023060679) (lf 134156727763122) (lf 917539)) (node (lf 7046897705) (lf 5436465225) (lf 3309867) (lf 13825409102))) (node (node (lf 97316510998665) (lf 3557187605) (lf 6241869909) (lf 3309941)) (node (lf 1269787) (lf 68723570860077) (lf 66527500754985) (lf 10469531676)) (node (lf 88521357631641) (lf 50033081294923) (lf 66528306077753) (lf 15436464230)) (node (lf 102816082665643) (lf 102158438020455122562727954) (lf 3277117) (lf 133055537627226))) (node (node (lf 10403111059) (lf 1499191) (lf 121510263619740) (lf 3441023)) (node (lf 85232590957988797898440714) (lf 1548473) (lf 129758144512202) (lf 102265185058846)) (node (lf 1466531) (lf 1679437) (lf 3227907) (lf 133053121708086)) (node (lf 15906218155) (lf 7852499029) (lf 3359055) (lf 15435956326)))) (node (node (node (lf 109962438312073) (lf 11879702697) (lf 712777) (lf 3514795)) (node (lf 47830836371463) (lf 12416639157) (lf 106994141370980030466244642) (lf 133050571571216)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 1657386792527724592) (lf 13825064995)) (node (lf 100617059377319) (lf 100948774286038799349235726) (lf 3522847) (lf 15704342595))) (node (node (lf 43432789794827) (lf 133602810945683) (lf 12765570287955625001034) (lf 3244397)) (node (lf 963870386419851410) (lf 11584834533905444192282) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 87971601793166) (lf 126458200129735) (lf 66528306159701) (lf 983075)) (node (lf 15637749927) (lf 7583965261) (lf 3244337) (lf 15369683030))) (node (node (lf 7674638256168252833928) (lf 7852236853) (lf 68725718605853) (lf 3449251)) (node (lf 50029859676187) (lf 11658617006051033448476) (lf 128108407095464) (lf 10469810204)) (node (lf 10805829785) (lf 50033081278475) (lf 68727329366109) (lf 1425528)) (node (lf 837765199746654370) (lf 133604958691475) (lf 3178821) (lf 15436914790))) (node (node (lf 14161240211) (lf 11437260579666835947542) (lf 778271) (lf 83572547584016)) (node (lf 102814874558611) (lf 1515697) (lf 1941613) (lf 119857371365406)) (node (lf 10773348927599370633250) (lf 7315529805) (lf 3350935) (lf 113262180548666)) (node (lf 15906218125) (lf 14295916693) (lf 3277139) (lf 15704391786))))) (node (node (node (node (node (lf 1335443) (lf 983152) (lf 1335443) (lf 1335443)) (lf 792729753094504590) (lf 5839151127) (lf 3359067)) (node (lf 99516339658901) (lf 828762948696850582) (lf 6376054815) (lf 100065222246416)) (node (lf 120409073901723) (lf 614467) (lf 68727060930637) (lf 10604118046)) (node (lf 1482921) (lf 15906480331) (lf 3383707) (lf 126456320278586))) (node (node (lf 2885902347) (lf 1466419) (lf 991317) (lf 3359079)) (node (lf 118207768879251) (lf 12416622745) (lf 1876069) (lf 10200834072)) (node (lf 17044242358287) (lf 56630687948871) (lf 63228563054643) (lf 14631067738)) (node (lf 1035927981128999074) (lf 114363102478534) (lf 3309861) (lf 119860592590926))) (node (node (lf 113811198713999) (lf 6863008549520194945170) (lf 121510733439131) (lf 3441009)) (node (lf 101715094446217) (lf 846779546229620890) (lf 127558852821158) (lf 10201563160)) (node (lf 18144022437905) (lf 7047094345) (lf 68727597867061) (lf 12483674170)) (node (lf 15637881001) (lf 1728595) (lf 3522871) (lf 14362280022))) (node (node (lf 3422773267) (lf 16443154611) (lf 8389369885) (lf 3391869)) (node (lf 50029859659795) (lf 103916399665309) (lf 1630362445917470762) (lf 133051376877596)) (node (lf 10805780625) (lf 120410416455883) (lf 1711436585662906428) (lf 117659958689846)) (node (lf 7315234859) (lf 981902380739747986) (lf 3162439) (lf 16241279077)))) (node (node (node (node (lf 4764852231) (lf 1015928) (lf 4764852231) (lf 4764852231)) (lf 96218677297294) (lf 14430126278) (lf 3539291)) (node (lf 30238650343447) (lf 100617260679318) (lf 761889) (lf 117657408552976)) (node (lf 33537319477275) (lf 11953940565911115726914) (lf 130307900154029) (lf 1425443)) (node (lf 1876149) (lf 15906611405) (lf 3244315) (lf 12483231802))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 598041) (lf 3309929)) (node (lf 100615985488019) (lf 33539064487963) (lf 958565) (lf 102264782405656)) (node (lf 86441664369572064459407374) (lf 98531217821732469624815622) (lf 1666395090623021106) (lf 15436374118)) (node (lf 7046766631) (lf 1712209) (lf 3326247) (lf 128656685744206))) (node (node (lf 1187857) (lf 1482805) (lf 990912328639266970) (lf 3359091)) (node (lf 828746454143238280) (lf 102816283967642) (lf 62129454243913) (lf 11678220316)) (node (lf 2214830105) (lf 14027399305) (lf 134706416615604) (lf 14631157850)) (node (lf 58827831861259) (lf 63228026183699) (lf 3522875) (lf 126458467762266))) (node (node (lf 10403094675) (lf 16443220149) (lf 121510666338508) (lf 3359103)) (node (lf 50031738707987) (lf 4228341815) (lf 130307900334251) (lf 10940039198)) (node (lf 811043) (lf 119860593524939) (lf 3162371) (lf 126456051843126)) (node (lf 11879686315) (lf 7852433491) (lf 3195211) (lf 1015909)))) (node (node (node (lf 92919001391241) (lf 1369121227708629008) (lf 118211594469526) (lf 3408225)) (node (lf 47830836371475) (lf 66524279136281) (lf 63229100089443) (lf 126453501706256)) (node (lf 103914386137229) (lf 1745101) (lf 62129454063665) (lf 12482723875)) (node (lf 56628540137479) (lf 44535523139599) (lf 3440927) (lf 14630469699))) (node (node (lf 17043571204103) (lf 133602945179827) (lf 51133398278171) (lf 3441003)) (node (lf 819742003801809042) (lf 11584834534455804051482) (lf 2007269) (lf 119856968712216)) (node (lf 87421577519247) (lf 127008023109831) (lf 133605831098546) (lf 1335408)) (node (lf 11879653543) (lf 7583965263) (lf 3326251) (lf 13825441870))) (node (node (lf 6493974569610265067656) (lf 7852171315) (lf 6241869901) (lf 3252619)) (node (lf 17044376608787) (lf 68723570860061) (lf 66528037642313) (lf 113260167282716)) (node (lf 88521357631633) (lf 58829174317131) (lf 8121131065) (lf 15704899690)) (node (lf 129204361732267) (lf 133605092925651) (lf 3309885) (lf 14630715482))) (node (node (lf 12013723795) (lf 31339772698647) (lf 778331) (lf 3473791)) (node (lf 87421711769747) (lf 12685025441) (lf 129758144512170) (lf 10603749406)) (node (lf 1859747) (lf 5436448843) (lf 3260675) (lf 12214796342)) (node (lf 11879686285) (lf 7852433429) (lf 3457359) (lf 133056342933606)))) (node (node (node (lf 1006739467) (lf 97318524493969) (lf 991319) (lf 3539297)) (node (lf 47832447049751) (lf 101717107974297) (lf 133606435250403) (lf 9664659472)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1657386792259289136) (lf 13825761358)) (node (lf 127005338443943) (lf 12322848423588720623630) (lf 3178789) (lf 917571))) (node (node (lf 43432789794823) (lf 102816619585683) (lf 12765570287955625000986) (lf 3309933)) (node (lf 1253401) (lf 103916399648939) (lf 1612345848116068390) (lf 128653061865496)) (node (lf 87971601760398) (lf 1646665) (lf 66528306159669) (lf 1335416)) (node (lf 12416589993) (lf 7583965257) (lf 3162419) (lf 126458199326806))) (node (node (lf 1543675923) (lf 7852171285) (lf 8389369941) (lf 3473785)) (node (lf 50029725442067) (lf 11658900734476825231388) (lf 1925227) (lf 15369207836)) (node (lf 10805829777) (lf 58829979607051) (lf 68727329366077) (lf 1425532)) (node (lf 1053944578930204834) (lf 133605361377491) (lf 3195205) (lf 15704342629))) (node (node (lf 14161436819) (lf 11437260579666835849238) (lf 6376087639) (lf 85771570872336)) (node (lf 120407060603027) (lf 1515681) (lf 68727060930667) (lf 10604027934)) (node (lf 1384611) (lf 5436448781) (lf 3449251) (lf 117660227125306)) (node (lf 97318524510375) (lf 16443482325) (lf 3293523) (lf 133056611369066))))) (node (node (node (node (node (lf 1327250) (lf 1015920) (lf 1327250) (lf 1327250)) (lf 96768768688294) (lf 5839052823) (lf 3391835)) (node (lf 954862087250813074) (lf 101167352135846) (lf 6375989279) (lf 102264245534736)) (node (lf 120409073868947) (lf 680003) (lf 68727060930605) (lf 133051511095326)) (node (lf 1876137) (lf 13758980237) (lf 3211535) (lf 128655343566906))) (node (node (lf 5033385995) (lf 32439284441139) (lf 696345) (lf 3408231)) (node (lf 100615985504407) (lf 12416524441) (lf 827491) (lf 10939990040)) (node (lf 86441664369572614550798358) (lf 47834057990151) (lf 1666395641519816786) (lf 1876003)) (node (lf 1384489) (lf 114363102478478) (lf 3326245) (lf 13825253454))) (node (node (lf 113811198828687) (lf 8929043885775664726162) (lf 120960977617098) (lf 3457393)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 127008761233574) (lf 86871887822876)) (node (lf 2214846489) (lf 14027399367) (lf 112434528969722038816768052) (lf 1425475)) (node (lf 15637749897) (lf 63228026200147) (lf 3359035) (lf 14362312790))) (node (node (lf 5570256915) (lf 12685090997) (lf 105181121517887267174711324) (lf 3416479)) (node (lf 32437673615371) (lf 12685058205) (lf 1630362445917274154) (lf 10469965852)) (node (lf 319523) (lf 129206509478091) (lf 1711436585126035516) (lf 119858981978166)) (node (lf 4094042157) (lf 1089988771796639890) (lf 3211591) (lf 16242221170)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 14430126230) (lf 3244381)) (node (lf 47830836387863) (lf 1515577) (lf 663585) (lf 119856431841296)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 130307430383788) (lf 1425571)) (node (lf 1026919682631073954) (lf 14832738445) (lf 3490077) (lf 12483264570))) (node (node (lf 112161729937549) (lf 63225610002451) (lf 991257) (lf 3342697)) (node (lf 118208171532435) (lf 33539064422427) (lf 1876195) (lf 10201096216)) (node (lf 88521357615255) (lf 118211393167559) (lf 134156727894226) (lf 15704342563)) (node (lf 3825606697) (lf 5436465229) (lf 3162411) (lf 13825343566))) (node (node (lf 79724190736521) (lf 3825639475) (lf 120410617757850) (lf 3391859)) (node (lf 828750302635278472) (lf 1548349) (lf 62129454243881) (lf 100066027552796)) (node (lf 2214830097) (lf 15638012041) (lf 134705476960436) (lf 1425509)) (node (lf 10994520700901422022666) (lf 102157552558725185994768402) (lf 3178813) (lf 128657491050586))) (node (node (lf 12013707411) (lf 16443154581) (lf 121510666338460) (lf 3383707)) (node (lf 50031738707979) (lf 4228341791) (lf 130307900137643) (lf 11678236702)) (node (lf 1368227) (lf 128656686547147) (lf 3187075) (lf 128655075131446)) (node (lf 12684992683) (lf 761941) (lf 3244363) (lf 1876092)))) (node (node (node (lf 110511187435657) (lf 11879702701) (lf 712789) (lf 3473761)) (node (lf 47832446984211) (lf 66524279119897) (lf 106993846205060452603936802) (lf 128652524994576)) (node (lf 6936696433977169445004) (lf 1876173) (lf 1657386792527921232) (lf 12483584058)) (node (lf 10846928731713944436742) (lf 43435743043599) (lf 3473695) (lf 1876035))) (node (node (lf 43431850270727) (lf 102816485367955) (lf 51133398212635) (lf 3457387)) (node (lf 963857191877664914) (lf 11584834534455803985946) (lf 1892455) (lf 10201374744)) (node (lf 720663361889681550) (lf 117661570236615) (lf 2007157) (lf 16241279011)) (node (lf 12416524455) (lf 5436465169) (lf 3178801) (lf 119861129461846))) (node (node (lf 7674638256168252850316) (lf 4094107701) (lf 8389369947) (lf 3375481)) (node (lf 17044376608779) (lf 68723570810909) (lf 66528037642281) (lf 117658213859356)) (node (lf 10805829789) (lf 58829979623499) (lf 8121032761) (lf 1425520)) (node (lf 129205167038635) (lf 133605361361107) (lf 3350935) (lf 14630748250))) (node (node (lf 14161207443) (lf 30239992635415) (lf 778327) (lf 3506559)) (node (lf 102815008792731) (lf 1548465) (lf 129758144315562) (lf 113260301500446)) (node (lf 434217) (lf 6241755211) (lf 3293443) (lf 12214829110)) (node (lf 15906250925) (lf 14832804051) (lf 3490127) (lf 15436021862)))) (node (node (node (lf 1812062219) (lf 11879702673) (lf 712729) (lf 3162467)) (node (lf 84023517546404981246148614) (lf 12416639145) (lf 1053968771944571042) (lf 9664692240)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 13577312604388730732592) (lf 14362001443)) (node (lf 127005875314855) (lf 12322848423588720590862) (lf 3195173) (lf 16241279043))) (node (node (lf 9961593089371192508422) (lf 133603213631667) (lf 12765570287955624935450) (lf 3285391)) (node (lf 84122774184073) (lf 103916399648923) (lf 1612345298024710182) (lf 10201464856)) (node (lf 87421510402190) (lf 598087) (lf 68727329415253) (lf 1015843)) (node (lf 11879653513) (lf 7583965201) (lf 3408183) (lf 128657222615126))) (node (node (lf 1812127763) (lf 12416622771) (lf 6241820701) (lf 3187075)) (node (lf 50029725442059) (lf 12685107381) (lf 59930565173323) (lf 126454307012636)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 68726792364093) (lf 102266795671606)) (node (lf 1417261) (lf 120410953375891) (lf 3227973) (lf 15705350250))) (node (node (lf 7748434236364146507923) (lf 11437260579116744491030) (lf 6376087631) (lf 86871082516496)) (node (lf 120409073885339) (lf 1450145) (lf 62129722712109) (lf 15369224222)) (node (lf 1417379) (lf 7315628109) (lf 3482023) (lf 119859250413626)) (node (lf 97318524510351) (lf 14832803989) (lf 3342675) (lf 15704457322))))) (node (node (node (node (node (lf 1543626759) (lf 16241328242) (lf 1543626759) (lf 1543626759)) (lf 96768768688270) (lf 12617996332616565440534) (lf 3473755)) (node (lf 954862087519248530) (lf 101167352135830) (lf 778321) (lf 9664225296)) (node (lf 981871590655615122) (lf 811075) (lf 110016382146554406048989228) (lf 10604183582)) (node (lf 1482925) (lf 14832771277) (lf 3244303) (lf 12483166266))) (node (node (lf 5033517067) (lf 63225610018867) (lf 8120868889) (lf 3424615)) (node (lf 118208171548823) (lf 833265998702641304) (lf 860261) (lf 11678187544)) (node (lf 86441664369572614550798350) (lf 56630151012359) (lf 1666395641519816754) (lf 1876131)) (node (lf 3288670247) (lf 114363102445710) (lf 3211559) (lf 15369617486))) (node (node (lf 113260302041231) (lf 8929061900174174208146) (lf 120960977617050) (lf 3482023)) (node (lf 720660063086346376) (lf 103366643826842) (lf 1908841) (lf 10469269532)) (node (lf 2214846481) (lf 15638012103) (lf 112434676557187076642734132) (lf 13825851470)) (node (lf 1400875) (lf 63228026216531) (lf 3391803) (lf 14630559834))) (node (node (lf 5570453523) (lf 12416622741) (lf 121510733455517) (lf 3473789)) (node (lf 50029859659787) (lf 12684992669) (lf 1630361895557480490) (lf 10469998620)) (node (lf 352291) (lf 129207314784459) (lf 778303) (lf 12214640694)) (node (lf 7315267629) (lf 1089990970819895442) (lf 3342663) (lf 983141)))) (node (node (node (lf 4764917767) (lf 62125695672337) (lf 118211594469526) (lf 3318163)) (node (lf 47832447000599) (lf 66524279136309) (lf 1585318752055590944) (lf 9664503824)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 62129722695761) (lf 12214255651)) (node (lf 1368103) (lf 15906480269) (lf 3522845) (lf 13825065027))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 8120770585) (lf 3359083)) (node (lf 118209782145171) (lf 32439015923739) (lf 1908965) (lf 113259898847256)) (node (lf 88521357615247) (lf 127007486189767) (lf 134156727894194) (lf 15704809578)) (node (lf 7046832169) (lf 62127843434573) (lf 3244331) (lf 133054732320846))) (node (node (lf 97316511015053) (lf 4094074931) (lf 1810525) (lf 3424627)) (node (lf 828750302635262088) (lf 68723570860085) (lf 66527500755017) (lf 102265050841116)) (node (lf 2214797329) (lf 1663051) (lf 8121131113) (lf 1876142)) (node (lf 10994736873683535806474) (lf 102158438002440724053245970) (lf 3244349) (lf 14630649946))) (node (node (lf 14161191059) (lf 9002857885867424759956) (lf 121510666272924) (lf 3408255)) (node (lf 85231410240267290920763402) (lf 4228309023) (lf 129207851638955) (lf 100066161770526)) (node (lf 1400995) (lf 128657491853515) (lf 3195139) (lf 12214730806)) (node (lf 11611234445) (lf 958549) (lf 3342667) (lf 128658296356966)))) (node (node (node (lf 109962438246537) (lf 97318524526737) (lf 8120885333) (lf 3490145)) (node (lf 30238650327047) (lf 66524279021593) (lf 106994141352965631956762658) (lf 9664593936)) (node (lf 8117414157133615939732) (lf 1876181) (lf 1657386792527921200) (lf 1335363)) (node (lf 10847144904496058220550) (lf 12322848423588720623686) (lf 3490079) (lf 15435874371))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 50033349713947) (lf 3506539)) (node (lf 963870386017198226) (lf 11584825526706189451290) (lf 1612345848116297798) (lf 15369175064)) (node (lf 87971601793174) (lf 126457663258823) (lf 68727597867123) (lf 16241680498)) (node (lf 11342766217) (lf 62127843434513) (lf 3211569) (lf 14362124374))) (node (node (lf 7674638256168252850312) (lf 7852204085) (lf 6241869853) (lf 3424633)) (node (lf 32437673631771) (lf 68723570745373) (lf 108807751456828358694338600) (lf 119857237147676)) (node (lf 88521357598865) (lf 58829979639883) (lf 1693419988130267192) (lf 16241770610)) (node (lf 129205167055019) (lf 120410819158163) (lf 3547567) (lf 15435874405))) (node (node (lf 12013756563) (lf 11437260579666835947558) (lf 778319) (lf 3539327)) (node (lf 120407194837147) (lf 1548449) (lf 129207784521898) (lf 117658348077086)) (node (lf 434221) (lf 6241787981) (lf 3326211) (lf 12482797626)) (node (lf 15906349229) (lf 16443416787) (lf 3162451) (lf 15436054630)))) (node (node (node (lf 2885804043) (lf 11879686289) (lf 8120885321) (lf 3309923)) (node (lf 87421443301523) (lf 12416639129) (lf 1089997568963535010) (lf 85772107743256)) (node (lf 1302559) (lf 56630151028807) (lf 1990771) (lf 14362632278)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 3227941) (lf 983107))) (node (node (lf 96217938927759) (lf 133602945163411) (lf 12765570287405265141786) (lf 3375473)) (node (lf 101715094462613) (lf 103916399583387) (lf 127008828350631) (lf 133051108442136)) (node (lf 1318945) (lf 7047028807) (lf 68727329415221) (lf 1335420)) (node (lf 15637815465) (lf 114912858316945) (lf 3424567) (lf 14362214486))) (node (node (lf 3422740499) (lf 12685058227) (lf 8389369933) (lf 3219847)) (node (lf 50031738724379) (lf 12685107373) (lf 59930564976683) (lf 128653330300956)) (node (lf 10805813401) (lf 99740291179273090748661770) (lf 1711436585663037532) (lf 12214362166)) (node (lf 3288703019) (lf 133605092909203) (lf 3293509) (lf 917605))) (node (node (lf 86321931657363) (lf 101717107957927) (lf 6376087583) (lf 10939924496)) (node (lf 102815008776339) (lf 103366442483872) (lf 68726792478797) (lf 126454441230366)) (node (lf 1482915) (lf 14027432139) (lf 3514795) (lf 12483076154)) (node (lf 97318524477583) (lf 16443416725) (lf 3424599) (lf 15704490090))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a406c3db0815 0x20461d9880f88ee 0x204e0b2816b0971 0x20561d483450749) (w 0x1ae240bc66d0c45 0x206e2648819885a 0x2076401842d0d79 0xe9240fc071058d)) (q (w 0x1fd2410c043077e 0x196432b48199032 0x208e24d84c08caf 0x20963e580e90f05) (w 0x15fc33ac6750ad1 0x4a4414c597104f 0x160c33585689057 0x1844336866a905b))) (q (q (w 0x1712418c569105f 0xef434945c58cda 0xef433e48338fe2 0x183c2d148358e06) (w 0x20de18581790bbe 0x12f441cc57d0c51 0x20f611f80049077 0x136241fc3690889)) (q (w 0xf6c22248418372 0x2116336863e9087 0xf0418c466b8cd6 0x205419c43bf877e) (w 0x16042cc48478752 0x177432986388b33 0x82a284c30b0a12 0x8f4143463983ae)))) (q (q (q (w 0x212e11e82c49093 0x213609d80710271 0x213e12080ff058d 0x214637681d70de1) (w 0x49a429c101088d 0x11e437c485581d2 0x904002485788e6 0x19742dd485982e2)) (q (w 0x8be0bc822f0b36 0x15822ddc2690a99 0x104242dc543059e 0x2114311485d868a) (w 0x974121485f8a2a 0x218e0cf84c290c3 0x4ea432c2a30319 0x29c09b4867814e))) (q (q (w 0x4e2434c6ed0e92 0x1c7c002486b808a 0x1d04022876090db 0x1c46388800490df) (w 0x1982438c73f0009 0x186430b48738b06 0x17ce32385f290eb 0x16fa2fac6190be9)) (q (w 0x11ec37c457b8af6 0x21de17586f08b7f 0x1844301c66d0c05 0x21ee2bf85c890f3) (w 0x164443ec6650b8d 0x21ee43d86088b23 0x1982391c7230009 0x1c54002487f8c06))))) (q (q (q (q (w 0x220619983a28e2b 0x2192338c6710ad1 0x1c9c0024865854a 0x220e08080048e4f) (w 0x17fa442c2230565 0x164e2c985ff8cb2 0xa2a443c6470ce5 0x106c3b94889833e)) (q (w 0x198a446c7631117 0x15fc2cb488f8cca 0x1d6c10a818c8aff 0x81a448c7ed0e7e) (w 0x8643ad4893808a 0x1c7c0c648919122 0x1764185471f8f72 0x1fb439f818c912b))) (q (q (w 0x5e42bc85a48e7f 0x169604f81368af3 0x12cc297489781fe 0xf742064899895a) (w 0x5b40b8828a9137 0x40c07f8722913b 0x22860eb84f4913f 0x12451c0450279)) (q (w 0x126c27948a580ee 0x22a60808136914f 0x1844455c66d0be1 0x22be247839d115b) (w 0x14ca458c6650c09 0x17cc2ca48b38936 0x22d608880868b2b 0x1ed22dfc5bf0ded)))) (q (q (q (w 0x16fe2df848308fe 0x1245bc4c90975 0x227400248b98e1a 0x1c6e38d8004913b) (w 0x22ee23a84790ded 0x1c0245ec4790dfd 0x230638288bf8926 0x1bf2043c261010d)) (q (w 0x11e4375426188f2 0x12b4259852c9187 0xb7411882c4918b 0x232611d8286918f) (w 0x15f432248cb8142 0x1d2420d87588afb 0x233e336862e919b 0x23460c08187054d))) (q (q (w 0x234e1a783c30899 0xdba46ac6590c9d 0x2114317437f86fe 0x2366336864a91af) (w 0x236e0538151026d 0x111c226838106d9 0x18fa46fc04511bb 0x19942de48e191b2)) (q (w 0x192e439864a8b7b 0x21ce28c88d709c9 0x15aa46bc0ad0009 0x10434248e38cba) (w 0x1c1a472c7790de2 0x199432648e78a6e 0x239e47387088c9b 0x15ae2b6856b0001)))))) (q (q (q (q (q (w 0x15b62c1862f09c5 0x76a2c1c5370a51 0xfd423841eb83d6 0x11cc23b87a28c5f) (w 0x16062c085ca91d3 0x127a2e5c36909e1 0x198224fc173095a 0x118c2af48eb8b8a)) (q (w 0x17c642285f091db 0x211623b84790de9 0x82a477c85706d2 0x81a478c18f038e) (w 0xef428d48f383ae 0x220e441844c91eb 0x23de08283dd0899 0x1247cc075026d))) (q (q (w 0x11e437648c39186 0x23f6082844691f7 0x18d247fc4790e01 0x6cc10346358c8e) (w 0x2406239874a8367 0x1ac2318c6650c61 0x822481c29302b2 0x196431949058436)) (q (w 0x19742fb46338c9e 0x19742f445f78bb2 0xc2c1ae85d90bd3 0x241e29b87b28c9f) (w 0x1592484c0451171 0x1d4429490b89f6 0x24361ed844c90a7 0x189a487c4fb0a31)))) (q (q (q (w 0x1141d246278cb2 0x24461c084468cb3 0x1812489c1010279 0xfd418c45bd8b7a) (w 0x245631a84e48c0b 0x22e248bc1a10985 0x1a9400249198202 0x447185d88d4b)) (q (w 0x9ac2a648e38616 0x5ee0bd80049237 0x1b5248ec2df0591 0x127248fc7b501be) (w 0x11dc3a3449d895a 0x11b4189846e9243 0x11be30c864888db 0x14b2491c3db0819))) (q (q (w 0xf54223892587f6 0x24a61b483a2924f 0x1132495c21d040d 0x8f429949119222) (w 0x24be458866e925b 0x1154498c5690872 0x16f413c493388e6 0xbac1e3822b0876)) (q (w 0xd441ac88e28b7b 0x24de27d84e0926b 0x24e607482ed0249 0x24ee131826b0589) (w 0x24f617680d70249 0x10f249fc3330825 0x6cc105494188aa 0x209e41386088367))))) (q (q (q (q (w 0xd7c2bb85d50bdd 0x55c09d49438002 0x11be237861682af 0x145230bc23d0a5d) (w 0x4e2265c4cb0776 0x3dc09c494581ea 0x9a412e8530928f 0x252e1d985149293)) (q (w 0x24e24a6c1450d4d 0x19bc2b4494f9052 0x198c332866e92a3 0x157c4aac56912a7) (w 0x14d43ad845512af 0x17862f0830a92b3 0x1d024adc6610ac1 0x10b4353495d85de))) (q (q (w 0x257e3ac840d0152 0x12dc2b488870c51 0x2562443c7550992 0x1a9c05386ed05de) (w 0x1d0427c8473085a 0x1cc0024959881a 0x258e339856892c3 0x4a2443c8870ea1)) (q (w 0xeac24683a5005e 0x165c336863f0a2a 0x19d425b86190c46 0x1d4427c87550992) (w 0x29c37682ef08e6 0xc6c044842d0d4e 0x12443a0840b081a 0x257c3ac89590a5a)))) (q (q (q (w 0x217c25b45978e96 0x165e2cb88cc90bf 0x256626483b310bd 0x1592300c6190c01) (w 0x23324a9c56912a6 0x165e2cb83370816 0x15a415c85810ced 0x14c438688a48573)) (q (w 0x165c226844507f6 0x22964b0840c8b2f 0x13a43868533119a 0x175c2e144e98b2e) (w 0x15a413c86770b2f 0x4ea4b0c2930b87 0x17c428a496582b6 0x6824b3c3b31022))) (q (q (w 0x60426c84c3107a 0x1d3c189850d0936 0x13a424d85330e1a 0x20f619b840a89d3) (w 0x14b429982630a99 0x1bb24b5c74f12d3 0xef417786810082 0x18fc33985150ad2)) (q (w 0x188c314866d0c8e 0xc6c3ac84c9096e 0x1d043aa83a3074a 0xc6c20546238ea2) (w 0x188c3a3875912b2 0xe8a311c7510eaa 0x25643ac46298672 0x1d2431487470646))))))) (q (q (q (q (q (q (w 0x188e3a887550c46 0x11cc311823f1171 0x24ec2a646238922 0x1d042b482eb0e86) (w 0x257c314466d8e9e 0x145426487589277 0x19b449d87470766 0x198c332866f0c82)) (q (w 0x188c29885350abe 0xe0c27c896b09d6 0x11cc3a887550712 0x13a418c875b08aa) (w 0x11143a544eb8e9e 0xc641c5838309d6 0x25a2275c74f09d2 0x13a427586238936))) (q (q (w 0xf7c45c44e98e9e 0x123a320c62909d7 0xe24320466d90f2 0x4fc434466f89d2) (w 0x10ec24782ef01a2 0x19cc30386150ad2 0x191421686470d4e 0xecc46685150802)) (q (w 0xf0c27c866f0e8e 0x1d64264847309d2 0x19163ad84550ea2 0x1a9c05483370821) (w 0x1d0432088cd085a 0x1d6427483890c8a 0xf4c46646418eaa 0x1904323c3190c8b)))) (q (q (q (w 0x191a320c4e90e9e 0x1904274874f0706 0x191e04d81248c83 0x19043a583db1199) (w 0x19ac2b4464189d2 0x187432e85d88cd7 0x132425b45d98616 0x17762ee830a8cdf)) (q (w 0x123c339c13f0191 0x199426086130812 0x157c0c1866309b2 0x14d42dd854d04da) (w 0x130c11981a084db 0x90a331c4d9031a 0x130c0ce893b90b2 0x24ea4acc1830936))) (q (q (w 0x6e426284090512 0x198c0c1886512b2 0x1d1c1d9826d0a5e 0x10b41ef88810d4e) (w 0x142c3ad8455119a 0x1c3418c83830712 0x126c27484f90e9e 0x11cc3ac87550c82)) (q (w 0xe2619a84c084db 0x9b6274864504d9 0x142e26088410989 0x9b43a583e10009) (w 0x2542136c4e90e1a 0xad4274c5c70cca 0x28c4a686ec8b8f 0x1906386800511ae))))) (q (q (q (q (w 0xc2a322c0e90879 0x11fc2b445df8bbe 0x19960f385088cc7 0x21061cd88ad091d) (w 0x17dc1854865806e 0x182630c86088bef 0x13c2440c09b04f1 0x13a415948d786d6)) (q (w 0x24ee4ae86ec89d3 0x10b435380a70152 0x14cc18d8491110e 0x1c34452840d0816) (w 0x220a452c8cd0eb2 0x23ec239874b06d2 0x220e45289210e1a 0x1154331882f091d))) (q (q (w 0x15a4497843a8cc7 0x229617082c6905f 0x4da47dc4ef0751 0xc8c1cb492180e6) (w 0x25361918810925f 0x8fc0c084d9122d 0x1c3442c800503b2 0xccc205470d8e9e)) (q (w 0x14cc38688a6922f 0x1c36441826d0936 0x49a441c18f0971 0xc6c1ce4959806e) (w 0x21e036808692bb 0x91a24ec1730939 0x5b40d0424782e2 0x12860b984a08343)))) (q (q (q (w 0x762122c1710489 0x5bc0ed41d982de 0x68e0b681a283b7 0x152a124c1710491) (w 0x5c4121454b8966 0x16ee25985ba8487 0x13622a6c4b30a99 0x12c428644d9895e)) (q (w 0x21860b888608a1b 0x246a0f5c16f03d5 0x59c0e7491b87f6 0xcae180832a839f) (w 0xd7a1b0c30306c1 0xc0c1ae435f8606 0x135e25384d686bb 0x15122a3c4ab0a8d))) (q (q (w 0x5940ca45458956 0x141e2548506832b 0xf321e8c30507a1 0xc141e743cd860a) (w 0x7360b381cc879f 0xca20cbc165032d 0x5ac24b43298602 0x12560b58494892f)) (q (w 0x24e224cc16b0931 0x11cc4a0493988fe 0x240e48187c29283 0x8ba323c2ef0c8d) (w 0x5bc002422f82d2 0x250e181894282df 0x198a49ac3031269 0x50c49c466388f2)))))) (q (q (q (q (q (w 0x15d62ba80009273 0x22bbc5770001 0x15c4000456f8ade 0x62b980008ae3) (w 0x5e22b9c59b02f1 0x167c0bc459b8b3a 0x167e2d081788b3b 0xc2a0bcc5a302f1)) (q (w 0x19dc2b4430b8bb6 0x163630c858c8ad3 0x18722c7c5d70b1d 0x19742f145a18cba) (w 0x16b632e85ac8b47 0x15ba2ebc65f0bd5 0x197c2cd456f8cbe 0xc2e32f830a8b37))) (q (q (w 0x16722b8c6530ae1 0x194c2ee459d8ca6 0x631e80008bb7 0x17ea2cfc63d0b3d) (w 0x183c2ba45dd8c1e 0x177e30785de8aeb 0x16ca2d5c5d50b55 0x17542bb45b38baa)) (q (w 0x5b60b680048aef 0x120bfc17f0009 0x5c4002417382e6 0x5f60be800482e3) (w 0x122eac7170009 0x1cac00245e38dd6 0x17ee39b80048bd7 0x12307c7330009)))) (q (q (q (w 0x1cec00246198d92 0x18f639780048c3b 0x632002c67f0009 0xc1c24b40038006) (w 0x12561838494831b 0x63224bc3070931 0x129424a418d894a 0x125e2528496892b)) (q (w 0x246a24cc4ad0941 0x120c32344a18966 0x11ee23d85bc8c8f 0x10fc2038123073d) (w 0x258c45885ff0be6 0x24ba2dec9510ce2 0x19ac28c45ff86ae 0x18a61b186288ca7))) (q (q (w 0x14ca32ec3f51249 0xe8a1fbc52f07ee 0x18d44b1465f86de 0x19de3a98755126e) (w 0x37c2b2887f0879 0x238a33fc2d308b2 0x24da192c325063a 0x1ec1f146c98922)) (q (w 0x1c5e2bb85fc8dd7 0x254a395c3c30a61 0x1cbe3a9875509f6 0x111a329c4fb0ca5) (w 0x492399c0d10786 0x158a39bc6750afe 0xc9c1ce473b911e 0xf2c49a491b806a))))) (q (q (q (q (w 0x18964478624924b 0x1432497c089080d 0x257e27b895383e2 0x224208496b89e2) (w 0x18ae2ef862a92db 0x141e28385df0c75 0x13e42e5463b83d2 0x25be08184488b97)) (q (w 0x103422380711171 0x1414281883692e3 0x25d6335851492e7 0x25aa4bbc4fb0a29) (w 0xf0c206496b86d2 0xf3e2fb83ce92f3 0xcaa2fbc3571261 0x63c26149318016))) (q (q (w 0x25f6053840c92f7 0x123c4be81210dd9 0x21d41e1843d0736 0x19d42fb88b10bea) (w 0x10e24bfc35712a2 0x126c1e184f1069e 0x14dc4ab49818e1a 0x9b627c826d0eae)) (q (w 0x135428d81ad0aad 0x155c26484949307 0x5e412782550a4e 0x140c2ef861f1306) (w 0x108c2af85630a0a 0x195c447857d0852 0x19c44a8896311aa 0x9e24c2c3b30a6e)))) (q (q (q (w 0x5e402e8063051e 0xc9c0d38195126a 0x146c44384b90a0a 0x187c26484970a2a) (w 0xc2c2ef87510b4e 0x108c1a889810876 0x189c458857d0852 0x25444b189330b2e)) (q (w 0x9b41d985690ce2 0x26143ab870d0786 0x1d1438584550eaa 0x157a031c7530e9a) (w 0x14dc4c2826d89f6 0x1d6c4a8888f08aa 0x1d343a2870b0eb2 0xc6c1e1840a9303))) (q (q (w 0x26262488526930f 0x25f406883c30875 0x1d52434c6ed10d2 0xcc426049819302) (w 0x131c26487510936 0x25fc2be87530a2a 0x155a4c5c3b312c6 0x6540bc8543051e)) (q (w 0xc9c25c851b034e 0x1d343a888870992 0x19c432b86270e16 0x169c3aa89630afa) (w 0xc2c2ef84910936 0x13e4282850311ae 0x1d4c031830d1316 0xe443a2874d12fe)))))))) (q (q (q (q (q (q (q (w 0x1d6c3aa83b30862 0x1d5c46684230852 0x1d6421686a71302 0xe6c498839680c7) (w 0x24c624d84f0910f 0x18e03184550eb5 0x25fe1bb8375072d 0xe5c01080070aed)) (q (w 0x3dc2244981873a 0x263642d81cc9317 0x11962ed860d08c9 0x22e22edc61f0929) (w 0x263e222860d87ba 0x1d2c227860d12e1 0x146c1be86648c1b 0x1382332c4c90a2a))) (q (q (w 0x23324b8c37d06ea 0x18b2306c0630c1a 0x26143ad462d8af2 0x1c2c3a2874d09b6) (w 0x1d5c3aa860d0eb2 0x9b629b826c930b 0x1d5c4c287530eb6 0x18344a8888f0eb2)) (q (w 0x190420649858eaa 0x21d4247898507b6 0x18343aa83b30cea 0x18e031874b119a) (w 0x183626283470985 0x1532320c30f0a99 0xe0446b498584d6 0x9124c8c49b1262)))) (q (q (q (w 0x264e16582c904be 0x22e24cac141091d 0x1e41f249978146 0x1dc14349998892) (w 0x26764aa85629337 0x111c29880d11109 0x26862818514933f 0x2244bc43af875e)) (q (w 0x26961b684489347 0x123a4d3c23d0509 0xf0c49749a988c6 0xc62497c447026e) (w 0x254a234c46908ce 0x254e27884f70716 0x135a418c831091d 0x684261462b8c56))) (q (q (w 0x26ae05688b88343 0x2576208802f12b9 0x266422249ad827a 0x26be07d84469333) (w 0xb1416480770489 0x15cc2d681cc9363 0x26d626384c09367 0xb12492c3c51249)) (q (w 0x14ca0eac23d03aa 0x17640c649b787c2 0x18de43a86369373 0x25da4ddc3870631) (w 0x176424b49778766 0x14b4375852e8bb3 0x125c2d085728dd7 0x1040a98138937b))))) (q (q (q (q (w 0x254c1898998937f 0xccc26049c192d6 0x271602081389387 0x762327c0270c9d) (w 0x166c2db41f183e2 0x22542f4835e938f 0x14ac12985468bd3 0xa408a42538a4a)) (q (w 0x272601285e88a8f 0x10424e0c3691381 0x245c19988b900ea 0x273603187471397) (w 0x10b420889970d4d 0x25cc0d484ba932f 0x108c4cb82550636 0x158c2ab855f0852))) (q (q (w 0x1c2c3a2874d0a6e 0x19543aa87510992 0x19c4313882d0cc2 0x1d644e687570eb6) (w 0x14dc2b14997919a 0x274618585e4939f 0x134626881910971 0x1c324e9c09b0251)) (q (w 0x19442a2470d865a 0x9641f789d58bbe 0xf7c057840c93af 0x15944eb855e93b3) (w 0x13ac386840a93af 0x265c03187470e92 0x1c364e688cc89d7 0x13ae3ac841b09d5)))) (q (q (q (w 0x2c3a5812910d1 0xc6c194880d001e 0x17940d381630976 0x1a042ef830b02f2) (w 0xef41dc81e50a86 0x145428b855f091a 0x19842bf86090c4e 0x19d4338872f0c7e)) (q (w 0x13ac3a984fb105a 0x1c2c3a2874d0eb6 0x1a9c211841b0852 0x132403188cd085a) (w 0x1d544cb870d0ea2 0xf7c20644eb8eb2 0x197e196865e8d03 0xb2a385c25f0485))) (q (q (w 0xe04302470d8482 0x138c265864e8c0b 0x258c33b86310afa 0x1d143a6849312a2) (w 0x1d4c3aa84fb00c6 0x19de1b4898e8c9f 0x19dc32789cb0ea1 0x1d2c22f845b089e)) (q (w 0x1d1c275875b08aa 0x18e466875700c6 0x22e4327c3e1135d 0x1d2c23186cb00c6) (w 0x13ac227875b08aa 0x104403a891680c7 0x1c449f44eb8666 0x132428d467780f2)))))) (q (q (q (q (q (w 0x1d1e42c82c68e5f 0x4523a6c0ab026d 0x21ec15a475185ca 0x1d56020813a8ea7) (w 0x1d6e2a1854112e5 0x10ea1c2c3850059 0x126c285486981be 0x15340c3850c8a17)) (q (w 0x24fe03a816c90f7 0x1db24c7c0f30e21 0x13d627c84fb09ea 0x1b324cbc1d70ed9) (w 0x4fc0a6813701e6 0x104c1d0844c9397 0x9540bc49cd87ba 0x277605386a893b7))) (q (q (w 0x104c22b831b115d 0x40403c86cd0eca 0xed423b802f01e6 0x1d8c05689cb10de) (w 0x1c4401f86831116 0x75c16548af8e82 0x37c3b6875d13bf 0x180c1cd843b06ae)) (q (w 0x115c24786111156 0x55436649e188ee 0x1ec1ee876513c2 0xed44e5840d0786) (w 0xbc437803f0d06 0x1c4405688af026e 0x21be44587630e82 0x1d92457c42d0ee5)))) (q (q (q (w 0x27724e5c6cd01ee 0x27763b9888d085a 0x1c424f0c21d0411 0x265c27a49e380e2) (w 0x278c4b244f589f6 0x272a4b2c86f0d06 0x25ca4cbc46308aa 0x1c424e5c4d309aa)) (q (w 0x148411749e58202 0x4342b1806704a2 0x1c42117c2d3056e 0x71c117875d01fe) (w 0x83c1088741040e 0x163c4378767041a 0x184c447861b0b02 0x3444f287650876))) (q (q (w 0xef424786110c06 0x1dd44cb89650ede 0x1dc41e289ca845f 0x1dac2b1893105aa) (w 0x13e426984c90eb6 0x1c3c3af85190a36 0x1354487876d0ece 0x15f43b9822f0a36)) (q (w 0xd3c309888f0c2a 0x27943b2843b087a 0x123c308860301a2 0x265c4b2876f077a) (w 0x263c366422f8eea 0x27943b2422f845e 0x1b32117c22f08e6 0x2594117898f029a))))) (q (q (q (q (w 0x8bc4ee813c845f 0x3942bb422f90de 0x75c495425181c2 0x38c0738574856f) (w 0x20861b288208c37 0xb2a437c1030899 0x1c42495c2c904be 0xb224b2c7690006)) (q (w 0x12444da498f81fa 0x26d60eb82c8932f 0x27960d981a30415 0x82a4a1c0211285) (w 0x11120f5c20903d6 0x130a222c44900f2 0x8bc37749e78336 0x27ae11b82c493d3))) (q (q (w 0x13dc279838306d5 0x27be10e874093db 0x25924f8c241058d 0x4724f9c2e705ca) (w 0x257a4fac11900d6 0x26da4afc9310936 0x157a4dbc71110b2 0x66c10249f78a9e)) (q (w 0xb7c16e896493f3 0xb2403b82c493f7 0xade02182b693fb 0x27fe15182a512c9) (w 0x280606c847f024d 0x1b12501c32f0631 0x1c44614a05829a 0x22ec2068857089a)))) (q (q (q (w 0x124c243885e940f 0x281a243c7070992 0x230c45d885707ba 0x121e243870490bf) (w 0x1c2427d80770a66 0x249c2434a0787ba 0x12744618319140e 0xc6c199832d117a)) (q (w 0x215c1b188bb04c2 0x1c0c38484fb108a 0x98642f88ef11fe 0x22ec46183dd0815) (w 0x149a130c26110ae 0x24fc208432d8456 0x1cc0b844878816 0x98623c8260908b))) (q (q (w 0xb1a42bc0ad1225 0xfd44dd485f908a 0xd161a2844d0892 0x90a45dc18103b5) (w 0x22f6299852d04c6 0x15821bfc37f074d 0x2b445448c38a02 0x23be1ed85329153)) (q (w 0xf6c29682630a65 0x98c121853284c7 0xef43d648ff87b6 0x1c6c056889a9227) (w 0x11d423b87a104c2 0x12fc24e48e991d2 0x281e0cf82889377 0x2826358842d0f85))))))) (q (q (q (q (q (q (w 0x11409e886d013e 0x282e23a826111d2 0x28360b7816d0415 0x23a40228a0b10ae) (w 0x4045064a0b84c2 0x98447480451416 0x283e03c840c9417 0x23a4022813d0e46)) (q (w 0x11cc50587b504c2 0x2b43914a1188ea 0x282c3da8a111427 0x282e130847508e6) (w 0x139a508c4730e96 0x7c42784a158922 0x242413041f189ee 0x28660568136942f))) (q (q (w 0x1a9250dc22b0e29 0xccc2624a1d815a 0x285e50b88e8943f 0x288623a8a0b0e91) (w 0xd161d483450749 0x22e2511c3310631 0x9845088a211152 0x24644804a259416)) (q (w 0xca2480c2611416 0x14a248cc30113a2 0x282c4d549d18c9a 0x8ac13b49ab84c2) (w 0x9844d5813c9417 0x270c3ec49019202 0x10424d5c4ad095e 0x234c2954a278666)))) (q (q (q (w 0x7dc28648d389ce 0x28ae29b85569453 0x284250bca171201 0x4c40978a17139a) (w 0x98448088e9144a 0x9861de88008263 0x197e186885d0cbd 0x4f2098c1311441)) (q (w 0xa12474c10100ea 0x27361448901908a 0x1582508c0750a61 0x124c2934a1789f6) (w 0x13cc1c184f69443 0x2896191839c8707 0x1de437a80d70da5 0x1c0c06b86e0945b))) (q (q (w 0xecc1cd4a2f8f0e 0x13cc51482c89463 0x19b421e4a298706 0x16c2336c56708ae) (w 0x1a620e6c1cd0aea 0x40c1654a33843a 0x1c441758714946b 0x1df41758764946f)) (q (w 0x21de43b86ee9473 0x81251dc1010b49 0x28fe0b78a3d82da 0x290617782ed0eb9) (w 0xb12521c0030e29 0xb22522c16f02e2 0x225c5224a4782de 0x292620d877a948b))))) (q (q (q (q (w 0x27c09b8079081a 0xbac522878b0e2a 0x290443b4a45845e 0x292e4fe8a3c9483) (w 0x292a51fc003147d 0x1bf451f8a4d83a2 0xbbc52689fe949f 0x291449d8a41149e)) (q (w 0xa9417c82f105f6 0x1bda522c29f0546 0xf9a528c41b081a 0xe6a1f3c44307ea) (w 0xedc1ab890f0be2 0x1bf400185e28be3 0x17c62b385f094a7 0x295629783f70b75))) (q (q (w 0x19b252bc0ff0279 0x210252cc357076a 0x21062b383b506ae 0x130a52dc60d0669) (w 0x9941624a5d8936 0x297e03c853084cb 0x6ee0dd81b50409 0x992530c4571081)) (q (w 0xed4489426584ba 0x115422b86e69227 0x1b3c52c877c94c7 0x4043c287790d0a) (w 0x227a532c0d101fe 0x1c6c30c871514b2 0x34453280050c7a 0x2c4507889c94cb)))) (q (q (q (w 0x1b94216869e94cf 0x1f4c21686b294d3 0x2c417d813694d7 0x10b43c54a6794ce) (w 0x1c54175896494db 0x29c622b86ce94df 0xc4b282eb0f01 0x299c175822e94e7)) (q (w 0x29d621686aa94cf 0x299e533878b148a 0x28621cbc357072d 0x5bc1034a7781e6) (w 0x4ec0568005043a 0x286607f8a1894f3 0x29e453dc03f0009 0x19b253cca671432))) (q (q (w 0xbec53c4a7d8766 0x233c46c88d294f3 0x139c319852a91a7 0x1124223834f0786) (w 0x234c308848f089e 0x215a319c5670926 0x40c0b783dd11be 0x2c444e485783ae)) (q (w 0xbec50c816e91a7 0x286450648df94ce 0x27b45324a7f94ce 0x40c07a86190292) (w 0x237c53c804b0552 0x11452286a502e6 0x29965338a1914fe 0x299409b88450595)))))) (q (q (q (q (q (w 0x237e17d8a6711be 0x1f52532c12f0591 0x29e653186d708c6 0x1a6253fc9070f5d) (w 0x22e2540c69d0a6e 0x299c17d8a1911be 0x2a0e249876a94cf 0x1d62542c0ff1171)) (q (w 0x22e404f86a70842 0x22e2543c93b026e 0x1d22544c93b1432 0x24ec5428a89150e) (w 0x146421189ca950b 0x123c30a857d0a36 0x2a261258a87877a 0x324383806f14a1))) (q (q (w 0x106c37b4a51948a 0x5bc52880a31517 0x15b2528c707040a 0x242c29986611182) (w 0x71c380849d09f6 0x1d403982cb13be 0x118c0bd86ff00e2 0x6dc06687030e12)) (q (w 0xb745298a510336 0x2a1417f82cd05be 0x2a1a460ca450d8a 0x1c1c3848463029a) (w 0x1c0c33e8a530496 0x83410c821d042a 0x1bec36286a11182 0x2a142b386e90de6)))) (q (q (q (w 0x1a0c54489649183 0x83410c821d042a 0x1d9c387875f0ace 0x1c403580c494a3) (w 0x13cc24f817b0e1a 0xadc3414a8789f2 0x14544a583bd0ec2 0x2a1c2b286670afa)) (q (w 0x27e40db876b0992 0x1dcc3b781d7040a 0x27ec1668a850eea 0x4c02b42b785fe) (w 0xef43b086830086 0x21d424783ab0766 0xadc3b6890b0cd2 0x294417f82cd13f6))) (q (q (w 0x1dcc3ba814108c6 0x1b343548a450ede 0x2a142b388c105de 0xade5068a8480af) (w 0x4d607f809f0269 0x5c416548c1856e 0x5ec51f49fb83fa 0x27ec17f82df05ba)) (q (w 0x18f2543c72714a3 0xafc4f6814d14b2 0x34438d817305fe 0x18f42f888709513) (w 0x8340fe860f13da 0x2a1c081889f1512 0x29ec30c81730e36 0x2a14022802f148a))))) (q (q (q (q (w 0x1b02460c8c1112e 0x28643588a878836 0xb7411a82c29513 0x7f410a82190006) (w 0x29860a68a60951b 0x15c4608a890d49 0x230649082c680af 0x1a8407a82e10d4a)) (q (w 0x2a2602b86a905de 0xb8417f4897912e 0x2a1407a889713f6 0x225e5448a4500ae) (w 0x2a3e38882ef0bc5 0x2a4652982ef12c9 0x7f4549c9fd151d 0x2a1444b82e105fe))) (q (q (w 0x7f65448a4500ae 0x45408b838d0059 0x2a4411a8a8e912f 0xb8417f82150432) (w 0x15c5448a85148a 0xb1c07c8a8e9513 0x251402b82e11512 0xbfa02bc05703fa)) (q (w 0x2dc09b41fd93f6 0xb8409c81fd14ce 0x15c05d8a8501ea 0x25160eb89ec83fb) (w 0x4dc05b88df14a1 0x15c05d8a850e4e 0x75c27b49fb8272 0x24264848a0c94a3)))) (q (q (q (w 0x27b60eb817313da 0x18f2395c5350e55 0x27ec0818a8513da 0xd5c1db887293db) (w 0x1c6c0a48a5890e7 0x1c8c068804514f6 0x27b430c82b70206 0x15c54281fd13f6)) (q (w 0xc4425783888293 0x52407f813883fb 0xc4647c88dc856f 0x23021c4c4f91141) (w 0x10843fe48c181fe 0x21060a788410f7a 0x2106420841d0d15 0x21043d884210f41))) (q (q (w 0x1ed2420ca79005e 0x286402b8841083a 0xc4446082e1007e 0x2a1415b804503ae) (w 0xb2a15bc14901fe 0x52407f82b71242 0xade17788ae8293 0x21063b782ef0e05)) (q (w 0xadc460c42d0e0d 0x27c202bc14900ae 0xe24380414994be 0xe2627d8700856f) (w 0x146247cc0b30819 0x293a15bc90f056e 0x7dc0fa8181030e 0x27b61d9848e9243))))))))) (q (q (q (q (q (q (q (q (w 0x6ea31bc9370c6e 0x145a0edc18103b6 0x5406349fb8992 0x17d41cd4a5982c6) (w 0x297e23e83570cea 0x138a53dc8d50a55 0x1be2542c9510c62 0xd5c21e4a8986ae)) (q (w 0x2a5e07e8446952b 0x25d254cc1d30dd9 0x115437c497589f6 0x105c20f89c89537) (w 0x198430184390876 0x46c36284590abe 0xf8403c86f90b7e 0xf0c37b86fb0de6))) (q (q (w 0x1bac29a854d04d6 0x25a42f183e100de 0x13e41c5838f0e12 0xc4c1b883651262) (w 0xe4424d84db0dfa 0xf642f143658e0e 0x7dc08d86c4871f 0x13e4286867f03f2)) (q (w 0x13640d041f98e12 0x8221ecc18103a6 0x7640cd84c3037e 0x7e445383d914a6) (w 0x216411f80770de2 0x257c1a783a10bc6 0x15241ff86f90b7e 0xfdc1c7852d107e)))) (q (q (q (w 0xcbc1b283190cba 0x7e624d86fd0666 0x18341b2c40d0669 0x126c52981d90336) (w 0xd1c1ec41d983f2 0x7640c081d30342 0x1ec11c823f00e6 0x2a6452941a18936)) (q (w 0x6860d085e283b3 0x6860d082a910a1 0x178a1a3c3df0bc5 0xc3446b838f87c2) (w 0x6842998347066a 0x6860fc849b09da 0xc3c4b4838f06d5 0x6841c181f90dfa))) (q (q (w 0x1cc1b2438f8936 0xfdc0fc83d50bc6 0x6841c1838f0632 0xe0c1b5849b0dfa) (w 0x6860fc849b0342 0xd1c4b4831312bd 0xcd40d0849b0dfa 0xf844b441a183f2)) (q (w 0x32c21086a083f3 0x25a42dd893f00de 0x1bdc2f181f90dd6 0xc3c19883490c1a) (w 0x126c37e87070342 0x14bc03d85e28343 0xf7c54541f98a5a 0x1c1c2a489690bc6))))) (q (q (q (q (w 0x76424d86fd03f2 0x208c24d84c50372 0x248412141d98342 0x14bc3768187033e) (w 0x6e426c830f0a9a 0x61c0d08823098a 0x76427983830a1a 0xc3c28541f98936)) (q (w 0x68437e807b12d2 0x21ea0d0c1f90936 0xe0c0d0852f07ee 0x68624d81d909e6) (w 0xe920ecc3690749 0x20ec4b141f98086 0x291406443478926 0xaa41178a4086cb))) (q (q (w 0x5b44e6436b85d6 0x106c20e86c0871f 0xf6621686b08743 0x2822123c07b048d) (w 0x192c2b043a18742 0x105e31284b887ff 0xe8220fc41d0d75 0x1ec44e44ed91be)) (q (w 0x2c4285c40d050e 0x16fe46086a08a93 0x16fc27685490741 0x1d621b5c36b05da) (w 0xdac276c6a7085a 0xd94036816c86d7 0x294144828702b2 0xbac1b58a45045e)))) (q (q (q (w 0x1b141de89a885d7 0x4fc0b1815f0cfa 0x1bdc054850a86cb 0xbac43b87070836) (w 0xaa4176836b148a 0xb9c1728a5285d7 0x6fc0dc820886d7 0x15260568a0c8a17)) (q (w 0xdbe186836f1029 0x5b2312c0ab1191 0x66c51f467f94ae 0x18aa37ec4ad093a) (w 0xc762538301063a 0x10440668349002d 0x1dbc1d987608c57 0x87c11089649077))) (q (q (w 0xf9e03c83e6907f 0xf62428c29f13fd 0x1042f148778836 0x191623f864490f7) (w 0x29ba453c00302e1 0x11f42ff48c194e6 0x232624289588bff 0x274a42ac47f10a9)) (q (w 0x23144b444838906 0xf3e18283ce91bf 0x17a2490c4ab13a9 0x59c0e645e98606) (w 0xc460808310839b 0x18a218ec3230639 0x12a44b94629861a 0x256625389ca9263)))))) (q (q (q (q (q (w 0x16f23adc4a90eb5 0xbb442a45bd890a 0x120e177848285db 0x27b242ac4771461) (w 0x9040a4496588ee 0x17de23e85f68293 0xd9223bc4770c6d 0x161c01e436582b2)) (q (w 0x50437346378ae2 0x25ce3c08a4292d3 0x26a61fb854d0a5d 0xb9404080f3112d) (w 0x27262278446912f 0xd124e5c4930971 0x440ca49d386d2 0xa7414c8a3e832b))) (q (q (w 0xbc0c7820893ab 0xc5425888d693db 0x223c48548d7895a 0x2826079874c93ff) (w 0x136219cc36f0671 0x14ca1b7c4c30c1a 0xa2e11f828b00ea 0x2ae055899b0e99)) (q (w 0x135a3a6c043074d 0x132438344d78c5a 0x13cc1c1850c8c5b 0x1fcc26488068707) (w 0x1fbc26487fc8a1b 0x28c60018a0c9337 0x17aa521c2150432 0x86410a8a6f8006)))) (q (q (q (w 0x1fa4001861c94e7 0x296e52d84c49517 0x2a662b1875b0ac9 0x2a763e085370f89) (w 0x2a7e2fd853710e1 0x292a550c35709cd 0xb7451f4aa383ae 0xa5c41b4aa585be)) (q (w 0x2a9e0548286852f 0x1492554c23d14a9 0x105c2b04aab878e 0x275220bc4fb0926) (w 0x14dc3f64aad895a 0x1872557c7e90fca 0x2a7e5578003153e 0x2ac6256800302e5))) (q (q (w 0x2002118c231114d 0x145a559c8050a6e 0x124c264852711c2 0x2ad60f089b291c3) (w 0x173e2ce85cf05b1 0x2ade36282ef0d99 0x290402b815f0b7d 0x22be45786a89573)) (q (w 0x2adc0af8ab905de 0xb5e520805705ae 0xf6c16c824b0489 0x2a5c2e982c700f6) (w 0x1d8c3b285df01fa 0x1094227845508be 0x159c247841d0856 0xb3402b813f05d6))))) (q (q (q (q (w 0x2a5e1de87670ebe 0x9b419d853f09ad 0x113c23486330a52 0x113422487710786) (w 0x14541a78211121a 0x1db427d84e5121e 0xb1c0e381d70446 0x15c09f80fd0592)) (q (w 0xef43b487670e1e 0x84412c85ce89af 0xbac27d890f0abe 0x1db40eb8a928423) (w 0x135c3b284550422 0x1d9c38782cd1276 0x184446c88cf077a 0x184c44786150afa))) (q (q (w 0x1a0c0af86a9152e 0xb5c55b805702c2 0x1d8a26bca411082 0x57c35484d7083a) (w 0x135e5208057156e 0xadc37c834f0879 0xb2410680d101fa 0x84438081d71546)) (q (w 0x184c301857d111e 0x159c24786110c2a 0xb5c166813f1276 0x19f41de86fb0dd2) (w 0x2adc0b084d705de 0x8464208a4100ae 0xe1408d806d02dd 0xb2416381d10892)))) (q (q (q (w 0x113c22a86f901fa 0x58426b82ef0422 0x290402b893b156e 0xbbc3b2411b859a) (w 0x118c08d42118df2 0x135e29b8772856f 0x239c382453f8ee2 0xb2229fc53f05de)) (q (w 0x1bd2083c9fd020e 0x1daa2e7c76105de 0x155a319c6ff05de 0xd4c3b648d98992) (w 0x1dac0bc88230bbe 0x132426a853f0a82 0x46c16a82d70ee6 0xc6c3b3870f0ebe))) (q (q (w 0x131c309888f0abe 0xd3c27a894b067e 0x18542be893b10aa 0x18444558567073a) (w 0x290402b813f12ca 0xdc42083b3056e 0x84a27ac2ef0d06 0x252c28c81af138e)) (q (w 0x2a8c3b649c78766 0x12c10e89c709f6 0xbbc387876709ea 0xb5416b82cd1276) (w 0x259430a857d0236 0xadc5208057027e 0x27f40b844f59082 0x13ec38081d7058a))))))) (q (q (q (q (q (q (w 0x210452082cd1276 0xd4c2ef49c789ea 0x1c042a084d308ee 0x2a8c38388e7031a) (w 0x5e42bc86210c5a 0x14642af820d035e 0x1ba437d89c71296 0x15f444784f50de6)) (q (w 0xecc4b286150c26 0x290402b813f1276 0xb5416b82cd1082 0x2a3a16bc2b70236) (w 0x14d429f8a410292 0x10b43504149859a 0x157c334887506ca 0x15c2b387070292))) (q (q (w 0x11de15b88411482 0x184c44781490abd 0x58c4574149856e 0x52424783bd0d06) (w 0x4fc2b3847705de 0xadc4208a4100ae 0x1c04177876c8293 0x22841b48106856f)) (q (w 0x13e427d82b703ae 0x42416b85cf0292 0x24ec52082cd0236 0x2a4c520411b9082) (w 0xcfc26489208293 0x158c12d83f30602 0x198408684bd0972 0x181c301858f1072)))) (q (q (q (w 0x1c34068843d0c16 0x18cc24f8a8f0a3e 0x8144fc8459031e 0xb841798a91156e) (w 0x8440a482df05ba 0x15c09f856706d2 0x22841a785030236 0x13e40eb84f30922)) (q (w 0x210427d82b71482 0x29f410841499276 0x2a3c38680d1020a 0x2a4455b89f9093e) (w 0xb7c16e82e105e6 0x13cc4208057027e 0x2904450834f03ae 0x292a108c5cf1276))) (q (q (w 0x524108825b85fa 0x13e427d82b703ae 0x210452080571276 0x290417e80568293) (w 0xb5e17b80568423 0x844520893b1496 0x11de0ef81cc8423 0x15da27ac3db0a59)) (q (w 0x1a0a069c0d501a6 0x173c1d583bd03f2 0x13944b2848f069e 0x198433488cf10ea) (w 0x15c09f85671216 0x71c0a4811b1082 0x290410881d7056e 0x57c45740d59276))))) (q (q (q (q (w 0x15c06a8463156e 0x3f422440d59482 0x15c2b383648293 0x35417788411482) (w 0x35417785be83f3 0x118c4ff453f8176 0x57c0fc8ab70c26 0x354177853f0d42)) (q (w 0x46c10881d7056e 0x290449d80571082 0x87c110823081ab 0x7e652285be8237) (w 0xb2a108c0d50e11 0x8ec0fc828700e2 0x178c17586f10422 0x14fe27d88e0856f))) (q (q (w 0x105e29b84c9082d 0x7d61c181f509e5 0xb0414380710bc5 0x8440fc82eb0de2) (w 0xd3c22642c1856e 0x173e05782868b1f 0xbac37882c1058d 0x294c0cc86ec8583)) (q (w 0x1bc416081ed05ba 0xade15b821105d6 0xa12160c3c31391 0x7e610881f9056e) (w 0x8440fc823b0bc5 0x8c20fcc2eb0de2 0xade1438289033a 0x158a303c955139d)))) (q (q (q (w 0x1984305c43b0e56 0x18b633a882d0c12 0x28f2319c21913f1 0x1d6c2b146ed820a) (w 0x20b43308a988e57 0x69437486f30852 0x1c0c16f82dd14a6 0xb8436284630e0e)) (q (w 0x21060fc82cd0e12 0x1984214872b1295 0x2102395c82d0c7e 0x68438048418262) (w 0x75c31941a18e0a 0x24861158278915f 0xada1ffc3ff0a4d 0x67426181c31202))) (q (q (w 0xbac02b86aa833b 0x1adc00186a4856f 0x1f74001863c8d6f 0x271e001816e92ab) (w 0xa744e4cab11351 0x1e9c001871a93ff 0x18c175874294fb 0x2a3e24987ca8e87)) (q (w 0x1ac604d808b0d61 0x2a4e30c814d0009 0x2a5e0a6814b0cf1 0x1d8a505c2eb1415) (w 0x1ac635886a9011a 0x17ea537c7d914dd 0xd3c2724a998006 0x2aee17589629573)))))) (q (q (q (q (q (w 0x1032274c2eb09d1 0x7544ff4abd908a 0x28f255fc2f10532 0x28f60eb82c505ea) (w 0x14d42bc85050ac1 0x124424b852f0c42 0xacc01181ce9583 0xa22561c2eb0562)) (q (w 0x2842562c29f0142 0x95c0bc4a11908a 0x5ba12bc4ab0352 0x207c0b64ac78146) (w 0x454015846a903f 0x9fc102402b822e 0x15c3bc427f858a 0x1cc2064ac985d6))) (q (q (w 0xe3a566c07b1597 0x1d4c21e46258c4a 0x137427887bc8ea7 0x13761a7849109f2) (w 0xecc3d0862912d5 0x26f2314c7bf0756 0x15940f385370a86 0x116c2ef49bd8ac6)) (q (w 0x3d442f8136959f 0x158c2a083ce95a3 0x8743a44ad38c0e 0xa341d0816305fe) (w 0x2b4c166855b0aae 0x1154499894100ca 0xef426e87b50d16 0x145c1dd83b90c52)))) (q (q (q (w 0x1ef424887b70a36 0x15f43e287c30992 0x223c33a860912c6 0x12d4338865712a2) (w 0x268226ec7bf0262 0x14dc2ec49a18772 0x17662ab84230852 0x93417082b10ef5)) (q (w 0x10a40af893105fe 0x13e427981c70742 0x1ed436a86290a2a 0x26f422a846308b6) (w 0x16043de84910e3a 0x8344a8888f0ad2 0x26842ec81ad051a 0x19c432b89630afa))) (q (q (w 0x1efc26487c50262 0x1e443db84b50f86 0x10a42ef424d89ba 0x9540f281790846) (w 0x26842ec81ad049a 0x19c42be865709ba 0x1c743db879112c6 0x4c43e187bf0992)) (q (w 0x7dc525424d8f8a 0x75c279838303ea 0x14d430b8a9c89bb 0x18a626e87488c2f) (w 0x1ef412682eb0ef6 0x9dc3b1424d8922 0xbfc0bc829f034e 0x14bc16681e50446))))) (q (q (q (q (w 0x150c0b185df1216 0xe8421184890a6a 0x1c743db87910aae 0x1a2c1dc83bb0f86) (w 0x8340988975077a 0x2ae60e38ab8937b 0x2b4e0218207074a 0x1a2c28b820d0e92)) (q (w 0xef42be86350f42 0x25d44b183ab0766 0x9343e284fb0262 0x2b563df87c30992) (w 0xe8406a815900ad 0x1dec30bc5570c2e 0x145c321865705d6 0x1f1427d87c30992))) (q (q (w 0x24fc42446438f7e 0x15a496c92d134e 0x24b43b180d51206 0x1f14175877b051a) (w 0x1dec30b87c29207 0x1a2a30bc7c505d6 0xef4496c7a115a6 0x15f428a894b0756)) (q (w 0x185c32a865b119e 0x13244818643041a 0x1f143df84fb0e92 0x93424987c115aa) (w 0x1782126c4910f86 0xe0a22dc45f08b6 0x2b0c15881dd038e 0x185e22f8ace83bb)))) (q (q (q (w 0x90c0e381870705 0x14b4111807b0562 0xa2c43646438a5e 0x9343dd8491033e) (w 0x196e098882c8517 0xddc1f885371371 0x242c2b085170686 0x8121a1c4fb121e)) (q (w 0x6721f8c36f1176 0x6760cf836f0302 0x22ee07c8235058d 0x3f42248ab90591) (w 0x26e600681969207 0x131c2ab828b1539 0x9343dd849110c6 0xee428e428b8f86))) (q (q (w 0x51c37b4ab98bb2 0x2b3e02180450d16 0x142e261850b06dd 0x2ae655c85030bb1) (w 0x1f0456082d10af1 0x9dc5058223044a 0x131c26a84c3031e 0x1c7424a8ab90c42)) (q (w 0x15a42cb87bb0922 0x196c31f86550cc2 0x1edc12687bf0f86 0x2ae609887c50f22) (w 0x1a2c569c21d15a5 0xecc56ac3bd0f42 0x2ae427d890f0756 0x2aec31a828b0ec6)))))))) (q (q (q (q (q (q (q (w 0x1efc32d863f0caa 0x2ae63a487c50262 0x185c2a883bb0a39 0xb4428285650ac2) (w 0xa4414785788a3b 0x24064808a0695af 0x1d8c3a48a07833e 0x187c310851d15ae)) (q (w 0x1c743db8791092a 0x1efc3e2824d0f76 0x196c330863f0f86 0x255a28ecab9051a) (w 0x15440bc8ad98c2e 0x145c1dd82d109aa 0x13ec487834310b6 0x18fc3308ab90a3a))) (q (q (w 0x1c743db87910cb6 0x1efc3e28131049a 0x18a43de43438f86 0xd0e1a1877b0922) (w 0x1e843458ad30e91 0x243c1d583b3077a 0x20b44b1863f0c6a 0x1efc3e2813109f6)) (q (w 0x26842ec43438686 0x185c2a789568777 0x187c1dd84d30a22 0x9343db8791092a) (w 0x1f0c3df87c50262 0x196c32a863f0686 0x134c29a8ad88777 0x88c4de861f0a5e)))) (q (q (q (w 0x282c13b87c1031a 0x1e443bd83f1031e 0x9343dd84910f6e 0x19841a1820d0f86) (w 0x165c3df84fb09b6 0x4c43e283bb0ad2 0x196c32a828b0ec6 0x26f454e855687e3)) (q (w 0x14763e187bf0f8a 0x1b5453c89950ded 0x1c7c45d8a57020a 0xb1c0e8820110da) (w 0x2a9411180891496 0xfc40cd827704f6 0x8343dc828b0ec6 0x63c3df85130c22))) (q (q (w 0x165c28e84c70986 0x19841dd81310ad2 0x12441a1865b0caa 0xa2e3a4824d0f76) (w 0x88c1158ac11539 0x79428281dd0ac2 0x1d8c2c0828f15ae 0x1374503877b0ad2)) (q (w 0x1eec248871d0f6e 0x1f0c3df87c50262 0x6b4146865b0cc2 0x16cc3de83430516) (w 0x1d2412684950c42 0x25dc1d58ad483bb 0x18d43df84fb12ea 0xeee09887c512c6))))) (q (q (q (q (w 0x158430b81e513b5 0x6b4269855112ae 0x6b41dd8748835b 0x1edc3c881dd09f6) (w 0x1efc3e281310e3a 0x196c330863f0f86 0x1d220eec3430516 0x5641ec419d833a)) (q (w 0xbac3bd80d500ae 0x12443dc819d0517 0xbac3bd824d0f76 0x6763e287c303ba) (w 0x24020eec28b0f85 0x218c0cf836f0386 0x14d43218a9c849b 0x156c28b43438ef6))) (q (q (w 0xfc607985a487b3 0xef41d380430d15 0x2a74196451d8756 0x3f436a432d8f82) (w 0x156e25f88fa8aa3 0x160432b83430aad 0x4e21a1c5690ce2 0x65425c45a5807e)) (q (w 0x14220cac4c90cde 0x10c19a450986fa 0xcd6104860d098a 0x118c3da864f0da9) (w 0x21b4262c44f08aa 0x15b62b686548bb3 0x2542306c2cd05fd 0x4c40ce832d0c9a)))) (q (q (q (w 0x26fc37b46298f86 0x1d4c068891f01d2 0x25ac0e3834f0f6a 0x10c410820712be) (w 0x190e3e285d90262 0x25441a1854f0e75 0x176415487c30262 0x9343b186290f8a)) (q (w 0x1b42a3871e8687 0xbfc52a825d00ee 0xb3416986d502c2 0x1554395473b8f8a) (w 0x190c1a187a10522 0x1e442ec886d0e76 0x66c3e181310e3a 0x9343b186290f8a))) (q (q (w 0x2b4c3d04343866a 0x18d448783ab0766 0x1ef427d8abb0afa 0x17663e281310686) (w 0x2a12314c63509c5 0x1ef452584fb038e 0x17643bd84dd154a 0x6743dc83350336)) (q (w 0x1e8219ac7c50262 0x19bc1d9831b0a3a 0x6742be88390a36 0x1f0c09889630992) (w 0x51c42686f68bb3 0x123a321c13f159e 0x190c247472b88aa 0x21b440884c50f42)))))) (q (q (q (q (q (w 0x1304278831b069e 0x146419684c709f2 0x17cc32688750a36 0x258c4a886750afa) (w 0x1f0c3e28131033a 0x1a2c1de824d0ec6 0x1dec2ec87bb066a 0xef432987bd09ba)) (q (w 0x1f1409883350d16 0x1ef219ac5d90f76 0x7ec1de81f50ca6 0x86410e836f0d16) (w 0x4c42ec87bb066a 0x156c10343358f8a 0x24c2278c04313c2 0x1e44114c2290846))) (q (q (w 0x254432685270e3a 0x1f143e18a9d0262 0x292a2adc19d0f82 0x190e0eb88af154a) (w 0x14644c184d30ab5 0x19c42be86570a36 0x13c43d083b312c6 0x126c3e18a9d0262)) (q (w 0x1ee4321877b066a 0x149c269822889e3 0x195c28d85191306 0x2544338857d0c9a) (w 0x13c434583bd12c6 0x1f0454e86430ef6 0x1c743dc87910936 0x1f0c3e28131033a)))) (q (q (q (w 0x18d44964229866a 0x258c1d583b3077a 0x8a43de84fb0ca6 0x2562114c7c50262) (w 0x15f428d85190846 0x4c438e879112c6 0x1a2c1de87c30f8a 0x85438f824b043a)) (q (w 0x1eea114c2290432 0x1bda114c2290bb2 0x51c1d086d507e2 0x1314418813f029a) (w 0x2544326832d10da 0xd0c3b1868b077a 0x1f0c098819d049a 0x8a410686430ef6))) (q (q (w 0x275219ac7c50f72 0x67c142820503a6 0xcb429387630446 0x1f0454e89510c9a) (w 0x190c3bd83350936 0x1f0c098819d0f72 0x116a19ac229041a 0x1bdc41880970aee)) (q (w 0x1edc3c88045159e 0x179c19543438e3a 0x1e841ce800f0aee 0x9dc13d805f0686) (w 0x63c0cf802f0ec6 0x9c0e38205040e 0x138c28981ad09a6 0x18d444783bb126e))))) (q (q (q (q (w 0x25442cb857d0be6 0x1ef427d856912c6 0x1c743db8791066a 0x1f0c3e28131033a) (w 0x3e25a8229041a 0x1f0c4368ac510ed 0x1d8c262832c835b 0x6b428e886d1062)) (q (w 0x254432687c5159e 0x63c104866f0636 0x4c44b188390972 0x1eec0ce87c30992) (w 0x6b6114820d001e 0x178414785ab0329 0x1d6c2ab84231262 0x6b43d0894b063e))) (q (q (w 0x69c10281d70ef6 0x268433784b9031e 0x19c42be88390cae 0x1c743db879112c6) (w 0x8343e28131033a 0x3c3dd84c90452 0x19ac1dd41958f86 0x1eec26481950f7a)) (q (w 0x3e3e18131001e 0x656142829f10ed 0xb8448584630da9 0x15443da41ad859a) (w 0x1d22114c45508c6 0x96a007c7bf001e 0x1c4424425b85ee 0x8f455f8a3d13be)))) (q (q (q (w 0x22bc10a8ab08657 0x231c195849f0c86 0x75c26e825b00ae 0xbac3bd87b90e92) (w 0x1bf4102432b801e 0x212c4d482f505be 0xb1a196c23d118e 0x19840d685650452)) (q (w 0xcb40e384e3119e 0xbac3bd819d047a 0xcac3de828b09f6 0x6b600787bf0f86) (w 0x88c20b818f0329 0x2a7412683ff0f76 0x6740d687c10932 0xcac3de828b09f6))) (q (q (w 0x1d2400787bf0f86 0x1f140ee800e832b 0x6b617c89d4833b 0x6b4143807110d9) (w 0x1ee416282c703a2 0xb3400782eb0ef6 0x6560ce87c5032a 0x1dec0ca823b02e1)) (q (w 0x1d240ce800f05d6 0x656072856a801f 0x67627d86291575 0x6b62b284df0879) (w 0x77644788b10c15 0x2aea114c61702f1 0xef4395428b8afa 0xcb604b856a8657))))))) (q (q (q (q (q (q (w 0x16c003834111c5 0x158c1bd801b07e6 0x4340938125091e 0x15fc43a8661021e) (w 0xacc2e485c50b1a 0xbac16980d708c6 0xbac416401b88f2 0x4361de851880b7)) (q (w 0x652087c8291191 0x244196419581c2 0x90e03d8242865b 0x77219ac6b10ded) (w 0x296a0eec45501d2 0x22140ee43438936 0x19120eec2eb01d2 0x124c295437b86ae))) (q (q (w 0x254431884e68777 0xd2c06343f38926 0x1b8c29b86e687ff 0x202c22a87d2882f) (w 0x15c42c580f088f3 0xc04182840681e3 0x63c1048062898b 0x158a26fc20d005e)) (q (w 0xbc24144f188aa 0x147620d86e48a27 0x244c34483b30d2d 0x84417787748aa3) (w 0x106c401421181aa 0x20aa2adc48f077a 0x11544ce458d806e 0x85e10b82068b8b)))) (q (q (q (w 0x1004358808f0d41 0x1824201843a811f 0x1f92201c6750e6e 0x1f9454c45c9918a) (w 0x2594237894a8bb3 0x1a7422a868c8c17 0x19ae54d87088c87 0x1176230845d0bc1)) (q (w 0xc143c985f70f31 0x100e074840288c3 0x1d92345c22309d1 0x280237bc7b50136) (w 0xde431d471d8afe 0x10f231dc55f0ac6 0x254441888b106e6 0x4c029472b88a6))) (q (q (w 0x1d2600180048e77 0xa223a9c0e90eb9 0x162404e4763836e 0xa6c1198aa6813b) (w 0x13a611584e88b13 0x3be2b8858b01dd 0x1b4064458b80ca 0x10f4492843a8f43)) (q (w 0x1ee619184bc8f6b 0x1eb2410c237058d 0x1862414c7ab09f6 0xc307484b8006) (w 0x1f7c3cd883690c7 0x11543e648378e62 0x1d8c06648778ffe 0x112e227844a8ec7))))) (q (q (q (q (w 0x2216073835b087d 0x1e2a462c1410d9d 0x231e3c1878711b2 0x23ee0a081470cf5) (w 0x19f2480c9690e11 0x1d0a47dc8fb140a 0x244e49d815900ae 0x1ada48fc0030e45)) (q (w 0x51c0a28679043e 0x5140a0869e924b 0x1a840a586c4925b 0x1f84431492d925a) (w 0x257e19187f090c7 0x25a6357842d0f61 0x26563e980e90f15 0x19e248fc7c9123d))) (q (q (w 0xed44cec69b085a 0x1d224dec48f12d2 0x53c33d47498d22 0x202a4dfca970d3e) (w 0x1aaa4eac6c3085a 0x118c37249db94da 0x26f422a89d49403 0x1b0c20e87c4940b)) (q (w 0x2806500880a947b 0x123c4b483b31039 0x51c0a786a094af 0x19f40a2867894db) (w 0x20a43d94a8594da 0x1ecc4148564952f 0x4641fe80849533 0x87c17f4a9b822a)))) (q (q (q (w 0xb942ec4ab982c2 0xb9c172891e957f 0x28165028a6a923f 0x2b0614c88a713fd) (w 0x1f5255cc2e71571 0x1a6a562c78d01d2 0x10b4535881d0656 0x27fa05dc0bb13aa)) (q (w 0x6c37249ff8532 0x1e7c39c87e71016 0x24fc48b4acf8f16 0x5b41444ad586de) (w 0xbfa56cc2870476 0x1df256dc2e102c2 0x12745544a7194e2 0x6c37041d583aa))) (q (q (w 0x1e1c3cd87310fbe 0xfe40434aa9900a 0x2a4553840d0192 0x1b940a08ace810f) (w 0x2b7627d89fa959f 0x2b7e34e86950d2e 0x1e5c3eb801b0db9 0x2b863c187f70e52)) (q (w 0x20043fc8ab31441 0x1fbc29b8a1695c7 0x2b963f887f70fe6 0xa12573c4fb12ad) (w 0x1b6c425481f903e 0xd9c4a989989097 0x57c17f43678626 0x20cc487499985c2)))))) (q (q (q (q (q (w 0x1a6c08688029067 0x19ec1de86e0821b 0x2bae48587ce95d3 0x2bb61d583a70aa1) (w 0x1dea20fc41f0f79 0x1b523bdc6ab083a 0x2b02577c69f083a 0x1c9e393829d02fa)) (q (w 0x14c02a834b0031 0xd2e17589da8033 0x2872099c1330bc5 0x59412b4a1d814e) (w 0xb8e17188ba84af 0x23a1f8c15107e1 0xbac159408f84e2 0xad617582b48567))) (q (q (w 0x29ca158c2eb0561 0x120451248bb8fb2 0xe5e23e83968903 0x225a23fc47f1109) (w 0x11cc1954885830e 0x225e0b389b28657 0x141a4d9c1671569 0x12a428445078952)) (q (w 0xae617582b88a13 0x171a00dc1410035 0x11d42ad45c785d6 0x43e242810e88eb) (w 0x772242c2eb133d 0x56443341dd88e6 0x251e0aa89468ab7 0x244a099c0710265)))) (q (q (q (w 0x55444245678ace 0x244e1758920910b 0x2a52440c2ef1101 0x11cc2e2492188fa) (w 0x11f623e87b488e7 0x1fc22e2c3b50735 0x26923dac80315c6 0x23741f283f50626)) (q (w 0x4dc05283a08627 0x187420d886c814b 0x1032052c0a501fe 0x2272123c287048e) (w 0x24f2055c0b10156 0xb7454543e5811a 0xb742ec486d85be 0xb844c7489d85be))) (q (q (w 0x269617282fe933f 0x1aea262c4c50f21 0x1f62512c7bd0842 0x1fb43f287e10a7e) (w 0x1f741118231155e 0x67c1b7453f8462 0x13ec249856c8fdb 0xbac06b87368adb)) (q (w 0xb7c0eb838294e7 0x1c7c21086b6952b 0x19ba55ac2dd05be 0x1afc49e8493080a) (w 0x1086210869f0d42 0x108454e8a170f89 0x189c4168661144a 0xbac33a857f0ce2))))) (q (q (q (w 0x1c0c1f286e08843 0x2b9421087bf0d7a 0x20b433a86610afe 0xb3455a877b05d6) (w 0x21b4539878a87cb 0x1b943608707011a 0x21b21f2c3e50f86 0x24e43814421956a)) (q (w 0x2b7c26488f48d3f 0x1f1620d87c4942f 0x88c40b88830509 0x4448c48178c7e) (w 0x2b7443148838972 0x86410688bb12aa 0x13245374a25842a 0x29ce4318a9f0aae))) (q (q (w 0x28924b6c31b12d9 0x8644b988910516 0x205c4fd4a25842a 0x124c26484fb11c2) (w 0x1e1c3c287830a6e 0x205e175878d0f12 0x12e419f85e70651 0xd1c2c6803304a2)) (w 0x1fc434b87870926 0x189c400879b0ff2 0xce39b882b0ce2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073939),(2,9799073808),(7,1753174),(12,53198934889711963091353740),(13,309515235402071392051897032733),(21,539805937133561809179447034001),(25,181107275898133051472674720659797436665737947707072534),(43,102816552321087),(45,27716730939),(49,11677712446),(67,7932928714642596003993),(71,711652309847171095),(78,118477903405421912725274630),(82,963873136876716191),(85,968375087236645023),(93,12987489691781436801049),(105,123615100178952994481725446),(106,100066162352191),(119,1338782645162543749576811622776838),(120,1825580289944514897476308764278790),(131,8043627195683057156252),(134,1657403835763490864),(135,2914864804417272758289),(141,8412557571359201697937),(152,95),(153,85222285762590),(154,6899802946929194852494),(164,990912328102273181),(171,716156463458951310),(182,1368210),(183,1400978),(184,1466514),(185,1859730),(188,14905419600110310195234),(189,1384594),(190,1417362),(191,1482898),(198,194621209362531),(202,117570471193471488694116358),(203,1324114368224616454),(206,37783101309056862575353898),(208,1040418382992457758),(209,126456052383911),(214,63145347823023719496319548222385512474),(217,96218677321870),(221,101716571013289),(230,19949416044135956002979846),(231,1342130966025822218),(234,73450729890642175456633005),(236,1058466322915647630),(237,1053944579802652841),(238,1032536902406527517464153514015),(245,1053944579131490446),(248,1058470170803519662),(250,129207784317098),(252,10603716638),(254,1040457423172321486),(264,12215107647),(267,788225053955334286),(276,2535548816574497813501294384840738),(279,12215115830),(280,8412557571359201657000),(289,950361788171845811),(290,1089971177462849682),(291,73147945024407458219982998),(292,1089973376620322962),(294,127008761110703),(296,123615100291544634567647238),(297,921139219441970303187357958226),(299,1819518574713471015),(301,102816082641057),(304,133048558034961),(305,1094498968963571893),(306,102816753819818),(310,114852565094406983399596124),(319,56826413437437686773571754),(325,24763940923),(331,164713282643592123120496281013406914592793),(344,1414163272303001642),(345,1414163272303001626),(346,1414163272302936090),(347,819743103312715800),(348,423370803921633306),(352,120406858768467),(363,103916399673407),(369,102816485187731),(373,516155),(374,10551947470165694996494),(389,14499591248083033849922),(392,8634062628074900676755),(393,73148646149317541103878290),(398,297137346941367964621597106216),(402,16617114724944771795730637837180223498),(404,12027664488512367419398),(405,12987070839973459787793),(406,117570471175457090184601610),(410,7896026205551489368087),(412,70730646931632093518160014),(417,8966176092743230144678),(418,8412701699742960402574),(419,34760565381074805980643366),(421,12483493951),(430,12175256455500821782538),(431,12175328513094859710474),(432,12175328519691929477130),(434,106391412666798571898257438),(435,8929282601847367581901),(437,851272699154243614),(439,127008760987814),(445,104576031414278396255363103),(447,8634058125027915120782),(449,129207784276138),(450,111611974123661),(452,8633787863964255625246),(455,12349530258),(459,12322906976431257542726),(464,1753240),(471,13577366650333038239821),(477,13651108587333000773682),(479,1026937277300465809),(486,12470404365078758055954),(487,282280555275775397087943393298),(488,12470512453668838203410),(492,111225787617547597250011184),(498,329432215763829245726471191070497596751904),(499,133055739748507),(504,87421711753363),(505,34760565381074806249078826),(507,133605831123122),(511,7711644334306893152404),(513,232760536037201896823593369631),(523,1089956879851757596),(527,128657222991978),(528,963874236656844952),(546,120960977551507),(549,986403780672307293),(557,15053106169082238533698),(558,15052993575241854238749),(560,8634058061797673951294),(562,2515266406971510306941989988876316),(564,1026942225773822109),(566,14832844956),(567,3023201),(569,563013731203137596),(570,1585317652208025617),(571,19949416066653954139832326),(572,14630715485),(573,2332704912893443004169322554933270),(574,57491443542417847953778846112267059206),(575,12765628834200420605963),(576,12322888959833724805134),(577,10551929453568162258958),(578,777500098112323837167787278395),(579,14430027943),(586,194620672491619),(587,194621209395299),(588,16242262243),(590,15705358563),(591,16242229475),(592,16443482301),(610,1540348726613663766),(613,1657386792527913033),(616,13208413748962376736809),(619,819723859510845494),(620,15638003880),(622,129207784399023),(623,423372453121941519),(628,4243174508307478405146),(629,127008023109779),(630,1425560),(632,1711436585662898236),(634,1099011914909573335),(643,277331515939597768003812868140),(644,307042076882487431396084695084),(645,1040455770481934478),(646,1089997561312190569),(649,10552181672741024563231),(654,10469695516),(671,40213893525849901751875847478066487344),(674,13724918087124272185396),(675,56825896815999337094086801),(676,968370137823633550),(677,16443654324),(678,16443408564),(680,13825605713),(685,118208171548814),(691,100067236323391),(692,28991799358),(693,14351864145614343323654),(694,113945870702673313840029738),(695,14499438098204019736582),(696,14647012050793696149510),(697,14315123789751604543522),(698,14942159955973048975366),(699,15089733908562725388294),(700,15089887040847405711394),(701,3449143),(702,3481969),(703,3514655),(704,3547451),(705,13651153631026661179442),(708,1094492919233421465),(709,1683603422718953213516427619811334),(711,120410617364555),(712,2580767),(713,2810143),(714,2744607),(715,3547447),(716,3547423),(717,14499591230488700059682),(718,14647165183078376472610),(719,14794739135668052885538),(720,3187043),(721,3187015),(722,788217906391629969),(725,3350823),(726,3186987),(729,3350827),(733,16443408569),(734,225331384312137681361747558431),(735,10604445726),(737,3468267139824309649430),(738,12322848423038628798478),(739,423371354281426970),(740,15369650290),(741,1058470171944542317),(743,968375087236792467),(746,1196099),(747,3219787),(748,1089970077414260850),(749,222108463186019),(750,3318099),(751,14942313105852063088706),(752,15052993570294320398402),(753,10604396574),(756,262473514573395310948597170186),(757,15436234854),(760,2535581007247460636867287574519822),(761,3481935),(762,3514703),(763,3948017612972844769342),(765,16241541234),(767,100949254004974105169363023),(768,3514711),(769,3383643),(770,1026942225236975816),(771,37783396492988639789695036),(772,3514715),(773,4169450606598893985824),(774,101166882226237),(775,1196144),(779,14942425704639981224002),(780,10470178844),(781,122407096840658888262115334),(782,1196152),(785,8966176092744169717970),(786,102816686727327),(787,3449191),(788,1914089222441812010),(789,64986551962798151852802192),(790,4929066278123741773621262914387994),(791,121510196510876),(792,3416427),(793,127005338452137),(794,3481963),(795,193138594659002634868287946758),(796,1058448728514674830),(797,517249969260297448407461202620828797698114),(798,15704670314),(800,16443318452),(801,119856431865872),(802,12765561280205473407007),(803,10551929453568162258970),(805,3121523),(806,3416435),(807,1094495670428213395),(809,37783101309054662612598832),(811,3449209),(812,936862535503962271),(813,3383358),(814,133605831188693),(815,8634058129426230091926),(817,4612095889978104741919),(818,4103505916690493054526937070523963172245274690),(821,119857371389982),(822,27506014208585616442236954),(823,13208413754460270772294),(824,28186492990),(825,828746454143238177),(826,28723363902),(827,1040449725315375251),(831,842264950210740366),(832,133605092409491),(837,806196014372839450),(847,708149459173592827609001148433),(850,10201743384),(856,963870386016215063),(859,810742502202212376),(868,13356465095208189386826),(885,9003105606939157643476),(886,8080516174183870578843),(891,8043744286519219970071),(894,70730536080009972552138919),(901,851282596369686674),(902,1094477525197996179),(904,12215009334),(906,12483444794),(907,12507189738243388162054),(909,13825622094),(910,129660651740331165289259022),(911,963869287847886934),(913,14630928474),(915,133603079413906),(917,3468397755758845100058),(919,13577348635934461657136),(921,120960976576539),(923,3468267126628559306774),(925,53198971783200660266270860),(927,98967590600828),(929,12483674206),(931,133603280773274),(932,810742502202146832),(934,936862535235526801),(936,6678442016945235722380),(937,6863008500583537827867),(938,932333094467453073),(941,2535600817311215543840439949131810),(945,6789226070776395014294),(957,117660227665978),(976,6789208051429613420691),(986,13651680614313188261938),(988,13208332681419566997542),(994,14362312825),(1014,1040455771018879144),(1030,133605361377478),(1031,1504246261309063238),(1032,1504264403250921542),(1033,196819561537571),(1034,113813011112078),(1035,4908922549542187445963429970960432),(1036,15436284006),(1037,1035911485300023401),(1038,1245296),(1039,6936818046012461826199),(1040,1094478076094881946),(1041,1094503917638443206),(1042,8486484160886587252763),(1043,23287545918),(1044,1053955570891857998),(1045,3468267126628559273998),(1046,27716730942),(1047,3468402267056396288026),(1048,423388947876921376),(1049,911193387461893028814661664816),(1050,86871082934302),(1051,33853022344527157685223464),(1052,3481959),(1053,113261912137782),(1054,1035946125889749192),(1055,819754100107386934),(1056,103916399476766),(1057,1094495670428688586),(1058,1466519),(1059,1035945575932575886),(1060,1094477526137757846),(1061,810742502202245148),(1062,87971601735822),(1063,1094478076094701715),(1064,101716369547318),(1065,990912325216297107),(1066,1504264403250921486),(1067,8080642281020750913695),(1068,16308986035),(1069,14020088512500382261301),(1070,118211527385238),(1071,103366643630231),(1072,837771247731761298),(1073,98967590600816),(1074,232760535631337505000222089233),(1075,968361891486441614),(1076,104575551798932480008347677),(1077,932341340871843994),(1078,103916399558776),(1079,986403780672577695),(1080,1196156),(1081,279807093823638639888784769041),(1082,3514721),(1083,128657491050589),(1084,2892123),(1085,932325396946477086),(1086,3416379),(1087,3121499),(1088,11437373169657520209951),(1089,487301631484064890391735115939970007236679),(1090,815238954265763984),(1091,6775131975356348764950071230414920),(1092,1040432131183337622),(1093,12214526006),(1094,14362787894),(1095,3416445),(1096,12081045628),(1097,932341891634380959),(1098,14315123807345938333762),(1099,30225285546889652440727562),(1100,16309330098),(1101,120410952876179),(1102,1089975026223218802),(1103,102815008776282),(1104,1062978718233223343),(1105,932341340804694166),(1106,102816283861146),(1107,1026919683100868776),(1108,986406526632845459),(1109,3383631),(1110,2892111),(1111,1058472918575866025),(1112,3416411),(1113,1094503917571162290),(1114,7822270766548872503442),(1115,13208413754460270542886),(1116,1425554),(1117,1035926882221416550),(1118,8966135548799832473746),(1119,8633787858466026315806),(1120,6863008549519725232191),(1121,14020088509751536091181),(1122,837755296490463263),(1123,13872987473606244515896),(1124,86441110967250403264249873),(1125,842274297670213779),(1126,1753262),(1127,3383659),(1128,101717040799896),(1129,118209782210706),(1130,3449203),(1131,129207985979598),(1132,13872496542763753201720),(1133,968361341596418201),(1134,1053962723422486682),(1135,133605831114962),(1137,2028448957264014187361744988487686),(1138,6862832853051513225232),(1139,86869271273502),(1140,986404327542382734),(1141,3121467),(1142,1711436585663037469),(1143,1094498968963571890),(1144,96216797241383),(1145,1058448728581857422),(1146,1657386792259026961),(1147,986406529451647123),(1148,7933045807683017572498),(1149,86871888756769),(1150,990912328639144083),(1151,73450582456316567458594962),(1152,86871888592929),(1153,896335087443214807461178212459),(1154,788222854663643278),(1155,927808051544481870),(1156,113811198828690),(1157,14020088508102268911676),(1158,1094495120404332698),(1159,13577366650333239574576),(1160,120410617782426),(1161,11437499272096421175318),(1162,1914089222441615402),(1163,127008023134415),(1164,247614002861602096447494873094),(1165,100949106390483070995275783),(1166,102815948423322),(1167,981888633891168346),(1168,12765628834750780792858),(1169,133605361377430),(1170,6641625096038660710431),(1171,1094498968963555482),(1172,1058466322915647686),(1173,102816485294234),(1174,86871888822305),(1175,6937128844260749150472459382349894),(1176,2535581007851665260734022372622370),(1177,562999986703908926),(1178,2028466290842674116885172300431366),(1179,13356005721448725102666),(1180,86441553675596823252877329),(1181,100067236364351),(1182,86441664356061815668711446),(1183,14161338519),(1184,1558314196654440474),(1185,262466865186225991416331493382),(1186,8670987648019868377263),(1187,120407194837134),(1188,133604757151925),(1189,1657386792527921231),(1190,12322934004626561294410),(1191,28413114347620815381717014),(1192,27918057534),(1193,129207784677578),(1194,1053941280395296874),(1195,4612208495364099768382),(1196,2535600816102142132265419658395682),(1197,1855551773738893372),(1198,100953238713391796691009615),(1199,1035889492785487943),(1200,36573474310481806752948246),(1201,28454928446),(1202,1585329197416046624),(1203,4169450606598021529670),(1204,13825671246),(1205,1058470171944542412),(1206,14428987415),(1207,990912328102273183),(1208,1630361895557636173),(1209,837768498281513018),(1210,37783101309060161110409278),(1211,13577366650333239771215),(1212,14429634643),(1213,127558852821031),(1214,118211594150041),(1215,12322848430735546228806),(1216,67963555842068352477073370509482319890),(1217,113652604392412726822567977),(1218,16443408573),(1219,14429085767),(1220,1666456664482406450),(1221,990912328102043805),(1222,7708053499434445309184694555074570),(1223,986391685037899933),(1224,73450951463264434129682638),(1225,8929066404872709161106),(1226,981886981401468955),(1227,127006881423459),(1228,842274297200484505),(1229,1053968764226060393),(1230,10201726992),(1231,120409073991837),(1232,1657393389933232205),(1233,14429085719),(1234,828761849050955933),(1235,1094477526137757862),(1236,133605830852786),(1237,125908511481958),(1238,827008931872196562202688880719),(1239,990912328638898323),(1240,8929070911221921120426),(1241,30225396254380090508771338),(1242,1058449279075868826),(1243,8966135553747701907510),(1244,1324114368224616471),(1245,128658095792295),(1246,106393072869272050215911456),(1247,85772108693537),(1248,8929282601847367581903),(1249,1044962122311327951),(1250,932333094467485841),(1251,1026919682631098536),(1252,1094473677444317352),(1253,13208386729564038815782),(1254,12349530278),(1255,14020088512500852293692),(1256,1878064824006098994),(1257,8670996655768945770638),(1258,1245308),(1259,63140865398124028221031242143631999042),(1260,133605092679827),(1261,12483493946),(1262,100066229674038),(1263,1058448728716075162),(1264,96218408689806),(1265,100065961238582),(1266,1035927981598785678),(1267,1044962122311000233),(1268,12214255646),(1269,1094478076094881962),(1270,96768767614991),(1271,100067437584438),(1272,1094478076094660755),(1273,851280396406726710),(1274,8117414157133615882380),(1275,14020088512500382638172),(1276,1040428282691272873),(1277,13577348635934797389872),(1278,103366643761299),(1279,1094476426558980268),(1280,10469965917),(1281,8523422699330979070151),(1282,106393515834328600525127712),(1283,127005942538415),(1284,824246703410618515),(1285,11437499272096421175334),(1286,11745247374),(1287,118207903088787),(1288,134156727279763),(1289,981902926938300506),(1290,1630427866859126826),(1291,111229809129357254522101808),(1292,968376734960574611),(1293,837749802757709875),(1294,118208171532312),(1295,1040455773166624934),(1296,13651113095330943262770),(1297,8523422700980582056135),(1298,579425458483185350501739733086),(1299,127008023109782),(1300,1058470169796755610),(1301,13872514559911175979064),(1302,7600896314770914394139),(1303,837756402579406875),(1304,8412526041763293757582),(1305,1089968428347703312),(1306,986391134678106271),(1307,102266796392511),(1308,981886985562701887),(1309,986376289995923603),(1310,14362542204),(1311,8412526042313250930856),(1312,102266796490815),(1313,1026919682966675598),(1314,12416393279),(1315,103366643630226),(1316,117660227412026),(1317,846779546095444138),(1318,846779546095444141),(1319,465521978694990563564387024926),(1320,1058470170803527855),(1321,810742502202261534),(1322,133605830893746),(1323,12987435652983955357728),(1324,905307647808536721),(1325,1040455773099507878),(1326,1094503917638443174),(1327,3948013103325701980174),(1328,32342123337931752686624782),(1329,10469744731),(1330,6936818038314403881103),(1331,118209916428351),(1332,10470227996),(1333,14630977626),(1334,86871619411985),(1335,1035926881885814886),(1336,981886983817895994),(1337,931004058041005668197806841912),(1338,102264782921786),(1339,968361891486474387),(1340,14631010397),(1341,1896078671618916402),(1342,927840490828922958),(1343,1089984367642452046),(1344,1089950282781990928),(1345,8486321992267675230262),(1346,86871620321313),(1347,10201260056),(1348,8043492043707663343646),(1349,98967590600824),(1350,68915671597550781978534031),(1351,8486484121854260568154),(1352,6715425585332479049791),(1353,85771706040353),(1354,1058470169931112623),(1355,128656685768782),(1356,14020579451587936239676),(1357,465519862336850895076083253388),(1359,1089970077414260853),(1360,13355924648408021327914),(1361,1058449279075877039),(1362,8412566580757278351528),(1363,968375087236792473),(1364,6862891418537829859359),(1365,13651113095330339184727),(1366,8375655076012326510764),(1367,16242221173),(1368,124806650757288),(1369,133049028092016),(1371,819742004069523484),(1372,101166680875153),(1373,28454928443),(1374,14430126259),(1375,8929075406574271570034),(1377,94911671576630870917136428),(1378,981886981669904411),(1379,118208976855191),(1380,927841589534507071),(1381,118211594313875),(1382,14429872275),(1383,837755300651352095),(1384,846779545021571229),(1385,109415461452999943349174379),(1386,8523413693780991475863),(1387,123617129618052973334986786),(1388,102816686727318),(1389,842274297200484497),(1391,111229809129357253850562576),(1392,69520097519254217817325599),(1395,37783212016547850399481918),(1396,85771571306524),(1397,114855996206814692429742140),(1398,108861315989585),(1399,117658214400028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457765,get4 s2457765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22405889390e11 0x1a7414387d50d86 0x87411982630b12 0x16363c6849d144a) (w 0x1af404480b10d3d 0x162434b82870f9e 0x289410e823304c6 0x2ea058c787093a)) (q (w 0x2a2c324826310ea 0x83410a8219121e 0x200c34d83bd1016 0x289c0dc8ad48bcf) (w 0xaca0dcc9c3143e 0xa12324c2d301ae 0x71c158469f8332 0x106c54542b1859a))) (q (q (w 0x106c3df48e18e3e 0x29243c549399006 0x259443c89209493 0x7aa43cc0df08ae) (w 0x232c1c74a9d831e 0x22e411d85ce956b 0xe3a560c2fb119a 0x18aa56acad9015e)) (q (w 0x2a9c4cc87630236 0x1a9c054829f010e 0x2b043ac874f085a 0x88417f4087919a) (w 0x46e18d866e8153 0xe3a043c0870e85 0x1c442f475985f6 0xa1c466c0b50ec7)))) (q (q (q (w 0x18943ac823b1196 0x294312c2f705f6 0x8c429f87e8814b 0xf9411d869e8463) (w 0xbfa05ac8cd016a 0xf9654a81d703ea 0x29455a88fb0169 0x21c24f862507ca)) (q (w 0x27340cc8420814b 0x232c20d861c816b 0x29410e82ff016a 0x2b6400780870c4a) (w 0xa140fd82c4814b 0x83410a82190462 0xf9405282e105fe 0x2960438625093e))) (q (q (w 0x29bc39f856d14e5 0x1764545886312aa 0x2a8c13f81c703a2 0xa6417c829d05e2) (w 0x21c05280b5851a 0xb7416f89c8814b 0x21244d38199103e 0x7544ff4231847a)) (q (w 0x75611e823105e2 0x21c0ea8ad50149 0x2d60ea80b4814b 0x2920eac8450511) (w 0x9fa052c087016a 0xbe41788aad03a2 0x21c052824d140e 0xbac40b878a814b))))) (q (q (q (q (w 0x1ff427d810c816b 0x29b433c42319016 0x1cc1c7423d828a 0x1ed420d8230849b) (w 0x25444b1864d0afa 0xa240fd8383016a 0x21c10e8215041a 0x88c126849f014a)) (q (w 0x8c4401424d801e 0x258c2be841b0463 0xa140fd8383016a 0x854106800f049a) (w 0x127c0528087043a 0x1fdc41987ee849b 0x1ed413fc231142e 0x25444b1864d0afa))) (q (q (w 0x7ec0ea4289816a 0x834111828903ea 0x9fc01941d5893e 0xa244b181690afa) (w 0x63c0fd8383016a 0xa1404485bf047a 0x2ac0ea8287154e 0x29424f824d0802)) (q (w 0x87410a82fd041a 0x28945454033810e 0x8c205ac219042a 0x3c20d878b0516) (w 0x21c10e820d014a 0x243c50b87ee83ab 0x15fc2be80b10b1a 0x874106867512c6)))) (q (q (q (w 0x1b0453685e68163 0xbac05887fd0d36 0x10240ff8aed13b6 0x16241438533050a) (w 0x75405580b50466 0x87417e80a5093a 0x23d2055c033010e 0x132455d86910afa)) (q (w 0x22ec5458863114e 0x854106823312e6 0x3a058c219043a 0x133449840b58836) (w 0x105420c810d0a36 0x1a6c1de8abb0afa 0x202c40187f50f16 0x92c05a87390f3e))) (q (q (w 0xa140fd83831562 0x834052800f0162 0x21c10c821d042a 0xa12055c0ab0066) (w 0x2c4086c5cf02da 0x29404380330156 0x2ae1758a488067 0x11d41d0815f1401)) (q (w 0x19d443a841b0d36 0x2c600780ab027e 0xbfc0588acd071d 0x10420eac0a50066) (w 0x189c25d81fb8636 0x63c140834b0ce2 0x2aa426483a1139a 0x58c2df8acf15c2)))))) (q (q (q (q (q (w 0x88c0ea816102b6 0x29401982ff027e 0xbfc08680b083ab 0x2c60ea80a50066) (w 0x2c40b1810d0741 0xce01982ff03aa 0x173a058c23f02e1 0xa1a086c38f047e)) (q (w 0x1b041c780a10f42 0xcc17b841b083a 0x97c12340a1801e 0x2841c780af0b9e) (w 0x28408680a50066 0xcc50380868067 0xcc14f83a08067 0x43617587148143))) (q (q (w 0x195435f84c91455 0x10b440c89d5103a 0x5bc1c141d5905a 0x2941a581d48463) (w 0x756019829f051a 0x27640ea87270065 0x226a050c0a103aa 0x53c05d817d015e)) (q (w 0xa7414c8a8b0d36 0x1844019829f0d82 0x2943c582eb105a 0x81c0f780188177) (w 0x51433187d28033 0x25a42df83dd0766 0x64021803f081a 0xe8405d861d015e)))) (q (q (q (w 0x2a2c17d82f9010e 0xa7c360829d0532 0x1e2c17588030066 0x66050880b014a) (w 0xe82050c3b30901 0x74c24c829f13b2 0xbe40cf8205155a 0xa7404380190fda)) (q (w 0x74c24c87270066 0xbe40cf8205155a 0xa7404380190fda 0x1e6449840198066) (w 0x95449840338e5a 0x2be01f8156814b 0x186205dc3b3072d 0x3120abc0ff01ea))) (q (q (w 0x3a0cfc07f02ba 0x7be20d81d5881a 0xf3a0aec15d0229 0x3fc30e423380c2) (w 0x5a40b5852a847b 0x91e0fa8206847f 0x14ca126c3c70775 0x2a8212fc07700f2)) (q (w 0x1974235427f8926 0x121c0b98a1e8503 0x23f2142c33309d6 0xf0c2c1428787ba) (w 0x23e04783348513 0x197446f860512a5 0xce27d80328517 0x1a0214cc0a7015d))))) (q (q (q (q (w 0x5f4118429d815a 0x5b40bd836e8463 0x8c217cc173053f 0x288c406423182e6) (w 0xcd627d84e485f7 0x1f52042c06f0109 0xe3e3ff87b31242 0x10ea1ddcaeb0f99)) (q (w 0x1a721f2c13101d2 0xab44854421806e 0x182433084e51242 0x2aec33a882d0c6a) (w 0x11d609884fb05d6 0xdee3e7837b0e05 0x4c4175868b0c59 0x18c450a88bc890f))) (q (q (w 0x11aa25dc9510786 0x24ca186c30d061e 0x4c415482eb0976 0x126c1c58280861f) (w 0x73c15c42819322 0xf3c2f080670b66 0x108c1e783e48977 0x1cac45880910682)) (q (w 0xbac4a8894f0cc6 0x11d2275c13101d2 0x37c243447586ae 0xa7438d448785a6) (w 0xbfc56688608a7f 0x4fc0a38689043a 0xaa4200876109d6 0x14c43a180b10f4a)))) (q (q (q (w 0x14fc37a83e50786 0x2a644ab82cd0a6a 0xaa428f88290f62 0xbac4a8888f1162) (w 0x2244b040b18262 0x25f420682af0d7a 0x200c3b783c3061e 0xd5c23a85f71242)) (q (w 0xa7417589511162 0x29c4ae430f8262 0xecc21686bb0ab6 0x6418787f90ffa) (w 0x4c417586750bea 0xdee23a837a861f 0xd641a882d10975 0x19141f281dd0846))) (q (q (w 0x1ff4380842901d2 0x1184187837b0fb6 0x25442c088b10162 0xbac28f84010ad2) (w 0x25d2058c44f0262 0x4c41d98ae70a9e 0x1f3c3e987cd061f 0xbac22780b10f46)) (q (w 0xd46214875a8163 0x64c45b43598e52 0x1324409835086f7 0xf0c21c830306b2) (w 0x9ea1a8c131107a 0x20644ee82910322 0x165c2b2856306a2 0x254444788b10ad2))))))) (q (q (q (q (q (q (w 0x22417586710c4e 0x2a6a0c8c131014e 0x183c0c882cd02fe 0x640aa8137014e) (w 0x20f41e1843b01a2 0x4c417589511162 0x24d4193837a8323 0x1ba437784290846)) (q (w 0x1c0c37d86ff0dea 0x11ac075838d0322 0xfd41f2843b0872 0x6441e83c307be) (w 0x22c4186846d089e 0xa04338862712a2 0x64609882eb0162 0x109421583271269))) (q (q (w 0x29c01786c1073a 0x34407589ad0272 0xf9421d84390e0e 0x1f9c39c883d0786) (w 0x4fc09887f50f62 0x1ec440183b312ca 0x22c42fa88750322 0xbac22789510cea)) (q (w 0x4c40588281061a 0x158c12a85568323 0x12e40d3875b1262 0x108c44a85a1092e) (w 0xecc4a584290a36 0x18fc32a8627075e 0x25444168671111e 0x136c175851f089e)))) (q (q (q (w 0x1e8c39087c70f26 0x2c414087cb0992 0x4c40c887d30f9e 0x25dc18d89968163) (w 0x233c2be839709c2 0xecc33086671156 0x6461ab890b09f6 0x69e485887f1241)) (q (w 0x1c0a0eec87d03b9 0xa7443843518712 0x1c244138644853b 0xa043ff8357053a) (w 0x1ecc3ea82eb089e 0x21c214ec1310162 0xa74186883d07be 0x282446940b18162))) (q (q (w 0x1bd41d98702853b 0xdee1da886486b3 0x162a1c4cacb11f1 0x10e4490801d006a) (w 0x184445586030736 0x4c41ab83b5091e 0xdee098837a806b 0x2b421c6c423079d)) (q (w 0x25da215c2e102aa 0x233c31f866113ee 0x3e40b9446189f6 0x1eac41484e288eb) (w 0x5bc16244bb8f66 0x13ae3a3885901f2 0x1c5229fc13100c5 0x124432e88df07be))))) (q (q (q (q (w 0x1e2c1ab8461126e 0x1de43c2878d0f0e 0xb842754461889e 0x18a230c4610adb) (w 0x1182031c42b1276 0x1df2230c46d0162 0x11b405884610ada 0xdee0a3837a88c3)) (q (w 0x10b435583f10461 0x14142db82128adb 0x145428d84d10616 0x189c2118429075e) (w 0x20b433881470c7e 0x15b437880d50cc6 0x1e343bb877f0eba 0x4c43c384c90766))) (q (q (w 0xa2c3c184910032 0x1184236830d0502 0x2c43c587790f02 0xe0445040d58262) (w 0xfd441e428b8716 0xa04145846b0717 0xebe06a8461061a 0xebc06a806308d9)) (q (w 0x4c41d780870262 0x11ac145874a80c7 0x118418682810716 0x18e03180b10efa) (w 0x20da043c0bf0229 0x4c441740b18846 0xa06544870081ab 0x273a145ca7f0f61)))) (q (q (q (w 0x4921c5c2b311d6 0x4c409441258262 0x49e09881268253 0x10f2095c1310255) (w 0x4c421d43af8262 0x10e609884388877 0x101a21ec131091d 0x4c421f44078262)) (q (w 0xe6e098839a887f 0xe621cec1310739 0x4c41cf43998262 0x1186098882a873f) (w 0x170a235c1311279 0x4c42b4446d8262 0x15a60988670891f 0x19d22b6c13112a1))) (q (q (w 0x4c44b145898262 0x163609888868b17 0xae22d9c1311301 0x4c439b42b98262) (w 0x173e098891a8b87 0x24ba2f3c13112fd 0x4c402d46058262 0x1896098886880b7)) (q (w 0xd1a316c13112e9 0x4c441843478262 0xd9609883648ccf 0x181a338c13112ad) (w 0x4c455d46078262 0x676098819c8ceb 0x194a0d6c1310359 0x4c41f946538262)))))) (q (q (q (q (q (w 0x100e098840287e7 0x1caa26fc13109bd 0x4c42e346798262 0x1a2609889bc8b8f) (w 0x13a2345c13114ad 0x4c457344e98262 0x171609885c48d23 0x131234fc1311409)) (q (w 0x4c400c44c58262 0x4c6098894e8033 0x162238ec71d0b11 0x23c37747278c12) (w 0x164c203408f8d62 0x1ac601b81288b27 0xe72395c1d7020d 0x2bc29f473792da))) (q (q (w 0xeb4229843c8e87 0x1d2e06b81268e8f 0xe6c22d80250aed 0x3cc2fd4759887a) (w 0x17ea3f6c1370f43 0x8743ab4817813e 0x4e401f87569033 0x53c34c85fb00e2)) (q (w 0x207e09f88170d7e 0x14c55c82210bb1 0x14e05e80bf0106 0x2f615282a30bb1) (w 0x33a413c0710bf5 0xb9408985d90026 0x206401480bd05fe 0x88439d48198dc6)))) (q (q (q (w 0x45417382e50bb2 0x14e371881900a6 0x1cee06780690bf5 0x4ac40cc57f0b11) (w 0x1764009873a9053 0x1cee05e82ff05ca 0x8842ec80830ea1 0x2ae2027c73b009e)) (q (w 0x13c01482e7010e 0x1a64371882700a6 0x5140a381410d7e 0x13e09f881f0e0a) (w 0x2174029c41b0f81 0x201c02c83870632 0x46408a83fd0186 0x87c01482e71572))) (q (q (w 0x4c06640598fca 0x16405e80830bb2 0x4540098abe810f 0x16405e8087018a) (w 0x2a605485d8810f 0x33605e80830226 0x4c02889a50bb1 0x2f404380cd018a)) (q (w 0x50434c86e300b2 0x4fc09b8705028e 0x2f40644059809e 0x44404180a8810f) (w 0x17ea043c0bd010e 0x103402940a980fe 0x201c054811d07ce 0x1b8c043802905ce))))) (q (q (q (q (w 0x4fc0a381410d32 0x1d5a043c059009e 0x1b8c0a68699015e 0x16404387050f42) (w 0x1fb43714059809e 0x1afc0a2814b0e0a 0x13e09f804f00b2 0x15b202cc0d10255)) (q (w 0x75c0d94087911e 0x2f60ac81368153 0x2372066c37f0751 0x2792088c10500ea) (w 0x6bc4d9411383ae 0x22b42e2411985aa 0x3521bfc3b5087a 0xf1c21f43a9878e))) (q (q (w 0x17ee022853e8b8b 0x2322132c2651361 0x22e22cac39b0b2a 0x1164243473b941a) (w 0x85e0e98216890f 0x15b23a8c09b0b85 0x5ac27347a193a2 0xe5420347e582ce)) (q (w 0x113240fc43f0256 0x24542c5482786d2 0xdee1ab837a9057 0x292a416c2e10591) (w 0x20be0e882df042a 0x256a418c6350b15 0x812419c4fb0cb6 0xd8c50148498346)))) (q (q (q (w 0xd8e1df83a5074e 0x10f2122c07b0489 0x17d42c4485d877a 0x20ae1ab882a90cb) (w 0x49c094809701a5 0x110c03c83e290d3 0x115433343e387ea 0xf1c1ab843e87eb)) (q (w 0x1d943b0876d0887 0x1c04221870490ff 0x238a221c6f50df2 0x191403083e90042) (w 0x1c30486790c4a 0x170c2c4857f024e 0x35e333834101ae 0x17821a0c37306b9))) (q (q (w 0x16521aec4150832 0x21942ff4373806e 0x17fe23186668b2b 0xdca312c5370ce1) (w 0x1fe43d6855106ae 0x18042c443738d2e 0x20c641884e6910f 0x22863e780e90f0d)) (q (w 0xb5a456c9df0a7d 0x22e616382d78032 0xae245dc5370a4d 0x164432448c98456) (w 0xc1c27087988b23 0xfa41e846498606 0xbbc0fc4799880e 0x23362d881ce9197)))))))) (q (q (q (q (q (q (q (w 0x45240ac3691029 0x164c24148d381f2 0x18bc22645938136 0xecc329462f8892) (w 0x1c0c4bb870891c7 0x13ca475c7010dea 0x206417648f583ae 0x100e22a840285db)) (q (w 0x24da40cc3b70739 0x232c4144915869e 0x284c4514829823e 0x1074007491b913e) (w 0x15c0ac86b31236 0x246e13882eb0efa 0x21bc497c1010e29 0x18ba437c2eb089a))) (q (q (w 0x4344b78103070e 0x251c32c886f11d2 0x1c4506486f808a 0x24ee022886b0276) (w 0xf0c355841d03a9 0x10f430886030876 0x34409682eb0756 0x5544378a711236)) (q (w 0x24ec0ac813f0cb2 0x152445141d585d6 0x107400781d50877 0xbac49d81590d56) (w 0xe820eac1f9008a 0x5640228a0d015a 0x7e42a4c27100ae 0x4f407f8a0c8cb3)))) (q (q (q (w 0x7e4022865910df 0x75c12d41d583aa 0x1142a4886e84b7 0x21ac038813a8a93) (w 0x19b43be4659808a 0x19b617580d10202 0x1dea437c3bd0f0d 0x21bc33688a3015a)) (q (w 0x5540ac86850d9e 0x43432c813f02b6 0xbac0ea834f0a92 0x19fc31c41d583f2) (w 0x25a2096c12f025a 0x7541388ac902b2 0x159c27641d583f2 0x7560ea827109db))) (q (q (w 0x640ea822f03f1 0x7e600c821083ab 0x11aa0eac1d5023e 0x75429f446b8b22) (w 0x159e3b1813c8a93 0x58c11082a505fd 0x18e6175874a8b23 0x752336ca6103a9)) (q (w 0x17c40ea474b90e6 0x4c617581308be3 0x35a177c2ef10d1 0x75c51440d785d6) (w 0x64622a81908ec7 0x1ff201ac37b0069 0x1284298437b8836 0x21be16888c290d3))))) (q (q (q (q (w 0x21ce21f85231541 0x2bba210c4210e11 0x5a461ca3d0bfe 0x58e06580c902c6) (w 0x6fe4f381bf13f1 0x1bd43d180e90ef1 0x74e0e988489237 0x21261ef82410a65)) (q (w 0x24f6108866b0ccd 0x155a4a7c1210735 0x206e2b486571036 0x254637f88d90e0d) (w 0x162206bc45701ad 0x290222bc68b10ea 0x28c0cf49578032 0x1e8c22a87b2833f))) (q (q (w 0x145c1d98a9692b7 0xa5414b45178a36 0x13c214ac427085e 0x2962118429014a) (w 0x1e1a14bc95f0f59 0x5cc29944278766 0x1034223884500e2 0x21042c8442f87b6)) (q (w 0x24b24afc5bf12bb 0xb8c153496185c2 0x4fc2f1801905fe 0xb8e10e896112be) (w 0x24b24afc597091d 0xa8c52742e385c6 0xb7c529496185fe 0x8744ae896105ba)))) (q (q (q (w 0x21e043890a92bb 0xb8e09f895d05c5 0x922469c07f11a5 0x23d429f495d80e6) (w 0x258e393892092c3 0x1d924b4c3570735 0xe442a447538ea6 0x220e44184b68a93)) (q (w 0x2c06e80db08ed 0xe5c49084e5121e 0x22ac30188cf0afa 0x13ec4b286110c2a) (w 0xe4434386970aa2 0x25a206ec35708c6 0x21e430880dd1156 0xe4434b855112ca))) (q (q (w 0x11de09f80dd88c6 0x1a5a06ec10b01b9 0x248422c80dd1216 0x16242b68609111e) (w 0x6423b805708b2 0x37c0d3869681bb 0x116406e868505a6 0x42e1e1843881bb)) (q (w 0x69e0d881a90971 0xfda0d8c3d30819 0x1e0a23bc3d3157a 0x1db2343c7850926) (w 0x221c20348799506 0x25b642c89de910f 0x257e0c7895f04f9 0x27aa410c2dd1041)))))) (q (q (q (q (q (w 0xf9416c496f85ba 0x167c2f085d1078a 0x954281829115ae 0x181c312855703d2) (w 0x182432d86550a6e 0x11a44d742558b12 0x2aac3db43c587ae 0x12ac25287c70fc6)) (q (w 0xf96473895087af 0x1eec281c41b0fe9 0x1d403888268b3f 0x1ede02185488ba3) (w 0x1b4a3ddc94f075d 0x112453c494f874e 0x28443404951889e 0xf8449388de92eb))) (q (q (w 0x147436a497f84be 0x14724c0c3df0a3b 0x8e4296854d08ee 0xdba28ec9810a66) (w 0x253a296c4c30386 0x18624a7c3ab0766 0x71426c451d8a3a 0x111453c41c5869a)) (q (w 0x2b4c574434d889e 0x27dc31644458756 0x1b941a686cb088a 0x18d432d866109f6) (w 0x24dc1a786190b16 0x1116248858b0c6a 0x13bc1a688fb0ccd 0x81430c80450086)))) (q (q (q (w 0x18fc28d820d0412 0x10c4a7434d8cb6 0x63c365834d15d2 0x189c33784b90636) (w 0x1b9426484910ad2 0x111436f849b0dba 0x23621a6c51d0da6 0x17843ad850515ae)) (q (w 0x10a44d0851509a2 0x108c31f86550c4e 0x1b74264865b0ad2 0x1b4436386d90936) (w 0x1b3428e84910dca 0x11161a683b30032 0xd3c421841b0da9 0x18d42278a79126e))) (q (q (w 0x111436f858b061e 0x147424886e5069a 0x56455b434d8dce 0xbac367801900ae) (w 0x2adc4278618888b 0xbac367801905ae 0x186216bc6e1069a 0x143c338434d8146)) (q (w 0x29e4362866304aa 0x2f436686e7082e 0x1b5c3708019088a 0x1b6430c83dd00f2) (w 0x1b8c37286d10d8e 0xd340f7834d05ae 0x106c5348429001e 0xf0c3d042558dca))))) (q (q (q (q (w 0x93c4c1893089b3 0x18943d0863f0caa 0x10341e1865b0c0e 0x1234245800f069a) (w 0x1b8420d84230852 0x1b1c53486e7082e 0x1b9416b86e30da2 0x1114534424f84aa)) (q (w 0x18b4381424f849e 0x2b430e42558e12 0xd36385886885af 0x34420bc0a70179) (w 0xb941738002888b 0x36c212893489df 0xed42e7831f08fa 0x13b600c84ec81b7))) (q (q (w 0x2a92287c4010155 0x4b4164451d85e6 0x75c45788d70a3a 0x7e4218850f00ae) (w 0x13b400c81d50722 0x56420e86b8825b 0xbac096878300ae 0x15a096c01903f2)) (q (w 0x96e276801904b6 0x28da287c15914e9 0xd2c05380bd141e 0x3c12d81f90032) (w 0x283c09e412d825a 0x2f212dc1f9015a 0x36c23e86ab01a2 0x180c2e7839d063e)))) (q (q (q (w 0xdfc21e86111156 0x1c4c22a81f9029a 0x7541da82eb0efe 0xc7e0aa8a7681b7) (w 0x1a043c480db0d9e 0x96c017803f0d0a 0x7e4175810d015a 0x2ae055812d09da)) (q (w 0x36e01f815b1099 0x290c123896f093d 0x25b2086c1d711e6 0x4344a2849f025e) (w 0x12d4055805711ae 0xe440fc8431025a 0x2ae276801903aa 0x10b418d8a1d0821))) (q (q (w 0xd5c0fc89671492 0x1e1427d878b03aa 0x131c096c2eb0156 0xb3428782fe825f) (w 0x4b426487830322 0x1e143c581d503f2 0x68a096c2eb0156 0x86400c820b0982)) (q (w 0x203c49b831b0922 0x71c31f88ab119e 0x17c43a5890f005e 0x83410e8685076e) (w 0x13b427d812f025a 0xbac055878506ae 0x4b6175878703aa 0xbac0fc8a670ef5))))))) (q (q (q (q (q (q (w 0x1ff2096c12d148a 0x464077412f885a 0x1594005801f00ca 0x1f9432484e50a32) (w 0xe5c4b489210872 0x180c467857d111e 0x184430a86131156 0x29e4055811f05d6)) (q (w 0x56c2a8843102aa 0x6409680570722 0x7541ab84a703f2 0x4bc4b280ef89f6) (w 0x29e409f80ab03aa 0x64096805702aa 0x182a08cc43103f2 0x55453c813f09f6))) (q (q (w 0x4b402b81d50862 0x4bc0c8c1f90032 0x64208cc1190156 0x2ac35d843d01de) (w 0x55453c8159027e 0xe440ad85510862 0x64096805703aa 0x1a52077c11903f2)) (q (w 0x56c05581d501ba 0x7e400c812d00ae 0xe5c4c3843881bb 0x1074007812f06ae) (w 0x184430188ab03aa 0x6402b813f087a 0x29e40ea80dd076a 0x10c400c805702aa)))) (q (q (q (w 0x3760fc80ab025a 0x1b4433d80350dbd 0x75417580dd0d8e 0x29e40ad813f0156) (w 0x64096805702aa 0x56435e843103f2 0x7e400c812d00ae 0x26342ce403581de)) (q (w 0x138c2708167004e 0x16e42d085ad031a 0x129c26482130b6a 0x18d444781e5035e) (w 0x162c2b686530c5a 0x27f40b9402789f6 0x127c0eb88af113a 0x22e43c440ab89ba))) (q (q (w 0x215c18940dd85d6 0x2ac46e807b1326 0x3bc3e880190eae 0xe4406e880903f2) (w 0x376175878903aa 0x40c3e880351011 0x37400c87711196 0x37640082eb0f12)) (q (w 0x236a077c0fd1149 0x18421f411981ee 0x162430480e30b86 0x54440b87ec831b) (w 0x6461d985fe82a3 0x91e1e48093103d 0x96e3ab82611465 0x1ebc38280371031))))) (q (q (q (q (w 0xc6c4e18151004e 0x13043e086bf1066 0x143420d842d0a9e 0x18b437184c7100e) (w 0x12643fd88090bfe 0x13c06e858b0be6 0x5e41678788804f 0x158416681e51546)) (q (w 0x1f8c39a81af0a22 0x256440341518eae 0x1dc43c48ac3044a 0x157428280190156) (w 0x1d5c3ce87350a32 0x15b443e865b0c7e 0xd2e40484db01ba 0xd2c0a8854f100d))) (q (q (w 0x9c1f6865b0cc2 0x199c3ce86170b62 0x20243f1804f01ba 0x1e241128ac282a3) (w 0x1d5c00c80ab0ee2 0x3742b6887d09b6 0x15e44c188068157 0x15740f385590156)) (q (w 0x16c40a885150a36 0x1e7439a861708b6 0x18fc2b486570fc6 0x13c06e86670cb6) (w 0x201a013c809004e 0x9e40080270852 0x146c28c824b12b1 0x85410c88010bb2)))) (q (q (q (w 0x8343ab879d0e6a 0x199c1f6865b0c7e 0x202402780dd004e 0xecc4004027900e) (w 0x14a027c0270f5e 0x200445b87f30666 0x8241d3818f0636 0x15a431387570086)) (q (w 0x201c12d83ab01ba 0x1a62027c04f004e 0x9e013804f04c2 0x1e62027c04514b5) (w 0xd435940538bfa 0xf6c24240ab8d86 0x546169860681bb 0xe5a0f3c5371065))) (q (q (w 0x1cdc358422590ca 0x114c44a425b806e 0x287409d426188a2 0x9a1a5c6a7007e) (w 0x1ccc3d0437f91de 0xbfa1cbc22b1192 0x6409f8925054e 0xbfc10e86a6874f)) (q (w 0x23e221cc2690793 0x11f62a583db0c9e 0x4fc1a580190872 0x10e4172847c8873) (w 0x10e609f834b0032 0x119c25085bb0791 0x2ca1e4c13f0872 0xf6c206853100e6)))))) (q (q (q (q (q (w 0x92221cc0190167 0x11b2124c95d1136 0x10341378089051a 0x23e2040c3dd0102) (w 0x8ac124808109b2 0x20635480270d56 0xb1c11184d90711 0x9c29b808101fa)) (q (w 0x1b0c1a582b70872 0x27da040c0190d82 0x155c245842312b2 0x196c33086550a6e) (w 0x4fc1e480808493 0x89c4c484c28103 0x15a4124881b11aa 0x70c05980270a6e))) (q (q (w 0x88417f828d036a 0x1af404086c1074e 0xadc35486ad0d46 0xd2c35086c30032) (w 0xd32040c3c9027e 0xf6c06e85311596 0x34416040b3859a 0x8ac27486070a52)) (q (w 0x235405980270a6e 0x1b0424785690b02 0x20416682e10d56 0x6415b86a90792) (w 0x1a92040c13f0d86 0x20454280b39152 0x2cc4964081827e 0x24b2040c13f0102)))) (q (q (q (w 0x9a059c13f0696 0x3a427480dd83ba 0x84c26483d883bb 0x29742db86b91036) (w 0x70c0da81db0b36 0x18fc35a86a3034a 0x69614686a70cb6 0x9c0d289490d6d)) (q (w 0xbfc14688d10492 0x77416682d1059e 0x1b0c22a80d50786 0x1a8c353821d0d7a) (w 0x3a4154804b0d5a 0x1acc2b6834b0d42 0xadc35486c10102 0x1ec20d2c13f0032))) (q (q (w 0x1a6a0edc69b006e 0x1d520eec707028e 0x14cc013421382b6 0xade01789e484df) (w 0x16242bf81270032 0x1c1c1c881d501a2 0x1b92160c4b501fe 0x1c1c160834d8282)) (q (w 0x1dca160c0f901fe 0x19dc44487c30ea2 0x1c1c1a682c10fea 0x1c403b80ff01f2) (w 0xb061c881d501a2 0xbc02281290e0d 0xb221d3c39103aa 0xb0430e42c990da))))) (q (q (q (q (w 0x2a3410243c98592 0x6cc30e87e90582 0x22c06586c087b3 0x31436040cb80da) (w 0x15fc1d3813f0286 0x1b4065827d0b82 0x7541658223108a 0x11438381bb0722)) (q (w 0x6dc0c780430d36 0x1dcc0d9861d0582 0x1b61e483d90332 0x1f4a065c21d0d35) (w 0xb2a0a1c7fd14be 0x27f430e419990b2 0x93420687c2836f 0x1fd430e807b108a))) (q (q (w 0x15a446a8199004e 0x23743e941bb8446 0x187403d87fd0376 0x159440541bb80da) (w 0xc8c3e18287089e 0x2a2c054802f073e 0x23d41a784f903ee 0x19840dd8a51128a)) (q (w 0x1ec42c4865b0bea 0x66424f806d0fea 0x6dc166861d046a 0x237427c88f48377) (w 0x184c3e9888f0aca 0x28044058689006a 0x4fc0ad82e102b2 0xb340dd80571196)))) (q (q (q (w 0x8ec03d8773036e 0x66424f806d0c3a 0xfc09e41998596 0x6ee0eb82c8836f) (w 0x75c0dd88af0331 0x15fc0a081268377 0x187407c86e50b12 0x8f438380d1005e)) (q (w 0x6ec11e81f90376 0x232c00c87728377 0xf7420e87c283f3 0x1b0433687d311ba) (w 0x15c0aa81590dca 0xe443fe802f0032 0x187434d81f903aa 0x6ec0fc803f047a))) (q (q (w 0x237403d8a3483f3 0xa1e1db8802849b 0x2f41ee813f1185 0x44446e83110856) (w 0x187434d82870286 0x11401f823d0f62 0x2f60fc81bb005e 0x26c372814108c1)) (q (w 0xf7403d87c3114a 0x237400c8773020a 0x1c1c0fc802f020a 0x8f630e81bb017a) (w 0x200a143c70d004d 0x7e401781430766 0x50e0dd823d0f62 0x102a11ec681004d))))))))) (q (q (q (q (q (q (q (q (w 0x20cc40142c187be 0x14d416687fd1016 0xfdc4c289f08593 0x97e120825f0a5e) (w 0xf0c2c988a50699 0x1b415f82c90a62 0x1f0c00c87730636 0x3441a685c28593)) (q (w 0x26c16489f109d6 0x1dcc12087070f86 0x127442442c98032 0x6ec01782c90666) (w 0x50c30e80bd03f2 0xd3406888a48593 0x1dcc04d84611052 0x1f0c12087070032))) (q (q (w 0x7e401782c90582 0x271a120c61d017a 0x8ec14182a10536 0x26c04687730d82) (w 0x200a046c0890fd2 0x18d4271880b09f6 0x7e401384930b16 0x2343e18a1f0fea)) (q (w 0x2f438381d10c3a 0x1ff412084990402 0x50c03681c70376 0x1c1c0ee8460811b) (w 0x2f40a18043011a 0x1eea046c02f03f2 0x53c352414386ae 0x28e4096878c8377)))) (q (q (q (w 0x266c3fc412d85d6 0x8ee071824683f3 0x9a120c3db004d 0x8e40134237846e) (w 0x91e29780268473 0x9a141c531004d 0x2164013429b8936 0xb0628f84988543)) (q (w 0x9a164c3d3004d 0xf84013433387aa 0xe7e1ef8026869b 0x127a1d3c90d004d) (w 0x249c01343c98a3e 0xf5646f802687a7 0x9a1ecc623004d 0x197401343db9046))) (q (q (w 0xf86406802687bf 0x27021fbc6eb004d 0x193c013440b8a3e 0x10e647f80268857) (w 0x264a131c263004d 0x26dc013447d8a3e 0xf9e28f83e6890b 0x9a24cc9f1004d)) (q (w 0x147c540449b94aa 0x12864d48026893f 0x2aba261c4f5004d 0x147c55944d98a3e) (w 0x13e628f8a9e89eb 0x9a286c8bd004d 0x147c3da450f9246 0xd9e28f83668a23))))) (q (q (q (q (w 0x9a031c063004d 0xbec01344eb89d6 0x121e243802685f7 0xc4a145c51f0515) (w 0x147c13243138a3e 0x1466459802684cb 0x110a28eca5d004d 0x226401344438a3e)) (q (w 0x10be21780268a5f 0x9a298c849004d 0x25bc01345339042 0xf5e28f83d68a97) (w 0x9a2aec975004d 0x11dc013456592da 0x6c60d8802688ef 0x9a122c51f0489))) (q (q (w 0xd0c013451f92fe 0x9e12f80268687 0x137212fc35710e5 0x15922bec0ff02e6) (w 0x20bc55888af0792 0x164e0eb857d1256 0x1264523459b89ba 0x10ea2cec2f70933)) (q (w 0x93423e443b808a 0x9362cd801910ae 0x21c205ec42d0179 0x4f40568a13006a) (w 0x29e422b80ab017a 0x55409f843b049a 0x2872055c59d02b2 0x2ac09b82d7085a)))) (q (q (q (w 0xd422c89628157 0x55c0688871017b 0x1c6c2cd863d113e 0x2ae05580ff1212) (w 0x116416981ad0569 0xf7446e40df81be 0x6b6115846c827b 0x9362c584930c51)) (q (w 0xb5e0ea87a90f56 0x18d44158a8f09c5 0x106c3e9443b8b16 0x1e141a387828b37) (w 0x16b626489ca8b3b 0x16c636f81410e01 0x5422dac03b0255 0x5144f4415188c6))) (q (q (w 0x16e60a389e88b6f 0x1b3411781410ddd 0x16ee09f80ce845f 0x16ec2e0c07f0e21) (w 0x1dc14145bb845e 0x8bc01488508b9f 0x278c08a45d98b76 0x8bc09f82a513e6)) (q (w 0x2fe2ec85bb017e 0x4fc05f85c1018d 0x170408a40bf845e 0x8bc4f9822f027e) (w 0xa0c1fd854c8b77 0x1766206888c8b83 0x16ec388807100f2 0x13605f804d0026)))))) (q (q (q (q (q (w 0x2fc00989f3045d 0x3044f782fe8b77 0x30605f85bb027e 0x45406083e70bb1) (w 0xf9e09f85bb045e 0xa0c23a807710c1 0xe1c18c83fb07be 0x1da4428821f00aa)) (q (w 0xf8c0b1822f027e 0x15609f822f022a 0xc641df83810749 0xf9c02a80630362) (w 0x11a42dd804d0026 0x2fc00a8769045e 0x214406440158182 0x8bc09f80150052))) (q (q (w 0x20fc17f40158182 0x8bc09f80830186 0x14442882fe809b 0x13400a811d0052) (w 0x8bc09f80bf0b76 0x542dc8682802b 0x542db86a8802b 0x13614d84dc802b)) (q (w 0x9da028c5590ccd 0x1202ac2791372 0x1cc28740bf828e 0x1214060c43906fe) (w 0x476038850e8187 0x90422381638e22 0x12742e88710845f 0x143c0618241122e)))) (q (q (q (w 0x2594212863a86ff 0x196c3088661087a 0x1d042b289570eea 0x113c00a875f0ece) (w 0xcec3b084db045e 0xdfc1f0829b066e 0x5cc05680a30d52 0x211414185350186)) (q (w 0x58e120850f02c6 0x19a443a89650edd 0x1d8422780150ac6 0x11a436682d306fe) (w 0x30c24e83310eea 0xcde117876907c2 0xa0c111801b13d1 0x1d9c3ae83370a6a))) (q (q (w 0x1b34120875f0e1e 0x1274198877508d2 0x8bc3b483e10186 0x44438840c382c6) (w 0xdfc28781630186 0x44609a816c8187 0x159a027c04f0a15 0x4d607f89fd0402)) (q (w 0x171431e83570e35 0x1c9c06880ff113e 0x3fc17b856682c7 0x8be02289090cb2) (w 0x6402b8163001d 0xbf409c857d0272 0x4d405b4163845e 0x2de00c82090cfe))))) (q (q (q (q (w 0x2dc088c1590221 0x107435b40b78412 0x66c08880b705ba 0x2de0b1800f0412) (w 0x22bc0cd82c1009d 0x28fc55881fc809f 0x13e16e822f009e 0x13741db865312a9)) (q (w 0x2ac43a4886300ae 0x864179889114fa 0x8bc16e804f041a 0x13e05b803f0032) (w 0xbfa088c5930581 0x299409ac01904ca 0x44452d820103fe 0x13e11780b7009e))) (q (q (w 0x1c5205bc3c70f41 0x1f72088c1591476 0x13ec126416392c2 0x14bc12185c883fb) (w 0xc6c05d41ff8316 0x1f644d584c10f4e 0xb6205dc4af095a 0x3640f285df0ba6)) (q (w 0x294c4fd84cb06aa 0x2ac05d893301aa 0x15042e483f70786 0x1a44043826d0a86) (w 0x12cc25687c908aa 0xaa43ca84a3062e 0x196c330863f0fd2 0x1cfc27d858b0be6)))) (q (q (q (w 0x2ee0c58189030a 0x12b413684c311c1 0x6240c2873f0966 0x196c33087e90316) (w 0x1b6c170890283cb 0x18c40f2844f08c6 0x61439f84fb0ada 0x14fa0f2c18b0312)) (q (w 0x12b40b181e50176 0x18ba05dc7e10962 0x55447a810306da 0x15c1c8874f0f92) (w 0x12b40ea8a91006a 0x1cfc00c84b1062a 0x2ec0c58189030a 0x124c27c8526806b))) (q (q (w 0x1da40ff822b1356 0x23042b488d50f02 0x62c00c8189006a 0x62447040bb830a) (w 0x8a20b1c1850316 0xc3c42d84d310de 0x1c9425187e909b2 0x238c0d786610f2a)) (q (w 0x2ec3d3894b1182 0x1e0402d863f02c6 0x13ec00c803503fe 0x62c0c481850e7e) (w 0xa4405240bb8fc2 0x189432a86610aae 0x1c944d5805b0992 0x1e043f087690f2a))))))) (q (q (q (q (q (q (w 0x7fc26c87e91182 0x1f2422a8019006a 0xc5405d87dd12d6 0x6240c2873f095a) (w 0x2dc38f40a58316 0x12b44b587c9014a 0x62c0c488c1062a 0x1e043b4822b030a)) (q (w 0x7fc26c80bb0fba 0x252a052c019006a 0x1c9414785551262 0x1cfc21187690f2a) (w 0x260c0c2818b0312 0x1e0402d863f0caa 0x6401a81ff09b2 0x1f8405287a70766))) (q (q (w 0x1f62052c7e90852 0x29446c8a0b12f6 0x16c24786550b2e 0x23040ff87e909b2) (w 0x62c3f080350f02 0x12bc0c48185095a 0x4ca01ac0190ed2 0x166017808900b2)) (q (w 0x202a052ca0d0a7d 0xef412a40b78f8a 0x2ee380867d0e06 0x2e600c80750171) (w 0x178a099c0750461 0x5143554163817e 0x5cc27b41858de2 0x11f450d418982de)))) (q (q (q (w 0x1c442f584930a56 0xf0c02c863d02de 0x4bc35d405980ea 0x14fc0b7820a825f) (w 0x15a42bf88d500b2 0x1d41c881d50b12 0x4cc160893f143e 0x16605c82410032)) (q (w 0x62e33586910e11 0x29ea0f2c0750bc5 0x1c5424985690456 0x3320ffc63d0bd6) (w 0xe440ea8461005e 0x102403a8089017e 0x2e40f2813300b2 0x152402180cc83cb))) (q (q (w 0x1024099805903ca 0x242429f40598172 0x16403a839103aa 0x243c237832a80b3) (w 0x22dc3c540b9877a 0x75601a83188267 0xa0f2c03507b1 0xd42344003806a)) (q (w 0x8a601a83448403 0x28fa117c035114d 0xd45214243806a 0x99601a8aa484ab) (w 0xbea16cc035138d 0xd451842f3806a 0xbee01a83be85ef 0x274a17ec03506c5))))) (q (q (q (q (w 0xd4277430f806a 0x43601a810c862b 0x126a01ac0350789 0x20c08a431784ba) (w 0x19438b83d08107 0xec191888707d2 0x19623085c3003a 0xc663c8809b0989)) (q (w 0xcc610080fb022d 0x5643c8841d0d59 0x1e7a19bc8cb0156 0xc042b486270cde) (w 0x1e6c3cb8307860e 0x1e5c17583068677 0x15a183c7770f36 0xcde3a28271066e))) (q (q (w 0x1dda183c3070676 0xcde2c482eb066e 0x344080843f0f25 0x131437980891146) (w 0x1d1418283030632 0xa1419b86090c02 0x20443c74305860e 0xc1c18285d4860f)) (q (w 0x17d43cd83030602 0x1340604301866e 0x643af404d8536 0x39c09343018602) (w 0xf0c20743038072 0xc1625b852b0636 0x292183c4410819 0xda41d340a5805e)))) (q (q (q (w 0xcde18f861c8633 0x74a14ec1530539 0x11dc0f241d38302 0x9e20f2c29b073e) (w 0x73444b8097034e 0x10dc41884e103c6 0x15b431884930a42 0x39c2b486270af6)) (q (w 0x12da0d3c30101c6 0xe8213cc4cf067a 0x2ac02b833b82b2 0x13b400c82110032) (w 0x84628f871480af 0x29043c5811114e9 0xbac02b8019025a 0x5ac3dc872880af))) (q (q (w 0x15c29f411182ca 0x98419e8224825b 0xbae18080570912 0x1202192c3010649) (w 0x22b21a2c7ad0aa2 0x15c499435580ae 0x1cc400d880486c7 0x8ac37087030fbe)) (q (w 0x40408280fb0f0e 0x6e00c876f0602 0x34408e87510f7d 0x643b781010e06) (w 0x1c0a00dc0570036 0x6c08ec6e10282 0x207200dc0fb0202 0x24e4287836d8146)))))) (q (q (q (q (q (w 0x95c0c9857486ff 0xc0404d888104fa 0x643b7438180ae 0xe9e5668938870f) (w 0x24e21dbc0ef0239 0x257c0f543bf87ba 0x209c45180450112 0x8ac096801b077e)) (q (w 0xf1602b837f0f0e 0xdfa1e8c0570ad9 0x1af40458787035a 0xefc1d3807d00fe) (w 0x15c1e287030036 0xf6614988028117 0x1f403f86bd0116 0x22e1d383bf0036))) (q (q (w 0x181a1ecc3d90d79 0xe121efc057059a 0x45417f81f3043a 0x111c401844f07be) (w 0xa341ec815f089a 0xefc402812d06fe 0x6b404580690036 0x1e1c1bf808b0112)) (q (w 0xadc31c406980ae 0x162415c857f038e 0x11ac402408b80ae 0x22c0dc87bf0136) (w 0x8ac13888270582 0x47451786e10f0e 0xefc1e2870300d2 0xe1c096837f0036)))) (q (q (q (w 0x1a41d380ee80d3 0x22c48884708117 0x1a400d83bf11fa 0x1f41b689388117) (w 0x23f41d3808b07fa 0x1a6034801b077e 0x1ec09689b511b9 0x6c163801b00d2)) (q (w 0x14fc4ef88dc80fb 0x22e02b801b00d2 0x1f416f82dd10c5 0x1a5c0cd8904822b) (w 0x1184358853f005e 0x26c2c4857f0f5a 0x4541db80570e06 0x1dbc04d8407052e))) (q (q (w 0x1efc1e187030032 0x1624300808b07ba 0x1fc208ac05700d2 0xdfc024804f068a) (w 0x16242fa83dd0f7e 0x22c474802f00d2 0x1f408a8a3503da 0x6dc29f404980ae)) (q (w 0x22c03a81150092 0x6e1d380570036 0xbfa024c4930ff1 0x1d0a034c2050562) (w 0x15c1d4407d80ae 0x45602b85fa8117 0x207408ec0a30819 0x4920dbc939073e))))) (q (q (q (q (w 0x15c094412580ae 0x49e02b81268253 0x9ea095c0570255 0x15c13b41f380ae) (w 0x9de02b827c84e3 0x11b213dc05708c1 0x15c2de427d80ae 0xac602b865a852f)) (q (w 0x15a215bc057091d 0x15c2c4434580ae 0xdfe02b858a86db 0x15c21c2c0570bed) (w 0xc0400043878602 0xe9e18085748003 0x19921d4c3010aed 0xc0423243b78602))) (q (q (w 0xf161808894877f 0xc2a1ecc3010bc1 0xc042b5430b8602 0xf86180856e87bf) (w 0x170a1f3c3010b65 0xc044eb43f780ae 0xff6180893087f7 0x186a204c30112b1)) (q (w 0xc04128440f8602 0x73618081cc84a3 0x199a1a3c057068d 0xc04069442580ae) (w 0x10e6180850681a7 0x181a220c3010c2d 0xc0422d446180ae 0xcb6180832c88b7)))) (q (q (q (w 0x43a0cac3010329 0x15c1f9410f80ae 0x1196180850887e7 0x1172234c05708e5) (w 0xc04078445d8602 0x11ae180863a81e3 0x19e2236c05709bd 0x15c348446f80ae)) (q (w 0x35602b80d488e3 0x1d62239c0570d61 0x15c1b944778602 0xbbe18082ee86e7) (w 0x1c72242c0570c49 0x15c419448980ae 0xd76180835c891f 0x20aa251c0571061))) (q (q (w 0xc0406b44ad80ae 0x12be02b85fe81af 0x100a258c0570b29 0xc0431b440380ae) (w 0x115e02b84568967 0xbb214ac3010529 0x15c0c642ed80ae 0x64602b8190831b)) (q (w 0x982260c05711c5 0x15c1cb42618602 0x89602b8224872f 0x8ea12dc05704b5) (w 0x15c124423b80ae 0x15c0f342498602 0x2ee02b80ba83cf 0x7f20a8c05702a1)))))))) (q (q (q (q (q (q (q (w 0x15c0c541fd80ae 0x7fe02b81fe8317 0x6b2261c057110d 0x15c1fa41ad80ae) (w 0x131602b85b487eb 0x932043c057010d 0x15c21d424d80ae 0x133e02b859c8877)) (q (w 0x14202ac05700a9 0x15c032405180ae 0x15c18140658602 0x29602b80a48603) (w 0x4b202bc057034d 0x6dc30741a78156 0x35e0a080d6836f 0x1c22027c0ab009d))) (q (q (w 0x111a055c6c5095e 0x14c406043038482 0x136611e887089a7 0x73226fc21d0259) (w 0x75c09641e383c6 0x13b62f3835c83af 0x25604a840507ce 0x12105c20b0259)) (q (w 0xf7c2b940058376 0x1adc442817e8377 0x86410a8a85137e 0xa6c24d44ef843a) (w 0xa3412e824909ef 0x24b40d182e505fe 0x64351884d0412 0x1b0c35e824b0306)))) (q (q (q (w 0x60e36086a5027e 0x60c02280431509 0x51c38140458d5e 0xb943a441838d2e) (w 0x27c05741a385ce 0x151c00140af825a 0x24d227cc23900ee 0x8ec14b8419082a)) (q (w 0x18042bf8323078e 0x49a11dc36d0c12 0xcb4130429781a2 0x1fac2bf83010852) (w 0xea2283c4550e7a 0x1c1e583d906b6 0xfdc06a846f075e 0xdb430480d90912))) (q (q (w 0xf2e06880d481b3 0xeb41cd83750849 0x9821bac36d0bea 0xe6c005833d07be) (w 0xc040718435101e 0x10d622a84848737 0xcb4244c4230789 0x14261b6857f0602)) (q (w 0x16fa290c8c50de1 0x1154391452f828a 0xcda29fca7710e2 0x14bc0a58a69085a) (w 0x14be01f812c866f 0x150e1ee80fb104d 0x151e00c88d11571 0xb3436180dd07a1))))) (q (q (q (q (w 0x88456d82ff0d56 0x137c17f40dd8d66 0x37435b82e50a93 0x151c09f80810d42) (w 0x37619b892d150a 0x1556134825d0505 0x3321e5c3c30795 0x97402282471376)) (q (w 0x8240da82a704d2 0xe44096821d0086 0x2a1419b80810032 0xf2c08b404581ba) (w 0xaa12ec2670aaa 0xb2404280d501a2 0x1904141402b8786 0x14740158389107a))) (q (q (w 0x97435b81c3036a 0x17d430481430d76 0x1abc031836d091a 0x64350813f008a) (w 0x374542892d0a8e 0x20435986c308aa 0x694355402b866e 0x24b419b802b05c2)) (q (w 0x11541c5402b950a 0x1aac36180e90456 0x2a12022c2cd05c2 0x1aea031c337034a) (w 0x115429b847103ae 0x61409a86bd0d86 0xac022813f00c6 0x20435986a10d82)))) (q (q (q (w 0x1adc1108019002a 0x2a1419b892d0a8e 0x2a1409f854880c7 0x5449686a1008a) (w 0x92436140458032 0x92c022828d0d46 0x20435986c10056 0xae19b86bd00c6)) (q (w 0x12022c0b3137d 0xac0228a770696 0x5ea002c13f066e 0x1400982a5033e) (w 0xb94173873e8057 0x18e101812c808b 0x2ac406084611515 0xb3417282e7008a))) (q (q (w 0x206245802b0032 0xac042c2430259 0x4fc04082ff0546 0xcc2059c17d000a) (w 0x2cc051807f14b2 0x20609f80050102 0xc0148a0f02b9 0x212059c0a300fe)) (q (w 0xbfc15180b302fa 0x216015813f000a 0x3a4115838b1515 0x1144b98ab10942) (w 0xdac18a891f0e16 0x21416682e505ce 0x6400a848b0102 0x4d424d40458056)))))) (q (q (q (q (q (w 0x20655882d9045e 0x2041708a4d0259 0x1144cc82e10546 0x137c015813f000a) (w 0x212c0a08a528057 0x2060a0824e808b 0x6840e940858056 0xb4c0a880870e02)) (q (w 0x1b142318a4f0a42 0x37616a84608167 0x1c0c48080b30259 0x21410f87070032) (w 0xac0028591008a 0x273c3258526808b 0x1c02042c70711ce 0x214043849109e6))) (q (q (w 0x143a042c22b0e06 0x14d4141870b0146 0x198437c85630482 0x2ce16682b1090e) (w 0x24042908463010a 0x5416f81ed03ee 0x11416680050032 0xba2042c02b0d8a)) (q (w 0x11401580851082 0x1212022c02b0102 0x544059408588c6 0x1b14378870708c6) (w 0x240400280190102 0x4fc096821d05fe 0xac00280450546 0xac16e85488057)))) (q (q (q (w 0x1409f80450546 0x324051817e8057 0x2ce07d8162808b 0xac00280a302c5) (w 0x50c33980048287 0x45c507816282fb 0x4fc0a1817d05e2 0xbfa08bc02b11f6)) (q (w 0x31615280c5037a 0x1042059c0b311f5 0x8040a180c70692 0xac47d8005027e) (w 0xa940be4185822e 0xac002830d002e 0x50c0638185022e 0x1c2208bc005027e))) (q (q (w 0x58a0a1c69d028e 0x23ec002811700fe 0xe7c2e7402b8056 0x5cc0b884a0822f) (w 0x105c2a6811702fb 0x1401580a70362 0x5fc0358044822f 0x4fc08b80458546)) (q (w 0x45e002802b082e 0x8c4162836f03fd 0x9140b9816f02da 0x10340c2c3c300f2) (w 0x29c20b82a505e2 0xac08b8019002a 0xba4062419f800a 0x5ec50c83f100d6))))) (q (q (q (q (w 0x1ae20b80a70302 0x1e40c283f91169 0x67c035897d0192 0x6400a80a7082e) (w 0x4fc002802b022e 0xac20b813f008a 0x8140964005800a 0x11610d812c8057)) (q (w 0x8f2035c2fb0749 0x2a409640c58146 0x45e171812c8153 0x6b40bdc17f02f9) (w 0x1c54388861d0526 0x113c4c5853e82ff 0x1c6c42a8965069e 0x29dc002802f0082))) (q (q (w 0x2240bf418182a6 0x6042ad813b0696 0x19d41b685f310ea 0x29dc38a829d0c1e) (w 0x5fe0d3815382a6 0x4c31e807f019d 0xb9c1728955054a 0xa8c2a44013827e)) (q (w 0x164409f802912aa 0x11ec2e040298026 0x643b6828d0546 0x57406883e3089e) (w 0x1c043e6809b0192 0x3cc07d807700e2 0x234c4fa815d0f0a 0x4c014863d00fe)))) (q (q (q (w 0x1db4002800f027e 0x4e002841f0032 0x53c35d83f10c79 0x4c34a81470e02) (w 0x1aec057863c8027 0x16c40a686950296 0x18f2009c0130dbe 0x1ef44be841700f2)) (q (w 0x155a014c7fd0836 0x14422d850515ae 0x7e421483b70a2a 0x4c3ed872d0ffa) (w 0x1461f687f90fde 0x1de1fb89a301a9 0x1e620680a30c79 0xf0c057c5830ffd))) (q (q (w 0x8ac1e8864d00f2 0x33e00c876d0f0a 0x1ff2079c3a71199 0x193405740cf819e) (w 0x17a2057c3c307a2 0x7a421c802512ca 0x1dc214842306f2 0xfd4234855f06c6)) (q (w 0x1f343ff88770a6e 0xf0c057822301de 0x1c0400987db00f2 0x198430887fd0052) (w 0x155a057c0cf0562 0xcc20480cf8522 0x118c214842308d6 0x1cb429b84af11da))))))) (q (q (q (q (w 0x198432a80130fb6 0x1ffc23180dd0562 0x643b680af0dbe 0x1444b240338ffa) (w 0x168424b88830766 0x26842148423078a 0x1db400987db0ffe 0x7e43fc87fd0802)) (q (w 0xac432a863f0c22 0x643f783450c4e 0x90403c40518066 0x14241fb40338066) (w 0x15fc2fa84530736 0xecc1b68429084a 0x4c3ed872d0f56 0x1f3414280798ff2))) (q (q (w 0x1db43fe80510066 0xa601487010032 0x1ef2019c3b30849 0x942014c02906f6) (w 0x2a7413b40518076 0xadc13d8597005e 0xa6014812e815f 0xd1a06ec0e307ed)) (q (w 0x128a097c0090016 0x9da011c023004a 0x10141f3414b8456 0x20bc096414f8126) (w 0x6060e8812c82bb 0x4b20c2c2070259 0x8540e9419f8336 0xe9c2d441a58032)))) (q (q (q (w 0x6d600481ad832e 0x11bc2e28943024d 0x6f61b686090afe 0xf8401c80e51051) (w 0x9dc14881970b4e 0xadc2cb822b1226 0x52e04d814a832f 0xf7c259826110b9)) (q (w 0x53c27689648387 0x58e001816283a3 0x12c20e9c64710fd 0x200c3fa87fd0766) (w 0x1ec20f4c7b10fa6 0x26c1fb41ed870a 0x7e61ac80aa83ef 0x25940ffc41b0f61))) (q (q (w 0x1fd403287b08407 0x9ba102c41b0e72 0x85626182230786 0x18820a7c14f06b9) (w 0xeba10dc4970752 0x142210fc4250726 0x1dfc3c5875d0852 0x8861b688750e8e)) (w 0x11e422a85070ee9 0x15fc09383f7043e 0x21f86da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,98967590600851),(2,1761313),(7,1753174),(9,15704342561),(10,12214255649),(12,183),(13,120409073803376),(17,58830448975883),(19,124257364500594),(20,1917034),(21,11812552870),(25,62128581632032),(26,986405429805555859),(34,11879653521),(36,1053905542240329827),(38,71032915284528045936205938),(39,8523238031402942586995),(40,123615579906890551015989263),(41,1010262439420710375717817466898),(42,93702598165047054264844328),(43,1304750141783338864900972575304476807391338523),(44,14161666199),(45,3383355),(49,96768433111182),(50,2312449737668424247267662166745110),(52,777481961752963220729441509426),(53,954876934013198478),(54,932347938948333688),(59,7932514332890752081946),(60,70729761051008010191036447),(62,87421443293329),(64,10469253151),(65,56826191963904516446953612),(66,563016481593196573),(67,563012083009683516),(69,517964540790104090),(70,102816082419832),(71,963870386419859479),(74,6774572423738250397493720118476823),(78,118477903405421912725274630),(80,12322934004626561294350),(82,1196047),(84,129205167005838),(85,711654508400476190),(87,579412159892778200177200848918),(88,36574138456328201063202856),(89,986375190215786529),(90,1753209),(91,1753212),(92,37783101309053011197427729),(93,1053929183887818782),(94,4612167953620597448730),(95,80274012774431),(96,8338914727845095194738),(97,986406528108871734),(98,118207768846450),(101,97318524092432),(102,1053962173465280654),(103,13872496542763148828713),(105,15089589791726120427526),(106,50583642456090),(107,3689758674745876013085),(108,156547669236544085281509733718415139659805),(109,96217938944145),(110,409845160357314579),(111,940939013525403961419945697309),(119,120409074057373),(120,222846737750257574251306500102),(121,32038157726939636452900870),(131,8043627195683057156252),(133,1558361475721683018),(134,1058472368820052110),(135,355801964828901393),(136,1612415116274950179),(137,8671005645374336917646),(138,13892837519),(139,842260001467932702),(140,986406526565720217),(141,13208765039629923311714),(142,118211594100883),(146,1288047087694594070),(147,1288047087694594062),(148,1288047087694561294),(149,1288046537603203086),(150,174),(151,517972787932028935),(152,409860003831472150),(153,108205723553268118529196070),(154,6936818041613542752371),(158,8634062633025789968531),(161,86871083286561),(164,990912328102273181),(165,93695994163116321102151711),(167,6774572421924603409149494118572055),(168,563016481592795165),(169,968376185137635473),(171,102815008776220),(174,1532077),(177,6641602578040927420449),(182,1368210),(183,1400978),(184,1466514),(185,1859730),(188,14905419600110310195234),(189,1196146),(190,12080791666),(191,118208171581585),(192,12550774955),(193,86871083188257),(194,11812552846),(196,15772237970),(197,8043492048657747632158),(198,409868250168680467),(200,563012081130143773),(202,14351832620417824284678),(203,164715775311175016414308909852840652062726),(204,8486344543255389225080),(206,4612194984015730008106),(207,15503532199),(208,1040418382992457758),(209,851272699087028240),(210,129208052736173),(211,14429937823),(214,30829084315358019092299782),(216,118211795402866),(217,96218677321870),(218,30829084315358019092340746),(219,934000),(220,127008761372879),(221,247603725516224686323537100806),(222,156547502900490542402913964823707813822470),(223,1040455770481967273),(225,3925084979188433776821560622409946544000286726),(226,1908873),(230,2140020494574620327942),(231,1342130966025822218),(232,3925385790960969943545523623219604648783765527),(233,470998320466051795553780915749505871372314),(234,14228750536),(235,15772115115),(236,1058466322915647630),(237,927820696128839695),(238,86871083253793),(241,4021651440487777779718),(242,1058472920454684786),(243,4612231017211802509372),(244,8634112174270958207063),(245,1053944579131490446),(246,7600599049153666572370),(247,14094090361),(248,1058470170803519662),(249,1396146674501730326),(250,129207784317098),(251,391843406298734618),(252,927828395126161438),(253,14429634631),(254,4612203994514123972650),(255,13825138766),(256,121510733349021),(257,12987435631543344357408),(258,569514681957248100459239170070),(261,11409866894),(264,1017933924792156218),(265,113810125013137),(266,8338441779507691413526),(267,1058442131310518414),(269,34458297014635613919461382),(271,856720400357676861349439987738),(272,3772978823959487820298184087035927),(274,481935193277063238),(276,986402131404865678),(279,98968060395688),(280,1925266),(281,282280555275775397087943393303),(283,102816485367922),(284,99517816004722),(285,2332732150294538076734308196016134),(287,203417369329699),(288,120410953375858),(289,810744701695393960),(291,134155586650226),(294,517973337956999210),(295,1277980),(296,15089702383366206349318),(297,921139219441970303187357958226),(298,98967926202510),(299,1819518574713471015),(301,827030392371196752716760342545),(303,7343088965789655503642497999257626),(304,1747451637243011144),(305,1017933926738862194),(306,851283145722814632),(310,114852565094406983399596124),(311,124258908258418),(312,1396146674501828646),(315,1396146124410372118),(316,1612355193965133897),(317,17594266599438),(318,30790016974870),(319,109412029908202684592807978),(320,8634058098081557733406),(322,15503909071),(323,842266599142613106),(324,13651540942794041221170),(325,113257550340174),(330,36573695734462185159802905),(331,1288114707726852110),(332,968370137823649937),(333,129208120270962),(335,15503999122),(336,12550824050),(344,413),(345,1414163272303001626),(346,1414163272302936090),(347,432),(348,32438948806682),(352,15705333875),(363,70730646877534465519370282),(364,98967590625448),(373,14315155341340563955791),(374,409860003831472142),(375,1012721392360838498943123038222),(377,8523382168583935721586),(379,810744151738220686),(380,1892498),(381,116562259992721),(382,8523382166934332252302),(384,10551947481160811274251),(385,990912328974418034),(386,7505377983404543734616880419979314),(387,995415928602189974),(389,1769969634775760968),(391,1058466322848104590),(392,8634062628074900676755),(393,70730241085243671794827379),(395,124257230561394),(396,8670956121173276180594),(398,297137346941367964621597106216),(399,118208171581587),(402,2028456387322359838346022978994186),(404,12027664488512367419398),(405,12987070839973459787793),(406,14351814606019314769930),(409,120410819158130),(410,13356005721448724906026),(412,70730646931632093518160014),(413,14362615967),(416,12175256457150223441930),(417,8671010163818981802098),(418,420),(422,120410684416114),(424,1053929182612791326),(426,129205167079578),(428,113260301525022),(430,224307083665484),(431,12175328513094859710474),(432,12175328519691929477130),(433,68725584314442),(434,12987232991552560046110),(435,8670987648570161209459),(438,428),(439,127008760987814),(441,579418203378434868471830667290),(442,43435876941838),(447,424),(448,421969577030705656456758333513648002187274),(449,129207784276138),(450,481935743771099215),(451,1787947744971800582),(453,309521584070553912365539541018),(454,299615947582657213401764790290),(455,104580717454789896468922394),(459,66499000275189672045895722),(460,12322785372643846045710),(461,454664764135694342648013140844775379034139),(462,1504246261309030414),(463,118211661160562),(464,1753240),(467,1823976541990764550),(468,1841990940500246534),(475,500916249596007452945182747866694723174472),(477,114856586921469712085499964),(479,307039356319764441765379637276),(482,1747451636638908488),(484,15436898419),(486,12470404365078758055954),(487,282280555275775397087943393298),(488,416),(489,1017933926604423282),(490,124259042738290),(491,1666451723256750181),(492,1837523629186318408),(493,1058473471284658290),(495,1751918947952836614),(496,1769933346462318598),(498,113647513257681019443019806),(504,87421711753363),(505,517972787932512298),(506,68725584298016),(507,17594266632214),(509,7707625170669437038700102800736328),(510,309519165997517732022256468002),(511,7711644334306893152404),(513,4612095893826194112543),(515,1540278906820018198),(517,8670987648570161225843),(519,14942272545964605792262),(523,118208171557017),(528,711647914283884559),(530,6174670880),(531,102260017848378),(533,990912325082046578),(535,120960977657970),(538,563016481593196635),(541,69521277926230652866912298),(542,193520221159456),(543,1558295504352788506),(544,1824026575273435208),(545,7018293144695921463842028973703194),(546,118208171548699),(549,986403780672307293),(555,113259898961952),(557,1837537374155546696),(558,1837523629790265373),(562,37480722275694266527842348),(565,63140865388219903370051416335550390344),(566,3288653839),(567,50032946708506),(568,563013732679901276),(569,10551893412126692392977),(570,124807120396443),(571,32156760415885819247750630545068359802523874344966),(572,14630715485),(574,6899902032168378056819),(575,12765628834200420605963),(576,12322888959833724805134),(577,10551929453568162258958),(578,563016481593196636),(579,563012631691485213),(580,1747463182584741960),(583,563013732679901244),(586,194620672491619),(587,194621209395299),(588,103366643630194),(590,15705358563),(591,648584874647511056),(592,124256894992498),(593,58830449360938),(598,486447589735653418),(599,68724845707293),(601,23575307942155871548686342),(605,13356496664934795034666),(608,563012083009577008),(609,47834259308566),(610,10551893411576601034759),(613,1657386792527913033),(615,70730646787462470421659686),(616,13208413748962376736809),(617,8338914727844826472562),(619,819723859510845494),(620,118207567331442),(622,129207784399023),(623,1450129),(628,517946946456313882),(629,103366643654770),(631,797233351512825880),(632,1711436585662898236),(634,66528306159728),(635,1058472918441672818),(636,3813536238801366294905024746233970),(641,15435874391),(643,8701453329566956643176049119846423),(645,1040455770481934478),(646,8338874179505261527154),(647,120410952876146),(648,13651644583309428523058),(649,10552181672741024563231),(651,13577857593820316500016),(652,1058472920119394418),(655,124259511984242),(662,127008761127078),(663,10671497359),(664,1017931725836279922),(665,102816485163122),(671,8043748778028850978909),(673,8670956121173276205203),(674,13724918087124272185396),(677,102816485294194),(680,13825605713),(685,118208171548814),(686,134154848198770),(690,1058448728514576498),(697,14315123789751604543522),(700,15089887040847405711394),(701,3449143),(703,3514655),(704,3547451),(705,13651153631026661179442),(710,827042477460455760500823244872),(711,120410617364555),(712,103365435662481),(715,3547447),(716,3547423),(717,14630469719),(719,15436791910),(721,3187015),(722,788217906391629969),(725,3350823),(726,108203325485551235583762470),(735,10604445726),(738,12765664862997775466522),(739,32989308600346),(741,1058470171944542317),(744,1058466322848080019),(747,3219787),(749,222108463186019),(750,3318099),(753,10604396574),(756,262473514573395310948597170186),(757,15436234854),(762,3514703),(768,3514711),(770,846817485871673480282282582086),(772,3514715),(774,101166882226237),(775,1196144),(782,1196152),(787,3449191),(789,64986551962798151852802192),(792,3416427),(793,127005338452137),(794,3481963),(801,119856431865872),(802,12765561280205473407007),(803,10551929453568162258970),(815,8634058129426230091926),(821,119857371389982),(823,13208413754460270772294),(827,1040449725315375251),(835,8634112156672665083962),(837,1585380328733376544),(847,12987489725870190493728),(868,13356465095208189386826),(886,8080516174183870578843),(891,8043744286519219970071),(894,70730536080009972552138919),(904,12215009334),(906,12483444794),(909,13825622094),(913,14630928474),(917,71032435529555147406688412),(919,13577348635934461657136),(925,1196174),(931,1585317101915709472),(934,936862535235526801),(937,8043618185727237677083),(945,1058470169796796570),(972,846853145309220564801958363154),(987,13892722831),(1032,1504264403250921542),(1033,196819561537571),(1034,1058466322848489614),(1038,1245296),(1042,8486484160886587252763),(1043,1058466323049865370),(1044,247715023680618510),(1046,102815746990234),(1050,86871082934302),(1051,33853022344527157685223464),(1052,3481959),(1053,113261912137782),(1056,103916399476766),(1058,1466519),(1059,1035945575932575886),(1065,990912325216297107),(1066,1504264403250921486),(1069,14020088512500382261301),(1070,1585329197415661585),(1071,103366643630231),(1075,968361891486441614),(1077,932341340871843994),(1079,14020088509751536082989),(1080,1196156),(1082,3514721),(1084,8634112154473641828406),(1085,932325396946477086),(1086,3416379),(1089,59485062437019639940397353020015870024),(1093,12214526006),(1094,14362787894),(1095,3416445),(1097,932341891634380959),(1103,102815008776282),(1104,981886980864598043),(1106,102816283861146),(1108,986406526632845459),(1112,3416411),(1115,13208413754460270542886),(1117,13651153631026661310514),(1119,8633787858466026315806),(1123,13872987473606244515896),(1124,517946396431958042),(1130,3449203),(1132,13872496542763753201720),(1134,1053962723422486682),(1138,6862832853051513225232),(1139,86869271273502),(1140,986404327542382734),(1141,13577857593823336398878),(1142,1711436585663037469),(1144,96216797241383),(1147,986406529451647123),(1149,86871888756769),(1155,927808051544481870),(1157,14020088508102268911676),(1159,13577366650333239574576),(1160,120410617782426),(1161,11437499272096421175318),(1162,13356357008817132494946),(1164,247614002861602096447494873094),(1165,8043708259925788049435),(1166,102815948423322),(1168,12765628834750780792858),(1172,1058466322915647686),(1173,102816485294234),(1175,986390583647100986),(1179,13356005721448725102666),(1180,1753200),(1181,113811198836895),(1182,8043600158136333500446),(1184,1558314196654440474),(1186,8670987648019868377263),(1187,120407194837134),(1189,1657386792527921231),(1190,12322934004626561294410),(1192,111061144649821),(1193,129207784677578),(1197,119860592615502),(1202,1585329197416046624),(1204,12322906976431257542670),(1208,1630361895557636173),(1211,13577366650333239771215),(1212,14429634643),(1223,986391685037899933),(1226,981886981401468955),(1230,10201726992),(1231,120409073991837),(1232,1657393389933232205),(1250,932333094467485841),(1253,13208386729564038815782),(1255,14020088512500852293692),(1258,1245308),(1261,12483493946),(1264,96218408689806),(1266,1035927981598785678),(1267,1044962122311000233),(1268,12214255646),(1270,96768767614991),(1276,1040428282691272873),(1280,10469965917),(1285,11437499272096421175334),(1286,11745247374),(1287,118207903088787),(1289,981902926938300506),(1291,111229809129357254522101808),(1296,13651113095330943262770),(1299,127008023109782),(1302,7600896314770914394139),(1309,986376289995923603),(1316,14362820666),(1325,1040455773099507878),(1329,10469744731),(1332,10470227996),(1333,14630977626),(1340,14631010397),(1346,86871620321313),(1347,10201260056),(1353,85771706040353),(1355,128656685768782),(1358,1053944579131293735),(1368,124806650757288),(1378,981886981669904411),(1379,118208976855191),(1385,109415461452999943349174379),(1387,123617129618052973334986786),(1391,111229809129357253850562576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1211ec42307b1 0x1e1420d8429071a 0x1d1c22a877f0f16 0x38e07480e3158a) (w 0x10f2122c2851491 0x96a124c3ad08be 0xadc1b685990bea 0xec419083988497)) (q (w 0x187c1d384410076 0xf0c1a7852b092a 0x136c22784470892 0x944124835c84b7) (w 0xac41fb803b0c22 0xf041d1425d84f6 0xcc3c34267865e 0x26c12e40338ef2))) (q (q (w 0x1f9c39c87731016 0x106c101880284d3 0x92e1da824a8407 0xa0e25384a91295) (w 0xa4e12484290479 0x155c50581ab00a9 0x21bc14985ab15ae 0x4a20d5c22b0a6e)) (q (w 0x143c0074129812e 0x9ec02883f6853b 0x25c04883a880a3 0xa1405a42a580a2) (w 0xb26181800e854f 0xb5a16ac04305f9 0x9e444142d78876 0x10fc15c84510a46)))) (q (q (q (w 0x1824010801f0c8a 0xb7e1a2862706da 0x6342c285d706bd 0x49a171c4b3007a) (w 0x10a41db42e58072 0xcc173c63f0846 0x1de41d9877f0562 0x3a410f40338f0e)) (q (w 0x11aa10fc36d0c12 0x11541fa84230852 0x1c52174c2b10cc2 0xa2422342fd8a86) (w 0x12142b0844f0556 0x2592144c0d10a6e 0xa72186c3b30736 0x10ba14ec0890136))) (q (q (w 0x1da18ac965089e 0x7dc007432188aa 0x209c1a6861c8663 0x15042148232866f) (w 0x100c174846f01aa 0xcb2119c4550262 0xb9c21242e988fe 0xddc1db42e78562)) (q (w 0xea402943098612 0x1314203803900ce 0x14e300857f0256 0x1f3a033c49107a9) (w 0xfd43c6412b86e6 0x109c3bc43478efa 0x4a601d81288693 0xc9c0c6830107bd))))) (q (q (q (q (w 0x10941ab857f05d6 0xd243c2836d044a 0x1dfc38987830ef2 0x8964a98448831b) (w 0xd2419181d100c9 0x18443bf87830f0e 0x4441b685f50562 0x1cf2032c3450c4e)) (q (w 0x59c0b5872d033a 0x974124814e8223 0x1d7438787751076 0xac430887610ece) (w 0x6b20a7c36d0bea 0x1b4a0d4c1a902ca 0x1f520d6c7ab01be 0xac402886110526))) (q (q (w 0x1e8c09887c70e42 0x38a0e8c1310fa6 0x38e15883f70c22 0x143430483930215) (w 0xdb413d83f508aa 0xa6c3be878d03ca 0x7443be877901c6 0x94417240e38032)) (q (w 0x1f1c3ea8293054a 0x184410f87d30e42 0x42e1b6857f0562 0x1eca0e8c0970032) (w 0x7443d1891b0642 0x1de20f2c0e3023e 0xb96389877d0442 0x38e00c80e303ca)))) (q (q (q (w 0x1f1c3d1825d0fa9 0x26c52481310e42 0x1d72071c0e3001e 0x7963b28761043e) (w 0x65a071c01901c6 0x246c07087210012 0xfdc0988277132a 0xd142bd811f04f6)) (q (w 0xa3c02a421f8456 0x35c19082db02ea 0x169c0e887b10f4a 0x7c19683e10b9a) (w 0x2324274816703c2 0x15ec25a80e905da 0x25c048822b068a 0x15408587a280ab))) (q (q (w 0x87c04d8097001e 0x15607184b50032 0x88406e83df0911 0x10a43a381290602) (w 0x1c4c3c5877d0ef2 0x18442bf80550efe 0x15600c82b106da 0x15406bc01903c9)) (q (w 0x108434781aa80ab 0x16bc10e81cf03b6 0x7c0178387040e 0x49c0b381c703c2) (w 0x24408f88c909d2 0x198432a8611012e 0x15ec1b6857f00b6 0x202a071c12d068a)))))) (q (q (q (q (q (w 0xec41e285390a7a 0x14a41ce81950956 0x10441e1831b047e 0x23541b685f5081a) (w 0x38c0918375068a 0x8ac04b8089096a 0xd2423b40e38496 0xa4c1d48039024e)) (q (w 0x10a4389877f0f1a 0xdb4308857f0bea 0x1e2c04b80910562 0x38e04d800f01c6) (w 0x59410481970195 0x3840968277031e 0x15ec01780370076 0x8ac1a2827b07ee))) (q (q (w 0xa4c3c640cb896a 0x63c13b822d0752 0x4b4342821d0412 0xbc01c80370076) (w 0xd1413d86110af6 0x1e2c389877f0562 0x160a01bc0e30196 0x8ac3d887b312f2)) (q (w 0x3c1a288d50ef2 0x32e01b80890136 0x7407082910369 0x9ec1fb827d04ee) (w 0x8ac1a2857b0196 0xdc3d887790e32 0x15414e8037896a 0x90402688dc8197)))) (q (q (q (w 0x106c134404d8032 0xfdc068804d001e 0x2922026c0550032 0x1094068844f0606) (w 0x154026834907ee 0x1360658037025a 0xc0c488846705e5 0x28b420d800f0482)) (q (w 0x1ec408f83f701a2 0x15401b80cb009a 0x3840d48276806f 0x1c42026c22b1226) (w 0x22400c840d07ba 0xdc00c8055111a 0x144149877480ab 0x1dcc158861100aa))) (q (q (w 0x1c3c3ae87670ec2 0x223201bc019006e 0x289c00740518186 0x15601b80890136) (w 0xdc1fb82a71329 0x8ac12240c380aa 0xbc068830f015e 0x30c01b827b07ee)) (q (w 0x223202ac12d00aa 0x30e00c8037050a 0x1b24014405580aa 0x8a419b851f069e) (w 0x18c401780d1141a 0x9ec1fb89391016 0x15401b82a707a2 0x4b4061800f0136))))) (q (q (q (q (w 0x166a02ac037050a 0x3c04d80550262 0xdc1428a490186 0x13e41978016806f) (w 0x70427b82f107b6 0x57c06380c9038a 0x2114137401780fe 0x21f40d6405580b2)) (q (w 0xffa02cc88f1162 0x209c4948a8500de 0x80407d832f04ce 0x1fe2e88369027e) (w 0x7740a184911175 0x1a410c821d06de 0x1604146814b031e 0xadc13e857b11aa))) (q (q (w 0x4fc08f822b068a 0x3c00c80150136 0xdc0028a49000a 0x119c21540c3825a) (w 0x4b402182d5141a 0x20401b40c78186 0x124448a86948103 0x147c215807f089a)) (q (w 0x2fc0a38183069a 0x20406381430166 0xdc08f83d10c62 0x12fc10a407f8186) (w 0x63c06682770636 0x15ec021821d0412 0x106c0ee4081868a 0x5404d811f0102)))) (q (q (q (w 0xdc002800f0032 0x1fe03f80c3025a 0x8e417f826b048d 0x85c0cd8243062e) (w 0xa6c021821d0412 0x2a1400b88fa8103 0xa6c11880550102 0x4fc08f812d00fe)) (q (w 0x21a00bc0c3006e 0xaac49c80b70916 0x26c52d818f04ee 0x156002800f002a) (w 0x9dc146818f00d1 0x16041a2857b04fa 0x10541924069856e 0x12a422683c30986))) (q (q (w 0x139c271834f06a6 0x18c404d8169055e 0x38407280d107a2 0x50c487818280ff) (w 0x206106821d0aa2 0xabc248807f0975 0xd142bd801300aa 0x1400783d10c62)) (q (w 0xa343064055802a 0x71c0f982b500ff 0xbc1048207031e 0x15ec04d813f1052) (w 0x3c15b8581068a 0x2ce00c8015000a 0x4fc04d805500d1 0xac431f80810166))))))) (q (q (q (q (q (q (w 0x6400a8005001e 0x4b4009811f002e 0x2cc074859b006e 0x4c158863f0102) (w 0xdc002800f023e 0xe8202ac12d002e 0x146403a806f0192 0x9dc0f98223051a)) (q (w 0x8c40c783450af6 0x26c09f80550686 0x140078019002a 0x292400b80c3006e) (w 0x112a00bc037000a 0xd3c295890b0786 0x7f449b82af055a 0xde068876b10f2))) (q (q (w 0xdc02ac0c11119 0xac4330876f0052 0xf44318834511aa 0x643ba8017093a) (w 0x7f40e389e4806f 0x1dbc3b5812d0052 0x15401780170032 0x15fc3ba8037024e)) (q (w 0x5c00c849d06da 0x96426681ba806f 0x14ac293830500c2 0xd1446a86270566) (w 0x15604482b70b02 0x100c22a8077001d 0xdc3b287530eea 0xa243fa40378032)))) (q (q (q (w 0x198400b87f709f6 0x1861a288d50562 0x14ac29383eb0799 0x17f4030849300df) (w 0x235404d809704a2 0x8ac07080e9068a 0x72412640618222 0x124c293825709fa)) (q (w 0x9dc00483a7009a 0x444030827b1226 0x3941a288d50af6 0x8ac288822b01c2) (w 0x13600b834511aa 0xfea030c0170fe9 0x112422784250772 0x67427284a5069e))) (q (q (w 0xf4431882b10cc2 0xe04247407589f6 0x1d415782ad0392 0x38407283450af6) (w 0x2dc06884190836 0x18449c80290222 0x134060800f0836 0xdc014849d0032)) (q (w 0xd04272404d802e 0xeec2128965055a 0x198430885ef08b6 0x1f1c1e886310562) (w 0x22dc4ca406189f6 0x25c0c9827b0016 0x13ec265806104a2 0x20944508ac50e42))))) (q (q (q (q (w 0xa407480e5009a 0xd1431382b10c7e 0x33a026c017006e 0x15cc3fa853709aa) (w 0x1fc43eb87f7059e 0x42fc806f0926 0x7840b381cb07be 0x304274822b1192)) (q (w 0xac432a80190862 0x186007834511aa 0x1d63e583210fed 0x72c29384ab00a9) (w 0x8ac464849303c2 0x25c1a288d509d2 0x217401e405587ee 0xea42c3845b12ca))) (q (q (w 0x7c272403d870e 0x132c3e3803d0042 0x18fc30884fb0642 0x49c1e886310562) (w 0xf1203bc36d0afe 0x10a421183cf05d2 0x1f543f5846f1016 0xa4088805500ee)) (q (w 0xdb42bf86470c12 0x1561fb80970122 0x15440283210f9d 0x24404b806100ea) (w 0x13432383f7001e 0xdb42bf8029093a 0x167a01bc017006e 0x5c01b804d800a)))) (q (q (q (w 0x7241a783f280ab 0x5941e18381089a 0x124c0a5852b0a4e 0x54002800f0456) (w 0x38407280d10032 0x1ec417d874c80c3 0xc8c1e9841b03ba 0x14007811f0636)) (q (w 0xb3c2a2408181a2 0x106c3288471010e 0x1e642ee848b082a 0x54007809b0102) (w 0x384074836d0c02 0xd142bd88d500c2 0x2da030c019000a 0x18449c4081800a))) (q (q (w 0x4b4014849d0102 0x15400b8037000a 0x18620d899480ab 0xdc002800f00aa) (w 0x1a4c10e80b280ab 0x2324478814a8103 0x20a401783450af6 0x2b7c34d40878136)) (q (w 0x18fc059820d043a 0x1540a380810562 0xde00b812d006e 0xda43d4825b12c9) (w 0x3441e4822b044a 0x1ca43eb80e101ca 0x17d415886110fe2 0x1fdc1a288d506da)))))) (q (q (q (q (q (w 0xc6418a87a880ab 0xac430887f5016a 0x1fc40688055002e 0x5c41280190ed6) (w 0xa2c1cb4055806e 0x224091830710aa 0x2061a7836d0bea 0x27842a8872f03b5)) (q (w 0x9dc017818f08da 0x16c31f808104f6 0x71c11583450af6 0x1e9420c803c8103) (w 0x25340b280090f66 0x20400784830296 0x184402a80e101ca 0xdb42fa857f00b6))) (q (q (w 0x6941c183450af6 0x3441128369069e 0x20601b80170792 0x1eb415282931005) (w 0x20439887df100a 0x34401b822506d2 0x16c30883c901ca 0xf0c0f74081802e)) (q (w 0x29ac2c18ac70167 0xdc0d28383132a 0x5c1a288d50792 0x3a40408ac50456) (w 0x1064004803c8187 0x30c00784830296 0x228456287210f8e 0x38407280e90102)))) (q (q (q (w 0xdb42bf805b0c22 0xf2004c3450af6 0x215401d8811067a 0x8941a783690ec2) (w 0x1c3c3b787530eea 0x18442fa80090ece 0x641e4805b06da 0x3940688037002e)) (q (w 0x314052400981c2 0x224227827b08ae 0xee18c850f0606 0x26c20d83370409) (w 0xee00b803b001e 0x125c21484231105 0x189c08582510c42 0x3a43e38721068a))) (q (q (w 0xac431f84c91342 0x9ec00588b6807b 0xd1431380970326 0x9441ae803c8017) (w 0x265426489a10016 0x228456287210f8e 0x3a406884db0076 0x24158863f00aa)) (q (w 0x1d4a01dc019006e 0x64004803b00a2 0xee418484248013 0x7c0f080f28077) (w 0x13a4464809102ce 0xc2c04e401f800e 0x268421182950852 0x1dcc26b84c911b2))))) (q (q (q (q (w 0xf600c870f0ece 0xf4200840b029d 0xae42e3805f05a2 0x6941c18775038e) (w 0x16c32a863f0792 0x7c3b7876b000e 0xfdc1b6857f024e 0xdc26d8009002e)) (q (w 0x26c445403d8032 0xfdc044850f001e 0xf60048019007a 0x1192028c3210ee9) (w 0x14542288429041e 0xef4195885d0a36 0x13241c882df05c6 0x18fc308877301ae))) (q (q (w 0x1d9c3b5800700b6 0x7c3b2846f0e1e 0xfdc1b6857f024e 0x15600c84db002e) (w 0x154049823b0379 0x1d9c387876f0eca 0x49c003801f0ed6 0x641b683f70afe)) (q (w 0x2401b84db002e 0x19c25b401f807a 0x1044391831b073e 0x2243e981b10992) (w 0x15419084d880ab 0xfdc04483450c4e 0x8cc402405580ea 0x1543ef87cf1006)))) (q (q (q (w 0xf426d809b001e 0x5c01b801f07ee 0x144007401f8012 0x1d943b9841b0032) (w 0xf40048019003e 0x7e0b5821a8013 0x20a004c0090259 0x23ec0d18163005a)) (q (w 0x4fc10c821d09de 0x6400a813f00d2 0x344043402d834a 0x26c08f8367005a) (w 0x5140a38005001e 0x6400a822b0792 0x2840ff402d825a 0xdb42fa8005001e))) (q (q (w 0x1400785031272 0xd3405f403d8242 0xf418788270086 0x14c034403d81a2) (w 0x7743d8821d0646 0x26c09f811f0e72 0x6400a8005001e 0x3c026841b06da)) (q (w 0xda4423404d800a 0xf4414802f009a 0x54002800f0136 0x2401684310032) (w 0xb60968037002e 0x140168061001d 0x1fc0f9402d8012 0x8240e3818f0b8e)))))))) (q (q (q (q (q (q (q (w 0xde1a2857b040e 0x77401ec0050169 0x4fc08f8037043a 0x3c04d8829005e) (w 0x4b400c8015000a 0x9da004c009005a 0xd142bd827b13da 0xe7419e845c802b)) (q (w 0x6341a4896501e2 0xac4308877f0ef2 0x48c3c3836d0bea 0x1d7404880970752) (w 0x1c4c3c286870046 0x272c19f8328805b 0x1363c28783099e 0x10dc0bb81cd0945))) (q (q (w 0x149c295806f00ae 0xb41c8804d04ea 0x41f085f90bca 0x1dfc04d80970122) (w 0x189c3ae87830e26 0x1a1c011834511aa 0x8b40f140018f0a 0xd3c29584a309c2)) (q (w 0x113c22384490786 0x1de40c689650efa 0x235415886110eba 0x1e1c1e88631068a) (w 0x6413d812f0d0e 0x5c00487830f0a 0x217419f845c805b 0xea407884cf1396)))) (q (q (q (w 0x7ac116818f0966 0x1c4c3bf8431015e 0xd1431382b10c22 0x4bc01786870046) (w 0xe443c1878504f6 0x9842148252809b 0x2174195843308a2 0x37432884b307be)) (q (w 0xe44026877d081e 0x413d812f005a 0x1c4c3bf86870046 0x18443c2875d0f06) (w 0x641a288d50562 0x3440048787002e 0x1e2c265823c8003 0x1e0c3bf878d09f6))) (q (q (w 0x7541b88009002e 0x39c1d482e50cbe 0x244007877d0362 0x22404d8097053a) (w 0x18fc3c2875d0e26 0x243c380190562 0x194164402d8002 0x2594186844f0efa)) (q (w 0x1844389877f0ef2 0xdb42fa857f0562 0x842026c0d10f0e 0x14600b8009093a) (w 0x12cc1dc800b07f5 0xcac1fa84550996 0x198431f861109f6 0x1df406e878d0562))))) (q (q (q (q (w 0x74026839100a2 0x1dfc000802d04f6 0x643ae87830e26 0x243c38785002e) (w 0x2a740fd84ce8003 0x191c00783f70112 0x4093802f0eba 0x64004836d0afe)) (q (w 0x1dc3c6402d802e 0x244007802d0182 0x41fb8647012e 0x12743ae87830e26) (w 0x641b6857f0f0a 0x4b40048787002e 0xb601e878a8003 0x4ca000c0090002))) (q (q (w 0xc82028c4130636 0x90400f877d01ce 0xd1431380510972 0x154073877c803f) (w 0xfbc1ec850f0752 0x268400f827311b2 0x1e2c3c684290992 0x26c04b8091001e)) (q (w 0x1e0c389877f0112 0x1e1c00084db0eba 0x2415886550c7e 0x70a00fc0170032) (w 0x3743c5800b0852 0x741c8830f0efa 0x9ec068804d005e 0xac4308801f07ee)))) (q (q (q (w 0x1e0c389877f0f0e 0x2400c875d002e 0x7e004802d0002 0x1363be82fd0d9d) (w 0x1e0c3c581fb116d 0x2241a286270f0e 0x243ae809b001e 0xca028c0170032)) (q (w 0xce1d4878b0526 0xee158863f0075 0x1c4c06980e70099 0x82410e8684809b) (w 0x49c017803100a7 0xf141ec832d009a 0x10a41f785370076 0x1c4c3bf878b118e))) (q (q (w 0x1e1c00f84db0f06 0xdb42bf82b10caa 0x26c0078097002e 0x9cc0c78001025a) (w 0x64004875d00a2 0x49c01288548063 0xdd41b040258072 0x1844091830d10aa)) (q (w 0x15fc2fa80250562 0xbc029403986da 0x17b401c8127021e 0xc43bc8025070e) (w 0x2440968051031e 0x1d74389877f012e 0x15fc3c3800109b6 0x64004836d0bea)))))) (q (q (q (q (q (w 0x12cc005878a804b 0x1e0c389878d0656 0xc3c3be80dd0c22 0xe44000802f01a2) (w 0xac413d83f7003a 0x243ae80170f0e 0xca005c0250032 0x1a1410e8015045a)) (q (w 0x1de42398129025a 0xfdc13d801d0016 0x1e0c389877f004a 0x7c00084db0eba) (w 0xdb42bf82b10c22 0xb400b80190012 0x1643d940018012 0xf240f840098f46))) (q (q (w 0xc3c43d8043069a 0x4e2005c369104e 0x5600086f111ca 0x2ca005c2a70015) (w 0x17a42f183630146 0x106c21183b9001e 0x1be42df80ed07ea 0x3441c884db0016)) (q (w 0x2e38487070df6 0xa9c24e851f0bc5 0x235415886610512 0xea200bc707068a) (w 0xf64138827d001a 0x15042a983b90556 0x3ac07683f51216 0x5c37c866b0316)))) (q (q (q (w 0x10a4005870106a2 0x1ba438387030e12 0x34400a89c50df6 0xadc2cb83910002) (w 0x2e02582b10cc2 0x5b41d580350155 0x8240ec881500d6 0x40968043043a)) (q (w 0x1744118400d86d2 0x21ea006c00d0426 0x3c1d281ef0146 0x106c1a783ab0786) (w 0x19ac4a083f501aa 0x1be438385bf0e12 0x2c1b686090002 0x156c4ed400d801a))) (q (q (w 0x87401b40159492 0x5600a8017825a 0x84c04480410016 0x1244286400d801a) (w 0x67405580350666 0xeac1e082fb1192 0x8741038ad3038e 0xf4431880190086)) (q (w 0x438487030de2 0x43848351025a 0x7600680290016 0x27140448017125d) (w 0x2c00e82130082 0xe942ae887a803b 0x106c1a783ab001e 0x25041fa853511ce))))) (q (q (q (q (w 0x1c1c38187090316 0x7e1b686090df2 0x84c02080890029 0x34014801d003e) (w 0x4b2005c0010016 0xcac34d400d9276 0x166c05b89390836 0x172a00ac36d10ea)) (q (w 0x220c05d85150922 0x3c14286ff0992 0x106c214842308be 0x20d43818709084a) (w 0x18fc1c886fb0e0e 0x341a286270562 0x1c2200ec0010016 0x1be433e87030656))) (q (q (w 0x21d4000800d003f 0x27a400e800b06da 0x252a005c0010032 0x1324147829107fa) (w 0x1c2438383e50852 0x18fc32a842507da 0x1bfc381805b06b2 0x437486f10dea)) (q (w 0x109414c8550803b 0x22a4118402588ae 0x8c451d83a08063 0x7401ac0310067) (w 0xd6449e401d8016 0xe600080378032 0x9401dc53f14f1 0x7401c812d004b)))) (q (q (q (w 0xd241a340418016 0xfc06d8a0c8087 0x1040078039002a 0x56096800b003a) (w 0x239c22085db0a4d 0x10a421288d50e12 0x1c1c1ac822b068a 0x12d400086fb0de2)) (q (w 0xe64978136803b 0xfe09b81010461 0x113c01f88530461 0x21d4018800f0406) (w 0x5426d801d06da 0x283c20b40158016 0xec118868b015a 0x298a00ec36d10ea))) (q (q (w 0x1a7c535868b02fe 0x7401b4031814e 0x7600a80010016 0xfe101841b08f1) (w 0x292401f805b0c21 0x2c00a801d001e 0x1b5c169838a802b 0x4dc18f80d114f2)) (q (w 0x1f4c3ea8a130e46 0x1061ee811c803b 0xf6429d84fd0af1 0x25c429383ed1296) (w 0x2594264842909a2 0x1c0c383822b117e 0x1ba437886f50dfe 0x18fc1b688750df6))))))) (q (q (q (q (q (q (w 0xd1446a86270562 0xe2025c3d10c62 0x219a01cc9db014e 0xd244ed8969005e) (w 0x2882026c77d0ef2 0x1463d487b1120e 0x21c42f584c912ed 0x144158863f0c3a)) (q (w 0x14441a288d50456 0x235445480390456 0x4014804b068a 0x280401789468073) (w 0xecc20d859f0902 0x80c115851100a2 0x17d401c800f1492 0xd1446a836d10ea))) (q (q (w 0xe600080290096 0x144029c03b12c9 0x10c007822b0a22 0x40258039007e) (w 0x23541b688750052 0xe600a800b068a 0x2924026892f082d 0x10e00086f113b6)) (q (w 0xa0417585a30b19 0x1bec1b685f50df2 0x12c02085e28097 0x1c1c4b284290b7e) (w 0x21d437a870306b2 0x10620084b506da 0x93c4ad81190d5d 0x1ecc0a8826d085a)))) (q (q (q (w 0xa7a025c7ad0f62 0x248400e404d9152 0xc409b80d10076 0x4020804b009a) (w 0x198443a86090582 0xe4021822b0562 0x54014836d0bea 0x63c52d401d8016)) (q (w 0xecc141809504ee 0x165c1b685f50222 0x24e4158863f056e 0x74007820303fe) (w 0xb0401480430456 0x2c1b688750bea 0x1be200ac039002a 0x21d422a800f062a))) (q (q (w 0xdb421282e70836 0x136c0d086ff0df6 0x41ac87030dea 0x400a800b0e0e) (w 0x3a018c035003b 0x74018803f004a 0x4b4005836d10ea 0x3044548172803b)) (q (w 0x216c4378178804b 0x13ec26a854f0882 0x1c24475842912ca 0x1bc437a87030e0e) (w 0xdb443a86fb0dd2 0xc615886610c7e 0xd600583110e35 0x3dc0d7831d0c09))))) (q (q (q (q (w 0x28044bb84c10492 0x106c49c8415016e 0x18fc1b688750c02 0x3c101844f0562) (w 0x21d40188035004a 0xa4000801906da 0x5600a801d0016 0x241fa81530aa1)) (q (w 0xf443bc87b30f46 0xdb443a80528013 0x20742228940804b 0x9440287cf06ae) (w 0x21d401f800f0012 0x41b680310c12 0x86409640098052 0x2c00a8008804b))) (q (q (w 0x400c89e9003a 0x1c241b285be8013 0x1c0c1b688750012 0x12bc4ea400b8002) (w 0x541de899c802b 0x56c0aa881d14d2 0x26004800b02b2 0x14ac1e1858f0945)) (q (w 0x1a32005c34511aa 0x5634e867b01be 0x4b200ec2090259 0x27e409640318366) (w 0xe64a2812c806b 0x4b201dc2550259 0x1bf4096404184ca 0x12e376812c8087)))) (q (q (q (w 0x4b2026c5a50259 0x1cac096405385ee 0x15e3b1812c80ab 0x4b202cc8930259) (w 0x279c096405b90d6 0x1860df812c80bf 0x4b2032c0db0259 0x137409640678aca)) (q (w 0x1ae086812c80d3 0x4b2037c1990259 0x1b4096407f811a 0x206285812c80db) (w 0x4b2027c04f0259 0x18cc09640838226 0x236002800e810f 0x24000803d0e0d))) (q (q (w 0x2409f800c812b 0x1c439d409b812a 0x120401781390276 0x8c204ec08d027e) (w 0x1ec2032c09500ca 0x154404e40a3807a 0x17d404a80a300ca 0x140c04d800906da)) (q (w 0x4e2032c009011a 0x1de4050802f125e 0x5a04ec7830f0e 0x14bc068813b0112) (w 0xc4c0bd4017809a 0x27400b8a9301ee 0x14188836d0bea 0x254032800d011a)))))) (q (q (q (q (q (w 0x7a2026c009027e 0x34026809d8836 0x254004808d027e 0xb4004404d80ca) (w 0x1409f8032805b 0xce04a80090052 0x4fc26d831105f1 0x13404a809b0066)) (q (w 0x127c24340338012 0xbe2032c68d0d36 0x13420e8a8707e2 0x136004808d012a) (w 0x158c04f807d00c9 0x29e40a682d30742 0x2dc118804d049e 0x2400282b10cc2))) (q (q (w 0xa4019802d012a 0x53400b801480cb 0x25409f804d049e 0x16041588661005a) (w 0x1941e888b1056e 0x27a2004c0090066 0x600480190002 0x2625584a50a4d)) (q (w 0x33200ac0490fe1 0x140441b40178672 0xce1548000805b 0x423e82970bc5) (w 0x41e480688093 0x940258066809b 0x75c0ae854b1562 0x12e026800100d2)))) (q (q (q (w 0x25941ca82ef08b9 0x113c1a7814880cb 0x1fdc27d848509ca 0x144400584930fea) (w 0x18d407e80ef0446 0x41a288d506fe 0xd3c47b816e8017 0x40e384930946)) (q (w 0x1fdc27d808480fb 0x7f4405407d80fa 0x1f405a40858fea 0x2c203ec1c7010a) (w 0x89c27f850104f2 0x54288824d09a2 0x1dbc3f88803100a 0xa4005824f00fa))) (q (q (w 0xd1446a837f1072 0x50408b400b838e 0x1c2439e806480fb 0x128c33784a90eea) (w 0x124c12681fd0976 0xadc2cc82b10c22 0x10a41bf86351072 0x1fdc0c887a880cb)) (q (w 0xbba032c065012b 0xa4c25784a30726 0x1eb43818805002a 0x1943b787310fbe) (w 0xadc2cc82b10c22 0x216042880280cb 0x285a03ec07d11f5 0x82c01587b7041a))))) (q (q (q (q (w 0x93a015c5ad031e 0x79c47682cd131e 0xac3fb84fb0a6e 0x183a04dc00100da) (w 0x198431f809b0036 0x41bf88390562 0x26e4cf80008037 0x9ec02e80230399)) (q (w 0x77c031802f024e 0x145c0c78011041a 0x13242d6866f11d6 0x1664158863f0926) (w 0xcc1bf8839056e 0x2008c065012a 0x108c016402380fa 0x10a4268822711da))) (q (q (w 0x5428884f50492 0x1dbc3d687f1100a 0xac433086110022 0xd1446a837f1072) (w 0x200c50089648023 0x93c01180110f62 0x1844014801b0136 0x2e025800b0562)) (q (w 0x200dc2350001 0xb74000402d846e 0x1760eb80008067 0x2031c2a10001) (w 0x3f4000407d820a 0x26e0818000812b 0x204fc2bd0001 0x3fc00040a181ea)))) (q (q (q (w 0x29e17080008147 0x2055c0f90001 0xb1c00040ad858a 0x2c61658000815f) (w 0x2059c2c30001 0xaec00040b78302 0x30615f8000817f 0x2061c89f0001)) (q (w 0x247400040c5850e 0xe601c8000818f 0x2064c85f0001 0x10400040cb820e) (w 0x33e42080008083 0x2069c1570001 0x11d400040d589d6 0x15602a800081af))) (q (q (w 0x206dc3550001 0x20b4000405780ae 0x37e452800081bb 0x2054c0a90001) (w 0x11f400040e182ba 0x396298800081c7 0x2073c5330001 0x19c00040e98a96)) (q (w 0x1a6034800080cf 0x2035c06b0001 0x1bc0004027804e 0x3ae495800080df) (w 0x203fc07f0001 0x4d4000406d80da 0x3be24c800081db 0x2078c1a70001))))))))) (q (q (q (q (q (q (q (w 0x20c000404f809e 0xc601880528003 0x5ba029c0a701a9 0xcd440540838a3e) (w 0x127404140f38ffa 0x5f2041c00b0096 0x1b207ac4d304c6 0x127407a800f0836)) (q (w 0x3de041800b0096 0x2c025849d01e9 0x3d620d806e8097 0x34404a864703f1) (w 0xadc446859901ea 0x20c07b804b001e 0x20e011824e8097 0x2e025800b00a6))) (q (q (w 0x8a025c7b711f5 0x6400540238212 0x10a421180d88017 0x273c39e87d50fd6) (w 0x33c0538a79049e 0x14e1588661059a 0x5bc064807b03dd 0x2bc0e38029010a)) (q (w 0x21402983c900d2 0x1a40e3800b0052 0x9b434e40958792 0x2e43fb40c98c86) (w 0x2e650b80c90f96 0x1f2c3fb84fb0869 0x4c20d80848193 0x1a40e38095011a)))) (q (q (q (w 0x9fc3fb40958792 0x108c1be84fb077e 0x1444b284290876 0xac430885110012) (w 0xd1446a837f0c6a 0x58434f4009810a 0xac064405182be 0x88c16680b28057)) (q (w 0x13d4288880509e2 0x1a4014802b0f9e 0xd1446a806f0792 0x18fc330837f1072) (w 0x37412740b38562 0x1bc1e480690022 0xf240348029007a 0x2c04a80b300de))) (q (q (w 0x25604884b280df 0x3c00b85131115 0x3bc0b780cf01ca 0x1bc02e849d0016) (w 0x12a059c2b70b32 0x1740778017014e 0x1bc00580b3000a 0x3140b880b08097)) (q (w 0x12e037804b0167 0x20ec3b283f50ee9 0x326072816e818b 0x1274037803f001e) (w 0x2c02e82b10c22 0xf40f440d98096 0x2c02e80d9011a 0x12e03780b30096))))) (q (q (q (q (w 0xbc249811b0199 0xadc2cc812700ea 0x62a037c37f1072 0x1bc00740b391ce) (w 0x24e2037c0b30836 0x1c0c3e788050642 0x71c014808500de 0x12c068800b00ba)) (q (w 0x127406480b480df 0x252059c06f00ba 0xfdc1ad832b000e 0x3cc40587d3024e) (w 0x2cc39c87070ee6 0x18440e383910052 0x6dc1bf86350562 0x17415b859900de))) (q (q (w 0x1e005804b01a2 0x17401e807f002d 0x160058007000a 0x12f404b83e91231) (w 0x191c13c852504ea 0x144400a83f708de 0x1c0c3e7876f09ea 0xa401587df0fe2)) (q (w 0xadc2cc839101a2 0x20e4158863f00da 0x1341a288d506fe 0x1e005804b000a) (w 0xbc3db8127003d 0x5607480e10062 0x5200fc0630159 0xadc15885990c22)))) (q (q (q (w 0x12c068800b000e 0xac0c14007800a 0x3b431f883909be 0xa405382b106fe) (w 0x4fc1e48069049e 0x23ea00ac06d0046 0x1a403587b701ae 0x27c07484a08057)) (q (w 0x54015849d003e 0x12c0058005000e 0x97c2d687ce800b 0x2a5c004807504ea) (w 0xb5c1fb8065001e 0xdc04280c5007e 0x184402580d10052 0x20e41b686090562))) (q (q (w 0x14005837f0c6a 0x4aa003c05d038e 0x3b410684df0172 0x4412780a700a2) (w 0xac4330863f0c22 0x1ec423c89648013 0xa401b80091006 0x1c158861101a2)) (q (w 0x12c00283c90072 0xbc03540078016 0xadc2cc8037024e 0x1402580d10016) (w 0x1ecc283838e8013 0x132440980770faa 0xdfc41c836d0c12 0x461fb80970122)))))) (q (q (q (q (q (w 0x4439c80771015 0x461fb80970122 0x443fe80790f99 0x31401f800f00ea) (w 0xac430881b7006e 0x34400580070012 0x1fa003c0050096 0x23404e806b007a)) (q (w 0x160058005000e 0xfdc30485c50ded 0xd72003c00f06da 0x26438783a908de) (w 0x49c01086f70126 0x3c00381250c8e 0x23541eb82b70b32 0xf2401c4007868a))) (q (q (w 0x1600c80048013 0x16a005c09b00ad 0x14078809b0676 0x5620d807e8023) (w 0x4446e831311d2 0x3c4005809b001e 0x162005c0050792 0xf2402e800903ea)) (q (w 0x4608a80168013 0x14078800b0012 0x184401f800e802f 0x5c00fc0f10562) (w 0x4200bc0050016 0xf1c0f6401181e2 0x3c2cd841b0916 0x2400b80110026)))) (q (q (q (w 0x26002800b01e2 0xf4c1ea834d02f5 0x1404d8067093a 0x454035400b8012) (w 0x5cc01c4017800a 0x1403380a3002e 0x2c008800b0012 0x14005801f000a)) (q (w 0x3c00a81388013 0x14004813f01e2 0x30c05e871a8023 0xe3c05180d101a6) (w 0x29e4068836d0c12 0x3400080130142 0x2840518a930a5e 0x2409f800b0022))) (q (q (w 0x5ba000c019000a 0x12b2002c05d027a 0x1c2437a86f906a2 0x79c3b740098e02) (w 0x2e3b9876d0eea 0x67c012802f0039 0x33c00582d90906 0x2e16680b70066)) (q (w 0x6e4007857f015e 0x361b680db0582 0x4601180df049d 0x1fa006c001001a) (w 0xbd4021801d054e 0x9c05780db01ce 0x2dc006816f0002 0x204029807e801b))))) (q (q (q (q (w 0xb64007819f000a 0xb0405b80330016 0x15fc05780290002 0x4406d800d06da) (w 0x25444b281b6800b 0x21d431a834f0976 0x8c1b6837f0946 0x128412780290922)) (q (w 0x1406d80e701be 0x1605881c7001a 0xbc3db84830175 0x67c02f8081098e) (w 0x140b7801b05b2 0x40dc800f016e 0x1741b6857f0582 0xf1c22387648017))) (q (q (w 0x9b42c1844f0786 0x1dcc3b7876d0eea 0xd14005866111aa 0x3c00282230562) (w 0x17416080010372 0xdb443a803e8017 0x1644206808e801b 0x74017804704f6)) (q (w 0xb64004819f004a 0x1ec00d807311ba 0x1740e3800b02de 0x400280bf016e) (w 0xbfa004c00500c6 0xb640cf80250a5a 0x2dc000816f0036 0xb04031400b817e)))) (q (q (q (w 0x174004813f0016 0x3840014009800a 0x404380eb01c6 0x10f40288a788007) (w 0x24001400b8aa2 0x4e00480c68023 0xb40098087045d 0x40048011000a)) (q (w 0x21c17a8040800b 0x1c1c0fb87728013 0x1c2422c808a8023 0x93c00380138df2) (w 0x3c0b780ab00fa 0x17416080010372 0x5ba003c00501a2 0x283a00bc00500fa))) (q (q (w 0x6e002816f00e2 0x6c00781d30885 0xdb42bf8609002e 0x17400280d1000e) (w 0x5bc0558082800f 0x42003c005000e 0x5bc33b800f0836 0x46000800501a2)) (q (w 0x6c00780170019 0x30406a400d8022 0x1c0068083000a 0xda403e8188800f) (w 0x460558230801b 0x34008800900a9 0x3600380050002 0x1403e82f90001))))))) (q (q (q (q (w 0x11402380a8802f 0xcc558401b806a 0x6c00b803901c2 0x32c0008007001a) (w 0x1400b80070022 0x1c4419885e2801b 0x122008c2c10372 0x1f41b6857f014a)) (q (w 0x4200bc007000a 0x1212008c0d10156 0x1dd43b284fb08b2 0x4c0fb876f0eda) (w 0x6e40078011049e 0x14068800100da 0x5c00682c1000e 0x1a7c151862a8023))) (q (q (w 0x21d426f803b0016 0x2e017808906da 0x4e00080ab05f1 0xbc0c280610015) (w 0xfdc0e98127001e 0x1c00280d10002 0x18242bf80170582 0x2e006801106da)) (q (w 0x1c2405e80130d89 0x2c38086f90dea 0x34400680170022 0x4c041400b800a) (w 0x2b2002c0050016 0x3a40708009045e 0x14004c001010e 0x72002c019000e)))) (q (q (w 0xb640cf8025002a 0x3c40078001016e 0xc0044007800a 0x13c0734003800e) (w 0x140008003030e 0xc05182f88007 0xc80050002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h44 h48 h55 h59 h61 h67 h69 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457765 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4162 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,Z2170,Z3722⟩,⟨Z491,Z1381,(R u63 Z2399 63),(R Z3900 u23 23)⟩,⟨Z657,(R u34 (R u1 Z1663 1) 34),Z2762,Z3976⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3339,Z4058⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1225 96),(R u44 Z2233 44),Z3774⟩,⟨Z541,Z1428,(R Z2539 u97 97),Z3919⟩,⟨Z726,Z1753,Z2922,Z3997⟩,⟨(R Z964 u67 67),Z1997,Z3493,Z4103⟩⟩,⟨⟨Z335,Z1280,Z2307,Z3827⟩,⟨Z599,Z1490,(R (R Z2641 u119 119) u123 123),(R Z3938 u124 124)⟩,⟨(R u48 Z781 48),(R u44 (R u34 Z1810 34) 44),Z2977,(R Z4017 u23 23)⟩,⟨(R u82 Z1010 82),Z2044,Z3578,Z4121⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1322 82),(R u48 Z2344 48),Z3873⟩,⟨Z630,(R u96 Z1529 96),(R (R Z2721 u55 55) u61 61),(R Z3957 u120 120)⟩,⟨(R u96 Z817 96),Z1877,(R (R Z3199 u61 61) u64 64),Z4038⟩,⟨(R u18 Z1081 18),Z2109,Z3641,(R Z4146 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4166 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1180 u95 95) u119 119),Z2211,Z3739⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R u48 (R u44 Z2446 44) 48),Z3906⟩,⟨Z671,(R u34 Z1719 34),Z2778,(R Z3980 u126 126)⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z3424,Z4062⟩⟩,⟨⟨Z287,Z1242,(R u48 (R u44 Z2240 44) 48),Z3789⟩,⟨Z548,Z1447,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z749,Z1768,(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),Z3505,Z4108⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1287,(R (R Z2326 u111 111) u125 125),Z3831⟩,⟨(R Z614 u108 108),(R (R Z1497 u95 95) u125 125),Z2652,Z3942⟩,⟨Z788,(R u98 Z1829 98),Z3001,(R Z4023 u23 23)⟩,⟨Z1032,Z2077,Z3595,Z4126⟩⟩,⟨⟨(R u65 Z434 65),(R u82 Z1329 82),Z2364,Z3878⟩,⟨Z634,(R Z1551 u126 126),Z2732,Z3961⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4043⟩,⟨(R u18 Z1094 18),(R u44 (R u34 Z2119 34) 44),Z3661,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1201,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3758⟩,⟨Z524,Z1403,Z2488,Z3911⟩,⟨Z703,(R u98 Z1737 98),Z2872,Z3984⟩,⟨Z926,Z1958,Z3462,Z4081⟩⟩,⟨⟨Z302,Z1262,Z2276,Z3803⟩,⟨Z557,(R Z1469 u61 61),(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨Z755,Z1780,(R (R Z2961 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u18 Z985 18),(R u48 Z2016 48),Z3524,(R Z4112 u124 124)⟩⟩,⟨⟨Z391,(R u18 Z1296 18),(R u48 Z2330 48),Z3848⟩,⟨Z618,Z1509,Z2656,Z3947⟩,⟨Z804,Z1854,Z3086,(R Z4028 u23 23)⟩,⟨Z1051,Z2089,Z3602,Z4130⟩⟩,⟨⟨(R u65 Z443 65),Z1341,(R (R Z2381 u112 112) u126 126),Z3883⟩,⟨Z643,(R u128 (R u96 Z1645 96) 128),(R (R Z2747 u119 119) u125 125),Z3965⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z3321,Z4047⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3680,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1213 96),(R u48 (R u44 Z2228 44) 48),Z3763⟩,⟨Z530,(R u96 Z1421 96),Z2513,Z3915⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2883 u55 55) u64 64),Z3993⟩,⟨Z948,Z1980,Z3467,Z4093⟩⟩,⟨⟨Z315,Z1271,(R Z2297 u61 61),Z3813⟩,⟨(R Z564 u67 67),(R Z1473 u61 61),(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1796 u67 67) u97 97),Z2968,(R Z4013 u124 124)⟩,⟨(R u82 Z1000 82),(R u48 Z2025 48),Z3547,Z4117⟩⟩,⟨⟨Z405,(R u18 Z1306 18),Z2339,Z3861⟩,⟨Z622,(R Z1521 u32 32),(R (R Z2699 u120 120) u124 124),Z3953⟩,⟨(R u96 Z809 96),Z1867,Z3194,(R (R Z4032 u23 23) u124 124)⟩,⟨(R Z1070 u69 69),Z2100,Z3632,Z4142⟩⟩,⟨⟨(R u65 Z450 65),(R Z1364 u59 59),(R u63 (R u48 Z2392 48) 63),Z3895⟩,⟨Z650,(R u128 (R u96 Z1650 96) 128),Z2753,Z3971⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1917 34),Z3328,Z4053⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3703,(R Z4158 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4163 u120 120) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1176 u95 95),(R u44 Z2174 44),Z3733⟩,⟨Z497,(R Z1388 u95 95),(R u63 Z2401 63),Z3901⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),Z2767,(R Z3977 u120 120)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z3341,Z4059⟩⟩,⟨⟨(R u1 Z211 1),Z1235,(R u48 (R u44 Z2235 44) 48),Z3784⟩,⟨Z542,(R u96 Z1432 96),Z2541,Z3920⟩,⟨Z735,Z1763,Z2932,Z3998⟩,⟨(R Z967 u67 67),(R (R Z2005 u111 111) u119 119),Z3495,Z4104⟩⟩,⟨⟨Z336,Z1282,Z2309,Z3828⟩,⟨Z605,(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),(R Z3939 u126 126)⟩,⟨Z782,(R u34 Z1811 34),Z2978,(R Z4018 u23 23)⟩,⟨(R u82 Z1011 82),Z2064,Z3579,(R Z4122 u124 124)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1323 82),(R u48 Z2345 48),Z3874⟩,⟨Z631,Z1532,(R (R Z2722 u55 55) u61 61),Z3958⟩,⟨(R u96 Z820 96),Z1880,(R (R Z3200 u61 61) u64 64),Z4039⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3642,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4167 u124 124) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3741⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),(R u48 (R u44 Z2448 44) 48),Z3907⟩,⟨Z674,(R u34 (R Z1729 u2 2) 34),Z2789,(R Z3981 u23 23)⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3445,(R Z4063 u124 124)⟩⟩,⟨⟨Z288,Z1248,(R u48 (R u44 Z2241 44) 48),Z3799⟩,⟨Z550,Z1453,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z750,Z1770,(R (R Z2938 u59 59) u61 61),Z4006⟩,⟨(R u18 Z974 18),Z2011,Z3506,Z4109⟩⟩,⟨⟨Z353,Z1288,(R Z2327 u125 125),Z3833⟩,⟨(R Z615 u108 108),(R (R Z1499 u95 95) u125 125),Z2653,(R Z3943 u23 23)⟩,⟨(R u48 Z790 48),(R u98 Z1838 98),(R (R Z3013 u124 124) u126 126),(R Z4024 u23 23)⟩,⟨Z1043,Z2083,Z3596,Z4127⟩⟩,⟨⟨(R u65 Z437 65),(R u82 Z1332 82),(R (R Z2376 u112 112) u126 126),Z3880⟩,⟨Z637,(R u63 Z1566 63),Z2733,Z3962⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u69 69) u97 97),Z3317,Z4044⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3663,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1203 u23 23) u32 32),(R (R Z2222 u111 111) u123 123),Z3759⟩,⟨Z525,Z1404,Z2499,Z3912⟩,⟨Z714,(R u98 Z1739 98),Z2878,Z3985⟩,⟨Z937,Z1962,Z3463,Z4083⟩⟩,⟨⟨Z305,Z1265,Z2283,Z3805⟩,⟨(R Z559 u67 67),(R Z1470 u61 61),(R u98 (R u82 Z2587 82) 98),Z3930⟩,⟨Z761,Z1789,(R (R Z2964 u123 123) u125 125),(R Z4010 u120 120)⟩,⟨(R u82 Z997 82),(R u48 Z2019 48),Z3525,(R Z4113 u126 126)⟩⟩,⟨⟨Z400,(R u18 Z1297 18),(R u48 Z2331 48),Z3854⟩,⟨Z619,Z1510,Z2664,Z3949⟩,⟨Z805,Z1855,(R u44 Z3087 44),(R Z4029 u23 23)⟩,⟨Z1053,Z2093,Z3603,(R Z4131 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z1349,(R u63 (R u48 Z2385 48) 63),Z3884⟩,⟨Z645,(R u96 Z1646 96),(R (R Z2748 u119 119) u125 125),Z3967⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z3323,(R Z4048 u124 124)⟩,⟨(R u82 Z1114 82),(R u34 Z2137 34),Z3684,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1214,(R u48 (R u44 Z2229 44) 48),Z3764⟩,⟨Z531,Z1423,Z2525,(R Z3916 u124 124)⟩,⟨Z722,Z1746,(R (R Z2884 u55 55) u64 64),Z3994⟩,⟨Z950,(R Z1982 u55 55),Z3488,(R Z4095 u120 120)⟩⟩,⟨⟨Z318,Z1273,(R Z2299 u61 61),Z3816⟩,⟨Z565,Z1478,(R (R Z2619 u55 55) u59 59),Z3935⟩,⟨(R (R Z775 u95 95) u111 111),Z1799,Z2969,(R Z4014 u124 124)⟩,⟨(R u82 Z1007 82),(R u48 Z2028 48),Z3553,Z4118⟩⟩,⟨⟨(R u1 Z408 1),(R u18 Z1308 18),(R u48 Z2341 48),Z3862⟩,⟨Z625,(R Z1526 u32 32),Z2700,Z3954⟩,⟨(R u96 Z811 96),Z1872,Z3195,(R (R Z4033 u23 23) u126 126)⟩,⟨(R Z1074 u69 69),Z2102,Z3633,Z4143⟩⟩,⟨⟨(R u65 Z452 65),(R Z1366 u59 59),(R u63 Z2394 63),Z3896⟩,⟨Z651,(R u128 (R u96 Z1651 96) 128),Z2755,Z3973⟩,⟨(R u82 Z901 82),(R u34 Z1918 34),Z3333,Z4054⟩,⟨Z1156,(R u98 Z2160 98),Z3704,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z4164 u120 120) u126 126),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R (R Z1177 u95 95) u119 119),(R u44 Z2179 44),Z3735⟩,⟨(R Z509 u66 66),(R (R Z1389 u95 95) u123 123),(R u63 Z2402 63),Z3902⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),Z2768,Z3978⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z3384,Z4060⟩⟩,⟨⟨(R u1 Z212 1),Z1236,(R u48 (R u44 Z2236 44) 48),Z3786⟩,⟨Z544,(R u96 Z1437 96),(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨Z747,Z1764,(R (R Z2933 u59 59) u61 61),Z4002⟩,⟨Z970,(R (R Z2008 u111 111) u119 119),Z3496,Z4106⟩⟩,⟨⟨Z346,Z1285,(R (R Z2323 u111 111) u125 125),Z3829⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨(R u48 Z784 48),(R u98 Z1826 98),Z2989,(R Z4020 u23 23)⟩,⟨(R u82 Z1012 82),Z2070,Z3589,(R Z4123 u126 126)⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1325 82),Z2354,Z3875⟩,⟨Z632,(R u96 Z1538 96),(R (R Z2724 u55 55) u61 61),(R Z3959 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R (R Z3201 u61 61) u64 64),Z4040⟩,⟨(R u18 Z1087 18),(R Z2114 u97 97),Z3644,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3745⟩,⟨Z519,Z1394,(R u48 (R u44 Z2453 44) 48),Z3908⟩,⟨Z694,(R u98 Z1735 98),(R (R Z2805 u120 120) u126 126),(R Z3982 u23 23)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),Z3456,(R Z4064 u126 126)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1251,(R u48 (R u44 Z2242 44) 48),Z3800⟩,⟨Z551,Z1455,(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z751,Z1777,(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨(R u18 Z981 18),(R u48 Z2013 48),Z3517,(R Z4110 u120 120)⟩⟩,⟨⟨Z380,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3835⟩,⟨(R Z616 u108 108),Z1500,Z2654,Z3944⟩,⟨(R u48 Z792 48),(R u98 Z1841 98),(R (R Z3017 u124 124) u126 126),(R Z4026 u23 23)⟩,⟨(R Z1044 u23 23),Z2086,Z3598,Z4128⟩⟩,⟨⟨(R u65 Z440 65),(R u82 Z1334 82),(R (R Z2378 u112 112) u126 126),Z3881⟩,⟨Z638,(R u63 Z1569 63),Z2736,(R Z3963 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1901 u69 69) u97 97),Z3318,Z4045⟩,⟨(R u82 Z1107 82),(R u44 (R u34 Z2128 34) 44),Z3665,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨Z185,(R u96 Z1210 96),(R u48 (R u44 Z2224 44) 48),Z3761⟩,⟨Z528,Z1410,Z2511,Z3913⟩,⟨Z718,(R u98 Z1740 98),(R (R Z2880 u55 55) u64 64),Z3986⟩,⟨(R Z938 u23 23),Z1971,Z3464,Z4088⟩⟩,⟨⟨Z307,Z1267,Z2285,Z3806⟩,⟨(R Z560 u67 67),(R Z1471 u61 61),Z2594,Z3932⟩,⟨(R Z771 u95 95),(R (R Z1794 u67 67) u97 97),Z2965,Z4011⟩,⟨(R u82 Z998 82),(R u48 Z2020 48),Z3545,Z4114⟩⟩,⟨⟨Z403,(R u18 Z1299 18),(R u48 Z2332 48),Z3858⟩,⟨Z620,Z1519,Z2665,Z3950⟩,⟨(R u96 Z806 96),Z1860,(R u44 Z3091 44),(R (R Z4030 u23 23) u120 120)⟩,⟨Z1058,Z2096,Z3613,(R Z4132 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z1355,(R u63 (R u48 Z2388 48) 63),Z3885⟩,⟨Z647,(R u128 (R u96 Z1647 96) 128),(R (R Z2750 u119 119) u125 125),Z3969⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3325,(R Z4049 u126 126)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3686,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u96 Z1216 96),(R u48 (R u44 Z2230 44) 48),Z3765⟩,⟨Z536,(R u96 Z1425 96),(R Z2537 u97 97),(R Z3917 u126 126)⟩,⟨Z723,Z1751,(R Z2885 u64 64),Z3995⟩,⟨Z952,(R Z1983 u55 55),Z3489,Z4097⟩⟩,⟨⟨(R Z323 u23 23),Z1274,(R Z2300 u61 61),Z3823⟩,⟨Z593,Z1479,(R (R Z2620 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u44 (R u34 Z1801 34) 44),Z2971,(R Z4015 u126 126)⟩,⟨(R u82 Z1008 82),(R u48 Z2031 48),Z3574,Z4119⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1316 82),(R u48 Z2342 48),Z3866⟩,⟨Z627,(R u96 Z1527 96),Z2706,Z3955⟩,⟨Z814,Z1874,Z3197,Z4034⟩,⟨Z1076,Z2103,Z3635,Z4144⟩⟩,⟨⟨Z455,(R Z1367 u59 59),(R u63 Z2396 63),Z3897⟩,⟨Z654,(R u128 (R u96 Z1652 96) 128),Z2757,Z3974⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z3335,Z4055⟩,⟨Z1158,(R u98 Z2161 98),Z3706,(R Z4160 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z4165 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2196 u59 59),Z3738⟩,⟨(R Z510 u66 66),(R (R Z1390 u95 95) u123 123),(R u48 (R u44 Z2440 44) 48),Z3904⟩,⟨(R Z666 u69 69),(R u34 (R u1 Z1669 1) 34),Z2776,(R Z3979 u124 124)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z3385,(R Z4061 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z1239,(R u44 Z2239 44),Z3787⟩,⟨Z545,(R Z1444 u124 124),(R u34 (R u18 Z2557 18) 34),(R Z3922 u23 23)⟩,⟨Z748,Z1765,(R (R Z2934 u59 59) u61 61),Z4004⟩,⟨(R u18 Z971 18),(R (R Z2009 u111 111) u119 119),Z3500,Z4107⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1286,(R (R Z2325 u111 111) u125 125),Z3830⟩,⟨(R Z613 u108 108),(R (R Z1496 u95 95) u125 125),Z2647,Z3941⟩,⟨(R u48 Z786 48),(R u98 Z1828 98),Z2991,(R Z4022 u23 23)⟩,⟨Z1023,Z2076,Z3591,Z4125⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1328 82),Z2362,Z3877⟩,⟨Z633,(R u96 Z1540 96),(R (R Z2726 u55 55) u61 61),(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R u63 Z3246 63),Z4042⟩,⟨(R u18 Z1089 18),(R Z2115 u97 97),Z3651,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1198,(R (R Z2220 u108 108) u123 123),Z3756⟩,⟨Z522,Z1398,(R (R u48 Z2459 48) u64 64),Z3910⟩,⟨Z695,(R u98 Z1736 98),Z2871,Z3983⟩,⟨Z917,(R u98 Z1950 98),Z3458,Z4079⟩⟩,⟨⟨Z300,Z1259,(R u44 Z2243 44),Z3801⟩,⟨Z554,Z1464,(R u98 (R u82 Z2583 82) 98),Z3928⟩,⟨Z752,Z1778,(R (R Z2960 u123 123) u125 125),Z4008⟩,⟨(R u18 Z983 18),Z2014,Z3521,Z4111⟩⟩,⟨⟨Z382,(R u18 Z1293 18),Z2329,Z3837⟩,⟨(R Z617 u108 108),Z1507,Z2655,Z3945⟩,⟨(R u48 Z795 48),Z1852,(R u44 Z3085 44),(R Z4027 u23 23)⟩,⟨(R Z1046 u23 23),Z2088,Z3601,(R Z4129 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z1337,(R (R Z2379 u112 112) u126 126),Z3882⟩,⟨Z639,(R u63 Z1572 63),Z2745,Z3964⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1903 u69 69) u97 97),Z3319,(R Z4046 u120 120)⟩,⟨(R u82 Z1108 82),(R u44 (R u34 Z2131 34) 44),Z3670,Z4153⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1211,(R u44 Z2226 44),Z3762⟩,⟨Z529,Z1414,Z2512,(R Z3914 u120 120)⟩,⟨Z720,(R u98 Z1742 98),(R (R Z2881 u55 55) u64 64),Z3991⟩,⟨(R Z940 u23 23),(R Z1979 u55 55),Z3465,Z4091⟩⟩,⟨⟨Z309,Z1268,Z2294,Z3808⟩,⟨(R Z562 u67 67),(R Z1472 u61 61),(R (R Z2615 u55 55) u59 59),Z3933⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),Z2966,Z4012⟩,⟨(R u82 Z999 82),Z2021,Z3546,Z4116⟩⟩,⟨⟨Z404,(R u18 Z1303 18),(R u48 Z2333 48),Z3860⟩,⟨Z621,Z1520,Z2671,Z3951⟩,⟨Z808,Z1866,(R (R Z3093 u59 59) u64 64),(R Z4031 u23 23)⟩,⟨Z1064,Z2097,Z3620,Z4141⟩⟩,⟨⟨(R u65 Z449 65),(R Z1363 u59 59),(R u63 (R u48 Z2390 48) 63),Z3886⟩,⟨Z648,(R u128 (R u96 Z1648 96) 128),(R (R Z2752 u119 119) u125 125),Z3970⟩,⟨(R u18 Z894 18),(R u34 Z1916 34),Z3327,Z4051⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3697,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u96 Z1222 96),(R u44 Z2231 44),Z3773⟩,⟨Z539,(R u96 Z1426 96),(R Z2538 u97 97),Z3918⟩,⟨Z724,Z1752,Z2912,Z3996⟩,⟨Z961,(R Z1984 u55 55),Z3491,(R Z4099 u124 124)⟩⟩,⟨⟨Z334,Z1277,(R Z2302 u61 61),Z3826⟩,⟨Z594,Z1481,Z2636,Z3937⟩,⟨Z777,(R u34 Z1802 34),Z2972,(R Z4016 u126 126)⟩,⟨(R u82 Z1009 82),Z2041,Z3575,(R Z4120 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1319 82),(R u48 Z2343 48),Z3868⟩,⟨Z628,(R u96 Z1528 96),Z2710,Z3956⟩,⟨(R u96 Z815 96),Z1875,(R (R Z3198 u61 61) u64 64),Z4036⟩,⟨(R u18 Z1077 18),Z2106,Z3639,(R Z4145 u120 120)⟩⟩,⟨⟨Z486,Z1369,(R u63 Z2398 63),Z3899⟩,⟨Z656,(R u96 (R Z1653 u95 95) 96),Z2761,Z3975⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3337,Z4057⟩,⟨Z1161,(R u98 Z2163 98),Z3719,(R Z4161 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
