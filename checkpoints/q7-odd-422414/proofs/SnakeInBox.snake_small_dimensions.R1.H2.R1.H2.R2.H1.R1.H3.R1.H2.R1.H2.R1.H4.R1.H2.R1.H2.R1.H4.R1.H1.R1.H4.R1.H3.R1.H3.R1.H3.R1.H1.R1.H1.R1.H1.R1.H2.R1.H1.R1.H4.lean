import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2067728 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92484965266054652776169490) (lf 827491) (lf 3342709)) (node (lf 82209907429036952849072136) (lf 9150418326558640242840) (lf 139104396091565) (lf 10469720092)) (node (lf 33537319477275) (lf 1876181) (lf 139104664527069) (lf 12482953274)) (node (lf 102816082665643) (lf 102157552558725185994768402) (lf 3227973) (lf 131957099724906))) (node (node (lf 13355835527) (lf 12685058227) (lf 127558852821158) (lf 3441023)) (node (lf 12013756563) (lf 103366643826858) (lf 132506990739632) (lf 1335374)) (node (lf 811043) (lf 14564270279) (lf 3187075) (lf 15704342595)) (node (lf 7315267629) (lf 53332287348821) (lf 3424599) (lf 7315267629))) (node (node (lf 5033287691) (lf 11437260579666835849238) (lf 136904835915945) (lf 15369109520)) (node (lf 10268893331) (lf 16980091067) (lf 68727597867061) (lf 16644333688)) (node (lf 56628540153895) (lf 14027432139) (lf 3293463) (lf 15435874390)) (node (lf 11142112669538808283150) (lf 1558296054712582170) (lf 3162467) (lf 11142112669538808283150))) (node (node (lf 43431850270731) (lf 66524279021593) (lf 129758144315562) (lf 10201333784)) (node (lf 972878684850667668) (lf 12685090993) (lf 136905641238713) (lf 138550143057966)) (node (lf 7046897705) (lf 53331750412361) (lf 3473719) (lf 16107044960)) (node (lf 97318524493969) (lf 138553297830044) (lf 3244397) (lf 97318524493969)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 1876195) (lf 3449251)) (node (lf 5570207763) (lf 33539064422427) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 990895282651873420) (lf 56630151028807) (lf 139104597278908) (lf 15369453626)) (node (lf 129205167038635) (lf 14832836821) (lf 3162439) (lf 138554572243056))) (node (node (lf 7305658333200028598407) (lf 12416622741) (lf 1908841) (lf 83572547584016)) (node (lf 117108525703317) (lf 1548349) (lf 7852417075) (lf 1335386)) (node (lf 1859747) (lf 15638143177) (lf 3350935) (lf 737358)) (node (lf 12684992683) (lf 66526426882073) (lf 3359067) (lf 12684992683))) (node (node (lf 10403045515) (lf 101717107859607) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 100615582834823) (lf 139100906021021) (lf 136905641074869) (lf 102266258800686)) (node (lf 96218610196615) (lf 15906513101) (lf 3195173) (lf 16912449622)) (node (lf 96218744414351) (lf 53332555817037) (lf 3408231) (lf 96218744414351))) (node (node (lf 43433863536647) (lf 136901614297269) (lf 62129722712141) (lf 128653061865496)) (node (lf 32437539397651) (lf 1540272) (lf 136905574121656) (lf 12214517814)) (node (lf 15637749927) (lf 62128917192781) (lf 3277113) (lf 15704342629)) (node (lf 11879686289) (lf 12987084341976316444752) (lf 3285391) (lf 11879686289)))) (node (node (node (lf 1105927) (lf 837768498751226002) (lf 1892455) (lf 3375485)) (node (lf 3422773267) (lf 11584834534455803985946) (lf 13577380161132188991568) (lf 138548935098396)) (node (lf 1237135) (lf 98530627489893313900199942) (lf 25636634686) (lf 136351925076026)) (node (lf 129205167022219) (lf 14832803989) (lf 3408207) (lf 129205167022219))) (node (node (lf 92919001325703) (lf 9002857885867424759956) (lf 66528037642313) (lf 95667175669776)) (node (lf 1237015) (lf 68723570860061) (lf 1666395640378834994) (lf 1876131)) (node (lf 1482921) (lf 50033081294923) (lf 3514795) (lf 15704342606)) (node (lf 15906250925) (lf 136903762026649) (lf 3318163) (lf 15906250925))) (node (node (lf 13624369291) (lf 101167352135830) (lf 1630362445917470794) (lf 10939990040)) (node (lf 1253401) (lf 16980091053) (lf 2039929) (lf 11677679662)) (node (lf 127005875364007) (lf 44535523139599) (lf 3408175) (lf 15435874394)) (node (lf 96218677297294) (lf 68725718605853) (lf 3211625) (lf 96218677297294))) (node (node (lf 9731956871) (lf 136901614297257) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 50031738707979) (lf 680003) (lf 2072701) (lf 15369420854)) (node (lf 15637881001) (lf 131955422757064) (lf 3506491) (lf 16643981413)) (node (lf 16174686353) (lf 12987084341976047943712) (lf 3457393) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 4094107701) (lf 1612345848116068390) (lf 3506557)) (node (lf 10403094675) (lf 103916399648923) (lf 132507057856721) (lf 12215148598)) (node (lf 53328528777233) (lf 7047028807) (lf 8658034801) (lf 737347)) (node (lf 1417261) (lf 1540279456911474710) (lf 3162451) (lf 1417261))) (node (node (lf 1138699) (lf 34638441930775) (lf 108807751456828358694338600) (lf 9664380944)) (node (lf 47832446984211) (lf 11658900734476825231388) (lf 8121131093) (lf 15704809578)) (node (lf 1876149) (lf 13691871370) (lf 3522833) (lf 737366)) (node (lf 26941189349415) (lf 51133398278219) (lf 3473761) (lf 26941189349415))) (node (node (lf 95118293082253) (lf 31339772813337) (lf 130307900334251) (lf 10201096216)) (node (lf 101715094462613) (lf 9298010295745849426076) (lf 13872528070710125199416) (lf 126455514972206)) (node (lf 8486322021408760414342) (lf 1504246261309030414) (lf 3522863) (lf 16912449626)) (node (lf 11879702701) (lf 139103053717661) (lf 3391851) (lf 11879702701))) (node (node (lf 783705509597364358) (lf 12416524441) (lf 132507057873069) (lf 102265050841116)) (node (lf 12550627475) (lf 1745097) (lf 14020102025498824900700) (lf 136351656640566)) (node (lf 58827026571307) (lf 5704933395) (lf 3350935) (lf 128658296356966)) (node (lf 3691421747) (lf 106993846205060452603936802) (lf 3359091) (lf 3691421747))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 860261) (lf 3252619)) (node (lf 792713258540826760) (lf 1531963) (lf 139104127393965) (lf 10469769244)) (node (lf 85837127663781805736280084) (lf 125358554317000) (lf 139104664527037) (lf 12482986042)) (node (lf 96218878664843) (lf 1744981) (lf 3260741) (lf 136355146301546))) (node (node (lf 11208417415) (lf 12148170901) (lf 1044962122311188646) (lf 3473791)) (node (lf 10182981059645284720658) (lf 103366643826842) (lf 132506990543024) (lf 704547)) (node (lf 1368227) (lf 15638012103) (lf 3260675) (lf 16107044931)) (node (lf 7315365933) (lf 53332287348809) (lf 3473751) (lf 7315365933))) (node (node (lf 2885902347) (lf 11437260579116744491030) (lf 136905372803273) (lf 126453501706256)) (node (lf 100615582834835) (lf 103916399665309) (lf 112434676557187076642734132) (lf 16912449571)) (node (lf 30239724199943) (lf 14832738507) (lf 3522841) (lf 15704342614)) (node (lf 97318524510375) (lf 1558295504352788506) (lf 3309923) (lf 97318524510375))) (node (node (lf 43431850270727) (lf 11511308765289616048152) (lf 129207784521898) (lf 10201374744)) (node (lf 972878684850667656) (lf 12617973936) (lf 136905641107641) (lf 102266795671606)) (node (lf 7046766601) (lf 62128917192783) (lf 3506487) (lf 16643981408)) (node (lf 132503030849705) (lf 53332555800657) (lf 3260781) (lf 132503030849705)))) (node (node (node (lf 1335435) (lf 6863008549520194945170) (lf 1908965) (lf 3506553)) (node (lf 1812127763) (lf 32439015923739) (lf 1974385) (lf 128653330300956)) (node (lf 990895282651824268) (lf 56630687948871) (lf 139104060407996) (lf 126456320278586)) (node (lf 102816082649227) (lf 16443449557) (lf 3342663) (lf 138555109113976))) (node (node (lf 13745036271623) (lf 16443187381) (lf 66528037642343) (lf 85771570872336)) (node (lf 954848893111279762) (lf 68723570860085) (lf 203417436569682) (lf 1335392)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 3416479) (lf 786510)) (node (lf 15906218155) (lf 66526963769429) (lf 3391835) (lf 15906218155))) (node (node (lf 11476787339) (lf 100617327796375) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 12282159251) (lf 12685058205) (lf 1135043461982748852) (lf 11677491246)) (node (lf 127005338443943) (lf 15906611405) (lf 3260709) (lf 786522)) (node (lf 96768768688294) (lf 68725987057755) (lf 3424615) (lf 96768768688294))) (node (node (lf 9961593089371192508422) (lf 12416639145) (lf 68726792478765) (lf 131951596797976)) (node (lf 32437539397643) (lf 1507504) (lf 136905573990584) (lf 12214550582)) (node (lf 12416589993) (lf 62128917192777) (lf 3391803) (lf 15705350250)) (node (lf 16174686381) (lf 12986944727638820388896) (lf 3375473) (lf 16174686381)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 57731273482279) (lf 3391869)) (node (lf 5570256915) (lf 11584825526706189451290) (lf 13577380161132188991536) (lf 11677319203)) (node (lf 10335993998) (lf 98531217821732469624815622) (lf 8658067577) (lf 138550948364346)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 3440975) (lf 6862972516324592599178))) (node (node (lf 110511187435657) (lf 1499191) (lf 66528037642281) (lf 100065222246416)) (node (lf 30238247673875) (lf 68723570810909) (lf 203416228479026) (lf 15435874339)) (node (lf 1876137) (lf 58829979639883) (lf 3547567) (lf 16107044942)) (node (lf 12684992653) (lf 136903761928345) (lf 3375457) (lf 12684992653))) (node (node (lf 13624500363) (lf 101167352037526) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 48932092911641) (lf 16980091037) (lf 66528306077753) (lf 11677728814)) (node (lf 127005875298439) (lf 43435743043599) (lf 3440943) (lf 15704342618)) (node (lf 1450033) (lf 68725987057749) (lf 3309929) (lf 1450033))) (node (node (lf 11745239183) (lf 136901614297241) (lf 110016824881924623227781164) (lf 10940022812)) (node (lf 10537361555) (lf 811075) (lf 70926889558125) (lf 126456051843126)) (node (lf 15637749897) (lf 114912656949392) (lf 3522875) (lf 16644874360)) (node (lf 8855234388183685070992) (lf 106390194929469984315408416) (lf 3482023) (lf 8855234388183685070992)))) (node (node (node (lf 11208302727) (lf 7852204085) (lf 1612345298024710182) (lf 3359103)) (node (lf 12013707411) (lf 103916399583387) (lf 132507057856689) (lf 12482723875)) (node (lf 53328528744465) (lf 4899528713) (lf 8658034785) (lf 786499)) (node (lf 4094009387) (lf 1540279456911376406) (lf 3293523) (lf 4094009387))) (node (node (lf 5033271307) (lf 34638307680279) (lf 108807751488355205353373736) (lf 9664413712)) (node (lf 47832446984199) (lf 12685107381) (lf 8121131061) (lf 16107044899)) (node (lf 1026919682631073954) (lf 5436448843) (lf 3277077) (lf 786518)) (node (lf 11142112670088899674150) (lf 50033349713947) (lf 3490145) (lf 11142112670088899674150))) (node (node (lf 918828891648401546) (lf 66524279136309) (lf 129758144512202) (lf 10201186328)) (node (lf 101715094462601) (lf 4228341815) (lf 13872528070710125068344) (lf 128654538260526)) (node (lf 1384489) (lf 1504245711217672206) (lf 3162419) (lf 1876064)) (node (lf 97318524526737) (lf 139103053652125) (lf 3457387) (lf 97318524526737))) (node (node (lf 1187857) (lf 16711622825) (lf 139104127639757) (lf 10469531676)) (node (lf 12550627467) (lf 1876169) (lf 14020102025498824900668) (lf 138550679928886)) (node (lf 32438747488267) (lf 6107619411) (lf 3547567) (lf 131956831289446)) (node (lf 32439284424723) (lf 126459139874978) (lf 3391859) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 100617462112403) (lf 893029) (lf 3375481)) (node (lf 936845489248256140) (lf 34638710399027) (lf 8855504637150434525356) (lf 10469810204)) (node (lf 846763051944411276) (lf 1630279) (lf 139104597410012) (lf 12483035194)) (node (lf 129204361732267) (lf 7852433491) (lf 3293509) (lf 138554169589866))) (node (node (lf 13355901063) (lf 16443154611) (lf 127558852591782) (lf 3506559)) (node (lf 86321931657363) (lf 103366643761306) (lf 132506722107568) (lf 1335382)) (node (lf 1400995) (lf 14564335817) (lf 3293443) (lf 16643981379)) (node (lf 7315234829) (lf 66526963769431) (lf 3490135) (lf 7315234829))) (node (node (lf 5033385995) (lf 101717107957927) (lf 136905372803241) (lf 128652524994576)) (node (lf 10268893319) (lf 139100906021045) (lf 139104933028053) (lf 16912769148)) (node (lf 56628540203047) (lf 15906480331) (lf 3522845) (lf 16107044950)) (node (lf 97318524510351) (lf 1810525) (lf 3342691) (lf 97318524510351))) (node (node (lf 43433863553039) (lf 12416639157) (lf 1941613) (lf 15369175064)) (node (lf 972878684850651272) (lf 12617973936) (lf 136904835801273) (lf 12214362166)) (node (lf 11879653543) (lf 53331750412305) (lf 3522871) (lf 16912449632)) (node (lf 11879702673) (lf 53332555800609) (lf 3309933) (lf 11879702673)))) (node (node (node (lf 1335443) (lf 837769598330101922) (lf 1941733) (lf 3187075)) (node (lf 3422740499) (lf 11584834534455804051498) (lf 70926084186217) (lf 131951865233436)) (node (lf 1269911) (lf 47834057990151) (lf 1139544861982818492) (lf 128655343566906)) (node (lf 129205167055019) (lf 14564368533) (lf 3342667) (lf 129205167055019))) (node (node (lf 22541666230281) (lf 12685058197) (lf 62129454243881) (lf 9663963152)) (node (lf 954862087250813074) (lf 33539064438813) (lf 203417436569650) (lf 1876003)) (node (lf 1482915) (lf 15638012041) (lf 3449251) (lf 1876046)) (node (lf 12685025453) (lf 66526963769417) (lf 3473755) (lf 12685025453))) (node (node (lf 13624270987) (lf 828762948696850582) (lf 1925227) (lf 85772107743256)) (node (lf 12282159239) (lf 16980091061) (lf 1117027413064843444) (lf 11677581358)) (node (lf 127005875314855) (lf 15906480269) (lf 3309861) (lf 827482)) (node (lf 96768768688270) (lf 53332555816989) (lf 3457383) (lf 96768768688270))) (node (node (lf 9731956875) (lf 12416639129) (lf 68727060930637) (lf 136349643374616)) (node (lf 50031738724379) (lf 581699) (lf 136904768684216) (lf 12214599734)) (node (lf 11879653513) (lf 62128917192721) (lf 3440955) (lf 16107044965)) (node (lf 11879653521) (lf 12987084341976316444704) (lf 3408241) (lf 11879653521)))) (node (node (node (lf 4764852231) (lf 3825639475) (lf 1612345848116297798) (lf 3416479)) (node (lf 5570453523) (lf 11584834533905444192282) (lf 13577380161132188794928) (lf 11678277678)) (node (lf 18143888220177) (lf 13423403142) (lf 8658067569) (lf 639043)) (node (lf 8633859947400709554314) (lf 48934106587207) (lf 3457359) (lf 8633859947400709554314))) (node (node (lf 900812294115631238) (lf 34638441930803) (lf 62129453998121) (lf 102264245534736)) (node (lf 47830433718279) (lf 68723570745373) (lf 2007157) (lf 15436374118)) (node (lf 1482925) (lf 50033081278475) (lf 3383707) (lf 16643981390)) (node (lf 15906349229) (lf 136354006204616) (lf 3408225) (lf 15906349229))) (node (node (lf 15944059559947) (lf 100617260679318) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 84628054252200188107210772) (lf 139100905971869) (lf 66527500640313) (lf 11677769774)) (node (lf 6715398561535624495238) (lf 1504246261309063238) (lf 3457327) (lf 16107044954)) (node (lf 26941189365777) (lf 68725987057741) (lf 3342697) (lf 26941189365777))) (node (node (lf 11745222795) (lf 12416622745) (lf 139104396091627) (lf 95667980976156)) (node (lf 10537361547) (lf 11953940565911115726914) (lf 68727329366077) (lf 128655075131446)) (node (lf 1400875) (lf 50033618231379) (lf 3277117) (lf 16912449637)) (node (lf 1466419) (lf 1859683) (lf 3506545) (lf 1466419)))) (node (node (node (lf 10134610055) (lf 7852236853) (lf 128108608643239) (lf 3383707)) (node (lf 10403111059) (lf 102816351084699) (lf 132507057660081) (lf 12483584058)) (node (lf 352291) (lf 7047094345) (lf 8657969249) (lf 1876035)) (node (lf 7315234859) (lf 1540278906820018198) (lf 3359063) (lf 7315234859))) (node (node (lf 1812062219) (lf 11437260579666835947558) (lf 136905372803303) (lf 9664462864)) (node (lf 10256632912558071889926) (lf 12685107373) (lf 8389566517) (lf 16107462768)) (node (lf 1368103) (lf 7315497035) (lf 3162391) (lf 827478)) (node (lf 11142112670088899674126) (lf 1558296054712647754) (lf 3514795) (lf 11142112670088899674126))) (node (node (lf 1171471) (lf 66524279136297) (lf 129758144512170) (lf 10201251864)) (node (lf 119309428007061) (lf 4228341807) (lf 13872528070709319761976) (lf 131953073193006)) (node (lf 3825606697) (lf 1712209) (lf 3408183) (lf 15435874400)) (node (lf 132503030849709) (lf 121510263619740) (lf 3506539) (lf 132503030849709))) (node (node (lf 44532435656719) (lf 16711622809) (lf 139104127639725) (lf 10469621788)) (node (lf 837755303000948874) (lf 1745101) (lf 14020102025498824769596) (lf 12482797626)) (node (lf 58827831894059) (lf 50033618214931) (lf 3178821) (lf 136354877866086)) (node (lf 3959873587) (lf 128658163130530) (lf 3424627) (lf 3959873587))))) (node (node (node (node (lf 1335431) (lf 102816485367955) (lf 958565) (lf 3424633)) (node (lf 1204243) (lf 33539064487963) (lf 9298226494919463764140) (lf 15369207836)) (node (lf 990895282651873428) (lf 47834058006599) (lf 139104597409980) (lf 12483076154)) (node (lf 102815948431499) (lf 6241853525) (lf 3342661) (lf 136355548954736))) (node (node (lf 13356032135) (lf 12685090997) (lf 127008761233574) (lf 3539327)) (node (lf 99516339658901) (lf 102816283967642) (lf 7852548179) (lf 737315)) (node (lf 1466531) (lf 15638077641) (lf 3326211) (lf 704590)) (node (lf 11879686315) (lf 53332287348761) (lf 3539287) (lf 11879686315))) (node (node (lf 10403029131) (lf 101717107957911) (lf 8855486620552901755048) (lf 131951059927056)) (node (lf 12282175639) (lf 139100906021037) (lf 139104933028021) (lf 100067235512366)) (node (lf 100617059377319) (lf 14832771277) (lf 3178789) (lf 16643981398)) (node (lf 97318524477583) (lf 53332555817045) (lf 3359079) (lf 97318524477583))) (node (node (lf 43433863536651) (lf 101717107974297) (lf 68727060930667) (lf 126454038577176)) (node (lf 1269787) (lf 1540280) (lf 136905574121688) (lf 12214452278)) (node (lf 12416524455) (lf 62127843434513) (lf 3211577) (lf 15436914790)) (node (lf 16174686383) (lf 70925010280529) (lf 3342701) (lf 16174686383)))) (node (node (node (lf 89070240874630) (lf 819754100241744018) (lf 2007269) (lf 3219847)) (node (lf 5570224147) (lf 11584834534455804051482) (lf 62129722695761) (lf 136349911810076)) (node (lf 1269903) (lf 56630151012359) (lf 1056831) (lf 131953878499386)) (node (lf 129204361715851) (lf 16443482325) (lf 3359055) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 16443220149) (lf 66527500754985) (lf 10939924496)) (node (lf 954862087519248530) (lf 68723570860077) (lf 203417436438578) (lf 1335397)) (node (lf 1417385) (lf 1663051) (lf 3482023) (lf 15435874382)) (node (lf 11879686285) (lf 66526963769369) (lf 3490139) (lf 11879686285))) (node (node (lf 11476885643) (lf 101167352135846) (lf 59930565173323) (lf 10200834072)) (node (lf 819738705199775878) (lf 12684992669) (lf 1135041811574325428) (lf 11677646894)) (node (lf 100617059360903) (lf 44535523139655) (lf 3326245) (lf 1876058)) (node (lf 96768768655502) (lf 51133398294557) (lf 3506535) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 16711622839) (lf 68727060930605) (lf 138548666662936)) (node (lf 50031738707987) (lf 614467) (lf 1121530463204868280) (lf 12214640694)) (node (lf 15637815465) (lf 132505178579089) (lf 3473723) (lf 16108003440)) (node (lf 16174686377) (lf 12987084341976316379168) (lf 3441009) (lf 16174686377)))) (node (node (node (lf 2617434119) (lf 4094074931) (lf 1612345848116297766) (lf 3441021)) (node (lf 10134659219) (lf 103916399648939) (lf 13577380161131920359472) (lf 12214255651)) (node (lf 53328528777241) (lf 5973286983) (lf 8658067553) (lf 704579)) (node (lf 8633913990596238000266) (lf 1540279456911474758) (lf 3490127) (lf 8633913990596238000266))) (node (node (lf 900812294652559497) (lf 31339772796951) (lf 108807456308923179341512744) (lf 9664315408)) (node (lf 47832447000599) (lf 11658617006051033448476) (lf 8389599349) (lf 15704342563)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 3326223) (lf 16912449614)) (node (lf 1433647) (lf 119311240331416) (lf 3440993) (lf 1433647))) (node (node (lf 24740957921293) (lf 1515577) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 84628054252200188107210760) (lf 139100905906333) (lf 13872528070710125199448) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 1504246261309063182) (lf 3506479) (lf 16643981402)) (node (lf 62125695688721) (lf 68725987057693) (lf 3359083) (lf 62125695688721))) (node (node (lf 11745222791) (lf 16711622837) (lf 132507057873101) (lf 100066027552796)) (node (lf 12550643867) (lf 1679561) (lf 68726792364093) (lf 131953610063926)) (node (lf 32438747504683) (lf 6107603027) (lf 3326269) (lf 16913309820)) (node (lf 32439284441139) (lf 7181492323) (lf 3539313) (lf 32439284441139)))) (node (node (node (lf 11208351879) (lf 12416622771) (lf 127558852821190) (lf 3408255)) (node (lf 12013723795) (lf 846779546229620890) (lf 132506990739664) (lf 1335363)) (node (lf 417827) (lf 14027399367) (lf 3162371) (lf 15435874371)) (node (lf 4094042157) (lf 1777753) (lf 3408215) (lf 4094042157))) (node (node (lf 2885804043) (lf 11437260579666835947542) (lf 132506789404841) (lf 9664503824)) (node (lf 10256777027746147745798) (lf 12685107357) (lf 68727597867093) (lf 16643981347)) (node (lf 30239724216359) (lf 7315628109) (lf 3277079) (lf 1876054)) (node (lf 11142112670088899641358) (lf 1558296054712647706) (lf 3539297) (lf 11142112670088899641358))) (node (node (lf 25839664226315) (lf 66524279136281) (lf 1062978719843958954) (lf 10201284632)) (node (lf 828746454143238280) (lf 4228309039) (lf 136905641238745) (lf 136351119769646)) (node (lf 7046832169) (lf 53331750412365) (lf 3424567) (lf 15704342624)) (node (lf 11879702697) (lf 138553297895580) (lf 3178861) (lf 11879702697))) (node (node (lf 82209907429036952849072140) (lf 136901614182553) (lf 139104396091597) (lf 10469687324)) (node (lf 1286173) (lf 1876173) (lf 14020102025498287898684) (lf 12482887738)) (node (lf 58827026554891) (lf 6107586579) (lf 3195205) (lf 138553901154406)) (node (lf 3691405331) (lf 1876069) (lf 3506547) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75e31e81d70da5 0xd523c6c40508e1 0xc94181478f86c6 0x171e30e85c68f23) (w 0x172c2a9c6090aa5 0x1d7421587628f27 0x1d841d7866a8f2b 0x182430347978f0e)) (q (w 0x181c30485ee8f33 0x16da3cec4970f37 0x1e86303879f8c12 0x1e9626d87a387e2) (w 0x14423d3c42b09ad 0x16ca3d4c5350c36 0x187430d47ab8c3a 0x1ebe28885b30f5b))) (q (q (w 0x171c30247b187e2 0x173629785cc8f67 0x1eb430247b58836 0x17aa3dbc5110f5b) (w 0x1eee30d87b98c3a 0x11c42c086030bc1 0x6340e8447185ea 0x1efe0a281ba8f7b)) (q (w 0x1a323cec79d0f4d 0x14423e0c755079a 0x46c1f847c38c4a 0x5f40de47c586da) (w 0x156e306855a8f8f 0x10823e4c475093d 0x11d422d47cb82a2 0x1f3e13a813a8f9b)))) (q (q (q (w 0x16d23e8c1e705d5 0x3a3e9c6130c2a 0x1d400747d58d4a 0x18423ebc6c50dc2) (w 0x16f42dd45358a6a 0x16562f985948fb3 0x7bc17547db8c46 0x165e2de85968fbb)) (q (w 0x14b42af45578aae 0x16a630e85a88fbf 0x14c42b847e18b66 0x1f9630a856a8fc7) (w 0x3a3f1c7e30b5d 0x1b1400746a98d52 0x1aae355800e8fcf 0xb623f4c69d001d))) (q (q (w 0xb9c3f5c2eb035a 0xbd429485868fdb 0x188428847ef8a9e 0x142c0d882e88c43) (w 0x9e43e747f185a2 0x1fce29785548f9f 0xc0c358c6b1001d 0x14c629885628feb)) (q (w 0x1fde206840f0a09 0x16723fcc6090b41 0x1fee302859d8c3a 0x1ff624b85330bed) (w 0x188a3ffc699001d 0x6fc28885550be6 0x200629985588aab 0xe6c401c7f90b25))))) (q (q (q (q (w 0x60c0e6480586b2 0x201e0ec82e88307 0xe9437c480985a2 0x16ca405c6ed0dd2) (w 0x1854309480d8b3a 0x159c3078548901f 0x77c09d45498256 0x1a6436385678576)) (q (w 0x20460d686e30de2 0x1cfc35285670d9d 0x1f3a2b3c1ad0e02 0xaf416087770d8a) (w 0x20560ec813a9027 0x205e3bb86c50dc2 0x1bc434c82bd0f9d 0x76436446998dc6))) (q (q (w 0x1c2437187cf05be 0x77c37048198d3a 0x1a9409d4817902e 0x15f417a46a58e7e) (w 0x49409382a09037 0x10342078506903b 0x1f3e40e87cf103f 0x1b163bb86c50275)) (q (w 0x207613a82790f9e 0x1c4c09d82d105d1 0x9e434e87091032 0xb7c40b469d84ea) (w 0x14a42a748218df6 0x17ec25745298256 0x1240e8454f8a56 0x20560ef88149047)))) (q (q (q (w 0xaf417281a70541 0x209e16082a2904b 0x20a6151804f0541 0xa92415c2c105cd) (w 0xe94388482d8582 0x20c603a86cc905f 0x20ce07d80f90d51 0xa3c41ac7e50ab9)) (q (w 0x1f4c1f948378486 0x20ee0fe828e9073 0x163a41ec5350b1d 0x21062d9883f8c3a) (w 0x21161f7884386b2 0x167c423c6150b55 0x1dfc21e87889093 0x1b840f387889097))) (q (q (w 0x1d1421e8740909b 0x145c2898762909f 0x146428e876290a3 0x1bb428d86f890a7) (w 0x168e2e685a290ab 0xba22a9c5530abd 0x215e168855f83d6 0x21660918127049d)) (q (w 0x54440a8221049d 0x5440e8481590b2 0x216e1bd875090b3 0x106242ec18b03a1) (w 0x208c152485f8856 0x1a5400748238316 0x1a86350800e8d2b 0x1df2430c223015d)))))) (q (q (q (q (q (w 0x55a431c75d0a36 0xc9c22441578246 0x1892432c4a30942 0x146c3c346258b7a) (w 0x13a2433c8530ec2 0xed2434c40b081e 0x9421dac2fb0602 0x1292061c0c30412)) (q (w 0x17c2435c3250652 0x11841fe452f8a5e 0xe9436f405180a2 0xf443a545f18d9e) (w 0x1182436c6830eca 0x136a437c1a9036a 0x14b43038871896e 0x21d630e85d690e7))) (q (q (w 0xa023cdc79b09b9 0x21c243bc12f026a 0x18242fe48718c0a 0x175a43cc56d0bfb) (w 0x18742fc45d78f72 0x21ee25b84fc8c3b 0x3f2295c52b0c26 0x18542ae40fd800a)) (q (w 0x14d629a85f890fb 0xb622fcc7a107e5 0x181426e487f844e 0x12542eb84549103) (w 0x13f429686168baf 0x1034243452d8c0e 0x87c11382a2890f 0x154e2a9823c8c0f)))) (q (q (q (w 0x151c30bc60d0a3d 0x5fc441c12b0002 0x12e426d417982f2 0x22161d784da82ff) (w 0x1812443c6150bf5 0x18542e448898c3a 0x222e259841b0bf6 0x2ba446c2a909f5)) (q (w 0xcac01a488f871a 0x37c070816d0657 0x148428f80009123 0x148640785ec8a3f) (w 0x1542449c4b7095d 0x15ae2b588958c2a 0xb9244bc1fd047d 0x5f436f489985b2))) (q (q (w 0xaa4173489b8e22 0x14ce2998572913b 0x17e42b9c25f1109 0x51420d45f9875e) (w 0x4a420483fa910b 0x7f4153870487f7 0xc9c1b9489f83ea 0x118a450c4a10946)) (q (w 0x1172451c04b009a 0x1ee42c748a588ea 0x1ee61c783dc8b1f 0x125a453c18d0399) (w 0x18ec3aa842b06da 0x1e6e3cd84969153 0x141241ac8350479 0x7f425948ab88ea))))) (q (q (q (q (w 0x17ee44a85fa915b 0x22be1e284b50a11 0x14122edc5f30bb5 0x7322f9c50b045e) (w 0x732458c1a9035a 0x5f422a48b382ca 0x22de30a85d8916b 0x119428548b98aba)) (q (w 0xa3245ec2a91177 0x4f421148bf8a66 0x176644a85d89183 0x142a44ac465093d) (w 0x5142a948c3871e 0x166630685988aa7 0x1422462c4b70e6d 0x119c27f48c78582))) (q (q (w 0x232e23384949193 0xc0a2e5c6090b95 0x21f42d546098712 0x13b411584ce8b57) (w 0xea426d487d89ce 0x233e12b88cd896e 0x13b2468c1f5054d 0x63c0e848d382de)) (q (w 0x15663fe855891ab 0xba2328c651001d 0x15f23fec2eb044e 0x15f617a80010c2e) (w 0x185e0fb81fb1105 0xba4173816b0501 0x1fbe3f7812a91af 0x19fa46cc1ad05cd)))) (q (q (q (w 0x13fa46dc73901da 0xc8418a48dd87a2 0xf7c17e83e091bf 0xf861b683f087bf) (w 0x13aa470c5bd0be9 0x942471c4e702e2 0x1eb426d48e5840a 0x239e25b87ad8a22)) (q (w 0x187a474c7af07d9 0x14441de88eb908e 0x23be28b83cb11db 0xb6016826101ad) (w 0x7f41df85ab047d 0x15f22d5c2db06f6 0x12ca478c331066a 0x1ba2145c4570516))) (q (q (w 0x1282479c6eb06f6 0x21041f448f583de 0x23e61b1835711ef 0xfc247dc46708a1) (w 0x15f247ec39b101a 0x12922bec37d06ea 0x8bc15048ff8852 0x1e8c26e4901844a)) (q (w 0xf023d1c42b075e 0x22cc0e849038796 0xefc3f083ec9167 0x12ac2de85fe920b) (w 0x15e42c649078b5e 0xcde00083370a4e 0x44a2c6c8e10b75 0x21041aa45bb80da))))))) (q (q (q (q (q (q (w 0x14c42d248e187e2 0xfb2484c23f0a63 0x12422d0c5a10f3e 0xebc1f6479f86c6) (w 0x24360f682ea9217 0xb9a487c16502ad 0x18942d2491185a6 0x187c28846258a22)) (q (w 0x24561eb88e89227 0xf3437082c90ce9 0xf2c47449178796 0x246e15f82e69233) (w 0x144430986150c3d 0xbd230ac4f90c27 0x184427d45878b0e 0x186c3d583e88c3f))) (q (q (w 0x16962de85a48c37 0xa543d5c5330c4d 0x15ec2b2491d8a22 0x144411f86270acb) (w 0x2486158828e923f 0x1244491c58d07d1 0x249e12b82ea924b 0x1e9a494c17105d5)) (q (w 0x8c0ab47b78f6e 0xfa2495c24f04a2 0x1f841f7492d873e 0x1eee3dd85108fc3) (w 0xe62497c16b04a5 0x13b2498c5b70ff2 0x24ce220842102ce 0xc522c0c58105e9)))) (q (q (q (w 0x24d620f8421004e 0x111a49bc43d09cd 0x20341f4493982d2 0x161417a480d8736) (w 0x6860d084708b0b 0x14421b7c36f0945 0x21041f744718c36 0x210c1f8461b86ae)) (q (w 0x16be2de85ae9087 0x1b222dec7ab0a21 0x14c19c47ab85b6 0xa3a49dc45d08b6) (w 0x23ac1df493d8b7a 0xafc15148eb8a22 0x10a4250493f81ee 0x250e1e283e89283))) (q (q (w 0x127a4a2c30b06a9 0x1f6c2884947887a 0x944011824e8fb7 0x252e13784ea9293) (w 0x842430c09b10c1 0x48c0aa4211824e 0x133620784cc82ab 0xff2267c40f099d)) (q (w 0x49c10743fd8252 0x64e0928192841f 0x6520cbc125032d 0x48c0ac4195824a) (w 0x132e20784ca82b3 0x82a106c1270419 0x1034242420b824e 0x111e2058446890b))))) (q (q (q (q (w 0x1222225c40b0895 0x102c2244489881a 0x1e9e28c87a68893 0xc4a21bc403086d) (w 0x100c21c431385da 0x10ee201843a8873 0x802261c4070985 0x1014239411f823e)) (q (w 0xe0617883808403 0xfe2188c2ed0621 0x9b434c43f98242 0x15ce28d857288e7) (w 0x1f1234cc07511a9 0x204c40e47c58a3a 0x206613688189027 0x20521f0c51d07c1))) (q (q (w 0x147447c481585c2 0xcde1778336903b 0x14234ec26d0d39 0xb6c41b40518252) (w 0x17e628d85f8906f 0x23c20bcc11d02f1 0xbc42be48d585de 0x23c628e89248afb)) (q (w 0x23d1c51b0f45 0x149c00045258a4a 0x629180008a4f 0x4aa291c5470255) (w 0x153409545478a96 0x152e2bf82f48257 0x144217ac58305e9 0x188c288454d8c4e)))) (q (q (q (w 0x14e62bd85388a23 0x15122a1c57b0a85 0x18342e045458af6 0x15fe30685888af7) (w 0x152a29ec60d0a79 0x180c2c0454b8c1e 0x160e2f485e28b03 0x151a000c5e90001)) (q (w 0x17a417a45478bd2 0x15062d8854085eb 0x14922c4c5b10b35 0x16c42c245258b62) (w 0x14de2bc85368b0b 0x149a2bbc5790aed 0x48c00745278af2 0x4b6096800e8247))) (q (q (w 0x3a094c129001d 0x49c0074125824a 0x15e634f800e824f 0x3a2cdc6af001d) (w 0x1af400745b18d6a 0x178e339800e8b83 0x3a2f4c6c1001d 0x18bc00746038d72)) (q (w 0x1e003813a801f 0x4ea005c00b0275 0xbcc1fc400d801a 0x10241fe413b8802) (w 0xff616087ce87f3 0x2462028c04f00a1 0xccc4a2460d8a2e 0x188e42385908c1f)))))) (q (q (q (q (q (w 0x189e16d826f0d8d 0x49a317c0ed1241 0x652339c00b000e 0x1eec24a469f809e) (w 0x136c3fd83988d5f 0x12940d884868d6b 0x176c28846b9893e 0x1b0616782e88d7b)) (q (w 0x2c00680070d29 0x1fee183857c8f9f 0x2352357c4670d5d 0x188c1de48f986fe) (w 0x246618283548c47 0xe62490c80f0b91 0x13f2492c3bf1092 0x2dc35a49458c26))) (q (q (w 0x253612b82e68d6b 0x253e15080f9041d 0x16bc2fa4951854a 0x9dc13d87ce92a7) (w 0x74c49349558dae 0x12ac22784f892af 0x1b22227c80f077a 0x12a41df46278c4e)) (q (w 0xe624acc4fd0c5e 0x7c091495b816e 0xd5c01e83c292bb 0x1ad612f86b492bf) (w 0x12aa296c52d09b5 0x16142e94961896a 0x258e0b789288ba7 0x259617382a909f9)))) (q (q (q (w 0x1fba4b3c4b70dc1 0x125a3f7c46f08da 0x95c26982eb03a6 0xb9c0d681f292d3) (w 0x25a426e496b85d6 0x181426b85eb0c0a 0x25b615e82e892d3 0x10f449a496f83d6)) (q (w 0x25ce23c84a092e3 0x25661e880ed12b1 0xef24bac22f0999 0x9b41734907920e) (w 0x23b619988ec92ef 0x25d628289750a15 0x115c228819d0401 0x1f3e36b87ce92f3))) (q (q (w 0x245e1e289170a15 0x149a4bdc2d30a15 0x11541e180430116 0x257c29340438666) (w 0x4ec259808d11aa 0x170c4bd84650086 0xf342c285870cea 0xc341e283c9078e)) (q (w 0xe641f4830b060e 0x22dc2cb87d9072e 0x1f0c3fc85fd108e 0x1b741b186211226) (w 0x1b3434986cb0daa 0x161a4afc6cf06f6 0xc1c18683c90086 0x22dc1cb8399077a))))) (q (q (q (q (w 0x188448987f9108e 0xc0c36d83830666 0x1b5c232847f08ea 0xe0e34986cb0daa) (w 0xf3428582d30ce9 0x1b341bd8383078a 0xd3c1f443838da6 0x211c3ec8397077a)) (q (w 0x188448987c30ff2 0xdec4af838312fb 0xe0e36686d30d9e 0xd5c3c780150625) (w 0xd8c238431386c6 0x135c0b0843692bf 0x1e641fb84a70f5a 0x17442f089790c42))) (q (q (w 0x23b41bb854b0b02 0x10de48988b70666 0xd9425181f10c61 0x1b822a5c3e906ba) (w 0xdec4be43838706 0xe0e1c186d08b03 0xf400a85270b15 0x1e3c1ab831306fe)) (q (w 0xc4e1b183bd0782 0xf661ec83db0605 0xe0a2c5c3f50965 0x179a1c1c6d30be2) (w 0x1f642a545d18a52 0xa2c1e1454b8f86 0xd841af84368517 0x57426c443787d2)))) (q (q (q (w 0x4ea2f0c433092e 0x86425684d90856 0x170c2f0812b042e 0x13f4237846d0b0a) (w 0x14bc1d683ab09f2 0x257c2fe8799101e 0x12dc31089130a22 0x119c27c45e786c6)) (q (w 0xf2c25b85e712f3 0xe0c2f3c913101e 0x1b5436586930dbe 0x25fe2f8895e92fb) (w 0x74c4c0c2d305d1 0x14bc4ba8465092a 0xd8c4be82f90a22 0x25fc1e68675078a))) (q (q (w 0x1a4c36f85e70dc2 0x152a2f3c6d50d96 0x22522a5c6e108ea 0x12dc26b84f90852) (w 0x203c31087990a96 0x1f641f4835d1226 0x11ac095454b8f86 0x13e427e821902c2)) (q (w 0x12dc473858509ae 0x1b6c476843706ee 0xfa41b0835f0a96 0x1f643cc880f0be2) (w 0x1b543e186211226 0x1b7436f86930d96 0x7c4174435f8bce 0x10de09d84ac86c3)))))))) (q (q (q (q (q (q (q (w 0x119423a80430db5 0x25d2021c6930d96 0x161c021838305f2 0xe641cb830d060e) (w 0x16bc45b86cf06f6 0x1b543e189130b4a 0xf1c1e483c50d96 0x1b741af83cb0dc2)) (q (w 0x1282021c5f10bce 0x12921afc4a3064e 0x4c1ad438383e2 0x1e3a235c30d0736) (w 0x149a2a5c3970772 0xd641aa80410026 0x12540cf84fa8bcf 0x25d616a87ce912b))) (q (q (w 0x12b425580950701 0x25f60f882ea812b 0x682021c0430da1 0x6862488497067e) (w 0xcfe27e87d307d9 0x10824bcc4b712f1 0xfb2191c4270646 0x88410749319262)) (q (w 0x9424bfc2a7054a 0xc2c1cb49838142 0xa8c0d3869e930b 0xaf40c482a4930f) (w 0x10e02186d29313 0x38c0728097015d 0x2be3d783ee812f 0xb924c5c5d30871)))) (q (q (q (w 0x1f4c27f498d84de 0xf5c15883ef0fa7 0x107c0138154931f 0xe7c27540278842) (w 0xf4c1d083e89323 0x107c19089349327 0xecc1d883028643 0x265613e82ea8767)) (q (w 0x1e461c483470f21 0x21f617c844310f9 0x13b40d6816b0f9d 0x10f428584a1098e) (w 0x1f3a455c4751156 0x139c27684c704fe 0xe8c32981a10852 0xfbc1f88387074e))) (q (q (w 0x9fe27886cb0daa 0x13b21c3c27d05cd 0x57c4c5499784fa 0x131c13484e89333) (w 0x11f4163850a84d3 0xa94050820e9337 0x267e214841e933b 0xc341b185e70739)) (q (w 0x24449b88d50dba 0x4ec25584b3096a 0x161c1bd86930822 0x1b5419885850b86) (w 0x10a420c49a18d96 0x235425a801709ce 0xe74232808b09f2 0x1b641fd830b08b6))))) (q (q (q (q (w 0x17f419783bf1342 0x165c2d285af0b96 0x1f0c31088ef0c22 0x16041d183a10f52) (w 0x10c34986d506f6 0x1b4437083cb089a 0x8bc26749a38da6 0x268e4d186ce934b)) (q (w 0x142a4d3c9330f9d 0x241a4d4c47d05ae 0x69c1fa8461065e 0x5ac1a387cf1276) (w 0x13b43e484b5098e 0x10f449b84a1078a 0x22ae1bd84751156 0x170c273813b12c1))) (q (q (w 0xc1c0d085850852 0x26a413f83e50a96 0xf241e383cd0cea 0x113436586d5078a) (w 0xd8c1bd841109e2 0x26820d0c8ab0dba 0xefc1de83a30742 0x16bc2fe81a10b02)) (q (w 0x16cc2f585970b4a 0xdec3d487c30c42 0x1b4c22686d10086 0x238c4ba41a19346) (w 0x684367427f8a12 0x12bc25a827e8343 0xe8c2c385e7011a 0xc2c1cb839d07c6)))) (q (q (q (w 0x1a4c36586d506f6 0x19d41e383c9078a 0x9ec276427f879a 0x26a413f86ce9157) (w 0x1b4c1e283cd0cea 0x16942cb89a30086 0x1b4431085fd0f86 0x1f2213fc1a10db2)) (q (w 0xd8c20c86dd0852 0x23542f3801706ba 0xe8404583310b0e 0xefc1de839d0746) (w 0x1b541bd830b0b02 0x16942cb86930d96 0x18842e587c30b5e 0x131c3e745e78da2))) (q (q (w 0x9fc2f386ce920f 0x1b4c4d181a10db2 0x9fe1bd86ce8343 0xf2c2f3c6db11da) (w 0x68436986e10da2 0xf40778526926f 0xdec18383c30b0e 0xb5c3e7403d802a)) (q (w 0xf436742d585aa 0x1b541e389170d92 0xc4a01ec6930d96 0x23b44af837b062e) (w 0xd5c2328469007a 0x1b741b1878f0922 0x1a4c3658411087a 0x24dc36983330086)))))) (q (q (q (q (q (w 0x165c3d485eb0852 0x68436d87c30b5e 0xc2c36743138da2 0xc4c36c83f7082a) (w 0x68436d86210b96 0x12044d343138852 0x124418c8998862f 0x1b741b1878f092a)) (q (w 0x1b2c36a8465062e 0x246218bc41109a2 0x246624f841f06ba 0xd8c3c7803d06ad) (w 0x131c18b89190dba 0xf61e383c909ce 0x245c364827f0515 0x1b641fb845108ca))) (q (q (w 0x16bc2fe88b7007a 0x188448985eb0b2e 0xccc1fc87a90f86 0x1b4c36881a10db6) (w 0xf61898043126e 0xf436881a10bcd 0x6861bb88f8807b 0xf41cf85810d9d)) (q (w 0x19d213fc6d10796 0xa2e1e283cd1352 0x119433a82d50a19 0x257c24883c5079a) (w 0x1ea436e85eb06c6 0x10a426f843d0882 0x1b8401e839f0da2 0x1b7216ac04304fe)))) (q (q (q (w 0xc4e1ae83630f92 0x1094129802511bd 0xa2c3e78271029a 0xe7c36886cf0b02) (w 0x1b8416a8269007a 0xc82021c04304fe 0xf4021828b87f2 0x39c089404385aa)) (q (w 0xdde02e80b1062f 0x16bc1ab83990786 0x12463e185970b4a 0x19d41e2847512f5) (w 0x2e446a45e7879a 0x152c1cc830d060e 0x1f0c24885970b4a 0x16041e385e70dba))) (q (q (w 0x1b5418986cf06f6 0xf41cf86d10d26 0x1b1c16a827f0dc2 0xf416a828b0086) (w 0xdec4c240438da6 0x1f0c2d286cf04ff 0x1b441cf80430db2 0x189413f403d807a)) (q (w 0xa2e49980268087 0xb561b1846711e1 0x141a189c1b50a11 0xaf417244918902) (w 0x160615889588a97 0xc0a2f3c35d08e1 0x12d4274462588ee 0x132626484ea8f93))))) (q (q (q (q (w 0x23c625a827d09d5 0x141a47cc4c50605 0xe9c4ad491788fa 0x13b4139828a9233) (w 0xdb408c83ee84e7 0x24ce25a84ee8517 0x18c249bc58d0929 0x1e841f649598232)) (q (w 0xb4416687ce8f43 0x258617c83dc92b7 0x5062178141082d 0x124a217c95b0a11) (w 0x25d6172842903a6 0xf024bdc26f05cd 0x82a4c2c7c30b5e 0x31c128420b8442))) (q (q (w 0x268621f88f49333 0x9ca4d1c33b066d 0xf436649a7887a 0x26a61d283f0807b) (w 0x135a4d5c3cb0da1 0x16942ff49ad8c0a 0x26c612b8910935f 0x12124d9c4e105cd)) (q (w 0x163424b49b585fa 0x26e61bd8398936f 0x1ad24ddc37b072d 0xa424dec4b706f6) (w 0x7d412749bf8fc6 0x270e4ad82e69383 0x10ba4e2c4c709d5 0x1422217c44509be)))) (q (q (q (w 0x7bc3e7895b098e 0x10bc24f84a50902 0x256c1a58506885f 0xca422284df0606) (w 0x13a24e3c3890dae 0x127c280848112aa 0x146c36f842f138e 0x145c370851d0dba)) (q (w 0x142423f88f8885f 0x110c222895b0a16 0x131c27745018dae 0x12040f789550f9e) (w 0x241a47cc49f094a 0x256c251850703d6 0x126c4aa82e4920f 0x11144ad89070902))) (q (q (w 0x146c36f842f11f2 0x145c370851d0dba 0x142c47a895a885f 0x25541c584e891f3) (w 0x23e423f84810606 0x1b5c19287910a02 0x147436e851b0dbe 0xc9621785170dc2)) (q (w 0xd1c283838f0605 0x1264222850112b6 0x141a193c6d7064e 0x256c3e7847f898e) (w 0x140625088f503d6 0x2554277850305c9 0xc9c280849d0902 0x146c36f842f064a))))))) (q (q (q (q (q (q (w 0x145c370851d0dba 0x131c27443258da6 0x7ac0f789550f9e 0xdec2ce8918864f) (w 0x2dc2d5442f8b66 0xf6192803c8a03 0x141a192c1b10a0d 0x74c17245038456)) (q (w 0xf5c3e983ec8b57 0xd8c49184968f23 0xb2c33a83d70d9a 0x74c0b781ad0f9e) (w 0xf428782eb05ce 0x1b741cf84e50852 0x16d2272c6d30dc2 0x1f4e1f6852b8a56))) (q (q (w 0x139419489630895 0x23e61c584ce89cb 0x24dc1f0490789d2 0x8bc27443e186da) (w 0x94c06582109247 0x258e3638937849e 0x19d24e3c6c905b6 0xf5c19f49c98232)) (q (w 0xf5c08c833e9397 0xb9c49184ce939b 0xfa24e7c4e90716 0x1b341e58363085e) (w 0x1b1c32986d10d9e 0x143c4e7826f04fa 0x1b4c37086dd007a 0x258a217c4e5073e)))) (q (q (q (w 0x1b243e782db02ca 0x13960d682bf0596 0x47a3cec42b0f39 0x12ac2568379046a) (w 0x148c2e2855b0276 0x1b3208fc7ef0a52 0x156e1f4837986c6 0xf5c27e86190fb2)) (q (w 0x143c27284b70cea 0xe7c36982a9007a 0x1b7417382eb0dbe 0xb6c49f86c889cb) (w 0x1866132821f0d8e 0x194c1e280dd0215 0x18c41b687c507d2 0x18643e781e9035e))) (q (q (w 0xba40b5839f0a1e 0x9ac36340dd807a 0xb3c36487cf05b6 0x14b230cc227057e) (w 0xf5c4b1c50f096e 0x186615486190cea 0x372439c8730b6d 0x12dc26d860b0fb2)) (q (w 0x1b7412b839f0a1e 0x143c2ad40dd807a 0xf5c439c873007a 0xf428780dd0cea) (w 0x37636e8257073e 0x37412b86190079 0x1b8421786df09ca 0x1fba06ec39f0da6))))) (q (q (q (q (w 0x47a217c4c1097e 0xacc15884330862 0x136c26b87a7056a 0x12dc27e897909f2) (w 0x203c2d9861d0a1e 0x47e2db87990b6a 0x143c219826109b9 0xdac21884968567)) (q (w 0xde424b44e58a1e 0x1b7c272842f0866 0x13f427f84b509d6 0x16e42da852f101e) (w 0x143c34986cb0daa 0xb9c15482eb03a6 0xf4287855b007a 0x12d427585f086f3))) (q (q (w 0x143c2da880f09fa 0x139617389ab0552 0x271c1f782bf1391 0x5940f6863106da) (w 0x143c275822f0f9e 0xf417382eb035a 0x26ac1bc84e50be2 0xefa1bcc6dd007a)) (q (w 0x10a424b44e581da 0x1b4c06e837889f3 0x253c4c440dd8dc2 0x46c1f084670db6) (w 0x7a40d386530c62 0x9bc4aa827704fa 0x74c01e850f0c4e 0x156e43986de86f3)))) (q (q (q (w 0xf428782e906f2 0xaf44aa437984ae 0x143c1bc855b0c4e 0x1b744d58257007a) (w 0x156e1d386ce86f3 0xde42f8827d0ca6 0x37636986e101ba 0xf3437d82c90ced)) (q (w 0x62c15243798796 0x18661bd89048be3 0xa9a36dc1190ced 0x10cc3f747a7831a) (w 0xe9c37448738862 0x26260608655129f 0x1ffa4d5c3330dd5 0x271e378800d0016))) (q (q (w 0x24124e4c1e70395 0x1c4e349cf879a 0x274e1fa841e93a3 0x7324eac18d0549) (w 0x5640e849d783ba 0x1e6426b48b39166 0x276e2ce888093b3 0x118c22e83450671)) (q (w 0x2106420835693bb 0xbaa4e8c6f113a1 0x27860f689df84f2 0x271e16782cb138d) (w 0xb2c4f1c27505cd 0x1b060f486c093cb 0x27424f3c2cb05cd 0x10624f4c2cf0596)))))) (q (q (q (q (q (w 0x42a3d9c4dd0f66 0x56204cc1090132 0x52c0e5410982d2 0xaf415d89d093d7) (w 0xa9405082a093db 0x27c61b186e693df 0x27ce37b83670c65 0x27d613a827913a1)) (q (w 0x27de17482d105d6 0x2322048c09102f1 0x12b241cc36d1072 0x89410749f983fa) (w 0x15662ac81be93f7 0x49a4fec34106e5 0x66c44149ff813e 0x25fe0c5897e8337))) (q (q (w 0x2806092812303a1 0x107c213816902a9 0x280e0fe823c883f 0x2816382817d0ebd) (w 0xa3241ac835051d 0x844128456b8ad6 0x232c2c683f2940f 0x16360fe84ae87e7)) (q (w 0x1dca468c17511a1 0xfec22f4a0990d2 0x283640081ba9417 0x100617984011105) (w 0x6fa507c1eb0a95 0x15ac0e04a1180ca 0x7c01084268ad7 0x285621484929427)))) (q (q (q (w 0x6ec146813d1381 0x27fa4e0c8010a66 0x285e129824f019a 0x226250cc43d0841) (w 0x55c098812f02ca 0x2266128824f019a 0xa3247fc35d11fd 0x7de16d81f70556)) (q (w 0xbaa241c4830a15 0x21ac3124a1b82ca 0x21ae11082108c4b 0x15602a80571105) (w 0x15e22e834508c5 0x125a1a2c30b06b1 0xf5c1f64a1d86ce 0x288623c845c943f))) (q (q (w 0x1e7a511c36306ad 0x22fc2a6479f8a3a 0xf343f083c0917f 0x76400347e18a1e) (w 0x7643394a2583be 0x4940e54a2783be 0x1c091800b000e 0x1c3f44a298016)) (q (w 0x1aa2515c7090016 0x1fa2516c00b000e 0x1baa3f4c7ff05b6 0x1eaa517c70305b6) (w 0xb7436347ab85be 0x1eae13687ab08e6 0x28c60c580750399 0xba4089829b0399))))) (q (q (q (q (w 0x28a2519c077018a 0x28c65198a310d62 0x1dbc1d283331039 0x1cb43a783cd0ed6) (w 0x1a1c49d84a10d4a 0xba408982bf00ba 0x1dcc3ad80c101f2 0x102417f840b081a)) (q (w 0x2412518ca31001a 0xf343754a33874a 0x72c024895c946b 0x25b45184049839a) (w 0x257613c827d04ea 0x27b415e82df0f9d 0x9b44ae82e912db 0xba24aec27904ea))) (q (q (w 0x258a3d5c95d0f56 0x1bb41eb86f91016 0x27a433b86fb0552 0x9e413e825713ee) (w 0xfba4fbc26d05d2 0x18d41b281190a56 0x143c0e680730dfe 0xb3c0d4867907ae)) (q (w 0x28aa295c2e90552 0x1c442958a31801a 0xb6c38487050d3a 0x9d44ae87ab13ee) (w 0x1b1a295c27904fa 0xb6c16e89f503b2 0x7144f7469d84da 0x1eae06080f90226)))) (q (q (q (w 0x1eac4aec20f0545 0x49409382a093ef 0xccc3f04a3781f6 0x1cb43b5836d0232) (w 0x1d3c343893b0eb6 0xbfc20686410ede 0x3dc51b8a250812 0x79c3d589f701ce)) (q (w 0xb8413a826d03ca 0x1eae295869d1032 0x1f3c4fbc1a712a1 0xb7c4fb89f4946f) (w 0x1a7440c87ab146e 0x9d4136852b05c2 0x27bc024452b84f2 0x1eae0068a288d3b))) (q (q (w 0xd5a34ec69d0549 0xd9c19988cb0b1e 0x141c1c784cc9033 0x2062514c50b13ef) (w 0xd2424348198a1e 0x1f821a4c4a1094a 0x4b23f0c33306ca 0x1f82096c07500ee)) (q (w 0x1e8426d4a3781da 0x28e608c87e08f43 0x143c1b283330c35 0x28ee19183148c37) (w 0x72a51ec2270541 0x266a51fc16b02ce 0x266e163847d13ee 0x28ca4fbc305084d))))))))) (q (q (q (q (q (q (q (q (w 0x2542519c50f06f6 0x230c2664a41858e 0x290e1e6861a9187 0x1d6434887370f0a) (w 0x61423e845c948b 0x60445882a4948f 0x28f610f8a3c9493 0x1cca265c8c30995)) (q (w 0x1a42461c36506da 0x194a525c3cb079a 0x273a526c675022e 0xebc3264a4f8a1e) (w 0xebc32f4a518d1e 0xd944214a538eae 0xdb43d148438a1e 0x1b7452ac11b0f47))) (q (q (w 0x194c31886d90da6 0x1d43f446d98dbe 0xb6c4e84a5780ee 0x186c3194a2b9456) (w 0x296637a86e70dda 0x296e38283cd0cf1 0x29760ec81a905d1 0x344e882db0e11)) (q (w 0x297652e81ca94bf 0x562530c4750941 0x7340e5807702ce 0x299646a8a2e94c7) (w 0x3a079c0f30209 0x299e03b807300ea 0x29a641f88d506ad 0x1bec37683d714b1)))) (q (q (q (w 0x1d6a52cc6770dd6 0x1a535c6870fc2 0x1a3a536c27704f6 0x1a0c344864d0f46) (w 0x29b43d1875694df 0x197c3a587510eaa 0x1cd2538c2570e9e 0x1cbc3998a6d0f46)) (q (w 0x95c396865b0e56 0x1f8452888e08f47 0x2386199850f06ca 0x12ba528c3cb0df5) (w 0xb7c4aa4a738c3a 0x9ec13b826f13a2 0x188e311835a94eb 0x1baa53bc60712b9))) (q (q (w 0x1ffa53cc6d105be 0x1bb23ffc69505be 0x1d6253dc6d305be 0x29f6525868107ae) (w 0x1a3c3c187e10c91 0x143c3d04a7f8e6a 0x2a0e10782a69503 0x26f61d4850f1379)) (q (w 0x2a1637b82df0db9 0x2a1e37482df0d9d 0x2a261e8837b1249 0xba40b581a70f9d) (w 0xd9c03288049517 0x27c4ae48058616 0x26e24aec2a30c0e 0x23d454245a18b42))))) (q (q (q (q (w 0x13fc26e846510e6 0x16d42db880f0f32 0x130425f811707da 0xaa415f852d0cee) (w 0x1be40b8816b05d2 0x1b9412b850f0502 0x29ec1d386ef0d2e 0x14b6543852b0caa)) (q (w 0x2a3617481a70549 0x27b613d8a7513da 0xb041bc852d0df5 0x27b4140816b05d2) (w 0x1bac53d852b0c0e 0x14b61bd8a4e86f3 0x39c07b8677022e 0x29ec37583a706f2))) (q (q (w 0xde6543852b0caa 0xf0418d88d50d99 0x16742d480d70736 0xdd42df85b30a86) (w 0x293449283ed06fa 0x1b5412b850f074e 0x14ac32980b70d26 0x29e407b80e7150e)) (q (w 0xb7c07d86950022 0x35e53d80f906f2 0x19d406b83cd14f5 0xde416f80f714f2) (w 0x25544de86de81af 0x194c37080dd12de 0x20b218dc52b05be 0x181c18d82c11516)))) (q (q (q (w 0x35c1bc82df150e 0x35e1bc82df0da2 0xc6e12f83a912c5 0x25b21bcc50f1261) (w 0x1e40f689318576 0x1fea03cc2eb05ce 0xde419e8335061a 0x1941f0881d1086)) (q (w 0x18cc3738989022e 0x1a5c37786770caa 0x292c54280dd05be 0x24c453d81ef03da) (w 0x3040e982bf0582 0x44c17582e70162 0x2a1c53c80d70a1e 0x1e606b87ff00f2))) (q (q (w 0x27c418581191089 0x1bcc33b86330dce 0x2a1406e842505be 0x24c452581ef02de) (w 0x29ec54382bf0582 0x1c400f82eb05ce 0x143c089805d0042 0x20123fdca7901ae)) (q (w 0x18cc3738655074e 0x37421282df0de6 0x7bc0f6816f150a 0xb9c53d82c11262) (w 0x8c0628a8705d6 0x35c3fd80b1004a 0x1bd40c88a82804b 0x18cc37380651032)))))) (q (q (q (q (q (w 0xb0400480dd05be 0x7bc0f68a850576 0x35c17581d31042 0xb04012807914f2) (w 0x35c17389310576 0x4641b68844804b 0x19dc31986e700ca 0xa452582df060a)) (q (w 0x43c0868a7b01ba 0x7bc0f68a850a1e 0x35c175816502da 0x3ec07c87ff01ee) (w 0x24c401282c114f2 0x38c44780de804b 0xb9a018c0c50062 0xb9a012c0d7004a))) (q (q (w 0x1c29580798576 0x77c0ec866b0ede 0x25a06bc02503ce 0x74418083b50036) (w 0xb9c15d829b144a 0x1dc062852b0226 0xd8c08f83e8876b 0x198c32786590cb6)) (q (w 0x9428780d7076a 0x35c1da864c81af 0xa6c17440d7804a 0x73c01181130cb3) (w 0x19b23fdc077039a 0x943fd80d7076a 0x21a415d8a2481af 0x199453647ff85ce)))) (q (q (q (w 0x1ffe0ec87ff0a56 0x9453e87fb01ae 0xbac3ff83b481af 0x201633787fb8a56) (w 0xed629583b505d5 0xed433683a50cb9 0x19940c08a6c876b 0x1ffc4ca81cd05d6)) (q (w 0x201406b8077076a 0x1fec33040d7804a 0x125206bc02501ae 0x119c1b383c112a6) (w 0xd2c24243b58666 0x1424283818d0697 0x19a23fdc22b147a 0x1934330865b1472))) (q (q (w 0x79429586290cbe 0x63414d82e905ce 0x87c140429b81ce 0xb9c3ff82a10a56) (w 0x7440a480250582 0x35c03b829b039a 0x87c151429b804a 0x199416082e7144a)) (q (w 0x44c01180c5039e 0x9403b80d70536 0x9407d897e81af 0x1ffe0128a010537) (w 0x201607c80c10225 0x49c15347ff8ffe 0xbac410c075038a 0x206441587d6908b))))) (q (q (q (q (w 0x7142e089dd0c06 0x20cc17581d303ce 0x299c09486a1108a 0x1d402e852b036e) (w 0x26c44847d7804a 0x30417581c5054e 0x1cc3eb80f90183 0x1f5e012852b0ffe)) (q (w 0x3415d8207053d 0x81e0e281d903be 0xd5a3ffc1190c35 0x20661b388c9107a) (w 0x198432f81191485 0x174153818d0cd2 0x1cc31480f90cb6 0x344f58a62907b))) (q (q (w 0x87c17482bd052e 0x3e410382eb107a 0x199401280750ca2 0x20f606b87d70c9a) (w 0xbac422c167039d 0x292415d800d03be 0x3e4089809f0546 0x1f5c14d8650911f)) (q (w 0x199441e888f01ae 0x35e01280d70fae 0x1f5e089895d05cd 0x1d4328820705d1) (w 0x3dc15f87d700ee 0x20f606b80250cca 0x302448c30b1085 0x35c07b883d0a56)))) (q (q (q (w 0x306012807300ee 0x30441082bf05c5 0x35c01280f700ee 0x2802060c83d0a56) (w 0x2014089829b018a 0x35c41e80c101ee 0x71415240c1804a 0xafc3eb80d785d2)) (q (w 0x277214dc02501ee 0x1ffc3018805831a 0x4a435586a9079a 0x1d453385e30d42) (w 0xa6c012805d00ee 0x45c1b283f28fff 0x1dac39683d7074a 0x28243ad86410ede))) (q (q (w 0x205c512818d0d0e 0x7940f382e10ace 0x8c0e781d103a6 0x1f5c16082bb019e) (w 0x143c14187ff0226 0x3040688025036e 0x28f417340cf8536 0xe9c30c47d78576)) (q (w 0x289230cc0e7022e 0x1ffe0c680490fae 0x20863ad86ab0ebe 0x1a1c2f187ff0d15) (w 0x1d0c3ff87d4907b 0x27743b547ff8e7e 0x1243eb8a250812 0x18661e686189263))))))) (q (q (q (q (q (q (w 0x20cc3a9818d1261 0x208441e87ff0c32 0x1dc0e8461981f6 0x9428786188fff) (w 0x1866067829b0182 0x18f43b2886d0769 0xed6287872b0ec2 0x1d62410c1170fc1)) (q (w 0x20ce23284670a0e 0x22402a835300fd 0xb41cd839908aa 0x150c2ce887501aa) (w 0x12542fb85eb0a72 0x4541b383a91066 0x1d543ab87390e52 0x1a9c38c874d0c76))) (q (q (w 0xd9c2eb402d8d02 0x29fa02ac50f0666 0x20843b040d5875e 0x1521a9c68d0e66) (w 0xed4395850708ca 0x18e408b8a328a87 0x1e8a2ebc62b0c92 0x175c08d8a6f0fc2)) (q (w 0x79c0ec81e501a2 0x454538471984ae 0x1d3606886810c76 0x29f438c83530bad) (w 0x1094283874d076a 0xdc17b832d090a 0x74c22680d10052 0x77c0f381d903ca)))) (q (q (q (w 0xde05b88fc8053 0x238406a86e70e4e 0x34428788c30236 0xd8c01b40d5889a) (w 0x191c31c81170752 0x18ac31986490c6e 0x1ce405b802c806f 0x35401b402d8dd6)) (q (w 0x150c31e40378a1e 0xc1401680370ec2 0x1f5c0ba81c30052 0x95c536822b021a) (w 0x289410982bb05ce 0x39c14d80c10a1e 0x1dc0088619019e 0x79c0ec81e503a6))) (q (q (w 0x29ac3964029804a 0x19043a781150c82 0x3040f280290d0e 0x186406780e70536) (w 0x19640244029804a 0xa601280cf0052 0xa4012810f1401 0x1eaa014c0cf01f6)) (q (w 0xb615e82bb147e 0xde17d840b1269 0x59c00681590812 0x12600282bb05d6) (w 0xa8c0128a49039e 0xa407c8113013e 0x1cb42338054819f 0x19043b7876b0e9e))))) (q (q (q (q (w 0x7940f38817111e 0xb0415d80cf03a6 0x6340ba82a3036e 0x3e4089809f054e) (w 0xba202ac0250052 0x33e160882d038a 0x21b206ac0f901ad 0xccc40c40d794fa)) (q (w 0x1d7c3b0863d0eca 0x1d5a086c05d0e56 0x1ce4006827b0636 0x43e3a787590dd6) (w 0x5c441c83490e65 0x1cb4393800d074e 0xa6e08d850f0c36 0x16cc183830d14d1))) (q (q (w 0xde41f6884306ea 0x1da405b83a706ca 0xa6c3a187310d6e 0x143c08d8a4514b2) (w 0xd24323429b810e 0x341d3881d02e2 0x190431b86390666 0x43e087829b0c8a)) (q (w 0x340b883490219 0x143c087875b0e96 0x33c039805d0182 0xaec15f82bd0552) (w 0xa407c818d01aa 0x9402a81c505d6 0xafc07c80cf01ae 0x94014805501aa)))) (q (q (q (w 0xaf402481ca821b 0x434012805501aa 0xc6c50440498052 0x159c4088817040e) (w 0xaec06b804905c2 0x33c06a82a9057e 0x30401281b70506 0x9602a802901f2)) (q (w 0xa628783af0fa5 0x21c2024c27b05d5 0xf4437540558b3a 0x12fc43989b68183) (w 0xdb44e683e10f8a 0xd2c28440cf822a 0x1fec17340d58a0e 0x46c1f0410d8576))) (q (q (w 0x8c0e7410f875e 0x94c12789ff003a 0xf641a383dc8047 0xca449c4207871e) (w 0x13b214dc4e909d6 0x133c1c582f91272 0x6c40e5431b8536 0xd8c1f743478356)) (q (w 0x73c02581968697 0x59c0978a3f032f 0xb04172435382d6 0x141c103850a871f) (w 0xed621e84a0840f 0x21ba242c05d0399 0x1a7c30344bf865e 0x175e13d838e8a87)))))) (q (q (q (q (q (w 0x141a30cc27109d9 0x45c474461b88ea 0x1c6619983c08cb3 0x6fa3a6c17d08a5) (w 0xea435a45578aae 0x1e8e137854a8d6b 0x21443b2851b0f15 0x1f86137824e8faf)) (q (w 0x1ed61fb87b50a21 0x1fee16e80ed1309 0x195a408c52b01c1 0x139240bc7110752) (w 0x253c376481986f6 0x208616d865505b6 0x13b2419c1c705d5 0x48c50b483984de))) (q (q (w 0x6b4512800b001a 0x13ac17382eb045e 0x282241ec26f10d2 0x1982428c75b074a) (w 0x1d8a436c3a50752 0x21c6436866d074e 0x223e39d83af0cb9 0x20f4438c8710e8e)) (q (w 0xbaa470c821073e 0x24e60ef893184d6 0x24da410c82111c2 0x1c9a470c131028e) (w 0x13ea4a7c65b074e 0x248420b45358a6a 0x1d7c1d386689243 0x2556005812292a7)))) (q (q (q (w 0x25760ec82d105c9 0x72a4b1c1b50f55 0x156c369496d8096 0x156e16e88210ca6) (w 0x6b4116816d0f9d 0x204407182e705d6 0x14ac1cf86c7018e 0x1a944288a269043)) (q (w 0x204412882230136 0x7640ef839f018e 0x202a04dc52b05d6 0x26c4e8822f09d6) (w 0x7640ef82e7073e 0xb74410852b05d6 0x73a04dc55b05b6 0xe2c312422392da))) (q (q (w 0xe2e276834909d2 0xdec4dc89af0965 0x5bc0b481ce8ab7 0x202e22283488c4b) (w 0x29b4005800d0c05 0x204613d82770ed6 0x23f2410c0fb0be1 0xc2c42d48518616)) (q (w 0x21c24b6c3990736 0x44a4bfc39f09da 0x3e4091498581f6 0xef24c2c9850226) (w 0xedc273498987c6 0xbec20783010816 0xbb4183898a936f 0x9f448d498b8806))))) (q (q (q (q (w 0xf1445d849493db 0xd8c3d4895f0bd6 0x7bc0f589d09177 0x7a40f689d093e3) (w 0x27d613689f493ff 0x232a436c86d111d 0x34339488f8a2a 0x21ee289887a8ce7)) (q (w 0x28aa464c5151191 0x102402848cb94be 0x21f617d887c80a3 0xd2a090c1210801) (w 0x4d44cd434b8a3a 0x43609a810c8803 0x28da14dc8690535 0x4c4018499b8232))) (q (q (w 0x202e097880a8063 0x1eda4c5c30b1315 0x144c47347b78a32 0x257e28e895e91cf) (w 0x1fba2f0c5190bc1 0x14741f047ef880a 0x21ce201887287c3 0x10ba4e6c5171399)) (q (w 0x14541f9442f880a 0x43e28d810e87e7 0x27024b4c51912d1 0x145c4c949c185ba) (w 0x25e628c89789327 0x263a018c0050061 0x79c193498f8a2e 0x22ee28e88ba864f)))) (q (q (q (w 0xc2c1b2806506b1 0x28c63848a309457 0x299202ac0551375 0x10ac4b4417f82fe) (w 0xb9c0ef89c69467 0x195433b852b05d6 0x143c1f8811b0232 0x1cc31980770136)) (q (w 0x271e16d82dd0d8e 0xba437582d314a1 0x45c319867703ca 0x27a436d4a378236) (w 0xb9c0f281df0c66 0x28dc32a852b05d6 0x16cc37683e907e2 0xb74363809b0a1e))) (q (q (w 0x10d42a346db85b6 0xe14051853b05ea 0x3b452781030112 0x1bbc34b86e50136) (w 0x232c10981e70dee 0x18cc08c81d903be 0xb74363828303ca 0x14bc24b8a2f05b6)) (q (w 0xfc42df85b90a8a 0x263c1eb846f08da 0x19dc37d89cd0232 0xb9c15489e9059a) (w 0x26c28780d10a56 0x1bdc0f2863303a6 0x7640ef88cb03ce 0xa0c16d82dd0d8e)))))))) (q (q (q (q (q (q (q (w 0x33c27486f88113 0x8bc16686770df6 0x143c15482e113d2 0x84c37786970dca) (w 0x19540ec81df1196 0x794319809b03a6 0xb7436381e70dee 0x1bea051c2db0506)) (q (w 0x10cc26d842f0a0e 0x8ac13b86f90862 0x10a405182e704ae 0x11942978799092e) (w 0x1f141f085b90b6e 0x232c04486550236 0x7640ef86330dee 0x143c0e981e503ce))) (q (q (w 0x1b9416e86c70136 0x28e16d82830d2e 0x89c42288b11195 0x1b1c05182eb05d2) (w 0x28e16d828305ba 0x143c13d817f0df1 0xd5c37786970136 0xc341838257010e)) (q (w 0x20fc1ac82830dd2 0x14b2067c2db0db6 0x27a433b86eb01da 0x1954374811b019e) (w 0x26c17582e90a56 0x1b1c039863314ae 0xa0c16e86e700ba 0x28c4e385b70f32)))) (q (q (q (w 0x220a067c2db0dda 0xac0b1803b034a 0x84c08d808100fe 0x232c32a8495092e) (w 0x7640ef80890dee 0x14bc06781d303ce 0x18cc2df85b90a72 0x1cc4e38357010e)) (q (w 0x28c02e86e714ae 0x1b1c141850f0dda 0x1bbc34b86e505ba 0xae36d883f05b6) (w 0x235201dc50305cd 0xfdc20b407f86ea 0x22600180fc8103 0x28e0f281e713e5))) (q (q (w 0xb6c01583630dd9 0x18943fe88ca819f 0x128c25281cd0356 0x1b1c05180cf0dee) (w 0xd7416d828305ba 0x33e16d86e70056 0x128c252817112c5 0x1bdc17582e90ffa)) (q (w 0x1cc051863306ce 0xac1ae80cf0dce 0xb6c16e86c70de2 0x6d43d587ce8057) (w 0x28e25284a30816 0xbac17487fd04d6 0x33e1ae802b05ba 0x192a07ec50f0f21))))) (q (q (q (q (w 0x19f2081c73706ca 0xb920b1c62b06ca 0x6963d5817f84ca 0xb6e13582650f55) (w 0x106217ac2f7090d 0xf862e383758616 0x9fa21ac0cb11c9 0xfa4243c5b30b3a)) (q (w 0xce229cc50f0a07 0x266c3a8453b8682 0x1de43ae86430d12 0x190e11082508a8b) (w 0x1a5e17f840d1275 0xdec39346c78812 0x9bc26e86de8db7 0x263c37046ef84ae))) (q (q (w 0x1f3a3c8c4650902 0x1372422c26b04ca 0x23962db87991282 0xbac17482cf1089) (w 0xfc43c888e49277 0x9bc4228a4d0dbe 0x26c28782570a56 0xb7433a80cf0056)) (q (w 0x1e4625b89cc819f 0x55e108800502ad 0x1282067c0cf05d5 0xbaa108c40b081a) (w 0x54422488e584de 0x6d40e584a106be 0x1ff43d5802b0352 0x6141fc49418422)))) (q (q (q (w 0x1cdc185877e92c7 0x24c44a082e8931f 0x24ec06749418056 0x1b4c16e89410056) (w 0x2192067c2dd1282 0x112249dc151028e 0x143c4e542f585ea 0x25060a8829a8893)) (q (w 0x21aa4e3c8e50055 0x272e129824f013e 0x27ce21083230895 0x27cc204896305b5) (w 0x271c067825304d6 0x4924b1c1cb0056 0x258c00e8a378196 0xac0e781cb0446))) (q (q (w 0x190452a875a92c7 0x1dbc3b3877300e6 0x14ac52e82db0cca 0x271c067802b04ae) (w 0xb8a16dc1cf12c6 0xb6c12789370442 0x192216dc02b0506 0x224639a87471122)) (q (w 0xc2c21589db0735 0x143c42849638a1e 0x276e21a800c90a3 0x28e63bf842b0f15) (w 0x1eac52a8a671161 0x16c42f486b10ca2 0x13c0894a438b82 0xba45218075039a)))))) (q (q (q (q (q (w 0x1eac03a88b09487 0x290c174875b0d56 0x1cac1f089689487 0x1e543ae87630e76) (w 0x271c067809b0ec2 0xac16d8151027a 0xb441678a4a87c3 0x1a42522c6a50e72)) (q (w 0x45c1e582d1059e 0x1cb432d87290f56 0xfa41f88a450616 0x182c2e387d90832) (w 0x143c21584dd12d2 0x12fc40e496985d2 0x17403980d70a8a 0x1eac45882d1059e))) (q (q (w 0x51c04d87670e5e 0x12fe01582db02a2 0x1cc34781171121 0x1eac45882cf00ba) (w 0x12fc4b487730cda 0x95c09e89c70136 0x51c17582650a56 0xba41f0802b05b6)) (q (w 0xb3c06b8538897f 0x1d143aa87ab05a2 0x12fc3b787330ef6 0xbac132809b05d2) (w 0xb6c015814702a2 0x1d8a1f0c3e1019e 0x12fe3c3873506c6 0xba22a2c50f0f65)))) (q (q (q (w 0x1e1e03980850366 0x343b083650c8e 0x1ece1ae876f0e66 0x2076395830b0e75) (w 0x1cb431b87870019 0x151440e836306da 0x26c52187b30856 0x95c1ae814f027a)) (q (w 0x5440a384bf04ca 0xac16d82eb0492 0x12fe06789c707c2 0x1ecc39783630eb9) (w 0x9242958a43097e 0xf84175825704ca 0x53c0a389c7019e 0xb6e01582db02a2))) (q (q (w 0x1d121f0c3cd0c75 0x1dec04d83cd0a72 0x1e4225fc02b02a2 0x37229cc09b0562) (w 0xb6c16e84f1019e 0xba41688844819f 0xac06786e105d6 0x24da067c2dd05b6)) (q (w 0x14c0c942db829a 0x10da029c45d08b6 0xa1410c85230af6 0x1a4c447846f09fa) (w 0x125420882dd0daa 0xa1628780cf03a6 0x19d221bc2571139 0x1b3c36889111032))))) (q (q (q (q (w 0x95c26982850dc2 0x16cc30e85a905ba 0x16e429785b5101e 0x10cc287809b07d2) (w 0xab40ce8292850b 0x161c25d84a90a52 0x13941e08385067a 0xb7436586d50d26)) (q (w 0xb84283429381da 0x19d414986d088b7 0x16cc2d485bf0a66 0x12542db879909b6) (w 0x26c1f485b90a5e 0xb7428780cf03a6 0xa4c16985068527 0x136c25a842f0dc2))) (q (q (w 0x1a4c2198431050a 0x16dc3cc82dd0d96 0x16e4297849508ca 0x33c0e9809b07d2) (w 0x5344e142858a1e 0x189c06e8269126e 0xb7414182850dbe 0x9a624584290056)) (q (w 0x256c142c84505cd 0xa4e06e81ed03d2 0x1516245836d0c62 0x4c42dcc165126d) (w 0xa0c245884503e6 0x189e16e802b019e 0x26429583930159 0xf3433a89110216)))) (q (q (q (w 0x3741e2850d0da2 0x4d40d681af0362 0x151413482930c4e 0x122c16e80cf0056) (w 0x256c16685b88133 0xa0c173802b019e 0x26436940ad85ba 0x14e436f409985ba)) (q (w 0x8bc16584e90cea 0x10a44e182e7109a 0xac42281f10c62 0x1b740f581ef0f9e) (w 0xb7436980cf0132 0xd941e683e88133 0x143c36686d10da6 0xb62134c09b05ba))) (q (q (w 0x33c17381ad015a 0x151424b40ad8506 0x33c0e9802b0a1e 0x1bba1c9c09905ba) (w 0xb74015809b0a1e 0xfc414989588c4f 0x15141c985f50fb2 0xac04d850f0dba)) (q (w 0x270a149c2dd019e 0x10f4274454585ba 0x12d429c86df0d27 0x18c404d82b1139a) (w 0x19d4369829303e2 0x213229cc2dd019e 0xa4c24585390a8a 0xb7433a80cf0da6))))))) (q (q (q (q (q (q (w 0x9a2056c0ad0262 0x7a430586310fb2 0x33c05688450c4e 0xb7433a80990056) (w 0x17bc3cc8626815b 0x1b4c06e83931222 0xb7436e80ad0132 0x21144f387ce8133)) (q (w 0x2b404c81eb03de 0x26616e80cf0056 0x270c17382211131 0x1f3c4f38099015b) (w 0x33c0f5884503de 0x9a616e82830056 0x4c413289e70159 0x33c04c85b9015b))) (q (q (w 0xa4e16e82830056 0x2b414988d90f9d 0xb7401580cf0132 0x7a436c40ad8506) (w 0x95c295826f108a 0x264067802b015a 0x48a04cc2dd04d2 0x18da056ca17029e)) (q (w 0x33c1b6836303ca 0x276c05642698132 0x18f41b3872a8527 0x33c0f2826905bb) (w 0x99412642698132 0x16cc2ce89b88727 0x15164ec85ee8a73 0x189e22e80570911)))) (q (q (q (w 0x2c318c00d1401 0x1b560ec81df144a 0x74c04d850f0f39 0x125a36cc269019e) (w 0x74c04d850f0a8a 0x16c22a2c269019e 0x764512800b001a 0x8bc17346dd83be)) (q (w 0x26c287879a8ddf 0x1e1e13480cf03a6 0x1b763b382650db9 0x1c005800d0bd1) (w 0x99413787918ee6 0x109a3cdc16b03b2 0x1e6c01544279476 0x260a3cdc099019e))) (q (q (w 0x1dcc149479d8196 0x1ecc43482928f67 0x77c0ec879b0056 0x13a2149c0cf0132) (w 0x26e439d47b38dde 0x205417348198e96 0x21a400587b3088e 0x33c0ef829303b2)) (q (w 0xac04c848b0f36 0xb9c19489228f67 0x21a400587b3107a 0x77c0ec879b0056) (w 0x1ece14980cf0132 0xb340768a890f15 0x26c4f382e70d1e 0x1d1c3ab80b10f36))))) (q (q (q (q (w 0x7643d987730016 0x33c04c81df0526 0x207611082e68f67 0x7643b9883d8016) (w 0x26414980cf03be 0x1e6c01587b304a2 0x2504112800a909b 0x94c128884d10d2)) (q (w 0x7640ef82930f66 0x264067802b0f36 0x207412842938916 0x281a3cdc02b04ca) (w 0x1e6c004802b0506 0x10ac49a87668f67 0x102c3d982570f0e 0x1e6c005840905f6))) (q (q (w 0x2640ef81d90526 0x1024339479b819e 0x1b740a882550842 0x95c3c384290856) (w 0x77c0ec82930056 0x44a3d9c0cf0132 0x94c05681c70f3a 0x33c04c802b0f66)) (q (w 0x99421a80ac8f3b 0x264015879b0f3a 0x4f425384168f37 0x17ac2ce83990b8e) (w 0x151404d879b0162 0x1fbc27f44a78526 0x263c3a8830707a2 0x1a2415482cd0e5e)))) (q (q (q (w 0xacc36a89e705ce 0x129c33387670d66 0x15143c383850436 0x71c06382930a1e) (w 0x92404c80cf02a2 0x1e642f6880f0056 0xe6c1cc82f10bde 0x1e6c05885eb0b3a)) (q (w 0x10bc27f42b38136 0x263c3a883d109fa 0xb9c34482a9059a 0x1d9c35986d513ce) (w 0xacc21584310866 0x203c1cc839b05e2 0x143c2f585ed0b3a 0x71c05882930136))) (q (q (w 0x92404c80cf02a2 0x2aa159c02b0f36 0xb3428682310722 0x12d42178a391222) (w 0x1194219843109a2 0x2ae21586b30e3e 0x13f21c8c42b10b5 0x28e43a88873079e)) (q (w 0xb9c34482a9059a 0xe642cf880f13ce 0x1b5410980ab0722 0x10ac3b3871f0d66) (w 0x143c1598497092a 0x134413481d30136 0x32c06380b10526 0x2640678151038e)))))) (q (q (q (w 0x1e6c015824b0492 0xc2421788dc8137 0xb3439387490e72 0x279c173867f0552) (w 0x9842e3880f10be 0x125c3c385eb0bda 0x1c5c3a086d90856 0x26c352865d0d46)) (q (w 0x143c09e81510492 0x31c149826903a6 0x77c0ec802b0f36 0x1d2204dc0cf0132) (w 0x1a641fc40ab896e 0x93c43582e684c3 0xa4c141878704ae 0x26c015879b0196))) (q (w 0x7643b3883c84d3 0x33c36e824f03be 0x32c06685b10136 0x10ac01580990f36) (w 0x134c29304d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(17,6789226074625692450954),(18,12550848575),(19,8560329705972183711912),(20,309521583406471127361330085913),(21,12214329403),(22,68915745429568572125208746),(24,828755250638954631),(27,15504023778),(29,139104060145845),(30,11677450286),(33,38689426666823268199686206),(36,16711549097),(40,129757607059595),(41,8707921672960638042284),(42,316950433453442249324038242360),(43,129207784546474),(60,12550865077),(63,16617195862012035674642712044056494086),(64,1612347497450889254),(68,102265051635847),(72,17780452848007418070235588965379039238),(74,111838108835818465202454612),(75,65289816507438526236926088),(76,11677458491),(77,91816804737083),(81,72845455328595368381579310),(85,138546586230870),(86,828762948495360138),(87,4722803382616404246560),(96,819723857899733021),(97,842274297670213779),(103,11811676219),(106,9335151511563211866284),(107,16912711773),(110,138554572652590),(121,846763051541749900),(126,309517654397539365418002808861),(129,1134986279256858705),(132,1049465169229701254),(134,1139542659670909103),(135,36574175493945280184918033),(143,480499473734250616438069772547065448251421),(144,29922832695026112912244742),(145,91819019944070),(146,94018043199622),(147,98416089710726),(148,124804368777350),(149,14905419600110310195234),(150,99517547561103),(157,194620672491619),(160,13208413748962376736809),(170,819750800968704134),(171,69520097627382948394500263),(172,1035927981128999046),(177,702640713217220636),(188,2170465435547780508135207559380998),(191,103366375415984),(193,792729753295634571),(201,837765199746654346),(202,1053937981860438154),(203,70729023428980979902275750),(205,16616688737389691836617105506075492358),(208,247615513981987629636415406086),(210,68915708518061078327165096),(235,783705507583754289),(251,11585118260682304167978),(256,13429788193594314162220),(259,9335115476167445512380),(261,851282596369686674),(262,102266796671155),(263,100067639189650),(264,16175112368),(273,96768768655499),(304,124806315163787),(308,126451421012027),(313,75264192600716640590872729),(319,12618036867212637823055),(322,846777346937946158),(325,106390195001530327400423441),(329,65978281484347),(333,9187577558973266985127),(362,309519165923820841466545766479),(365,8523233532751855911081),(366,79172421288017),(378,623996741945458426917663637672),(392,12027664488512367419398),(393,1139544862049927341),(395,10067492891),(397,623997044287575777866839130279),(400,127558852821209),(401,127008761258150),(402,1139544858761240749),(403,9335174030110970224686),(405,977373487780929670),(411,262466865186225991416331452422),(415,316950433269001832383797231648),(418,12322888959833724805134),(419,130303873360038),(420,9298244509318241452204),(421,12987016787981905813536),(425,1053944579802652841),(431,132506990485680),(432,16174776465),(439,1085497266327126161),(442,13208337187767973437478),(443,1812127759),(444,240188176162233725026115518486),(448,12470404365078758055954),(449,132506722107537),(451,16711647385),(453,5111783787106310499644423416447148),(455,139100771778736),(457,824258249557852310),(473,1121521666105114777),(474,1121528814205984944),(492,1139536064882999453),(495,16913244316),(496,648571678896660496),(505,2535581007247682056356713288040480),(508,1917155),(509,1884387),(510,1139513522478481561),(512,1139547060938694829),(527,8523413684433464967302),(531,127008760971398),(538,101167352160403),(539,499769),(540,13282196222757367775272),(541,13282196226605859799080),(547,1080992019110232232),(548,309520072249178594676352221213),(549,1117024664621220008),(551,69293514628535288417087116678083076178),(557,1139544861982531761),(565,103375480398456633684475911),(568,4722803382616941264958),(569,851282044666724406),(575,1139547610761625781),(577,1139531665762648237),(578,96768768688143),(579,13023865236834247958607),(580,1135039063399170220),(584,1139544862318100653),(607,326700152493948451657997073302287236423709),(609,13724936103172250435636),(612,1121515068766748853),(613,1117027413601517748),(614,136355885252788),(615,138554908508340),(626,12765561280206010277917),(636,13577853047339735449648),(640,227808473500905415388657041433),(641,2596403474235352339042147869786191),(648,28455206974),(655,14351864145614343323654),(656,3121521),(657,14315123789751604543522),(658,14942159955973048975366),(659,15089733908562725388294),(660,15089887040847405711394),(661,12416393279),(662,240187873930778810921380978714),(663,3481969),(664,2810167),(665,3547451),(666,13688060632172052971580),(667,3350799),(668,1589820702147141654),(669,14027415690),(670,3186967),(672,3318039),(673,70729060363004822636822699),(675,14794739135668052885538),(676,11548112178695171801122),(677,102816686669997),(678,28992077886),(679,229255959691314),(681,91579931144341311065571375),(682,4722645732437975678990),(683,12359597778953730048014),(684,2596428235151315378489095767769102),(685,3615971714397513334806),(687,16174776493),(690,3547447),(691,851277642123919406),(693,153522700935622380045549748238),(697,13872496542762679066649),(699,3350845),(700,80273610948675),(701,3187043),(702,2028466291749516060052333485178886),(703,3187015),(704,7708172398800220013481430903906333),(705,3285357),(706,14942313105852063088706),(707,15052993570294320398402),(708,3318099),(709,203424885522482),(710,1666395639304904759),(711,3023183),(714,3481935),(715,3514703),(716,3187027),(717,80273610948709),(718,3383639),(720,316941969902793790644660994070),(721,2941271),(722,3514711),(724,3383643),(725,12617973809),(727,3514715),(728,1035908187906162790),(732,6863017558368784359593),(733,84672462856331),(734,21140340798),(736,1080944184179867760),(741,3449191),(742,3481959),(744,13466573562360965169186),(745,13318999627365622546498),(747,1139547607473193129),(748,2973999),(749,3481963),(752,113652604392412726822567977),(753,702641815480746012),(755,7711315536895384682558),(756,1116972981198831736),(760,846779546028163211),(761,139104060407989),(764,299616551934913576221182001177),(765,3039535),(766,3449203),(769,1053922586415644778),(771,102816753819802),(772,1026942225639637192),(774,4612122917624927993888),(775,100949254004974105169363023),(777,25569525822),(778,4722929496601989447742),(779,16616688732438838669006218255830958086),(780,1121523865061089449),(781,1139544862318485692),(782,3383667),(783,15200693646216236204092),(784,28186771518),(785,27808651527896491276943374),(786,128104850071694),(787,9298240006267967209642),(791,94905288935628472513347613),(792,564555066033151200969620537478),(801,851281496925184150),(808,684627416971264024),(812,38689205310397981634306073),(825,1026919683100868776),(841,1121530463808970936),(842,783706608773414958),(843,15772459234),(844,129204361674891),(846,846779546095444138),(847,1053937981860438171),(848,80273610948686),(850,98967590600790),(852,80273610948698),(853,80273610948704),(855,38690238422652148112670768),(856,125903880405126),(858,38690090862199362336251929),(860,9298244509318241714380),(862,24361566270),(864,11611119761),(866,1135006073687965820),(867,1925349),(874,1026919682966675598),(877,6107586638),(887,16443179189),(908,12765628834750780792858),(934,13355929156955920621615),(966,13429788191944845393964),(967,12322934001327489499206),(968,1116991675178483832),(969,2941231),(970,1117019159009239136),(971,1117024659184681049),(972,3449209),(973,82470955900987),(975,13577312604388730871887),(976,316949224343182217754622492704),(977,1121499123834814637),(978,316949224343182215555062366240),(979,1058448728716075162),(980,27717009470),(981,8412526042313250930856),(982,4722911482202137542712),(983,23690477630),(984,4722803380417380991008),(986,4722848424659320815654),(987,4464634545523806371902),(988,134705007132828),(989,24764219454),(990,1058448728514674830),(991,91277699689437103546294314),(992,1080949679992873053),(993,28723642430),(994,12987016787981636935697),(995,91277847263391892245962766),(996,136904768422005),(997,1044962122311065775),(998,1139543212648317130),(999,810743601982406702),(1000,16174743727),(1001,316950433453469273120892747808),(1002,80273610948694),(1003,16913465473),(1004,3514721),(1005,22482518078),(1006,16174743721),(1007,3449143),(1008,136901480038566),(1009,2842939),(1010,3416379),(1011,1134987379708313724),(1012,6863008530825745580095),(1013,9298010295746117927068),(1014,1135009373028253852),(1015,2535581007851665260734022372622370),(1016,16980345005),(1017,3481903),(1018,7822338331537795268742),(1019,16980418780),(1020,3449175),(1021,38689020838445948128845853),(1022,1482928),(1023,96218677297287),(1024,3547439),(1025,2810191),(1026,1058470169796796554),(1027,12617900205),(1028,16979976365),(1029,9298280541963685331113),(1030,316941969902780279295553617942),(1031,3416445),(1032,1121524962492252266),(1033,842274846687830140),(1034,8523422686684984516783),(1035,9150422813659485626426),(1036,188022931521558),(1037,14315123807345938333762),(1039,16980418748),(1040,103366643802251),(1041,846779546028261515),(1042,102816686686381),(1043,139100771729562),(1044,103366643826827),(1045,16980074680),(1046,139100771664026),(1047,9150422783422915862586),(1048,78624410157102),(1049,101166815174799),(1050,153522700935649406041897353242),(1051,18136064257745605194104854),(1052,136904768684215),(1053,11584834534455804092442),(1055,3383631),(1056,1589814654229102606),(1057,240186966904296145429062623246),(1058,833266548055834670),(1059,3416411),(1060,2842967),(1061,9298280537558256320614),(1063,1121524407836917846),(1064,2089328376143321542761969745133590),(1065,16644055153),(1066,136351656714294),(1067,16980517037),(1068,1040432130981970062),(1069,126450683011155),(1070,842269348726947979),(1072,116560246309013),(1073,136354877939814),(1074,74962293209726508034556072),(1075,16644964481),(1076,16711983288),(1078,10201538649),(1079,129206173802669),(1080,16644243545),(1081,2535600816102142132265419658395682),(1082,3383659),(1083,1116994424628682904),(1084,3039547),(1085,1711436585998450748),(1086,1135044011470029001),(1087,9298010295746184970396),(1088,15200693644016407478328),(1089,2028404384168011861222355525255174),(1090,13208332681418425950255),(1091,3416435),(1092,3088755),(1093,3800470677032324710438),(1094,14020376746725965987948),(1095,13577366650333239574576),(1097,1666400589724663858),(1098,7708226811946787237148528652976173),(1099,11437260581316170539030),(1100,623991299897477058095354331292),(1101,9150422825756194070571),(1102,1507389),(1103,765696605491224627),(1104,1085497266260017296),(1105,129207784038539),(1106,1139543212648317098),(1107,1058448728581857422),(1108,7464520988888724116146246258475056),(1109,136904768684201),(1110,1666385743700254775),(1111,139100838338653),(1112,103915594293390),(1113,8486322025257252274310),(1114,13355929156954310008879),(1115,3416427),(1116,2974007),(1117,626454483561325364876195381296),(1118,139102985756733),(1119,4722645739035850850346),(1120,1044962122311188519),(1121,131947905556497),(1122,138546586230862),(1123,139104597278907),(1124,14020088508102268911676),(1125,6863008549519725232191),(1126,113643749973274491781316633),(1127,113645852915611894857523225),(1128,102814672379947),(1129,1121515066820534441),(1130,2028466290842674116885172300431366),(1131,1116996073896181912),(1133,85767678812187),(1135,14564253830),(1136,837770698043023529),(1137,136905573990569),(1138,16711606448),(1139,563016479780880440),(1140,4722803382616941117472),(1141,4722780864068645797914),(1142,38689574245281106435366974),(1143,4612122917624525439038),(1144,136903694426229),(1145,12214493238),(1146,132506990739625),(1147,12359895043470191689808),(1148,138554908549300),(1149,13356005721448725102666),(1150,316941969755201819257287737366),(1151,132502963167313),(1152,134702725243050),(1153,12765709902292852490266),(1154,316941969902793790644325449754),(1155,9298280537014742220980),(1156,12654745688531666354198),(1157,106390195037559124419411993),(1158,12349415569),(1159,1035925232752582790),(1160,16980050077),(1161,27918336062),(1162,38690238350584107506073629),(1163,1139544861915447469),(1164,12618009843415447429145),(1165,12550865053),(1166,4722645738485490991130),(1167,4722645736836559159318),(1168,1715928639545819174),(1169,1121523863249158325),(1170,27808651554922487624187926),(1171,1441849),(1172,15637807273),(1173,8486331036855090659496),(1174,12987485179385918226512),(1175,824256049930616982),(1176,12282364073),(1177,1121523865061097589),(1179,837770698043064486),(1180,12282355881),(1181,614091105974070521880817033383),(1182,4722645739035850850330),(1183,12550815901),(1185,12987503193784427675728),(1186,4722929496600915460156),(1187,1121528814205984976),(1188,101167352135815),(1189,136905573990583),(1190,1540153),(1191,83569393999950),(1192,846779546498138282),(1193,1053925882802675799),(1194,68915413320611904489668742),(1195,466993),(1198,139100570378413),(1199,4169401060405654708286),(1200,121509726724252),(1201,2454451367623817491130021256298518),(1202,14020354228727829135452),(1203,1135002771730112558),(1205,1080965077316993168),(1206,12618608822715979259926),(1207,16174768301),(1208,1121528813870399688),(1209,1085496718383251629),(1210,111229772434062126330290284),(1211,12617965721),(1212,14020088512500718198876),(1213,16711647415),(1214,16174743697),(1215,127555698098265),(1216,16979984541),(1218,842264949606695046),(1219,70729097265498520244568235),(1220,104575662474892223126839370),(1221,297137346941367964621597106216),(1222,136901815623856),(1224,136905573728345),(1225,12987070831177098764368),(1226,16711549081),(1227,136904768684185),(1228,101167352135833),(1229,264948488215860274010175807505),(1230,6936818044912748880042),(1231,127008761233513),(1232,132506990731433),(1233,262467771954377678683050688518),(1234,138554908508349),(1235,75264524642109967362801817),(1236,106390195037559124084260896),(1237,819713961355730998),(1238,15200693644017212915800),(1239,3039575),(1240,16979828793),(1241,136905641238716),(1242,1080994218402029740),(1243,16711983256),(1244,1540281106246066198),(1245,1540281106246066246),(1246,37783396384898398495891481),(1247,12802319643320634392602),(1248,1072111691360620170398830813226),(1250,1139547609419415733),(1252,132502896591014),(1253,851282596503937190),(1255,316941969865886788396133883930),(1256,819754099772031030),(1257,127558852591715),(1258,1058449279075868826),(1259,1085463729074946190),(1261,8412544060559849750675),(1262,129207784259722),(1263,11812544665),(1264,11342651537),(1265,12617949337),(1266,12147990681),(1267,12349513885),(1268,851280396406726710),(1269,1040428282691272873),(1270,136901748301977),(1271,103366643761299),(1272,1085467577835462710),(1273,9150666051479267508390),(1274,101716369547318),(1275,127008760971335),(1276,1666395640378646583),(1277,134702389682322),(1278,114912589840528),(1279,819754100107386934),(1280,788210208669253766),(1281,11437260581316170539046),(1282,1053944573828915243),(1284,15369437304),(1285,1062978720112394410),(1286,15975159617400802197542),(1287,132503702012077),(1288,91276814245717717129936913),(1289,127008760782983),(1290,13577853047339735679024),(1291,101167352037514),(1292,1121528813870399654),(1293,12349415591),(1294,111225898279992691517685777),(1295,106390195055573522660458525),(1296,1085496717980573866),(1297,12322934001327489499150),(1298,1026919682966675591),(1299,8412526043962652614802),(1300,1139547061005811892),(1301,100949106403997718168330257),(1302,8412526040113757700186),(1303,102266795933759),(1304,837768498281513018),(1305,15200662114420902264912),(1306,819708464736944157),(1307,824252750187544710),(1310,102816753819818),(1311,101716571013289),(1312,9334894774494990540970),(1315,1139539913509036205),(1316,842269349196808334),(1317,1134992874514653275),(1318,6420169582762187407393),(1321,1116976276981891161),(1322,36574175471427282584936465),(1323,6863008546769201127487),(1325,837755298839748666),(1326,96768768712870),(1328,1139543212648366256),(1329,8486335539904828006570),(1337,227056936435762),(1339,6936818046562150334610),(1342,138548934877277),(1344,299616551934913580619765579808),(1347,100067235774527),(1350,103366643785882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067728,get4 s2067728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a44f982610251 0x32c06681df0136 0x122c14984d10f36 0x26e04c80cf0056) (w 0x170405682651449 0x44a130c1e70ede 0x12fc34c42698162 0x1a341b2899b0f02)) (q (w 0x9944f387550ec2 0x77c0ec802b0016 0x1ccc3b781e50c8e 0x26c067809903ce) (w 0x99421a82608527 0x79c3b7802b0daa 0xa4c04d80cf0132 0x34102839284c3))) (q (q (w 0x1dc0e385c10196 0x764015829304c2 0x2640f3876f03be 0x1eaa015c09b019e) (w 0x1d1a04cc2bd0576 0x1df439a875704fe 0x16dc2ce879909ba 0x1e8a04dc50f0b66)) (q (w 0x241c41c40cf83d6 0xa4e04e82a284c3 0x1122159c69f0545 0x11642504309875e) (w 0x120426584908723 0xf3e0d582a08727 0x10be1d783d71501 0x119c1fb892109f5)))) (q (q (q (w 0x12dc3bb44358a1e 0x12dc3f344918ee6 0x1c005800d0bd2 0x3409444a78922) (w 0x4a620480070016 0x48a25fc2030ce5 0x7642a544dd801a 0x171e53986108a8b)) (q (w 0x9ec2f6c1df05c9 0x1a6621584d88bdf 0xa2a1ddc3bb0965 0x1484447428b8a1e) (w 0x7b425f45219192 0x143c48546d983d2 0x1e1e51e89508dbb 0x35451489b50999))) (q (q (w 0x13141c484ea8f37 0x131610184ce8713 0x14823cec1ad0445 0x10ac21a452186ce) (w 0x6c45144435896e 0x11723d9c79b0f47 0xd223f3c6270362 0x54412742f585ea)) (q (w 0x94c0a684be903b 0x184c43d483d84a2 0x1114130484d8a26 0x21ae0ef89ea90bf) (w 0x110427488f909d9 0x634435489184f6 0x236613d84e890d7 0x4a229ac5350959))))) (q (q (q (q (w 0x236627488d904ee 0x195a46ec2c50545 0x1942483c02b004a 0x1c332800b001a) (w 0x1c30146518cca 0x242e3b5800d0016 0x248600680070249 0x3400580070d41)) (q (w 0x1e4c0df49358e5a 0xccc42083ea9283 0xac36443eb80ca 0x10f401346c9807a) (w 0x12b42fd81ba9083 0x12b421487c88bf7 0x5142e685fd082e 0x16c42b7856d07ee))) (q (q (w 0x6dc0be8841051a 0x1f260fe82330056 0x242c3e489c90f9d 0xb0451882a9114a) (w 0x1c0918129024a 0x1344504800d0016 0x1f2617382cd05a2 0x48c3e4824f13a1)) (q (w 0x2c339800d000e 0xb3416884d11412 0xf341f547c985ce 0x1c1438186350dfe) (w 0x1d2a1f5c70d0cf2 0x1b8a4acc72b0666 0x1224adc02b05be 0x1f263e4896983de)))) (q (q (q (w 0x5143a688b90479 0x28c405181fd0e9b 0x119412b82c11196 0x126424d826f13a2) (w 0x1c21e85b107ee 0x242c206800b001a 0x9ec13b84750902 0x126c17440a38f92)) (q (w 0xc9c0e540a38146 0x1c09281230f9e 0x1034240800d0016 0x28c3e4827b04ee) (w 0xb7c1fb874c864f 0xb04150449983fa 0x16c424c8a310e9b 0x28c19381b7004e))) (q (q (w 0x34003890b024a 0x2744094800b0ce6 0x103423284750902 0x9ec137827704ae) (w 0xe142e940a38f92 0xc640af843b067a 0x106c22b84b3095a 0x5f424c81bb082e)) (q (w 0x176c2e687f307ee 0x8f42ae88870ac2 0x57e16f814503fa 0xc9e0af88a51021) (w 0x15e42d8874d1462 0x122c09381250b36 0x9bc4e8825709a2 0x1f2413b827b0252)))))) (q (q (q (q (q (w 0xa0c0c983268877 0x274412b84d10916 0x9dc13d812904de 0x141a193c1b70f92) (w 0xc9c38484998582 0x103c1ff871d0ece 0x9ec13b843b000e 0x2982193c0a30f92)) (q (w 0x28c40af881108b6 0x102c38e87670932 0xc9c005840f07fe 0x28c12b84d10916) (w 0x9dc13d826f13a2 0x57c48543278f92 0x134424582e114c2 0xffc13789d104ae))) (q (q (w 0x28c420587670e3a 0xc9c006840f0932 0x1f2413b827b0146 0xc9c006840f0a0e) (w 0x1f2413d82770146 0x4a413781b71082 0x28e3e4827704f6 0x79c193c2110f55)) (q (w 0x9ec13b80a30f9e 0x2ba051c8570f92 0xf34354443b8a36 0x3400385e30d56) (w 0x1c355445b8016 0x18a22b0c00b001a 0x16a2bcc119022e 0x11e0858107008e)))) (q (q (q (w 0x280a02dc51b0f61 0x2c007459b8056 0x15863ad8560801f 0x2c00680070b61) (w 0x5142cd45b18ece 0x1aa616682e68ba7 0x1df2408ca0d0a99 0xfaa45cc6f9028a)) (q (w 0x18d408c86ff06ca 0x145428843eb8cf2 0xfc0cd49838056 0x24f201fc1bf0376) (w 0x7ec121419b8056 0x22aa49ec02b0116 0x8ac37748ab8882 0x16361bd858c931f))) (q (q (w 0x159426c84130b35 0xac3d4854d0c0a 0x264625a89908827 0x266e207840b09cd) (w 0x1f1c37a81450ef1 0x79417449b5837e 0xa8412281ca9387 0xac01286fe938f)) (q (w 0x27360f482e89393 0x1ba24dfc9bf0781 0x2ac26c49d983fa 0x281e1e985849407) (w 0x28361ea83d30b0d 0x13ea503c3d5140d 0x4f42cd4a258156 0xda40ce878c9473))))) (q (q (q (q (w 0x14a20cec4970926 0x27e21b4c25d04b6 0x13dc1f7478d8156 0x63c0e644f7892a) (w 0x27e61e6843a831f 0x109a51dc3cb07dd 0x45c07e4a139426 0x78c0ee86a481fb)) (q (w 0x29161e587389487 0x1a92527c2cf0d49 0xba417582cf04f2 0x65c4f54a5193ca) (w 0x4f40e541978296 0x1ff40248a4e94b3 0x22c443f4a5f85d2 0x7643524a6585d6))) (q (q (w 0x299e52889e503be 0xdb429787d909ed 0xac39d89830f86 0xb2c52744f78a2a) (w 0x8f40d48a58949f 0xba4175825710fe 0x1d1c438805a90ff 0xdb451d4a598e76)) (q (w 0xf5c0574a3b8a2a 0x145439d836d14d3 0xac4f2867f14d7 0x9dc4f34a6d8e02) (w 0xdb433f8a5914df 0xac536873b14d6 0x76435281e50c72 0x1c040f3874503be)))) (q (q (q (w 0x29b61e8873894d7 0x1c9c39d836514b1 0x9ec0e780730c72 0xbac0158a4f02ce) (w 0x15942a64a5985d2 0x7f4278802b10fe 0x1d1c2898a510e02 0x18bc39c4a71932a)) (q (w 0x21fc33f855d0fca 0x7f4278802b14b2 0x1ba45358a710e02 0x19fc08c873a94b3) (w 0x46c39d4a6b93ca 0x29ac31c865d14e3 0x7940ec86390d4a 0x18e2535ca5903be))) (q (q (w 0x59c0e7807314e2 0x197417482eb149e 0x22c4039863894e3 0x29c433f82d9022a) (w 0x144c2a64a718cba 0x265443f87470aca 0x1c04278802b14a2 0x1ff417484f114e2)) (q (w 0x1ba40fe8a5914d6 0x6c195487f8e02 0x89c11680e101be 0x42600f810894a3) (w 0x247a52cc02b0f51 0x1392143c02b050e 0xe142614a6b879a 0x130e078891c870b))))))) (q (q (q (q (q (q (w 0x66a41dc02b1075 0x21c44744a7183fa 0x27e64fc873894e7 0x1434023834d0215) (w 0xb34488822b0452 0x19fc08c89f8808f 0x1cec1b68747008e 0x29841a940478c72)) (q (w 0x1a94175822982e2 0x21fc3a487fd05a2 0xd4e28c8698869b 0x1d140f2802b008d) (w 0x7640ef86a503ce 0xf34438895e808f 0x1a9433f874513be 0xac16882d3069a))) (q (q (w 0x1d2402387fd0e76 0x1c0439c872710fe 0x21fc3a4804705d2 0x278c43840478e02) (w 0xac39d87271176 0xb340f3874503a6 0xd360ef81d90d4a 0x277c32e88710cb1)) (q (w 0xb4416986a50cfe 0x1cec28d83c5059a 0xd3401582e90e8e 0x1c0443f8749008e) (w 0xd3613b82e6808f 0x7643528659859a 0xf3405748bb83be 0x1a9253ac02b13f3)))) (q (q (q (w 0xba416682d10092 0x21fc3a480471176 0x21fe16886a4808f 0x66a45dc34d0d49) (w 0x15342b281fb127a 0x12f425641fb8056 0x14942e2812b0276 0x50c09f808b0a4e)) (q (w 0x7f4015859b112e 0x29e60f88638927b 0x97612e813f0479 0x5ec0a1813f0c2d) (w 0x50c05f461782ee 0x95c29e81bb123e 0xba4173852303a6 0x7dc14682a9055e))) (q (q (w 0x153440089130fca 0x291442641f78056 0x1cf404981f70512 0x15342b2825d0d46) (w 0xac0fe873b0a2e 0x15ec209813a83ef 0xaac173852304ae 0x20ec0be81770552)) (q (w 0x9742b981f7123a 0x1594302878d095e 0x15343d487e5110e 0x1d1c05581fd1226) (w 0x1ba401586a30e7a 0x145c38080470d9e 0x22ea0fbc7490e76 0xa260f781eb149e))))) (q (q (q (q (w 0x9a155c05d0225 0xed40f781eb11b2 0x12d42328745109e 0x1d0427e84ff1192) (w 0xac0be88be8827 0xa261448a5e8f1b 0x6fc121805d04d1 0x50c09f888284d3)) (q (w 0x159427e84bd04d2 0x244c2a687f3101e 0x5dc14487451306 0x297c0e985bd051a) (w 0x236c1e580f101de 0x1a8c39e87170e72 0x39c0fe85170056 0x1cec28b819b0e76))) (q (q (w 0x46c27b44bd83fa 0x1a9432e81e90c72 0x74c13b827d04f6 0xa2417482e70e8a) (w 0x12f415482b10cfe 0x1ba4380873b03ee 0x7de3a480470d9e 0x1d12144c02b1069)) (q (w 0xe1425944bd94c2 0x180409d8385895a 0x148c294857b09ef 0x14940bd84c28af7) (w 0x12cc25c808f0702 0xac4898887095a 0x3c439c44b98b12 0xb444ef86a481e3)))) (q (q (q (w 0x1974261c2e5059a 0x1626120825704be 0x74c214842b0979 0x4c00c81bf0832) (w 0x74c1bb8588897b 0x5f414881bb0382 0x12f444145898056 0x90c0bd817704b6)) (q (w 0x1c5c146825d047a 0x51401586a30e7a 0x172c2c4874303fa 0x7ec3f288010aca) (w 0x514489854d0c42 0xb3443f41fb8056 0x6fc0e984c2897b 0x95c12f83770cba))) (q (q (w 0xac0fe859b0486 0x4ec25d84ac8987 0x247a2c4c5c30256 0x3a4045867f1362) (w 0x130c0a185890a4a 0xa3412e817b02ee 0x15940fe883b0f1a 0x15343f288871002)) (q (w 0x1cf438b81fb1226 0x1ba4380802b0d46 0x146c0fb80470d9e 0x236a0fdc73b0e8e) (w 0xddc0df81d31302 0x7f441d84c38486 0x15343f288010aca 0x1ba401581451226)))))) (q (q (q (q (q (w 0x16f605187450a3a 0xb4425e844111b1 0x2004261819a906b 0xac28e854d0aca) (w 0x10a446c44c383fa 0x141c2f2847d033a 0x12d404988350a4a 0x1c5c1fa84ad0966)) (q (w 0x1d1428e84f10d46 0x2852049c7430146 0x24c22e842108ca 0x130c09e81430372) (w 0x1d0c146817502f6 0x66c3f288870bd6 0x7f448987a90f1a 0x1c0401585bd0e82))) (q (q (w 0x147402386cf0dd2 0x7dc0fd80a30e8a 0x5dc0dd40938e76 0x7020cdc02b033e) (w 0x1534400891d06ee 0x25342cd41b98056 0x1d1c28d854d0aca 0xc420fdc2a90056)) (q (w 0xd8c1b585df0afe 0x147420c8497033a 0x15a40598262833b 0x6742168547007e) (w 0x8640a281bf0026 0x95c0dc817d0b56 0x17ac0cd859b0486 0x1ea440085650b96)))) (q (q (q (w 0x1d1428e854d0c42 0x7f40fd84d10146 0x1a8c39e8717028a 0x1b3c37487010056) (w 0x1cec0fb84f1008e 0x24a01fc0930552 0x1c04374873b03f6 0x15d407482b8833b)) (q (w 0x14a410e857283f7 0x12e409d85c5017e 0x6f40cf85890a82 0x1cf438b83770116) (w 0x200448988870d46 0x247431087990a9a 0xc4628d802b03fa 0x11341888437050d))) (q (q (w 0x146c01581fd123a 0x8742b980be8623 0x147c0cf853f0a46 0xddc04587c70002) (w 0x1a8c39e8717112e 0x1e642a685651002 0x10dc015851b0c42 0x2474188874301e2)) (q (w 0x60fe802b0a36 0x12bc2e284bb0a51 0x162425c808f0276 0x2fe0158913110e) (w 0x149405f894d123d 0x5f40bd81770b12 0x50c09f81fd0002 0x146c4898887033a))))) (q (q (q (q (w 0x1a8c39e87170e8e 0x1b3c37487010056 0x24c154873b008e 0x171427b4001807e) (w 0xdb4009806a817f 0x5840df849706c6 0x2fc29b852902ba 0x8640dc817d02f6)) (q (w 0x1cf40cd823d0486 0x200448988870d46 0x1ea42f5854d0aca 0xba2035c51d0056) (w 0xddc0de80bf83a6 0x244433f415d8056 0x1a8c39e8529055a 0x124c18e84388337))) (q (q (w 0x6760cf81a3092a 0x6742a381fb0241 0x1754300838501e2 0xa1c12b82190336) (w 0x1a8c39e891d02ba 0x134415484f10dd2 0x200444380a30e8a 0x27643d485eb0a9a)) (q (w 0x225a078c02b1226 0x17142938219011e 0x87425684af0276 0x5f40bd81770af6) (w 0x1ac0a1813f01e2 0x1534443856513b2 0x1a8c39e87171226 0x13c437487010056)))) (q (q (q (w 0x1b3c01f84d10126 0x28c3a2851d008e 0x639d81f70002 0xae407580e90a49) (w 0xfe09585470aea 0x1ce2023c4750945 0x6c4230406b8772 0x89418d4093834e)) (q (w 0x89c28340e98536 0x3c60f1822881d7 0x8a075c22b01d5 0x1941ab40238446) (w 0x5ee2e8820082bb 0x66e1108227049d 0x1d1a0cec3331169 0x294412641b9909a))) (q (q (w 0x12820fdc2210262 0x273435242238716 0x4132826b149e 0xbac0f68a4e8453) (w 0x24aa114c22905ce 0xa1e137843d03ce 0x9ac35284bd1399 0x12f2156c00104ca)) (q (w 0xab417382eb03da 0xc4625b8690855b 0x95218ec60d0dd5 0x34003800b0246) (w 0xd9439a436b897e 0xdde1f683ef074a 0x1e0a1c2c1ab0549 0x21ea1c5c30b0f6a)))))))) (q (q (q (q (q (q (q (w 0x35c1f6442d8552 0x171c43d44378f5e 0x221221cc4b706f6 0x6b41da44b98616) (w 0x264425744bd836a 0x95c2d285fd0732 0x12be48f87c30c42 0xfb4261c3a50c91)) (q (w 0x58c4d4437786ee 0x40c4d444f78d1e 0xddc27b83d70f16 0xd6196803486ef) (w 0x230c31b83630c8d 0x13de28a8760865b 0xf2c28fc3650e51 0x253a291c3ed07e2))) (q (q (w 0x14de05788e906ca 0x73229fc3cb1289 0x24bc0e741db83b6 0x2c4904541828e) (w 0x15560a285548a8f 0xf3a2b4c165004d 0x6ac4ce43cf858e 0xc2c3da4573826a)) (q (w 0xacc150457b828a 0x15fe1b187b08567 0x1ec21c2c2c70709 0xe1451445ab865a) (w 0x1eb445788e8870b 0x2c091824e8b7b 0xe1433945c5800e 0x1fda1c2c81f0546)))) (q (q (q (w 0x171e17f830107ba 0x18ea1c5c38b0ef9 0xa9a2e8c64b0796 0x25422eac6730a8e) (w 0xf141f745df8312 0x5144a084188bcb 0x1806214875d0616 0x155e0a285570689)) (q (w 0x20d641d88790b19 0x21e639480ed0cf9 0x21fe203840309ad 0x16f2441c43d09d9) (w 0xf3c2a345bd84ae 0x15cc33943cf8542 0x13b21e7c81f079e 0xe7c1f184f989f2))) (q (q (w 0x22be25f892a910b 0x38c06f838d10c1 0x2c25f88dc81c7 0x22ee1d288e690c3) (w 0x3e003800d001d 0xb1616282c70ba9 0x38a2eac2250ce5 0x3244a482530036)) (q (w 0xd7c4fe84a28037 0xb5c1ed84828193 0x13b40b4893681c7 0xf6e33985c485af) (w 0x132a241c89b0f05 0x13aa2e2c507131e 0x59c21044c5898a 0xc844d3416782e2))))) (q (q (q (q (w 0x1fc1d183e8917f 0xefc481837d06a2 0x6841df407f8796 0x155c3bf41a18782) (w 0xdbe23b836e86fb 0xa821bac14506e9 0x12841a481ab0ae6 0xccc1bd88ee8ae7)) (q (w 0x1cc423387329187 0x2044468826891b3 0x9a62a685651002 0x24d2468c12913b9) (w 0x234246dc67d0586 0x13aa468c5470016 0x342f148dd845e 0x13e22f1c00b000e))) (q (q (w 0x1ea44af85eb073e 0x12d42c644f986c6 0x1702481c39f09ce 0x24860058007001a) (w 0x24be0fe837b0965 0xd22301c0f50c05 0x1d4a4a0c4a1036a 0x1e324a2c7850796)) (q (w 0xdd43bc494d83fa 0xccc47988ee86eb 0xee41cb49818df6 0xf1c1e4898b06aa) (w 0xd8c27c8497110a 0x1f0c2d2859709a2 0x1bd21cbc7a90bd6 0x6a4029437586ea)))) (q (q (q (w 0x10f445f43b988ba 0xc2c1fb888a910b 0x9fa445c37b03fa 0x165c2d2860f07ce) (w 0xf9e1fb84b90b9e 0x15f406283170785 0xc1c02e8067083e 0x288c2348305061a)) (q (w 0xfa186c3330f1e 0x1e3412e84bb0346 0x7f42c688ef0786 0x15943e185af06f6) (w 0xfe31085fd0a9a 0xc34182899f0f3d 0x10a12ec3330f1e 0x26241aa430d9206))) (q (q (w 0xe8405d80b911aa 0xdec021839d0746 0x1f0c2d785a50b2e 0x98e2a48262862f) (w 0x27da139c32104e5 0x14f440d4321827a 0x11ac183808b017a 0xf244dc89bb0786)) (q (w 0x1fe44238595078e 0x1884489851111da 0x128205ec37b0666 0x3b41484307836a) (w 0x28c448585e302fa 0x1f041cb867c8523 0xcb44cb892d079a 0xa440ad81ed02de)))))) (q (q (q (q (q (w 0xb0416882cd03a6 0x244417382eb0552 0x1ea42d988690146 0x21e3c9130fca) (w 0xf1e1e3841f9056 0x1cea234c1a70a8d 0x1d7c376875d0af6 0xf1e1e3846b8e56)) (q (w 0x1f043448a330d1d 0x16cc1f583e914d6 0xe2c39a43eb865a 0xdec1f5438b9172) (w 0x7bc0f6838b074a 0xb0416882cd0522 0xb9c17585c70552 0x1f943d4841f1222))) (q (q (w 0xa461e38913108e 0x1c141f5c2c10b89 0x115c228817d08ca 0x1d7c3ae895907ee) (w 0x244c45b83c70522 0xaa44a64291807a 0x1bac17387030ea6 0xa4601e8291078f)) (q (w 0xa4225dc1450101 0xf9c20f42919056 0x147437b87330a7b 0x1dec3c0851d0eaa) (w 0x1cd22a4c51d0146 0x1d5c42a851b0a7a 0x152443187830a36 0xa46148803d0a36)))) (q (q (q (w 0x107a29ec82b0e09 0x1bb40a2872b1116 0x1d7c3ae853d0e96 0x1de2148c03d0522) (w 0x22d229ec73104fe 0xccc38586b3007e 0x244c45b827f017a 0xbb43d4860510fe)) (q (w 0xe944dd89b90032 0x1cba01fc6210ff2 0xfc37f86e70ba6 0x18843fc87df0a7a) (w 0xfe000838b074a 0x1bac0a2859b0e05 0x18843ef803f0ea2 0xb041e78a28807f))) (q (q (w 0x1c143ef85d2817b 0xfc31086ed0eba 0x1e0c0af8710807f 0xe4a1c5c7250ee2) (w 0x146c2b083cf85a2 0x214c43388630716 0x9d405e803f10aa 0xa4412b827d04f2)) (q (w 0xc3205ec03d01a2 0x1c3439883750852 0x15ec0be86fe8523 0xbac0e988110522) (w 0x18842fe85cb03ee 0x7f437f4291828a 0x7dc25a84b9095a 0xfdc20b842909d2))))) (q (q (q (q (w 0x172c0a282910ea6 0x115a148c6210bfa 0x1bd40be83f71356 0xa44186c6e30dce) (w 0x1e32148c913116e 0x1bcc3bc81fd113a 0x227429f43758e16 0x1e0c3c284b70ea6)) (q (w 0x24741dd84568717 0x18842fe817d03fa 0x12b21ddc913116e 0xf2c0d084570122) (w 0xc3c199825b09a6 0x1bfc34d87110e26 0x22dc42385fd0776 0x1ed418c82ed1226))) (q (q (w 0xfdc20b81610806 0xf1c0a286210b96 0x244c45b830d0716 0x3441ba8291007e) (w 0x1d0c18583168123 0x1cc43a986b70ed2 0x4d411282b28523 0x13a41d888f9134a)) (q (w 0x204148430d932e 0x20631085cb028a 0xfdc20a830b0dd1 0x172c04086e70dea) (w 0xdec3a040818c42 0x1a241eb875111da 0x1cbc3bc830f8efe 0xc3421480818102)))) (q (q (q (w 0x1de218bc03d13da 0x1b6a148c6f50522 0x47407383bf0342 0x15544088269002a) (w 0x244c42382eb03a6 0x1ed448d8a4b028a 0x15ec39c4015828a 0xc6400a81a18e52)) (q (w 0x5620181450f6a 0x7d415488250565 0x12dc1eb84ad09fa 0x5437c86fb0cee) (w 0x1844040831707ee 0xa4431085fd0f52 0xf405e80911236 0x54187872e802b))) (q (q (w 0x2f4048891b0522 0x5040bc4015807a 0x15ec199874708ae 0x5143da82ed07ee) (w 0x1cd445d87368103 0x244c45b80810e4e 0x7fc12087b50032 0x100c3ef823d03f2)) (q (w 0x18842e58145082e 0x9f414881a107ee 0xf405e801504ae 0x10ac2b986f68103) (w 0x254426c81a70852 0x27d437d8473096e 0x9d405e80810df2 0x95c13e803f0506))))))) (q (q (q (q (q (q (w 0x1ea430280d1002a 0xe943a0403f807a 0xfc3be877f11ce 0x5412b827d017a) (w 0x1d2200ac03d08d6 0x1e143ac851707ce 0x145c37d877f0e6e 0x514445873a807f)) (q (w 0x227c25640818e96 0x1c640ba84f301ce 0xccc1e8845708a2 0x16bc45b88870e96) (w 0x10a420b85cf0b92 0x1c144f6830d0d06 0x1d940a283f70102 0x1cac3af86ed0eba))) (q (q (w 0x543eb827d007e 0x242a00ac03d017a 0x9e428382e90362 0x1a2c4f2891105a6) (w 0xdec2c68a6b096a 0x17f437a870d0002 0x1d4c48988470c42 0x41c05484cc807f)) (q (w 0x2444169827d0a12 0x22f4146408193ca 0x19e40be81fd033a 0xf141e680e70102) (w 0x41bd88ed0786 0x211c3f28333007a 0xc8a048c913116e 0x24441ec82571472)))) (q (q (q (w 0x247407388790102 0x1bfc396817d03fa 0xfc00a83f90122 0x24601e86210fbe) (w 0xf1407380810ced 0x23cc47683c314d6 0x24437186e70666 0x20601f8913108e)) (q (w 0x2c40738a130225 0x166c44b891d027a 0x1c0c12b817d03fa 0x18843ef83f9078e) (w 0x20401f80150123 0xfe04086eb007a 0x170c25780bb0a49 0x4ec19a80ef0f06))) (q (q (w 0x24bc47783bf096e 0x18842fe837b0b1a 0x1adc3908913108e 0x1e144a281f703fa) (w 0x20638686f50e62 0xae410085830ae9 0x163414681a3043a 0x9740be81fd033a)) (q (w 0xf2436187750e26 0xccc47688ef079a 0x17f43d485eb007a 0x22dc42387e50c42) (w 0xdec28885951226 0xaa41c387348153 0x7f42c6828d096e 0x2a437f873702fa))))) (q (q (q (q (w 0x18842fe803d03ee 0x1b9a054c9130fca 0xfe404080a91302 0xfe01f80150822) (w 0xbac0d681ed1461 0x1d4a040c9e505ce 0xf400a803f0122 0x1eca01fc03f0dd6)) (q (w 0x9f413a88130726 0xb0427882e905ce 0x1e0a054c03f0123 0xaf4426890b1122) (w 0x2f63c282a90576 0x69c13c82751215 0x39c17482e7054a 0x2f43a1837b077e))) (q (q (w 0x1e1448988470796 0x104c0dc40bd8ea6 0x29f4476837b0e92 0x1ea430882a9057e) (w 0x25442058468820f 0xb9c13c8275004e 0x594213414185d2 0x24d413c89df0062)) (q (w 0xaec15f82bd020e 0x502083c4110282 0x41c05e41a1857e 0xfe400a803f0152) (w 0x1d544428756820f 0x29f415488c9109a 0x18440d081410eb2 0x2a405e81070f52)))) (q (q (q (w 0xfe00a83f9007e 0x16342e284f50ec9 0x1194173873b04fa 0x1e343a582a9033a) (w 0x17f4395870503fa 0x1d7c48988b70c42 0x2a601f86ed007a 0x2441bd80d711d9)) (q (w 0x6843a5875f0e76 0xfe401f872b0152 0x28c3c1403f802a 0x1e42054c7850f02) (w 0x9e405ec8670726 0x2794169891104fa 0x3b40be89be820f 0x50634687c10e1e))) (q (q (w 0x226c07683cd137d 0x50405187110d1e 0x9d405e4141807a 0xaa4173827d04f2) (w 0x146c28e81070282 0x1f5c4258272817b 0x41e28b851d0822 0xccc39980a30e69)) (q (w 0x146c28e8107017a 0x145c054801507f2 0x2f601f851d0a36 0x146c3ab80a30ea9) (w 0x41c01f80bd0a3a 0x2f601f801507f2 0x16bc1e1837b0e75 0xccc07682950ae2)))))) (q (q (q (q (q (w 0x2444341874b02fa 0x15820a0c1fd04fa 0xb4c488839304f2 0x1f8c1e141a193ca) (w 0x68434180ed052a 0x1cac199873b06f6 0x504433874b02fa 0x1d820a0c1fd0e56)) (q (w 0x1d943eb8515110a 0x1bb438281410343 0xfe401e80bd0ebe 0x41a05ec03f002a) (w 0x5405e803f0122 0x2440d0410787f2 0x5401f80bd020e 0xe943d6401587f2))) (q (q (w 0x1de45158644807f 0xb441668128817b 0xfe25a803e820f 0xc5446f82f9012d) (w 0x5b40b78165084a 0xbac16681070062 0x594210403185ce 0x25e13c82eb02de)) (q (w 0x41e16882cd0f21 0x50609a82cd01a9 0x5b628e85170f11 0x686387817d0f01) (w 0xbfc20583730d71 0xaec4f141a385f6 0x7de2fb888e8373 0x26620fcc2cd13c5)))) (q (q (q (w 0x94a100c28d03ea 0x6ec09e821d818e 0x5f4100856f0fe6 0xaa40fc890b1462) (w 0xbac0e982e705a2 0x7e42dc820184da 0xf6a120c26d05d6 0x4d40f9425d801a)) (q (w 0x179428542698262 0x54120803c84e7 0xa4613682ea8483 0x31c0fd4295802a) (w 0x25f40d1825d03f7 0xa540f781eb0482 0x9b4173801504da 0xd8c0fb4295802a))) (q (q (w 0x1b140be876f1382 0x20412e89351216 0x6b415489e113ca 0x9b417581d305ce) (w 0xb6406386428103 0xb9c17581ad0102 0x90400a826d007a 0x59410e4081852a)) (q (w 0x7de13682eb12d6 0x5210ec17d0ad5 0x20614a808103ee 0x2440f781a306d5) (w 0x31c0dc82eb12de 0x54048c26d12fa 0x16ec35842418102 0x6c12882990db2))))) (q (q (q (q (w 0x31c0fb82e705d6 0x6e136891b0186 0x20600a80810482 0x6b40f781fb0ac1) (w 0x9b44be82e705d6 0x270428a854c8187 0xb9c10082a90eca 0x74c0be826d13c2)) (q (w 0x7dc3af87050522 0xf400a80c30ec2 0x204061801b0102 0x256c3644015802a) (w 0x972061c0250103 0x94c0d6822102ca 0x31c17382eb04a2 0x7ee295802b0e12))) (q (q (w 0x30c0fd801b0122 0x171c4684015802a 0xb9c0d68911059a 0x10341dc401b85d6) (w 0x29c2048c8d10252 0x18ec28b81fb81da 0x18d4319864b0c56 0x1a4c188868e8403)) (q (w 0x145c2ab853f0d12 0xf434886770d02 0x1a4c1be424183a6 0x2bc28b87d70df6) (w 0xd9403282410232 0x406b81d3007a 0x21e428b8a708483 0x90437f86e70e6e)))) (q (q (q (w 0x180427442018402 0x3b453887d70d26 0x1a0c31e874b00ca 0x80439586ed0e0a) (w 0x6c04889e5045e 0x30c01e80150002 0x74c17381ad0552 0x80617581ef12fa)) (q (w 0xe5c1e684c312bd 0x191c315863b0a3a 0x244401880968483 0x19dc2ab86888063) (w 0x1bac2ab8750812f 0x1b8c2ab870a852b 0x1bdc2ab877a8533 0xa5414c8a750a3a))) (q (q (w 0x90403280970232 0x147408c89f8812f 0x1ccc33e86370e52 0x27841968031012e) (w 0x74c00d800102b6 0x80400a891105d6 0x1d7200dc0c3007a 0x74c01880010aae)) (q (w 0x278431e80650dda 0xb9c0d682cd0ac2 0x278416e872b05d6 0xb3400d85610ec2) (w 0x80417582e7035a 0x1a3a00dc0c3007a 0x1a3427c895f074a 0x1d5c076807e8063))))))))) (q (q (q (q (q (q (q (q (w 0x13ac35f87710f16 0x1f641f4839f074a 0x1fec3aa40978b5e 0x1a404b835106c6) (w 0x29ac3ab409782da 0xe7c1d2839509d6 0x18ba120c3e906b2 0x1db439187550c2e)) (q (w 0x9041b187890dee 0x25c0de81bf023a 0x16bc3ec88010a66 0xc43e1854d0b2e) (w 0x20bc4af403182da 0x5b4018870f09f2 0x1b9c43c8a708063 0x8bc06b80310dfe))) (q (q (w 0x40b682a913ca 0x257c27c84c28063 0x9060b686470ba2 0x109423284950ef5) (w 0xcbc182817508c2 0x28ac1ab8359037a 0x14442cb88010a5e 0x90403287c30a9a)) (q (w 0x13a439a424182da 0x14fc1f484b5074a 0x1f6439b87290796 0x59419687c30482) (w 0xc404889e102de 0x6b415480150002 0xf417581d305ce 0x6c100816d0186)))) (q (q (q (w 0x189c20685468063 0x1dea14ac1290772 0x119424a86f70aaa 0xc140ba842508c2) (w 0xd5c1ac81bd065e 0x14442cb88010a5e 0x1a0a14cc7c30a9a 0x1d2c15489e503f6)) (q (w 0xace032829883f7 0x5bc0b2863d05ba 0x540fd809113c2 0x30c01e81d3035a) (w 0x145438286ed0e56 0x6c01887610eca 0x6e17382eb0402 0xc623c80c910dd))) (q (q (w 0x14404180db0225 0x21bc510833900da 0x24423c81a90366 0x9e40f882e906de) (w 0xc4468405184ea 0x14a018c21105d2 0x32609488d1081a 0x9e4028803103d6)) (q (w 0x14600a801b04ea 0x20c1a0803306e1 0x10941fd4033810a 0xce417b844b062a) (w 0xcc038806d02aa 0x6a422e886f0366 0x9d413c8091036a 0x9f402882e9002a))))) (q (q (q (q (w 0x46432440338036 0xddc1f483a50d1e 0x1fec341406d865a 0x1b603687050e96) (w 0xcbc3d485b30066 0xb3c43782d101ae 0x5400082e90122 0x30c01e827504f2)) (q (w 0x6c13e805110ce 0x18ec49e807e8067 0x18cc325863f0c5a 0x194034806705da) (w 0x1ca2033c35706aa 0x19e03386e7125e 0x19c37f815d0c69 0x132c28383fb0822))) (q (q (w 0x16542d985fd108e 0x1ea431089130aca 0xfd4226854d0a22 0x3640894067865a) (w 0x1a607a804d020a 0x7f425b837b0961 0x1c143b187650e96 0x188403385fd0dda)) (q (w 0x95c034833901c6 0x14443380c3007a 0x66413e800105c2 0x24c19781e9035e) (w 0x6c40d3845d07ea 0x6c13c82750192 0x1ee2033c0150066 0x1a63f885070686)))) (q (q (q (w 0x35c3d485b300d9 0x24c197806700d2 0x406481b103d2 0xf413a8279002a) (w 0x9f402888670186 0x6e00d803305c2 0x6e44b7821111a1 0xc2019c1f113c2)) (q (w 0xc601989df0372 0x1a5a019c2bd0bbd 0x6e4028c8d10252 0xc40f781eb00cf) (w 0xb9a018c01b002a 0x1b60338069857a 0x19a03fc01b002a 0x5403f82750066))) (q (q (w 0xec44d240338036 0x277c0b7899709d2 0x19e13c82e70582 0xa6403fc0650c71) (w 0x16a041c16d0482 0x18dc39383a50232 0x19c04187350cfa 0x5bc0e989e1065a)) (q (w 0xb0448d89df02ca 0xaca02dc27905ce 0x1d9431e82dd0a2a 0xb0402d872b0ec2) (w 0x27840e9816f02ca 0xc400a89df05ce 0xcc13c80c3007a 0xf5c1a5401b8036)))))) (q (q (q (q (q (w 0x6b411080908063 0x31c17582e704a2 0x1b400a801b04da 0x5600d826d002a) (w 0x27844ef81ef03ed 0x1e4200ac01b002a 0xa5200dc0d5007e 0xaf44e64033859e)) (q (w 0xb44166825c807f 0x19e0b7826080b7 0x2682036c00d1459 0x1dbc490408388ea) (w 0x196c1d78734810b 0x1b63a7806c81b3 0x273424081eb1141 0x1c4206dc2d301c6))) (q (q (w 0xcb413940e3875e 0xebc31440f58362 0xfbc06c83650c92 0xcb41f8415587da) (w 0x26320d7c871079e 0x6bc13787c901ea 0x1e4207ac2d1139a 0x28c12e82d30b7a)) (q (w 0xf3404287f70bc6 0xfc41f68363078a 0x194403686a5074e 0x6dc00a87af01ea) (w 0x24d43d780f4835f 0x3d60db8015035e 0x3d40d7c2650d51 0xb443d182e881eb)))) (q (q (q (w 0x6ce16882e704de 0x12fc0fbc5470e99 0x6cc51882c1103e 0xb9a0d9c1af0056) (w 0xf3429b41fb84d6 0x806394867d0c6e 0xfc41b283e102c5 0x244410087af02aa)) (q (w 0x5407a826b121a 0x1f242d54201836e 0x3d4135890d0402 0xe7c16b88708403) (w 0x9ac0fd82c10402 0x6dc00a80f50262 0xc2c16d870a81eb 0x195c03283a71086))) (q (q (w 0xb0431a86ff0e02 0x4c413581fb121a 0x5407a802b0366 0x46c31c40f5836e) (w 0x250c3f841b38cba 0x3a100c1f3065a 0x194408d800f8c82 0x9943d7820101b6)) (q (w 0x6dc00a826f10e2 0x6a06dc2d305d2 0x7a40f882290192 0x9bc12b81b701b6) (w 0x3d416982e904ca 0x32607b83848037 0x9bc13282d30036 0x193408d862a8037))))) (q (q (q (q (w 0x45c2f140db8af2 0xb444e642018ca2 0x171c06d82010483 0x54132801b04e7) (w 0x16a00dc0f5036e 0x16e48882e70b8e 0x243406d401b8036 0x18d214ac26b1222)) (q (w 0x28c432b89cd0236 0x99414a82d30192 0xa54132827304de 0xa5400d802b00b6) (w 0x6e0db801501ea 0x17441e589cd0d89 0x1ebc1f883ed06ca 0x19bc1d7878a80b7))) (q (q (w 0x38e07186568193 0x1b407ac9cd0c75 0xfb41e5810284e7 0x89412e429587e2) (w 0x20e443481eb050e 0xf2c06442879296 0xe9c3a4429982aa 0x7c404242b38cde)) (q (w 0xa6414a42b983d2 0x1934018866a852b 0x1d1453e834a8063 0xc61598031074e) (w 0x19a14cc1ed0091 0x3a2033c26b0262 0xd8c3cb42db907a 0x3661f683ef01b2)))) (q (q (q (w 0xb9c4f382cf04b9 0x972186c26f10d2 0xb3c15c80910346 0xb9c4f382eb057e) (w 0xd9413940918916 0x1ec40368729059e 0x68e0db801510e2 0x1cdc36282cf00b5)) (q (w 0x9ce0db801510e2 0xba40f5805b1269 0x16e0db801510e2 0xaa416784a709f9) (w 0xfb42da880f00b6 0x21c40d182730796 0x24413281b7002a 0x1f7202dc1b7061a))) (q (q (w 0x16e02d82b984d6 0xd8c48583cb07e5 0x74c362806d126a 0xafc16780850066) (w 0xce17389e705d6 0x21c40d1860d04e5 0xcc13281b7002a 0x6dc00a830d10e2)) (q (w 0xafc2dc403380b6 0x4c413581fb05d6 0x8843f540338066 0x13f425a86931132) (w 0x10da02dc2a904de 0xe9c33341a38066 0x2634309805a84e7 0x68c1cf82b3050e))))))) (q (q (q (q (q (q (w 0xcc06b81b7002a 0x1e412e428784de 0x9bc4348287019e 0x35c0db801514e6) (w 0x19431d42878066 0x236439b430f8e52 0x16d440789648623 0xacc4a58031096a)) (q (w 0x540d1839f129e 0xa1c01980d7036e 0xaf412e403184de 0xc453941a38576) (w 0xcc06b81b7002a 0xa1e03380488063 0xcc06b803114e6 0x124a018c1b7002a))) (q (q (w 0x14bc0d084f90622 0x12241dc85111022 0xedc214841d05fa 0x4f44a584e90652) (w 0x8840cd822f1132 0x74c0d681f105b2 0xb9c17580db01ae 0x6dc00a826f061a)) (q (w 0xf2c4af40338062 0x1b1449a80850623 0x279c048831780da 0x1a0404b87388123) (w 0x25e06b87030e52 0xc6632d81170cf9 0xd4438787fb0d19 0xfa404b831912be)))) (q (q (q (w 0x1f0c3f985b3037e 0x8bc09e85110f52 0x35c16c81f10336 0x74c0d6809101b6) (w 0x21c401882e705d6 0x2460db80150066 0x25e36288e70f21 0x6dc00a887103d6)) (q (w 0x197c1e5866e85b3 0x11c4191c5d10236 0xc5c4e68871065a 0x5443882e905b2) (w 0x179c25142d9836e 0x25c16781b501ae 0xb640db801510e2 0x19ac08b868c866b))) (q (q (w 0xd0e18c895f0683 0xcd418b82cf01ae 0x95c13282d905c2 0x5401988710122) (w 0xb9a019c031036e 0x24613788690346 0xa9204bc257012d 0x27340d380db01ee)) (q (w 0xb9c1748265012e 0x194408b8686812f 0xaec15e81a38402 0x21c404b8201857e) (w 0x6dc00a80330122 0x25fc23840338062 0xc8c0f7816f065a 0xcc135890d05d6))))) (q (q (q (q (w 0xc60db80150062 0xee4223841d1395 0x252c274870d0652 0x1c3c25a846508ce) (w 0xaa402d844901fa 0xfb42da880f12f6 0x195c3808679074e 0xac0db80150e26)) (q (w 0xc418680d704de 0x24432b8679022e 0xac0db8015061a 0x10b417340338062) (w 0xf2c36e85b5101e 0x5432b87030e26 0xc40158711036e 0x16dc3cc88cf0066))) (q (q (w 0x1c0c38883cb0dba 0xac38986570e02 0xc40db80150066 0xf2c2538a8080b7) (w 0x95c03686c50f22 0x25e07b8a8c8123 0xf04394830f06ad 0x19f4296872881fb)) (q (w 0x47c3aa42d98e4e 0x1d5c34087590d4e 0xccc05e8742823f 0x26c20182d9023e) (w 0xcbc04983f913e6 0x91407380fd05de 0x95c0d382a1054a 0x20fc06b82650122)))) (q (q (q (w 0xba419685b30b52 0x25c06b83ed12de 0xb9c1328091139a 0x6dc00a803310e2) (w 0xa2048c05b0062 0x1b14328879101ae 0xaa415d82bd057e 0x54019805b0122)) (q (w 0x28c2014c031036e 0xce17389cd04ca 0xcc16782cb1461 0x45c08d86790c6a) (w 0x1c43fa40338cae 0xbfc18086410096 0x824339811305f6 0x3dc49f82a5048e))) (q (q (w 0x99432881a30236 0x273404b80da8097 0xcc10082e70096 0xac0db80150052) (w 0x109438540298062 0x5940b783050616 0x46c03282eb1086 0x1bfc3808635074e)) (q (w 0x13fa019c02b0cae 0x13f2025c73711b2 0x16e3a487470156 0x216c31388510095) (w 0x23f4182842507f6 0x2c414b805b06f2 0x5bc1968253049e 0x203c17581ef02ca)))))) (q (q (q (q (q (w 0x35c06d83ed0b6a 0xcc14382bf10e2 0x9ac0fd890d0552 0x540188029025e) (w 0x19ca00dc01b036e 0x7a417140299412 0xb3c165806c8063 0x12e23a80528067)) (q (w 0x17443ac8a530a45 0xc202dc155052a 0xb2c4aa4031859e 0x1e12038c03105ce) (w 0x22ba048c71302fa 0x26e1378869019e 0x2f6135813110bd 0x33e005800709b9))) (q (q (w 0x35207ec7a91101 0xb4448b411f864a 0xa5621580fc8403 0xb4423e84cb0401) (w 0xc3652d870285b3 0x7bc187c43f0691 0xb3c4854317825e 0x6c40f9432393ca)) (q (w 0x7ce117897a8363 0x9a6134822f1319 0x55e4958157126d 0x1852192c1ed0bc5) (w 0x1a1c2f1433588ce 0xaec15e832486af 0x246c34382e705d6 0x19ac1d38744864b)))) (q (q (q (w 0x18ac1b6868c86df 0xdd64a9874286e3 0xdde32b83a70e01 0xdf632683a70cfd) (w 0x9a6130826909d1 0xba21a1c34311d1 0x157a183c1eb060e 0xac1474385859e)) (q (w 0xa36015828c851f 0x1f1a1c5c02b0c5d 0xb3c04b43938056 0xb6609a82d8812f) (w 0x2242149c09f0525 0x28c05e43958262 0xe5e1088864817b 0x26fa1d8c117085d))) (q (q (w 0x9c416b43b98056 0xeee16f855485af 0x1e920bdc40502f5 0xac4da43c38a36) (w 0xf2628b853e878f 0xc6a1e7c02b0b01 0x21a4074431b90d2 0x88e108822281d3)) (q (w 0xb5a1ecc02b112d 0x144c02a42d78262 0xf6e28a86ae80ab 0x151a1f0c0cd146d) (w 0x19cc0fb41ab8356 0xf9e07689ce83ef 0xfbe31a811b0cad 0x24c21f9c1a70329))))) (q (q (q (q (w 0x14cc147440583da 0x6c60d882e8851f 0x104e4238887089d 0x1c02216c26500f1) (w 0x3b4348442f902e 0x1c0c1e88678886f 0x1d9406b884c8893 0x48c3f0444f8ec6)) (q (w 0xa4003800b001a 0x21a426882bb00ce 0x49a033c1ad04de 0x5444f9446b8412) (w 0x1c041d2870488e7 0xaec15e87ce8903 0xbd41cb44898d92 0xa16244828485eb))) (q (q (w 0xa140f387fd064d 0xb3c40342858572 0x12dc1fb8534864f 0x764172448988ce) (w 0x279a257c2cf0927 0x9ac47044b184ca 0xba421687b28973 0xe942b0442d8582)) (q (w 0x1eaa261c6a50f22 0x120438844cd84d6 0x134e0ef82ea8903 0x137612781c30541) (w 0x1bc0c744f3897e 0xa94163886080df 0xb1e1e685a0831f 0x61e0c7818710c1)))) (q (q (q (w 0xa9415182090249 0x3ec07c85c0824b 0x13d61e6834a831f 0x13e60c68209054d) (w 0x37e070832b01bd 0x78c070c1470395 0x22940d4804a8657 0x4962f881248097)) (q (w 0xa9a27fc51f0c75 0x60c005451f8316 0x59440541838daa 0x148e420843d0842) (w 0x1eaa292c1a914c5 0x1dca299c7fd0092 0x1c643ac45359336 0x1d6229bc7850e6e))) (q (q (w 0xac41dc4437886e 0x14f60be833301da 0x1cdc081815d0c95 0xe1453785608207) (w 0x234c024415d92d2 0x9e4269453f84f6 0x279419381290a93 0x155e10f82e68aab)) (q (w 0x1024099840b004d 0xd7e23a835e8ad7 0x16fa17bc2f712c1 0x146c39a428f851e) (w 0x146c3c845718e56 0x146c3af45738ac2 0xa0c364817d0906 0x1d5c28d874a8aeb)))))))) (q (q (q (q (q (q (w 0xc3e097830e8af3 0x15ee39585170e6d 0x1d922bec1df1461 0x1cd20b6c16d09ee) (w 0x28f412844f7918a 0x94a1b5c36b097e 0xdae1b58147147e 0x92c093801d03a1)) (q (w 0x1e74411401d8412 0x132613b84c8824f 0xe622c0c5a50735 0xee22c1c50f1212) (w 0x8840ab43b981da 0x5620abc09b1256 0x1eaa00fc1cd003e 0x7322d0c27b04ee))) (q (q (w 0x2542084c1cb0212 0x16ae1c782c104ee 0x16ac13b81810d49 0x16ae3a4838f0bae) (w 0x11c22dac7d907d1 0x14a2238c51b074a 0x27415345bb833e 0x16f610482510412)) (q (w 0x9440a782090245 0x200c13f45bf84a6 0xdec475427f868a 0x99e13382508b8b) (w 0x1fe412183210739 0x10943ae43218fbe 0x14222e4c3050616 0x131c27585cf844e)))) (q (q (q (w 0x2c00386308ba3 0x238c0d485468017 0x72a2e9c4eb044e 0x7f42fd401f803e) (w 0x26e22ebc50f028a 0x4f405884170b46 0x105e110819b04a2 0xe722c1c1fd0b05)) (q (w 0x3b441a45a386f6 0x178e07d81868bbf 0xf1c38583bb0dc5 0x81e23a8206878f) (w 0x108224bc7bb092d 0x17964f98a130c4a 0x73a0edc18503b5 0x16941ce45e78daa))) (q (q (w 0x153e2a789128be3 0xb922f6c26b0bd9 0xaec2a285ed09e6 0xafc4e144f38272) (w 0x17ee1fd88048bef 0x79c34e802d05d5 0x25cc352402d831a 0x290c0e589eb083a)) (q (w 0x278c32e4601831a 0x185e14880008c27 0x189632e81170e75 0x7c433f82eb04da) (w 0x1892315c0010452 0x1a94312c67f04f2 0xd843fe82eb057e 0x18ae31581f1007e))))) (q (q (q (q (w 0xf432e81e50c2d 0xac000801b022e 0x1454114867f0e02 0x18ac3a282ad0e92) (w 0x3dc30342298e76 0x197439d81170cfe 0x8a415d82e704ea 0xbac15f8624855b)) (q (w 0xab435281ed05d2 0x52114c229007e 0x4640d9867f14ce 0x6ce11486390e76) (w 0x1d1c13b846912a1 0x5ac000873f0a32 0xab621f84a48453 0x1a7230bc2271245))) (q (q (w 0x18960c082bd03b2 0x1a92010c0210629 0xeda18ac2bb057a 0x1ea430f43b7802a) (w 0x18ae23385150c3f 0x1cec1b689cd0c71 0xc54173462d87b6 0x1ce2317c2eb03da)) (q (w 0x16cc31786391476 0x147420f87490f52 0x2a1c0d980010e76 0x1041a889a2883f) (w 0xba2020c1bd092a 0xdfc02043518582 0x23ac1e088010a5e 0x1f0c2a685af0a22)))) (q (q (q (w 0x11343ea87390022 0x39c07d80f9078a 0x181c23288c70282 0x5ac23480eb0456) (w 0x14643c3817506a2 0x122c39f86a30e8e 0xb0405f841f150e 0x1e1a008c6cf0002)) (q (w 0x9dc35282e9034e 0x4160801104f6 0x11a41744011883e 0x1cfc13a82790f0e) (w 0x239a020c001083e 0x10420f825710da 0x1060088749150e 0x151c0c4862d0e85))) (q (q (w 0x1043a3827b04ee 0x2a1c39f80bf0f0e 0x40088749083e 0x1d1c536884c8083) (w 0xafc18a80490cfe 0x402082a905c2 0x443a4841f150e 0x10649f80008023)) (q (w 0x1c9c39c84f50e75 0x10433f80bf8366 0x1f7c374823d03ea 0x1063e187d90c42) (w 0x6dc141856705cd 0x10412b82eb0002 0x8a417340418022 0x1d243a382c10b56)))))) (q (q (q (q (q (w 0x400885150a32 0x8a601280008283 0x40a080250081 0x1a944f7812c8083) (w 0x18940e581df0ace 0x6dc141818d0f7a 0x10409e80010022 0x1f0c3ec80be825b)) (q (w 0x3dc33f81410452 0x17bc2a3423d8002 0x60406a82250f36 0x10843038974844b) (w 0xa940c085ef0d4a 0x25e40358892883f 0xfdc3a0841f0e8e 0x1d24233845308aa))) (q (q (w 0x18442ed85fd044a 0x1ea428886210bd6 0x7d40ba83f90282 0x1cfc11e82a3054a) (w 0x4f400080110916 0x4b411487430082 0x6dc2b380488083 0x10418a82830022)) (q (w 0x184451240118002 0x443a382290f52 0xb043a4851508ce 0x4b43a180410552) (w 0x131c06a40118002 0x1cc0e74041826a 0x1d140f3835080d7 0x8206ac0010022)))) (q (q (q (w 0xab40e78423063e 0x1a72010c43f0296 0x424d812d862a 0xce20a0c0110e8a) (w 0x118c24e88a71146 0x15e0c6845d00ae 0x89600881e70e89 0x27ac0a080570949)) (q (w 0x40c6845d044a 0xba202bc0110e8a 0x79c4f58001062a 0x1a920a0c0110e8a) (w 0x604112830f0ffa 0x1d1400080570282 0xd2202bc0d50022 0x6340c082f51252))) (q (q (w 0xbaa0a0c1e709a2 0x8a60f3801f147e 0x443a280010282 0xb920a0c05701aa) (w 0x60440585a1062a 0x8a40f3873f031a 0x1d1400081410e8e 0x15e02b80d50022)) (q (w 0x180409882250259 0x634008874507f6 0x15e000805707f2 0x423a80a307d5) (w 0x356008874507f2 0x1974438825f0f59 0x1d1c0558513002a 0x15c54386e9128e))))) (q (q (w 0x1d241fd80110e8a 0x1e1c173412d81aa 0x50600083f908b2 0x1974438825f0785) (w 0x1cec1eb867f13ca 0x184a112c4d10366 0x2ac39d82250bf2 0x8961ae87490366)) (q (w 0x4b4112834d0e8d 0x4b606a86e90282 0x62422c89a10d49 0x443a2812d12a2) (w 0x4b600083f907f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12483739734),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,810742502202146832),(8,12214739030),(10,1425561),(13,100613904670767),(14,56524034381555443589898378),(15,8486322025807343861928),(16,8892371099298552996009),(17,828762948562706598),(18,12550848575),(19,8560329705972183711912),(20,6789212565475876470904),(21,516155),(22,1085496718114906287),(24,101166680875153),(25,103915124400218),(26,1049431081818857606),(27,15504023778),(29,139104060145845),(30,11677450286),(31,12550774929),(32,9335174029561348718773),(33,38689426666823268199686206),(35,1139543212648169648),(36,16711549097),(37,76473450479738993235148974),(40,129204697268392),(41,8707921672960638042284),(42,37783396384898949862441016),(43,12215246934),(45,871585959133813122043715788832),(51,9298280513373228949681),(52,12550865069),(53,96768768655505),(54,98967590600794),(55,1058442681200550027),(56,564556274700693874521679208582),(60,12550865077),(63,648565630643331087),(64,102266796621887),(65,1139543212648358057),(66,1080962878159519856),(68,102265051635847),(72,9298212957725321977899),(73,129206173704365),(74,111838108835818465202454612),(75,12550774941),(76,8412566580757278351528),(77,75264524637584925044097192),(81,16980582641),(84,1053910490579599466),(85,138546586230870),(86,828762948495360138),(87,4722803382616404246560),(94,136905372393641),(95,193521630494749),(96,819723857899733021),(97,12215238719),(100,9298275989428407902297),(103,1026919682631073959),(106,139103456116822),(107,16912711773),(108,871584749912845593437014818848),(109,702645114417979425),(110,138554572652590),(111,55616786497414924738887814),(112,824255500577489065),(113,9150422813660022513722),(116,76171514195260712118804647),(117,139104060121269),(120,9335137971074227364009),(121,846763051541749900),(122,103365703581712),(126,4722911475605067776056),(129,100954603745421208274419759),(131,1139547057851531384),(132,8597218666330316988586),(134,1139542659670909103),(135,36574175493945280184918033),(143,9335151511563211866289),(144,29922832695026112912244742),(145,91819019944070),(146,6936818045462168944774),(147,842269349196906635),(148,124806650757288),(149,14905419600110310195234),(150,124807187710038),(157,194620672491619),(170,871584746666182607667114770464),(171,616566985831104713710858780840),(172,1035927981128999046),(174,136905372180576),(175,19940691831599649017217128282678812719),(177,702640713217220636),(179,127008761127081),(182,16913399937),(188,2170465435547780508135207559380998),(189,307042983687456028022492430370),(191,103366375415984),(193,8412526041763025109131),(195,76472970648196653763477643),(199,1080966725309087856),(201,837765199746654346),(202,1053937981860438154),(203,70730683680984159992774825),(205,103916131229862),(206,109411771653779054783848495),(208,8855491099955487432747),(209,54408008319310178454085665),(210,68915708518061078327165096),(213,1067478468093370536),(215,16980041909),(216,8855504611858042912912),(217,704545),(220,12550840473),(235,783705507583754289),(237,1058442131310518414),(249,136905640829109),(251,9335079424828491792552),(252,16980025497),(253,12617965737),(256,139104597401773),(259,76473450479740094089068732),(261,851282596369686674),(262,102266796671155),(263,100067639189650),(264,16175112368),(270,264937908971150434294726705166),(273,76171514199765411257778348),(288,16979959953),(302,8412544060560386654376),(304,9298280537012527620276),(305,297135834677144667480610062360),(307,824258249557745814),(308,623997044287584760876770902160),(313,8486186877131357364311),(319,31133197558862717720846350),(322,132503433478190),(323,138555176706217),(324,18136064262251954405949466),(325,106389641527147771350720529),(326,1414163272303001642),(327,1589803657770450970),(328,12282364057),(329,103366643605651),(330,38690090848697359949873208),(332,16711491729),(333,9187577558973266985127),(341,10335993871),(342,1085494517749383337),(345,1134990677303369817),(348,16174735529),(354,9335079425928473149594),(355,316941969865886791144912953366),(362,309519165923820841466545766479),(363,1121515066954801321),(364,139104865837229),(365,343046002946017638736012063498856568250518),(366,79172421288017),(378,623996742093032377854448730280),(379,14832705692),(387,16175136941),(388,2535600817008393585954241739202585),(390,102265051127866),(392,37783101264017017608462398),(393,1139544862049927341),(394,103916399558742),(395,1135039612953878697),(396,702645111263707169),(397,76171514195260712118812839),(398,55010736915381601364787232),(400,8539466439743022005193428015923222),(401,8633927499195157258346),(402,102816686415900),(403,11745468573),(405,1085468127255675049),(406,131951059804241),(410,38690238436166247341850686),(411,262466865186225991416331452422),(415,316950433269001832383797231648),(416,8855139800492855271457),(417,594258372572334214981888966718),(418,12322888959833724805134),(419,130303873360038),(420,9298244509318241452204),(421,12987016787981905813536),(422,16711647413),(425,13872496542763753201720),(427,810742502202245148),(431,1139543212648112304),(432,16174776465),(436,123617129618052973334986786),(437,68915671624572380950904982),(439,1080947480969617497),(440,8855139796093801996316),(442,128653061865561),(443,837753100084912186),(444,240188176162233725026115518486),(446,702645111263797276),(448,12470404365078758055954),(449,132506722107537),(450,16174653597),(451,16711647385),(452,1139547609755197624),(453,11585118278274758623261),(455,139100771778736),(456,8892389116999019921579),(457,11142315338119512449038),(458,138555177099433),(459,9150670557827942449320),(472,309521584107469920160161439769),(473,1121521666105114777),(474,1121528814205984944),(475,119311240331438),(476,27808651491857247890653213),(477,4722830383871055749134),(483,6125867125761287662362824324538382),(484,4612208489316584243260),(487,940939013525417482114432458781),(492,1396148323836420118),(493,4612194984014522073136),(495,16913244316),(496,100616790794378),(499,316941969865886788397945847837),(503,6862873421734660751393),(505,1053939631262097546),(508,1917155),(509,1884387),(510,1139513522478481561),(512,1139547060938694829),(514,12282306705),(521,1032480683002443312213669929042),(523,31406743816926471513883882651977973847),(531,127008760971398),(534,9335169525961721340087),(535,1116994972370542650),(538,309521583996834513704880406566),(539,1134992876326314011),(540,37783396389404198757171250),(541,4464548965584470523936),(547,1080992019110232232),(548,837755300987248698),(549,1117024664621220008),(551,9298275991625551822908),(557,8412526040113757782109),(564,1026919682966642856),(565,842273747645841542),(568,4464548965584940433470),(569,74962256293718160435437736),(575,1139547610761625781),(576,136351924822074),(577,9150639005139001606187),(578,96768768688143),(579,13023865236834247958607),(580,316950433453541338962274517042),(584,138555109974133),(585,103366442475693),(587,4722875446807511941168),(588,139104597409979),(595,9298276004824792498293),(599,101166815223965),(600,12282405021),(604,102266863739049),(605,13208350699117684908079),(606,1121528813870096557),(607,8412557571359201657000),(609,1116991675178483801),(610,623997043402050974995499638963),(612,136903694917813),(613,1117027413601517748),(614,68915597837598835160244396),(615,138554908508340),(617,12349464745),(622,56826413432934087280435375),(626,12765561280206010277917),(633,842274297670443183),(635,138555109056590),(636,8670811988390866796691),(639,79171347497041),(640,227808473500905415388657041433),(641,2596403474235352339042147869786191),(648,28455206974),(655,842270998598467723),(656,309519165923766788373264859153),(657,623997044324487282064853745838),(658,69520208330367038190379181),(659,15089733908562725388294),(660,15089887040847405711394),(661,12416393279),(662,240187873930778810921380978714),(663,3481969),(664,2810167),(665,1121521663353413804),(666,15369699448),(667,12766281934764289785882),(668,1589820702147141654),(669,14027415690),(670,309517351981630540618521763869),(671,16711876777),(672,824254950418858126),(673,70729060363004822636822699),(674,102816686661805),(675,1026919682631098536),(676,11745435801),(677,102816686669997),(678,28992077886),(679,576524529481269298),(681,91579931144341311065571375),(682,124806315090073),(683,12617949363),(684,2596428235151315378489095767769102),(685,3615971714397513334806),(687,16174776493),(688,98967590600800),(690,3547447),(692,70126220951324129169359015),(693,127008962429102),(696,16644055118),(697,1116991675178483841),(698,9150638998538911440939),(699,3350845),(700,16644055130),(701,16912490574),(702,6862999540671404408890),(703,38689795628726339617931296),(704,1932092624492609558),(705,319415129713762429200075513878),(706,14942313105852063088706),(707,15052993570294320398402),(708,67133518578305132504567109716080394274),(709,203424885522482),(710,13651113082135461191735),(711,3023183),(714,3481935),(715,3514703),(716,3187027),(717,1396148323836420134),(718,3383639),(720,9187505471139035340972),(721,1540281106178818070),(722,3514711),(724,3383643),(727,3514715),(728,1035926881885814886),(730,15827882929327587393616),(732,6863017558368784359593),(733,123616354679158742884614178),(734,842274297670353043),(735,6899911046515867697290),(736,1080944184179867760),(738,4722780864068981342234),(739,16980418716),(740,8560036900521772703815),(741,3449191),(742,3481959),(743,1139544860908789941),(744,1139547609688113333),(745,9187577552375257735339),(746,1103507265045233832),(747,2616718072093635375570738139750442),(748,2973999),(749,3481963),(751,35062206468091818094813213),(752,113652604392412726822567977),(753,9335079424828693086347),(754,9150666051479267565734),(755,1026919682832384142),(756,1116972981198831736),(758,103366375366825),(760,1932092074401251350),(761,139104060407989),(763,102816082534545),(765,1058472368820052106),(766,3449203),(769,8633783376859517468778),(771,102816753819802),(772,1026942225639637192),(774,4612122917624927993888),(775,100949254004974105169363023),(778,4722929496601989447742),(779,136904768463029),(780,1121523865061089449),(781,1139544862318485692),(782,3383667),(783,4722929496601989201980),(784,28186771518),(785,27808651527896491276943374),(786,12550791341),(787,9298240006267967209642),(789,4612208498113751007292),(801,851281496925184150),(808,810742502202212376),(812,16980582581),(825,1026919683100868776),(841,1121530463808970936),(842,783706608773414958),(844,113643749955257346237980728),(847,1053937981860438171),(848,80273610948686),(850,98967590600790),(853,80273610948704),(858,38690090862199362336251929),(862,24361566270),(864,11611119761),(866,1135006073687965820),(867,1925349),(868,12483674158),(874,1026919682966675598),(887,16443179189),(908,12765628834750780792858),(934,139100771729578),(963,846779546699481258),(967,12322934001327489499206),(968,1116991675178483832),(969,2941231),(970,1117019159009239136),(972,3449209),(975,13577312604388730871887),(976,316949224343182217754622492704),(979,1058448728716075162),(980,27717009470),(981,8412526042313250930856),(984,4722803380417380991008),(986,4722848424659320815654),(987,4464634545523806371902),(991,91277699689437103546294314),(993,28723642430),(994,12987016787981636935697),(997,1044962122311065775),(998,1139543212648317130),(1000,16174743727),(1001,316950433453469273120892747808),(1003,16913465473),(1004,3514721),(1005,22482518078),(1007,3449143),(1008,136901480038566),(1009,2842939),(1010,3416379),(1011,9298240006267967250602),(1012,6863008530825745580095),(1014,1135009373028253852),(1015,2535581007851665260734022372622370),(1016,16980345005),(1017,3481903),(1019,16980418780),(1020,3449175),(1022,1482928),(1023,96218677297287),(1024,3547439),(1028,16979976365),(1029,9298280541963685331113),(1030,316941969902780279295553617942),(1031,3416445),(1034,8523422686684984516783),(1036,188022931521558),(1037,14315123807345938333762),(1038,1040432681274720431),(1039,16980418748),(1040,103366643802251),(1042,102816686686381),(1043,139100771729562),(1044,103366643826827),(1046,139100771664026),(1048,78624410157102),(1049,101166815174799),(1050,35062206468091818094813210),(1051,18136064257745605194104854),(1053,1414163272303042586),(1055,3383631),(1056,75264524642109965081100456),(1058,833266548055834670),(1059,3416411),(1060,2842967),(1062,563016480049315900),(1063,1121524407836917846),(1066,136351656714294),(1067,16980517037),(1068,1040432130981970062),(1070,842269348726947979),(1071,76171514199739022911635625),(1073,136354877939814),(1075,16644964481),(1076,16711983288),(1077,1058472918575866025),(1078,10201538649),(1080,16644243545),(1081,2535600816102142132265419658395682),(1082,3383659),(1083,1116994424628682904),(1085,1711436585998450748),(1086,1135044011470029001),(1089,1121528813870317752),(1092,3088755),(1094,14020376746725965987948),(1095,13577366650333239574576),(1097,1666400589724663858),(1098,7708226811946787237148528652976173),(1103,765696605491224627),(1105,129207784038539),(1106,1139543212648317098),(1107,1058448728581857422),(1108,7464520988888724116146246258475056),(1109,136904701575337),(1110,1666385743700254775),(1112,103915594293390),(1113,8486322025257252274310),(1115,3416427),(1120,1044962122311188519),(1121,37782879903088133026734142),(1123,139104597278907),(1125,6863008549519725232191),(1126,113643749973274491781316633),(1127,113645852915611894857523225),(1128,1058471268838637736),(1130,2028466290842674116885172300431366),(1131,1116996073896181912),(1133,6973711527561803710492),(1134,1121515067156136117),(1137,136905573990569),(1138,16711606448),(1139,563016479780880440),(1140,4722803382616941117472),(1142,38689574245281106435366974),(1143,4612122917624525439038),(1144,136903694426229),(1146,132506990739625),(1147,12359895043470191689808),(1148,138554908549300),(1149,13356005721448725102666),(1151,132502963167313),(1152,134702725243050),(1154,316941969902793790644325449754),(1155,100065759191064),(1157,1053941280395296874),(1158,12349415569),(1159,1035925232752582790),(1160,16980050077),(1161,27918336062),(1162,38690238350584107506073629),(1164,12618009843415447429145),(1167,4722645736836559159318),(1170,27808651554922487624187926),(1171,1441849),(1173,8486331036855090659496),(1175,13651032017342168522807),(1177,1121523865061097589),(1178,98967590600782),(1180,12282355881),(1181,614091105974070521880817033383),(1183,12550815901),(1184,9298244509318241558704),(1186,1135035756072149085),(1188,101167352135815),(1191,83569393999950),(1192,846779546498138282),(1195,466993),(1198,139100570378413),(1199,4169401060405654708286),(1201,2454451367623817491130021256298518),(1203,1135002771730112558),(1204,16712081577),(1205,1080965077316993168),(1206,12618608822715979259926),(1207,16174768301),(1208,1121528813870399688),(1209,1085496718383251629),(1211,12617965721),(1213,16711647415),(1215,127555698098265),(1217,233104854622267),(1218,842264949606695046),(1219,70729097265498520244568235),(1223,2007221),(1225,12987070831177098764368),(1226,16711549081),(1229,16711983320),(1232,132506990731433),(1238,15200693644017212915800),(1239,3039575),(1240,16979828793),(1241,136905641238716),(1243,16711983256),(1244,1540281106246066198),(1246,37783396384898398495891481),(1249,12617900177),(1250,1139547609419415733),(1251,56826413437437686773571754),(1252,12214452287),(1253,851282596503937190),(1254,12617883793),(1256,819754099772031030),(1257,127558852591715),(1258,1058449279075868826),(1259,1085463729074946190),(1261,8412544060559849750675),(1263,11812544665),(1264,11342651537),(1266,12147990681),(1267,12349513885),(1268,851280396406726710),(1269,1040428282691272873),(1270,136901748301977),(1272,1085467577835462710),(1274,101716369547318),(1275,127008760971335),(1277,134702389682322),(1279,819754100107386934),(1280,788210208669253766),(1281,113648324779315571773325368),(1282,1053944573828915243),(1283,122408351372412926619615298),(1284,15369437304),(1285,1062978720112394410),(1286,123315045737123898500644930),(1287,132503702012077),(1288,91276814245717717129936913),(1289,127008760971407),(1291,101167352037514),(1292,1121528813870399654),(1293,12349415591),(1294,111225898279992691517685777),(1295,106390195055573522660458525),(1296,1085496717980573866),(1299,8412526043962652614802),(1300,1139547061005811892),(1303,102266795933759),(1304,837768498281513018),(1306,819708464736944157),(1310,102816753819818),(1311,101716571013289),(1312,9334894774494990540970),(1314,68725987057750),(1315,1139539913509036205),(1316,842269349196808334),(1317,1134992874514653275),(1318,6420169582762187407393),(1321,1116976276981891161),(1322,36574175471427282584936465),(1323,6863008546769201127487),(1324,27717009467),(1326,96768768712870),(1330,76169300342747799676485774),(1332,38690238350579709459562525),(1335,16711590045),(1339,6936818046562150334610),(1340,132503030120464),(1342,138548934877277),(1347,100067235774527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c05585130c3d 0xc544d0839508ca 0x2a1c000812d0552 0xfec008874500ae) (w 0x220a06ac0d50e92 0x21c2096c69311f2 0xe3c051885707fa 0x1cec52280ae8283)) (q (w 0x8963a4835d0366 0x12741e285f30d49 0x1cec0a080af03de 0x1d140d9822510ae) (w 0x23043a0414186ba 0x1cec0a087b0844b 0x2a1c00881b30002 0x29e20a0c35d00ae))) (q (q (w 0x6f60e981bd00ca 0x1d14452804702ea 0x1b3c06a8a870022 0x280c3a3422980ae) (w 0xb9412b8277047b 0x2232151c6a5062a 0x5c43a382e50156 0x1d2421482a3088a)) (q (w 0x128c23284a50157 0x1ea43088605037a 0x5d40c4854d1002 0x8a400887450002) (w 0x1b3c543854d1002 0xa8e0a0872700ae 0x2ae232849b0155 0xc140df83bb0449)))) (q (q (q (w 0xe0c03f422586b6 0x2ac25281d3044a 0x2884231845d065e 0x20042cb82290546) (w 0x15343e186050c22 0x1d1437480010f52 0x50406a8a870022 0x1fe02b86cf0e4e)) (q (w 0x1d1c449837f0e71 0x1d040bc884103fe 0x6fc1dd813f0286 0x18e435280650426) (w 0x7ac0f881ef037a 0x1ba438b873d03a6 0x200406a80110e8a 0x2a1c31085fd0a9a))) (q (q (w 0x8f206ac0570d9e 0xccc22883f7109e 0x2ac2a582570e72 0x1294251842908ca) (w 0x443a2874901aa 0x184430287430282 0x1fc28885db0f52 0x402b8727150e)) (q (w 0x5c42a182808157 0x12941c783fd0f0e 0x35616088570146 0x39c1e287190e71) (w 0x5d4480882d118e 0x3540f781bd0d4a 0x1d1400080ab10ae 0x20043a181410022))))) (q (q (q (q (w 0x1fc3e185af0a9a 0x15c3678727150e 0x1a9418a834c80ff 0x144c3a3896f12d2) (w 0x181c23a869e8157 0xb9c06ac0eb147a 0x1d24160885700ae 0x443a280010156)) (q (w 0x13c53b413f80fe 0x7bc0ca82e50012 0x28a4352895108ea 0x28c42b82c1027e) (w 0x15c03f80ab0e92 0x600887450002 0x4601580250dc5 0x15e1d083a30b0d))) (q (q (w 0x11a203fc7db0c1d 0x2ae17482e702d6 0x4fe1d3853907e1 0x1f0a0a0c51714d1) (w 0x183a0a1c30b0b02 0x12dc30a417991ee 0x6f62fb8014832b 0x12fc042822704a1)) (q (w 0x7fe15e81470ede 0x63c0ff814f0249 0x7fe1298125829e 0x72c51f81ad0109) (w 0x7fc0c58125044e 0xaf404241ff9042 0x1702112c22704d6 0x93410482970ffe)))) (q (q (q (w 0x7fe0ff8125044a 0x289c2f686250f55 0x7fc12a82090406 0x1332092c1250ede) (w 0x5ea0ffc0230c4a 0x63c28f417b867a 0x49406580cd0b82 0x74403a801c831f)) (q (w 0x76092818f0496 0x49400e818b07c1 0x49635e8456803b 0x63e3eb885710cd) (w 0x9bc4bd806705d5 0x8960f189ea80cf 0x7fa0d2c0990349 0x18940d28131028e))) (q (q (w 0x99427941ff8c82 0x60415e89c6844f 0x7fa114c54503b2 0x89c114800f03be) (w 0xe6c29883d883ff 0xea4126c0b7047b 0x195c05b813e8547 0x2aa09fc7030e0a)) (q (w 0xb2415289110c0e 0xca426242c981ee 0x80c130844705f2 0x72c0ee867284c3) (w 0x26a17cc2030656 0xc2c2d1409b817a 0xc3e066846a817b 0x26a17cc18b05f1)))))) (q (q (q (q (q (w 0x21a417c8203025a 0x28c187824b048e 0x4b61b787608137 0x91c2f1842704c1) (w 0xc3c04d80030496 0xa1c16081fa8137 0x1ca204dc3f90136 0x26a130c9b912da)) (q (w 0x19a04dc24710d2 0x3ec04d8191105a 0x147400d409b861e 0xcb416e87608323) (w 0xa1e138885e848f 0x9c414382db04a5 0xa1e04d82030ce6 0x1cea16dca4d0da5))) (q (q (w 0x224a17cc74b0b8a 0x1cec1bd88cd1112 0x1d8c3b286610e96 0x259c3d0430f8fae) (w 0xc3c00d8a4d0dbe 0x1f5c04b887101ae 0x7d4034825704de 0x10b2034c229002a)) (q (w 0x1a44bd88570802 0x7ec3394069857a 0x1a410182c1103e 0x1d2c06b8438812f) (w 0x6c3b187650e76 0x25c3eb81f503f7 0xc22187c2bf0552 0xb6c33a86df12ce)))) (q (q (q (w 0xf437086d30ca6 0xaa404b8015061e 0x84404c42db857e 0xa5c16d81e70656) (w 0x1d9c244890a85b7 0x4a401484730c4e 0xa60fa86730d8a 0x7401481df01c1)) (q (w 0x7ec06e401d8406 0xa5c15f82db003a 0x1a40fa82e70552 0x117200ec0970fae) (w 0xfdc3b58029831a 0x136c302861d095a 0x6c1d78767108a 0x1944205840d0842))) (q (q (w 0x4a42b08791094e 0x914136826b0ce6 0x7d43eb801d04ae 0x7604b80690406) (w 0x13441378a09050d 0x760348097003a 0x1a6113814704b9 0x170435581910d29)) (q (w 0xb0405188290526 0x9444a4806900ce 0x9bc3f08a09104a 0x6a033c01d09a2) (w 0x1a542f480978a36 0x19c41482930d56 0x38600e894904a2 0x38415d8a1b04b9))))) (q (q (q (q (w 0x74127882500d2 0x1dbc21a833480d3 0x13e40e182f51216 0x129c09e809d0b7a) (w 0x1dcc09981390eee 0x3ec153409d8ece 0xf5c04e81230316 0x93c15482bf0d0e)) (q (w 0x1ddc412894904a2 0x2074207840d0932 0x1dcc28d801b0dae 0x27426e82e4813b) (w 0x1d6c28d801b0dae 0x19c00e80690ee6 0x2760f3821080d3 0x7fc1d885f70d0d))) (q (q (w 0x2743b78a55052a 0x1ddc42287cb0ece 0x146c00d83af094e 0x1dcc3ad86650932) (w 0x103c09b840b081a 0x9b412b80670812 0x386034826b04ca 0x6942a382e10541)) (q (w 0x48e13582650452 0x15843c880971089 0xa8204bc26b04ca 0x48c04b82bd0156) (w 0x19c034826501c2 0x6bc265401d803a 0xb8412e40698a0e 0x24e42e380e18f56)))) (q (q (q (w 0x1a416882d3059a 0xb3425c80e080d3 0x1942091c40d05a2 0x9b4042800f021e) (w 0x9740e981e703ca 0x119420681af0f56 0x7403481230bda 0x24e408340699012)) (q (w 0x17b40d78790820f 0x1a60348809020e 0x12c449c83270f21 0xf9c254833e820f) (w 0x1fb2087c2b10796 0x9b406382e70c86 0x64600e88710247 0x64450f810f051d))) (q (q (w 0x3b43c582b10fae 0x43e00e87110d1e 0x9b40c8c1e505d5 0x45c08c866d0c92) (w 0x1d5c083868f021e 0x29944e1410780d2 0x48c06d81e500e6 0xebc4af8934821f)) (q (w 0x38424883c88247 0x48c32889770552 0x24e425883270796 0x2143628a310056) (w 0x43c2588327050a 0x24d2070c6c91272 0x23a2091c43b06c6 0x6960158651075e))))))) (q (q (q (q (q (q (w 0x97404e81230edd 0xac1e581a504da 0x27625c8a310d8a 0x99a091c32d0875) (w 0x99406382e70442 0xac06488e8834b 0x19fc15887d28193 0x41c3eb89e710da)) (q (w 0x70e0d2826500d2 0x3240e183a511d1 0x41c070809d034a 0x7436480690fae) (w 0x279c06b40c98056 0x38404e82650192 0x1b2403487d7020e 0x58409040c9803a))) (q (q (w 0x2414255808b016a 0x26e446684d7056a 0x167425b87d306f6 0x16dc3cc85b30c3a) (w 0x195c01c83cb07da 0x69405687010cf2 0x4e425c89e713b6 0x38404e82650426)) (q (w 0x32438987d7020e 0xe600e86c900d2 0x32401c81a501c5 0x41c07087d7013a) (w 0xe600e86c900d2 0xbaa045c01d0901 0x195c467809d83b2 0x16dc3cc87010522)))) (q (q (q (w 0x1c4c1e5808b07da 0x1a408380e10fae 0x74364803903b2 0x24ec03981228117) (w 0x6a40da88b10396 0x4dc19382e914fa 0xac034810703b2 0x1a407080390116)) (q (w 0xe600e86c9020e 0x22e0ec815114b9 0x9b43aa8a530529 0xd1c011839704ae) (w 0x652011c75103b2 0xa543aa893b08ca 0x4dc12b826d14a6 0x22c3a8875903b2))) (q (q (w 0xac0458023013a 0x43a011c4b90e06 0x1f5c011408b864e 0x8e00e8069020e) (w 0x2b603487d70f85 0x2d60968363129d 0x29f2064c26f0139 0x1b0402d40e1895e)) (q (w 0x1f6404587d701ae 0x8c070826d015a 0x6dc01c801d00d2 0xe438140238192) (w 0x8c01581b7003a 0x21b407e40238192 0x6a40e581510f2a 0x74382802b03b2))))) (q (q (q (q (w 0x1d8406488670ec6 0x27413682570046 0x3f202dc1d905d2 0x21b412b83070852) (w 0x1c140158291013a 0x16c0c78763003a 0x8e0ec80230192 0x8c0db82850535)) (q (w 0x1a6015844e80b7 0x66c117881d00b6 0xaa416682cb0442 0x24e42b082650e0a) (w 0x9941738023003a 0x16e01189390ac2 0x22a2045c02b0e05 0x22c3a885110a5e))) (q (q (w 0x74083803910ce 0x79c0e9805b036e 0x8bc40a829b03ca 0xa1417582e70336) (w 0x8c0db813904ca 0x282449c825c8117 0x1b204ec4d104de 0x7404e80390972)) (q (w 0x22c02d8023036e 0x9742dc88e48047 0x9bc2688a09003a 0x16e0f482ea8073) (w 0x8c097826f12d6 0x7ac175408b8072 0xe601c826f0116 0xac045c0ed05f1)))) (q (q (q (w 0x6c382874b0d06 0x8c36487d701ae 0xb44167809d803a 0xae42b040ad8abe) (w 0x972064c7d70036 0x32448885c70572 0x2b404b801d0d92 0x172204bc0390046)) (q (w 0x6fc056c429027a 0xb740328a1d06b2 0x32639581d70c7a 0x158436082410139) (w 0x165c29780c9080a 0x15343e185111002 0x1c1439d87610056 0x1b2404b88670036))) (q (q (w 0xe601c801d0046 0x1d94395853d0d05 0x35c382874b0ebe 0x5fc0f88102812f) (w 0xee42d682a90b2a 0x10dc34883330a6e 0x1c4c3ac87850122 0x25c00d85170af6)) (q (w 0xe413289e701ae 0x6bc00e80230d92 0x6bc01c40978072 0x14c24d817e8193) (w 0x1a4c27483fb02ae 0x7cc13281350262 0x25c06489e7013a 0xe41328023003a)))))) (q (q (q (q (q (w 0x15d428d8704812f 0x28c2bd409d8906 0xe241ee40e18ae2 0x141c284891108f6) (w 0x5b416684c70082 0x38e01c826510ce 0x2dc1cd4103812e 0x43e1198024820f)) (q (w 0x1caa091c2331391 0x4428781578036 0x952091c1230d9a 0x28040a781d1053a) (w 0x272401586ff01f2 0x181c49a414f8246 0x53c2a08a490b7e 0xac37f89c90246))) (q (q (w 0x72404c829e829f 0x27243968147038e 0x95401586ff0246 0xac37f80f90412) (w 0x53c03b86a11392 0x49c1b540998246 0xc418818b130a 0x272409181b70132)) (q (w 0x26601586ff0e5a 0x20c4015885d0dfd 0x26406680cb0d42 0x3e609181b71392) (w 0xe7c1d484eb0e69 0x104c30b84f6824f 0x26e420b859f0852 0xdec11783d1024e)))) (q (q (q (w 0xfdc394893511b6 0xa7c39b87311162 0x92c12481870f4e 0x216439780f9028e) (w 0x196c41880fb0316 0x33406580c70d42 0x1bfc39380990162 0x48c0db89c90e5a)) (q (w 0x25ea04cc50f0056 0x1b12063c26f1396 0x1922066c7910a26 0xf207cc63d0a36) (w 0x264011810302ae 0x1f8404d825281f7 0x40e09a8a408137 0xb8a091c40d0355))) (q (q (w 0x2882093c1ed04f2 0xb7c3df41478312 0x55e3118098829f 0x31a0bfc02b0439) (w 0x258c04c406780ce 0x35609a80d4818f 0xcd20c3c25f0545 0x145c48a41898a2a)) (q (w 0x860f180208317 0x282c250841d08bd 0x72c23c89d7009a 0xa52026c1dd030a) (w 0x266c2e9418f8a32 0x65628981948337 0x1a0d2c51d0afd 0x702003c27904ea))))) (q (q (q (q (w 0x14220d5c4550bb2 0xac403441af931e 0x6c34187650e0a 0xe401180dd0962) (w 0x1a63eb8097003a 0x1a401c82cd035d 0x12c406483de80d3 0xba201cc0690072)) (q (w 0x7da034c1d91162 0x9a20d7c2c1103e 0x75c50841b58852 0x3a449541bf8c7a) (w 0x3a6064803904de 0x9bc07481310635 0x9bc50b80c90072 0x9bc50b40e98072))) (q (q (w 0x16c0df41318072 0x3401589830fe6 0x282410482050e0a 0x1d943b080fb09a2) (w 0x32407180dd0036 0x3601c826f027a 0x1aac00680cb04a1 0x3a4098814d02a6)) (q (w 0xe413780dd0036 0x3601180c901c6 0x1ec4159814106f9 0x59411781828047) (w 0x282414d890f038e 0xbac033800309a2 0x3401c826f12f6 0x19e033803880b7)))) (q (q (q (w 0xb7403281b50ab1 0xe413781d70c7a 0xac3b080fb027a 0x54406e801b0e0a) (w 0x38c064805b00ce 0x35c045874a8197 0x53403886830056 0x282400680090006)) (q (w 0x1c14065826f09a2 0x54406e80e30036 0xe403380c900b6 0x1832001c097003a) (w 0x14ec230400d874e 0x61402681dd0946 0x1f9c0e6401b88f2 0xe61898504803b))) (q (q (w 0xcda026c185003d 0x6419d8045069e 0xef41df8893011a 0x16742d4861d0732) (w 0x661d283cb06f6 0x20ea022c0030001 0x179202dc4e50fc6 0x7bc15640678296)) (q (w 0xc16988d680e3 0x23600180248117 0x139204bc22b0b9d 0x3261bd89b91092) (w 0x1ec40b183cd09fd 0x9dc03c40cb91d2 0x37600f801480f3 0x1952071c1c50325)))))))) (q (q (q (q (q (q (q (w 0xd2074c003070e 0xf2c238403582e6 0xd9408d87b081f7 0x146c28b80a88263) (w 0xf4c1d5895e829b 0x21cc44a836882a3 0xd8c4af8151141a 0x10c430885eb04b6)) (q (w 0x54e3d4860509ae 0x16cc1f4848f0329 0xabc33c41638f52 0x13ec10c8529064a) (w 0x19c43428371091e 0x5960b082570916 0x13ec24a82190b75 0x21cc10a858882e7))) (q (q (w 0x5940b9846708de 0x5842188a0d140e 0x19c434287b709ae 0x17ac1e984b70cf6) (w 0x17f43d486110c0a 0x19da0b0c5190c42 0x11bc0b2c00306d2 0xf8c50685e102e6)) (q (w 0x18143088161075a 0x19c434287a90bd6 0x58625b85190cf6 0x1a1433c82af02c9) (w 0x239c34741658ce2 0x8fc047838082e7 0xc10b86771126 0x18ac1ed819f0a52)))) (q (q (q (w 0x15942fe80950276 0x1a64219854d0c42 0x16643d4860509b2 0x2834503881b0b86) (w 0x5cc1d283ad07c6 0x292c1e983d502c2 0x146433d86710d0a 0x1a0c34784b709e2)) (q (w 0x21cc10b8588811f 0x146426c86990866 0xada04ac46f096e 0x25410c81650506) (w 0x11b42c385850aee 0x21340ca85fd08de 0x19ec33886850c42 0x181425b81890a32))) (q (q (w 0x14641d583ad0f52 0x25604786830d1e 0x2543d481631359 0x12dc28c8683011e) (w 0xdec2c1408f8d1e 0x33c0948a18812b 0x586139875c8277 0x44a0b1c0030185)) (q (w 0x1de03b80c50112 0xde2044c8330225 0x31608b83a7016e 0x21ec0f289950e21) (w 0x464080880f0c6a 0x26e416389250b3e 0x31432b81630a1e 0xf2c00186e306f6))))) (q (q (q (q (w 0xfd450941018056 0x187404481130966 0xfb429685b301ce 0x8ec0c886350232) (w 0x58c28781010162 0xdec06286570a56 0xac1e580030dc6 0xb9c46e87ec8113)) (q (w 0x14ac044839f0902 0x1b8c1bd80c50cae 0xf2c00184f10056 0x226001802501fe) (w 0xac04480250e15 0x22600180010006 0x8d44dc89af1125 0x16d2062c37b0472))) (q (q (w 0x154302860b0032 0x120425b80c509b6 0x41e5850f0e22 0xac00186e30d36) (w 0xe541938a308033 0x58c015801914de 0x23433c870b09e2 0x156044844d0056)) (q (w 0x1fe446a80bb0739 0x9fc2c983a10746 0x18d41b28089868a 0x1a6c02e807302ae) (w 0x264185802b0e0e 0x2240ab40c586f6 0x2261bd80990616 0x16cc1de899311a9)))) (q (q (q (w 0xf2c2c8883f108e 0x15c243899281ff 0x3fc1aa833111aa 0x15e1bd80990616) (w 0x149c02b83a30a05 0xd94044806300c2 0x15e1e580990a1e 0x15c31a81e50a65)) (q (w 0x6406288b3030a 0x10441e58163089a 0x1bf4383869b00aa 0x401586e30e12) (w 0x1604380050006 0x195c1bb80b71019 0x13ba00cc50f0056 0x8bc03b80e5006a))) (q (q (w 0xb9c36a8a6f045a 0x1c241cf8481132a 0x203405c8056806b 0xd9400c852b006a) (w 0x1a6c1e5850f00f6 0xac37186fd0e0e 0x26402a80010616 0x58c001800514ae)) (q (w 0x5243fe8a308033 0x76c03781cf0fd2 0x295c00c863503ca 0x58c001802b000a) (w 0x79c1fd801c800b 0x17ea00cc18d114e 0x1044002801900ea 0x160b184f100aa)))))) (q (q (q (q (q (w 0x1c1200cc9bd0cad 0x160158005011a 0xba40d484bd0211 0x26421482d50e1e) (w 0x232c0ec80050e1a 0x58c001827b04ee 0x14ac38283770796 0x274c47d401d8056)) (q (w 0xc142d9870b10ea 0xd8c40683e902f2 0xddc00e83070e1e 0x232c05b87050796) (w 0x14ac13b80010cae 0xc371850f04f6 0xac002870d0666 0x12bc3f6401d8132))) (q (q (w 0x740b184f1026a 0xc26988ca806b 0xaa4290863480ab 0xbac17381d303ca) (w 0xd402a8a6f0892 0x26400e87d10e1e 0xac002870d02c6 0x11241458704803b)) (q (w 0x17d43ec89e70cf2 0x28c431a8367111e 0x74c0ef81d903ca 0x14386816305d6) (w 0x1c3a002c0990056 0xac0b180050fa2 0x400c86e2800b 0xc295802b0e22)))) (q (q (q (w 0x94002c005003a 0x25bc1a440198006 0x25bc0b887aa803b 0x7410882eb0ffa) (w 0x13c428b8022803b 0x9d43d540238032 0x1561a680aa806b 0x41a02bc3630281)) (q (w 0xd7c10340618752 0x89421f839080c7 0x11a010c1e30042 0x3dc4ea404780c6) (w 0x126c08440638586 0x19b4051866a80df 0x145c337851b0a3a 0x77c08681ae80eb))) (q (q (w 0x1ee16082e903ce 0xc03d81810205 0x1bdc28e86ec80f7 0x1d603a8660810f) (w 0x207c00180ab0205 0x8c2044c1350582 0x154150408d84ee 0x2542062c2c1103e)) (q (w 0xb0440f80030156 0x31616080c50aae 0x3de3aa851d0e95 0x1d443aa818f0ead) (w 0x231c07383c50b8a 0x354115860710ce 0x9417388d704ae 0x1ec16080030002))))) (q (q (q (q (w 0x1bda07fc0c510e2 0x2062080c66b016e 0x9a081c661016e 0x207c16482f70896) (w 0x116446380d502d6 0x181c02782e907e6 0x235c0758a3d0456 0x3fc16082e70006)) (q (w 0xb9a013c0c500f6 0xb04044802707fa 0x68428e8a04804f 0x13e364809d0146) (w 0x2542044c51d0299 0x1d7a04ec2c10082 0x145c04840898112 0x5f40db804f0e0a))) (q (q (w 0x145c362404f8112 0x25a403c80918ac2 0x6ba062c96f0146 0xb9c1748a3d02d6) (w 0x25bc06287d70582 0x5b404e8866818b 0x5d4001804f018a 0x1d7428b877e809f)) (q (w 0xc1fc8522813b 0xaf415d8090818b 0x53c3c984ba81ab 0x1bb428b86fa81d7) (w 0x10a427440ff8006 0x103c2ea410781d6 0x87c0d7820c8213 0x7bc0f5800305ce)))) (q (q (q (w 0x16c42a9814e821b 0x27c409480cd0a46 0xc2878257043e 0x74c0fa804f036e) (w 0x43417381eb03de 0xfca086c16d019b 0x25444fd80098012 0x106001811f0082)) (q (w 0x219c020834d0419 0x43406681b70006 0xb04106404185d2 0x4361108003019b) (w 0x4a6382851b0e21 0x50638285170e25 0x88400180cd02d9 0x526155817e819b))) (q (q (w 0x1f5c18b84bd0121 0x27c0508148829b 0x7d4001820b0282 0x7bc405409f8552) (w 0x51404f80d50143 0x1f5c07f814d013a 0x88404480cd021a 0x2843eb40418082)) (q (w 0x53c4ab859a813f 0x15bc2b687f30fbe 0x2860a281fd051a 0x50415480ff009e) (w 0x532066c09f01aa 0x33404e843d0c2e 0xd343eb40cd8fae 0x157c048410d819a))))))) (q (q (q (q (q (q (w 0x43406687d7088a 0x27c1838090819b 0x1a0a04fc10d019a 0x15ca066c6910a2e) (w 0x28c173885704ea 0x2dc12f8094821b 0x442a807510e2 0xb342b941498006)) (q (w 0x28c0868857029b 0x536168814c821b 0x32404a89b10d1d 0x405b88710292) (w 0x256001885500ea 0x21520a4c1ef05d1 0x268443180030142 0x52416081290552))) (q (q (w 0x52604f80a3009e 0x15bc2ed819d0af1 0xb0409481fd051a 0xc05188550552) (w 0x7042ec845282af 0x58e287814507ee 0x524232815705d1 0x224070804f03de)) (q (w 0x58c4314149813e 0xc42a8089009e 0xd6a0abc09f0146 0x177409e859713ee) (w 0x143c19984550356 0x38402783f90af2 0x55c04f80a30112 0xba40f880f882af)))) (q (q (q (w 0xec2b9406580ca 0x1194051814d03d6 0x534070806502ae 0xee04f80a30292) (w 0xec051814d05d1 0x1d3201dc09f0292 0x14743824065930e 0x1474341409f8e1e)) (q (w 0x14742b040e18d1a 0x7a40f68085810a 0x3e4024808481f3 0x95c25a810681f3) (w 0xbbc246815f0bae 0x100c45b845708a6 0x53c1fb80eb0aa2 0x14743bd40eb89a2))) (q (q (w 0x15a421041078eba 0xec4d9811e8293 0x27c07581070292 0xfe40e9804f0006) (w 0x6dc02080650076 0xc043808905d2 0xc04340418076 0x17c09040658076)) (q (w 0x75412c80130166 0x166c12181c1095a 0x13a409e84b50376 0x13c28784410842) (w 0x4e13d815b03fa 0x114c0ea825902f5 0xfdc075815f08ae 0x1c8c3238013020e))))) (q (q (q (q (w 0xec02786bb0eda 0x17e0ad808909a2 0x18f40758013020d 0x6dc02f851d03ae) (w 0x4e044803b009e 0x41c07581d313bd 0x17e044803b009e 0x17c220814913bd)) (q (w 0x1f7c2fe801300ea 0x15bc2b687f30bb6 0x27c04281fd051a 0x13c0db800307f2) (w 0xb4415484f10076 0x19402082c1059a 0xb4401d80f88027 0x219c0098041059a))) (q (q (w 0x4e01d816d0076 0xee07682b100b5 0x277a020c135099d 0x21f4181404f83de) (w 0x21202dc0a30992 0x11ec304405f84ee 0x13a428385090652 0x19613b82cd098e)) (q (w 0x2263ac85170e95 0x20d2059c2770ddd 0x1d2a075c759086e 0x33407585170bbe) (w 0xb940a082a9059e 0x16c04881eb141e 0x28c07f84e1088a 0xc000840f096a)))) (q (q (q (w 0x3ae0f5897280b7 0x28c11789690121 0x9ec13b809081f3 0x7bc05980908243) (w 0x3ac09082e50167 0x3e4051801300b6 0x16e009805b01d6 0x137c07580b30445)) (q (w 0x28c009805b09c6 0x28c09086ee80b7 0x102059c0a30122 0x23d2020c2fd0146) (w 0x11dc02080b3088a 0x13a2020c01300b6 0x16e05180410242 0x354046838d076d))) (q (q (w 0x90c0fa81fd0282 0x143c4dc85a70aca 0x1a4c04e8145036e 0x110c07f80410242) (w 0xe7c05184450122 0x4051808900b6 0xbf41db408d8006 0x2460db805b0886)) (q (w 0xecc00080b700e9 0x3fc001808d0122 0x13ac02d840b0146 0x10602080a30242) (w 0x4c17281a91441 0xed41fd804103d6 0x4c020847903d6 0x5741c580cc80b7)))))) (q (q (q (q (q (w 0x2241bd89190eca 0x1f942b185a503fa 0x51c0a0859b0aba 0x51413e807507f6) (w 0x11e40f583b5013a 0x28c020801301fe 0xc000805b04ae 0x16e13d805e8083)) (q (w 0x2714276816f0109 0x118202fc05b02da 0xef419782e9034e 0xdec2c685ff0b5e) (w 0x12d428583c501ee 0x21c168820108fa 0x27c00180010026 0x226020816d004e))) (q (q (w 0x4740bb815b04c5 0x21405b84070436 0x20dc14488350142 0xb9c07682a9059a) (w 0x13440a2891101c2 0x22402d81fd0002 0x21c0b68027013e 0x522046c0030082)) (q (w 0x2dc0b7855b07ea 0xe7c0328075010a 0x41c2b5805f002a 0x21c0db81fd011a) (w 0x27c00180010026 0x104044816d004e 0x3dc044805b05d6 0x25409440418082)))) (q (q (q (w 0xf142bc810d004e 0x20c0a684750a16 0x1043eb801310ce 0x39c1e0857880bf) (w 0x14c2a88827108e 0x7ac0f7814f0212 0x11c30d83c503a6 0x21540db881f0a16)) (q (w 0x17c43184750006 0x1f3419788a502ea 0x4c02087d710ce 0x11c160804a808f) (w 0x1f5c4338013036e 0x4e02f83fb0082 0xf443381e705d1 0xf2020c50f0026))) (q (q (w 0x11e28780131012 0x28c023805b05cd 0x28c02d40418082 0x11e175804105a2) (w 0x11c2b980f110cd 0x143c009803d05d6 0x10416082cd05a2 0x79c0ef8084808f)) (q (w 0x143c009803d008e 0x10602082cd05a2 0x79c0b640478fae 0x1042878013007a) (w 0x106020816c8097 0x25a42d084bd003d 0x11c00182eb05d2 0xf4020804b0422))))) (q (q (q (q (w 0x168200fc50f0026 0x11c17582e90352 0xf40f38211003e 0x4e020850f0026) (w 0x1b540348049019d 0x14389401f8bce 0x1060158a2f000b 0x25c41da847907f1)) (q (w 0x12e0d48054808f 0x125a029c0130f85 0x24107405b8026 0xf5c4af400992a2) (w 0x1bdc33b86fb0dda 0x4c1f6405f8dce 0x1d600984da80cb 0xfa2042c0130929))) (q (q (w 0x4c27e40878026 0x23600988e88113 0x1ea2048c013123d 0x4c2a640958026) (w 0x27e0098620813b 0x1442050c0131225 0x4c47640b38026 0x35600986b4819b)) (q (w 0x10a070c013079d 0x4c52c40438026 0x3de00987b081d7 0x287207cc0130f69) (w 0x4c05740ff8026 0x41e0098154815f 0x3f206cc01301b1 0x4c1a140fd8026)))) (q (q (q (w 0x43600985c48213 0x4fa08ec013078d 0x4c0a141218026 0x49600981248253) (w 0xbe203fc01300fd 0x4c2a741358026 0x32e00980ca827f 0x4c20a0c01302a5)) (q (w 0x38438240138026 0x28440788470fca 0x3863b2874b0032 0x2ba00ec1e70039) (w 0xd8c02d413186ca 0xf400c86d08287 0x1438141478dc2 0x69437f40058056))) (q (q (w 0x27420a6c70f0e0a 0x3b4086414f9012 0x55608b818a82a7 0x1bda0abca350ced) (w 0x9c371415b834a 0x55c0aec6eb02a6 0x1bb400080110cee 0x26540f8805e82af)) (q (w 0x62c32a81190c66 0x19dc1cf86ed02aa 0x17e00881570df6 0xb9c15480c110f5) (w 0x25412b86110cee 0x1bec02f86f911ce 0x17e1cf801102ae 0x3064dc87f9013d))))))))) (q (q (q (q (q (q (q (q (w 0x55614c89e905d1 0x1ae0a581e100d5 0x19dc0abc1170dd9 0xebc4af86e682bf) (w 0x27fc37b8a6f0df2 0x19dc16982e906c2 0x4408d81170c66 0x58e32a86ed078a)) (q (w 0xbac17382cd13fd 0x5720b2c24113ea 0x57600083c50022 0x279413c814f0029) (w 0x57433b81631222 0x5940af8654829f 0x27fc115850882bb 0x53c169891105d2))) (q (q (w 0x1fc44fa415d82ba 0x2444376811b0caa 0x53e0ae8633029e 0x19dc0afc1190dd9) (w 0x53e0ae8633029e 0x1cc3fe80690015 0x2e00a89e103ca 0x2a034c5b3010d)) (q (w 0x55c32a40738de2 0x18ca039c67700e6 0x1ce33b807302be 0x2794193854913a1) (w 0x2ca0abc01500e6 0x44473415d8b2a 0x95c37c88710df6 0x18cc4ff815505d6)))) (q (q (q (w 0x55c32a86ed0236 0x239a0aac14f00e6 0x9dc37c86ed075e 0x4416582e704ae) (w 0x1954039814f0df6 0x4fa0aac15502ae 0x1f94050415786f6 0xac03d870a82bf)) (q (w 0x1c01780e480f7 0x197c4978656800f 0x80445180e2805f 0xcbc1fa811f08c6) (w 0x12d41de802f0226 0x16bc2fe80e70162 0x27c0868091027e 0xba432f837b00a6))) (q (q (w 0x195c0fe8003120e 0xe4a071c2570163 0x274238880100fa 0xf4115861b0cd2) (w 0x79c328866d0c52 0x38c42b80a303e2 0x53c48381d302d6 0xb4c48882e90cae)) (q (w 0x199433082c90006 0x3040fe870280fb 0x1f1431d40e38122 0x16943ec88191372) (w 0x270c1f7870481cb 0x44e001802b0186 0x38c1ec83a70e09 0x44c04e85651362))))) (q (q (q (q (w 0xb4c013814f016e 0xf140d9807d0006 0x199408d864080fb 0x34c064411f8eb6) (w 0x32607680b70a02 0x18d2069c0b701c5 0x53c0d980270192 0x242071c1150006)) (q (w 0xb34173809184ae 0x58e001814f01db 0x68c1ec81ed124d 0x7f42d381630aca) (w 0x2dc33c89b90056 0x1a040d9802706fa 0x904001814f022e 0x244175416380fa))) (q (q (w 0x3b42b0409183da 0x1c1401581fd0122 0x53c0d98027016e 0x2460b182410006) (w 0x197c001890702a5 0x19340d980270cae 0x24603e83c50122 0x18f433081150d05)) (q (w 0x1f404880ed81b6 0x3c08c835680fb 0x19e408c8634801f 0x1bb40aa831c8123) (w 0x57c14641158df6 0x7f408881d102ea 0x38607086828223 0x1541cf822f0335)))) (q (q (q (w 0x2542d98087003e 0x53e0128040803f 0x266c0e280d7003e 0xe7c0018015132a) (w 0x35c057808701b6 0x7e12380950b66 0x7a025c04b0a8d 0x7e00180e10082)) (q (w 0x38400f800b0211 0x35c349819b073e 0x29bc166822f0082 0x12c02a827700f2) (w 0x40c376401f8006 0x404f80cb0ff2 0x21f40f580468083 0x102023c3950276))) (q (q (w 0x8a025c00310e2 0x253c314865f06ca 0x402083a70566 0x17f42c583208047) (w 0x2dc073809f113e 0x1bb4330813506f6 0xe5400f80230e96 0xc000804b136e)) (q (w 0x234200fc0ed01ae 0x352011c39500f2 0x8c3b18041896e 0x334382875f007e) (w 0x1d94330837b0192 0x1d6c3a5872b0d06 0x1cc00f80d70002 0xd74034404b8006)))))) (q (q (q (q (q (w 0x21dc0d18071012a 0xd040f882eb0ffa 0x35c001887112be 0x10a40a140698632) (w 0x74c0f886170682 0x1c613b87fd05ce 0xdf41bb81530cbd 0x12f41a0895f074e)) (q (w 0x1c40d189cd007e 0x12c18c8069072a 0x7c06b80030002 0x2bc05a808c8097) (w 0x12f4468894080d3 0x1ff44db8395087a 0x1c4438808c80e3 0x35c034836103e2))) (q (q (w 0x8a025c04b003e 0xec3824023807e 0x1d7c02087630046 0x1d94330837b019a) (w 0x1d2c376872b0d06 0x400f804b0eb6 0x33200fc0d70006 0x144036890b06f6)) (q (w 0x15240dc8625126a 0x1cdc01d86fe8047 0xdec066867d0dce 0x18ec08c8130807f) (w 0x12e394874b0d02 0x1a2c37a803b0e19 0x12c1bd803f0f0a 0x8c1fc80370016)))) (q (q (q (w 0x53c06b801f002a 0xd201bc0030002 0x543e881e70036 0x24402b401b8d8e) (w 0x1c4c33c86ff0e1e 0x4fc1cf88f0806b 0x1a440fe895f011e 0x54c33b867d0d1a)) (q (w 0x15a01dc00306f6 0x1d64340863b0232 0xd401d87550e52 0x1b1c005801b01c2) (w 0x542a48023006e 0x53c00080d7003e 0x230c485401b8006 0x1442b0806d0d8a))) (q (q (w 0x27941938549126a 0x7e001814f002a 0x242c0208a6f0f05 0xf2c06686f50cd2) (w 0x18ea01bc00306f6 0x197c4e183a70026 0xc00080370066 0xee05b80c0806f)) (q (w 0x1ca44a7865b0dce 0xde0018001006e 0x2dc53788710181 0x1d2c37686610ac2) (w 0xea01fc0030002 0x1bec3ac866f0566 0xc000803f006e 0xe5418b8066806f))))) (q (q (q (q (w 0x7c0a783f9006e 0x6c19380030002 0x1e2c0c38712806f 0x53201dc6fb0cde) (w 0x1bb201fc70507de 0x1060aa86e702b6 0x198432d83110cbd 0x10411e824d0202)) (q (w 0x1094182803b007e 0x21c4175825702e2 0x1ac010814b03be 0x7c0a7839510d6) (w 0xdc00180010036 0x19bc07d866c8043 0x1d5201dc6610cbe 0x158c2d280e51372))) (q (q (w 0x10401d80b707b2 0x21c412b8247007e 0x279c03181e503ce 0x8402887fd14de) (w 0x7c0a78327006e 0x8600180010036 0x1d643ab825f11cd 0x4fa01bc0b70182)) (q (w 0x30425b88e7046e 0x197c337866d06f6 0xdc08a403b8caa 0xde00088710076) (w 0x1bac376800d0df5 0x4c07a400d82aa 0x1ca43a5803300da 0x4e00180010182)))) (q (q (q (w 0x16c1ce80ad037d 0xdec36082dd03ae 0x1d2c39585610ec2 0x4c1cf83a7008e) (w 0x1fe42b5800d016e 0x29bc04e8801013e 0x51c00f8037072a 0x53c000801b0042)) (q (w 0x24c334400d8006 0xb3c066832f05d2 0x19441bd83cb11de 0x198432d865f0cde) (w 0xdc1ca8a6f001a 0x40a7801b003e 0xf14058400d8006 0x9ec32880e90fe2))) (q (q (w 0x2444537825704fa 0x9c001800105a6 0x1a433040138146 0x1fc400a83c500fa) (w 0x116c0a9401b9012 0x861ab806d1462 0x52400a83f5005d 0x124220805f03be)) (q (w 0x82017c0031156 0x171c00d802f0cb2 0x3401380a30026 0xc000809f0bfa) (w 0x195c1e681528027 0x6e32686610cbe 0x7e42a488090041 0x6e2e3801b002a))))))) (q (q (q (q (q (q (w 0x15540f380cf0bc9 0x207c0458015064e 0x1f4032402f85a6 0x25c3308871078a) (w 0xba40b5802f13ca 0x4c00d82d31222 0xc00080950b66 0x32a009c00d004e)) (q (w 0x25fc020810301b6 0x8448681ef02de 0xbac48882d10b8e 0x27c3fc802705ce) (w 0x102017c0030002 0x2dc1ec403381a6 0xfe201bc6ed0e0a 0x28c14081670106))) (q (q (w 0x95c01b83a70066 0x3440068027005e 0x404f87df0026 0x1f4046402f8006) (w 0x25c01b8871078a 0xb34173825704ee 0x34404f87df005e 0x9c00180010026)) (q (w 0xf140834013801a 0xb3404b81e50226 0x1c1400180c30ffa 0x38c06c402f8056) (w 0x3c40358679061a 0x20240178a310116 0x16742d980d10186 0x28bc1bd80111232)))) (q (q (q (w 0xac38280030002 0x4600680270026 0x4413b827b1461 0x30c404802b004e) (w 0x4600680030026 0xb9c17582cd0af9 0x4432b402f9012 0xac061802f0a56)) (q (w 0xc00680270026 0x2e405d88d4801b 0x4e2fe809e8023 0x1d3a017c5f100a5) (w 0xb4c1ee40198032 0xce206840f0a0e 0x1fda00cc0190d89 0xce17f83010066))) (q (q (w 0x17dc17480510011 0x4e40d182bf127e 0x2600181370266 0x1a1c00a8023017d) (w 0xcc36283cb037a 0xde09c81370266 0x2341cf83af0a69 0x16cc01b86650012)) (q (w 0xcc36283cb012a 0x2609c81370266 0x2542d9834b0e59 0x27b42618086806f) (w 0x190408f800f06da 0x1b141e580370012 0x4e409b81330066 0x21a2004c0950b66))))) (q (q (q (q (w 0x243a7400f84fa 0xcc00c40098ede 0x2409c81370266 0x3e00789b68013) (w 0x1ab41ff814111cd 0x232c36286f10e3a 0x1dcc0998139026e 0x24019800f0922)) (q (w 0x663b7872d0006 0x96c26a87ef0f3d 0x544378871d0d5a 0x4e409b88cb0d8a) (w 0x17ac30285e10266 0xcc248870901d6 0x1cb41b180030012 0x1dcc00c83ad0ede))) (q (q (w 0x4f42104019801e 0x641a9859b0ece 0x3ac04e86050aca 0x232c00787730922) (w 0x4e43b780090e12 0x102c09b81330812 0x2601980030de2 0x127c10881f106e5)) (q (w 0x103420582ff05f6 0x3e2004c75b0012 0xc9c3d5400f828a 0x243d540198012) (w 0xde00482c48067 0x2aa016c0090059 0x242f3403b8012 0x1060048054807f)))) (q (q (q (w 0x1a005c0090015 0x2401040078012 0xba4160801c8013 0x12141ad401d83ce) (w 0x14c092859702ea 0x8617982ef05da 0x79c2a489e50031 0xbc417988ac8033)) (q (w 0x79c25240138026 0x1bf40c6802900de 0x341fd82330026 0x1c540ae83548027) (w 0x4c1ae82ef05da 0x106c2e680b28027 0xbb400986cb028a 0x4e006871f05e6))) (q (q (w 0xb7c37e802d0d95 0x74009c0130056 0x1bf40158020803b 0x4c39081e7003a) (w 0x11940f384a0803b 0x176c20a84510852 0x26404f80b30b96 0xbcc17782ed003a)) (q (w 0x3438f80130e42 0x1b2c16f800e803b 0x1c7c0098721003a 0x1bf2007c2ed001a) (w 0x4e029802b021e 0xbb438a878f0e35 0x165c007872305de 0xc372400f8026)))))) (q (q (q (q (q (w 0x4bc026400f801e 0xbac07888ca8027 0xc0f388570ffa 0x30c0018025000a) (w 0x77c465401d8006 0xb9c17582cd0043 0x18d2014c95d0006 0x2640e981e501fe)) (q (w 0xb600e802b0e1e 0x11941aa858f0109 0x264231845d065e 0x1061668040808f) (w 0x1c4403081f90cad 0x1b8c2f5859d0082 0x79431a8367008e 0x403d830b03a6))) (q (q (w 0x1c3c00683fb0132 0x9c040801d0056 0x11fc38840418006 0xb4042842b08ca) (w 0x79431a83670082 0xac387809903a6 0x3403d82cd003a 0xba400180270102)) (q (w 0x2dc063402d859a 0x277c32b842f04be 0x34465807b03be 0x204000871105b2) (w 0x9c371801d0e1e 0x10601680030056 0x20400980491195 0x82009c003004e)))) (q (q (q (w 0x341fd8013148e 0x9c040802d0082 0x76401040138006 0x232a010c0030102) (w 0xc04080491012 0xa02016c0270042 0xc097895d0a56 0x31c0cb807a8083)) (q (w 0x195c217825f016e 0x1c4402088cb13be 0x2040008021005a 0x9c371801d0e1e) (w 0x4e00980030056 0x44c09040218ffa 0x18d41b38013059a 0x4371802103ca))) (q (q (w 0x1c3c04c80030102 0x4e00e802b004e 0xc040852b0051 0x9400280270026) (w 0x5843a040058006 0x7600280528027 0x252010c0050139 0x1407b4025800a)) (q (w 0x18640b4809a8053 0x14050402b84e2 0x106002808c805b 0x23ba023c0050219) (w 0x143064049800a 0x136002895e8097 0x10a029c005013d 0x1401e4043800a))))) (q (q (q (q (w 0x15600280ae807b 0x3f2007c00f140d 0x140d24057800a 0x17e002812880b7) (w 0x22030c00500fd 0x1401a4009800a 0xbe002802e806b 0x442031c0050181)) (q (w 0x140114065800a 0x6e002801a8047 0x312002c00502ad 0x200408e40678146) (w 0xac16b40218042 0x3e007812a8057 0x7643f380210079 0xba401d81d303d6))) (q (q (w 0x278448540218006 0x242a01dc2cf0596 0xec093805913ca 0xc40038602807b) (w 0xe7c0268730800f 0x41408583c5000e 0x242c0f880a70f02 0xec093803105c6)) (q (w 0x27344854007807a 0xec093800704ea 0x1c05280f2800f 0x1d4a003c03b007a) (w 0xc37a80b700c6 0x1c33483750366 0xdb44a28086800f 0xb3c485804f0f02)))) (q (q (q (w 0x743ec82e70596 0x191408d86691222 0x24cc0444031800e 0xb9c19182a902de) (w 0xe941f28783132a 0x24443c28031073e 0x203c08d86690366 0xb60038645005a)) (q (w 0x1432007c4c1001d 0x3c3c288090362 0x10c42198087078a 0xe1425a878106da) (w 0x1d402b8199059e 0x9d43c1890b074a 0xb412b827d04f2 0x9433487d90c0a))) (q (q (w 0x1c322811b003a 0x1e0d987690d6e 0x45c322800b0cd1 0x1e003868b0232) (w 0x13c0fc88571215 0x1041b68781128a 0x2c32280070052 0x14fc117890a801f)) (q (w 0xb9c0d682e709d6 0xe943c1827d132a 0x3e007839f0e86 0x97c01488ff00ad) (w 0x1bd4003804b0152 0x1d4c00786690006 0xdb43c081e70f02 0x1a2c16989c30c8a)))))))) (q (q (q (q (q (w 0x1040148785079a 0xdd43a980070096 0x19c3c04025801e 0x2dc02f805b0ef2) (w 0x1bd4003874306ea 0x1cc400786690006 0x12c3c24025804a 0x1e0c1d780070116)) (q (w 0x1e0078669004a 0x9624580b50cc1 0xf1403e80550cc1 0x198415987f1004a) (w 0x9442b812c804b 0x12012c6610566 0x1632f865d03fa 0x1984002802706ed))) (q (q (w 0xe7c438802b0caa 0x12d426380250ca2 0x1633082b310e2 0xc2c20c80170179) (w 0x3432d801311aa 0xe84327866301de 0x197402386610746 0x141c09182a4802f)) (q (w 0x5c1bb80370c0e 0x16942d785cb077a 0x11c00e805301ce 0x238c27586610566) (w 0x21c400284e70852 0x197432f837b073e 0x174401c8650802f 0xf1400b402591c6)))) (q (q (q (w 0x19841598005004a 0x2f2002c39f10e2 0x3432d80130022 0xe8c1d0864f0cc6) (w 0xc32a865d0cc2 0x1984024801d0b4a 0x197c32e837b000a 0x141d38044800b)) (q (w 0xc2c00680128023 0xdec017873b0e56 0xc37680b70e96 0x16008873b000a) (w 0x1b9c37580430de5 0x10c00686668023 0x197c32d865d000a 0x2dc3fc82608027))) (q (q (w 0x14006801100a6 0x1600980030002 0x6a41cb827d0925 0xc06e80330246) (w 0x46002801503ce 0x91c07080d700a9 0x2c3e881f90027 0x1400a89e504ea)) (q (w 0x79c4ef8010802f 0x3400b8005002a 0x2c00d80128023 0xc000800501a2) (w 0x18400740118022 0x16c42b0806d00a2 0x2c2a48247126a 0x3400883270032))))) (q (q (q (w 0x540018001002e 0x19406f400f800a 0x384154822d006a 0x9d40fc87d105ce) (w 0x1dc0ac800b02aa 0x3c2a48003001a 0x82007c005002a 0x243f681d90a4a)) (q (w 0x3c01f805d0036 0x4068807702b2 0xfec00a85490006 0x1a004c005001a) (w 0x24d42b0824700c2 0x6403685b100a2 0x2c00489e5064e 0x15240018001001a))) (q (w 0x35a003c005002a 0xc0008023003e 0x1c0138005002a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h111 h119 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2067728 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1256,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z378,Z1444,Z2794,(R Z3951 u109 109)⟩,⟨Z674,(R u98 Z1742 98),Z3220,(R Z4054 u107 107)⟩,⟨Z1051,Z2086,Z3635,Z4158⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1319 82),(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),(R Z3994 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z3318,Z4093⟩,⟨(R u18 Z1089 18),Z2224,Z3719,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1366 u59 59),Z2682,Z3911⟩,⟨(R u79 Z539 79),(R u96 Z1530 96),Z2978,Z4014⟩,⟨Z926,(R u98 Z1932 98),Z3428,(R Z4118 u107 107)⟩,⟨(R Z1155 u55 55),(R (R Z2300 u47 47) u61 61),Z3765,(R Z1155 u55 55)⟩⟩,⟨⟨Z304,Z1414,(R (R Z2750 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R Z614 u80 80),(R u96 Z1643 96),Z3112,Z4033⟩,⟨(R u18 Z985 18),Z2016,Z3577,(R Z4137 u112 112)⟩,⟨Z1214,(R (R Z2379 u109 109) u112 112),Z3813,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R u1 Z415 1),Z1455,Z2805,Z3955⟩,⟨(R Z721 u80 80),Z1752,(R (R Z3226 u125 125) u128 128),Z4058⟩,⟨Z1058,(R u98 Z2154 98),Z3642,Z4164⟩⟩,⟨⟨Z139,(R u82 Z1328 82),Z2647,Z3895⟩,⟨Z498,Z1500,(R u57 Z2922 57),(R Z3998 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z3328,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u82 Z1107 82),Z2233,Z3733,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1375,Z2697,Z3916⟩,⟨Z546,Z1536,Z3007,Z4018⟩,⟨Z949,(R u98 Z1943 98),Z3489,(R Z4123 u107 107)⟩,⟨Z1167,Z2331,Z3786,Z1167⟩⟩,⟨⟨Z319,Z1424,Z2756,Z3935⟩,⟨Z624,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z3119 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨(R u82 Z1000 82),Z2025,Z3585,Z4143⟩,⟨(R u96 Z1222 96),(R Z2456 u47 47),Z3823,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z88,(R Z1286 u121 121),Z2594,Z3873⟩,⟨(R u1 Z423 1),(R Z1471 u61 61),(R Z2880 u55 55),Z3960⟩,⟨(R u111 (R u79 Z768 79) 111),Z1768,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4063⟩,⟨Z1069,(R u98 Z2161 98),Z3682,Z1069⟩⟩,⟨⟨Z175,Z1337,Z2664,Z3900⟩,⟨Z512,Z1510,(R (R u57 Z2937 57) u61 61),Z4004⟩,⟨(R u82 Z907 82),Z1854,Z3337,(R Z4109 u103 103)⟩,⟨(R u82 Z1115 82),Z2265,Z3756,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z565,(R u96 Z1541 96),Z3071,(R Z4024 u109 109)⟩,⟨Z961,Z1962,Z3538,(R Z4127 u109 109)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z3794,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z331 79),Z1429,Z2778,Z3941⟩,⟨Z638,(R u34 (R u1 Z1668 1) 34),Z3177,Z4043⟩,⟨(R u82 Z1011 82),(R (R Z2058 u103 103) u112 112),Z3595,Z4149⟩,⟨(R u96 Z1228 96),(R Z2460 u47 47),Z3829,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1299 18),(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨(R u65 Z437 65),Z1479,Z2897,Z3984⟩,⟨Z792,(R u34 Z1802 34),(R u63 Z3269 63),(R Z4083 u109 109)⟩,⟨Z1076,(R (R Z2193 u47 47) u59 59),Z3697,Z1076⟩⟩,⟨⟨Z194,Z1347,Z2671,(R Z3907 u107 107)⟩,⟨Z528,(R Z1526 u32 32),(R u57 Z2968 57),Z4008⟩,⟨(R u82 Z914 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3399,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1130,Z2281,Z3761,Z1130⟩⟩,⟨⟨Z287,Z1397,Z2733,Z3926⟩,⟨Z594,Z1551,(R Z3093 u59 59),Z4028⟩,⟨Z967,(R (R Z1983 u47 47) u55 55),Z3543,(R Z4132 u109 109)⟩,⟨(R u96 Z1210 96),Z2374,Z3803,(R u96 Z1210 96)⟩⟩,⟨⟨(R Z349 u103 103),(R u96 Z1437 96),Z2783,Z3945⟩,⟨(R u79 Z656 79),(R u98 Z1736 98),(R Z3198 u61 61),Z4048⟩,⟨Z1027,(R u57 Z2074 57),Z3613,Z4153⟩,⟨(R u57 Z1239 57),Z2511,Z3833,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R Z400 u80 80),Z1447,Z2799,(R Z3952 u112 112)⟩,⟨Z694,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3221,(R Z4055 u109 109)⟩,⟨Z1052,Z2117,Z3637,Z4160⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1322 82),(R Z2643 u119 119),Z3884⟩,⟨(R Z483 u2 2),(R (R Z1496 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z3323,Z4095⟩,⟨(R u18 Z1094 18),Z2228,Z3721,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1367 u59 59),Z2690,Z3912⟩,⟨Z541,Z1532,Z2991,Z4015⟩,⟨Z934,(R u98 Z1936 98),Z3439,(R Z4119 u107 107)⟩,⟨Z1156,(R (R Z2302 u47 47) u61 61),Z3773,Z1156⟩⟩,⟨⟨Z307,(R Z1420 u32 32),(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨(R Z616 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z3113,Z4034⟩,⟨(R u18 Z986 18),Z2019,Z3578,(R Z4139 u112 112)⟩,⟨Z1215,Z2446,Z3814,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1282,(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨(R u1 Z417 1),Z1464,Z2859,Z3956⟩,⟨(R Z723 u80 80),Z1763,(R (R Z3227 u125 125) u128 128),Z4059⟩,⟨Z1063,(R u98 Z2157 98),Z3651,Z4167⟩⟩,⟨⟨Z146,(R u82 Z1329 82),Z2652,Z3896⟩,⟨(R Z507 u66 66),Z1507,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4000 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),Z3331,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u82 Z1109 82),Z2235,Z3735,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2699,Z3917⟩,⟨(R u79 Z550 79),(R u96 Z1538 96),(R Z3013 u121 121),Z4020⟩,⟨Z950,(R u98 Z1948 98),Z3493,(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2332,Z3787,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z322 u15 15),(R u96 Z1425 96),Z2762,Z3936⟩,⟨Z626,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z3120 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨(R u82 Z1007 82),Z2028,Z3591,Z4144⟩,⟨(R u96 Z1223 96),(R Z2457 u47 47),Z3826,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,Z2598,Z3874⟩,⟨(R u1 Z424 1),(R Z1472 u61 61),(R Z2881 u55 55),Z3981⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1770,(R u63 Z3265 63),Z4064⟩,⟨Z1070,(R u98 Z2163 98),Z3683,Z1070⟩⟩,⟨⟨Z185,Z1341,Z2665,Z3901⟩,⟨Z515,Z1519,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4005⟩,⟨(R u82 Z909 82),Z1866,Z3339,(R Z4110 u103 103)⟩,⟨(R u82 Z1119 82),Z2269,Z3758,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z584,(R u96 Z1542 96),Z3086,(R Z4025 u112 112)⟩,⟨Z963,Z1971,Z3539,(R Z4128 u109 109)⟩,⟨Z1182,Z2341,Z3799,Z1182⟩⟩,⟨⟨(R u79 Z334 79),Z1430,Z2779,Z3942⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1669 1) 34),Z3188,Z4044⟩,⟨(R u82 Z1012 82),(R (R Z2059 u103 103) u112 112),Z3596,Z4150⟩,⟨Z1231,Z2461,Z3830,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1303 18),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R u65 Z440 65),Z1481,Z2898,Z3985⟩,⟨Z795,(R u34 Z1803 34),(R u63 Z3270 63),(R Z4085 u112 112)⟩,⟨(R u18 Z1081 18),(R (R Z2195 u47 47) u59 59),Z3704,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z201 1),Z1353,Z2673,(R Z3908 u109 109)⟩,⟨Z532,(R u96 Z1527 96),(R u57 Z2969 57),Z4009⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),Z3417,(R (R Z4115 u107 107) u112 112)⟩,⟨(R Z1151 u55 55),Z2294,Z3762,(R Z1151 u55 55)⟩⟩,⟨⟨(R Z296 u66 66),Z1398,(R (R Z2747 u119 119) u125 125),(R Z3928 u103 103)⟩,⟨Z599,(R u63 Z1566 63),(R Z3094 u59 59),Z4029⟩,⟨Z970,(R (R Z1984 u47 47) u55 55),Z3553,(R Z4134 u112 112)⟩,⟨Z1211,Z2375,Z3806,Z1211⟩⟩,⟨⟨Z353,(R u96 Z1438 96),Z2787,Z3947⟩,⟨(R u79 Z658 79),(R u98 Z1737 98),(R Z3199 u61 61),Z4049⟩,⟨Z1037,(R u57 Z2076 57),Z3620,Z4154⟩,⟨Z1247,(R (R Z2538 u97 97) u121 121),Z3835,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1264,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R Z403 u80 80),Z1448,Z2802,Z3953⟩,⟨(R Z718 u80 80),Z1746,(R (R Z3224 u125 125) u128 128),(R Z4056 u112 112)⟩,⟨Z1053,(R u34 Z2125 34),Z3639,Z4161⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨Z486,(R (R Z1497 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),Z3325,Z4099⟩,⟨(R u18 Z1095 18),Z2229,Z3722,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1369,Z2691,Z3913⟩,⟨(R u79 Z543 79),Z1533,Z3003,Z4016⟩,⟨Z935,(R u98 Z1937 98),Z3458,(R Z4120 u107 107)⟩,⟨Z1158,Z2329,Z3774,Z1158⟩⟩,⟨⟨Z310,(R u96 Z1421 96),Z2753,Z3933⟩,⟨(R Z617 u80 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3117,Z4036⟩,⟨(R u82 Z997 82),Z2020,Z3579,(R Z4140 u112 112)⟩,⟨(R u96 Z1216 96),Z2448,Z3816,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1283 u121 121),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u1 Z420 1),(R Z1469 u61 61),Z2870,Z3957⟩,⟨(R u111 (R u79 Z763 79) 111),Z1764,(R Z3229 u128 128),Z4060⟩,⟨Z1064,(R u98 Z2158 98),Z3670,Z1064⟩⟩,⟨⟨Z158,(R u82 Z1331 82),Z2654,Z3898⟩,⟨(R Z509 u66 66),Z1508,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4002⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),Z3333,(R Z4107 u103 103)⟩,⟨(R u82 Z1113 82),Z2240,Z3738,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1388 u95 95),Z2700,Z3918⟩,⟨(R u79 Z555 79),(R u96 Z1539 96),(R Z3015 u121 121),(R Z4022 u103 103)⟩,⟨Z952,(R u98 Z1950 98),Z3495,(R Z4125 u109 109)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2333,Z3789,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R u96 Z1426 96),Z2767,Z3938⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R (R Z3122 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨(R u82 Z1008 82),Z2031,Z3593,Z4145⟩,⟨(R u96 Z1225 96),(R Z2458 u47 47),Z3827,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u1 Z426 1),(R Z1473 u61 61),(R Z2883 u55 55),Z3982⟩,⟨Z788,(R (R (R Z1794 u97 97) u103 103) u107 107),(R u63 Z3266 63),(R Z4079 u103 103)⟩,⟨Z1072,Z2172,Z3684,Z1072⟩⟩,⟨⟨(R Z190 u66 66),Z1342,Z2666,Z3902⟩,⟨Z521,Z1520,Z2965,Z4006⟩,⟨(R u82 Z910 82),Z1867,Z3341,(R Z4112 u103 103)⟩,⟨(R u82 Z1120 82),(R (R Z2270 u107 107) u112 112),Z3759,(R u82 Z1120 82)⟩⟩,⟨⟨Z249,(R (R Z1393 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z588,Z1545,Z3091,Z4026⟩,⟨Z964,(R (R Z1979 u47 47) u55 55),Z3540,(R Z4129 u109 109)⟩,⟨Z1185,Z2343,Z3800,Z1185⟩⟩,⟨⟨(R u79 Z340 79),(R u96 Z1432 96),Z2781,Z3943⟩,⟨(R u79 Z646 79),(R u34 (R Z1729 u2 2) 34),Z3195,Z4045⟩,⟨Z1023,Z2065,Z3602,Z4151⟩,⟨Z1235,Z2488,Z3831,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1306 18),Z2624,Z3881⟩,⟨(R u65 Z443 65),Z1490,Z2901,Z3986⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R u63 Z3272 63),Z4088⟩,⟨(R u18 Z1083 18),(R (R Z2196 u47 47) u59 59),Z3716,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1363 u59 59),Z2678,(R Z3909 u112 112)⟩,⟨(R Z533 u15 15),(R u96 Z1528 96),(R u57 Z2972 57),Z4010⟩,⟨Z917,(R u34 Z1911 34),Z3422,(R Z4116 u107 107)⟩,⟨(R Z1153 u55 55),(R (R Z2297 u47 47) u61 61),Z3763,(R Z1153 u55 55)⟩⟩,⟨⟨Z300,Z1403,(R (R Z2748 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨Z607,(R u63 Z1568 63),(R Z3096 u59 59),Z4030⟩,⟨(R u18 Z981 18),Z2011,Z3574,(R Z4135 u112 112)⟩,⟨Z1212,(R (R Z2377 u109 109) u112 112),Z3808,Z1212⟩⟩,⟨⟨Z362,(R u96 Z1439 96),Z2788,(R Z3949 u103 103)⟩,⟨(R Z669 u109 109),(R u98 Z1739 98),(R Z3200 u61 61),Z4051⟩,⟨Z1038,Z2077,Z3632,Z4156⟩,⟨(R u57 Z1248 57),(R (R Z2539 u97 97) u121 121),Z3837,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1267,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z406,Z1453,Z2804,Z3954⟩,⟨(R Z720 u80 80),Z1751,(R (R Z3225 u125 125) u128 128),Z4057⟩,⟨Z1057,(R u34 Z2128 34),Z3641,Z4163⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨Z497,(R (R Z1499 u95 95) u125 125),(R u57 Z2920 57),(R Z3997 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z3327,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u82 Z1103 82),Z2230,Z3724,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1370,Z2696,Z3914⟩,⟨(R u79 Z544 79),Z1535,Z3004,Z4017⟩,⟨Z948,(R u98 Z1942 98),Z3488,(R Z4122 u107 107)⟩,⟨Z1161,Z2330,Z3784,Z1161⟩⟩,⟨⟨Z316,Z1423,Z2755,Z3934⟩,⟨Z618,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z3118 u123 123) u128 128),(R Z4038 u103 103)⟩,⟨(R u82 Z998 82),Z2021,Z3582,Z4142⟩,⟨(R u96 Z1217 96),Z2452,Z3817,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1285 u121 121),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u1 Z421 1),(R Z1470 u61 61),Z2871,Z3959⟩,⟨(R u111 (R u79 Z765 79) 111),Z1765,(R u63 Z3236 63),Z4061⟩,⟨Z1065,(R u98 Z2160 98),Z3680,Z1065⟩⟩,⟨⟨Z172,(R u82 Z1332 82),Z2656,Z3899⟩,⟨(R Z510 u66 66),Z1509,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4003⟩,⟨(R u82 Z906 82),Z1852,Z3335,(R Z4108 u103 103)⟩,⟨(R u82 Z1114 82),Z2242,Z3739,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),Z2706,Z3920⟩,⟨(R Z562 u107 107),(R u96 Z1540 96),(R Z3016 u121 121),(R Z4023 u107 107)⟩,⟨Z960,Z1959,Z3496,(R Z4126 u109 109)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2336,Z3791,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R u96 Z1427 96),Z2768,Z3939⟩,⟨Z637,(R u34 (R u1 Z1666 1) 34),(R Z3123 u128 128),Z4042⟩,⟨(R u82 Z1009 82),Z2053,Z3594,Z4146⟩,⟨(R u96 Z1226 96),(R Z2459 u47 47),Z3828,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1293 18),(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨(R u65 Z434 65),Z1478,(R Z2884 u55 55),Z3983⟩,⟨Z790,(R u34 Z1801 34),(R u63 Z3267 63),(R Z4081 u107 107)⟩,⟨Z1074,(R (R Z2191 u47 47) u59 59),Z3686,Z1074⟩⟩,⟨⟨(R Z193 u66 66),Z1344,Z2670,(R Z3906 u103 103)⟩,⟨Z522,(R Z1521 u32 32),(R u57 Z2966 57),Z4007⟩,⟨(R u82 Z912 82),Z1875,Z3390,(R Z4113 u103 103)⟩,⟨Z1129,(R (R Z2271 u107 107) u112 112),Z3760,Z1129⟩⟩,⟨⟨Z261,Z1394,(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z590,Z1546,(R Z3092 u59 59),Z4027⟩,⟨Z966,(R (R Z1982 u47 47) u55 55),Z3542,(R Z4131 u109 109)⟩,⟨Z1192,Z2345,Z3801,Z1192⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1433 96),Z2782,Z3944⟩,⟨(R u79 Z647 79),(R u98 Z1735 98),Z3197,Z4046⟩,⟨Z1025,(R u57 Z2070 57),Z3604,Z4152⟩,⟨Z1236,(R u57 Z2499 57),Z3832,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1316 82),(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),(R (R Z2906 u119 119) u128 128),Z3991⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z3317,Z4091⟩,⟨(R u18 Z1087 18),Z2223,Z3718,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1364 u59 59),Z2680,Z3910⟩,⟨(R Z534 u15 15),(R u96 Z1529 96),Z2977,Z4013⟩,⟨Z922,(R u34 Z1922 34),Z3427,(R Z4117 u107 107)⟩,⟨(R Z1154 u55 55),(R (R Z2299 u47 47) u61 61),Z3764,(R Z1154 u55 55)⟩⟩,⟨⟨Z303,Z1404,(R Z2749 u119 119),(R Z3930 u109 109)⟩,⟨(R Z612 u80 80),(R u63 Z1571 63),Z3111,Z4032⟩,⟨(R u18 Z983 18),Z2013,Z3575,(R Z4136 u112 112)⟩,⟨(R u96 Z1213 96),(R (R Z2378 u109 109) u112 112),Z3810,(R u96 Z1213 96)⟩⟩,⟨⟨Z377,Z1440,Z2793,(R Z3950 u107 107)⟩,⟨Z671,(R u98 Z1740 98),(R Z3201 u61 61),(R Z4053 u103 103)⟩,⟨Z1039,(R u57 Z2083 57),Z3633,Z4157⟩,⟨(R u57 Z1251 57),Z2541,Z3840,(R u57 Z1251 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
