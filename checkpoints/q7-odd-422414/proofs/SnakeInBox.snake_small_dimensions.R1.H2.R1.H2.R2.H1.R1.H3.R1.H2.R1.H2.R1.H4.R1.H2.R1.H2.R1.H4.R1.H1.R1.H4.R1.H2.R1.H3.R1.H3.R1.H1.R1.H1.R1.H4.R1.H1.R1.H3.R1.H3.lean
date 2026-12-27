import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 136349643374616) (lf 548875) (lf 548875)) (lf 7046897705) (lf 981897982156300426) (lf 134706483716275)) (node (node (lf 113809185431691) (lf 14631157850) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849681) (lf 102157552558725185994768402) (lf 3293443)) (node (node (lf 87421443301523) (lf 138553095848026) (lf 87421443301523) (lf 87421443301523)) (lf 8120639543) (lf 16980336845) (lf 3547567)) (node (lf 10551960966121102950414) (lf 11806492700915523780640) (lf 132506789159081) (lf 3391859))) (node (node (node (lf 4765048839) (lf 133051376877596) (lf 4765048839) (lf 4765048839)) (lf 10994736873683535806474) (lf 44535523139655) (lf 112434676557187076642734132)) (node (node (lf 88520417992841) (lf 131953610063926) (lf 88520417992841) (lf 88520417992841)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3391773)) (node (node (lf 101715631349911) (lf 133057014022256) (lf 101715631349911) (lf 101715631349911)) (lf 1531963) (lf 6375989279) (lf 3211601)) (node (lf 2214830105) (lf 47834057990151) (lf 129758144315562) (lf 3375485))) (node (node (node (lf 1138699) (lf 133051511095326) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 62127843434569) (lf 13872528070710125199448)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 12617996332616565440534) (lf 3211559)) (node (lf 50029859659795) (lf 4094124085) (lf 1892455) (lf 3490139)) (node (lf 1400995) (lf 1646665) (lf 132507057873069) (lf 9663963152))) (node (node (node (lf 9887797121270329483274) (lf 15436374118) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524510351) (lf 16174948557) (lf 16980549869)) (node (node (lf 954862087519248530) (lf 136353267253326) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828630) (lf 50033349713947) (lf 3522871)) (node (lf 8043618172539944263826) (lf 1135011022429847708) (lf 66528037642343) (lf 3228009)) (node (lf 10846928731713944436742) (lf 58829979639883) (lf 132507057856721) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 7315497035) (lf 1099011914909499570)) (node (node (lf 113810124955787) (lf 16107552880) (lf 113810124955787) (lf 113810124955787)) (lf 1080961229026328744) (lf 133605092925651) (lf 3449251)) (node (node (lf 118207768879239) (lf 16241279077) (lf 118207768879239) (lf 118207768879239)) (lf 8120639541) (lf 1745053) (lf 3293509)) (node (lf 88521357582479) (lf 811075) (lf 1117024664621220008) (lf 3539315))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (lf 129204227498123) (lf 12322848423588720623630) (lf 139104664576213)) (node (node (lf 7674566190327676371080) (lf 12482797626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133602810945683) (lf 1745107) (lf 3408159)) (node (node (lf 828746454143238280) (lf 138554706460786) (lf 828746454143238280) (lf 828746454143238280)) (lf 32439015923739) (lf 63229100089443) (lf 3342675)) (node (lf 10805829785) (lf 127007486189767) (lf 68727060930667) (lf 3473789))) (node (node (node (lf 5033287691) (lf 1425571) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 12396716465226540220488) (lf 136905641238713)) (node (node (lf 14161207443) (lf 15704342595) (lf 14161207443) (lf 14161207443)) (lf 12148170901) (lf 14430126230) (lf 3162411)) (node (lf 50031738707987) (lf 33539064504349) (lf 1612345848116297766) (lf 3162467)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 112710479126669) (lf 16107462768) (lf 112710479126669) (lf 112710479126669)) (lf 11745452175) (lf 14027399313) (lf 8658067577)) (node (node (lf 17044108140551) (lf 126458199326806) (lf 17044108140551) (lf 17044108140551)) (lf 101717107957927) (lf 1558295504352788506) (lf 3440955)) (node (lf 10478020867438799962124) (lf 1499311) (lf 66527500754985) (lf 3391851)) (node (lf 127004935774343) (lf 99739700883462732043010058) (lf 132506990739632) (lf 11678187544)))) (node (node (node (node (lf 89070240874630) (lf 10469531676) (lf 89070240874630) (lf 89070240874630)) (lf 12416524425) (lf 1679563) (lf 66528306159701)) (node (node (lf 113811198828687) (lf 102266795671606) (lf 113811198828687) (lf 113811198828687)) (lf 32439284441139) (lf 133605361377491) (lf 3383707)) (node (node (lf 118208171532423) (lf 131956831289446) (lf 118208171532423) (lf 118208171532423)) (lf 136901614297269) (lf 16980287645) (lf 3244363)) (node (lf 1318945) (lf 1745097) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 114912858300559) (lf 139104933028021)) (node (node (lf 7674638256168252833928) (lf 12483076154) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 1745045) (lf 3522847)) (node (lf 17044376608779) (lf 1414163272302936090) (lf 133606435250403) (lf 3473751)) (node (lf 10805813393) (lf 127007083520135) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 132505178595533) (lf 16712007864)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443187381) (lf 66526426882133) (lf 3162419)) (node (lf 120407060603027) (lf 4094074909) (lf 128108608643239) (lf 3342691)) (node (lf 1417385) (lf 13490512009) (lf 1974385) (lf 119856431841296))) (node (node (node (lf 17043571204107) (lf 16644333688) (lf 17043571204107) (lf 17043571204107)) (lf 3288702993) (lf 1728595) (lf 1056889)) (node (node (lf 30238650327059) (lf 136353804124246) (lf 30238650327059) (lf 30238650327059)) (lf 12282388647) (lf 14698504347) (lf 3277117)) (node (lf 18144022454295) (lf 4094107697) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 8486285992611741450374) (lf 113813212455051) (lf 1990771) (lf 113259898847256)))) (node (node (node (node (lf 2617368583) (lf 10469810204) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 15906513101) (lf 68727597867093)) (node (node (lf 1187857) (lf 119858981978166) (lf 1187857) (lf 1187857)) (lf 63225878470707) (lf 981902380739747986) (lf 3227925)) (node (node (lf 7896026205551422750854) (lf 131957099724906) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614182553) (lf 6376087631) (lf 3408207)) (node (lf 18144022437905) (lf 47834058006599) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 10604027934) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 114363102445710) (lf 1135041812513849524)) (node (node (lf 5570224147) (lf 133053390143546) (lf 5570224147) (lf 5570224147)) (lf 4094074931) (lf 47834326425623) (lf 3260709)) (node (lf 50029725442067) (lf 12550824091) (lf 827491) (lf 3359067)) (node (lf 352291) (lf 127008023044231) (lf 110016824868412175078228012) (lf 3539327))) (node (node (node (lf 11476885643) (lf 14362632278) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 114912858284177) (lf 1711438235534524524)) (node (node (lf 86321931657363) (lf 126457662455886) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796967) (lf 66526426865689) (lf 3408183)) (node (lf 120409073868947) (lf 8389107741) (lf 1044962122311188646) (lf 3457383)) (node (lf 1368103) (lf 1044949476249747592) (lf 13577380161132188991568) (lf 131951059927056))) (node (node (node (lf 43432789794827) (lf 12483674170) (lf 43432789794827) (lf 43432789794827)) (lf 7583703057) (lf 63228026216531) (lf 3195139)) (node (node (lf 47830836371463) (lf 128657491050586) (lf 47830836371463) (lf 47830836371463)) (lf 1515577) (lf 2072795) (lf 3440961)) (node (lf 17044242358287) (lf 1441222253529727024) (lf 136904835915977) (lf 3457393)) (node (lf 3825541159) (lf 120410416439435) (lf 1666395641519816754) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 89464347826477860678582280) (lf 1053962173263995018) (lf 134156727894226)) (node (node (lf 113809185431687) (lf 1425509) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 102158438002440724053245970) (lf 3326211)) (node (node (lf 100615582834835) (lf 15435874405) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 14698520733) (lf 3178821)) (node (lf 10551960965571011592206) (lf 581699) (lf 136904835670185) (lf 3424627))) (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (lf 96218878664843) (lf 44535523106831) (lf 139104933028083)) (node (node (lf 97317584773263) (lf 133053121708086) (lf 97317584773263) (lf 97317584773263)) (lf 92487031319405306755432466) (lf 7852466261) (lf 3490077)) (node (node (lf 101715631349897) (lf 136355548954736) (lf 101715631349897) (lf 101715631349897)) (lf 33539064487979) (lf 1712289) (lf 3244369)) (node (lf 2214830097) (lf 56630151012359) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 1006739467) (lf 136350046027806) (lf 1006739467) (lf 1006739467)) (lf 3288702989) (lf 62127843434513) (lf 13872528070710125199416)) (node (node (lf 14161191059) (lf 14630469699) (lf 14161191059) (lf 14161191059)) (lf 7852236853) (lf 118211661586583) (lf 3227943)) (node (lf 32437673615371) (lf 4094124077) (lf 57731273482311) (lf 3539291)) (node (lf 1466531) (lf 5973286983) (lf 139104127639757) (lf 10939924496))) (node (node (node (lf 86321394720907) (lf 15704342563) (lf 86321394720907) (lf 86321394720907)) (lf 11879702695) (lf 14027432081) (lf 139104597409980)) (node (node (lf 1237015) (lf 138552290541646) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 1558297154224275530) (lf 3211577)) (node (lf 8043618172539944263818) (lf 1532087) (lf 62129454243913) (lf 3309929)) (node (lf 10847144904496058220550) (lf 50033081278475) (lf 132507057856689) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 11678220316) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 7315529805) (lf 133605831098546)) (node (node (lf 113811198697611) (lf 16241770610) (lf 113811198697611) (lf 113811198697611)) (lf 1080961229026328720) (lf 118211795902611) (lf 3482023)) (node (node (lf 118209782161559) (lf 16643981413) (lf 118209782161559) (lf 118209782161559)) (lf 8120639529) (lf 2072781) (lf 3342661)) (node (lf 10805829783) (lf 630857) (lf 1925227) (lf 3178869))) (node (node (node (lf 11208351879) (lf 11678236702) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 12322848423588720590862) (lf 139104664576181)) (node (node (lf 7674638247921714299016) (lf 113262180548666) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213631667) (lf 16443416787) (lf 3440927)) (node (node (lf 828750302635278472) (lf 138555109113976) (lf 828750302635278472) (lf 828750302635278472)) (lf 11584825526706189451290) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 10805829777) (lf 113812943986823) (lf 62129722712141) (lf 3539325))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 12396576851988690042896) (lf 16712106216)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 118211594469526) (lf 3244331)) (node (lf 50031738707979) (lf 68723570860085) (lf 1612345848116068390) (lf 3228003)) (node (lf 1384611) (lf 7047028745) (lf 1080994218401956012) (lf 9664225296))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745419407) (lf 132505178546321) (lf 8658067569)) (node (node (lf 30238650343447) (lf 128657222615126) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 12765570287405265141786) (lf 3473723)) (node (lf 10805813403) (lf 1499295) (lf 66528037642313) (lf 3457387)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 132506990543024) (lf 100065759117336)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 15906480331) (lf 66528306159669)) (node (node (lf 6420178585566483398790) (lf 12214362166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225610018867) (lf 120410953375891) (lf 3244301)) (node (node (lf 118209782210711) (lf 133056342933606) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 16980222109) (lf 3293515)) (node (lf 18144022470681) (lf 1745101) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 13356032135) (lf 113260301500446) (lf 13356032135) (lf 13356032135)) (lf 8633859947400709554314) (lf 114363102478534) (lf 136905641074869)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 8929061901273685835922) (lf 1761367) (lf 3178789)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 128658297348258) (lf 3490135)) (node (lf 10805780625) (lf 127008023109831) (lf 68727060930637) (lf 3441023))) (node (node (node (lf 10403045515) (lf 13825064995) (lf 10403045515) (lf 10403045515)) (lf 11879686285) (lf 114912858316945) (lf 136905574121656)) (node (node (lf 1220629) (lf 117661569302606) (lf 1220629) (lf 1220629)) (lf 16443154581) (lf 48934106603545) (lf 3277107)) (node (lf 120407060603019) (lf 8389107765) (lf 128108608413863) (lf 3359079)) (node (lf 1482921) (lf 15638077641) (lf 62129722695761) (lf 9664503824))) (node (node (node (lf 17043571204103) (lf 16912449571) (lf 17043571204103) (lf 17043571204103)) (lf 7583703085) (lf 50033618231379) (lf 1056881)) (node (node (lf 47830836371475) (lf 138552827412566) (lf 47830836371475) (lf 47830836371475)) (lf 12282388631) (lf 120410617757850) (lf 3350935)) (node (lf 18144022454287) (lf 4094107681) (lf 136905372803303) (lf 3285391)) (node (lf 8486322021408760414342) (lf 129207314784459) (lf 64329148555347) (lf 117657945423896)))) (node (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 58827831877675) (lf 1941709) (lf 68727597867061)) (node (node (lf 26939175854093) (lf 12214640694) (lf 26939175854093) (lf 26939175854093)) (lf 63225610002451) (lf 1089990970819895442) (lf 3211543)) (node (node (lf 1253401) (lf 133056611369066) (lf 1253401) (lf 1253401)) (lf 833265998702641304) (lf 6376087583) (lf 3440975)) (node (lf 2214846489) (lf 56630151028807) (lf 129207851638955) (lf 3539321))) (node (node (node (lf 756688309946753158) (lf 126454441230366) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094009387) (lf 113813011087502) (lf 1135043461982617780)) (node (node (lf 3422773267) (lf 136351925076026) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 12617996333166656897094) (lf 3309861)) (node (lf 32437539397643) (lf 12550758555) (lf 860261) (lf 3391835)) (node (lf 417827) (lf 963883583378350214) (lf 110016824881924623227781164) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 16174948559) (lf 14020102025498824900668)) (node (node (lf 99516339658901) (lf 128656685744206) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 66526426767385) (lf 3424567)) (node (lf 120409073868939) (lf 95509714816837451367415836) (lf 127558852591782) (lf 3506535)) (node (lf 30239321546759) (lf 1663051) (lf 13577380161132188991536) (lf 133050571571216))) (node (node (node (lf 43432789794823) (lf 1425475) (lf 43432789794823) (lf 43432789794823)) (lf 11216124826914660876304) (lf 50033618214931) (lf 3227907)) (node (node (lf 47832447049751) (lf 131956025983066) (lf 47832447049751) (lf 47832447049751)) (lf 3825655861) (lf 1794205) (lf 3473729)) (node (lf 52228882915351) (lf 1441222253529727008) (lf 136904835915945) (lf 3482023)) (node (lf 7046766631) (lf 129206509461643) (lf 1666395641519685682) (lf 128653061865496))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 11879653543) (lf 1679437) (lf 134156727894194)) (node (node (lf 96217938927759) (lf 15436464230) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 102158438020455122562727954) (lf 3350935)) (node (node (lf 118207768879251) (lf 15704342629) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 16980336797) (lf 3195205)) (node (lf 88521357615247) (lf 614467) (lf 1080992019110232232) (lf 3473779))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 43435743043599) (lf 136905641320661)) (node (node (lf 97317584773257) (lf 136351656640566) (lf 97317584773257) (lf 97317584773257)) (lf 133602945179827) (lf 5973385237) (lf 3522845)) (node (node (lf 720660063086346376) (lf 138554572243056) (lf 720660063086346376) (lf 720660063086346376)) (lf 33539064487963) (lf 1704096) (lf 3162451)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 129207784521898) (lf 3416479))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 62127843418129) (lf 13872528070710125068344)) (node (node (lf 10403111059) (lf 827459) (lf 10403111059) (lf 10403111059)) (lf 12416622771) (lf 14430126278) (lf 3309863)) (node (lf 50029859659787) (lf 4094124061) (lf 57731273482279) (lf 3318163)) (node (lf 1859747) (lf 7047028807) (lf 139104127639725) (lf 11678122000))) (node (node (node (lf 95117487743115) (lf 15704809578) (lf 95117487743115) (lf 95117487743115)) (lf 11879702671) (lf 132505178579089) (lf 1056863)) (node (node (lf 17044108140563) (lf 119861129461846) (lf 17044108140563) (lf 17044108140563)) (lf 1396146124410372118) (lf 1558297154224275482) (lf 3359035)) (node (lf 1286173) (lf 1532079) (lf 62129454243881) (lf 3342697)) (node (lf 127005338443943) (lf 58829174300683) (lf 132506789224625) (lf 10200834072)))) (node (node (node (node (lf 1335435) (lf 100066027552796) (lf 1335435) (lf 1335435)) (lf 11879653513) (lf 7315496973) (lf 2007157)) (node (node (lf 113810124955783) (lf 16644423800) (lf 113810124955783) (lf 113810124955783)) (lf 1080961229026295952) (lf 133605361361107) (lf 3514795)) (node (node (lf 118208171532435) (lf 16912449637) (lf 118208171532435) (lf 118208171532435)) (lf 8120639513) (lf 1679517) (lf 3162439)) (node (lf 10805829775) (lf 11953940565911115726914) (lf 59930564976683) (lf 3277173))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 129204361715851) (lf 12322848423038629232654) (lf 134706483601589)) (node (node (lf 7674638256168252850316) (lf 117660227125306) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945163411) (lf 14295916693) (lf 3473695)) (node (lf 1269787) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 88521223381137) (lf 127008023060679) (lf 62129722712109) (lf 3359103))) (node (node (node (lf 5033385995) (lf 12215148598) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 12396716465226405969936) (lf 136905574121656)) (node (node (lf 14161240211) (lf 16241279043) (lf 14161240211) (lf 14161240211)) (lf 12685090997) (lf 14430027926) (lf 3309867)) (node (lf 85232590957988797898440714) (lf 68723570860077) (lf 1612345298024710182) (lf 3260771)) (node (lf 1417379) (lf 14027399367) (lf 1135037413930401964) (lf 113259361976336))) (node (node (node (lf 918828892453732493) (lf 16241680498) (lf 918828892453732493) (lf 918828892453732493)) (lf 792729753094504590) (lf 16174948497) (lf 1056893)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 12416639143) (lf 14698569931) (lf 3506491)) (node (lf 12684894365) (lf 1433759) (lf 66528037642281) (lf 3244397)) (node (lf 127005338427527) (lf 120410416455883) (lf 132506722107568) (lf 102264782405656)))) (node (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (lf 15637749897) (lf 13758980237) (lf 68727329415253)) (node (node (lf 7600842271574581174410) (lf 113261912113206) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 63225878454323) (lf 133605092909203) (lf 3244303)) (node (node (lf 118209782145159) (lf 136354877866086) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297241) (lf 1135026967093543068) (lf 3342667)) (node (lf 18144022470673) (lf 14228750536) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 117658348077086) (lf 22541666230281) (lf 22541666230281)) (lf 8633913990596238000266) (lf 936862535504150670) (lf 1135043461982863572)) (node (node (lf 1812127763) (lf 128655343566906) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 48934106587207) (lf 3195173)) (node (lf 50029859676187) (lf 12685107379) (lf 133056343859362) (lf 3539287)) (node (lf 725166411895472272) (lf 118211393151111) (lf 68727060930605) (lf 3473791))) (node (node (node (lf 11476787339) (lf 13825761358) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 14027448521) (lf 2072701)) (node (node (lf 15944596496403) (lf 119860592590926) (lf 15944596496403) (lf 15944596496403)) (lf 9002857885867424759956) (lf 66526426882121) (lf 3309875)) (node (lf 120407194820755) (lf 4094009373) (lf 127558852821190) (lf 3408231)) (node (lf 1482925) (lf 14027399305) (lf 62129722695729) (lf 126453501706256))) (node (node (node (lf 43431850270727) (lf 16912769148) (lf 43431850270727) (lf 43431850270727)) (lf 3288670225) (lf 63227757764691) (lf 3162371)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 12282290327) (lf 1794261) (lf 3375425)) (node (lf 18144022421519) (lf 3825606689) (lf 132506789404873) (lf 3375473)) (node (lf 1384489) (lf 129206375243915) (lf 64329148424243) (lf 119856968712216)))) (node (node (node (node (lf 2617434119) (lf 128653330300956) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 15906480269) (lf 112434528969722038816768052)) (node (node (lf 44532435656719) (lf 126456051843126) (lf 44532435656719) (lf 44532435656719)) (lf 63225878437907) (lf 1744981) (lf 3244315)) (node (node (lf 31337759301653) (lf 136355146301546) (lf 31337759301653) (lf 31337759301653)) (lf 1116994424628740248) (lf 6376054863) (lf 3457359)) (node (lf 2214846481) (lf 56630687899719) (lf 129758144512202) (lf 3187075))) (node (node (node (lf 900812294115631238) (lf 128653464518686) (lf 900812294115631238) (lf 900812294115631238)) (lf 3020251149) (lf 1712209) (lf 2039929)) (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 4094107701) (lf 12617996333166656897046) (lf 3326245)) (node (lf 50031738724379) (lf 846779546229620890) (lf 893029) (lf 3440987)) (node (lf 811043) (lf 1035941177416278150) (lf 139104396091627) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 14027448465) (lf 1711438235534524476)) (node (node (lf 117108525703317) (lf 131955220676686) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 12691900403601361141784) (lf 3473719)) (node (lf 6862900449933387776138) (lf 139100906021037) (lf 127008761233574) (lf 3539303)) (node (lf 56628540153895) (lf 50033081294923) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 9961593089371192508422) (lf 13825851470) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030849709) (lf 63227757748243) (lf 3260675)) (node (node (lf 47832446984199) (lf 133055537627226) (lf 47832446984199) (lf 47832446984199)) (lf 3825655849) (lf 16980336853) (lf 3506497)) (node (lf 10551960966121102983190) (lf 1441222253529661472) (lf 136905372803273) (lf 3539313)) (node (lf 3825606697) (lf 129207314768011) (lf 1666395090623021106) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 12416524455) (lf 5436448843) (lf 134156727763122)) (node (node (lf 113811198713999) (lf 15704899690) (lf 113811198713999) (lf 113811198713999)) (lf 797232803100295312) (lf 120410953392339) (lf 3416479)) (node (node (lf 118208171548823) (lf 16107044965) (lf 118208171548823) (lf 118208171548823)) (lf 3825639449) (lf 2072789) (lf 3227973)) (node (lf 10805829787) (lf 680003) (lf 1117020816129196200) (lf 3506547))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 12322848423588720623686) (lf 136905641320629)) (node (node (lf 6493974569610265067656) (lf 138550679928886) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213615283) (lf 7852433429) (lf 3359007)) (node (node (lf 828750302635278484) (lf 136355683172466) (lf 828750302635278484) (lf 828750302635278484)) (lf 33539064422427) (lf 1859683) (lf 3277139)) (node (lf 10805829789) (lf 118211393167559) (lf 1941613) (lf 3441021))) (node (node (node (lf 2885804043) (lf 1425443) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 62127843385361) (lf 13872528070709319761976)) (node (node (lf 12013723795) (lf 15435874371) (lf 12013723795) (lf 12013723795)) (lf 12685058227) (lf 118211594469526) (lf 3424553)) (node (lf 50031738740763) (lf 8389107771) (lf 1612345848116297798) (lf 3514795)) (node (lf 368681) (lf 5973352521) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 16107044899) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 16174948553) (lf 25636634718)) (node (node (lf 47830433718291) (lf 14362124374) (lf 47830433718291) (lf 47830433718291)) (lf 12416639155) (lf 1558297154224209946) (lf 3391803)) (node (lf 10478020867438799962132) (lf 1532063) (lf 66527500755017) (lf 3359083)) (node (lf 127005875314855) (lf 58829979607051) (lf 132506990739664) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 14027432139) (lf 68727597867123)) (node (node (lf 113811198697607) (lf 16912859260) (lf 113811198697607) (lf 113811198697607)) (lf 1466419) (lf 133604958691475) (lf 3547567)) (node (node (lf 118209782145171) (lf 128658296356966) (lf 118209782145171) (lf 118209782145171)) (lf 94300641405253634983526424) (lf 2072733) (lf 3211591)) (node (lf 720663361889681550) (lf 1679561) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 11208417415) (lf 102265185058846) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 114912858300615) (lf 139104933028053)) (node (node (lf 7674638256168252850312) (lf 119859250413626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213598867) (lf 2007253) (lf 3490079)) (node (lf 17044376608787) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 10805813401) (lf 118210990497927) (lf 68726792478797) (lf 3383707))) (node (node (node (lf 5033517067) (lf 12482723875) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 14027448525) (lf 16712106168)) (node (node (lf 14161436819) (lf 16643981379) (lf 14161436819) (lf 14161436819)) (lf 12416622741) (lf 118211594469526) (lf 3211569)) (node (lf 120407194837147) (lf 68723570860061) (lf 128108608643271) (lf 3309923)) (node (lf 1482915) (lf 15638012103) (lf 1135039063399170220) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 8855378520966094717072) (lf 8658034801)) (node (node (lf 47832447000599) (lf 133055269191766) (lf 47832447000599) (lf 47832447000599)) (lf 12416639127) (lf 14698569883) (lf 3522875)) (node (lf 1302559) (lf 102266796621982) (lf 108807456308923179341512744) (lf 3309933)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 1085497268139327664) (lf 10201096216)))) (node (node (node (node (lf 1543626759) (lf 119857237147676) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 1712333) (lf 68727329415221)) (node (node (lf 7600842271574581174406) (lf 117659958689846) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 32439284424723) (lf 133605361344659) (lf 3375377)) (node (node (lf 6715326495144419672198) (lf 138553901154406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614280857) (lf 6376087639) (lf 3359055)) (node (lf 2214846493) (lf 1630279) (lf 130307900334283) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 119857371365406) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 114363102478478) (lf 1117027414004367540)) (node (node (lf 3422740499) (lf 131953878499386) (lf 3422740499) (lf 3422740499)) (lf 3825639475) (lf 48934106587159) (lf 3227941)) (node (lf 32437539397651) (lf 12550824107) (lf 133056612294818) (lf 3178841)) (node (lf 319523) (lf 127007486173319) (lf 110016382146554406048989228) (lf 3506559))) (node (node (node (lf 13624270987) (lf 14362001443) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 132505178595529) (lf 68727329366077)) (node (node (lf 10182981059645284720658) (lf 13825253454) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1499191) (lf 66526426882073) (lf 3359031)) (node (lf 120407194820747) (lf 8389107757) (lf 127558852821158) (lf 3424615)) (node (lf 98967590600866) (lf 15638012041) (lf 62129722499121) (lf 128652524994576))) (node (node (node (lf 43432789811215) (lf 12215238710) (lf 43432789811215) (lf 43432789811215)) (lf 7583703081) (lf 63228026200147) (lf 3187075)) (node (node (lf 30238650327047) (lf 126458467762266) (lf 30238650327047) (lf 30238650327047)) (lf 828762948696850582) (lf 1794253) (lf 3408193)) (node (lf 52229017165847) (lf 1441184869865881632) (lf 132506789404841) (lf 3408241)) (node (lf 3288670247) (lf 129207314800843) (lf 1666395641519816786) (lf 10201374744)))) (node (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 10994520700901422022666) (lf 1695823) (lf 112434676543674628493180980)) (node (node (lf 82209907429036952849072136) (lf 128655075131446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92484965266054652776169490) (lf 5973385299) (lf 3375389)) (node (node (lf 48929945346069) (lf 138554169589866) (lf 48929945346069) (lf 48929945346069)) (lf 1116994424628641944) (lf 6376054815) (lf 3490127)) (node (lf 18143888220177) (lf 56630687948871) (lf 129758144512170) (lf 3219847))) (node (node (node (lf 900812294652502150) (lf 131951999451166) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 62127843434573) (lf 66528306077785)) (node (node (lf 5570453523) (lf 13825065027) (lf 5570453523) (lf 5570453523)) (lf 3825639445) (lf 12617996333166656798742) (lf 3162407)) (node (lf 32437673615379) (lf 1548349) (lf 958565) (lf 3473755)) (node (lf 1368227) (lf 1035945575462789254) (lf 132507057873101) (lf 86871082516496))) (node (node (node (lf 7453250302387237781643) (lf 15435874339) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702699) (lf 132505178595473) (lf 1711438235534458940)) (node (node (lf 954848893111279762) (lf 133054732320846) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501828646) (lf 1794139) (lf 3506487)) (node (lf 8043492070650799079562) (lf 1135011022429913244) (lf 1908841) (lf 3211625)) (node (lf 56628540137479) (lf 58829174317131) (lf 13577380161131920359472) (lf 138548129792016))) (node (node (node (lf 96216999387275) (lf 14362722390) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 63228026183699) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 136354072559706) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825655833) (lf 14698586269) (lf 3522881)) (node (lf 10551960966121102983182) (lf 1441222253261226016) (lf 136905372803241) (lf 3359091)) (node (lf 7046832169) (lf 1053962173398221003) (lf 134706483716307) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f12496c4910989 0xe242a3492f84f2 0x6f42a449318706 0xf3421b4933836e) (w 0x24bc2ef49358876 0x24e63d78752926f 0x1bd449dc7af0d4d 0x1bd249fc17d127b)) (q (w 0x51c0be49418f5e 0x251602a80929287 0x21c4a3c453086d 0x1bfe34786fe9293) (w 0x1a3437e494b86fe 0x1e5a37ec6af06fe 0x253637c87978f32 0x15524a7c27906fd))) (q (q (w 0x158432049518a62 0x23dc0a388b292a7 0x255e3db866692ab 0x256e35789598d1a) (w 0x1eb4333495d8302 0x25863c9895f8d22 0x19124b1c7af0f25 0x24e43c94965861a)) (q (w 0x1b963d786e492cf 0x72438487450d75 0x25843224969871a 0x25b6345875892d7) (w 0x25844a9496f8a9a 0x258e4b186d692a7 0x10e24b8c2090b11 0x1ebc3ba49738052)))) (q (q (q (w 0x114c22c839492eb 0x1ac634786b092ef 0x199c3dc814702fe 0x1adc3c8876c92f3) (w 0x16722dcc1c90b72 0x1a3c3dc497b8bfe 0xd1440f497d8cce 0xdec1a2881692ff)) (q (w 0x260e08484cc9303 0x24da4c2c14702fd 0xabc00849378ac2 0x117421c49878386) (w 0x1acc3ce86d09313 0xb7a150c1c90542 0xd1c1bc46d18602 0x2636168863a9317))) (q (q (w 0x19a430d834b0cb5 0x263e1e684cc8697 0x26462ec89750ea5 0xf341de84510729) (w 0x265616282b09327 0x265e126824f0cc5 0x179a4ccc6e50de9 0x1e4434c499b8b7a)) (q (w 0x1e4438346938d26 0x26762de859c8d33 0x267e1be893d0301 0x192a4d0c45b0a49) (w 0x216400849a38afa 0x269e34887a0934b 0x21124d4c77b0e39 0x119c29249ab8cda))))) (q (q (q (q (w 0x1c7e3a3871e935b 0x1bda344c6890db5 0xdf436dc7a30f4a 0x26c628b8836935f) (w 0x26ce0a881530021 0x1bb24dac7af0e71 0x1e9437349b78d1a 0x1d024ddc6a91373)) (q (w 0x217400849b7936e 0x26f64da87a090bb 0x424dfc8750021 0x11541ca485190a2) (w 0x270e28585071383 0xecc21949c58a4a 0x272627b89c0938f 0x1b824e5c7b30ccd))) (q (q (w 0x141c1ca497d92fa 0x271446a49cd8a16 0x146428e88e4939f 0x58c005816093a3) (w 0x58e227839482c3 0x274e422851f11e5 0x2756419851f11a5 0x2754290851d1069)) (q (w 0x1b5e3d786d693ab 0x276617189d78dea 0x1abc171868d0dbd 0x276e3cc872e8dbf) (w 0x1ebc39549dd8d56 0x1a9a4efc7930e57 0x1a24355497592ea 0x2136426801093c3)))) (q (q (q (w 0x278e44b830111e1 0x20ea280c5010729 0x1e943d149e58a9a 0x1a3634686ae93cf) (w 0x724371879f0d69 0x22544e288a68dc7 0xa8c33f86d293d3 0x21640eb467f8d72)) (q (w 0x27ae381838c90b3 0x1af243ac87503ad 0x193a342c1c90d0a 0x124c26446bd8c46) (w 0x27be11585a093db 0x167a4f8c6230c09 0x1cec27249f38a62 0x1ebc38b46878d0e))) (q (q (w 0x27d623389cc8e2f 0x1cb44fbc7a50e75 0x21124fdc4e513f3 0x27d441f49fd8cd2) (w 0x19c442149ff908a 0x280e2be89cc9403 0xe9c21c4a058ca2 0x282633888f0940f)) (q (w 0x23a2505c6230c95 0x4a2506c8ed0ae6 0x147c43f4a0f820a 0x15c0494a119056) (w 0x20aa509c4390866 0x20d250ac87d0a42 0x146c47249b19362 0x23da4d8c9b10a3e)))))) (q (q (q (q (q (w 0xd144124a1788f2 0x25043d64a19868e 0xd644a0c66706fa 0x22cc1a2881a9437) (w 0x20841a288b8943b 0x202c1ac888e943f 0x210c28d88fe9443 0x28962b0854a9447)) (q (w 0x289e421852111c1 0x28a6421851f11e1 0xc3a37ec6fd0301 0x42187c90b0dc6) (w 0x215400846e39092 0x28ae294883c90ab 0xb240704a2d9082 0x264e4c985ec8593))) (q (q (w 0x7c2517c48b0991 0x8242f641f1837e 0xf4c2c34a31840a 0x1eda519c5eb0bd2) (w 0x1abe35787b78e8e 0x168251ac68b0ef1 0x1d9a12cc24d04b2 0xedc21c47678f5e)) (q (w 0xc7c0e9831c946f 0xc7e3cc8782863b 0x103c20147838dd2 0x28ee3d7877e9473) (w 0x17b42f484190b99 0x28fe1058286947b 0x290632e86db06f5 0x1e82521c6db0cb9)))) (q (q (q (w 0x291e2c78a458ece 0x1b663c087a50db1 0x191a3bfc9a70efd 0x43400849a78f26) (w 0x279c3ca4a498222 0x293632186591497 0xdec527c999065d 0x294e3ce867494a3)) (q (w 0x29560e480030d66 0x1e0252bc60f1085 0x9bc2f547818f4a 0x296e180891c94b3) (w 0xa52bca571089 0xefa33ac6770cea 0x279c3bb4677879a 0x297630785fa8eef))) (q (q (w 0x19de21d8677086d 0x297e17f83011001 0xd1c1bd89990661 0xc0443b4a618cca) (w 0x299622b839494c7 0x1972347c68f0ddd 0x71429a4a678c1e 0x29a637287a08a6b)) (q (w 0x10ea535c5a70cb5 0x15c2d24a6d87ee 0xc041bf4a6f80aa 0x269e2b089a694e3) (w 0x167a539c5610c8d 0x1a2c37d4a758b7a 0x19941a28a508d17 0x1a2e345877894a3))))) (q (q (q (q (w 0x140253bc2990bf9 0x275c170450189fa 0x1dec3b54a7986f6 0x29f614c832e94f7) (w 0x10e23b4c7a50ed1 0x1a3c1964a7f88ae 0x2a0e2ba85e69503 0x179a2acc1d90ab1)) (q (w 0x1e743924a858b4e 0x183c47147258e06 0x272627a89c8950f 0x2443714a898a4a) (w 0xfdc2794a8b811a 0x253e332894e951b 0x2222547c4d70c8d 0x19945394a91925e))) (q (q (w 0x2a4e2d4865e94e7 0x149254ac55f0c95 0xe9c2664a97831a 0x2a6e25483949533) (w 0x13ca54eca990992 0x16a42ee4a9f8922 0x2a8e3cc87569543 0xe52552c3b30875)) (q (w 0x13dc1ca4aa7874e 0x2aae04884369553 0x161a556c3a70865 0x2abe2f385eb041e) (w 0x131a52cc5a714b1 0xb4431c4ab189da 0x2aa2559c64b0ca2 0x63421b4ab589ea)))) (q (q (q (w 0xa340e8828a956f 0xa360c585248517 0xc6a55cc55f0ca1 0x84c2c24abb858a) (w 0x197a55ec64b0c9e 0x58a523c665148e 0x116c219416388aa 0x1f9e3f38010957f)) (q (w 0x1a44560c7a10cbd 0x1a443ba85dc9587 0xc52987028d23 0xa5c52a4703871a) (w 0x146447f42918522 0x12a42644a5391c2 0x72e0e58010958b 0x2252563c4670729))) (q (q (w 0x1492564c8990a32 0x145c4694acb882e 0x23aa4e8c9d111aa 0x1f32566c8db0a3a) (w 0x21fa567c7cf0a3a 0x2372568c87d0a3a 0xcba569c8ed0a3a 0x145c4404ad58d1e)) (q (w 0x145c3fa4ad790fe 0xbfc3f44ad98fe6 0x2b761708adb90ee 0x23ea56fc6651525) (w 0x10ea570c8ed0a2e 0x2b8e044818f00b6 0x180a572c4910991 0x2ba62468ae7895e))))))) (q (q (q (q (q (q (w 0x58c575c3f70865 0x14c4442839f10fa 0x160c3254aed872e 0x192c109864e95df) (w 0xb844eb837e95e3 0x19fe33f81c895e7 0x129c206824912d1 0x197432f83090616)) (q (w 0x1e841bd816702d2 0x13ca206c6f50d3e 0x3b40be4af58822 0x1e943544af78a3e) (w 0x2bee307896a95f3 0x138c57ec9f70f61 0xf8c3814aff8cce 0x4d42064b0187ba))) (q (q (w 0x1036338819706b2 0x2c0e1e983cd0ab5 0x602582c5310c05 0xdea583c2e113c2) (w 0x1732584c66d06b2 0x2b0c39c4b0b8836 0x16a42c7473989c6 0x9c1e8803e961b)) (q (w 0x17b2588c211161f 0x2be439d4b138ae6 0x51c273894315f3 0xe3434c8722962b) (w 0x11cc381444b8896 0x15940f0469988f6 0x199a381c54d0a8e 0x2c663bd8b178f6a)))) (q (q (q (w 0x1b143818b1b8eb2 0x3e400186810e8a 0x3cc1f1839f0a42 0x642b186990982) (w 0x1c742a685470856 0x1e643bd872f0eae 0xe7c29087b30f6a 0x17b2381c3dd07c6)) (q (w 0xdfc323826f0abe 0x11845634b1d861a 0xf8409a84e6958f 0x179c12a8b0a963f) (w 0x25643a04b0b8bda 0x1dac3bd873e92b3 0xf843b5c59509c6 0x2c8e099817c9643))) (q (q (w 0x2c963dd81950fc1 0x5fa593c7b10ccd 0x1e1a357c6670d5e 0x2ca63a085f70e8e) (w 0x1672595c92f06fd 0x176a596c3ef0b86 0x1aec0e4856504ee 0xd5c1c687090e8a)) (q (w 0x196432f84a30586 0x181a597c7750f42 0x25f41704b31851e 0x2cc63068b3092fb) (w 0xb82599c95b02f9 0x16f44474b3593c2 0x2ce603b895c966f 0xb1459dc5c103ad))))) (q (q (q (q (w 0x2cf63278af1157a 0x19bc3348b371111 0x12f44ee8180966f 0x2d062bb8556967f) (w 0x1edc3994b4383ce 0x2d1625f87b78cce 0x2c9a5a3c95b1285 0x2d2e3d18b498f4a)) (q (w 0x2ac3e24b4d8cb2 0x1e8c3d287b0969f 0x1c2e385838c8f47 0x2d463d787a10cb5) (w 0x75c2e781e91681 0x181c17984c883d3 0x2d4e58d85469683 0x1fa25aac8890ac2))) (q (q (w 0x12bc5a04b578216 0x2bc459d8abc9683 0x26543274b3b854e 0x31c59dcb3b16b3) (w 0x2d6e31286070992 0x15842a389670c8d 0x197a4b3c8851112 0x298c1704b5d8db6)) (q (w 0x151c3ac877b0dba 0x221443b88890ac2 0x1bc5318b068dbb 0x116c29284370322) (w 0x21dc415851b0dba 0x26442a346dd81c6 0x116c44485611323 0x1b740448437087a)))) (q (q (q (w 0x131406383970022 0x181c293828f0992 0x2d6c44684af0c06 0x22142d388491682) (w 0x178432546dd9102 0x189455f8abc9683 0xd1c43c4b5b877e 0x2d86415836716bf)) (q (w 0x17643bccb190ef1 0x2afc44485611633 0x10cc21e8b5b111a 0x169c36e8ad7077e) (w 0x2a542a346dd910a 0x199c3d987990eae 0x189459e8606952b 0x1d1c3994b5b9092))) (q (q (w 0x2d1607d8b448e67 0x21e43d683471585 0x2b0e41583670cce 0x1e8e33387a30cbd) (w 0x223a5b1c22f130d 0x298c4b385bd1586 0x12bc3018527168a 0xe7c28c85a710ee)) (q (w 0x2d424b3c88510fa 0x21e433387ad068e 0x1834314888f06c6 0x220443e85190b4e) (w 0x2d565aa888496a3 0x1ee40a3834715a9 0x2b561b586671056 0x21e45aa85bd111e)))))) (q (q (q (q (q (w 0x181c293828f0556 0x14644b38b510c06 0x21fc5ad888d073e 0x1b7443e83bd098a) (w 0x223a5a8c8851102 0x176421f8507165e 0x151c3a987af0eea 0x220c423887b0ac2)) (q (w 0x151c31f86588ea7 0x1ebc3cc87a10eae 0x2cbe33387ad0f66 0x1d4c44485bd111e) (w 0x135425786030a4e 0xe7c28c85a716a2 0x131443f8b5b111a 0x220436e887d077a))) (q (q (w 0x1a3c3dc46dd910a 0x197a199c6670666 0x21e41a7832f14d2 0xa3c065801102b6) (w 0x21244d9880b025a 0x13f4257888f0c0e 0x1b762d386dd09e6 0xef406383fb0021)) (q (w 0x20aa3a9c4c50992 0x165c57349b386ce 0x2c2236ec6dd14d3 0x1c043704b518dfe) (w 0x2d6e1a7880a8dc3 0x2d9626280310991 0xa3c1558ad510f1 0x2b5c5b3c4af0c0e)))) (q (q (q (w 0x2da636e888116ca 0x2dae21b802d0865 0x199c54886910f59 0x10f422d845d1112) (w 0x2232348c5a716d6 0x181c3488967167a 0x2b5c4248b69095e 0x1b744408b6510fe)) (q (w 0x2da618a864e92cf 0xe7c59d8b2f1119 0x181c293869110fa 0x169c42484af0c06) (w 0x1b745b2887f000e 0x2b5c4b38b67110a 0x1a4644086dd16ca 0x1a4436ec9cd111d))) (q (q (w 0xd3c197469194d2 0x1a4627a869092cf 0x2b9a534c1a90fd1 0x2cf2348c6910a62) (w 0x189430186070a62 0x21243488b37111a 0x2d941de84c48d23 0x10cc5b583be965f)) (q (w 0x2cee1898650966f 0x2cf602a8b630461 0x1a445b3c41b0729 0x2db607d817c8d23) (w 0x2a6a5b7c1b30fd1 0x151a348c6910836 0xb9c3274b718ac2 0x155c103865096e7))))) (q (q (q (q (w 0xb9c3024b758af6 0x15ec0f3855696ef 0x2dee254849896f3 0x1962383c7070719) (w 0xcc1dd4b7d8eee 0x15725bfc5550aae 0x25c42ae4b81876e 0x2d2437349718aaa)) (q (w 0x192a5a4c3310dcf 0x28841bd4b838ae6 0x2e1e1a3832c970b 0x2af25c4c95d1055) (w 0x25725c5c88f0c46 0x64441588810a36 0x1494037818d09ee 0x38c0b183ef086e))) (q (q (w 0x2e361ca84c9165e 0x2cda5c7c66b0db9 0xe540b18b9187de 0x2e562868a209727) (w 0x19645cbc60d1579 0x167429385470ba6 0x1ebc3d0839f0822 0x1ecc3cc87570f5a)) (q (w 0x22245c788850cce 0xd9c43c47ad8d22 0xb744158b871733 0x77c34c84c101f6) (w 0x8642a3854d0ac6 0xf8c2ce85a10a4e 0x1c743d6842707b6 0x1dec377872f0eae)))) (q (q (q (w 0x1ecc3da87010f32 0x211c43d86670f72 0x21dc1ca84051106 0x2e4c43e839f15a2) (w 0x22245c78b8d10fe 0x22022b1c8850d22 0xe542b1872f89ee 0x1d5e285888e8ac7)) (q (w 0x19722b1c3950ac6 0x149c38147b38c1a 0xa3c38e860b084e 0x21e43da8ad50ef6) (w 0xd8c3d686671056 0x220c423887b06d6 0x2b442b182d7072a 0x21fc5c9887d073e))) (q (q (w 0x22144448b8f171a 0x158e5c583950e5e 0x139a381c5270a8d 0x1c241c647ad828e) (w 0x20ac52484c88e13 0x146c3334a499092 0x1dec3da8a490e5e 0xe5c02a85470eb2)) (q (w 0x168421984370a4e 0x19bc1f7844f0b3a 0x292644288890ac2 0x18ea56ac5270c05) (w 0x2e2e301860b0596 0xe543488a49165d 0x2d4a524c563111a 0x2e4c5a9c87d073e)))))))) (q (q (q (q (q (q (q (w 0x22342b0866f0a2e 0x2e2c29388851112 0x292443f85630caa 0xdea2b1c3950e5e) (w 0x1b72524c30d0342 0x189c30345638ac6 0x92c0eb8b3d0dbb 0x2dac2f385eb0afe)) (q (w 0xfbc22885a1086e 0x15340fd8570967b 0x92c11841fb8a8e 0x16742cf833707ea) (w 0x19b43334b8d8c16 0x151c3ac877b0f6a 0x21fc1cf8b8d0a4e 0x179c2f5855f165e))) (q (q (w 0x2cf443e851908c2 0xe5444286911092 0x118455747598ac6 0xe543488759167b) (w 0x15fc0eb47598ac6 0x105c16382590bce 0x188c30386630822 0x21243ac888f167a)) (q (w 0x1d662b183950d22 0x105c118824b0bd5 0x212457a833b00b2 0xe3219dc3f30b42) (w 0xcec44047258e4a 0x1a441ca85630eb2 0x8bc1798b588677 0x31c3a980110b42)))) (q (q (q (w 0x158e42484c916ca 0x21e23acc6251579 0xa3c10c8337170e 0x1d063a38740970f) (w 0xf6c19789b709cd 0x75c43c8259027a 0xb1c19a8af11016 0x21243318511067e)) (q (w 0x5f25c6c28f0c4a 0x1ebc07d81350d4e 0xdfc0d486f51056 0x202c13781910636) (w 0x116c28485eb0a4a 0x19b45a9887705f2 0xb145c682e7111e 0x2af4578864f0abe))) (q (q (w 0x158c43f8ad70c96 0x149c442869109be 0xcec31286070c06 0x1a9e0ad84f28ac7) (w 0xbbc3a9801116b2 0x13245b2864f018e 0x32c5b98b588ea7 0x1ebe2d084f3066e)) (q (w 0x2a525a9c9b310f1 0x21f41cf8ad10cda 0x1d4c43f87af07ee 0x13f444788851092) (w 0x181c34885631102 0xcec31286030a4e 0x1d4e07d82e08ac7 0x2d4a3d7c4af0675))))) (q (q (q (q (w 0x202a54ac135027a 0xf6c2738a950a12 0x1bbc39d8b870b42 0x1ee43d887010f4a) (w 0x1ebc19d86070cce 0x1b9c19746ef8d22 0x202c43c8a950dcf 0x198c288833f066a)) (q (w 0xcec34886ef111e 0xcd63d78607051e 0x8c41b581d50561 0xcdc02c80cb02ba) (w 0xfdc27f85a109e6 0xcd427a88808ddf 0x2cbc56843358676 0x2a540d08a508e77))) (q (q (w 0x298c28487e91016 0xd9c1b5810710f2 0x2b5c28d882b0992 0xcd439d86ef1102) (w 0x21243d78607051e 0x158c446833b0d22 0x167402e8400866b 0x2dc444446ef8b3e)) (q (w 0xc345ab47af910a 0x141c44747b194c6 0x158c44683350cd2 0x2bf427243358676) (w 0x158e09e833b8cce 0x24da424c39f16a9 0xe7c2134a5188ba 0x2b9c208839495fb)))) (q (q (q (w 0x1a4419a85310b3a 0x2d4e1d984c4866b 0x5fa5abc5730bcd 0xe5c2154b5980ee) (w 0x38c3bd84cd0e3a 0x1dc333895d0f6a 0x1dee54d83348e3b 0x1ed62728a951015)) (q (w 0xb22528c43d14a1 0x71429940c18182 0x7be0df81ee8593 0x8c2299c1c50a6d) (w 0x70411a42318382 0x8ce0e08232846b 0xaca0f9c1bf03e5 0x70c15842b38386))) (q (q (w 0x14de0e189948563 0x8824cac0891515 0x14ec2b742218372 0x187e29f861e8adf) (w 0xfa21f5c38507d5 0x14ec2b843e9870a 0x188629f86208ae3 0xa8a30ec53f0c39)) (q (w 0x6ec14f42a38376 0x7860db81e0853f 0x16da2ddc53d0b75 0xe1c24245b78a7a) (w 0x12061c38480890b 0x87a241c3870905 0x6dc0f1421f8372 0xe961c183a483c7)))))) (q (q (q (q (q (w 0x14aa296c1bd0a59 0x6f4297452b837a 0x250e28d89428a5f 0xc3a150c1bb0541) (w 0xe14580430f90de 0x1a661c386989517 0x7a250dc66d1435 0x1a0400141e98012)) (q (w 0x1a0e34180028d03 0xa33cc6790005 0x19f4001467b8cf6 0x19f635981c88007) (w 0x722359c6b50391 0x1ae40e446b58d6e 0x72635d81c88d6f 0xe32101c6c70405))) (q (q (w 0x1ee4333438d8e0a 0x1a863d286a08ccf 0x1a8a101c7990405 0x1c0435246a38e8e) (w 0x1ae63ce87488d4b 0x1afa35dc79d0e19 0x1e7436446bf8f3a 0x19e63cf86788d8f)) (q (w 0xe32359c79f0d65 0x1e443a5438d8f3e 0x1b0e3c886c28d93 0x19ea380c7910ec1) (w 0x1e4435a467b8f22 0x1c163c887068d6b 0xa383c7730e99 0x1dcc35b40038ee6)))) (q (q (q (w 0x1c363a287128d6f 0x1c22340c7450d01 0x1bcc34147098e8a 0x6fe0df80108d07) (w 0x420e7c1cf0021 0x70400841c5838a 0x70e0e180108383 0x420e6c1cd0021)) (q (w 0x218400846f39052 0x1d1643680108e27 0x423a3c8690021 0x21c400847499012) (w 0x1d3643280108e97 0x75a008c7c30021 0x340eb40098012 0x3e00781d6801b))) (q (q (w 0x14aa0ebc3890a59 0xe24297452b8712 0x75e29c81d68a5b 0x14b2295c5390a55) (w 0x19b44c5452d8a72 0x1d8628f8b6c8a5f 0x24da3b9c51b1629 0x147c5a247918cde)) (q (w 0x223459e87ae8f33 0x2a8c2a3855f0c96 0x1a4430285271396 0x16723cec8850ef6) (w 0x1e742ff879f8822 0x1e7619a877b0d22 0x1e9626a84d10e11 0x27343d7c66d111d))))) (q (q (q (q (w 0x21f41cf879d0f73 0x21fc24c8b93019e 0xe4c442833515ae 0x2a5419d479d8ef6) (w 0x2026286880b0f87 0x20a619a877b08e2 0xfbc430c995086d 0x146c43e882b089e)) (q (w 0xe5c21948658a32 0x1254432882890d3 0x1e743dc877b066a 0x1dee3bd84f71102) (w 0xcd43cec4111535 0x1dec34885310b3a 0x20a6338888c8ef7 0x21f4432c3e115f9))) (q (q (w 0x21c64fb871890db 0x21b621e845b10d9 0x9540e885870bd9 0x262e55789378b9a) (w 0x14da4b3c13d12cd 0xb243014afd85d6 0xe542578b018ef6 0x2cf61b88642962b)) (q (w 0x279c3c985db0cb6 0x2c5c593895f146a 0xe542548b14968b 0x3400481c2962b) (w 0x20ac0a38af696db 0x6440d781a70fd2 0x26542088436970f 0x146c43e882b089e)))) (q (q (q (w 0x33c23888090a32 0x2e6e1a2837a971b 0x2e343024b9d861a 0x220458a877b0592) (w 0x4f44054b019602 0x2c225c6c50d09ca 0x21844154b9f861a 0x1264067860490c3)) (q (w 0x2e8e20d85ea9743 0x2e2a3dcc7b91601 0x25a2580c3930a16 0x129411e81fd078e) (w 0x17642ed86430c82 0x1e5c0b381690662 0x1e9c352868f146a 0x16a432e87ab0f52))) (q (q (w 0x22241a7813d0ac2 0x143420b8b0b1016 0x1014423887b1106 0x2c0211ec88f110e) (w 0x12963bd8b150592 0x2aba580c30d06fd 0x15a44b44ba58b8e 0x41c56e45678ace)) (q (w 0x146c264882b01c6 0xaac43b895f15ae 0x1b84347896710f2 0x223c44087ab0f42) (w 0xb24305828f0c46 0x2b763bd87b9094a 0x202c56e83590cb9 0x188c447860d0a1a))))))) (q (q (q (q (q (q (w 0x129658a87b9094a 0x2b762868b5b0cb9 0x146c5adc95f0de9 0xd8c531882b1612) (w 0x2734447888d06ce 0x2e9c11e8878974f 0x18ec0e982b50b0e 0xe4c28689cd1016)) (q (w 0x2234306877b1102 0x2b2c0c887b9110a 0x2024440423d962a 0x1bfc1be42b588e2) (w 0xad428d89b28b0f 0x125443042b59102 0x146456b851b10fa 0x2b743d089b5171a))) (q (q (w 0x104420b82b510f2 0xad644784711102 0xad2404c3270b25 0x183458a823d0c46) (w 0x1eba11ec7b9094a 0x1b5215ac8290c46 0xad411e44a58d02 0xd1c197423d8f72)) (q (w 0x19144ef84bc856b 0x1ee6099832e8dab 0xfb459b4861868a 0x2c5427b823c9367) (w 0x11845c78888847b 0x6445318b0893bf 0x2b7637082e094c7 0x2b9a58ac1350ec1)))) (q (q (q (w 0x12ac3054ae78952 0x2a542734b8d8c0a 0x2e3e1f089570e82 0x1dd45d3c2790bb9) (w 0x22243e285a912be 0x2e3c43e845b08ba 0x20aa5d4c887087a 0xd9c0378bab82fe)) (q (w 0x259c1ed8879086e 0x1a343a089b909ce 0x2eb654a8957164e 0x10cc5d7c0570805) (w 0x2eb443e4bb18872 0x2ea42928191171e 0xa3c4438881111e 0x2d4c43e4ba98c0e))) (q (q (w 0x2ea45d6c51915ae 0x12a425788811016 0x2ea627a85070a12 0x179c2f682550b99) (w 0x2c3453d8b168b9b 0x2ea25d9c8871112 0x2ea61ca823d0ef6 0xdf25dac3570d09)) (q (w 0x2e0a5dbc92f1442 0x12245a94bb98c4a 0x1fa426b8b1c9777 0x2b562388ad4977b) (w 0x1ea42218a350bb9 0x6ac32f87c5125e 0x2e565658655172a 0x1e845dfc3590cbd))))) (q (q (q (q (w 0x2e544158b1f136a 0x2e56286880b0b52 0x139c51085870e85 0x22242f5826f152a) (w 0x143420b880b172a 0x6441f086550836 0x1dec4438ba91596 0x2a54357882a8b0f)) (q (w 0x10dc405806f031a 0x2b2c0c884110a1a 0x2d6c1bf46af889e 0x2e565ae837c8ef7) (w 0x2ea42c386af10f9 0x1abe4ac8b1e8b0f 0x182a5e0c63b0c0d 0x1ddc32d4bc38a4e))) (q (q (w 0x2d7e1b18b5e978b 0x191a56dcadb0ef5 0x9bc2af837f129a 0x1ca25e3c5eb0bce) (w 0x2437147298d06 0x181a5e4c00d001e 0x2f361478bcb88e2 0x2f3e2af81d90ab5)) (q (w 0x1d5a5e8c30b0541 0x2bda2c3cba90b0e 0x16a43d14757826a 0x2f4e44388890f47) (w 0x1cba5eac5731615 0x133a2c3cba90b0e 0x10e44ca810d092a 0x21f4415844f0766)))) (q (q (q (w 0x220456b85190a36 0x8f45d4858709ee 0x22245dc888c899f 0x141c447866b0cd2) (w 0x161e11e84cf072a 0x1eba397c673099d 0x22242b985e70b8e 0x8f4338888d0e5e)) (q (w 0x8f6267858713be 0x28d4528873b12bd 0x288432e87a10f52 0x222c30784a90a12) (w 0xe54283888f047a 0x10aa267c8851112 0x2a2a03ac0750746 0x21c4271458788fe))) (q (q (w 0xf8428c847910da 0x109a397c45b10fa 0x2d2c32e473b872e 0x1464436ca210f53) (w 0x1424267845b10fa 0x223430784f51102 0x141c447823d1116 0x142443644cf872a)) (q (w 0x8f444589df8c1e 0x29461ca8507111e 0x6443cd86ff1709 0x21dc18285250c86) (w 0x20ac08381130fd2 0x294456b851b0992 0x13d444084a90a12 0x223c11e888b0c1e)))))) (q (q (q (q (q (w 0x22242b083950a0e 0x1bfc1bd4a51910a 0x13944fc84bc970b 0x2ea623c84d701da) (w 0xdea5ebca9509c9 0x11e443f84c90f62 0x1e8437f89b517ae 0x12a4510865d0f56)) (q (w 0x64411e888b0c1e 0x223c284880b0a4a 0x223427a88810a0e 0x2c225ebc4cf072a) (w 0xc345ecc6590db6 0x6a455787e90b4e 0x146c292882b0322 0x202c2678a5117ae))) (q (q (w 0x183c27a88810a12 0x223c11e888b111a 0x223a267c3950a0e 0x277c4464a5190da) (w 0x141c447823d1116 0x2eb444049df872a 0x2f5e2d386ee975b 0x277a36ac0ef0da9)) (q (w 0x13d425484cf175a 0xf8439c44cf872a 0x11e43e149df8b52 0x1a1a5eec80b17b7) (w 0x25f45288b270bea 0x38c54a82ef10ee 0x202c5ee887f0992 0x12a4283864f05f2)))) (q (q (q (w 0x13d44408509095e 0x133c11e888b072a 0x1a1c5d68abc8d0f 0xe5425784a909ea) (w 0x1cbc4434a51899e 0x2d0459786ef10fe 0x2204254888b08b6 0x2e0c29a888509ea)) (q (w 0x1cbe1ca84af047a 0x151c27187410eb5 0x2c225d6c3e1073e 0x2d6c1bd4bdd96b6) (w 0x2f862d385ea97bf 0x1324415872f0519 0x29443438ad70a36 0x13d444084a9099e))) (q (q (w 0x1bfc1c0428d872a 0xd645e943818f56 0x141df8438899f 0x1cbe201868780ae) (w 0x17d42724a51966e 0xdea5f1c65d12ce 0x4d45d44be5927a 0x6ac0d9882b0fd2)) (q (w 0x2f9e2d3859c9753 0x2fa61ac89af0cb9 0x1cec2624beb8c1e 0x2fb612785ce8e77) (w 0x2fc62ce8bef8b4a 0x1fa25f9c1b1125d 0x1eac0d986ff173e 0xd645f5865d125e))))) (q (q (q (q (w 0x13325cfc1910c1e 0x6941bf4bf581c6 0x1b5618286d497ef 0x135c0768199167d) (w 0x2fee341876497f3 0x1bba5afcb5f10ed 0x1c243b74bfd8b7a 0x1dc0c04bff8b6e)) (q (w 0x1acc3af856e9803 0x2d9406286e28adf 0x1dc5fc475f8992 0x256e4ad8b5897f3) (w 0x25a2601c34517bd 0x2572602c5b50b66 0xfdc5f84c0781da 0x302623884c897e3))) (q (q (w 0xbe4605c60d0c9d 0x303e1a38940981b 0x177a5f1c13d17c5 0x304e1bf8c118d16) (w 0x2b7a60ac39f0a8d 0xdf24d7c359135e 0x4d42724adf9822 0x305e565828c9823)) (q (w 0x17ac60cc26f17d5 0x223c5cf88890322 0x14344e684171016 0x8f4445828d0836) (w 0x24bc58087e89837 0x1fa2580c191035e 0x6c40d787c517f2 0x307609a833a97f3)))) (q (q (q (w 0x305e60b8c1b1119 0x138a580c1b11601 0x157c2f34b299652 0x307e1f08afe9837) (w 0x30861cb84710989 0xf6c57f4c2389c6 0x1e7c3774aff8b3a 0x308e61184268f3f)) (q (w 0x21da241c7250905 0x1c961b588790532 0xe52612c1070991 0x138a289c5110a26) (w 0xf6c2714c2788e2 0xcd429884710b3a 0x30ae4f386589853 0x126a616c5a90cb1))) (q (q (w 0x30be26684c50192 0x1bbc29a8c31875a 0x15d42aa4c338722 0x2a1261bc3ad186b) (w 0xeb42aa4a858abe 0x30ee1c786ee9873 0x179a61bc531186d 0x17a261ec3cf079a)) (q (w 0x133261fc5eb07a6 0x9bc1bf4c41820e 0x14c461d8c289887 0x14c45c54c2989be) (w 0x3116298859c9877 0x311e32382c10c3d 0x312631484890c05 0x1332623cc470c81))))))))) (q (q (q (q (q (q (q (q (w 0x18ac3024c4b8216 0x313e2388602989b 0x31462df83f30b39 0x10ac213804907d5) (w 0x105620a80a887d7 0x1db2629c3970999 0x153c26247018e02 0x31561d684c48edb)) (q (w 0x315e61d83910669 0x2a7a62cc60f1859 0xe3c2e7415382a6 0x31142d28691049e) (w 0xf3c2ab4c5b8a62 0x306c2a34c5d8aba 0x311420886ee9837 0xee42664c5f8a62))) (q (q (w 0x318e1d7839498c3 0x31962de8c3d0989 0xdfa633c5ff0cc5 0x319c3774c698dea) (w 0x202c1a787a898cf 0x222c446860f09f6 0x2fe44154c6b911e 0xc9432e4bf9834e)) (q (w 0x27dc4f385fb09ca 0x11e44e58b27063e 0x183c43f8c6b1102 0x21e4446888f1116) (w 0x9dc185852e98d7 0x14940c8837c98db 0x197c2d38c3f04de 0x199c59386ff13ce)))) (q (q (q (w 0x8f41c88ac7069e 0x223c63584fb1016 0x21244424c6f90f2 0x18646368c049093) (w 0x279c32f865d0c36 0x22243338b270dfe 0x13ec405834f18de 0x2234423887b1106)) (q (w 0x8f41e08879111e 0x2fe42924c6f98d6 0x1ac45c3852497f3 0x21e443f85150cce) (w 0x2b1c6378881071e 0x2e1e635823d0722 0x315c613c3db184d 0x7dc3424c5798b6))) (q (q (w 0x173c1a585db046e 0x152c3a886ef0b4e 0xe7c2b085270a5a 0x162c62b88851092) (w 0x223420f88471106 0x17c443c887f111e 0x2204635823d071e 0x27dc4e58aa318de)) (q (w 0x2c5c51a8b2713ce 0x139a11bcb871112 0x2f4c1f085a91012 0x21e44478237110e) (w 0x1da44fb8c6f1102 0x8de5c38889164e 0xd2e200800b0931 0x21b2404c5a70bdd))))) (q (q (q (q (w 0x21b6307884989f6 0x2e1e447888d1116 0x220423c8bf90a29 0x2234445887f170e) (w 0x305c1c88467071e 0x31ae07c8a8a97f3 0x1492637c39f0975 0xd8c33386ff14c6)) (q (w 0x223c44684fb1016 0x2fe411e8467046e 0x31c64d6823c94c7 0x3bc4ae4c7397f2) (w 0x1f143f4882b00ee 0x14540d881af034e 0xd8c43b8c730322 0xe441c7823710fe))) (q (q (w 0x8de5318bf9047a 0x1304271814118d5 0x21b44474a6389ca 0x221a5fcc88b10db) (w 0x149c62c865917ae 0x2fe444084790bee 0x21fc20f8c17071e 0x2c9c4f389cb063e)) (q (w 0x222c30782371112 0x29225ebc88d111e 0x2eda524c80b1442 0x2ede3e2880b0346) (w 0x199c37f852508d2 0x2f5c11e82371112 0x29245b74bf989f6 0x223427d8bf9176e)))) (q (q (q (w 0x8dc44486670dfe 0x2dbe2d488869493 0x24bc44285dd18ae 0x149421e84690f22) (w 0x2c9c4fb888f111a 0x8f44448b17146a 0x2fe64a88884976f 0x22045eb8237176d)) (q (w 0x292428a8b011492 0x222433386ff111a 0x8f41c8838f046e 0x25445b7423797ae) (w 0x1e4449788850bba 0x10f423483d3079a 0x9dc1bc4a49847a 0x186c30c8c050616))) (q (q (w 0x173a580c65f0cba 0x2fe44434b6f844e 0x10a421583e1073e 0xf4c1e687c500ee) (w 0x30ea5dbc43d08d2 0x16725ebcc5b09da 0x17625b7c5a516de 0x30ba62bc43f0b66)) (q (w 0x305a639c391079a 0xe446184c75935a 0x9bc2af88089863 0x279c1bf86430cb2) (w 0x272c59386ff0f2e 0x6bc3f4830d0cce 0x305c1c783910a2a 0x183c63a81910a46)))))) (q (q (q (q (q (w 0x2026446888f1116 0x169c2868c330519 0x197432c88871442 0x222459389e718b2) (w 0x222c3078b871012 0x8dc447888d083e 0x14943bc8a489013 0x8f444689ad1112)) (q (w 0x2f723bcc88f1012 0x13ec264880b0f62 0x2024447888d0922 0x8de3bc8191046e) (w 0x1bfc0758b5f06f5 0x1ec6186866712ba 0x29261c785750b99 0x1ec25afc0e31811))) (q (q (w 0x1f143f4882b00ee 0x14540d881af034e 0xe3c447888d046e 0x644404823d0722) (w 0x11c42fd42378ef2 0x21fc63985248ef3 0x13e4405888117b6 0x222c11b89cd0a1e)) (q (w 0x1bbc2ba85348f63 0x202a404c5bd1336 0x13e4440850f171e 0xc345344b87846e) (w 0x24bc60e837f1056 0x1bfc0c88ba908f2 0x2a2a534c88d0cce 0x5f423b847f01d2)))) (q (q (q (w 0x1fa409a84e509ce 0x220c0d581b31056 0x177a5d4c191108e 0x1f145edc44304f2) (w 0x30c444285611752 0x1d0451a8a6910fe 0x22244ab8b170d1a 0x22045c388871012)) (q (w 0x13e429183c11016 0x1ec44e6850b0a1e 0x22344458237083e 0x2212534cc710f63) (w 0x2e3c44389510f22 0x10f41e98469079a 0x143c405888d0a4a 0x1ec411e84f91102))) (q (q (w 0x222458b8a35046e 0x2edc11e479194d2 0x307c239861e94d3 0x266c35b88870f1a) (w 0x7fc54882710586 0x191c1bf837b0abe 0x1f1426b830d12d6 0x220c0d481ab0fd2)) (q (w 0x6442f88655108e 0x199c37f89cb0f2e 0x22043d88523111a 0x2e1e3c8823709f2) (w 0x11ec5998c6b09cd 0x20ac60e813508e6 0x220c59389f7170e 0x202c0c883c1108e))))) (q (q (q (q (w 0x1e4427c88810a1e 0x1ec611b87b1047a 0xc341bd83451731 0x64444681a90fd2) (w 0x199c37f850f1016 0x13925c3c2370f22 0x20ac09a8b3316be 0x64459389f7170e)) (q (w 0x13e4440850f1016 0x1ec443f82370f22 0x167c10c832c846f 0x21e443b85a70532) (w 0x2d841b3836b1586 0x1e4659389b91056 0x140e28184ff0729 0x2fb23d8c5791565))) (q (q (w 0x2b0e2ce85a50836 0x2e1e35a86cb0441 0x19425c7c1110999 0xcc0f74b998416) (w 0x1c961b38724976f 0x2ede2ab8bb70aa9 0x17ba5f6c2f90c9d 0xbb45db4c179886)) (q (w 0x30ce2ab8b750ca2 0x1302635c2f90c99 0x1672638c47d01e6 0x15f41ca4c758b7e) (w 0x31e62bc855498ef 0x2aca61cc5791871 0x15cc5c18c7b895e 0xe442be8ab298fb)))) (q (q (q (w 0x32062df85e698ff 0xd1c32e8c0d06f5 0xf6c276873a981b 0x320e31c864e8e77) (w 0xe52642c20b1791 0xd1c1bd4c878b86 0x322e1a3837c9913 0x2aa646c28f05ed)) (q (w 0x17644444c8f80d6 0x2d3a648c55f0afa 0x8bc037807700d6 0x168c1378181044e) (w 0x13342d385df01c6 0xf5c1e98c911112 0x8dc2af857d079e 0xe441e98ab28b47))) (q (q (w 0x14d43c8888e969f 0x13dc14687b11116 0x1e4611b888109ea 0xd6450d85d70cbd) (w 0x286e0c8895f0f42 0x1e403d86830e29 0xe7c638842b07d6 0x168c59188789927)) (q (w 0x21fc266873b01c6 0x64462b8a1b1926 0x14942af83cf1112 0x21ec5a78ab318fe) (w 0x13ec405888f108e 0x1a344af87750a6a 0x222c4ab87330e3e 0x13dc14687b1110a))))))) (q (q (q (q (q (q (w 0x162c11b888109ea 0x1b1c10f45a38f22 0x157c55946c78cfa 0x286c2d48c908f23) (w 0x2acc63f85251112 0x202c4478887169e 0xa344af877509f6 0x8dc44084f509ee)) (q (w 0x1c7441545a38b46 0x272c18f85f68e3b 0x220427c85a29437 0x324603b86fc8b47) (w 0x17f2649c55f0aa9 0x162c2a0852b0e4a 0x3256188864e8e4b 0x16f42bf8b990bd1))) (q (q (w 0x1e7e2de879e9733 0x2bfa64bc24b050d 0x16fc55985730a6a 0x8dc63f828d0726) (w 0x2bfe2d1888b08f2 0x32661c883930519 0x1c24415874f0e49 0x220c220842114c6)) (q (w 0x11e4271884710f6 0x130400b842a8843 0x19f460286750732 0x177c2ec827704e6) (w 0x185430b80bb0842 0x167429385f70bfa 0x315c423887b1106 0x138c1ed84e5009a)))) (q (q (q (w 0x1ec4146841b08f2 0x1ccc4e5831f0e82 0x257c3ba89570e3e 0x222464c8ab30abe) (w 0x168c11b888f15fe 0x110454543999116 0x2f9c32c85d90c2a 0x13042a580b5003a)) (q (w 0xe644428535073e 0x2a8c27284e307b6 0x1dd43d087330e82 0x157c4af89571396) (w 0x220c57f8ab31112 0x223c64c8237108e 0xe662d1888b08f2 0x1044210c5350b39))) (q (q (w 0xf3c14685730b7e 0x298e20d859c8e4b 0xa342a78aff8822 0x137c6178ab3079e) (w 0x8dc1cc887f1932 0x74c31c4c9b8b46 0x326c64ecabd0b0a 0x2acc61783cf0e4a)) (q (w 0x168c26f839910fe 0x1ed21cccc99046e 0x255c3a084790a1e 0x1c961cc888b0b46) (w 0xe643dac3cf1399 0x32642d184df185e 0x266a64dc72510fe 0x2ea45954c9f958e))))) (q (q (q (q (w 0x149428781911016 0x1d044e683c118e6 0x257c4ab86f50d1a 0xbe444585a309be) (w 0x8dc392887f0ca2 0xe6464d8c9f1112 0x17cc32c43999932 0x257c5d987a1183e)) (q (w 0x16a42d183e11116 0x15cc1cc88871112 0x223c64c82371566 0xe7c617887e8be7) (w 0x169c60d8725872e 0x2a8c3b48ac70b1e 0x14a44e58b271766 0x137c44785f3110a))) (q (q (w 0xe6444383e11116 0x27342f9cc990b46 0x14cc61982370af2 0x16ea595c2370732) (w 0x174c11f81fb0e02 0x163c2ca83c90816 0x2a8c3b484270a8e 0x255c4e58b270e3e)) (q (w 0x2cac44285290e4a 0xf8464c85f30caa 0x18f44418399110e 0x222c2d184df046e) (w 0x161e23b85868733 0x32022d1c47918dd 0x1edc2d145f3958e 0x1c0621e85ea8b47)))) (q (q (q (w 0xcd619a83cf0989 0x2eda392c6271929 0x125c30547b796ea 0xb9c19c82b09657) (w 0x5f25d4c2c50196 0x105c1ca4bb381d6 0x189c15386069837 0xb246278c1e98df)) (q (w 0x11c45974c4f910e 0xe5c1cf8bf89903 0x6b403380a697f3 0x24bc5e48a210072) (w 0x3212053c26f0632 0x24be2f385ed0b82 0x1452642c5c90cc5 0x180a5f9c52517e6))) (q (q (w 0x2fcc2ef4ba19742 0x326426f895f0eea 0x8f41e9855f071e 0x2f744054bf38732) (w 0x14940c884fb17bb 0xf4c4478bf31102 0xe6411e864f05f2 0x6c428a4c95846e)) (q (w 0x6c45ee4c9b8a4a 0x110c3e285250322 0x223c32782f9192a 0x8dc1cc823d07a6) (w 0x110c64d87c497bb 0xe3c64c84df17e6 0x2fce1cc823d07a6 0x18345f988491101)))))) (q (q (q (q (q (w 0x30e2424c88f17ba 0x17fc3774bdd8a62 0x8f41c7841f098a 0x257c3d086590b4e) (w 0x1c725f9c3990c1a 0x14543e28191034e 0x2fcc1e68c9b0a4a 0x16a4443838f1932)) (q (w 0x18344af87a10cb2 0xe6411e88490c96 0x1a0238ec88f046e 0x1a643a784c101ce) (w 0x29c00c852d0fd2 0x220c2ef854b0a8e 0x1bc1e0884710f6 0x39e0c8837e814f))) (q (q (w 0x39c2928a6916c1 0x10ac1f180a70baa 0x1c7443f8bf9084e 0x16a44438c29110a) (w 0x196432e85a70b66 0x1c7c39987411546 0x272c37a87750f42 0x107c440895f12ae)) (q (w 0x189c306888f0be2 0x212432882f90c96 0x29e11b8399047a 0x56c405834f10f1) (w 0x1cec27984fb0ebe 0x3d44be471d8922 0x1ad40f086830572 0x151c2a685650032)))) (q (q (q (w 0x1b2436188850a5a 0x124388871518b6 0x109c21583eb07b6 0x221c38e887f17f2) (w 0x19742d985b50b52 0x1e8438f8aa30cb2 0x137c4af89571396 0x211c43d8883014e)) (q (w 0x18342e8888f0be2 0x212432882f90c96 0x1492053c2370732 0x1e8432c85d701ce) (w 0x1834447895f0dea 0x212432882f90c96 0x29e053843d046e 0x1732073c5311865))) (q (q (w 0x192c3288627125e 0x29c4448ac70afa 0xe6411e838f1932 0x11c43e140a7846e) (w 0x2204287880b066a 0xe64311864b09f2 0x19f219ac0a7046e 0xd440fb852d0d72)) (q (w 0xdfc2a5854706aa 0x272c37a8aa306f6 0xcd443f839f12be 0x157c2f888471106) (w 0x15e4442864f05f2 0x143c40585250322 0x8f4311864b07a6 0x162c05382370732))))) (q (q (q (q (w 0x15e427c8881189e 0x8f405386230c96 0x21a2053c2370732 0xd3c5f1423787b6) (w 0xe661d98554866b 0x159603789951755 0x8c22ebc3ef0729 0x14a42a346c3849e)) (q (w 0x10cc4e38397110a 0x1c56319864e8d93 0x9ee13d86b30d9d 0x1b3e1da89730999) (w 0x1c761c8862f1579 0x1b8a255c4ab0729 0x192a371c0830102 0x9dc342473b98f6))) (q (q (w 0x1f0e25783948ebf 0x2e523e2c3f71585 0x9c09448479442 0x30ba424c3bf0062) (w 0x10da434c391074e 0xea4219405580aa 0x25ce1f78c749107 0x1d7a387c38d0e1d)) (q (w 0x7742a4475f84e6 0x3ec0c049958ad2 0x2d8615b82a094d3 0x13925f1c54f0c95) (w 0xf3c2194bf39812 0x30a61fd843697f3 0x30ce24a810f0991 0x13ca627c6250c05)))) (q (q (q (w 0x251a62dc49702b2 0x1144532494787de 0x115c2be85cc94cb 0x115c5564c75872a) (w 0x31ee24a84c8955b 0x2e42073c57301cd 0x189c4974b91871e 0x14da497c64b0ca2)) (q (w 0x82c2f64c95818e 0x32861648ae69937 0xecc4e38baf0871 0x328e07d8942975f) (w 0xe3c652c3a71761 0x2abc2098936994f 0x32a63068606926f 0xa7a4b0c9610c8d))) (q (q (w 0xf242a34cab8da6 0x32be14c8a78995b 0x2d4a658c21d0b29 0x32ce1d984cd0192) (w 0x32d62bd83190ca1 0x20aa63cc3a918f1 0x4b42b2817f02aa 0xc541b7456580de)) (q (w 0x32e61d58438996f 0x149265dc4790975 0x21f464c8cbd82c6 0x33060d88cbf814e) (w 0x330e1d384950989 0x2cfe0768479167d 0x269a603cc0710fd 0x27e426049a792be)))))))) (q (q (q (q (q (q (q (w 0x2a4456d49f989c6 0x16644c3833c95b7 0x2b6c2e685e707f6 0x27e423c888b06c6) (w 0x21fc076877310f2 0xe5c1d383cf0756 0x58c21b843907b6 0xa34053887d1932)) (q (w 0x1b3c50948798fd2 0x21e40378c07074e 0x69c0d7882b0fd2 0x32fc0c8816b02da) (w 0x143427d828d1102 0x29c43e8c9902c6 0x1e44446416b9982 0x16744438c590d92))) (q (q (w 0x272c5938aa313ce 0x14d420d888f1112 0x145420889c70be2 0x21f464c816302d6) (w 0x17c4210416d814e 0x21f464c8163138e 0x2c6c3644421814e 0x179c2af8421110e)) (q (w 0x1454208841b02da 0x21f464c816302d6 0x26dc198416d814e 0x2acc2a7859c8843) (w 0x22245e98b9f111a 0x2cdc219841b0be2 0x58c28a8411071e 0x2884053887d1932)))) (q (q (q (w 0x5b4405888f197e 0x306444646c982d6 0x2cdc3648c7d0bd6 0xe3c20d841102da) (w 0x58c65f81910a2a 0x202c053887d1932 0x5b644785f102d6 0x2e22364c86d1119)) (q (w 0x2ac403780e30312 0x58c1d384390866 0x644053887d1932 0x133a3c8c4f7051a) (w 0x5ac40585350f8a 0x5b4053887d0be2 0x1ec4364486d911e 0x13dc14685f110da))) (q (q (w 0x211a364c16d1932 0x1ec62f685a704de 0x211e447857d0bce 0x6a437f87971779) (w 0x19644a287ab0f4e 0x17b42d385a50146 0xea41e78c3d0a6a 0xfdc5b58433086e)) (q (w 0x6442f88c9902c6 0x12d4320486d8c1e 0xc7c3cb85470bee 0x157c29489cb1546) (w 0x221c5248b0b110a 0x211c446860f10da 0xa34364879110fe 0x5b4292819109ee))))) (q (q (q (q (w 0x29c43e8c9902c6 0x14520b6c88f02d6 0x8f41c7816b1932 0x1e44364c16d1116) (w 0x21f464c81630a4a 0x15942794791814e 0x199c32586b10bfe 0x2fc42198437079e)) (q (w 0x14940c8838f07ee 0x8f43648c9902c6 0x5b444580a710fa 0x5ac405888f099e) (w 0x149c5768b548acb 0x8f41c78bd717e2 0x32640b6888b0d92 0x1e4443f80a710fa))) (q (q (w 0x223c2678565111a 0x31d2267c16b1016 0x15961c7857d125e 0x10cc1e787b11879) (w 0x6444478c9902c6 0x29241648b8a8f23 0x15943c883f709da 0x1b2411e816b099e)) (q (w 0x58c292816d1116 0x5ae053887d1932 0x5b624883a70989 0x179c267c6610c95) (w 0x1b264e6857d0acb 0x10dc037818d1755 0x64454a84e707b6 0x58c287880b0a4a)))) (q (q (q (w 0x5ac053887d1932 0x199c4ab86b10e82 0x29e0b584f91102 0x194a0b5c6310c9d) (w 0x1ebc05347918c62 0x29c33988888f5f 0x29c36488288f63 0x1ec44fa87b10f5e)) (q (w 0x186460240a78f5e 0x4f427247af8c36 0x211e29889708f63 0x21b631d81d50b9d) (w 0xbe01780c9037d 0x229243cc3b50999 0x14c42d24885861a 0x22265ad852e910f))) (q (q (w 0x197a497c359114d 0x15b46024945869e 0x1a2c5504a218ad6 0x4fc0a186828d17) (w 0xc241a9837a952b 0xdec160865c9563 0x5143404adb86a6 0x14241ca4aed8282)) (q (w 0xc1c1bd4b1b8a1a 0x344264b558682 0x24bc4064b5b801e 0x1eaa497c50d0a16) (w 0x32c303494b9296 0x2d6e0048b5a8197 0x10ea5c4c2630ab5 0x11e44fd4b9f8116)))))) (q (q (q (q (q (w 0x7942ab49fb9976 0x1c062d387009757 0x10025dec0910871 0x2f4e2d2859f0826) (w 0x2a4056820d161d 0x7ce10481f2961f 0x2f5e622853117dd 0x2fbe42689871655)) (q (w 0x301e15386270c09 0x17aa56acad51619 0x146c0bf425184a2 0x20c21c4c19826a) (w 0x9942f54cbf876a 0x331614c85f89983 0x1c4264ecc9d1565 0x169c2ee4cc78d6a))) (q (q (w 0x17dc36c82e28bbb 0x131401784cc9993 0x74413e8a329997 0x199417f8a789467) (w 0xbfc5794a79868a 0x33364ec837e95e7 0x306a667c0c70385 0xac260dc4f30952)) (q (w 0x182c3018cd18596 0x28e651c843899a7 0x182a4ecc9d906f5 0xb2c3054cd58922) (w 0x182a66bc4910c06 0x335e2488cd70562 0x322a579c66515e5 0x2762345c2790d16)))) (q (q (q (w 0x323a4ecc66514be 0xbfc6664c8f83aa 0x157410481ee999b 0xecc2664cd98aaa) (w 0xd140d1837c99b7 0x337e06c812699bb 0x28da670c1a5129d 0xf4c3284ce3811a)) (q (w 0x1694361859c99cb 0x339e1d9855c8d87 0x10dc674c3cd1835 0xeb41ca4ceb8876) (w 0x33be29485f699db 0x1682678c2990bf5 0x2f142ed4cf38b4e 0x1944327855f0c1a))) (q (q (w 0xe0c38783a4978b 0x17ee3c085fa8e1f 0x295267ac29905bd 0x214267bc3890a72) (w 0xf3c2664cf9868e 0x2bc4166831a99f7 0xb42ae4cfd8c9e 0x263c652402b8056)) (q (w 0x8646794cff871e 0x259626b896499e7 0x29fa525ca4b0cb5 0xf3c21c4a7f8756) (w 0x155a680c4570b9a 0x3bc6664d038ae6 0x58a682c1a50cca 0x34262928d078a12))))) (q (q (q (q (w 0x1122685c45d0a49 0x24021c6c38d0e42 0x2732224c8fd0c1e 0xa6453c47218752) (w 0x2a3e3328a8e94f3 0x193a686c3cf077d 0x25345394d0f895e 0x199418684d706fe)) (q (w 0x26c41b68ad6929b 0x4e406a816695af 0x4e629485f881ab 0x198a688c57d0bcd) (w 0xb145b685c506ba 0x33c3278af10a6e 0x344e31186050c06 0x34562cf84130b49))) (q (q (w 0x10aa68bca15014d 0x110c2ef4d19873e 0x12f607d84bc9a37 0x22ac41981331025) (w 0x20fc099881e9a3b 0x17042cf4d1f916e 0x167c1b286909a43 0xb145b68537044e)) (q (w 0x180c0678af10c9e 0x3ec58346918c0a 0xd9c1b28d16960f 0x33c29b8ba117e2) (w 0x2492691c6050c06 0x349e3368d258ce6 0x33ec18d81210a49 0x1a441c88d2307a6)))) (q (q (q (w 0x89c6908d131a2a 0x193c1628b6d0a6e 0x180c067864b15e2 0x2a0433346918c0a) (w 0x1a043664a81868e 0x243a24d23843e 0x12a424d4d29801a 0x1bca277c4ef1a57)) (q (w 0x34b60078009001a 0xd640d183811525 0x292e52586428703 0x34be3028b8d1319) (w 0x1572698c03d0249 0x14c42ab4d338a62 0x18de25786369a6b 0x167a519c5c91465))) (q (q (w 0x17b269bc2250b8a 0x16f42f44d39958e 0x34f61f084269a77 0xc6a69fc3e10851) (w 0x122c1ca4d4195e2 0x2a1e54388de8917 0x350e3ef860f0fb5 0x198a6a2cacb0a29)) (q (w 0x14a444e4d478c46 0xf8c1ee86989a93 0x172e20d85ca9a97 0x16925e9c22b17a5) (w 0x18345e54d4d8456 0xe3c1c885149797 0x172e2e586629a9f 0x35462648b65022d))))))) (q (q (q (q (q (q (w 0x118e23184690729 0x34826a9c24f1a59 0x19ac32c4d55844a 0x35662b085da9aaf) (w 0x155c2aa83cd1461 0xa146964d5b8b02 0x180429a42858506 0x357601c81248c03)) (q (w 0x29261c88ac71491 0x192a6afc5730bd1 0x82c3294d618c62 0x15fc2f385ed0cc2) (w 0x27fe2e8865513fe 0x198a64dc57f1935 0x280c6b04d638b7a 0x139a4ffc9ff1a5a))) (q (q (w 0x11ac1ca4d6187c2 0x359e30687a89acb 0x126c61780070779 0x19ac2d48b18877b) (w 0x1a445b986049633 0x2ddc3484d698b2e 0x2c3614b778a62 0x35ae0f381e50562)) (q (w 0x182c3138b631a5a 0x34b26b6c5310c06 0x106c6224d6f96ea 0x35ac2ab4d7187de) (w 0x93c5b18d2d0aee 0x14c462285a517ae 0x35ce57383949ad7 0x35c629883a91ae2)))) (q (q (q (w 0x31746bac4c90775 0x14c4696823103ca 0x35d26bbc05d1ae2 0x7441128bb7079e) (w 0xaa415680c71aee 0x35c42988007019e 0x35c42cc8c5e9aeb 0x35e61f98d729aef)) (q (w 0x35d437983b11aee 0x35e26bac05d0a62 0x261c1d88c5f0a62 0x1742cc8d711aea) (w 0xeec00384989aeb 0xee424a86f29aef 0xe541f98d769af3 0x1bbc24b86f29af7))) (q (q (w 0x35e46bd838f0762 0x1746ba860b171a 0x35d66b885310b32 0x35f624b83fd0de5) (w 0x794415434b8696 0x2e2c16585c51a5a 0x31741a586030c16 0x35c41c883ad0762)) (q (w 0x14c46ba8d150b3e 0x14c46ba8d151ae6 0x180c3168d6a9aeb 0xe4c5c684891892) (w 0x8b44154d6b8a62 0x35fe2988d750b4a 0x35e46b58c871715 0x35d462285310772))))) (q (q (q (q (w 0x35dc2e18b8a8773 0x2b9a643c531072a 0xee46438d6b8a62 0x35d46228d711afe) (w 0x18b431481e8990f 0x35de1c9848d0c06 0x1c4426884d50e09 0x1c5c39583eb0976)) (q (w 0x1efc22185d90eea 0x19bc10784710156 0x170c41f85891716 0x1014628841d0832) (w 0xac0138d77072a 0x27545bf83bb0abe 0x162c41c8831106a 0x210c6b88833072e))) (q (q (w 0x1694622824f0b4e 0x321c26f85311aea 0x2a7c02c83b88057 0x35d42d28c870056) (w 0x19845c5402b8a62 0x1b521dcc4970c06 0x30c09487e309ae 0xabc3058471005e)) (q (w 0x79c0f2882d0d86 0x20fc696866f040e 0x311412785bd0c56 0x79630685310b4a) (w 0x20b40f583630d85 0x4a43f184d70daa 0x19a4238802f0186 0x7944228b8b131a)))) (q (q (q (w 0x1bcc1dc8ba10c1a 0x317441a89d51afe 0xe441d683b107a2 0x210c6ba8c450056) (w 0x35ba015cd710a62 0xd2c62285a5049e 0x35c4298838f0762 0x79601586270c4a)) (q (w 0x3454622857b1aa5 0x7941ca8d7b16fe 0x18946b885311af2 0x35b20f2c02b0c4e) (w 0x34b42bd85570066 0xac2988c45049e 0xcc15686f28763 0xec21dcc557176e))) (q (q (w 0x18941ca8d150822 0xec6298802b0c4e 0x257c2d387a10cb1 0x89441f859f0cd6) (w 0x14c40e883b91aaa 0x15e41d689d51ade 0x189c0f2860b0762 0xac6b885310c1a)) (q (w 0xa9434841e5908a 0xee629883b18c0a 0x18140678b730561 0x1a4220cc5310c06) (w 0x18141dc84190556 0x796015853103ca 0x34b42e2899713e5 0x344c30282a516f2)))))) (q (q (q (q (w 0x16921dcc5310c46 0x794114859f1ad2 0x1066298802b0772 0x15e462e82e90ca1) (w 0x345420c8625072a 0xa945bc8d2d0452 0x14c401583b903ca 0x12ee1b287b68833)) (q (w 0x2d8c68a83950af2 0x14c431286270562 0xee40f2800b000a 0x106434884190056) (w 0xd2a20cc02b0a62 0x169468a8395075a 0xee40f280051ae2 0x10645c6860b0056))) (q (q (w 0x8a46b7434b8a62 0x106430286270696 0x14c401583b903ca 0x16fc2ba83948057) (w 0x16241c78bd683cb 0x189c1a5c62b03ca 0x34b41528605171a 0x8b41148c4519b2)) (q (w 0x1574104800500ba 0x106601589510a62 0x8c406781ed0de5 0x189c60386030c0a) (w 0x1bcc0f682308af7 0x180c30280cf054e 0xa9c316834a854f 0x93c2cc8d2d0af6)))) (q (q (q (w 0x2544298855d0412 0x8c21a5c4190056 0x190a36ac1eb06c6 0x138c39e87970602) (w 0x35f424a88371362 0x20b441581ed0de6 0x211423886690daa 0x1834316862b1716)) (q (w 0x7542bd82a71086 0x25442af85310aba 0x31141ed84190056 0x89441542a78696) (w 0x157410482a71a5a 0xa9e01589510a62 0x1efa1a5c78f0c3d 0x176413784430156))) (q (q (w 0x14644af87750bb6 0xfec02888371066 0x7b43798d7d14de 0xf5c31586031056) (w 0x1624696866f07a6 0x16f42e28843107e 0x1574104855f0772 0x169c2d2802b12a2)) (w 0x14629882a70b3e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(21,8966176092742223118366),(23,116009685147786),(40,76473524266718034771722270),(42,936862535503929483),(58,100949106390483070995275783),(83,1425502),(96,116560246309013),(101,1099011913835307155),(106,85837090770293658317168659),(115,9187573055923731357870),(156,13651113095330943262770),(169,8966104026352293486731),(176,981886983952629915),(177,14228791503),(181,139104932528309),(182,1094495120404373705),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(235,194621209362531),(240,1324087979945549830),(241,1324114368224616454),(242,8892398125847945208020),(244,623993417178057513059625566343),(247,819750800968704134),(248,1035923583082487942),(249,1049465169229701254),(253,7302553858654636807934968194465862),(257,127243279689435022388150280),(271,1342104577746755594),(272,1342130966025822218),(280,837765199746654346),(281,1053937981860438154),(282,1053944578930204810),(283,114363101438023),(286,16309092526),(296,1085497266528559277),(300,129206173802669),(317,277328793864097631546246447120),(322,8892141388778314014750),(325,131953275027600),(326,112163609231488),(328,16616688732438838669006218255830958086),(335,11289668611578937106450),(336,282280554095039643588122443794),(337,11289920815357093109778),(339,8966176092740344070174),(344,837769598330101906),(345,1089973376620322962),(346,1414199006430904346),(356,15705358563),(391,614054529363309102598229131288),(398,136351858475160),(399,3449203),(409,4722789853673566847002),(410,63145348290971402350547985950191345693),(413,576512435457507354),(421,15053101674829869383732),(448,316950433158366384143919718417),(454,277328795044833386145847509058),(460,1044962122311327951),(466,12027664488512367419398),(472,9187577560622870315189),(478,599232500292500700848365093064),(500,12175256455500821782538),(501,6775141880085588885621298107613254),(518,68457777383735339923533166140278956061),(522,62871706699349633019265160),(528,1562782060006162458),(548,9298249004114326233178),(549,247613398288011824690650169360),(561,14228791441),(576,12470404365078758055954),(577,2312442308819152052944432278290450),(578,12470512453668838203410),(581,968389932053233811),(594,11326598117525976858630),(597,134704336044232),(605,9187523510829667803318),(606,103366625961301253300871199),(615,139104932962536),(631,133055068201106),(640,16980336840),(641,14698479773),(649,16980181149),(661,194620672491619),(662,194621209395299),(663,1441220604195176496),(665,16242262243),(666,16242229475),(667,837771247731761298),(684,1044962122311188519),(689,4722789871267900514333),(690,1139547611097530576),(691,20106703344301110340738612848971055138),(695,2271889873848535090615370251567138),(696,13282196226605859799080),(707,2332724719933924086383570313297926),(721,316947410474823938545774420047),(731,13429734148749316948012),(732,2515288693821595256373964144181282),(733,13429788193594314162220),(741,9335151511563211866284),(742,9298244509318241714380),(747,1058462474557808840),(750,13577871061738244931632),(761,1085496718383546573),(765,1878064824006098994),(768,134705611301043),(782,13724918087124272185396),(783,13724936101522781667380),(784,13724936103172250435636),(795,136355885498548),(819,28992077918),(826,14351864145614343323654),(827,8486466158039661658246),(828,14499438098204019736582),(829,14647012050793696149510),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,69521130771167260804972683),(836,3449143),(837,316950433158366397338797473809),(838,3514655),(839,3547451),(840,9187577560622870315190),(841,2269453),(844,2028466291749516060052333485178886),(848,3416349),(849,3514653),(850,3547421),(851,986403780672577675),(855,38689574254288305488388125),(856,3547423),(857,14499591230488700059682),(858,14647165183078376472610),(859,14794739135668052885538),(860,3187043),(861,3187015),(862,139104933011640),(863,3186983),(865,8670987639222433071242),(867,247605539200120032794440384522),(868,139104932995280),(871,118211460325511),(872,1396182408629731366),(874,8523220015355098620042),(875,3383607),(876,3039543),(877,3121473),(878,1121529911972372658),(879,1292563883072208918),(880,3547447),(881,932340790176391311),(882,3383611),(883,4722789854223926706202),(887,8707921672962785788108),(889,711649014735487006),(894,316941061880069820791631560718),(895,3547457),(896,132502963200081),(897,1612413468148555846),(898,14647165200672710262850),(899,3285347),(900,14942313105852063088706),(901,15052993570294320398402),(902,3318091),(903,247614002861602096447494873094),(905,1035908187906162790),(906,136903493353653),(910,1139547611030405333),(911,3514703),(912,139103724757191),(914,136905506611381),(916,12507189738243388162054),(917,3383639),(919,4746653365566915466453483746058440),(921,3514711),(924,316950432973840415855403941948),(925,138555177189608),(928,3514715),(930,1089951383434608754),(931,1080944184179867760),(932,702641815480746012),(933,1116972981198831736),(934,1053922586415644778),(937,11437373169657520209951),(939,86441553801698162977775641),(940,9187573055373639852232),(943,15089945614031377539106),(944,10551929453568162258970),(947,3383659),(948,3416427),(949,32342381659918175750930474),(950,1049465722005807314),(953,3357640720225304567830),(955,3121521),(956,1666447868389384242),(957,576512433108418592),(959,3121523),(960,3416435),(961,3039547),(968,1139547610493157557),(971,3449209),(972,4722762847470307696671),(974,14161633480),(975,9335137998015014060238),(977,4722929494952654913596),(978,122408203798455938494070850),(980,576529479565557820),(982,12765570287404728147999),(983,20771641895413477735266988153133924386),(984,12765570287405265018909),(985,1711502557166149692),(986,16980451527),(988,11584825526706189361181),(993,16443343048),(994,9298240006267967594703),(1011,684627416971264024),(1028,5132048865549338324706838818947273),(1044,16644423809),(1059,74962367014719950362837190),(1060,69521130735134064464044180),(1062,819735405792378934),(1064,837749804301860922),(1066,927821796849270862),(1068,963869287847886934),(1070,981864992377716826),(1072,1414162721943052317),(1074,826976288808761382545797021775),(1076,1089990971021189321),(1078,76171477324296063951732940),(1080,2842959),(1082,1135006073687965820),(1084,118211392749703),(1089,1040445877025063113),(1090,1116992766971658265),(1091,1094503917571096746),(1092,4722929484504072912944),(1174,133605361377478),(1175,112712156160054),(1176,196819561537603),(1177,196819561537571),(1178,113813011112078),(1179,623996742093032377856596467912),(1180,3383655),(1181,3383583),(1182,2629919),(1183,11843233051280771596310),(1184,576512433376854048),(1185,10551947470165694996502),(1186,14020102025498287628317),(1187,1058459725644046478),(1188,932357836364963985),(1189,1715941830530826272),(1190,299615645461923308780518637593),(1191,11806425166162566578193),(1192,1094503917638443206),(1193,38690090862213657397018712),(1194,8486484160886587252763),(1195,28723642462),(1196,23287824478),(1197,38689094571355955815202833),(1198,4722789838828884639758),(1199,27717009502),(1200,4722911475605470642232),(1201,3088695),(1202,13872528070710125060121),(1203,11585118278274758623261),(1204,2028448957264014187371642338213922),(1205,4722911482202540408888),(1206,3481959),(1207,1914086473058533414),(1208,9150666051479267770566),(1209,1085496717980852429),(1210,3023135),(1211,116562259992721),(1212,38689094625413994817773582),(1213,9039999100585275711690),(1214,4722789852024635015190),(1215,1080949679992578107),(1216,792347517355773034457127649312),(1217,118210788794503),(1218,86441664500191847218667534),(1219,1094477525801844870),(1220,113812742217870),(1221,623996742093032377856596476104),(1222,1135043461982617785),(1223,118211527385238),(1224,316946806196426614562297086022),(1225,72846340956976084891861126),(1226,13208413748962376736809),(1227,139104596893867),(1228,2629947),(1229,1139543212648366288),(1230,1139543212648317130),(1231,316941062027643773381307973646),(1232,16174932128),(1233,136905574195401),(1234,963850593868234838),(1235,38690090848697360352739384),(1236,3481935),(1237,138549069357086),(1238,16174882976),(1239,316950433158366405584396484637),(1240,119861130018911),(1241,69521315265630145689002184),(1242,3383643),(1243,2842939),(1244,3416379),(1245,2580767),(1246,3121499),(1247,1134987379708313724),(1248,116562259992780),(1249,16980254927),(1250,16980238496),(1251,1040449725382910154),(1252,14698553551),(1253,28186771550),(1254,2072776),(1255,1139530563230318670),(1256,119861130412127),(1257,1135024764445753439),(1258,117661569892447),(1259,2629943),(1260,614064202171845592480181649430),(1261,3449175),(1262,2810143),(1263,2596457948433337590067419230625852),(1264,2547999),(1265,1117010367546572857),(1266,108207347069405839422177310),(1267,3416445),(1268,819743101433790518),(1269,14315123807345938333762),(1270,120410952876179),(1271,1062978718233223343),(1272,1139547611231699122),(1273,1094504467595583658),(1274,16980517073),(1275,3416411),(1276,28413114460223453268590614),(1277,34760085711682396609888282),(1278,1134993976173994014),(1279,9335174030106943537182),(1280,136350046101534),(1281,139104932995305),(1282,139104932995256),(1283,968388282987126926),(1284,136353804197974),(1285,139104933011688),(1286,9187528005075795230806),(1287,7932928698149116207240),(1288,117659422408799),(1289,62871780463815627174445190),(1290,113261375897695),(1291,8486484121853924925523),(1292,138548934582331),(1293,4722888963654916227154),(1294,1035930179346415677),(1295,1089973374874959933),(1296,20771641885508748347590385332159676450),(1297,1117012564959494239),(1298,13208413754460270542886),(1299,1117005967889727583),(1300,1117010365936238687),(1301,8633787858466026315806),(1302,8929278060856559296542),(1303,118211795402899),(1304,132505111175335),(1305,9335169526511208620205),(1306,3481969),(1307,1040445877024571527),(1308,70730204160228680669446282),(1309,3383667),(1310,9298244509318241452204),(1311,833263249520951440),(1312,4722929496598767927328),(1313,1445725857519665212),(1314,3121515),(1315,37782916841616125547069500),(1316,1135039612953878729),(1317,316950433453554850310979551288),(1318,38690238458685894813351992),(1319,1445688469694595098),(1320,579425459663930110651060027592),(1321,1117012568180719711),(1322,2028404384168011861222355525255174),(1323,9298275992726473170974),(1324,132505110683697),(1325,1117021357562339383),(1326,13651153631026661179442),(1327,136349642858551),(1328,37782437010074333683646490),(1329,129207784546506),(1330,132505379938511),(1331,14020102025499160502332),(1332,86441664482175249685929998),(1333,14020592919508079771708),(1334,1058466322848465038),(1336,11806492734450561318944),(1337,113643491664804369251631160),(1338,1139543212648317098),(1339,13651108582383788974135),(1340,284754923200816826941062717462),(1341,3481963),(1342,11585073225236054728730),(1343,1085481323139809415),(1344,4722929484504072863786),(1345,1085497268072218825),(1346,132505110683753),(1347,9298248997517256466510),(1348,14698537120),(1349,2028466290842674116885172300431366),(1350,1058466323049865370),(1351,113643491624267574021652505),(1352,131953073455153),(1353,14020102025498623565884),(1354,123615100291544634567647238),(1355,13959946383),(1356,118211393167510),(1357,14161641672),(1358,118211393192086),(1359,1094495120404332698),(1360,111225898334040836727767088),(1361,3449191),(1362,1040449725315760270),(1363,968390482010407111),(1364,14698578120),(1365,936862535503962271),(1366,1085485721589465289),(1367,9150670557827942711496),(1368,11806492736654013800480),(1369,1135044011537268948),(1370,1794248),(1371,936862535503847583),(1372,16711614569),(1373,833265998635532440),(1374,1121530463741853896),(1375,132505044336838),(1376,1855553423610314812),(1377,1135039063265132746),(1378,14430150806),(1379,16174973137),(1380,981897980679020598),(1381,1679520),(1382,1053959974374162527),(1383,963883579619401744),(1384,117661570023519),(1385,1080981572138434655),(1386,896342341883292443312474710090),(1387,14631485535),(1388,981902376712265752),(1389,14020966718277151006752),(1390,1950089428668399638),(1391,38689795660247137687830560),(1392,1080983771698561119),(1393,7637843847213575487627),(1394,133605361377430),(1395,16309305557),(1396,133605831172309),(1397,1058466322915647686),(1398,122407096840658888262115334),(1399,136905573867689),(1400,16712106153),(1401,28714017582901922745229334),(1402,120410617782426),(1403,10551929440923711389721),(1404,2842911),(1405,38690238458685344117882936),(1406,837771247530205330),(1407,15772434637),(1408,517282369436115811950656172815412319715362),(1409,127007620407462),(1410,1099011915513651410),(1411,232759023588511171590498803726),(1412,1441220603993653277),(1413,1135039612953886928),(1414,13356005721448725102666),(1415,62871485144761566481203340),(1416,109413823348873),(1417,1121528813870252208),(1418,86441553801710807428620317),(1419,28455207006),(1420,4612194984016132948048),(1421,1638557),(1422,7626978365443625776623451535310873),(1423,104576031423285595509874717),(1424,32342381659918175750971434),(1425,86441664356061815668711446),(1426,5756068777307792465944),(1427,27918336094),(1428,35063091961365645899743306),(1429,1094498968963268755),(1430,1139539913509298381),(1431,1035946125889749192),(1432,133604756594739),(1433,4722789838828884672534),(1434,1292563883072307222),(1435,8486466158589753508040),(1436,38689094571355955815170065),(1437,136904768413865),(1438,113643749955257345633656881),(1439,2332709864653637165266163386753038),(1440,1121530463809020113),(1441,1085494518957400233),(1442,316950433453554853060027416670),(1443,38689094625413994817773590),(1444,4722789854223926640666),(1445,25569525854),(1446,576529479565672542),(1447,1135044011537080521),(1448,1950127361886519325),(1449,127008023134415),(1450,11806492700365566509081),(1451,1121528814205984976),(1452,86441664446133808216096785),(1453,819754099772031030),(1454,1445725857519599676),(1455,14429085719),(1456,282280554205729115229634494482),(1458,14430126215),(1459,15906537672),(1460,136905573720217),(1461,114363102478471),(1462,810746350761476242),(1463,76171182131347189529133243),(1464,13208413754460270772294),(1466,136904701657257),(1467,9187577560622870356153),(1469,119861130453138),(1470,1661898639633449068),(1471,8560329705974331457736),(1472,1040455772629418119),(1473,136905574195431),(1474,1950129011422593056),(1475,262473513392650549699564290058),(1476,1044962120431968431),(1477,9298276039463033012434),(1478,133605831123122),(1479,118210788843655),(1480,8671005660219488985293),(1481,8671005660219757420744),(1482,4722929492200721350688),(1483,1121528264047263861),(1484,1139547611097555113),(1485,11806492700365767835677),(1486,96718788480621196274278425),(1487,932356186829086859),(1488,9003105606939157643476),(1489,132505111470256),(1490,76473708761179823231574216),(1491,13577380161132188794897),(1492,12416606363),(1493,1044962122311000233),(1494,2170475350252355934763081817276495),(1495,70730683825120790760251596),(1496,8634058125577939419334),(1497,86441664338047417159204889),(1498,123617277192007761833295906),(1499,8560329705972183711912),(1500,1121529914053157077),(1501,1094501717474189519),(1502,936862535235526815),(1503,1711438235534458909),(1504,76171477315273469722001586),(1505,133604757094499),(1506,616549754874751144794522091568),(1507,596758433233332617564521955360),(1508,98967724851368),(1509,133602609111123),(1510,134156726722611),(1511,127006881423399),(1512,2454453842596057850413397265711122),(1513,71032730812578761746538634),(1514,9298280541963685781712),(1515,76171292834334579537576138),(1516,38690238436163495139737629),(1517,13577380161131920351249),(1518,9187573052624927908041),(1519,576512433376919584),(1520,132505111232621),(1521,1121530463137849543),(1522,1292603465826500640),(1523,129207784521837),(1524,4722929496597962424349),(1525,38690238458685341030416413),(1526,16712106041),(1527,601707171482019217629267410998),(1528,76171182131347190535807180),(1529,12766115255396575436826),(1530,14430027799),(1531,11806492698715963465745),(1532,1049453076279804105),(1533,13318846477486608433158),(1534,76473450479738995181469900),(1535,2271899778577775247328590166507564),(1536,86441664446133808216064017),(1537,4722789853673969418269),(1538,20771479616325677961960456857401491490),(1540,14429634643),(1541,16711614581),(1542,114859759901063630058643488),(1543,4722929484504072847392),(1544,12765570287405264789533),(1545,38689795660247137419395104),(1546,13208337187768711700559),(1547,792354471631183309605473550368),(1548,10551947455322220896270),(1549,986403230916870298),(1550,4722789871267900284957),(1551,4722848419712927940687),(1552,14429085767),(1553,856755460423944311859510370378),(1554,118211594150041),(1555,1558361483170791515),(1556,1058460275534053515),(1557,1878071421747232876),(1558,14020102025498824941675),(1559,1089990971021230278),(1560,1089998118048161993),(1561,133605092679827),(1562,1085494518957547718),(1563,8966203116541158547657),(1564,1121523315976626377),(1565,76171477315286115515269330),(1566,132506990485703),(1567,132506990485680),(1568,118210788843673),(1569,1441249196128010272),(1570,1094504467595583690),(1571,7627107077052457967525339046019156),(1572,1139544311555875029),(1573,118210789040281),(1574,1139544311555596466),(1575,1121529913046376658),(1576,1085496717980950733),(1577,14429634631),(1578,127008023134409),(1579,111225898334040836526432333),(1580,114852675792889122835538027),(1581,1094495119531794579),(1582,127008761258150),(1583,8966180598543021719758),(1584,127008022642823),(1585,968390481809039495),(1586,9335137998014275797193),(1587,5132051339918259620950751416254652),(1588,1855553418979311648),(1589,136905574121529),(1590,11806479223655571611689),(1591,1121529911972421813),(1592,103367400751573946060759059),(1593,1089990971021205705),(1594,76171514199766512648708300),(1595,1121528814004502732),(1596,1121523315976560841),(1597,133605092409491),(1598,1135044011537342695),(1599,1135044011537342665),(1600,1035946125621264467),(1601,9298280542511964815540),(1602,1139544862318100653),(1604,11806492736649853075488),(1605,11806492736649853009952),(1606,828762947891413043),(1607,4219246331805963177450369021198472),(1608,2596381185873150654672487250575377),(1609,127008761233513),(1610,837771247731761303),(1611,797232803033186448),(1612,14295613568),(1613,1121528812326559913),(1614,76171514204273412018962632),(1615,1139543212648366292),(1616,133606368133333),(1617,86441553801713007995387935),(1618,70730204196260227071967433),(1619,8634058129426297249993),(1620,133604757094517),(1621,14757656497436332810258),(1622,13208332681419164295238),(1623,316947408888246302976126484502),(1624,13355924648406880313355),(1625,127008023109779),(1626,136904701190297),(1627,9187316319954551423129),(1628,936862535436583047),(1629,103367400751576146292432966),(1630,14228775072),(1631,968388282986668167),(1632,1085497266528444559),(1633,1094492920844198035),(1634,13651113095330338922551),(1635,12212194965348715659298),(1636,287236849347453308771902996502),(1637,118210788909194),(1638,38687655585709916623675414),(1639,98416425255046),(1640,1103484175502434450),(1641,8966135548799832473746),(1642,1094498968963571890),(1643,73450582456316567458594962),(1644,8523413684433464967302),(1645,127008023109782),(1646,11806492700365230940177),(1647,6789122481387425939603),(1648,11806425166162566520849),(1649,1040445877024710791),(1650,136903225057464),(1651,1040455773166624934),(1652,986403230916862106),(1653,986402131404865678),(1654,1040449725651321031),(1655,13651113095330943262802),(1656,13651113095329265180727),(1657,129206173147179),(1658,11437499272096421175334),(1659,245127845437653925773738852358),(1660,6862846396840845221949),(1661,128107534688406),(1662,1121530460318908568),(1663,8634058129426230091926),(1664,76171219020321291960393870),(1665,1121528813870399654),(1666,28715198197040638696038417),(1667,14027448477),(1668,13892845725),(1669,13892845713),(1670,1049465171377447046),(1671,16711852216),(1672,1121528814205796553),(1673,9335174031210683580598),(1674,129207784546474),(1675,13825851550),(1676,100949106390486919353589774),(1677,111225898279992691517685777),(1678,7600896314770914394139),(1679,8855274911783164182555),(1680,1085496717980573866),(1681,163425616233561760373040824326),(1682,138554572284028),(1683,16913399937),(1684,8929034874177625145458),(1685,133055538421906),(1686,810742502202261534),(1687,9298276039463032791218),(1688,495226796502223161188336926854),(1689,1094503917571063974),(1690,1094503917638443174),(1691,1139539913509036205),(1692,132506722140336),(1693,1139543212648366256),(1694,100949253964441708053258310),(1695,100949253964441708053258254),(1696,9187577528733475963032),(1697,9298248963432396005392),(1698,1135026967093182620),(1699,1139547611231781052),(1700,8486321992267675230262),(1701,2028466291749516073564784185065478),(1702,1058470170803527855),(1703,138553096478876),(1704,7933045807683017572498),(1706,1085496717980590253),(1707,1711436585663078508),(1708,111225898316026438285582384),(1709,1085494518957547689),(1710,7416311777694326096017),(1711,1121528814205984944),(1712,12765628835850292420634),(1713,1139544862318485692),(1714,1085484072456257681),(1715,1103452285839327292),(1717,133606435250389),(1721,133605831049416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7540f583650561 0xe4431d86051056 0x25442ae82090b12 0x34542e781d50056) (w 0x14c4153859f00a2 0x1442bc8d7280a3 0xa9c68a802b12a2 0x2b9c0f240518a62)) (q (w 0x167c015895100a2 0x2e32028c531054e 0x34840f28d2d0552 0xac4a8855d0412) (w 0x14429882a70b3e 0xe4431288468773 0x15ee2bc83948833 0x34b42e284191716))) (q (q (w 0x82406782a90c06 0x167c01589510aba 0x14429882a71a2a 0x171431d40518772) (w 0x18ac2e744199a5a 0xe542bc841903aa 0xee40288605171a 0x824153859f1a2a)) (q (w 0x14c401589510aba 0x14617a84cc8057 0x10da153c3f7086d 0xd821dcc45d010e) (w 0x2c5a1afc35f03aa 0x27e21b0c52912de 0x135c3f6441988f2 0xf4c2c4455d9176)))) (q (q (q (w 0x1c5e3bf865a8e23 0x1ede26283cf165d 0x3342423c10b1069 0x132430180c705e6) (w 0x21024b7cb8d0912 0xe3c6804a6f8056 0x2dce0c98bb296c7 0x2de626283cf0ca1)) (q (w 0x2ece1b1836b105d 0x34c147860d05a9 0x279c0b3832f0cba 0x301e1a786a11372) (w 0x13ba643c4b315ad 0x21c37140cd819a 0x1b8e3368c8a89df 0x2a823d6c51b0f59))) (q (q (w 0x3c5b64aa18cd6 0x322e22b8d1096db 0x2a4a533c66914cd 0x147c25e4a938cd6) (w 0x2c7e28c8b1e897b 0x3042432c51910c9 0x14845ac4c118a36 0x334628d898496b3)) (q (w 0x1d5a638c51f18e1 0x19a455847578326 0x29a628f8a689563 0x120a67bc1bd19ed) (w 0x14642d14483870e 0x1a2e339868a8b47 0x29e2680c1b91a45 0x19bc4a94a798342))))) (q (q (q (q (w 0x2bee3348afa92a7 0x26ca590c5191641 0x19a45f549b3871e 0x26be33589ae97d7) (w 0x3012520c66d1481 0x145c4fc4c058a7a 0x288629d8a2093f3 0x1eba56dc66d15b5)) (q (w 0x146c59f47af8a7a 0x159e29d8566967f 0xe0236ac6d505ed 0x14745d643818ce6) (w 0x2d163348b44975b 0x2f125e3c671178d 0x19c458e4bc58cd6 0x2540028096963b))) (q (q (w 0x25e3358c56812b 0x316262bc5171975 0x146460f4c598cde 0x20261c78808983f) (w 0x303a4fdc51713f5 0x19b45404c0f8cda 0xe0613c83809503 0x1f220cc5170831)) (q (w 0x181203ec67b0d2a 0x57228bcb8d0c76 0x34e20aec005000e 0xfdc1dc46958502) (w 0x348e1ac8a409977 0x14a42a44d53917a 0x35b61fb8cea9ad3 0xce019855303e5)))) (q (q (q (w 0x245a2a9c7510a59 0x2a4a6b7c8e3073e 0x31742c44d7193ce 0x15844954d738aae) (w 0x1741184d75922e 0x7826bbc59f0b3a 0x23453f4d798d82 0x23c04586f2811b)) (q (w 0x176e5be85da94ff 0x173e2cf8d150b9d 0x244e4898561124d 0x2df6477860f11e5) (w 0x19726bdc3e10b29 0xfa6becc11137a 0x10740354d7f87ae 0x360604380aa883b))) (q (q (w 0x17da423c8470fc5 0x18dc6424d8388f2 0x361627684c48c6f 0x71226cc4d90e1d) (w 0x1c3e004800d001e 0x24826c3c00f037d 0x1b1a6c4c9250c1e 0x1adc3784d8b8476)) (q (w 0x194e2af86528de3 0x2fe26c6c4af1939 0x190a5fcc58507a6 0x12443014d8f8ac2) (w 0x364e2488b649b23 0x4be098812f0d05 0x1a9a098c3591525 0x1ddc55046a787fa)))))) (q (q (q (q (q (w 0x28d455047779526 0x3656317864e9543 0x299a6cbc6b31af1 0x19726ccc6691696) (w 0x1d043d084e51796 0x196a5e5c95712be 0xe7c4194be197c2 0x36761fb8b369b37)) (q (w 0x2104015c02b1079 0x368614c82e09b3f 0xd1c14c87170bf1 0x17454f47178cda) (w 0x13b45a9405980b2 0x1fd41d989c90866 0x368e28f851b0fe6 0x2b626d2c36d0fd1))) (q (q (w 0x58c4e484a916a6 0x22465987e69b4f 0x369c67183b30872 0x10e2671cda30fc6) (w 0xe541d48a97952e 0x338c56c84f509ee 0x338e6d187e31b4e 0x147c3f180910fd1)) (q (w 0x9e45ca4da38fe6 0x1ff43dd85a906b2 0x14945b181910356 0x19941fb87fb1b46) (w 0x13d41ca84fb0fc2 0x1f8c27c880309ee 0x1fa25cac7f30a3e 0x147c3f18b951556)))) (q (q (q (w 0x13b42194b958fe6 0x2e546d1c3a7098a 0x2e5627b84f5072a 0x2a726d3c0810369) (w 0x6340c584370822 0x146c3f18ad90a4a 0x2b7a56ccb950fea 0x19940d1835904f2)) (q (w 0x1f84400856115bf 0x14243dd8803157a 0x11744e687fd095e 0x10f422a845b02c6) (w 0x2b6667187f915b2 0x1fc42908da50fc5 0x3c3f34ad995b2 0x1d325cac009001a))) (q (q (w 0x338e007800d0012 0x7024bcc07712f1 0x21526d2c00f0012 0x36a6007800d0012) (w 0x33446d5c133102d 0x51c6d54dad82fe 0x36be1f087729b57 0x1fca54dca9b16c9)) (q (w 0x13226d8c0fb01d6 0x51c4024db381c6 0x146c4194db5827a 0x4d44074db78a32) (w 0x1fac07688969b73 0x34fc44a4dbb9b62 0x340084d3f913e 0x3c00487129b7b))))) (q (q (q (q (w 0x3c6944dbf801a 0x370622f85ec9a53 0x24b26e1c3cf1259 0xfe43db4dc5879a) (w 0x181c2a780c70386 0x12bc5738d93125a 0x2b9454f8dc3072a 0x2c5a57ac49115ea)) (q (w 0x3ec1714dc78cd6 0x372e0998b729b93 0xdea6e6cccf0991 0x8826e7c2ff0336) (w 0x3746196832f0096 0x7e46e9c2c10391 0xc4408b4dd58a7e 0x375e0058005062e))) (q (q (w 0x33c26eccaf91821 0x34941bc4cf188f2 0x19b45ae4d258a5e 0x19b44444b5d8a5e) (w 0x19cc33889229113 0x377600582b09bb7 0x377e3fc819b1075 0x35f23bdc3010ef5)) (q (w 0x36a26bec3590cda 0x181a6f0c3170632 0x6a429242ab8556 0x108621084e69bc7) (w 0x149413781910dc5 0x379655f83cf0bda 0x20d44d8893b1309 0x37940d388e50dea)))) (q (q (q (w 0x64421b806f09f6 0x19b432f49858a4a 0x1eac37f86e29bcb 0x261440a834f1bca) (w 0x6441378c3d0b4e 0xe541e785ed0a4a 0x16da4c2cac7157e 0xd4c5da45b78ede)) (q (w 0x26c43e289d48edf 0x18743af878e976b 0x7b45c0461d8582 0x37440e381e29703) (w 0x368414c8cf5003a 0x78a6f3c6e50dae 0xd1c5ae4de9803a 0x1eba6f5c5a916bb))) (q (q (w 0x20c51b47af8786 0x191c1e18b008107 0x1bfc4f3879716e2 0x199c59389cb12da) (w 0x37b62b083471b8e 0x216043808513a9 0x145a6f7ca7b0b21 0x125c2794df183aa)) (q (w 0x23c04589a49be7 0x37de1fc802e9beb 0x19d26fcc3f9086d 0x9bc6074dfb8286) (w 0x19362b9864c9bfb 0x26c449a848d1725 0x299c4784dff93aa 0x38c4ae4e0191de))))))) (q (q (q (q (q (q (w 0x13ec40a4e0380ee 0xcc40a3813311ca 0x9a46ff86670d1e 0x1814303859b0a62) (w 0x86441a83470cda 0x9a4153459b91d6 0x19b43d44e0582c6 0x3812703c60d068e)) (q (w 0x38164ea89b1095e 0x166e475859b1c0e 0x3804703c3170c9d 0x1e845788e009c13) (w 0x23bc14c832d0dca 0x2162700c897068e 0x1fcc3d08e011c12 0xcb437286f51b9e))) (q (q (w 0xd1c33688ef0532 0x38145404e01912e 0x166c47782991c02 0x89410c8835112e) (w 0x29641be459b91d6 0x93c51e4a598cbe 0x15044768a0d1abe 0x16a46f78dc6947b)) (q (w 0x38162a784389c03 0x17aa704c45b0bda 0x169c3e78e0b88da 0x29ec1bd8591033a) (w 0x97c4af8b170dea 0x380447685270432 0x149c10c83470cda 0x28dc02e89a49c1b)))) (q (q (q (w 0x12341348163086e 0x28de4ea89b1092e 0x23b417c864d13c5 0x20d451b8e011c1a) (w 0x162c16485270432 0x384612f8a3c9c1f 0x166c3028e0f0c0d 0x9f442c4e0f915a)) (q (w 0x29040cb88149c27 0x8d4005849909f6 0x2e34305851703aa 0x385645683470caa) (w 0x16a42c88a450cb5 0x97c1348e0911da 0x149c1648e0d13aa 0xd1c33689e31c2a))) (q (q (w 0x383c306858b0432 0x382645688350b36 0x257c3d0825f17c1 0x31d25f0c3470cda) (w 0x27544d88e0d9366 0x2f8632a8ac717c2 0x58c5b582690ced 0x257c2c989d507b6)) (q (w 0x16a432d87a10ece 0xd1c3368be111da 0x2f0a5f0c58b0432 0x1d9c4af8591146e) (w 0x38442d4865b0f42 0x1954704862517c2 0x162c10c83470cda 0x383c30688ad0b36))))) (q (q (q (q (w 0xdec0bb8666946f 0xd1c33689e31b42 0x17aa0bbc89711de 0x16a4476825f1392) (w 0x16444ea89b10b4e 0x1bac53d85291502 0x1bae10c8347065a 0x283451e825d0aad)) (q (w 0x1e84549455791d2 0x8641a3832d0dca 0x1bac2ab4a3d915a 0x5dc51e858b0caa) (w 0x1b9434786890dea 0x14cc14c832d0dd2 0x166c2c58a3711de 0x22b41a388970432))) (q (q (w 0x30f421c4177906a 0x26122abccc1155e 0x166e22d8b370722 0x1bfc2f6826f0a5d) (w 0x196c4a887ab079a 0x2e34306839503ca 0x14c42d385bf0c0a 0x1ba61a3866d13e6)) (q (w 0x2e442ab85970b35 0x14341ca459b88b6 0x65c4d688150952 0x257c37a837b0322) (w 0xd1c41a859b13aa 0x1ba430286070cda 0x196c4d88b4a8dd7 0x155c2d285a707ee)))) (q (q (q (w 0xd1c336845b0b36 0x166e4ea87a88aaf 0x183433683470aae 0x173a2abc6e90dd6) (w 0x19b46f646e99be2 0x125c6fa8dfe8dd7 0x1ea64ea89b107ee 0x16842d38a4b1952)) (q (w 0x1bac4ea89b107ee 0x149c29888e90ac2 0x278c2ab88ed0dd2 0x215c47388c111e2) (w 0x155e1a3866d0caa 0x1ba62df83ef0b41 0xc5c2f585c110b1 0x1f3c3278af108da))) (q (q (w 0x373c1bd87f3033a 0x257c44486f504de 0xd1c41a86070f52 0x64452046eb8cda) (w 0x189456389858a4a 0x1bae1a386eb0c1a 0x9f42d0840f0bd5 0x15f442c83950b82)) (q (w 0x194431386250afe 0x1bae37582f90c9e 0xc5c058806710b1 0x192c57883d30072) (w 0x65c40a8abd0c9e 0xdec3e787f30322 0x1bd413782791b9e 0x181c3d4895f1112)))))) (q (q (q (q (q (w 0x19b41a3883511da 0x2c60b1898480cf 0x19c30686250b36 0x3742033c3470cda) (w 0x149c365854905b2 0x169c2da859f0d6a 0x1e84347896d0cb6 0x19b44af8667162e)) (q (w 0x166e17d82fd068e 0x2e4c0b183cf15d5 0x157c2cd89d51362 0x193c328860d0c4a) (w 0x1bac476806705f2 0x23ac42b88e711d2 0x1e844ea895e80cf 0x18341ca865b18f2))) (q (q (w 0x169c3488d15171a 0x155c03389f30a62 0x23ac1a3866d112e 0x155e3708cf480cf) (w 0x1a0436286cd1bcd 0xcbc00e80f10096 0x1b9416f8da1065a 0x1eaa2cdc2990dae)) (q (w 0x196c38b85450aae 0x23c44f18b7d1496 0x23bc1a3866d0caa 0x5ec1974557912e) (w 0x1b944af817b9b42 0xa641a3866d0dae 0x19b456086eb91de 0x26c238bc5a7068e)))) (q (q (q (w 0x1e844af89d507ee 0xbe4327860d0cb6 0x16942d385570e2e 0x225c47485350b3e) (w 0x155e41a83470cda 0x2754373817112f9 0x6440ce87cf1a16 0x23042cd86f506f6)) (q (w 0x20d41a3866d10ae 0x166e44b88ef0532 0x257c2fc85271769 0x1e0c6e847179476) (w 0x1ad429386cb0bf2 0x196c2d385b50b3e 0x283430687170f42 0xbec328864f0ae6))) (q (q (w 0x166c17c89e305fa 0x215c47385570a82 0x23ac1a3866d0caa 0x19c44b88ef0532) (w 0x179c6608e0480cf 0x342c3e7455788b6 0x2c22cdc191033a 0x27543028b8d0c1a)) (q (w 0x2c62c582c9068e 0x149435ac50908c5 0x65c3e788150e2f 0xdec3c1c191033a) (w 0x22264af87a98dea 0x20d41a3866d0162 0x13b42c18bf88163 0x58c4d98c75072a))))) (q (q (q (q (w 0x17aa51bc9d51362 0x23b4563857f1c26 0x1e8432d85a70b52 0x189c3288a3712be) (w 0x182c3028b8d0c1a 0xb2405882f913c6 0x162c1a3866d0caa 0xd1c33688888163)) (q (w 0x28de2468aa89113 0x182c3068a6b0aad 0x1bdc4f38a370c0e 0x1954524859b06f6) (w 0xfe44d245578cda 0x9e43e783b90106 0x123424b8deb02c6 0x166c1bd4a378c0e))) (q (q (w 0x196c3d586ff0b37 0x16a43368a370c1a 0xd1c2c5855711da 0x28de6b886f68aaf) (w 0x26c251ec1910a49 0x20d444489d50aae 0x1f3c0ce868a8aaf 0x1492345c43d08ba)) (q (w 0x1f3c23188898366 0x28342d48bc504f2 0x1fcc32786510c4a 0x155c17c89e305fe) (w 0xd1c44b80b10a82 0x1bac3d440b180ce 0x12022abc3470cda 0x17f435b86150e4e)))) (q (q (q (w 0x86c09f81470bf2 0x2c9c54086e70f02 0x31d2240c3470cda 0x1bae22d89b309ea) (w 0x2a4c13c86db19b9 0x6cc0d787cf102a 0x1bac476868b0a4a 0x1fcc24089d51362)) (q (w 0x278c17e82fb05fe 0x239c47485290aae 0xd1c336865510ae 0x23bc14c858b106a) (w 0x5c41bd4481912e 0x257c373897d0dea 0x1b5c372817a8aaf 0x1bd42cd417b8532))) (q (q (w 0x19b42ab89d502f6 0x23bc14c8835068e 0x342c4ea417b912e 0x1f3c3d081b312be) (w 0x16a45e282790cb6 0x19443278a0d0c1a 0xbe44f182ff0fe6 0x2c4240854102f6)) (q (w 0x19b444b817700ce 0x1b9a033c8ad068e 0x20d447289b1028e 0x5de22d8de28163) (w 0x5ee3058b8d0931 0x120632f858d09cd 0x19d2033c36d00cd 0x864136455781ee)))))))) (q (q (q (q (q (q (q (w 0x1a2e3d9864e8b37 0x1e841bd82f913c6 0x4cc19786e50dea 0xa3c05884fb102a) (w 0x20d41a3866d00ce 0xdb441a8783115a 0x2c62bb8d3a80cf 0x1bae033850f11e5)) (q (w 0x1c9e5ac8af9163d 0x23b23d4c62315e1 0x19c433988f11346 0x23944d887b112b2) (w 0x181c23889cd09f2 0x13e44d8895e8fe7 0x278c338837b0dea 0x23cc3f9862311e2))) (q (q (w 0x1bac40a834500ce 0x128431046eb915a 0x1afe35f867c8c43 0xa3c14c86eb11dd) (w 0x1de2375c897115a 0x4cc52747798c1a 0x15f43c888588fe7 0x23b44e6827d04fe)) (q (w 0xddc33982f913c6 0x19d23c8c26f06fa 0x5fc07880f70086 0x26c242cc1331646) (w 0x216433e49e389f2 0x1a8c34681690486 0xbf417d832f0dda 0x239c460837d06f6)))) (q (q (q (w 0x90e099889710ae 0x141c351c57d1a71 0x23b442cc9cd10af 0x90c338867311e2) (w 0x143c40a87f30f22 0x2052121c9e3106a 0x1bac12183450a1e 0x1e0c03388f3115a)) (q (w 0xa643734067906a 0x19e1b680668487 0x1bae37a86e514f9 0x15c23c8c66f1b1d) (w 0xf162a4854d078a 0x14922b8c5790ca1 0x19c43f47f388da 0x23c609f8dfa80cf))) (q (q (w 0x3c42ab4a0d8cfa 0x38c17c82e08aaf 0x17e431085fc9497 0x1ae43c7852b0c43) (w 0x344a35cc67d0d0a 0x184c2fc4a4f8a62 0x29ae3a781c90a56 0x17aa554c0cf0561)) (q (w 0x6ac2924ac18b7a 0x2ed66dd88349723 0xd2e34284a30695 0x27325e1c45b0bd9) (w 0x9542d04bc5935a 0x11946b24be18496 0x19c1b4887e88cb 0xb4416686629953))))) (q (q (q (q (w 0x344e29485fc9983 0x359629882a51899 0x190c32384a30c3d 0x16ee20485ba8c3f) (w 0x11ae2ba846b0bd9 0xf122e5c6310b95 0xdac4d84d718eca 0x37ae0d885249bcf)) (q (w 0x2cf46ac4ded88ba 0x275259ec6710ac2 0x2b1c2924df186d6 0x2a8437d4df58a12) (w 0x208430788249543 0x37fe180880c9bf7 0xa8a702c47914b9 0x1a740a642a3894a))) (q (q (w 0x15fc450414d8cf6 0xe1c26044a596b6 0x2ec151467b8706 0x9d41bf42a38376) (w 0x1d82704c2fd0d3b 0xd6a59ac0fb166a 0xd64409435b8de2 0x383e17d867c8de3)) (q (w 0x3042708c5830ca1 0x22143f54e1388f2 0x3bc3f1488594be 0x310a70ac4b31b76) (w 0x346d24e1785f2 0x381e3188e069b4b 0x1f1a70cc5d70b39 0x2f7a70dc7dd0602)))) (q (q (q (w 0xd644924e1d8602 0x4d447d4e1f903e 0x28fc3284e21903e 0x230c60f88c89c47) (w 0x38744214e25870e 0xa3c3734e1d905a 0x235409e88129c4f 0x38ae2b986509c53)) (q (w 0x38b647280fb1131 0x57e002800702bd 0x36f6004800f1b79 0x24aa165c2cb16d9) (w 0x2242717c82306b2 0x1a6c07f4e31828e 0x1a6e1a287bc81ff 0x310a06dc0db024d))) (q (q (w 0x1c8c2264e338dea 0x139c2c384e4889b 0xc5c313864e8b0f 0x38d61cf854c8e47) (w 0x237271bc0470d01 0x208a71cc8db0b52 0xc044704dff9bfe 0x3c3a34e3b912a)) (q (w 0x33c271ec00d0012 0x232c4b44e3f8c1a 0x1a024b4c867120e 0x3692720c1490296) (w 0x83e1078e438496 0x39165b6800f02f5 0x22cc45b8d8f1175 0x39265b6817a9c8f)))))) (q (q (q (q (q (w 0x392e45e8cd11089 0x39363e481330f79 0x3926007870f1c91 0x3c006800910b9) (w 0x23fc0a388ba9c9f 0x238c71c865e9ca3 0x5fc57c8d609ca7 0x395e1fb86c29cab)) (q (w 0x263272cc5bd1aed 0x12bc31d498d895e 0x392e72589008c77 0x396e45e81471201) (w 0x248272ec0650155 0x271a72fc92515f6 0x1c445a98c311bee 0x35cc1d9839912e2))) (q (q (w 0x35ce72f892292e3 0x361a117c22f0b49 0x2f9a6c3c00d0012 0x4d44574be787b6) (w 0x250c40b4df7901e 0x16a45a64e5f9646 0x398e0e085a49cc3 0x35fa732ca9311f5)) (q (w 0x96c20e4d7f842a 0x29fe0488a7e883b 0x38526eac1b71ba9 0x147468c4e1585ae) (w 0x34f628c8d3c9a33 0x35625edc67317b5 0x75431b4d598cde 0x1b1e0dc86c68c6f)))) (q (q (q (w 0x2ffa6c5c1b91b15 0x147c5834bff8a7a 0x1a8e1c886a2960f 0xa42733c1ad0e2d) (w 0x14844ad42918376 0x2c063398b0092b7 0x1dea6b0c5191ac1 0x14642c3477b8ce2)) (q (w 0x25e628c89788b0f 0x20ea734c24f1b49 0x4f44124d9b9b36 0x258457d8d749cd7) (w 0x39be0cc87bc9cdb 0x207a592cb250fc5 0x39ba738c83f0326 0x34620c9cb250326))) (q (q (w 0x19ec4604e6f8886 0xe0018caa9ce7 0x35cc4b08e6d1225 0x35ce22387089957) (w 0x2fd2736ce710ff9 0x37e43a64bf5872e 0x177c2d48e39087a 0x346e2b08d591a36)) (q (w 0x10da6b9c4451ae5 0x14926fcc5a104c2 0x2f343d84e7188de 0x2f3637289b5065e) (w 0x39d66a78dc50a49 0x355a73bc491165d 0x8244b84d57980a 0xe661cc8ce719b6))))) (q (q (q (q (w 0x118a3dcc34f0f71 0x31541ca4971958a 0x25d64ba8b58958b 0x2c94402819f0f7d) (w 0x314c2a341938326 0x36d46d58836964b 0x173e0e085ce98ab 0x7c273cc10f13d9)) (q (w 0x263431d82f703a6 0x39ee1b480a68c77 0x39f64558b4711a9 0xb2273fc0811851) (w 0xe42894e81951a 0x38c59988469d07 0x72400b8e36908f 0x3a1628288229c6f))) (q (q (w 0x2fca595c2ad1655 0x2fce07189570e82 0x152438c8711a79 0x11e4689405580ba) (w 0x1a76185869c9a27 0x18da5d2cba50729 0x93672c8a75049a 0x73c0e18a750a2d)) (q (w 0x2aba31bc1c50382 0x2ec4219838f0826 0x7c651881f09cb3 0xa82743c3d10251) (w 0xfdc7314e898472 0x3a2e1b680a69cc7 0x14e02d80530ced 0x266a02dc45f1cfd)))) (q (q (q (w 0x35ea4cdcba519f6 0x2a7c33b4e7f8a52 0x2842746c3f90116 0x23aa747c36906d6) (w 0x2842748c83d0a3e 0x148446a4e9386d2 0xdac6dbcdb7106e 0x24ac4a688029d2b)) (q (w 0x58c65c83949d2f 0x3a6608a88789973 0x121c6314e9b9d1e 0x2362631cb65099a) (w 0x1fc274ec83b0a42 0xda450a4e9f8336 0x237274dce9b1d43 0x3a6a751c83f0a42))) (q (q (w 0x14843f84e9b86d6 0x58c5b54ea58fc6 0x151c26c86469d4f 0x1bd437c89390f2e) (w 0x304c4a78445088e 0xc34332856104f2 0x23dc28d883a888b 0x240428d8844888f)) (q (w 0x23dc28c88d889b3 0x23ec28c88dc9d53 0x3ab628c87d09d57 0x112654385190891) (w 0x203a029c0531d19 0x1b6c4a24a879aa6 0xbcc30546db8dc6 0x354e24884c90922))))))) (q (q (q (q (q (q (w 0x2156379852110a9 0x2ba427c86511715 0x238a746c49115ea 0x2902757c8450a42) (w 0x21b2543ca871432 0xbbc2d0860716f2 0x13e427a839505e6 0x13240e283fd00b2)) (q (w 0x354c16484f71866 0x21b674d8e8f0922 0x354e379851b10b9 0x20fa6d3cda70869) (w 0x20aa758c8fb0a36 0x10ca415c8810a36 0x15c21c4eb382c6 0x12242618eb29d6b))) (q (q (w 0x15841868c129d67 0x3ae61b4882a9d6f 0x3aee4368de70226 0x58c2618eb51d65) (w 0x199475b4ebd8912 0x10dc045882a9d6f 0x12241ca83f11d7f 0x2a6474d8c331aa6)) (q (w 0x13244368de71d76 0x3b064368de71d76 0x58c761c4890991 0x379c75d8ec11d8b) (w 0x12543054de790da 0xdac6f34ebb855a 0x253c34d87c89bcf 0x379c74a469b86f6)))) (q (q (q (w 0x147c379486d90da 0x147c41d49a5934a 0x147c41f48e991d2 0x122c2644de791da) (w 0x2a644e6448b9532 0x354c7498db7021e 0x33ba760ce9b09f2 0x24e451d8b711842)) (q (w 0x33e2610c5290f42 0x183c610865b06c6 0x1d1c4df85a90cca 0x10d267cce9b0e9a) (w 0x42c27681b509de 0x2a6422a84c51512 0x13ec39d8c9d079e 0x215467c874b09ea))) (q (q (w 0x21b474d87450e26 0x3a4c73c8ec11d26 0x23e428d883c886b 0x1c4e0d98ad889df) (w 0x215221ac4351d71 0x14d474d8e791cc6 0x327621a8e9310da 0xfbc1b183690d85)) (q (w 0x36dc6a9810f0916 0x14d474d8435193a 0x369a21ace9310da 0x58c1ca8525074e) (w 0x3276749810b086a 0x3272610cc2118b1 0x13d427b843507f2 0x2a641ca4c9d89f6))))) (q (q (q (q (w 0x13dc27a8c9d19f3 0x148446f4c9d9d26 0x20f429088da9b4f 0x369e6d388409cc7) (w 0x308273cc487165d 0x1dfc6774c218c1e 0x17a3bfc6650cb2 0x1fc00680650446)) (q (w 0x183432781b51bae 0x13b40858a150efe 0x160c2928471019a 0x1cec5a787b719f6) (w 0x13dc1ca84fb0b52 0x308451384f5086a 0x3abc731886d1b4e 0x3a4c74e8ea309f2))) (q (q (w 0xc345434065993a 0x33633285da80ff 0x1941fe84f91585 0x19621a886d0a6a) (w 0x36dc111c8691399 0x176e4368e9300ca 0x2102256c4ad0249 0x1362543c8fd0a36)) (q (w 0x3a4c51185db1842 0x21b45438eb1088e 0x36322edc06509de 0x21a42ed8abd139a) (w 0x21b40328e931b6e 0x3276116882a8bb7 0x36dc2ed83fb0b4a 0x21b429a843500ca)))) (q (q (q (w 0x23844a687f080cb 0x11ba21ac51d11b2 0x199434d45db969e 0x1961b580648d37) (w 0x147c5d986db1009 0x9bc4e983631952 0x64427c84fb0b4e 0x26841c88c3d1a72)) (q (w 0xfe455f8b371a1a 0x116c74d8665134a 0x3a0236dc9b100ca 0x24a436cb2b092e) (w 0x295c5b1807f0e26 0x64429a88411cae 0x31431d471389f6 0xab424b886d0c0e))) (q (q (w 0x2c74d8a290e26 0x32a428f89d30db6 0x278c27a839506c6 0x26c4032845b1366) (w 0x17041428e228c77 0x1c943518c750afa 0xe5431d8c8b18fe 0x26c422d89b309ea)) (q (w 0xd8c654851f13c6 0xda403289a100ca 0x2ab41d38d84850b 0x19427b84f5072a) (w 0x3af46a94285850a 0x106c4c5463b898a 0x1b6e72c83a7155e 0x18da142c2851d71)))))) (q (q (q (q (q (w 0xa0c72e471387f6 0x6d2040c081001a 0xdac142405b80b6 0x289a142cdf10507) (w 0x181c5bc860d00fe 0x42c17982ef1d4a 0xa141b184910992 0xbbe1418eaf1b6e)) (q (w 0x28fc74380c105ed 0x30f44c985cd0b82 0x42c0d984cd19f6 0xda40f8807f15b2) (w 0x369c63f8a270c1e 0x194292819105de 0xa1427a84f7072a 0x13e475784fb1d36))) (q (q (w 0x3061b182831b6e 0x7c64558519115d 0xbbe480851911c5 0x2b1a060c36b0181) (w 0xa141418db71cf2 0xdac03280c108ce 0x3060448c2880cb 0x32cc66581c519cd)) (q (w 0x10e402b82838766 0x3a6c4e383b3050b 0x20ba17bce8f00ca 0xd1c392c8ab0a42) (w 0x6441b1807e90db 0x369c752860f0a4a 0xeb4266892d0216 0x13d427d8eaf072a)))) (q (q (q (w 0x19451384f909ee 0x26ce1b582f71d1e 0xeb42bc892d0e75 0x13e427b84f5072a) (w 0x26ce74780651366 0x278e43e85191101 0x3a52595cead0f99 0x205a17bc2f71366)) (q (w 0x58a4d9c8130a32 0x147c4174c29890e 0x272469548ad915a 0xbdc0328cb316a6) (w 0x34ae4e489b09967 0x32ce75082f71966 0x3a840328bbb02c5 0x3a846958cb305ee))) (q (q (w 0x2252032c36b05ee 0xbde032882d0a42 0x1562290c665195d 0xc0417b4caf8abe) (w 0x1c941b28a149967 0x20b428f8896942b 0x147c4204d2b80ca 0x1fac75b889c9b0b)) (q (w 0x36126f8c0651142 0x36164e98b7d0c1e 0x1efa711c3651421 0x226272bc7cf0a3e) (w 0x3976032882d0a36 0x271c1fd86cf0505 0x22bc28d882e9cf3 0x3972740c3650a37))))) (q (q (q (q (w 0x3a044154e878602 0x34aa747c2991d03 0x38545da4d2b8602 0x2ebc1f88282976b) (w 0x1dfc74e43f1938e 0x11c430685790b52 0x2de432786511d46 0x369c6598a2718fe)) (q (w 0x190a749c2f91d5e 0x1b843cb82e3195e 0x316407187ab0f4e 0x29241d68ea3099a) (w 0x183c73182f70cca 0x1edc2e64c599d5e 0x305a657c4f709f2 0x1bfc3c986430abe))) (q (q (w 0x1dfc3c48a3b0b4e 0x3a8c657847119de 0x14940c886651842 0x3a7427c8eaf0c1e) (w 0xe5427c8c591cc6 0x1c9260bc4f709ea 0x9bc1448b5d06ca 0xc6c0ea806b0156)) (q (w 0x13ec27b8065036a 0x1401484f91d5e 0x18343278121022e 0x3a7423884930efe) (w 0x33ec1eb85830b52 0x2acc75185790f6e 0x149460b8a2718fe 0x14cc7578da700ca)))) (q (q (q (w 0x13d41ca8e631d26 0x2b0a002c4f909ee 0x13b42bc82898a6a 0x289c63f8b790ca2) (w 0x13dc1ca84f91966 0x1dfe17c800509ea 0x28c4131802503dd 0x15d42f6855b07b2)) (q (w 0xb8c5e78642804b 0x1e2451d86e10f26 0x9456185270bee 0x133423884ed01c6) (w 0x19433283ad098a 0x252c32c4a3b89f2 0x30f44c985a704de 0x19942628b650f6e))) (q (q (w 0x310c2f6494b8322 0x1bfc3cb86430abe 0x169c32c87ab0f4e 0x19944a584ed0b3a) (w 0x183c51d85250322 0x13d41ca84f91d5e 0x28523d3c2f709ee 0x13b426480e31b42)) (q (w 0x1b8417b84f91586 0x3a8c2b086430f36 0x28ec74e85350f4e 0x13dc1ca82f70cca) (w 0x183c3bf800509ea 0x1dfe6d384f91d5e 0x1edc29a84ed1585 0x289c63f8ab30af2))))))))) (q (q (q (q (q (q (q (q (w 0x13dc1ca84f90efe 0xe52002c00509ea 0x1427a84f71b46 0x2de40908d50800b) (w 0x19466a8b8b018e 0xe5427c8e750992 0x13ec24884f509ee 0x1c946598b5c8eff)) (q (w 0x48432886a7144e 0x2a7c0628d5110aa 0x17b42d3859704de 0x3abc2648065187a) (w 0x13e473a8dc31b26 0xeb43bf82c909f6 0x13d427b8395125a 0x190a392c0050922))) (q (q (w 0x1b843c982e11662 0x15845b8875d1272 0x1e9e17b86651966 0x345c1b2886d1481) (w 0x2de432582f90c1a 0x1c9475187a7144e 0x39d40c8877f0a4e 0x3abc26480e309f6)) (q (w 0x3a741cb8dc309f2 0x13dc1ca892d075a 0x1c96002849109ea 0x1c943bfc16d0729) (w 0x1627a84f7000a 0x1c966d3853318b1 0x2b0c0ec85271991 0x11c417b87250ab6)))) (q (q (q (w 0x369c757860f098a 0x30845618e628e4b 0xc043928e9d0a6a 0x13140718a2709da) (w 0xbdc6d3898f169e 0x2b1c75184f91d5e 0x13dc1ca83cd07a6 0x144e4800509ea)) (q (w 0xbdc6e2839485ef 0x1627a84f7000a 0x13ec40a851f1009 0x34ac69142f7800a) (w 0x274c4ea89a10322 0x1427c8d8505ee 0x1e9e0028d2a8e4b 0x3a443ca85a91855))) (q (q (w 0x14d42b087c50c86 0x274c4ea866511d2 0x146f384f91b0a 0x16a42af8a4c8f2b) (w 0x2bac2998e910aaa 0x379c3d387950752 0x274c3328d850e4a 0xe544ea89c909f2)) (q (w 0x1c9600284f509ee 0x388c516851f00cd 0x1945fc83db161a 0x31fc6f3858313a6) (w 0x2bac748857911d2 0x28a427c8ab3079e 0x13d427b83950e4a 0x147e00289d51392))))) (q (q (q (q (w 0x388c3d089451159 0xbdc332851f0ece 0xf3c5758e910b52 0x379c4ea89c91566) (w 0xe543928a2918fe 0x144e984f509ee 0xd64523451f89f2 0x2e2c2768abe8e4b)) (q (w 0x29242e682c9079e 0x1e5627a84f709f2 0xf3c4c982651421 0x2bac1538ea70752) (w 0x27544e4879507ee 0x147c27a84f7072a 0x149c3924855800a 0x10cc1ed84ed1716))) (q (q (w 0xe544ea89c90752 0x147c17b84f509ee 0x274c42a8de70b52 0x2842392c4f9000a) (w 0x27541d589a500a6 0x147c27a84f7072a 0x125c2198053800a 0x1c941648b8b09da)) (q (w 0x272427c84f51d22 0xeae002851f13aa 0x14c4a28c5b1159 0x13e400289d30cca) (w 0x13ca029c51f05ee 0x1544d284970196 0x183402985a70b42 0x24e44f387930c86)))) (q (q (q (w 0x23a45b885610eaa 0x3a9c5eb8527072e 0xeac1fb8bf115d6 0x13e433288551bce) (w 0x27544e484f509ee 0x1451487a70a3e 0x48c108831a80a7 0xf64328864b05a2)) (q (w 0x149403283a90af2 0xbe43068bd88197 0x274c33286510c96 0x14940c882f709f2) (w 0x144ea89c900a6 0x28440428e568757 0x180c30680cd04f2 0xb24219843909da))) (q (q (w 0x157c4e4851f0196 0x379c2d483ab079e 0x274c74889d518ea 0x13dc1ca805309f2) (w 0x348a042c00509ea 0x192c066c2f90c1a 0x2bac1e786510757 0x14c2928191010a)) (q (w 0x274c4e4839505ee 0x13dc27a800513aa 0x10445d7400589f2 0x116c029c6db138e) (w 0x2160028db71362 0x3ac41cc8c21088d 0x288c2778533010a 0x21a44e684d9150e)))))) (q (q (q (q (q (w 0xbde00289b11b6e 0x104420d89c7155d 0x1b846d08e808a3f 0x169c32c87ab0db7) (w 0x13247438aaf01c6 0x147c1ca84a91cf2 0x39744d8866508b6 0x288c4e684d90c1e)) (q (w 0x386232cc0051b6e 0x146db83930836 0x190c36d879a8e4b 0x1472e86651d0e) (w 0xe5425484c901c6 0x111c29a85610e4a 0x273426c860f1cf2 0xbdc32c8eb11446))) (q (q (w 0x2a1c4d88db710d2 0x1474346db800a 0x190c4b18da08e4b 0x2dbc2b0851b0e4a) (w 0x38c21784470a6a 0x12a426484c516a6 0x3ac436d844f02c6 0x136430782f70cb2)) (q (w 0x26c43328869139a 0x2a1c5118e5d1b6e 0xe9c4e642f7800a 0x27342858ca48cb3) (w 0x146db89b1010a 0x1b6e002882a810b 0x1b6a3cdc6651499 0x1e740e184370116)))) (q (q (q (w 0x18343018605092a 0x13642d48e870f36 0x158416484ef139a 0xbdc36783f1088e) (w 0x21475889b11b6e 0x26c465380051446 0x2b72042c0051b6e 0x1764147877d0e4a)) (q (w 0x111c16485610c12 0x38c26c8b530b52 0x27147588489095e 0x148c22d81631d8a) (w 0x19942778085087a 0xbdc5118e5d1b6e 0x333a042c0051362 0x132430385971d7e))) (q (q (w 0xe5424484af15ce 0x39e4367851f155e 0x26c46db82f7010a 0x1e745614725800a) (w 0x1e9e5738b8b0efb 0x265432f87af14e5 0x1e5c499893116e2 0x1bdc37c893913ce)) (q (w 0x2864520837b0dea 0x149c41583650a36 0x1c9475885610f4e 0x3a1c73c8b1b088e) (w 0x288c72e86650322 0x36dc04289b105ee 0x149400289cd09b2 0x2a64367863a89b3))))) (q (q (q (q (w 0xbdc26c83a71986 0x13660028db71362 0x26442d38c9d0b41 0xe5c2178ccf0ac2) (w 0x14c42628607088e 0x1e9c24484af0a4e 0x3b1454d89c51d62 0x148c22d845502c6)) (q (w 0x21426c843d089e 0x26c43328a2305ee 0x4e2042c0051b6e 0x151c3aa87811d1e) (w 0x18342578c2f072e 0x14a472e82f90c9e 0x21439d855f150e 0xbde00289cd1362))) (q (q (w 0x1bd407189391649 0x146c50c837b0a42 0x199417b882b06ca 0x2c6c29281911cba) (w 0x13bc2238a870a52 0xfc44e6873b0abe 0x26c46db80850d9e 0x363455e42f7800a)) (q (w 0x132408281b4888f 0x25240458d53092a 0xe5420884371056 0xfc416482f715ce) (w 0x2c6c2928db70d9e 0x17aa17bc0051362 0x1366208841b1bf2 0xc6c0438281191d)))) (q (q (q (w 0x45c6bf800b036a 0x12bc264864f0242 0x1b6c26c83950952 0x1494032873b0afe) (w 0xbdc3678b1b139a 0x144d880851b6e 0x193c64a860689df 0xe5424484af0992)) (q (w 0x13bc36d84d906ca 0x36dc04282f700ca 0x20aa26cc0051362 0x106c21b85a104d2) (w 0x2af425783950822 0x36dc17b8e7909b2 0xbde04280051362 0x6bc09086bd1a9d))) (q (q (w 0x1364367811689b3 0xbdc4348cc31532 0x2146db80650a4a 0x2af217bc0051362) (w 0x13be25484af16a6 0x146e22d845502c6 0x26c46db808505ee 0xdb44f14005800a)) (q (w 0xd641b388bc810b 0x1eea17bc0051432 0x6943f045218346 0x146447c463b8f7a) (w 0x3aac71c85a90db7 0x199471288be8e4b 0x1b6e36d88da8eab 0x9e467084431541))))))) (q (q (q (q (q (q (w 0x204c3de87e1103a 0x3aa23d3c81f104a 0x80c4ca81d91a6a 0x7d401a852d0b12) (w 0x136c6b98c050e9e 0x214c510864715be 0x2b241808665117e 0x14f43cb827900ca)) (q (w 0x17c43928eab0b52 0x7d6529861b0c32 0x2f6c461885b1441 0x186430d81f50a32) (w 0x13a20faceab14a6 0x38a453084830b1a 0x235446d88ab01aa 0x1bd44da8a410a7e))) (q (q (w 0x1bdc4f3865f0d42 0x26cc1ac86651612 0x4dc09d867481ab 0x8f413e8e4f180e) (w 0x72401a820303b6 0x216c47c88af0b62 0x27ac38480d50a32 0x1be43aa80651592)) (q (w 0x197c3928a410a7e 0x199458486f713ce 0xd7c13789b306b2 0x2abc2f583670aee) (w 0x2cac18e84b30bce 0x186c30c860f0356 0x16bc39285a70892 0x1bdc4f3865f0db6)))) (q (q (q (w 0x2b6426d86651612 0x290431f80050352 0xbbc58d89b306b2 0xc042928191139a) (w 0x2ad452980651592 0x197c2d38725178e 0xd6458486f713ce 0x149458d81911366)) (q (w 0x19456483010cca 0x2ad44e682ef14a6 0x317c55781f4806b 0x279c51a865f0b4e) (w 0x1bdc37c86fb1272 0x290456c8b2b0dea 0x6440d481ab1612 0xc0400286650a4a))) (q (q (w 0xd6452980651592 0x27341778b1b1366 0x261201ac035156a 0x26cc1ac80350892) (w 0xc044e682ef1636 0x19455a8ac914a6 0x35613c894c806b 0x27420edc2790869)) (q (w 0x238a01ac035156a 0x2aac11e41f58a3a 0x1401a82038822 0x2ebc6508514886b) (w 0xd400281a7086a 0x6840d287bc886b 0x10d621a85248907 0x6440d488851611))))) (q (q (q (q (w 0x10d2274c00500ca 0xdb40024435939a 0x36241c0891a8b1b 0x18fe6fd860f1a86) (w 0x206c2d485610f35 0x29041ac8e1f103a 0x77c2a4463f8c7e 0x14a437a84451272)) (q (w 0x249448b894f1aea 0x2434453891f0fbe 0x2b641cc863f1252 0x14cc259841f00a6) (w 0x22140d581a70322 0xd403280050352 0x248a21ac525086a 0x1f7452f838100a6))) (q (q (w 0x69c0d481ab1046 0x1944528035000a 0x149421a891d1256 0x43463d4053939a) (w 0x18fc4924381800a 0x10d640f87d90346 0x1ff2222c5210fc1 0x145a290c7d9034a)) (q (w 0x7140e181cf139a 0xd406086cf0702 0x62c2644647800a 0x1c9600285250db7) (w 0x350c3ef8d230f79 0xe5425487248eab 0x1c9228fc0350a3e 0x273473c85350efa)))) (q (q (q (w 0xd402986470a3e 0x14086848a806b 0x122e0e685ce80a7 0x19a01acab50069) (w 0xd4643851f86ce 0xd655a800500ca 0x13322e7c3670009 0x191e00283ad0316)) (q (w 0x23f2042c0850009 0x10e228cc8df0a32 0xe9c54b477d831a 0x147c01a8005010a) (w 0x1e6e643800500ca 0x110c3bbc2790eed 0x244448b890f143a 0x19723d7c8d90faa))) (q (q (w 0x20ae4928e1f1b12 0x158468d8bdb11c5 0x1bec4f38a351056 0x20ae332837f0dee) (w 0x33ea42ac7550fb9 0x22b6002886d8316 0x318c3aa84931055 0x22345488e8d0992)) (q (w 0x61c0c5818d0f5e 0x6441c7836706da 0x6a444281ab034e 0x2c2c1648065000a) (w 0x6a418e84f9115a 0x1e6c3238065000a 0x183c50f4187806a 0x644332807f0cbe)))))) (q (q (q (q (q (w 0x140d48ad9034e 0x2d7445d47af911e 0x1bdc4f387af1256 0x169c2f6826f06fe) (w 0x13b429a859d1586 0xdb40c584c915ca 0x13e433288ad06ce 0x140d488850322)) (q (w 0x61c01a864700ca 0xebc26341878f36 0x191e13c8eb6898f 0x1492245c1c50915) (w 0xdb45684187830e 0x61e0c380050f5f 0x17b41ec820d0075 0x7d60fa88f29057))) (q (q (w 0x223e40a851d1025 0x23a6477851d11bd 0x1421c81891531 0x149401a8187074e) (w 0x61c3ca879a8313 0x125c0e54795806a 0x6142e084f3050e 0xea41e78c3d1326)) (q (w 0x2bac15380c11556 0x1e6c0d5839107ee 0xd40028187011a 0xea43be408d8f2a) (w 0x13ce0c38035000a 0x2e2c0c684ed1269 0x1e5627c8391000a 0x261c57980ef00cd)))) (q (q (q (w 0x25260c88065051e 0xd427982c90f29 0x206a3cac79b030e 0xd6470f881501aa) (w 0x1ef400281a70322 0x140d581a706b2 0x6146f981c481ab 0xa9c5f880c116d6)) (q (w 0xd41c7800507ee 0x2343ca879b030e 0x3a5a046c79b09f2 0x61648b892504f2) (w 0xd4002818d16c5 0xd63cd84f9030e 0x36243cb8913151d 0x290437c860f16fa))) (q (q (w 0x64433280d506f6 0x19400281a9110a 0x1be60c682a681ab 0x1d5406a818511e5) (w 0x22140d581a70322 0x35603280050352 0x248c1ac8a3709d1 0x3544958823123a)) (q (w 0x2b6427986f9006a 0x6240c3879b09f2 0x23400281a9034e 0x2b9456840358a4a) (w 0x214002818b06da 0x356676892c811b 0xbe40c2c60d1481 0x22520c3c6510c96))))) (q (q (q (q (w 0x62603288970a3a 0x122432785370c11 0x80c28a44e98c4a 0x69c6a7806509d2) (w 0xfc41648381000a 0x80e01a808d0d9e 0x7140c589731539 0x173c10180c10916)) (q (w 0xe0404680050d9e 0x279c616881c8183 0x290437b83591c3e 0x69c0c8866506fe) (w 0xed45c74203800a 0x30428f43f1800a 0x306643800500ca 0x13a627a84f70efd))) (q (q (w 0x183417c8203114d 0x182c30186511292 0xb241fc84ed079e 0x32c49a8a910872) (w 0x2ad463a818d1972 0x163437c81ab00ca 0x6a456c84f509ee 0x3042748035000a)) (q (w 0x2aec302408d811a 0x2732060c64f15e2 0x13e432589d1115a 0x80e04680350c46) (w 0xf3c16485970865 0x30433189cd0196 0x140d4864b19fa 0x23401a862300ca)))) (q (q (q (w 0x21b455a408d8406 0x1404284f90e76 0x22ac5ed88b68197 0x77468242038f92) (w 0x214c46c88d3180a 0x279c221865f117e 0x185c37b827915be 0x29041bd8ad30c2a)) (q (w 0xbfc1e08c7f0af2 0x6244748ab506b2 0x32c4478acf03ea 0x644332873b0abe) (w 0x6a456c81ab034e 0xd404284f9000a 0x29e445540cb811a 0x194033851d01de))) (q (q (w 0x1e7455b41898312 0x1406588690e4a 0x14032851f011a 0xf3c3be44e9990e) (w 0x14046873b156a 0xd406584e909f2 0x22dc09888bc806b 0x1492046c80f116a)) (q (w 0x10f43234035806a 0x2a8467040cb806a 0x13a601a843d04f2 0x2ee4279c489165d) (w 0x2b8c3ce8eb28a3b 0x141d98b530506 0xd41f8852308aa 0xd457381628a3f)))))))) (q (q (q (q (q (q (w 0x243a2cbc51f0592 0x165c04246478196 0x116c21a89228b2f 0x10d601a808508ba) (w 0x35d4274863f1239 0x10d442a82791826 0x19433288850906 0x21422e845b087a)) (q (w 0xe6458d811b006a 0x115422d85970a66 0x58a1ccc085006a 0xe6456c8c250952) (w 0x27140428035000a 0xe6604280350a46 0x35d427486471239 0x10f433282791826))) (q (q (w 0x19408d8885006a 0xe6456b4435834a 0xe6601a80850a36 0x26ba28dcd070069) (w 0x2b8447582790346 0xd422e87cf08b6 0x321c042851b102a 0x2734479451b8732)) (q (w 0x21422a83990a36 0x2ad21ccc035190e 0xe6401a851b9b8a 0x18fe2338ab48b2f) (w 0x68c6914647806a 0x13ec231881f0fb2 0x1be66c4803509ea 0x191c45089230602)))) (q (q (q (w 0x1c961cc859700ca 0xe6439286471249 0x246c27487fe8c8f 0x183c48e47258fb6) (w 0x1c9442a8d2309d2 0x2b6444284830f4e 0x2ad423183cd1882 0x1403284f509f6)) (q (w 0x191c2e88399006a 0x156421a44e98b2e 0x31040718ad913b2 0x263c3ef81a305ee) (w 0x118c41283d3079a 0x1427a84fb156a 0x1944538399006a 0x191c2cb84e90a66))) (q (q (w 0xa361b6828c85ef 0xbde1cc84f905ed 0xbdc1cc89c90069 0x2ad46e28b4e85ef) (w 0xbdc21ac03509f2 0xd643bb42f78732 0x2b1c2318ad3159e 0x10f44478acd03ea)) (q (w 0x13d427c803505ee 0x13d44e0839909f6 0xbde01a84170732 0x2cba1ccc4fb1025) (w 0x1fc22484e9960a 0x2c6c24184a9095e 0xbdc233846d158e 0x1fe4e882ef006a))))) (q (q (q (q (w 0x145425484af09d1 0xd420b82f71a9e 0x32c75444e993a2 0xf345958951034a) (w 0x13a458d846907a6 0x2caa065c2f7006a 0x6840d289b30d6a 0x3aac06584491482)) (q (w 0xbbc01a834700fe 0x194564830503e2 0x25440ed407f94a6 0x2b4c567848300ce) (w 0x118c6e283d3079a 0xd40328ab5158e 0x13ec27a8ad905ee 0x248c37c89248197))) (q (q (w 0x76e01a84f5158e 0x85c0ec8ccd10ed 0x16341148da50516 0xacc06f81c105aa) (w 0x124c07181110b42 0x1994262898f09da 0x2b1c17b800500ca 0x2ad41ea83cd07a6)) (q (w 0xd427a84630906 0x23a206fcad909f6 0x37a088c88f0312 0x1bec13c8a350bba) (w 0x76c241869b10aa 0xd421e866508c6 0x19418e888515b2 0x13d431a84fb06be)))) (q (q (q (w 0x1fc27d80cb0222 0x6940c2407f95b2 0xbfc1a38b2b0c96 0x13a458d846907a6) (w 0x19456482ef006a 0x13240718a788197 0x2c6c1ca89b30952 0x7c4065851918e6)) (q (w 0x105c03289d11592 0xeac67240cb806a 0x2b3c0cf803507a6 0x7d44478ab508c6) (w 0x32c27a84fb086a 0xd9c01a8ad900fe 0x2bcc6f8407f800a 0x120c303888d051e))) (q (q (w 0x342475e84af01c6 0x122c54881631d8a 0x2b641c083f10b1a 0x117422d843d0a46) (w 0x1fc28f82f7006a 0x32c3ac81628197 0x1fc22a845b0a3e 0x13d45c940cb806a)) (q (w 0x19c64383f717ae 0x113c17b80650196 0xd403f845508b6 0x2d4c1fd82888197) (w 0x14c1f884a90916 0x116c22782f702c6 0x32c03f8053806a 0x2ad40328c8700ce)))))) (q (q (q (q (q (w 0x173c01a807f08aa 0x2b1c2548c2480ff 0xe52065c005006a 0x30944c784891596) (w 0x274408381a9006a 0x25c423740df800a 0x32c06f8c731596 0x6a401a89d1020e)) (q (w 0x2ad2065c00500fe 0xd40028107131e 0xb3c07040df80fe 0x1eba088c1250256) (w 0x32e00280cb01be 0x19c0838ec500a5 0x1403f806506ce 0x321a029c0350196))) (q (q (w 0xd406580531392 0x14c27c808480a7 0x14332828c80a7 0xd40298455089e) (w 0xd62418444800b 0x14e3f681a1101d 0x3582032c00512bd 0x22bc45588b510e2)) (q (w 0x19bc334892480ff 0x238c6b08900810b 0x39ac48040cb923e 0x61620883fe81bf) (w 0x13940c4ce6511f1 0x144f389f70196 0x7c60028e1c83b7 0x7d601680290999)))) (q (q (q (w 0x279c50c866d14b1 0x85e49d86f50d52 0x8a6334866b1245 0xa260ce81970f79) (w 0x22bc407813500fd 0x1dc3e8407f905e 0xa360028b4712ba 0x20dc4198c1f1079)) (q (w 0x141468e7c8567 0x140a384e4859f 0x3ac17f8c9085ab 0x6c43f687c904f2) (w 0xbbe0028191035e 0xbde4a18af905a9 0x19b423882cf0565 0xf3c67d84c501c6))) (q (q (w 0x148c0d88b0b1636 0x11c417b43058322 0x2404262831d81c6 0x2c6c1e78cfb108a) (w 0x14945858191060a 0x2c02182c509158e 0xd1c549435f868e 0x19b470187c88703)) (q (w 0x2c2c0c881b119f6 0x20bc2848ac7135a 0xeae0028b1b117a 0x76a1f8c34703e1) (w 0x303a0edc0e31812 0xa043e843ff800a 0x36ac10b8b59014e 0x85e00288371202))))) (q (q (q (q (w 0x141f08db50841 0x20dc0cb88168843 0x11160cb881c886b 0x2a4a224c19b0fc1) (w 0x1e842c98d61064e 0x255c4af8a7b0e82 0x142d4866b1b8e 0x6261a38188864f)) (q (w 0x203c04689bd163d 0x11c42b1444f916a 0x389c5e54483965e 0x2b9c28a448b800a) (w 0x13a662f85310836 0x3a2a28cc13d0915 0x18345e6451f800a 0xd3c6448a410dea))) (q (q (w 0x38ea2acc0050cda 0x35f22b1c0051cf6 0x194430685731902 0x156417c85630c9e) (w 0x20cc4098e29032e 0x122a2acc8e311aa 0x147c33683471b6a 0xc0437f8c888ac7)) (q (w 0x23fc33688990cce 0x85c5d1458d800a 0x163428e8ac70a2a 0x205c0cb80a706d2) (w 0x353c2ac8563106e 0x9b210bc0050a3e 0x11b41408b0b0066 0x38c3ef8369099a)))) (q (q (w 0x2d6410c80a700de 0x65c2108cd11b5e 0x1ac441288451432 0x1448f8d610e86) (w 0x156410b890101be 0xdba10bcd4f0a3e 0x97c327870f0622 0x17ac2bf85ff0496)) (q (w 0x17cc557859d0b42 0x1454291841b0822 0x13a459784a91a8a 0x147c1908d4f042e) (w 0x42f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(2,95),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(18,8892371089404626256054),(21,1094501713648107550),(23,116009685147786),(25,128106460790951),(26,85772108693537),(40,118210789040295),(41,837755302798901281),(42,114363102224523),(44,1094495120404078731),(45,596758130965132864893041705099),(50,3383424),(51,117660227911766),(58,100949106390483070995275783),(62,193138594659002634868287946758),(63,4746623651378161915606843670446138),(64,596749970715936040035852312712),(65,1040445877024596103),(66,138554572284025),(70,114857251103395487123996730),(74,927837191354318991),(75,13577366650333038239821),(83,1425502),(88,9335137998015349260457),(96,9187577560622265974936),(101,104581381609640746623664154),(102,1103483621920210973),(106,8966158071747718054092),(109,6789217058629136621718),(111,9298140883638609731611),(115,9187573055923731357870),(127,118477903405421912725274630),(136,64078972100324597892792456),(151,123615100178952994481725446),(152,1711436585461702685),(156,13651113095330943262770),(166,1825580289944514897476308764278790),(169,8966104026352293486731),(174,837756402579759239),(175,981871590655615111),(176,981886983952629915),(177,14228791503),(181,139104932528309),(182,1094495120404373705),(187,132505043984537),(189,8966135553199758000274),(194,128657491869899),(195,1121523858953175072),(196,114856808354507320143331387),(201,711654513233231905),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(235,194621209362531),(237,69291121041790809157236568793710542871),(240,1324087979945549830),(241,1324114368224616454),(242,8892398125847945208020),(244,623993417178057513059625566343),(247,819750800968704134),(248,74960116142588953004081182),(249,1049465169229701254),(250,14429577351),(253,7302553858654636807934968194465862),(257,111230030769545052141977658),(263,128105185681579),(267,623995230935685793729618346043),(271,1342104577746755594),(272,1342130966025822218),(273,1139543761263190223),(276,136355549028477),(279,1058470170803527819),(280,837765199746654346),(281,1053937981860438154),(282,1053944578930204810),(283,114363101438023),(286,16309092526),(289,38689869402176441069002778),(294,626472622208528154501192302766),(296,1085497266528559277),(300,129206173802669),(317,277328793864097631546246447120),(321,1040449725315235974),(322,69823399119559065517736070),(324,85771570913311),(325,131953275027600),(326,539785383180654226184255823894),(328,2028404386284037923462673126735878),(335,11289668611578937106450),(336,282280554095039643588122443794),(337,282270278373146871828672757766),(339,1058466322915647630),(341,1099011913835569335),(344,837769598330101906),(345,70730204155700337332338718),(346,1414199006430904346),(356,15705358563),(357,134702188298408),(359,4422075381112613579960434238414870),(362,1558295504352665631),(375,3772926850426921886609963504558111),(379,3357676749022323531798),(386,41875570507361162824796855112733794363),(391,614054529363309102598229131288),(398,7785206092680902475807),(399,3449203),(403,37783101309053013278146619),(409,4722789853673566847002),(410,63145348290971402350547985950191345693),(413,576512435457507354),(421,2515308503280075520234416035397666),(429,2515266397298923014271456770277404),(431,63144820480378256494269469948987793442),(432,38689869460746878073749542),(448,1711436585461702715),(454,277328795044833386145847509058),(460,120410348306460),(466,12027664488512367419398),(469,5111763977949249885291113175703610),(472,9187577560622870315189),(476,113813010899089),(478,599232500292500700848365093064),(482,891425031574052344718489354278),(500,12175256455500821782538),(501,6775141880085588885621298107613254),(504,614073271440088738745372901406),(511,68723436552224),(518,68457777383735339923533166140278956061),(522,62871706699349633019265160),(524,4243161012353010024470),(526,130302598029450),(538,981871590655082529),(546,1053928081825472543),(547,9298280542513844240584),(548,702645106968354844),(549,247613398288011824690650169360),(550,14610325754071552163856),(551,5111761502068101268229460528152607),(561,14228791441),(562,132505379938449),(565,1085494517279621265),(576,63145347830456800377844448818769518618),(577,4665486585323835895321396194533405),(578,12470512453668838203410),(581,73446966471071577236004890),(594,75264229273503114548084790),(597,134704336044232),(598,7859263322892843270280),(605,9187523510829667803318),(606,12617969311018801094687),(611,968389382095683719),(615,139104932962536),(620,75264598370525719458685079),(628,76171292811814381505069212),(631,9187559530829721493704),(633,8966153565948933161160),(640,16980336840),(641,14698479773),(649,16980181149),(651,9298276039463032750258),(652,73446966471071577236004893),(653,133605361377489),(654,75264598474116210959696072),(655,159),(656,1080947483117223969),(661,194620672491619),(662,194621209395299),(663,1441220604195176496),(665,16242262243),(666,16242229475),(667,837771247731761298),(681,224308023345251),(683,117570471175457090184601610),(686,9150422813659485626426),(690,1139547611097530576),(691,2454431560583041301546289728946210),(695,2271889873848535090615370251567138),(696,136904701452472),(701,1121524415823773900),(707,7017998479299016757760075512365062),(717,792729752825872427),(721,38689869442725882091987023),(731,14905473674646081077292),(732,2515288693821595256373964144181282),(733,13429788193594314154028),(741,76473745650166568704188588),(742,9298244509318241714380),(747,1058462474557808840),(749,623997044361407779714067169424),(761,1085496718383546573),(765,1878064824006098994),(768,134705611301043),(782,2434178864865948503441732438204450),(783,7627107077052457967525339045756980),(784,921139219441970303187357696050),(795,74962367019223544285446278),(797,702645114417455132),(799,16175030481),(806,1121530463808970936),(809,136905573728361),(812,139102651015367),(819,28992077918),(826,14351864145614343323654),(827,8486466158039661658246),(828,14499438098204019736582),(829,1540282755446235158),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,69521130771167260804972683),(836,3449143),(837,14020646993490135195708),(838,3514655),(839,3547451),(840,9187577560622870315190),(841,2269453),(842,1085495067773624465),(844,2028466291749516060052333485178886),(846,11806492734449621663761),(848,3416349),(849,136905372541104),(850,3547421),(851,1058466323049701515),(855,38689574254288305488388125),(856,3547423),(857,14499591230488700059682),(859,14794739135668052885538),(860,4125806661722910743014263376384913609589063714),(861,3187015),(862,139104933011640),(863,10884029392041627942946),(865,8670987639222433071242),(867,30225285546889652440727562),(868,139104932995280),(871,118211460325511),(872,1396182408629731366),(874,571983915489858026226276548746),(875,3383607),(876,3039543),(877,118211594166431),(878,1121529911972372658),(879,1292563883072208918),(880,3547447),(881,1441220604195110944),(882,3383611),(883,4722789854223926706202),(884,1085496716705767594),(885,11843327642267988451354),(887,8707921672962785788108),(888,927827293534535741),(889,711649014735487006),(894,316941061880069820791631560718),(895,3547457),(896,132502963200081),(897,1612413468148555846),(898,14647165200672710262850),(899,3285347),(900,14942313105852063088706),(901,15052993570294320398402),(902,3318091),(903,124806650757288),(904,1117024664621293736),(905,614091710621479308325842731142),(906,136903493353653),(907,10738704529),(910,1139547611030405333),(911,3514703),(912,139103724757191),(913,136905506594969),(915,264946674384197307520698761233),(916,12507189738243388162054),(917,3383639),(919,4746653365566915466453483746058440),(921,3514711),(924,316950432973840415855403941948),(925,138555177189608),(928,3514715),(930,1089951383434608754),(931,1080944184179867760),(932,702641815480746012),(933,1116972981198831736),(934,1053922586415644778),(937,11437373169657520209951),(939,10551947485558790660121),(940,9187573055373639852232),(943,15089945614031377539106),(944,10551929453568162258970),(947,3383659),(948,3416427),(949,32342381659918175750930474),(950,1049465722005807314),(951,15089999657227509891106),(953,3357640720225304567830),(956,1666466566462398514),(957,544987235649716256),(960,3416435),(961,117653515804703),(968,13872496542763753201720),(971,3449209),(972,4722762847470307696671),(974,14161633480),(975,9335137998015014060238),(977,4722929494952654913596),(978,122408203798455938494070850),(980,139104933011625),(982,1558295503815794719),(984,12765570287405265018909),(985,1711502557166149692),(986,16980451527),(987,1049465171444646094),(988,11585118260681968443421),(993,16443343048),(994,9298240006267967594703),(1011,684627416971264024),(1017,16174547089),(1028,626470808782878213465190285513),(1044,16644423809),(1045,596757224307841808043638653062),(1059,3712072192162342348069982219485208),(1060,69521130735134064464044180),(1062,819735405792378934),(1064,837749804301860922),(1067,1139547611097276592),(1068,139104932995248),(1070,981864992377716826),(1072,1414162721943052317),(1074,100949254004974105169363023),(1076,1089990971021189321),(1082,1135006073687965820),(1084,118211392749703),(1089,1040445877025063113),(1090,136351656902713),(1091,1094503917571096746),(1092,13959897233),(1144,117570471193471488694116358),(1174,133605361377478),(1175,112712156160054),(1176,196819561537603),(1177,196819561537571),(1178,113813011112078),(1179,623996742093032377856596467912),(1180,3383655),(1181,3383583),(1182,2629919),(1183,11843233051280771596310),(1184,576512433376854048),(1185,10551947470165694996502),(1186,14020102025498287628317),(1187,1058459725644046478),(1192,1094503917638443206),(1193,4464634545523806421080),(1194,8486484160886587252763),(1195,28723642462),(1196,23287824478),(1197,4722722284834474115089),(1198,4722789838828884639758),(1199,27717009502),(1200,4722911475605470642232),(1202,13872528070710125060121),(1203,11585118278274758623261),(1204,594245071879327059109264850984),(1205,4722911482202540408888),(1206,3481959),(1207,1094498968695120058),(1208,118211526967441),(1209,1085496717980852429),(1210,13614052928362477994001),(1211,116562259992721),(1212,38688983890906357032017937),(1213,9039999100585275711690),(1214,4722789852024635015190),(1215,1080949679992578107),(1216,792347517355773034457127649312),(1217,118210788794503),(1220,113812742217870),(1221,623996742093032377856596476104),(1222,138555110105273),(1223,118211527385238),(1225,72846340956976084891861126),(1226,13208413748962376736809),(1227,139104596893867),(1228,2629947),(1229,5132063720829809803317181830267030),(1230,1139543212648317130),(1231,316941062027643773381307973646),(1232,16174932128),(1233,136905574195401),(1235,38690090848697360352739384),(1236,3481935),(1237,138549069357086),(1238,16174882976),(1242,3383643),(1243,2842939),(1244,3416379),(1245,2580767),(1247,1134987379708313724),(1249,16980254927),(1250,16980238496),(1251,1040449725382910154),(1252,14698553551),(1253,28186771550),(1254,2072776),(1255,1139530563230318670),(1259,2629943),(1261,3449175),(1262,2810143),(1263,2596457948433337590067419230625852),(1264,2547999),(1266,108207347069405839422177310),(1267,3416445),(1268,819743101433790518),(1269,14315123807345938333762),(1270,120410952876179),(1271,1062978718233223343),(1272,1139547611231699122),(1273,1094504467595583658),(1274,16980517073),(1275,3416411),(1276,3357699279667662995478),(1277,4243161012903638253594),(1278,1134993976173994014),(1279,9335174030106943537182),(1280,136350046101534),(1281,139104932995305),(1282,139104932995256),(1283,968388282987126926),(1284,136353804197974),(1285,139104933011688),(1286,16616688732437931716369072554770653190),(1287,7932928698149116207240),(1289,62871780463815627174445190),(1291,8486484121853924925523),(1292,138548934582331),(1293,4722888963654916227154),(1294,1035930179346415677),(1295,1089973374874959933),(1296,2535600816102142132265419658395682),(1298,13208413754460270542886),(1301,8633787858466026315806),(1302,8929278060856559296542),(1303,118211795402899),(1304,132505111175335),(1305,9335169526511208620205),(1308,70730204160228680669446282),(1310,1703969),(1311,833263249520951440),(1312,563013729122713632),(1313,1445725857519665212),(1314,3121515),(1316,1135039612953878729),(1317,1396217599444312114),(1319,9335174031210683621558),(1320,579425459663930110651060027592),(1322,2028404384168011861222355525255174),(1323,9298275992726473170974),(1325,1117021357562339383),(1326,13651153631026661179442),(1329,129207784546506),(1330,132505379938511),(1331,1711436585998639164),(1332,10551929453568162258958),(1333,549957784193497929607120731413282958934050),(1334,1058466322848465038),(1335,1058472916629209118),(1336,11806492734450561318944),(1338,1139543212648317098),(1339,13651108582383788974135),(1341,3481963),(1342,11585073225236054728730),(1343,932341339932188702),(1344,563001634427650090),(1345,1085497268072218825),(1346,132505110683753),(1348,14698537120),(1349,2028466290842674116885172300431366),(1350,1058466323049865370),(1353,1711436585461702716),(1354,123615100291544634567647238),(1355,114363102445727),(1356,118211393167510),(1357,118211191832711),(1358,118211393192086),(1359,1094495120404332698),(1361,3449191),(1362,1040449725315760270),(1363,968390482010407111),(1364,950361788171845811),(1365,936862535503962271),(1366,1085485721589465289),(1367,9150670557827942711496),(1368,1441220608355901472),(1370,1794248),(1372,16711614569),(1373,833265998635532440),(1374,1121530463741853896),(1375,132505044336838),(1376,1139543212648169648),(1377,1135039063265132746),(1378,1040449725651370188),(1379,16174973137),(1381,1679520),(1386,896342341883292443312474710090),(1389,1711543788650274848),(1390,1950089428668399638),(1394,133605361377430),(1395,16309305557),(1396,133605831172309),(1397,1058466322915647686),(1398,122407096840658888262115334),(1399,136905573867689),(1400,16712106153),(1402,1094502817254269082),(1403,10551929440923711389721),(1404,2842911),(1405,4612231017210527285304),(1406,837771247530205330),(1407,15772434637),(1408,63144820480378256494269469948987801634),(1409,127007620407462),(1410,1099011915513651410),(1411,26296202859679909463449614),(1412,1441220603993653277),(1413,1135039612953886928),(1414,13356005721448725102666),(1415,62871485144761566481203340),(1416,109413823348873),(1417,1121528813870252208),(1418,86441553801710807428620317),(1419,28455207006),(1420,4612194984016132948048),(1421,1638557),(1422,931027632500442595834974175257),(1423,12765628834200219279389),(1424,3948044634570608992298),(1425,86441664356061815668711446),(1427,27918336094),(1428,35063091961365645899743306),(1430,1139539913509298381),(1431,1035946125889749192),(1433,4722789838828884672534),(1434,26296202859679909463449626),(1435,8486466158589753508040),(1436,38689094571355955815170065),(1437,136904768413865),(1438,931042135182645058132356423741),(1439,284753715345052483775252078606),(1440,1121530463809020113),(1441,1085494518957400233),(1442,37783396497502685851615326),(1443,38689094625413994817773590),(1444,4722789854223926640666),(1445,25569525854),(1446,576529479565672542),(1447,1135044011537080521),(1448,1950127361886519325),(1449,127008023134415),(1450,11806492700365566509081),(1451,1121528814205984976),(1452,10551893412126692425745),(1453,819754099772031030),(1455,14429085719),(1456,282280554205729115229634494482),(1457,9298244509316563935374),(1458,14430126215),(1459,15906537672),(1460,136905573720217),(1461,114363102478471),(1462,98968060395688),(1464,13208413754460270772294),(1465,86441664338046867269173273),(1466,136904701657257),(1467,9187577560622870356153),(1469,119861130453138),(1471,8560329705974331457736),(1472,1040455772629491847),(1473,136905574195431),(1474,1950129011422593056),(1475,262473513392650549699564290058),(1476,1044962120431968431),(1477,9298276039463033012434),(1478,133605831123122),(1480,13959946385),(1481,8671005660219757420744),(1482,810742502202212376),(1483,1121528264047263861),(1484,1139547611097555113),(1485,11806492700365767835677),(1486,96718788480621196274278425),(1487,932356186829086859),(1488,9003105606939157643476),(1489,132505111470256),(1490,76473708761179823500034248),(1491,13577380161132188794897),(1492,12416606363),(1493,1044962122311000233),(1494,264950604278852041168223092815),(1496,8634058125577939419334),(1497,12281397278),(1498,7896026205551489114135),(1499,8560329705972183711912),(1500,1121529914053157077),(1501,1094501717474189519),(1502,936862535235526815),(1503,1711438235534458909),(1504,76171477315273469722001586),(1505,132506722099376),(1506,16980517024),(1508,98967724851368),(1510,8377239354493023089999500712058906),(1512,2454453842596057850413397265711122),(1513,71032730812578761746538634),(1514,9298280541963685781712),(1515,76171292834334579537576138),(1517,1657386792259280913),(1518,9187573052624927908041),(1519,576512433376919584),(1520,129206173704365),(1521,1121530463137849543),(1522,1292603465826500640),(1523,129207783759947),(1524,4722929496597962424349),(1525,4612231017207439818781),(1526,16712106041),(1527,601707171482019217629267410998),(1529,7932676464130564243479),(1530,14428987415),(1531,11806492698715963465745),(1532,8855486620551492485288),(1533,13318846477486608433158),(1534,76473450479738995181469900),(1535,277331515939597768003812868140),(1536,86441664446133808216064017),(1537,4722789853673969418269),(1538,2535581007851665260734022372622370),(1541,16711614581),(1542,114859759901063630058643488),(1543,563001634427633696),(1544,1558295504352436253),(1546,13208337187768711700559),(1548,10551947455322220896270),(1549,986403230916870298),(1550,4722789871267900284957),(1551,576519582283087951),(1553,856755460423944311859510370378),(1554,118211594150041),(1555,1558361483170791515),(1556,986406530055807183),(1559,1089990971021230278),(1560,1089998118048161993),(1561,133605092679827),(1562,1085494518957547718),(1563,8966203116541158547657),(1564,1121523315976626377),(1565,76171477315286115515269330),(1566,132506990485703),(1567,132506990485680),(1568,118210788843673),(1570,1094504467595583690),(1571,7627107077052457967525339046019156),(1572,1139544311555875029),(1573,118210789040281),(1574,1139544311555596466),(1575,1121529913046376658),(1576,1085496717980950733),(1577,14429634631),(1578,981871590654828571),(1579,12618090910408166268998),(1582,127008761258150),(1583,8966180598543021719758),(1584,127008022642823),(1586,9335137998014275797193),(1587,5132051339918259620950751416254652),(1588,1855553418979311648),(1589,136905574121529),(1590,11806479223655571611689),(1591,1121529911972421813),(1592,12618090908207934595091),(1593,1089990971021205705),(1595,1121528814004502732),(1596,1121523315976560841),(1597,133605092409491),(1598,1135044011537342695),(1599,1135044011537342665),(1601,9298280542511964815540),(1602,1139544862318100653),(1604,11806492736649853075488),(1605,1121528814205788361),(1606,828762947891413043),(1609,127008761233513),(1611,797232803033186448),(1612,14295613568),(1613,1121528812326559913),(1615,1139543212648366292),(1616,133606368133333),(1617,86441553801713007995387935),(1620,14362820694),(1621,41875712504042078660114793304267882552),(1622,13208332681419164295238),(1624,13355924648406880313355),(1626,136904701190297),(1627,9187316319954551423129),(1629,1058466322848276625),(1630,14228775072),(1631,968388282986668167),(1632,139104060121269),(1633,1094492920844198035),(1634,13651113095330338922551),(1635,12212194965348715659298),(1637,118210788909194),(1639,98416425255046),(1640,10551947470165694996494),(1641,8966135548799832473746),(1642,1094498968963571890),(1643,73450582456316567458594962),(1644,8523413684433464967302),(1645,127008023109782),(1646,11806492700365230940177),(1647,6789122481387425939603),(1649,1053941280395296874),(1650,136903225057464),(1651,1040455773166624934),(1652,986403230916862106),(1653,986402131404865678),(1654,1040449725651321031),(1656,111829918476942290041921591),(1657,129206173147179),(1658,11437499272096421175334),(1659,29922832695026112912244742),(1660,968390482010407062),(1661,128107534688406),(1662,1121530460318908568),(1663,8634058129426230091926),(1664,19949416044135956002979846),(1665,1121528813870399654),(1667,14027448477),(1668,13892845725),(1669,13892845713),(1670,1049465171377447046),(1671,16711852216),(1672,1121528814205796553),(1673,111829881547431942942285874),(1674,129207784546474),(1675,13825851550),(1676,12322888959833724805134),(1678,7600896314770914394139),(1679,8855274911783164182555),(1680,1085496717980573866),(1681,563013728854081565),(1682,96723363809080383468142640),(1683,16913399937),(1684,1089970077414260850),(1686,810742502202261534),(1687,9298276039463032791218),(1688,495226796502223161188336926854),(1689,1094503917571063974),(1690,1094503917638443174),(1691,1139539913509036205),(1692,132506722140336),(1693,1139543212648366256),(1694,12322906976431257542726),(1695,6774904225824438227951665614864398),(1696,9187577528733475963032),(1698,1135026967093182620),(1699,1139547611231781052),(1700,8486321992267675230262),(1701,2028466291749516073564784185065478),(1702,1058470170803527855),(1703,138553096478876),(1704,7933045807683017572498),(1706,1085496717980590253),(1707,63140865388220204789723465664258441250),(1708,13577348635934797389872),(1709,1085494518957547689),(1710,7416311777694326096017),(1711,1121528814205984944),(1712,1558304301049831450),(1713,1139544862318485692),(1714,9335147005214604058805),(1715,1103452285839327292),(1716,13208386729564038815782),(1717,133606435250389),(1718,1058466322848104590),(1719,9298194954321929101383),(1720,1010267275345448851108805279782),(1722,9298276032309361516649),(1723,8707921672960638042284),(1724,1765440743427858438),(1725,13355924648408021327914),(1726,4612208486017445126173),(1728,62871780364736984255660168),(1729,13651113095330339184727),(1731,98967590600871),(1733,30225396254380090508771338),(1735,113643749955257346237980728),(1736,1099011914909573335),(1737,133605361377415),(1738,139104932765880),(1739,247604330274300416515931127814),(1740,563016481593081916),(1741,8486430102296889712670),(1742,71032878391039350506381512),(1743,1040418382992457758),(1744,11437499272096421175318),(1746,98967590625448),(1748,927840490828922958),(1749,981870484633411611),(1750,708167594684214036332414230542),(1751,32342123337929553864810518),(1752,963853886832238615),(1753,14430126103),(1754,711654509138894875),(1756,6862891406993494630427),(1757,963870386016215063),(1758,810742502202146832),(1759,1035926881885814886),(1760,1085495067438088337),(1761,1094502817254269129),(1764,11437373169657520111647),(1765,86441664356074460052430873),(1766,968389380619190406),(1767,11806492700915456532505),(1768,94911671576630870917136428),(1769,122105824769582096451960866),(1770,1819518574713471015),(1771,9187311814154826997899),(1772,1292583126337576989),(1773,16644964481),(1774,837769598330101899),(1775,1035914785915191329),(1776,9187406391946964574286),(1777,13959946393),(1778,208915598770236),(1780,1324114368224616471),(1781,13959930001),(1782,13892821137),(1783,1914089222441812010),(1786,16174547101),(1787,8043618171433854951451),(1788,71335294263840300300902575),(1790,797205859830030368),(1791,1116992773615460380),(1792,4612194984015730294826),(1794,111830250545370408986271794),(1795,139104932503705),(1796,11806492698165737947153),(1797,132506990280849),(1798,41875732783973988844894913459260096719),(1799,117269494108169190139822114),(1800,136902688047273),(1801,12765664862997775114269),(1802,711652309847171095),(1803,1441253597463445536),(1805,1116992772810154000),(1806,614073271440088721703009779742),(1807,1135039057962598461),(1808,8855419025868774957083),(1812,8043708243427744768027),(1813,136905372786872),(1814,8043744286519219970071),(1815,1135043456009175101),(1816,6863008500583537827867),(1817,1855580361846095904),(1818,13208332681419566997542),(1819,16616688715104353277841031299877453839),(1821,1117005969499996217),(1822,1080962878159519856),(1823,111834677736913307106238519),(1824,122407096840672632358789126),(1825,98967926169768),(1826,73450582451812417672675496),(1827,7626800101776549144912080545464376),(1828,8966099522201434030248),(1829,708177872841491411418101317646),(1830,6862891436128740794384),(1832,9150566947541339070491),(1833,940910601039015841513018605628),(1834,264947581521495545993985474574),(1836,614091105900292572028834799814),(1837,9298140900131283918875),(1839,708167594684214036332414230550),(1840,4722929496602325114974),(1843,10537345169),(1844,130304208887976),(1846,8855148809893817745441),(1847,100949475365900790123339790),(1848,8855365009067432214672),(1849,1540348726613663766),(1850,9298253506070055223452),(1851,8966153568148090634440),(1853,1499230),(1855,109412029908202684592807978),(1857,1139497027656360073),(1858,1139547059864403996),(1860,2312442299146564760276648040136722),(1861,1302622),(1868,118211393020039),(1871,927825091356794911),(1882,936862535571259531),(1885,1094498968694874259),(1889,133605092925590),(1890,1094492920978464918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10866688af90f59 0x24fa182c3210609 0x15660028dcf01d6 0x156444a83691a2d) (w 0x26b40c881af0fe2 0x2c6c0a383470cda 0x158e47188d51066 0xfc458d8dfd0d45)) (q (w 0x122a1f8c0050cda 0x51c336858d868e 0x26b41b4819107e2 0x3ac14643f19636) (w 0x20dc3fa88990cda 0x6bc0c8836907e2 0x345c58d89ad0362 0x31c36e892a851b))) (q (q (w 0x229c6a888750ef6 0x14137836904fe 0x74c59d8bc087e3 0xfc41b7828705e6) (w 0x1edc61e89930b82 0x11c426484c516ca 0x2d6435489f705aa 0x240442287df028e)) (q (w 0x30dc1908563051a 0x6c40d781910a12 0x147c1828b1b135a 0x189c5c14217842e) (w 0xc160028e7a851b 0x2f841f8c4171745 0x256406545638822 0x173e1a38e528b2f)))) (q (q (q (w 0x1332193c3e1064d 0x142428685dd99da 0xdac4428dff020e 0x4f433386ff1912) (w 0x1410b82290b1a 0x207c193881c8c6b 0x199613c87d68c8f 0x2214290852f064e)) (q (w 0x1411486670dfe 0x13341d68e708a43 0x14860c88521020e 0x148434dc4630a49) (w 0x142431a819106d6 0x163409e86470a1a 0x8a459389e70b9e 0x20f2290c005042e))) (q (q (w 0x173c290883f064e 0x85c1148b2713ce 0x144ef4327800a 0xc9c0a3858c8a43) (w 0x2c02193c2170452 0xd1c31acb1b0782 0x218c4828919123a 0x173c323838507c2)) (q (w 0x27dc4f3813d09c6 0x199c593858d0dfe 0x2e2c23880050452 0x85c19382c915ce) (w 0xc9c5a58188864f 0xc9e00282170452 0x204a28cc34f0a31 0x146437f89e70c6a))))) (q (q (q (q (w 0x22fc46b8667164e 0x2384002834710a6 0x308a2c6c22911ba 0x9145ff84090816) (w 0xdac45083010a5e 0xf040a38619107e 0x2c6c245865f0cba 0x162c465881f068e)) (q (w 0x1bfc28c83270b1a 0x2c9c4f389f70cce 0x85c11489570e3e 0x77c67b4635800a) (w 0xdac2a3854b101a 0x36d42da861b0736 0x2c042b0814b0292 0x206c245865f0cba))) (q (q (w 0x201c408834718da 0xc9c2c684e91032 0x279c33386ff0a32 0x8a44e58aa3164e) (w 0x5260028635042e 0x217c58d83c11809 0x14b45b8414b918e 0x2c04342839b0ea2)) (q (w 0x52c2b089331262 0x317c2da853d18da 0x19742d3861b0c32 0x1bfc2c585f10cbe) (w 0x2a8c59389e70cce 0x2f5a0a5c0051396 0x1ad60028c3b184e 0xc9c2c683470295)))) (q (q (q (w 0x52431a82170452 0x52e23485248293 0x39046e94635834e 0x2f6c03a8d250402) (w 0x18d43ee82790886 0x51c2da89151086 0x122c32f865d0d6a 0x2c6c1a385090a1a)) (q (w 0x233c48589231046 0x1c7c3ba814910de 0x146437f89f713ce 0x199c593895712be) (w 0x85c193858d0452 0x7741714075800a 0xe6c1f541498606 0x317c0e488f70e1a))) (q (q (w 0x11042d385b50c36 0x2c0432f865d0716 0x1bfc4f3871f18da 0x162c3338b2712ae) (w 0x235442d88f51186 0x23ec1148005068e 0x85c193807511fe 0x14342bd864a80eb)) (q (w 0x197430682298a12 0x279c2e78647068e 0x1d410b8b270a32 0x2c6c2744303800a) (w 0xc0e03a830317ba 0x353c55e83470f65 0xf4c51e8c88864f 0x1834327864b05f2)))))) (q (q (q (q (q (w 0x279c33386ff0cba 0x2c6c1a38005164e 0x1459389e7064e 0xc0e10b80750606) (w 0x15e41d685ff0aa9 0x8a458d8ac5064f 0x31c57e439b8a1a 0xc0e336830287d7)) (q (w 0x122e325854f0c05 0x20dc44c8dcb0fe9 0x1f441b683690366 0x6443718279014e) (w 0x122c262457b800a 0x1636254848b895e 0x1eac37f86b10af5 0x205c2748d450312))) (q (q (w 0x85c2c6839b11f6 0x2af20c4c30300ea 0x23ec3358d4f1ace 0xc0c0c48347042e) (w 0x303a0c4c00500ea 0x6440d887d104f2 0x290c692439b800a 0x192c17c82790c1a)) (q (w 0x118c1e98ce50fa2 0x142458d839b0a4a 0x23ec33580750312 0x1d61818347042e) (w 0x19cc27480df0b2d 0x1410b8075124a 0x27dc35a891e8313 0xc0e0028b27183e)))) (q (q (q (w 0x11c418183270451 0x14242868b1b158a 0x19cc48088e30312 0x62610b8075124a) (w 0x24046a784831049 0x62410b89250ce6 0x52a114c00500ea 0x1dd45ed87df0362)) (q (w 0x19cc4718d7512be 0x2fda181c005124a 0x199c13c88030dfe 0x33943ef8c4105f2) (w 0x69c2928463079a 0xc0c28489250ce6 0x1d40c482291636 0x1f7a0c4c005042e))) (q (q (w 0x19cc0c881b112f2 0x1f7c0ce89788607 0x2114181852508c6 0x238c11485090312) (w 0x85c49286731202 0x65c224407580ea 0x85e1f08b0c8313 0x1460f87b11039)) (q (w 0x8a60028b2713ee 0x23ec3e8856117b5 0x8a43ba88ff11ee 0x1f42181c00512be) (w 0x8a437f881719ba 0x3102193c0050cce 0xf621cdcde3079a 0x11ac2ba83ad014a))))) (q (q (q (q (w 0x11c472f82b2814b 0x1467d87b701c6 0x112434a80a68893 0x26b40c889570d1a) (w 0x2b1c0da80a5000a 0x14401240a5935a 0x15d41d684838ab6 0x20cc5f982ce8af7)) (q (w 0x1419088d51c52 0x180c2388326859f 0x179c69c866104de 0x1a34224850f0a0e) (w 0x15ec16482cf12ae 0x26b40c880a50366 0x143c4e68507158e 0x296002851f00ea))) (q (q (w 0x204c3f8830d1805 0x397a193c00511c2 0x11c441e84c901c6 0x27dc6da82291ac2) (w 0x144ab868d164e 0x1fd45ce88168453 0x199c37f822911fe 0x64a193c327000a)) (q (w 0x52e19381910296 0x20dc3e88dab16b1 0x144ab82290d1a 0x11a44444193859e) (w 0x20cc0ce87cc8453 0x96c12b8662859f 0x9ac2ff805f00da 0x2c0c2aa802f04ce)))) (q (q (q (w 0xc0c4c783cd07a6 0x131423882cf014e 0x64c0c88525079a 0x584052814b0452) (w 0x273428581850a3e 0x1403a83210a1e 0x52e33888e0814b 0x20a20c9c67111fd)) (q (w 0xc743db425786da 0xebc4c1430399f6 0x17c24a81c3063b 0x97c13286030c0a) (w 0x34e403681b50cc2 0x20a451986950bce 0x58450082c90606 0x26b412b857b0322))) (q (q (w 0x2940c98ddb158e 0x142c283850f139a 0x2960c2832100ea 0x132466980c70c15) (w 0x1436f817c82c3 0x95e140846a8387 0xc9e06c81050249 0x211a1d7c30117a1)) (q (w 0xd1470e837b061a 0x38c5a388051086 0x1bfc27284710992 0x12cc593866713ee) (w 0x112628f80051b6a 0x327c4e685750605 0x11246ed8a010a0e 0x29605280750a3e))))))) (q (q (q (q (q (q (w 0x187a181c5bd187d 0x143c05244498f1e 0xafc1d740a580ea 0x2dc11c816706f6) (w 0x2d244a086a10dfe 0x2c9c3338b330dce 0x20dc6d58005068a 0x64c28788170a3e)) (q (w 0x17c405288f511fe 0xc2433e40a580ea 0x1d043d8863a857f 0xe44231839b12ae) (w 0x14941e684c508e2 0xcea1cdc0050322 0x1314238839b1b6a 0x1d44e68525079a))) (q (q (w 0x143c00280a50322 0x2f146ed439b80ea 0x118c0d187d0875f 0x141c2878525102e) (w 0x2940c883af0736 0xbac06040a580ea 0xb2429284d90c0a 0x27342bc83d319f6)) (q (w 0xbae311864b0d7a 0x2dda1cdc075014a 0x19cc5c243af8c46 0x201441f8743068a) (w 0x146da82f709ca 0x19cc5f28b2288d7 0x205c47d8837068a 0x38c0c8818b08d6)))) (q (q (q (w 0x15f41e98cfb0a4a 0xbe4311864b139a 0x143c23880050d7a 0x1af41cd83af0f6e) (w 0x1d405286230c96 0x58456282c880eb 0x319c6328394814b 0x36d4197439b8b7a)) (q (w 0x1409e8bcc875f 0x15ee002894088d7 0x163633686711255 0x22444da8b1f1765) (w 0x9bc584877b0dea 0x1fb4186800507e2 0x22d445e880f1176 0x9bc2bd45979156))) (q (q (w 0x35140c8858d07e2 0x2c7c42145cf8a2a 0x26d44708823123a 0xdfc49786f50ef6) (w 0xfc41378005110a 0x165c2e7836706c6 0x64428a858d00ea 0x4d439345979a8a)) (q (w 0x22d4407882f0f92 0x1dec71745cf9156 0xfc4137857b125e 0x173c002858d06c6) (w 0x6442cb81a90366 0x165e03a85151a8a 0x173e0028e8b022d 0x1b412d82530bd1))))) (q (q (q (q (w 0xce419b809500be 0x173c612807f06ca 0x1734179843d08da 0x333c06383970a9e) (w 0x181c26484c5165e 0x12a42578ae71536 0x353c03a85970726 0x149c10b405f830a)) (q (w 0x1e8423887671716 0x22dc1ac808d0a42 0x22ac45a88bd101e 0x145ef406d8b1a) (w 0x144428bde80ff 0x2561b2823c811b 0x17c6a7807500da 0x1f8c0d0880480db))) (q (q (w 0x1bc447141858312 0x247c35788448313 0x2cca129c00506b2 0x76e0028b2703b6) (w 0x4d441287a31039 0x140f881db1c42 0x20fc5a5813083b7 0x140cb8845107a)) (q (w 0x1da43068ad484b7 0xf845938e61183e 0x204c40e881f05e7 0x142c6825b104a) (w 0x85c522813084b7 0x22d445e880f116e 0x25f440643399156 0x76c0c482531bfe)))) (q (q (q (w 0x626002858d06ce 0xaac0c4836704b5 0x149c071828f0672 0x12bc57384c90c0e) (w 0x1d402f806d0952 0x147c60e882e80bf 0x13a46a78b2f08e2 0x1b60028075101e)) (q (w 0x626333830116a1 0x1b20edc4a9165d 0x8f2036c05f0b1a 0x145420d841113de) (w 0x13a40ed806d1a9e 0x209202fcd4f00be 0x62444c406d832e 0x22bc480858d06c6))) (q (q (w 0x17c40b88ff00ea 0xd9c41b4189800a 0x1d44578189032e 0xbca02fc05f102e) (w 0xbe45844189800a 0x197430682538c9e 0x1d0c4da86ff0f42 0xf84336835909c6)) (q (w 0x22ac45a88bd101e 0x240212dc005115e 0x25412d42f38cda 0x11c46a2819100ea) (w 0x14745638bd5165e 0x20ba12dc05f1a9e 0xd941b688ab089e 0x96c6a78075047a)))))) (q (q (q (q (q (w 0x96c04a88ae84b7 0x8f204acd4f00ea 0x1e742d083f104be 0x76c28a841b165e) (w 0x8f66a7809509d2 0x106c11e897b1579 0x2cbc0ed879d0a2a 0x353c02f809509d2)) (q (w 0x2561b288ae80bf 0x29a11ec0051ca9 0xdb41d5425b800a 0xd9402f80751156) (w 0x220219cc005014e 0x96a1d5c8af06ca 0xd94053444f86ca 0x22d4335818889d3))) (q (q (w 0x13a445e88b71156 0x626002833900ea 0x6244408075012a 0x1a340758c00812b) (w 0x6c44ab87ed0f92 0x20bc4488191035e 0x2b1c1b683690a4a 0x17c00288ab0a12)) (q (w 0x1d445e88bb0cd2 0x1d7c04b870a8313 0x186432b85611ab2 0x2c0472388b30586) (w 0x1bd43ba87930d6a 0x2c9c4af89f713ce 0x22c442788910602 0x22f445d86691152)))) (q (q (q (w 0xf041b48005116e 0x17c284850d1636 0x1d44558189012a 0x29c1b28005014e) (w 0x64470b4095800a 0x15f44d686a30ca2 0x1dc0ce86fc8313 0x1f2417c80e304f2)) (q (w 0x14942318ce5131e 0x20bc0c488b705de 0x1bfc053800506da 0x2244455866d0cce) (w 0x142403a88bd000a 0x14274805f1636 0x17e0028e7b012a 0xeaa04ac4af1579))) (q (q (w 0x307a0c4c05f00ea 0x22bc17588bb0ce2 0x141c0528471116a 0x38c0e140a58a16) (w 0xeb462e84cd03b2 0x1dc3e442eb8a62 0x9bc14080e3133e 0xe6c181899b067e)) (q (w 0x22ec33888ab158e 0xce6002836d105e 0x1e5c0ee86850891 0x1aac0e1835506a2) (w 0x19c45b980eb0ab2 0x70e00281970602 0x8a43e489750405 0x22dc2b081c30fda))))) (q (q (q (q (w 0x65c17588b30672 0x17c41b6882f026a 0x22ac457884f0caa 0x29c45d83011162) (w 0x29e002880f1122 0x1074055893b1c65 0x375c0fa813516e6 0x45c0da882f1a8e)) (q (w 0x1fb40c58cfd0636 0x1254339819109b2 0xf4c3db88b70a4a 0xbe42be8cfb07ae) (w 0x2f7435e8aef0c96 0x224445780a70c46 0x203c4e685070a16 0x62445580a50a1e))) (q (q (w 0x1d6227800500ea 0x2e42052c0051395 0x143bd40a788d2 0x70e1b288768313) (w 0x7d640281a30f7d 0xcea101c36510f9 0xc1403a42eb800a 0x7d614481f480eb)) (q (w 0xa260c8852508da 0x1d459781db0779 0xcee6188b1a8673 0x9bc03781d904d9) (w 0x1b841bf818105c6 0xe6e00286ff0d62 0x6020bec00502f9 0x140bf4181800a)))) (q (q (q (w 0x60e002818282ff 0x13921d5c00509cd 0x1427143bd800a 0x11a600284be8893) (w 0x13aa25fc0050981 0x1421444c1800a 0x10ae002842a8853 0x10b2213c005084d)) (q (w 0x144ae442d800a 0x138e002873889b3 0x2c8a272c00515f5 0x144be44e7800a) (w 0x13ae002896a89d3 0x199a290c0051689 0x145934597800a 0x173e00289568b9b))) (q (q (w 0x2ca22ffc005162d 0x141994619800a 0x187e0028b328667 0x1daa19ac0050669) (w 0x145404635800a 0x191e00287b08c77 0xd82333c0051631 0x1450d4361800a)) (q (w 0x1ad600289528d5f 0x34fa36ec00516e5 0x145a646df800a 0x1be60028dac8de3) (w 0x1b9a37dc0051b31 0x1470046e7800a 0x120600284808dfb 0x19ea386c0051691)))))))) (q (q (q (q (q (q (q (w 0x1459c467b800a 0x90e00282428e4b 0x269a393c0051955 0x147304739800a) (w 0x1d9e0028e5e8eab 0x39ca3b5c00512c1 0x145a34777800a 0x2cdc209872e800b)) (q (w 0x24a2209c45b0bd6 0x1ac40be472f8cda 0x2a741d580e30e86 0x133a3bdc3db0822) (w 0x2ad419c44cf8afa 0x27d4364872e8673 0x1ccc23446c98e5e 0x36ec5da882c8e5f))) (q (q (w 0x1dfe33688f28efb 0x229a3cac3670369 0x19b4401479b8cda 0x1e9e33689168f47) (w 0x1eae5d086271c89 0x1944313820b1c91 0x34442be82550c96 0x19b447147af8d46)) (q (w 0x17045f085ea8f63 0x1e6c18a87a28f67 0x96a3e7c0fb01da 0xb243d5882984fa) (w 0x179c3128b668f57 0x2b743cd48478c96 0x1f3c14782e70eba 0x193c303854705f2)))) (q (q (q (w 0x2b9c31284a90a4e 0x168412f825a8ebb 0x106c20883f10f56 0x1ec41cf875d072a) (w 0x26ac3d386c90efe 0x1e6c0378b068f57 0xbe414782e70872 0x1d743278607072e)) (q (w 0x10443ce85150c4a 0x1dfc4d587ab166e 0x157c58d85250322 0x211c2b987a70afe) (w 0x2aec30347ab8d92 0x211e31284a90c9e 0x247a3d5c51f0f55 0x1ebc3d548558cda))) (q (q (w 0xe9c41547ab8d92 0x2c6c0d881af0afa 0x2afc3ce84c48f5f 0x26ac09a877a9057) (w 0x209412d819106da 0x17c29286cf0f5e 0x19b43d582f30d92 0x26fc0828c7a8ef7)) (q (w 0x2aac1dc808b036a 0x19b412d877b086e 0x17c29286cf0f5e 0x17e3d582f30d92) (w 0x1c6c5738aa30e05 0x34c2381c3db084e 0x211c29b80070202 0x1d7417383371356))))) (q (q (q (q (w 0x12c425485a10c0e 0x157c3d3864f15e2 0x1c0c65086250c96 0x2d043d3855f073e) (w 0x18945dc877f0c96 0x148c563851d0f62 0x10f4233846d08b6 0x12fa02fc6c900be)) (q (w 0x19b443a410193ba 0x1a8c688820b04aa 0x8c1ec420b88ce 0x189c105402d805a) (w 0x2ad42be864b0ca2 0x192a02fc6c900be 0x17c105c6231406 0x2c6a842e78d92))) (q (q (w 0x11842f086ee866f 0x14de4db86468a3b 0x178635489f70779 0x10dc1df83370805) (w 0x250c6dc43378872 0xfc428a46c982fa 0x1c6e03b81808e07 0xfdc2998ccb19cd)) (q (w 0x9b412d475d8766 0x1d761fc875c8ef7 0x31ca3d5cbf50855 0x2d7c26047af89f2) (w 0xcee27d833a908f 0x3222436c2d10635 0x5fa438ccd1127a 0x21d60998cdd127a)))) (q (q (q (w 0x1d12440c10f145d 0x15f4255474587f2 0x34a2255c6510c9e 0x1612319c3950c66) (w 0x4cc0bf458599f6 0x9462e48250911f 0x2c4a44bc62f1705 0x222a12acb5704aa)) (q (w 0x165a456c84106da 0x8a43ed48e98d62 0x143c4e688210346 0x1bfc3d0835e91d7) (w 0x165c03288b9124e 0x233448483670e76 0x2104494866d10d6 0xd7e49087db033a))) (q (q (w 0x19437f87a11601 0x23ce33683470b2e 0x21046f183d306bd 0x26b447583c1033a) (w 0x6440d188211636 0x65c456435f8fb6 0xd7e1af8e671042 0x1732456c0650de9)) (q (w 0x64438b48eb93ce 0x68441081a50fb6 0x2c6a1afc35f0ffe 0x28e421d47ff814e) (w 0x24be4fb84489227 0x2732498c47905d5 0x10f4213493f8606 0x252623c84c09283)))))) (q (q (q (q (q (w 0x13024a5c27f04b5 0x14a45d6494d95f2 0xe418a812a929f 0x1ff445087d90366) (w 0x1d5c58a8b5901c6 0x325a095c9cd02fa 0xa9c2d280a304c2 0x17c439d495387ee)) (q (w 0x255e2c68d2700be 0x1e8c1cb80ed0831 0x28c0d989ab0872 0x116c4d0805f0356) (w 0x255c2be8ab505e6 0x21220d5cd270b1a 0x26844d581b50f9e 0x10441ca84b11636))) (q (q (w 0x2ad417983970832 0x255c2be8b3707b6 0x17c463e845b0efe 0x12c6693858d00be) (w 0x1e8c077836b0f35 0xe5c20c84b102ee 0x2cdc55a83db05e6 0x116c02f85f118fa)) (q (w 0x16343bf89570afa 0x325c69044b19a4e 0x31f429a8091050e 0x1634693805f0be2) (w 0x1e6c1b1880e8f9f 0x212653486f91832 0x10e403787cf1356 0x26840c881ab0962)))) (q (q (q (w 0x1a1c2018b1b0afe 0x11243a186b10822 0x31f422d8b3707b6 0xbcc02f84790be2) (w 0x1dfc4ab857d156a 0xbca0d5cd270b1a 0x6344d547cf9092 0x26840c8806f0f9e)) (q (w 0x255c2be8ab51636 0x2aa3e7cd270b1a 0x10e468684b1004e 0x6ac2f5841d0f9e) (w 0x11e422487430d62 0x2cdc17983db0d0e 0x255c2be8b1b156a 0x17c2f8845b18fa))) (q (q (w 0x9e3bf858d1a4e 0x26aa055c4110801 0x3bc07d87a30352 0x107633688bc8357) (w 0x17c463e853514c5 0x12c62c68d2700be 0x47c3cd8b690f45 0x276c0b38a7d097e)) (q (w 0x1d0c39e86a50d1e 0x209406f864713f6 0xbcc23c866d1432 0x47e2c68d2700be) (w 0x47c20e8bd304b5 0x2ac2588395095e 0xe7c29a85250322 0x1ec42f88c7d0f4e))))) (q (q (q (q (w 0x17c3bf8d4f004e 0x47a258c58d1a4e 0x1e04117841d1c7e 0x106425f83db0e5a) (w 0xbcc23c81910356 0x6ae2c68d2700be 0x47c2578aff0729 0x6ac3cd8363083a)) (q (w 0x14940c88d4f0962 0x31f43d3839f0a6a 0x1634693805f0be2 0x47e3bf80270f62) (w 0x17c408f8c7f1569 0x47e2c68d2700be 0x17c408f8c7f1635 0x47e2c68d2700be))) (q (q (w 0xbcc23c894f10a9 0x2c2c2af857d156a 0x1e9c01387b10efe 0x349c02f85f118fa) (w 0x1bba08fc11f0b1a 0x2ad425785351682 0x163402f85f118fa 0x2b1c2338461004e)) (q (w 0xbca0d5cd27023e 0x1d6c38f8d3d156a 0x1e9c1cf85290a8e 0x163402f855f0ae6) (w 0x10f401387b10efe 0x2154693811f08ce 0x18fc08f422f8356 0x24bc38c441d9a4e)))) (q (q (q (w 0xbcc23c83e11a7a 0x1634693805f083a 0x10f401387b10efe 0xbce0d58855023e) (w 0xbcc1cf8b7f0f4d 0x119c0d58533045e 0x349c02f85f1023e 0x9c3d8877f0b1a)) (q (w 0x2b1c63e81da804f 0x17c40138c7f08b6 0x47e693858d00be 0x47c29284a90db5) (w 0x19b44df41ab804e 0x31fc63e83390d9e 0x1634693805f0be2 0x204117c11f004e))) (q (q (w 0x1cec2bf88810622 0x31f419c882b1622 0x132409081ab036a 0x12bc32785250952) (w 0x9c63f811f1636 0x349c2c6805f0be2 0x1ac1408d808103 0xc6c0ea8dd704b6)) (q (w 0x2c440d581b50102 0x12bc264864f0242 0x2c6c29283930952 0xce4415873b0afe) (w 0x17c40138c7f18fa 0x47c693858d00be 0x28fc04881b480d7 0x20605181d5062e))))))) (q (q (q (q (q (q (w 0x3c0bb827d0125 0x20605180810636 0xa1c0488a0f0369 0x193c31c82d303aa) (w 0xdac0da40918146 0x2440408177862a 0x10dc051803d045e 0x1ac38183950822)) (q (w 0x1b3c2928b1b156a 0x1cec2bf8c7d0672 0x17c40138c7f023e 0x206693858d00be) (w 0x13240ea81211905 0x22c24d81b5050e 0x28c040800b0112 0xe543818411086e))) (q (q (w 0x1cec19c857f00d6 0x149458d8c7d156a 0x17c40138c7f023e 0x9e693858d00be) (w 0x2ab41d387131761 0x142c4e688691986 0x9c22d86cf09f2 0x13e4105822280bf)) (q (w 0x20602f802700d7 0x10cc02b86730e8d 0x133406486cf0872 0x20432c8163098a) (w 0x13bc6ed4081804e 0x1ac02f40898722 0x17e01380810112 0x1084035c6711175)))) (q (q (q (w 0x9443318601067a 0x325c143815f14ea 0x6341328a010126 0x16041ed806f00ae) (w 0x179c55f84391cb2 0x143c61e8a83187e 0x26840c8845b139a 0x9c6ed84f90326)) (q (w 0x38c09488008103 0x12fc17c80d3023a 0x1a944ed837702ce 0x191c3a1873d0dfe) (w 0x19c44118345027a 0x64c4d081910a1e 0x2f0c13783d1072e 0x142c27c8bb1079e))) (q (q (w 0x376c22d8027139a 0x249a044c3211952 0x22423c86711742 0x64c28383211952) (w 0x13e45d883a90592 0x116c01389cd0a16 0x113c03540899bb6 0x16f4330805f0112)) (q (w 0x2066ed80270102 0x1794532862f0c95 0x8d41b282328113 0x9a048c24b00aa) (w 0x97c14540898112 0x22604080910112 0x2cda048c9c3004d 0x1542e3857d0806))))) (q (q (q (q (w 0x34e58985eb0bda 0x6d208ec6731241 0x192c040411f8632 0x23b423c88fa82bf) (w 0x745fd41ab8ce6 0x1ccc2a681fb097e 0x1e143c383e712da 0x244429485f70c6a)) (q (w 0x232c48388fb1232 0x6ac33988ed10ce 0x282c08e815f0c1a 0x34340e083c10166) (w 0x100c1cb8b6b166e 0x86431e80551762 0x22404880d30a16 0x226013805f0102))) (q (q (w 0x224069c7211761 0x22601380910a16 0x36940948649132d 0x8c70380e10b06) (w 0x6d4003802d0052 0x10e4134818d1426 0x6d2016c081004e 0xdac18d40e1996e)) (q (w 0x74411380e10352 0x8c418c879481c3 0x3692070c0e11b4a 0x384112836d023e) (w 0xf3c32586510c62 0x15404089cd005a 0x9c283850f0a4a 0xc6418b8da4805b)))) (q (q (q (w 0x270c016808881c3 0x15f4528402d804e 0x17ac58985ed0b8e 0x192433140899582) (w 0x322a08fc0890bc6 0x2044e6815f899e 0x1ed45d8418d804e 0x9c28580810ca2)) (q (w 0x27342b885348447 0xb411185c50b3e 0xb601380810d7a 0x2732111c6731c79) (w 0x20401682231c22 0x2040b5818d004e 0xf3c54b402d804e 0x18c418b81b50c96))) (q (q (w 0xe5401685250102 0x9c28785070a16 0xf6c555825a82d7 0x3bc1cb811d0832) (w 0x1ff40da83d91416 0xc6410882131142 0xe540b58e3d0626 0x17c33988ed11f6)) (q (w 0x142c28385250102 0xb4013818d0a1e 0xeac1ed8bf882d7 0x388458a86a913ee) (w 0x228418d81a9107e 0x5dc40f88fb0322 0x143c040864b0af2 0x7440ea802d0a4a)))))) (q (q (q (q (q (w 0xe5402f88ed02d6 0x9c283850b0ce6 0x178458a4213831a 0xc6c0d4883f1c42) (w 0x207c47d81911142 0x188c08e81ab02ee 0x74433988ed0426 0x143c016816b03aa)) (q (w 0x20402f80270a4a 0xa6445b402d831a 0x5ae1ed89488103 0x1402016c0910059) (w 0x326c328415f82be 0xb427c802682ef 0x636338891c805b 0x208a109c6711001))) (q (q (w 0x19cc45b42238ce2 0x89e339881e844b 0x20fa117c67311f5 0x19cc3fe42338ce6) (w 0x94633988ec8497 0x17ac61e80a30871 0xa2e34a825a850f 0x16f45d883cf0a0e)) (q (w 0x13e44d682870a16 0x9c0168091139a 0x31bc1558d40850f 0x6ac08e86230d7a) (w 0x1aa44fb83bd08e2 0x376c013825115ee 0x2fe2155c24b045e 0x188c5058af10af2)))) (q (q (q (w 0x1dcc0d583db023a 0xaac076822505ee 0x8cc09a805f04a2 0x8a405381910496) (w 0xe54113822f0a4a 0x142c28782871bb6 0xb401384f90a0e 0x8fc198402d8122)) (q (w 0x19c448a405f848e 0x29e33989108123 0x896016867311b9 0x1d8c053852703f5) (w 0xe843118b050c06 0x352c1ee811d0e12 0x246423881ab08e6 0x2a8c58f83bd0756))) (q (q (w 0x4ac35486ab13ee 0x147c1198e21032e 0x219c6ed863d04a2 0x27341e089071196) (w 0x89c27c822f0ce6 0x10aa095c0270a1e 0xf7403d8705089a 0x27dc4d483ab0b0e)) (q (w 0x6d435486ad0132 0x1324071812102fa 0x232c433847108ee 0x47411783c1120e) (w 0x30bc1e78651072e 0x31cc29281910a0e 0x4ac4e6802d00ea 0x13e41198e211bb6))))) (q (q (q (q (w 0x486013850f0ce6 0x17dc29486ef1231 0x4841de873d063e 0x8bc28582331c42) (w 0x14d4053811d0a1e 0x192c330860d1862 0xb403a8c2f079e 0x19cc4e6850709f2)) (q (w 0x147c0138ddb0256 0x4763db864a814f 0x179a090c0450ce9 0x148c404412b958e) (w 0x6320d5c4f9139a 0x1d44048135047a 0x13e44e685230326 0x19c43ee882300ee))) (q (q (w 0x280401681af0366 0x29c5e281910a3e 0xf3c14541fb804e 0x273403a81b5185e) (w 0xb427c85070a1e 0x9c0538bc50a3e 0x19c43ee41fb83f6 0x84c0d78222844f)) (q (w 0x6440c08c1901da 0x149c60a8090845f 0x327c5fe8c5f0abe 0x141c01685bd0356) (w 0x8bc3558aa30a16 0x7ec50484f90326 0x280401380a7178a 0x2c7c11140918a3e)))) (q (q (q (w 0x1aa44fb8091031a 0x13e42878193045e 0x29c5e2851f1402 0x2460fd8a09004e) (w 0x64c6d7836500d5 0x2b0427c80ed031a 0x11b40d982810426 0x24403b825b044e)) (q (w 0x2f140c881fb1412 0x147c05380271402 0x192c330812a80d7 0x24628389cd0afa) (w 0x14ca076c57d0bd9 0x15fc5058b751732 0x51c4a68cd08257 0x29c048806a831b))) (q (q (w 0x244013406b804e 0x1ac112802d0296 0x357c13e887c804f 0x18c40958da90b92) (w 0x31e41ca402d9706 0x9545ab870f0b8e 0x4ac318802d14ca 0x31a2016cb83112e)) (q (w 0x8dc2c7406b80ca 0x173455187690a8e 0x27c46948529014a 0x1c3c5b68ce31b7e) (w 0x9c2d385c90b7a 0x2462b2857f0abe 0xdfc5de819d13fd 0x151c2fc82d9072e))))))))) (q (q (q (q (q (q (q (q (w 0x1bd4551831f0a92 0xda42528065014a 0x157c013864f0c1a 0x2db44f88d290a52) (w 0x29d4004874d1792 0x340078da50e1e 0x2712053c5d10afe 0x29c17c806b0322)) (q (w 0x36fc5e482810022 0x9c007800d0012 0x17ac13785650afe 0x20a42f540098122) (w 0x260488009001b 0x1362007c4790779 0x27fc0c2833700de 0x1324071851f004e))) (q (q (w 0x57c28984a90112 0x18c4327831103aa 0x15f42e383950bc6 0x15940048e070b7a) (w 0x140408f86cf1982 0x24318864f059a 0x1362004c5650afa 0x11e425f4089804e)) (q (w 0x29e03780888123 0x1fa004c02d0011 0x9c032411f804e 0x1d9c36488ae8297) (w 0x2622d800882bf 0x64e2ce840f0ddd 0x6ae004836910f9 0x38c25c84cb11a5)))) (q (q (q (w 0xbe42a384e9072e 0x2a8c325864f0abe 0x17f43068471014a 0xc7c46c82990bf2) (w 0xb40d58895014a 0x22aa0fdc0270012 0x2446f81fb0406 0x32141ae82b083f7)) (q (w 0x18147038de1019e 0x1af431180c10c06 0x7ea060c0090356 0xb2406088df0a52) (w 0xb400488d90b16 0x17427c80aa8183 0x17653a85bd0b3a 0x2600480c111b6))) (q (q (w 0xb4004820b0a69 0xb60cd85588013 0x3065bf83cd0aa9 0xcca0d5c39d0a8d) (w 0x9c2e641fb804e 0x80a109c9f70407 0x9c2e742238f02 0x89e01384e8844b)) (q (w 0x66c57b422f8532 0x8de39984be8467 0x1aba11ec8eb0cb5 0x1ccc112424b804e) (w 0xa1e0cb881284a3 0x307a145c5fb0b99 0x109425f42ab88f2 0x1b72158c4c10306))))) (q (q (q (q (w 0x9c2bd42cd826a 0xbce4d485fe85a7 0x17aa17bc3671069 0xbdc654431188be) (w 0x1a3411242f78f06 0x17b218cc17d0627 0x21b432843218aee 0x29ec2ff43378c96)) (q (w 0x16a4335823c867b 0xd760d489c4847b 0x27321bbc45d1111 0x4d430f43d18452) (w 0xae405b867e87cf 0x1b841bd82df05c6 0x165c13b82730dfe 0xae433f42e380d6))) (q (q (w 0x10762af8bda8833 0x172a09cc60d0271 0x15d469c442183aa 0x15ba226c9cd0a0e) (w 0x6bc6fa446183fe 0x12c616c83c4894b 0x21fa25cc0270b2d 0x210a033c06706ca)) (q (w 0xf8426044cb93fa 0x225444f8479099f 0x23ac32f44ef9132 0x155620884328a9b) (w 0x29522acc0271301 0xcc402380170436 0x173c346861f02fe 0x21922b2c5cd1372)))) (q (q (q (w 0x1e4c58e456f85e6 0x10fc38545718dea 0xd14169443f8882 0xe7c39785ce8b03) (w 0x161e01380a48b07 0x1bc22a6c3470a99 0x9d415f458d8c1e 0xafe1be837b04e2)) (q (w 0x28401181230075 0xf642ad8439040e 0x15e41d485250ca2 0xee0cb8b9a8047) (w 0x28608781150e8d 0x1652087c2230bf1 0xc0445d4115867a 0x81e013806a8247))) (q (q (w 0x201440b87ad101d 0x22bc21a8558867b 0xcf409a83aa87b3 0x173437f89f707b2) (w 0x65c411433d8b2e 0x23ec0a388b68ab3 0x171e01381148ab7 0xcca2e5c3470479)) (q (w 0x376416643338532 0x178e4dd87b88bc3 0x32222f2c66b0b9d 0x23222fdcda113ae) (w 0x18061c283890b1e 0x1bfc1bd8b1b143d 0x117421c83a70b2e 0x9c1b2808706be)))))) (q (q (q (q (q (w 0x249c1b488a30602 0x27dc23884c08c0b 0x250c0a386a916a6 0xf6c3ae80e311fa) (w 0x21c1af8aa519b6 0xdb442083651172 0x25dc38e84468c6b 0x51c423445988b2)) (q (w 0x172c49446399286 0xfb448d83950e3a 0x183431c88fd054e 0xf6c2e8835f157a) (w 0x1ac421c83a7086e 0x11642e6859713ee 0x21c2e886050c6a 0x21041b288b9004e))) (q (q (w 0x166411a43ed86da 0x11661368055049e 0x17b42f583b303e6 0xa0465f84370872) (w 0xd941f6892108be 0x24a20f9c08706d2 0xa9c48d85050702 0x328c09988fd1042)) (q (w 0xdb445188410ec2 0x32221f6c35f06d2 0x143c4944605915a 0x15ec45c8a1f068e) (w 0x208231ac02706be 0x23f427384ff89fe 0xfb465180fb12ee 0xd7c0f9808711de)))) (q (q (q (w 0xda4451851f1082 0xfb61a081c883e7 0x1e41488681065e 0x187c0bf80f101ee) (w 0x9c2cb868f0d62 0x23f427d88208c8f 0x237c32381470266 0x165c3d086b103e6)) (q (w 0x21ac48488cd00ca 0x9c28f884106be 0x222c3ed83691146 0x18d413b827904e6) (w 0xcc22c41f39172 0x370418884370872 0x117c1b48281010e 0xc464748cd08067))) (q (q (w 0x7cc490803304b5 0x117e506817e88b3 0x3dc17d82fd0686 0x1364035857b0d62) (w 0x249a31ac0270b2e 0x191e17c83011c56 0x21e467584930e89 0x23bc47e812d0992)) (q (w 0x38c07d8cd102fe 0xd7c2cb84d90d62 0x1926013851f1082 0x155c19783410cf9) (w 0x23c4707465982f2 0xa4432c861f09d2 0xa4601385970d1e 0xa4413883430af5))))) (q (q (q (q (w 0x9c03286f51c12 0xdfa32cc07100e6 0x196432446478c8e 0xd7c4358909119a) (w 0x5fa324c51f1082 0x136435880f711e2 0x9c41a0867d0b2e 0x2424466837f06f6)) (q (w 0x382428f884110d6 0x117a32cc02706be 0x18d435880f704e2 0x233417d859709b2) (w 0x21041af886b1212 0x382432c80270a3e 0xda4451802706be 0x228c324806f115a))) (q (q (w 0x9c45c825b06d2 0x169222cc4590fb6 0x18ca22fc3fb045a 0x14d42bf8d551a2a) (w 0x31fc71586510c9e 0x228c17c8301124e 0xd7c494860506d2 0x100226cc269004e)) (q (w 0x103c02b839509fa 0x16f41818ac10b42 0x1366132826909b2 0x13f6651863911dd) (w 0x21041af850111fa 0xf6c1b488a30a3e 0x26d449d85bd0b42 0x15d45c446058dea)))) (q (q (q (w 0x18ce2de8c3d0606 0xd7c69d826f0c8d 0x9bc5384639804e 0x15442b9826d124e) (w 0x14d431986050c72 0x228c013835f14ea 0x97c49f455186d2 0x249a12fc4d90aa2)) (q (w 0x322417c83010d16 0x9c1af86f50f42 0x97c4948065068e 0x248401383691146) (w 0x1ec148425f84b6 0x18d41a182fd00f2 0x19437a837d06fe 0x13fc47e44d9804e))) (q (q (w 0x23ba27fc1470266 0x5f43b080e30992 0x165c35884a909fe 0x147c42088a3004e) (w 0x9bc1f844ff86be 0xd7c28f884109b2 0x1546466890910d6 0x21041af83e109f9)) (q (w 0xc0401d44fd8a3e 0x215c28289271042 0x13f447e854d1252 0x13fc1ca8c3f0b4e) (w 0x228c26c826f0aa2 0x1ac43a0888b06d2 0x1942cb85cf0dea 0x116446f825f1236))))))) (q (q (q (q (q (q (w 0x233401381f31242 0x21041af886b1212 0x10520f9c8b90a3e 0x3ac002425f881e) (w 0x10560d68d5c86bf 0x24d2061c0c30251 0x404534412987ee 0x9f45b6410181f6)) (q (w 0x236468988d288b3 0x13f646a88df11b6 0x24227fc0270b05 0x28b40874091873e) (w 0x167a087c8411076 0x1e5c052422b8456 0x209444788448a0b 0x110c2154551917a))) (q (q (w 0x167e65e88948b07 0x10e2234c0ef08d1 0x139a207c43b081e 0x3a7c41945e38bc6) (w 0x18ce0138be48c0b 0x17ca31ac2810bd9 0x188c30143938726 0x8e22a80228be7)) (q (w 0x1a72301c66d1911 0xe443ac46398ce2 0x76e1c881da8c8f 0x2e1a324c66d10e1) (w 0x33c26446598372 0x19c60cb8874819f 0x17ea230c53b08c1 0x19ac3aa453b8cda)))) (q (q (q (w 0x21604287268bf7 0xdf219ec0270679 0x19bc39c4673804e 0x33e06380ce8d0f) (w 0x15322c6c6690b19 0x116c28e454d8cda 0x21631e80848a3b 0x29a219ec16f0679)) (q (w 0x20b2345c14d008a 0x23ac32e469d8602 0x1ab61f586068d4b 0x2eaa089c1131d85) (w 0x2be40bf46db8aee 0x83c2f343bd877a 0x34542df81930bd6 0x1fd40758898841f))) (q (q (w 0x32e72d80ca8ddf 0x1c4e3f6830d1175 0x20cc46a81471155 0x133e0a384ce8e33) (w 0x1c8624a80cf0c15 0x5fa393cddd0461 0x182a37cc6f91bee 0x10a2157c495055e)) (q (w 0x1a74421472f82e6 0x48e09188908e73 0x1cee45083011245 0x180a3a1cdb50e19) (w 0x1d3647f87458602 0x2254455835f0fe1 0x1efa3aac83311aa 0x25e23acc83f04f2))))) (q (q (q (q (w 0x414068475b804e 0x203c1ac88bc81a3 0x9fc22c475d9432 0x126401780c288b3) (w 0x1692017c3f707f6 0x152061c59d1cd2 0x9c199459d88b6 0x2e0c01187c28667)) (q (w 0x54a1c9c5730726 0x9646a3415387fa 0x2dd406142598b8a 0x189c1d847638a62) (w 0x19f23b3c0c30763 0x7f432f8adb048a 0x61a3b9c37d06f6 0x8e432c4187868e))) (q (q (w 0xcbc196804b0eff 0x20141a283ae8f07 0x299475a8aac8f0b 0x3ad44e34787874e) (w 0xecc5a984a902c6 0x10e42088aa68f2b 0x29fa3cdc163086e 0x1c86164825b0e42)) (q (w 0x80a173c2e70995 0x20fc09884cb93ce 0x2c6c40289cd108a 0x1e9e1ac86fa8f47) (w 0x169c1378e0b03e9 0x1bd432f837906f6 0x9c101806513ce 0x19323dac3590f63)))) (q (q (q (w 0xbe439c865d0c1a 0x1e8c10187b113ce 0x2734422866d06b2 0xac1828b1b100a) (w 0x1e844fb84808c9b 0x36d403285cd0e86 0x1943d081308903 0x19ac58d8805107a)) (q (w 0x1e8e4e68845107e 0x6443d8cd0b03e9 0x21043d388428f87 0x201432689cd108a) (w 0xd6442247cf9636 0x1f6e58d8805139a 0x11241ed89ef04b5 0x17344fb8335105e))) (q (q (w 0x165c3478ab5106e 0x169c4208b1b100a 0x1943d087db0cbe 0x20fc335864d0f46) (w 0x132219ac9cd108a 0x17d4033864f1496 0x183419a847108f2 0x1b843e787db0cba)) (q (w 0x20dc03285970f42 0x1934420882d156a 0x211441f866b060a 0x1bec4204335939a) (w 0xcd43268c7d1086 0x21141ac89cd108a 0xcd658d8805139a 0x2c6c40287a71089)))))) (q (q (q (q (q (w 0x193642089cd1086 0x1e8e013860d0d49 0x211458d880506b2 0x2e5c32e47cf939a) (w 0x19ac03287a106b2 0x20144e68845107e 0x1f6e32683351636 0x1122410c9a10671)) (q (w 0x1e844fb865f17ce 0x11e403285cd0566 0x20dc41089a1106a 0xcd429a8841156a) (w 0x20141ac87db004e 0xace4e688451636 0x94e2cb86ff04a5 0x9c3e782b30322))) (q (q (w 0x20144e688450c9a 0xbe43da42b39636 0x2c6c40289cd108a 0xe542b18d2c8c9b) (w 0x194431286270afe 0x158e159864d0c9e 0x18341f8826f17d1 0x2c6c40288450c9e)) (q (w 0x6442f889cd05ce 0xcd41648ae7072a 0x1e6a313c5630566 0x3345d080750e42) (w 0x158c1648ae70c4e 0x27344228ab50322 0xacc19a8b1b100a 0x1a922b1c525019b)))) (q (q (q (w 0x64a313c60d06b2 0x20f44b685470a4e 0x192c2b785ff0abe 0x116c5a088331b36) (w 0x20d43138563087a 0x2ad441b80cd1042 0x20ec58d8805108a 0x17c44e682e7066a)) (q (w 0x33cc4a240cd8566 0xd94417834f0e86 0x109c41e83db04b6 0x64e402843d0ade) (w 0x201455785a7177d 0x17fc4d48d9b0326 0x1d441a80650f42 0x17c417380cd1066))) (q (q (w 0x211419a883b0566 0x2c6c55a8837139a 0x2efc42241939342 0x17c41738b1b100a) (w 0x33455785a70566 0x23ac29189cd066a 0xacc4e685f105ce 0x113c41740cd8326)) (q (w 0x33441f866b0a32 0x20dc42288050566 0x64e55a89cd1636 0x151c1ed85271585) (w 0xace4d4896d084e 0x24c2173c027183d 0x9c2ff4335804e 0x10a22b7c96d0ac7))))) (q (q (q (q (w 0x14a45b8462787c2 0x9c4ad464d873e 0x4d46da880e8cd7 0x2732352cdab115e) (w 0xd1440947218af2 0x22545ac87c68f37 0x187c2e780fb0d1a 0x15c626b85708f6b)) (q (w 0x1f1a3e7c52b0d5d 0x6743e847db833a 0x20ae71888989043 0x1fd2058c27f0161) (w 0x9c47288ff12ca 0x208c35a881a906b 0x65c40f4841903e 0x110c5d34847907e))) (q (q (w 0x246468989109093 0x2156476892111f6 0x23e4472864d11ed 0xa144e3464d91fe) (w 0xc343f042858d9e 0x21962f88c7e90af 0x21ae203840b0b1d 0x152610081f90a91)) (q (w 0x3b61ca8a6501d9 0x12343038ba90c9d 0x115c5328c1b0c4a 0x37345c6445787ee) (w 0x3144107486d8912 0x22d429488b2841f 0x21d66a4889e90e3 0x2ad243ec02705e5)))) (q (q (q (w 0xc4c0c1487f8452 0x1f640ce883e9103 0x1f6e3ed882c9113 0x66c0ce84a50f75) (w 0x35b4281815c912f 0x51c260415d8722 0x24246c188e69147 0x22b629f853911ea)) (q (w 0x1f443ee8e050fbd 0x208641088369173 0x20ec41b8d131079 0x20040cd8842919b) (w 0x156c11987fc91bf 0x6c438b48e5907e 0x23a65328e5891cf 0x1561fd80550b41))) (q (q (w 0x7d40c889710a49 0xeaa1fdc1850216 0xe7c159472f8e5e 0x2074582881b0ac2) (w 0x27dc4d4872f07c2 0x9c2ac82030bfe 0x20140fa818507a2 0x199c40e42b3903e)) (q (w 0x2af43258b050abe 0x10f425784a90566 0x8a42928d451026 0xf4403681911a16) (w 0x10d440281f5030a 0x204a114c289103e 0x9e403542b38f86 0xf5c10a858880d7)))))))) (q (q (q (q (q (q (w 0xde42ea865a842b 0xc241858d5687af 0x288415c8a6a8bff 0x19bc3218d8f0ada) (w 0x1c242ff85b50c1e 0x16343d0831f0b66 0x206403280a50df6 0x17ec3378811100e)) (q (w 0x13dc56247098c1e 0x11dc23a8817102a 0x1d4429586af08e2 0x16d45108685093a) (w 0x206437d858d057a 0x17ec3378811100e 0x191432082010c1e 0x141430786b50cde))) (q (q (w 0x183c33785d11082 0xdc42ef42019046 0x19bc2b583c70c86 0x1d74115880a857b) (w 0x1c2424f86af0a4e 0x1dd43c985a7057a 0x80403286fb0b1a 0x195433785fb103a)) (q (w 0x1592100c8230c1e 0x2dc16d889b1126 0x187c13a82b70372 0xffc03f870d0dce) (w 0x340a115c66d068e 0xa1215ecd870e1e 0xf1e03a83b38766 0x1d41e38bbb14c9)))) (q (q (q (w 0x11de356864e88eb 0xfae32783eb0c11 0x122431284770991 0x18941f584c888ef) (w 0x37e411843eb8912 0xfbc2df87b30bd6 0x5da24ec4510dd2 0xe4427941778afe)) (q (w 0x14165f184c489e7 0xfae244876d07d5 0x582245c48b0729 0xaba0b0c4c50a9e) (w 0x58626281610a9e 0x2a2c3a786150f9d 0x153e1f183e10d02 0x218a2bfc43d1509))) (q (q (w 0x17ee0dc81bd1af6 0x210a304c5a90a99 0x182448e464186da 0x190444646459176) (w 0x5f403988f08c83 0x674035466d8302 0x18fc292406b804e 0x19be5aa8a0c8c7f)) (q (w 0x13020f9c36503e5 0x1d040a0861f0172 0x18c20146ad8b9e 0x7ce0f9888a80c7) (w 0xb82201c40b0b71 0x1b84075861f064a 0x26ec447440b8b2e 0x135c23445978f72))))) (q (q (q (q (w 0x135e013870c88d3 0xac623d80f30561 0xfdc1da808f0875 0x1fc19284e8811f) (w 0x1daa03fc0270c3e 0x1a2c0be43b5804e 0x8f6307823c89d3 0x19722dcc3650fd1)) (q (w 0x1fb44008669068e 0x200c400866911d6 0x62c08b468b8b72 0x364c31f8607018e) (w 0x1e82374c49115ca 0x1f841a7894508d6 0x19a45578b1b0b4e 0x116c3fa85b90fda))) (q (q (w 0x7cc30686e900ea 0x2004401868b0c1e 0x330c3c387e688d7 0x1b3c23583910e13) (w 0x7cc374807508b6 0x200c345860d0c1e 0xe443c3446b9002 0x262c089805a8d17)) (q (w 0x2c6c55a841b0a2a 0x30cc3f3868b155e 0x116c2358e991342 0x16c37d81f280b7) (w 0x1fb440183471002 0x370c2f7405b8b72 0x7cc2bd807504de 0x153437d81910b4e)))) (q (q (q (w 0x16c19c89ad08ce 0x200c1a388010cd2 0x1f8a02dc5b90fda 0x2640da41138316) (w 0x2660b7807509f6 0x2643dd86950fd1 0x26b403a8ae50226 0xce40ed857d18fe)) (q (w 0x1c2463f409980b6 0x12bc12941138722 0x94e4d080270322 0x28c3f48aab0369) (w 0xe543818411086e 0x2ad458d87e104a6 0x268422d86cf0226 0x16e401805b0132))) (q (q (w 0x11d204cc45b0765 0x15d424140a3925a 0x12a40518c2f156a 0x9bc5f540a3898a) (w 0x169c2c641138322 0x200408985eb04a7 0x1f841e381f318fa 0x28c1d68b1b156a)) (q (w 0x28e02d88030a4a 0x1f82089c2f31a79 0x2b1c40085090f4e 0x31f440181f30146) (w 0x44c3fa42f380b6 0x19a43f887fb156a 0x200426283971ad6 0x119c1798bb90912)))))) (q (q (q (q (w 0x264051843d158e 0x11d202dc80300b6 0x1b3c384409989f2 0x13e4283852300ea) (w 0x28e02d8bc5139a 0x62c3f1802707cd 0x1fd45e280e30322 0x16c27c850f0fc2)) (q (w 0xaec30885668317 0x17f4400886b047e 0x192c69e85470b1e 0x26a44b68a7b063e) (w 0x2c8439f873d0c1a 0x132423884490c32 0x1fec29483e10316 0xe5c1e787f11012))) (q (q (w 0x1fbc3f28c2f10d2 0x273456387f903e6 0x28c02d84f90fea 0x16a0c5c05b0a0e) (w 0x30c44e6423f89f2 0x28c11f818b00b6 0x28e3908a0a80b7 0x1e5403a84f501a9)) (q (w 0x8fe28787e08317 0x147c3f180270076 0x239c09987e085e7 0x8fe1a2823e8767) (w 0xbce17983051109 0x1fac3dd83b30485 0x8fc1be830504f2 0x147c3f1805b0ffa)))) (q (q (q (w 0x8fe01380650dea 0x147c11f850f0309 0x6741ff423f83e6 0xc143f5437d84f2) (w 0x239c3f081330486 0x200c1a3837d0f76 0x9c02d87fd047e 0x8fe0f9851f0fc6)) (q (w 0xece32183750bbd 0x1eea11fc23f0fd9 0x6143f1819d11ce 0x38c00243e78a3e) (w 0x10466c98c610fea 0xe5455a8417078d 0x200c0c383eb0af2 0x8fc1f387ed0146))) (w 0xda4013808c830f 0x1fb41f3808d868e 0x187830e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(2,4722776342873476685846),(4,139104932995150),(6,132506990543021),(7,1558308699096408090),(8,657604719695413264),(17,136904701501641),(18,8892371089404626256054),(19,129),(21,1094501713648107550),(22,4722636729085937795097),(23,39050413336787440355872343760093520008),(25,1085481322133446801),(26,85772108693537),(29,11806492700365767827485),(40,118210789040295),(41,837755302798901281),(42,1062978718636040331),(44,1094495120404078731),(45,132505580797976),(46,1139543212648317134),(47,1414190210337841178),(49,70730204146717879035895949),(50,3383424),(51,14362787926),(53,62126165319697),(54,1134992876326101023),(58,133605294268622),(62,193138594659002634868287946758),(63,2176968032515577339926),(64,8855274888140710928435),(65,1040445877024596103),(66,76171255940843675956478008),(68,17594266599438),(70,9150373274066000240672),(71,8670956121173276352647),(72,103367400792108542871592982),(74,1121528264047370440),(75,13577366650333038239821),(76,1139544312562639063),(80,8855405529915917942896),(81,139104933011687),(82,3440768),(83,78617229123606),(85,119860593516682),(88,9335137998015349252265),(96,8560329705974331482318),(97,1058470170803470504),(101,856730678146176996345218301983),(102,132504574214174),(103,14429872275),(104,64987511238522682488291475),(105,76473192207303166020673740),(106,8966158071747718054092),(109,6789217058629136621718),(111,9298140883638609731611),(112,1121498023584948377),(115,9187573055923731357870),(118,9187564032779678744752),(127,118477903405421912725274630),(128,26297162157928485549760526),(135,73148646198826344638726174),(136,64078972100324597892792456),(137,4722848418062922276934),(138,576519582752784426),(142,9187577553474702426318),(143,4026990624),(144,117570471080877648846643206),(145,1116994974383554617),(148,1058466322848489614),(149,1139547611097522345),(151,123615100178952994481725446),(152,1711436585461702685),(156,13651694059682874056754),(164,11437526317883373985814),(165,413),(166,1825580289944514897476308764278790),(169,8966176086146227085451),(174,581898015011997952938223976583),(175,86446239720617418101612566),(176,73450840764776796531376275),(177,14228791503),(181,12766061192959392145434),(182,1094495120404373705),(187,136905372598441),(189,8966135553199758000274),(190,1288047087694594070),(191,1288047087694594062),(192,1288047087694561294),(193,1288046537603203086),(194,86871888822305),(195,69823399020462278106390552),(196,66524144861216),(197,1094501717474115723),(198,27506087995559712257204238),(201,13423067166),(213,13208337187768711700553),(223,91819019944070),(224,94018043199622),(225,12550848566),(226,124804368777350),(228,14905419600110310195234),(229,92918531571846),(230,95117554827398),(231,99515601338502),(235,194621209362531),(237,126458267345102),(240,1324087979945549830),(241,1324114368224616454),(242,8892398125847945208020),(244,623993417178057513059625566343),(247,819750800968704134),(248,74960116142588953004081182),(249,1982578),(250,86871888756769),(253,32438948806682),(256,9150287690829002579996),(257,416),(259,3758489632),(261,139104933011697),(263,8892389113699075989684),(265,347),(266,136355549880457),(267,109412398870107956041179215),(271,1342104577746755594),(272,1342130966025822218),(273,371),(274,428),(275,30790016974870),(276,73450287033659368598151196),(277,450647957179610338971116322833),(279,517946396499173398),(280,837765199746654346),(281,1288077324264357913),(282,1053944578930204810),(283,1932092074401251350),(286,4612231017211802509372),(287,1089989319807139864),(289,4722884429816101527578),(293,63779392733266),(294,626472622208528154501192302766),(296,343),(297,130300517490803),(298,1121528813870252205),(299,1085494517279613073),(300,9335174031210683383981),(301,174),(303,7564079388915934544008),(317,277328793864097631546246447120),(321,1040449725315235974),(322,1040449725382910150),(323,927827290380050463),(324,132501755625505),(325,576524531696025650),(326,1121529914053157045),(328,1115127104275570395223909618900013957127421958),(335,11289668611578937106450),(336,282280554095039643588122443794),(337,282270278373146871828672757766),(339,1058466322915647630),(341,4722884455656772526159),(343,1094498968694907027),(344,7018560560291902968517781446934547),(345,711654508266266652),(346,1414199006430904346),(350,9187564043223227007144),(351,7870367246532081557994390608412689),(356,15705358563),(357,134702188298408),(358,10551947467966604615705),(359,927828394321231905),(361,4026925088),(362,1558295504352665631),(369,21269960407058144420950095176262762528),(371,58829979664463),(373,70374851756058),(375,3772926850426921886609963504558111),(377,11807055754229480644632),(379,14362001441),(385,1139543212648112304),(386,183),(391,614054529363309102598229131288),(392,4722776342873476685838),(393,287),(396,17594266632214),(398,118210990121095),(399,3449203),(400,1085494517749383337),(403,7932820613957418115208),(409,517946396431958042),(410,63228026216474),(411,1121523862779265176),(412,126458267287752),(413,133056410869917),(414,8043618171434928898079),(421,2515308503280075520234416035397666),(429,2515266397298923014271456770277404),(430,139102113751193),(431,38688983800832165461352473),(432,4722884455657577693222),(443,13892788369),(446,563012079787958289),(448,1711436585461702715),(454,277328795044833386145847509058),(457,1121528814138876111),(460,120410348306460),(461,8782716688778993129001801920798742),(466,12027664488512367419398),(469,190221619118106),(471,94906506713487256108621874),(472,1121529913650462901),(473,7627097173532032981500149702983713),(474,66527433523256),(476,113813010899089),(478,3357676734178849406990),(482,891425031574052344718489354278),(488,16979796113),(491,7708107969703015840642138135560248),(492,96722109187342873920225336),(499,10200817688),(500,12175256455500821782538),(502,122105197404644304371384354),(504,16174915760),(509,968374535803076641),(511,68723436552224),(513,2515288693821595278891962281033762),(517,316931088352774505984667410457),(518,68457777383735339923533166140278956061),(519,113813212414094),(520,40379986140945424230377338477947904024),(521,596757829582484924594896044208),(522,7416298266895443984529),(524,2312442301262406305528384630046738),(526,1657452763560927249),(528,9335174029561348718773),(531,1504246261309063238),(532,1504246261309063182),(533,1504246261309030414),(534,1504245711217672206),(538,981871590655082529),(543,123314603015258981840576578),(546,1053928081825472543),(547,9298280542513844240584),(548,190221619183690),(549,247613398288011824690650169360),(550,139104396042416),(551,187),(555,75264598474127206478651599),(556,1085466478256726191),(559,1058470171138973835),(560,277330306866150144393750085666),(561,14228791441),(562,132505379938449),(564,12618117929805699014681),(571,1121529912308179130),(576,391236205244074629058982805563),(578,12470512453668838203410),(581,75264598429080214484648136),(590,8892389103253648261258),(594,16174522521),(597,1121528812528042168),(598,7859263322892843270280),(600,59822521210098784730594229708680224808),(604,432),(605,9187523510829667803318),(606,12617969311018801094687),(607,1540278906820018198),(608,1558295504352788506),(611,968389382095683719),(613,381),(615,104576031409769848825667615),(619,32989308600346),(620,2028436574840827119644608366379039),(625,38690238400125354017112124),(626,563016481593032760),(627,10551803340134145040406),(628,26125345419253054536899987026500122338348176130054),(629,576527280542253112),(631,7018293144695921571928420030791706),(633,1094501167718375630),(638,7505090787060779112545627602010162),(639,463919145969901590),(640,16980336840),(641,14698479773),(642,9187577554025263587538),(649,16980181149),(651,9298276039463032750258),(652,8965694149300729634845),(653,133605361377489),(654,8892389117548708970705),(655,159),(656,4612231017761558331496),(661,194620672491619),(662,194621209395299),(663,1441220604195176496),(665,16242262243),(666,16242229475),(667,1418683915904180253),(669,37783174879837282938126358),(676,1612345298024603689),(678,8389492795),(679,95792390568091402064855578647472985836203183930753030),(680,708177871660773688811612012558),(681,224308023345251),(682,114363102503110),(683,117570471175457090184601610),(684,1116978477548183583),(685,8855419042361449373723),(686,9150422813659485626426),(689,424),(690,11693206324639258850398830625206598190873434079250),(691,2454431560583041301546289728946210),(695,359),(696,124528251687765581783891993),(701,70372771102752),(703,132498466873425),(704,32438814507037),(705,12322933991431280402446),(706,8855486620552029077654),(707,420),(710,68727597850732),(715,37781108803955435071840270),(717,792729752825872427),(718,132505044082827),(719,954863187298730038),(721,38689869442725882091987023),(731,14905473674646081077292),(733,13429788193594314154028),(739,58830449360938),(741,563013732679901243),(742,3408000),(743,3506304),(747,1058462474557808840),(749,623997044361407779714067169424),(750,1040449725651320982),(752,3357676746823233151001),(753,37781108803955435071840278),(754,28723617905),(761,1139547611231699154),(765,1630431714076123171),(767,63140865400600512946907182155287699490),(768,199027308986435),(769,1441220604195176480),(770,927828394858102817),(772,68727060914235),(782,2434178864865948503441732438204450),(783,576478346570055702),(784,921139219441970303187357696050),(787,12322906976431257542670),(793,157783945576480),(794,1085495067505189009),(795,74962367019223544285446278),(796,1441218403963764753),(797,68723436568618),(799,16175030432),(800,16643981342),(802,9150639005135713271921),(803,1121529913986040021),(804,37782289436121743336136718),(806,59487983428382150590640564383324520527),(809,136905573728361),(812,32040223802813787805122570),(818,1053921485226065969),(819,563012083009781840),(821,355801964828901393),(822,7890565457472423925014783756255249),(823,29231460130434678420066483311014796621824894640134),(824,38687803159658657807998990),(825,175925887369248),(826,14351864145614343323654),(827,8486466158039661658246),(828,14499438098204019736582),(829,188022327369750),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,544997684231733304),(836,3449143),(838,3514655),(839,3547451),(840,9187577560622870315190),(841,2269453),(842,1085495067773624465),(844,2028466291749516060052333485178886),(845,14228390033),(846,819742001720664094),(848,3416349),(849,136905372541104),(850,8043618172539943247899),(851,1058466323049701515),(854,4722776351119813894163),(855,576524531696156754),(856,3547423),(857,14499591230488700059682),(858,544999334170386520),(859,14794739135668052885538),(860,4125806661722910743014263376384913609589063714),(861,3187015),(862,139104933011640),(863,10884029392041627942946),(865,8670987639222433071242),(867,30225285546889652440727562),(868,86445058993852977741291542),(871,118211460325511),(872,1396182408629731366),(874,571983915489858026226276548746),(875,3383607),(876,3039543),(877,1085494518957334697),(878,10551785325185745502233),(879,827014676003959742973000204302),(880,3547447),(881,1441220604195110944),(882,3383611),(883,576493741612089370),(885,11843327642267988451354),(887,8043600154838469697559),(888,70377133736044),(889,711649014735487006),(892,86446239720617418101612558),(893,68727597850684),(894,563012083009732650),(895,3547457),(896,132502963200081),(898,14647165200672710262850),(899,3285347),(901,15052993570294320398402),(903,124806650757288),(904,1117024664621293736),(905,1116994972370288697),(906,136903493353653),(907,10738704529),(908,8043708259925788049435),(909,10551893412126692392977),(910,1139547611030405333),(911,3514703),(912,139104932929767),(913,136905506594969),(914,4722722284834474082321),(915,56221766037669437796352171),(916,12507189738243388162054),(917,3383639),(921,3514711),(924,1116992773749678110),(925,1117024661197946937),(928,3514715),(929,47758325835439633890500650),(930,11806479223651947700256),(931,1080944184179867760),(932,702641815480746012),(933,1116972981198831736),(934,792356586586802898517040226336),(937,11437373169657520209951),(938,4422075381114015667669158718980128),(939,10551947485558790660121),(940,1080950781651591198),(941,3357663238223441420305),(942,138550948626493),(943,15089945614031377539106),(944,10551929453568162258970),(945,9187573052624927801524),(947,9187573052624592257192),(948,3416427),(949,576527279736946744),(951,15089999657227509891106),(953,7870515857365493512158593484603424),(955,188030850195478),(956,1666466566462398514),(957,96768433111182),(958,963870386419859479),(959,32040223802816536584192010),(960,3416435),(961,6368939089060312379133258705018920),(962,94906506713487256041439262),(968,13872496542763753201720),(971,3449209),(972,4722762847470307696671),(973,927827290380279867),(974,14161633480),(975,9335137998015014060238),(977,16442695740),(978,122408203798455938494070850),(980,139104933011625),(981,12323393359143632035854),(982,1558295503815794719),(983,1139543761061814473),(984,932333094400393249),(986,510086307623607940697446146074),(987,1049465171444646094),(988,11585118260681968443421),(994,9298240006267967594703),(1005,819742003264143393),(1017,16174547089),(1023,10671595665),(1040,981871589849776161),(1044,16174686381),(1045,8043618185727237677083),(1050,113648177610738079072419930),(1059,1080950782457413665),(1060,13577380161132188786705),(1062,819735405792378934),(1064,837749804301860922),(1066,7505090788874315469965556129333298),(1067,702645112874147868),(1068,139104932995248),(1070,981864992377716826),(1072,1414162721943052317),(1074,1135044011469906035),(1076,1089990971021189321),(1077,1630361895557537869),(1078,8966135551550423122054),(1080,8634112156672665083962),(1082,8634112154473641828406),(1084,118211392749703),(1086,335),(1087,14698094737),(1088,17044175241230),(1089,1040445877025063113),(1090,136351656902713),(1091,1094503917571096746),(1092,1080950781652107297),(1095,10551803340134145040398),(1099,1085453831523016735),(1105,12765556771658043711519),(1110,1666464917665529957),(1116,7505115550092362133623752429551632),(1126,7505070978810781734718419558088734),(1135,1116979579208007713),(1138,708174246064032567532456902743),(1139,1286289),(1140,614091105900292572029103235270),(1144,117570471193471488694116358),(1145,309521583996802971465259900962),(1161,8634058125027579117706),(1174,133605361377478),(1177,196819561537571),(1178,113813011112078),(1179,623996742093032377856596467912),(1180,3383655),(1181,3383583),(1182,2629919),(1183,139104396075184),(1184,1504317179809054790),(1185,10551947470165694996502),(1186,14020102025498287628317),(1187,1058459725644046478),(1189,16174686377),(1190,1292583126337929242),(1192,1094503917638443206),(1193,581900130853547722569569075361),(1194,8486484160886587252763),(1203,11585118278274758623261),(1204,594245071879327059109264850984),(1206,3481959),(1207,1094498968695120058),(1209,1085496717980852429),(1211,116562259992721),(1215,1080949679992578107),(1220,113812742217870),(1222,138555110105273),(1223,118211527385238),(1225,72846340956976084891861126),(1226,13208413748962376736809),(1228,2629947),(1230,1139543212648317130),(1233,136905574195401),(1236,3481935),(1238,16174882976),(1242,3383643),(1244,3416379),(1245,2580767),(1247,1134987379708313724),(1249,16980254927),(1250,16980238496),(1252,14698553551),(1254,2072776),(1255,1139530563230318670),(1264,2547999),(1266,108207347069405839422177310),(1267,3416445),(1268,819743101433790518),(1269,14315123807345938333762),(1270,120410952876179),(1272,1139547611231699122),(1273,1094504467595583658),(1275,3416411),(1276,3357699279667662995478),(1282,139104932995256),(1283,968388282987126926),(1285,139104933011688),(1289,62871780463815627174445190),(1291,8486484121853924925523),(1294,1035930179346415677),(1298,13208413754460270542886),(1301,8633787858466026315806),(1304,132505111175335),(1305,9335169526511208620205),(1310,1703969),(1312,563013729122713632),(1316,1135039612953878729),(1319,9335174031210683621558),(1323,9298275992726473170974),(1325,1117021357562339383),(1326,13651153631026661179442),(1330,132505379938511),(1331,1711436585998639164),(1332,10551929453568162258958),(1334,1058466322848465038),(1335,1058472916629209118),(1338,1139543212648317098),(1339,13651108582383788974135),(1341,3481963),(1342,11585073225236054728730),(1343,932341339932188702),(1345,1085497268072218825),(1348,14698537120),(1349,2028466290842674116885172300431366),(1350,1058466323049865370),(1353,1711436585461702716),(1354,123615100291544634567647238),(1356,118211393167510),(1359,1094495120404332698),(1361,3449191),(1364,950361788171845811),(1366,1085485721589465289),(1368,1441220608355901472),(1370,1794248),(1372,16711614569),(1374,1121530463741853896),(1376,1139543212648169648),(1379,16174973137),(1381,1679520),(1389,1711543788650274848),(1394,133605361377430),(1395,16309305557),(1396,133605831172309),(1397,1058466322915647686),(1398,122407096840658888262115334),(1400,16712106153),(1402,1094502817254269082),(1408,63144820480378256494269469948987801634),(1410,1099011915513651410),(1413,1135039612953886928),(1414,13356005721448725102666),(1415,62871485144761566481203340),(1418,86441553801710807428620317),(1421,1638557),(1423,12765628834200219279389),(1430,1139539913509298381),(1434,26296202859679909463449626),(1438,931042135182645058132356423741),(1439,284753715345052483775252078606),(1441,1085494518957400233),(1447,1135044011537080521),(1449,127008023134415),(1450,11806492700365566509081),(1451,1121528814205984976),(1452,10551893412126692425745),(1453,819754099772031030),(1455,14429085719),(1456,282280554205729115229634494482),(1457,9298244509316563935374),(1459,15906537672),(1460,136905573720217),(1462,98968060395688),(1464,13208413754460270772294),(1466,136904701657257),(1469,119861130453138),(1472,1040455772629491847),(1473,136905574195431),(1477,9298276039463033012434),(1478,133605831123122),(1481,8671005660219757420744),(1482,810742502202212376),(1483,1121528264047263861),(1485,11806492700365767835677),(1487,932356186829086859),(1488,9003105606939157643476),(1490,76473708761179823500034248),(1496,8634058125577939419334),(1499,8560329705972183711912),(1500,1121529914053157077),(1506,16980517024),(1515,76171292834334579537576138),(1517,1657386792259280913),(1526,16712106041),(1527,601707171482019217629267410998),(1541,16711614581),(1542,114859759901063630058643488),(1544,1558295504352436253),(1548,10551947455322220896270),(1556,986406530055807183),(1559,1089990971021230278),(1560,1089998118048161993),(1562,1085494518957547718),(1563,8966203116541158547657),(1564,1121523315976626377),(1565,76171477315286115515269330),(1566,132506990485703),(1567,132506990485680),(1570,1094504467595583690),(1571,7627107077052457967525339046019156),(1572,1139544311555875029),(1573,118210789040281),(1574,1139544311555596466),(1575,1121529913046376658),(1576,1085496717980950733),(1577,14429634631),(1578,981871590654828571),(1579,12618090910408166268998),(1582,127008761258150),(1583,8966180598543021719758),(1584,127008022642823),(1589,136905574121529),(1590,11806479223655571611689),(1592,12618090908207934595091),(1595,1121528814004502732),(1596,1121523315976560841),(1597,133605092409491),(1598,1135044011537342695),(1606,828762947891413043),(1609,127008761233513),(1612,14295613568),(1617,86441553801713007995387935),(1620,14362820694),(1622,13208332681419164295238),(1624,13355924648406880313355),(1626,136904701190297),(1629,1058466322848276625),(1633,1094492920844198035),(1634,13651113095330338922551),(1635,12212194965348715659298),(1637,118210788909194),(1639,98416425255046),(1640,10551947470165694996494),(1641,8966135548799832473746),(1642,1094498968963571890),(1643,73450582456316567458594962),(1644,8523413684433464967302),(1645,127008023109782),(1646,11806492700365230940177),(1647,6789122481387425939603),(1650,136903225057464),(1652,986403230916862106),(1656,111829918476942290041921591),(1658,11437499272096421175334),(1660,968390482010407062),(1661,128107534688406),(1663,8634058129426230091926),(1664,19949416044135956002979846),(1667,14027448477),(1668,13892845725),(1669,13892845713),(1671,16711852216),(1672,1121528814205796553),(1673,111829881547431942942285874),(1674,129207784546474),(1676,12322888959833724805134),(1678,7600896314770914394139),(1679,8855274911783164182555),(1681,563013728854081565),(1686,810742502202261534),(1687,9298276039463032791218),(1689,1094503917571063974),(1690,1094503917638443174),(1691,1139539913509036205),(1692,132506722140336),(1701,2028466291749516073564784185065478),(1702,1058470170803527855),(1703,138553096478876),(1706,1085496717980590253),(1708,13577348635934797389872),(1709,1085494518957547689),(1711,1121528814205984944),(1712,1558304301049831450),(1713,1139544862318485692),(1714,9335147005214604058805),(1716,13208386729564038815782),(1718,1058466322848104590),(1719,9298194954321929101383),(1720,1010267275345448851108805279782),(1722,9298276032309361516649),(1723,8707921672960638042284),(1724,1765440743427858438),(1726,4612208486017445126173),(1731,98967590600871),(1733,30225396254380090508771338),(1736,1099011914909573335),(1737,133605361377415),(1738,139104932765880),(1739,247604330274300416515931127814),(1741,8486430102296889712670),(1742,71032878391039350506381512),(1743,1040418382992457758),(1744,11437499272096421175318),(1749,981870484633411611),(1752,963853886832238615),(1753,14430126103),(1758,810742502202146832),(1764,11437373169657520111647),(1767,11806492700915456532505),(1768,94911671576630870917136428),(1770,1819518574713471015),(1775,1035914785915191329),(1777,13959946393),(1778,208915598770236),(1780,1324114368224616471),(1781,13959930001),(1782,13892821137),(1783,1914089222441812010),(1786,16174547101),(1788,71335294263840300300902575),(1791,1116992773615460380),(1796,11806492698165737947153),(1797,132506990280849),(1798,41875732783973988844894913459260096719),(1800,136902688047273),(1801,12765664862997775114269),(1802,711652309847171095),(1805,1116992772810154000),(1807,1135039057962598461),(1808,8855419025868774957083),(1813,136905372786872),(1814,8043744286519219970071),(1818,13208332681419566997542),(1819,16616688715104353277841031299877453839),(1821,1117005969499996217),(1825,98967926169768),(1827,7626800101776549144912080545464376),(1828,8966099522201434030248),(1829,708177872841491411418101317646),(1830,6862891436128740794384),(1832,9150566947541339070491),(1837,9298140900131283918875),(1843,10537345169),(1846,8855148809893817745441),(1847,100949475365900790123339790),(1850,9298253506070055223452),(1851,8966153568148090634440),(1855,109412029908202684592807978),(1857,1139497027656360073),(1858,1139547059864403996),(1860,2312442299146564760276648040136722),(1885,1094498968694874259),(1889,133605092925590),(1890,1094492920978464918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e40c5828300e9 0x10440c388030a16 0x1f8c3f6823f07ce 0x61e3f480270a3e) (w 0x62e37a82f30fd9 0x1fb40c5808d1005 0x45a046c25b07ce 0x27341b485851986)) (q (w 0x30344018a0b0f52 0x23432381630d9e 0x9c02d86f50f42 0xf9c11f87ed0a3e) (w 0xcc2046c25b030e 0x129c30e418b8cb2 0x197409981671602 0x1f843ae86e30c06))) (q (q (w 0xf0427c84fb1006 0x1e84046833900ea 0x61c0a586f50d3e 0x1fb411f85f107ce) (w 0x1ff43fb87ef0fca 0x147c3f1802700b6 0x146c03a405b889e 0x1dc3d5871a811b)) (q (w 0x176c3d7846e830f 0x34cc0f9423f882e 0xe52179c3970507 0x1a458743c788ee) (w 0x7ca1f3c453081e 0x1dc44a43eb99aa 0x1dc470440f8f8e 0x13e406944118fba)))) (q (q (q (w 0x105e075805a81a7 0x10da20dc38f1399 0x182c0f9445388b6 0x11d661f89cc88d7) (w 0xd261a48295065d 0x19a241cc5f03e5 0x105c6d844a781f6 0x148e03b8e6e882f)) (q (w 0xe8c3828cad0225 0x45410f8d010d96 0x9c0528aa307c2 0x44e2528416814b) (w 0x81a08acc7b03e5 0xe8e39c821f8eb2 0x15ea069c50b01a5 0x9c45b897f108e))) (q (q (w 0x342c43f80748b0b 0x95414682bc8b73 0x65c43f822884ab 0x8a617b81f5030a) (w 0xac3068d4f1579 0x1943d081310cba 0xf4443f884506b2 0x7d40c28805107e)) (q (w 0x16e4114402b804e 0x7d40c8802b0263 0x4c40c2402b830a 0x1daa098c19103ea) (w 0x135422085df06ea 0x1dd43d08b010ad6 0x21141ac80650dea 0x20fc419884307a2))))) (q (q (q (q (w 0x201441c8831104e 0x342c2dc82f70262 0xac0c281f50322 0x26b40c9402b804e) (w 0xae144802a8263 0x26c06b869300c1 0x2b6c23982450086 0x15ec0b481670cbe)) (q (w 0x1a7c37a83591822 0x17344fb80650f42 0x173c34687571832 0x9c09a861f01e6) (w 0x18618b87148087 0x20ba032c19d0fa9 0x1c9204dc8450a5e 0x66c3dd40d7804e))) (q (q (w 0x6743f141358f7e 0x22ba09ac135034a 0x29a4415416786fa 0x9c2e7868d0f6a) (w 0x11e430786ae8453 0x51c15a4289804e 0x9c2d986f0851b 0x5141f184c0856b)) (q (w 0xac60a082b086eb 0x110645b8b711165 0x15ae61d862d1609 0x7f414c82fb0f05) (w 0x16e64f981f28af7 0x7ca2e6c5310761 0xa940f944918922 0xaa615481f2854b)))) (q (q (q (w 0x7ca2e7c62b03e5 0x14c40f945db8c0e 0x14ce2f885328a63 0xde21bfc02706fd) (w 0x17c424d4379804e 0x17be31181f28937 0x190a303c62903e5 0x12240f9460b804e)) (q (w 0x123624681f28913 0x7ca247c48f03e5 0x12540f94497892e 0x176601385d8892b) (w 0x197230cc0270cb5 0x18940f9461d804e 0xab615681f28c3f 0x177a1bdc02706f5))) (q (q (w 0x2a7c0f945df804e 0x14d62f885348c47 0x7ca271c02709c5 0x2e2c0f9462595d2) (w 0x18ae01387988c53 0x30ba316cc3b03e5 0x2ee40f946438be2 0x196e62481f28c8f)) (q (w 0x7ca32ecc3703e5 0x9c275465f92a2 0x19a60138c4689d7 0x7ca345cae703e5) (w 0x9c64c4693971a 0x1abe2f88c7c8d3f 0x7ca073c0e703e5 0x17c461846cb988a)))))) (q (q (q (q (q (w 0x1ba649681f28d9f 0x7ca378c5f1169d 0x17c443447039742 0x168e01385a28e0b) (w 0x2d520b6c16d03e5 0x335c0f94709804e 0x1a4634881f28e1b 0x337238acbd703e5)) (q (w 0x2fbc0f94725804e 0xd8601383608e5f 0x7ca39ecd2f03e5 0x145c0f9473f93e2) (w 0x1d5e6c981f28a2f 0x7ca3b5cd9103e5 0x31340f9476d92de 0x1e5666981f28f0f))) (q (q (w 0x1b9a02cc05903e5 0x9c6e746e7804e 0x1e9e57a81f28f33 0x7ca3d5cae503e5) (w 0x35940f946bd8d7a 0x5ee0bd81f28f5f 0x7ca3d9ca4f03e5 0x9c0f847bb910e)) (q (w 0x1f0e0138e0883e3 0x90a3e7c0271c8d 0x17c40424243804e 0x1f9e58281f2810b) (w 0x7ca3f4ce7703e5 0x9c4a248099cea 0x205675d81f29017 0x12126c5f10499)))) (q (q (q (w 0x18dc0f94005804e 0x210676281f28c6f 0x7ca016c0270059 0x9c1cd407580ea) (w 0x35606a81f28737 0x1462175c02705d5 0x111a28cc1f3004e 0x9c17744478be2)) (q (w 0x21a672481f285df 0x7ca2f9c5f303e5 0x82c0f948879416 0xee013803a8417) (w 0x1592338c0270ce1 0x9c1714565804e 0xd7e013835e85c7 0x7ca445c0271735))) (q (q (w 0x9c15f488d9a6a 0xaae01382aa857f 0x43a27ec5f109f9 0x9c145410f8be2) (w 0x23ae62781f28517 0x1ed242ac5f110a9 0x9640f947b5804e 0x1d8e3b181f284b3)) (q (w 0x21221d8c3b103e5 0x9c2404849804e 0xc4601383108903 0x1d523d4c7a903e5) (w 0x54c0f94755804e 0x115e22b81f282a7 0x1dca157c2af03e5 0x9c3a14773804e))))) (q (q (q (q (w 0x1d9e3b381f28e87 0x22b2245c48b03e5 0x9c1eb48ad8be2 0x11de23b81f287af) (w 0x7ca436c86d03e5 0x9c33748ef9d86 0x153e013854e8cdf 0x7ca279c4f303e5)) (q (w 0x9c205416182c2 0x1ab601386ac8817 0x7ca19dc5f10675 0x146c0f940998132) (w 0xece01383b28a37 0x3032051c0a303e5 0x2340f94027804e 0x8fe2f8823e811b))) (q (q (w 0x7ca1e3c3c703e5 0x1c8c0f9425584aa 0xae01581f28be3 0x7ca2b5c56b03e5) (w 0x8e433941f38b9a 0xb6c33e83430656 0x1a3c37f82fd05f6 0x17364bf88b68657)) (q (w 0x47a391c345023d 0xc0408f48f585fe 0x14de29b896691fb 0x47a484c60d0c39) (w 0x1b5c6d0491b8eba 0x14a46f749218dea 0x11c426749278ac6 0x22d41b088b2899f)))) (q (q (q (w 0x24b62b08d689253 0x1ff445082ff045d 0x24c603d8182925f 0x21da4a2c3d10f8d) (w 0x253e416894986da 0x399c4a8c80d032e 0x255c4a487da92af 0x6960d287c68fb7)) (q (w 0x255e3ed819b0fd5 0x255c41687ff0349 0x6963ed87eb12a2 0x29a3edc77d0111) (w 0xd1c08f40a78efa 0x22440d288a70fff 0x22140e1850f12a3 0xa14244816292af))) (q (q (w 0xd944484285898a 0x19c1cb86428913 0x103c29184430856 0x13ec2848d090b3e) (w 0x252441688e70f8e 0x22842f2871f1142 0x122443b442b913a 0x10ac0d887c706fa)) (q (w 0x22844a4882d114e 0x3534448442b8a1e 0x1dc36f83110a47 0x114a2cfc1a5083e) (w 0x167c44a8aad014e 0x89438f882d034a 0x12263d68488814f 0x12222cfc89907b6))))))) (q (q (q (q (q (q (w 0x122643b82250e82 0xf841888523113d 0x148e0d28895081e 0x19c03784d3167d) (w 0x107c5568453071a 0x29c24484070a46 0x8943a088770b3e 0x20b40d288931136)) (q (w 0x1fac3e385d10a6a 0x2c6c27d88990782 0x10ac4738949035e 0x1df2053c42b1bea) (w 0x1f1c38d84a50676 0x29c41681a511ce 0x2524112868d112a 0x17f415d80028677))) (q (q (w 0x2bb43a7852b0bee 0x2d40a2801f09c2 0x160c18886270852 0x1f1c207871b16b2) (w 0x22540d288931096 0xc7c112871f0d1a 0x22543e384430b0e 0x226419d88a111ce)) (q (w 0x29c2a08949105a 0x7e683800389f6 0x2c6c0d7802312ad 0xc00f80a70a4a) (w 0x1bdc4f386188007 0x25241be882c803f 0x29e45088e70f8e 0x2244053850f114d)))) (q (q (q (w 0x6bc31f8228814f 0x103c05381a50fb6 0x19c4a4882d11ce 0x8a427d80748453) (w 0x15f419b42298006 0x116c2528b1b02ee 0x3422053c0a70452 0x29c4ab8229835e)) (q (w 0x3344473840e814f 0x22444a4882d034a 0x13ec44c40a7814e 0x29e0e18313014e) (w 0x70e41485c908e9 0x30d2189c1911789 0x11e4145433b987a 0x372467a882e871b))) (q (q (w 0x10ae07d8318880f 0x11d640987231155 0x4f444583450dd5 0x4f647c881d116a) (w 0x1882244c3450485 0x1a143c687650962 0x12c617d82fd0d6e 0xb7e1708de905bd)) (q (w 0x1c341f580c70f55 0x194417c8d22818f 0x13e440688a70c52 0x6943d38625014e) (w 0xfae3b5860d0922 0x31c0ad87570e5d 0x5b455a415b87d6 0x202c27c88a682db))))) (q (q (q (q (w 0x139c2d386a913ce 0x2244416880d0b42 0x1a9c0ab815300b2 0x69427880c5109a) (w 0x12443d580e30eae 0x1aa44f3861c80b3 0xd9444884e7069e 0x13e440688a710ee)) (q (w 0x176c416860d014e 0xff40e28ccf021a 0x12440d280590c46 0x1eac071875702b6) (w 0xb241d68ab480b3 0x16602c86e902b6 0x31628085ef1345 0x13e44538b610f71))) (q (q (w 0x9d44dc86f50076 0x19c4354893b04e2 0x21fc3e3840f16b2 0x1df420f81a51136) (w 0x16403380f302de 0x2244053880d0266 0x6ae1e481aa82b7 0x38ac5c182d10579)) (q (w 0xcda13ec27f04fa 0xc041bd412b8256 0x8de11b822484ff 0xf260aa815710a1) (w 0x249a1f5c4cb1525 0x51c4a643fd8b52 0x239c09a44cb9286 0x13b421d44d3830a)))) (q (q (q (w 0x32408c80290062 0xc60648b7b060a 0x22f208cc3651151 0x1fa265c9010996) (w 0x67404444ed8602 0xa40438a7f0022 0x4606480e300de 0x13c64898c290871)) (q (w 0x4601884c30022 0xa408b83770125 0xc14064801109e2 0x2142008c0310986) (w 0x6cc0c6809306ca 0x21741ed85250322 0x130c2388aeb0866 0xc1408b806f0062))) (q (q (w 0x32400880290de6 0x24c21885a48127 0x32401481c1038a 0x11543ce40118022) (w 0x4421c843b0053 0x10e2008c0310986 0x96c0458b9f0052 0x147c01884c30022)) (q (w 0xa624d80748023 0x1212018c973041d 0x8dc24f80bd0e52 0x11403d839f09fe) (w 0x139a049c0890632 0x65c07d803b127a 0x3263ac8672817b 0x45e46080fb0eed)))))) (q (q (q (q (q (w 0x7165a9801119b5 0x1da421387010c01 0xe0c11282030e3e 0x233a107c58b070a) (w 0x2742d3818916ae 0x10b42138601087a 0x894101871f0ed2 0x1f2c2c583850706)) (q (w 0x276107826f0502 0x96a107c3671061 0x45a04ec8bf013a 0x8943998831038a) (w 0x20c2218c367013a 0xc943a9443386da 0x10ee17f87990466 0x1fbc05e84a51021))) (q (q (w 0x38ac467443b8876 0x1b8421d82f90602 0x19ec39a86ff0d62 0x147c418843b81f6) (w 0x2302218c4311152 0x27604e8431038a 0x37aa11bc0fb046d 0x13ec461443188da)) (q (w 0x6641b288a9031a 0x1fbc21887cb00ee 0x6361c38385094a 0xd1413882fb0315) (w 0x1bd439287c30076 0x223c354893b1372 0x6541b288a90266 0x600088c500ee)))) (q (q (q (w 0x1fbc2f08ab51185 0x11b412b85250366 0x63440880010f96 0x1b8a000c09d070e) (w 0x62e1a386030af6 0xc041bf826f127d 0xe1c1c48a76831b 0x71421d88c088ab)) (q (w 0x608c8001117e 0x4661c383851145 0x21ea111c22308a9 0x83e10780018002) (w 0x16fc01881d51aed 0x19741b6876d072a 0x232429880011062 0xe5221dc20f013a))) (q (q (w 0x35dc0ea80310d16 0xdb410785310676 0x4418809d1192 0x22342178a308677) (w 0x1eec2bb8d5b0776 0x7a43938b6d19b2 0x16fc2de85310a2e 0x138c46141e98b82)) (q (w 0x15ac5db81e5091a 0xd1c07381e903a6 0xcec2d385bd11a2 0xb5c1c3838506da) (w 0x232429880011062 0x10ec10788a9013a 0xd9c454409d8446 0x60008831013a))))) (q (q (q (q (w 0x2761fb8aad0a05 0x35b44548ca31185 0x5f4037812d06ca 0x3ec1c383830202) (w 0x19dc0ae8a6481cf 0x46446183f7054e 0x40641883651152 0x404043819d0f95)) (q (w 0x1cb435889f701ce 0x20c407d87770e6a 0x39e460800106da 0x157c080c6350f95) (w 0x109c2a38077087a 0x1cc44d4896d085a 0xe141c180fb0eee 0x446388c10712))) (q (q (w 0x79643e842c83a7 0x39c45f81d30865 0x1dc21e810081cf 0x27445f842d084e) (w 0x46401d88c31022 0x89425c87410dfe 0xe141c185631352 0xd94454836d1062)) (q (w 0x46204ec55f01ce 0x15bc2a340e78426 0x231c1c48383013a 0x464219409d8002) (w 0x74e11188a88203 0x151a04ec09d10f5 0x233c2c38aa31572 0x231c1c483830602)))) (q (q (q (w 0x27604e82f90002 0x151c213857f0b1d 0x158c55189a914f6 0xe241c283830b0e) (w 0x2744648001118e 0x157c22d85e683d3 0xe0c2c38aa30a8e 0x158c53d858f0b4e)) (q (w 0x231c04e88c90712 0x7a445f83850002 0x5b407388c28003 0x27643d83651152) (w 0x462073c36510f5 0x27421941198e82 0xdb443d409d90f6 0x5b411b883082db))) (q (q (w 0xe1c1c1809d1182 0x5b607381d2813b 0x45c219409d813a 0x221c2a688d0822f) (w 0x109c467855f0ba6 0x2a8c4d48b710a8e 0xe141c185870ac6 0x88c04e88bf0712)) (q (w 0x22a400088cb118e 0x464418409d81ce 0xd941b682251152 0x230c063811681cf) (w 0x8943a087330202 0x5b41b288a90a62 0x27616b887b013a 0x234427c80e71185)))))))) (q (q (q (q (q (q (q (w 0x23242b18a7b161a 0x232c1c48385013a 0x224a000c87b0002 0x643d800106d2) (w 0x1ebc53a8e431581 0x1b5204ec5311686 0x39e0ea82a50e7a 0x96a080c5310d15)) (q (w 0x1d208bc28303da 0x123c4754119838a 0x10e40b1851d0e22 0x5b610481bf0802) (w 0x2c3ca81010931 0x9ac3dd8d1502da 0x197c141836504ce 0x46408b853119b2))) (q (q (w 0x14c4178846a8233 0xbc434941d38506 0x7a608c82830a62 0x74c0f480510931) (w 0x14600581190506 0x1aac1de87971069 0x29bc01786f90d4a 0xdac17681910a1e)) (q (w 0x1bc28b8471138a 0x10040b681d508d6 0x1b0c118860d055a 0xe3c1b18703037e) (w 0x14c42c482151996 0x7ac08b865f0412 0xbe02882830232 0x1d9c178879d08d5)))) (q (q (q (w 0x5b610485310af2 0xbc404e80e70a2d 0x5b4017851d05ea 0x46432f82830a62) (w 0xab40df402f80a2 0x239c509409d8d26 0x1c0c1b586610a2a 0x3454200828502c6)) (q (w 0x27401785b90f76 0x45c08c81eb00a2 0x18b2017c5310506 0xba416586510b8a) (w 0xe5462e85b903ce 0x18b2028c5311a2a 0x1443ca86610976 0x1c0c005817b0932))) (q (q (w 0xea41e783ad0802 0x34543dd85b9072a 0x14c4345802f0a62 0x198403a870280a3) (w 0x8b434f409d8d16 0x181c3f3848f0382 0x2741db83a9072a 0xbc2e180510a62)) (q (w 0x120c1d485d6813b 0x27428386cb01cf 0x39c017409d805e 0x39e298868b0d96) (w 0x8c208bc10116ce 0x2edc0bd83630016 0x1c0c102825d0596 0xf3c1d687151a72))))) (q (q (q (q (w 0xbc298838f18ba 0x39c1278599013a 0xbe08b810100a2 0x14603c814502fd) (w 0x234a04ec63302f9 0xe52073c7f10466 0x12540e041018cb6 0x4661fb8622822f)) (q (w 0xfd42648c61022d 0x177468a85c30d96 0x18b208bc5310cb6 0x14c4005849510da) (w 0x248c3a288b682db 0x17720bdc9251142 0x8b412d41bf91de 0x3454630816d0382))) (q (q (w 0x1d8a0b6c531037e 0x14c40df83f50762 0x1c9a08bc11702da 0xaa413381ef03a2) (w 0x20540b0846b111a 0x45c0e08495055e 0x14c40df8d1518c2 0xe4426f8642822f)) (q (w 0x25a40fb837882c3 0x5b62d885af0cae 0x23c405d812f0299 0xf7c0c189eb0e16) (w 0x249c2c7804f084a 0x219c483861502da 0x415d80210a52 0x5b627c8924825f)))) (q (q (q (w 0x92c2fe88dd025e 0x133423880e30022 0x151c0b088fb098a 0x157c1e782f91ad2) (w 0x2af4325864f0782 0x1da448889190a52 0x161c55182030f02 0x20fc25c86b10dfe)) (q (w 0x15ac2e787e6825f 0x1344545844882c3 0x1cda0dfc47909aa 0x137421684c10242) (w 0x217a090c0011516 0x7060db81bd1c6a 0x74617089e102f9 0x6bc1938211024d))) (q (q (w 0x1a042db412781b2 0x5c20480490492 0xeac0b48de50172 0x1a844f3817d1822) (w 0x1bd437b893b136a 0x173408f41698002 0x74e2e6802c82fb 0x8e40fe8e37111d)) (q (w 0x5f42c2868d052a 0x89418c86e709ae 0x22dc41f890710ce 0x442385cd103e) (w 0x5f416d86e683ab 0x79e2e688b70632 0x4b412d83691142 0x544423883f02b2)))))) (q (q (q (q (q (w 0x347c0e9415582aa 0x5663fe883f09f6 0x5620e9c4fb108d 0x5663d5810d020a) (w 0xa3c4f389090bb5 0x3ec27385e30d52 0x378c18d41e9869e 0x192c57882a907a6)) (q (w 0x20fc3d185db0c9e 0x207c492834f03d2 0x125c27d84f9156a 0x22840ac88ed116e) (w 0x74e28f81d282b3 0x74c08f415982b2 0x1cec27c8925068e 0x1e8a0e9c2d7116e))) (q (q (w 0x125c15685db068e 0x5640e941e9924a 0x7a445b41599142 0xaa0acc15909f2) (w 0x113c0ac41d389f6 0x207c42385e282b3 0x37540ef868083d3 0x407d875305ca)) (q (w 0x13ec0f4883e83d7 0x228441f80fb116e 0xdb40b688ed060a 0x33e067828f04b6) (w 0x33a0b6cd1f03a9 0x222067c25b06ca 0x14a448c41e99112 0x1aa44dc886083db)))) (q (q (q (w 0x20fc40f884709ce 0x3ec22788b709f6 0x22dc18288a10532 0x23b441f8159089e) (w 0x2c05084c883df 0x24ba005c1ef0926 0x228441f87fd01d6 0x34406c816c8143)) (q (w 0x554059800b0142 0x33c0ac844f116e 0x2e28f81ef0926 0xd7a050c9211115) (w 0x23ec22788b70336 0x33e28f883f0016 0x34647681050229 0x237408ac07703d1))) (q (q (w 0x1f6441f80fb1a12 0x147c06787fd01a2 0x33e06787fd1cce 0x22dc473875b0fb1) (w 0x23ec68488dd06c6 0x147c41f819b0016 0x5563fe80cf1142 0x1dc0accd0911b9)) (q (w 0x399c45b87d90c92 0x20fc00588fb06c6 0x55406788a10a3e 0x40c66f41e9924a) (w 0x143420a839483df 0x147c44485db091e 0x143c0f440d981b2 0xbe408182ad01b2))))) (q (q (q (q (w 0x55406788a103de 0x22840f7850f131a 0x7bc18a8155019e 0x33e06788a102aa) (w 0x22dc2ad840b0059 0xc1445082ff089e 0x33c0c881af0ffa 0xb628f883f0016)) (q (w 0x1f6408a81af02b1 0xc1445080fb1cce 0x1492067c51f107e 0xc9c093803d07aa) (w 0x399c06788ed020a 0x237201ec007035e 0x228420b8d0901ae 0x1ff43ec8199060a))) (q (q (w 0x239c28f883f007a 0x156c14c81d0819f 0xbfc22780d9916e 0x105c06781910ffa) (w 0xb418288a1007a 0xb6005851f107e 0x2cc12d836503a9 0x20fc005802d1c42)) (q (w 0x1f0c33f403d8a3e 0x24ec15c83550dea 0x2c5405e81d1013a 0x219c450873b01f6) (w 0x1f641828195120e 0x207c47d80b307a2 0x344005883f1c42 0x2ce016851f007a)))) (q (q (q (w 0x10c0a5838b0819 0x219c49180b3124a 0x20fc00588fb120e 0xf401580d1103e) (w 0x2ce000802d0a3e 0x101417c8d0f0a29 0x272021c043023e 0x193c45082f901f6)) (q (w 0x387c02140cf96d2 0x10e40f88fb124a 0x33c12d83650b99 0x388405980430bde) (w 0xb401e80d10056 0x10e005851f107e 0xc1445084170631 0x20fc71080431cda))) (q (q (w 0x2e28f802d0016 0x1a02016c0010f49 0x434140438002 0x33e000870a8167) (w 0x19e2068c0010ce9 0x454a41038002 0x49e0008566822b 0x23c20aac0010aad)) (q (w 0x40a641598002 0x65600082a2829b 0x15920ccc00111e5 0x414841d58002) (w 0x7be00084d883d3 0x10fa102c0010895 0x403e42098002 0x83e00085fe80fb))))))) (q (q (q (q (q (q (w 0x153a108c0010cdd 0x433642138002 0x88e00084e8842b 0x24a052c0010149) (w 0xdb441f40018002 0x8c649d817e8127 0x1a92019c3650065 0xa45bd423382de)) (q (w 0x8de44b81f48053 0x2ad2124c13309ad 0x22e04583f9126a 0xb4c1bd82791c35) (w 0x97625c86ff049f 0x227c45a87451239 0x22c12d4267923e 0x24340ea891e8117))) (q (q (w 0x6743ef428590e6 0x2114473806c8523 0x35a2036c8450522 0x15424e42918ade) (w 0x200a02ac4510b7e 0x1d6404d42a3894a 0xa961f28cb08137 0xd0433e81550125)) (q (w 0x24e4338907116e 0xa9e196804b065d 0x22240cd8e670ff9 0xc62156c83f108e) (w 0x19ca157c6e705b6 0xc7c25842bb8dd6 0x81c294834312da 0xffc16985630b0e)))) (q (q (q (w 0x219c48389190312 0x38c66d8ca88597 0xa6406c8b3505d3 0x196206cc55b116e) (w 0x1c40aa42ed808e 0xd3402f8de485e3 0xbd6068867c80bf 0x30a18ac3a90049)) (q (w 0xe7c0f240c38e1e 0x20604088a083cb 0x9fa18dc5450bf1 0x1f2193ca7d1332) (w 0x40c07f432f8092 0x33444a1807b01ff 0x7dc13d433b80a2 0x62436883410686))) (q (q (w 0x544546434d84fe 0xb142ed41518926 0x67c41242d185a2 0x67c3ee43638fbe) (w 0x183430c419f9046 0x2094100881e86cb 0x44425684c88403 0x147c58d81f48223)) (q (w 0x6121b3ca3d07aa 0xd9c01b836d91ce 0x147c26940378a3e 0x2c6c01484c686cf) (w 0x1c06e816309f6 0xd9c0848125147a 0x42408880370322 0xdc003819106ce))))) (q (q (q (q (w 0x61443f81f4800f 0x27b201bc4fb0053 0x1bec0cf40dd821a 0x146c231823f06c6) (w 0x149427a863f1392 0x13ec27c805b0322 0x13ec3ae84c9020e 0x12240d2410d89f2)) (q (w 0x53c1b583c90e92 0x374003812d02ae 0x36f2088c10d0922 0x68c0d08b9510fe) (w 0x1d240e781cd0396 0x1492003c0dd000e 0x63c02b84cd19d2 0x1a6c01a4057820e))) (q (q (w 0x13ec0c8800700ae 0xdc08684870222 0xd64bb8436800f 0x2a4056820d007d) (w 0x15e1a386fa807f 0x90a054c51f06d9 0x65c41740dd98aa 0x69406e8107901e)) (q (w 0x239c015875d07f6 0x147c00380a907a2 0x436322892a8153 0x11ba01ec03d0e8d) (w 0x263c0c881119596 0x90c1b9822e824b 0x4940718075029f 0x20840ce87c9028e)))) (q (q (q (w 0x4d40fa84a5000e 0x210a092c51f0152 0x8fc1e088450332 0x2b2c237850f00ea) (w 0x49441c8827105e 0x129444480070322 0x147c054813503ea 0x42c4c78110800f)) (q (w 0x7d42528007034a 0x147c0c880a9026a 0x4d411481f4800f 0x1e28f800708ba) (w 0xe9c008c0110989 0x1c51e40a99532 0x446043825a800f 0x692054c0a91635))) (q (q (w 0x1a092c25b06d2 0xf5c3054007889e 0x134c11487b082af 0xf440fa41858322) (w 0x1ce20c7c4d30a1e 0xbaa0cfce1b033a 0x4520d0c31916be 0x38c3d5411580f6)) (q (w 0x122c1c880d48397 0x6400d836081ab 0x12c02685c6839b 0x73e14c82e48097) (w 0x23d2106ce110729 0x24c46a5423f868e 0xbce0ec82f286c3 0x352c05985530355)))))) (q (q (q (q (q (w 0xd8e025817e8357 0x78c1b3c0430d89 0xa6423c88ae86d7 0x15ea1b6c5f90bee) (w 0xde66d0837386e2 0x73a06dc31701b5 0xde40f741cf81f6 0x3ec002437981f6)) (q (w 0x1e0404088548707 0x59c3e840818406 0x62a0b3c8371202 0x80c4dc814b0dea) (w 0x229c65188bc8317 0xaac44c43859202 0x384c4064387913e 0x13ba1c4c0a71132))) (q (q (w 0xc0405e438b8ec2 0x2f644c881711fe 0x22821d8c34703e1 0xede448889f0c12) (w 0x56e07d815b1129 0x21121ddc6bf05bd 0x2cc3a843b18762 0x15f458d40b38a5a)) (q (w 0x227c26784c8877b 0x624137844c8793 0x22ec1e7c3691122 0x136c23043d584b6) (w 0x81c272860b06ae 0x213c3f68713023e 0x22ec307814b0f26 0x12943ae8a6687af)))) (q (q (q (w 0xf5445e8ab107ae 0x12e410186ff13ce 0xf562e885411176 0x10441ebc3d1082d) (w 0xa0470543df914a 0xf960c685bd081e 0x21841a684a51031 0x32a41e48299082e)) (q (w 0x17441f285fb0716 0xda403b8147083e 0xda41ef825b01c6 0x1da434686e104b6) (w 0x12e437a89b913ee 0x141888203044a 0xd361ea841f0296 0x2294495834714f9))) (q (q (w 0xf2644d877e8717 0x1d0c08f829503fa 0x1d741d782d301ba 0x29a1f2c2031372) (w 0xc3407f43f58226 0x6ec14e858b070e 0xebc1f280dd023e 0x1e400283f50eba)) (q (w 0x80c4dc831100f6 0x96c1b4838b02de 0x51c1a682031372 0x1fcc11b40ff87aa) (w 0x5bc07f834d8322 0x89c03d819481ff 0x224420b80890632 0x203c252871306d2))))) (q (q (q (q (w 0xf3c45e8b1f1562 0x12e437f820313ee 0x22ec112868d00a2 0x3fc017825b116a) (w 0xf44442803a870f 0x32a21c5c40f101a 0xe2a04ccca30132 0x26604c83af814e)) (q (w 0xda404c8d6104cd 0xe1c0a3831104b6 0x12e44fb868d0dfe 0xbc20f8203044a) (w 0x2660b7834d01fe 0x3fe1ec84a50ddd 0x66c1c3c4a50fe9 0x1fa1e7c16f086a))) (q (q (w 0xda444c830101fe 0xf3c25c86ff04b6 0x5bc04c88af11fe 0x3fe1a383268133) (w 0x38c07d81171951 0x116c54189cc822f 0xf961e887c887ab 0x22521fac45b01a5)) (q (w 0x16f41ea88e1031a 0xc1425c86ff0132 0x7dc10e81e8831b 0xccc67a80f70686) (w 0x1418883270312 0x238446d88951c76 0x235c42988ab0e32 0xfd425c86e102de)))) (q (q (q (w 0x63604c8305031a 0x8763e483770fd9 0x238a1eac1c51951 0x22ac47088950e8a) (w 0x203c114855c87eb 0xe2460884bd1946 0xfd40e28ca908f2 0x27dc34687330dfe)) (q (w 0xc1410182250972 0xfb20c6c099031a 0x10c15f86390686 0xeb401242bf81a2) (w 0x3ec2898ca9131e 0x38ec23a807f01c6 0x2644558305112a 0x1cc15c8194804b))) (q (q (w 0x22418c822700e2 0x299418a4073823e 0x2ec218ac5110a26 0xaa43c343898aaa) (w 0x117c5c088690c6e 0x71429880b11aaa 0xc140b7836f01a6 0x9422d818d004a)) (q (w 0xc1471d811e804b 0x26445588e3068e 0xaa60e280b1804a 0x2721d6c45b0711) (w 0x11a204ec2330eba 0x12943f685710e56 0x116c1d68397013a 0x224409180fb005e))))))))) (q (q (q (q (q (q (q (q (w 0x2c4012818d1176 0x10e21d6c3051952 0xc82135c28304d6 0x1a4c0b0886908b2) (w 0x9ac1d48395091e 0x117c31b89731aaa 0x21a2135c5311702 0x299424781610db6)) (q (w 0x117c5c0863704d6 0x2720b0c5311aaa 0xc0407d85710546 0x24ac1c288a71276) (w 0x227c053848084d7 0x5bc1358383068e 0xeb41828ca9004a 0x63405882a902c2))) (q (q (w 0x5bc1b780b108b6 0x7147164025860a 0x32a418a80bc8163 0x22bc04c88d5038a) (w 0x24020b0c025060a 0x226418081610ffe 0x9445788ff060a 0x18142528286804b)) (q (w 0xcc12d416182de 0x8dc04c81610067 0x19f2012c02502de 0xd04023827702aa) (w 0x7bc18880050686 0x248c14c86e703f6 0x51c485886f114a 0x58613b81e88133)))) (q (q (q (w 0x541e584e10425 0x27c38d8bdb0852 0x1dd403b82790886 0x1b2200ac1410296) (w 0x27e1e8841711ce 0x183c30585d50b19 0x1e4c3e4809f117a 0x6240a5806b0d1a)) (q (w 0x224409188b7044a 0x143c492418d9176 0x228419380ff12fe 0x94182818d028e) (w 0x6241a1816083f7 0x103c12e87c10fa6 0x105c001838a8427 0x5840c4426b87a2))) (q (q (w 0xd1c4538873121a 0x1bec45341618686 0x84c13581610486 0x1437f807900f6) (w 0x7ec33584b90622 0xc140c681470132 0x143c4714099804a 0x225419380ff0f36)) (q (w 0x6340a3809911c2 0x1f4204cc025060a 0x1ac48086ef07a2 0x226418087451b42) (w 0x12e437f86e1060a 0x26445788ff11f6 0x143c4114099804a 0x228439d80d882c3))))) (q (q (q (q (w 0x3661828099004a 0x1ac466882f11285 0xa6433e86b90f12 0x2cd417481d0831b) (w 0xd0c1a0818d05fa 0x51c2a082790576 0x3ec4fc418d8532 0xf6c1cb8ca908f2)) (q (w 0x21c1dc8439038a 0x96c03587c908ba 0xc1406c88910246 0xc40641fb8132) (w 0xd140e28ca91946 0xe25c825d0d62 0x71421b816b1951 0x894188874100de))) (q (q (w 0x7ec001845d028e 0xe182809901b2 0x240206cc06b11f5 0x2f429d81b1139e) (w 0x1f440e28ca91c5a 0x23fc44c830101b2 0x107c1828003115e 0xab2001c0250132)) (q (w 0xc012809982de 0x36607d814e817b 0xb402183a118ad 0xac41ba852b0e9e) (w 0x183c1558289056a 0x22f435887330e82 0x1fb41e884b9044a 0x213c45588bb0f92)))) (q (q (q (w 0x1fd20b5c4791162 0x53a0fdc8211cce 0x66c0ce816b028e 0x5ae00382f701f6) (w 0x22bc47f8301045d 0xc140d280fb02d6 0x1c17b8541017a 0x399c3f640bd8006)) (q (w 0x1b6445c416b8f92 0x6440cf89c51b42 0x69414c800705ee 0x10e41d48b1a84bb) (w 0x96c12e845d010e 0x69407d82b302d6 0x67417b816f060a 0xc003819b032e))) (q (q (w 0xf52001c0bd083e 0x5ea05ec00501f6 0x228437f81e70a1e 0x942ad83050972) (w 0xb7c07b836683cf 0x9dc3568419044e 0x62413f83e104e6 0x22ec4488123116a)) (q (w 0x14437086ff1162 0x1da42fd84b90d62 0xf7c495425d8406 0xf5c133426b8c8a) (w 0x9ac1098d61113e 0xc44002866b00f6 0x1bfc028825d028e 0x8943a084b90d62)))))) (q (q (q (q (q (w 0xf6428789008427 0x23fc44c83010e8a 0x12e437f816f115e 0xf443e6425d860a) (w 0x38ec3aa83f500d6 0x12e437f825d0426 0x5bc0f3802f060a 0xba0f3c0030a82)) (q (w 0x10643a942138006 0xf6c0e286ad1952 0x9cc13b87c90772 0x47c035825b0dc2) (w 0x48c45b84b90312 0x22c442788bb1122 0xc140f38003004a 0x9ae05e88a484bb))) (q (q (w 0x141a280f303a9 0x212c053889f101a 0xc04184830b1136 0x1c8c4064005828e) (w 0x32a400280bd014e 0x84c12e826b038a 0x1fa002c30503ce 0x23fc44c83010162)) (q (w 0x79c1828005115e 0x237c73387dc800b 0x6740b5802a8163 0xc002816f0336) (w 0x8943a080ca817b 0x135c137859a8197 0x1bfc06583470a5e 0x96c03781470972)))) (q (q (q (w 0x4341808dc903b2 0x51c44080990a1e 0xc0b7802b017a 0x1b8417b81a501f6) (w 0xc1410980070972 0xac0fd8025000a 0x140cd800302de 0x13542688204804b)) (q (w 0x32e11487ec817b 0x79e0b782290269 0xf9c1d48063007d 0x21c041843906ee) (w 0x6440f3845d0772 0x94109816f0056 0xe12d8003000a 0x22f4002c75d0df5))) (q (q (w 0xffc0c488a6804b 0x18e0aa8214807f 0x20e11080430d99 0x2902043c18b11c5) (w 0xd0408f41e7868e 0x1a3c3c083730d72 0x12e4101827304ee 0x2294491829903de)) (q (w 0x24aa102c90b10de 0x84e48588a50316 0xd0c1a082770775 0x1e403d81e88443) (w 0x7bc044827304ee 0x21bc452892304bb 0x13e4012426b9216 0x10442cb402589f6))))) (q (q (q (q (w 0x13e412b88231256 0xc9a12bcab509f6 0x22f445388250266 0x19cc37b89e714ce) (w 0x15d43ae8d3904de 0x2ad427a84fb09f2 0xa6412b825a8507 0xc14188bb114a)) (q (w 0x19541094257860a 0x81647088bb040a 0x223a109c3d10f79 0xc24346865900f2) (w 0x89426b827304ee 0x226c450803f12a2 0x8043ae8133064e 0x225407f88e28507))) (q (q (w 0x13e410082830266 0x3ec27640ff89f6 0x81407f80248403 0x162c18282570a82) (w 0x98c69c40258006 0x2ad427a857518ba 0x816298862481ff 0x3fe29880ff06dd)) (q (w 0x48c08f84fb0eb9 0x4cc18c42578006 0x9ac3ae88fd101a 0x98c27680a684c7) (w 0x3fc27c825704d6 0x14c40638ca902b6 0x5bc0018025060a 0x372417984be81ff)))) (q (q (q (w 0xfd437a86d70e56 0x11c407f88951c76 0x56c10284f90c5a 0x14c418280c71952) (w 0x220a012c003004a 0x3fe1fb8ab51392 0x299a012c003004a 0x8bc3e44263868e)) (q (w 0xda0cfc1a5033e 0x94001826b82de 0x208c14c8860804b 0x9fa141c8bb114a) (w 0x86c19642218442 0xd14157803a850f 0xee0a586f50266 0x3ec144c7ab1951))) (q (q (w 0x60607b81808547 0xc62154c0e30511 0x2ad208ac089022a 0xc27c82b39492) (w 0x13e400142b5804a 0x9fc11e88a68577 0x99c27d875d0506 0x1bd434782bb02f6)) (q (w 0xc15a814b0972 0x95a11ec305004a 0x75212bc2bb060a 0x212c174c2b7016e) (w 0xec43084e71136 0xb4c6ff81fd0266 0x894346875d023e 0x1fa178c4b90d1e))))))) (q (q (q (q (q (q (w 0x43418082010552 0x99c12b82f1014e 0xaec0a586f502f6 0x94001823d056a) (w 0xc040864201860a 0x2ec03e410d8e76 0x21fc3f6423d808a 0x4340cf822f04af)) (q (w 0x6740cd84f9034a 0x1c17b80fb02de 0x13e41598305034a 0x67e00180250402) (w 0x74a0d2c2570f91 0xc100819f02de 0x67e1a282488007 0x2292100c1331d09))) (q (q (w 0xda4452422f860a 0x62418082208493 0x240c42f889d0532 0x1a240a586f51222) (w 0x62c12442218b0e 0x95e0ac867c8493 0xaa610d85b10b21 0x29d410c819f02c1)) (q (w 0x16ec2e342b38a6a 0x1e3c31083230b22 0xd041a186850ee2 0x23fa15ac587063e) (w 0xa540ea814709f2 0x21bc48585f9053a 0x164215dc587063e 0xa4210dc21b048a)))) (q (q (q (w 0xad40ff824583ee 0x7fe294811f040e 0xc1414184a51109 0x80c347876903fe) (w 0x1744159891d0972 0xc48a886f1216 0x582141c92b1176 0x8ba148c8bb068a)) (q (w 0x242c14882d306e6 0x162c25c868f1176 0x8bc4458160845f 0x5860a586f51176) (w 0x171c00b80490085 0xc94191831902fe 0x7243c78621053a 0x1a341a083430d0a))) (q (q (w 0x1262c3831f044a 0x75416a820111fd 0x1e3c310829d0bea 0xb4c15d82c10ebe) (w 0x21bc48585490092 0x2a8c11287411256 0x8062948587063e 0x47c10382770091)) (q (w 0x58448e85290402 0x22ec49582831246 0xc485886f122a 0x206c25287f88093) (w 0x30f421c80aa82c3 0x273413084f908ce 0x267411685bd127e 0xc29a824d14ea))))) (q (q (q (q (w 0x10c038817e8157 0x85407480e50422 0x8060e4867d04f6 0x9d4108c8e70fbd) (w 0x200c18682070402 0x1d741a08343094a 0x21cc48688bd0ba2 0x894346814b0dea)) (q (w 0x67c023877e842b 0x200c25288250aa2 0xb4c184830d0616 0x8943468215023e) (w 0x8b648688bd02de 0x8b2117c4171b41 0x2ae024858b0156 0x129403b84f90df1))) (q (q (w 0x3c1d38ca880ef 0x27341c488af0466 0x1dc455845b09f2 0x1a3425283d10f92) (w 0x8d2007c2250e82 0x35c1cd8d1d0b3a 0x265420b86dd04f6 0x203c1a883691122)) (q (w 0x1a3425c85d102de 0x22c42c38aa3044a 0x81c12087ed109e 0xae411340d78e26) (w 0x22444ca841706b6 0x28cc06b816506d2 0x213c45885871546 0x81c12088711166)))) (q (q (q (w 0x3e12d800f0e26 0x3c08f83050245 0x3e00180ab0092 0x32a206bc3690fd5) (w 0x205c11983a7066a 0x116c27c89cd0712 0xf443de80771026 0x1a3406b8077894a)) (q (w 0xc04186825b044a 0x15a412240d7868a 0x201c40c87e10402 0x29a0b2c81d1036) (w 0x8bc0b2822d86d2 0x1a340a586f50ba2 0x81c2c38689044a 0x96c112868d00ee))) (q (q (w 0xd141a0834301ae 0x3c00180ab0092 0x35e1b48dfe80ef 0x10c1b4889b0391) (w 0x8e40238017053a 0x139c44788610372 0x89434680d7033e 0xb4c12d84b90d1e)) (q (w 0xc240a586f504fe 0x96a06bc11f0616 0x1dc13f80d7045a 0x1240a586f5001e) (w 0x218414e8284801f 0x200c25288250266 0x47c184830d0616 0x22f425c868f042a)))))) (q (q (q (q (q (w 0x3e02480ab001e 0x35642ef82470805 0x1584184830b06e2 0xcf4104832e80ef) (w 0x1fb42ec80e901ca 0x143c2d3815f0df2 0x1a1433184f907a2 0x183430986110f92)) (q (w 0x1f3c035827304ee 0x1dd419f8077040e 0x894346814b0f26 0x22dc2b0884f1162) (w 0xc4598049001e 0x9e41f240ab8b16 0x35e08f82d30e26 0xdc46ac85ad1b2d))) (q (q (w 0x1dd418083090616 0x35c42788b10296 0x22bc04f81e081cb 0x1f2435984f90d82) (w 0x1ac13982770c26 0x8407282070f9e 0x22d4438892d0882 0x22cc45b80d70156)) (q (w 0x3c02488b1109e 0x894346814b0f26 0x27e00185871546 0x1da055c50f1035) (w 0x143c2e688071032 0x2032055c58b0156 0x1a24117850f060a 0x84a06bc3450b0e)))) (q (q (q (w 0x39628785cd00d6 0x1dd41a280ab01ae 0xbb444740ab8296 0x35e112868d033e) (w 0x9cc06b850f10ad 0xc3418487fd0fee 0x9e410940e98616 0xa740414165903e)) (q (w 0x6e411c8047002e 0x67c273888f10c2 0x12e434782250d1a 0x784287816483c3) (w 0x2ac08f82d301d2 0xc00780490b16 0x846bc40ab813e 0x8263598b7101d3))) (q (q (w 0x201c40c8529125a 0x2a8c2e68a1d103a 0x143c18583010b0e 0x84e1a18341068a) (w 0x14a435980e90a8d 0x20642b08277125a 0x173450e881d100e 0x2a8c344822f0a1e)) (q (w 0xd0c1a083450b0e 0x84c0728213040e 0x86c10440e5868a 0x1f943fc8529125a) (w 0x3a63fd87fd0fee 0x7540ec892d1205 0xa7412d826d02da 0x7840dc821900de))))) (q (q (q (q (w 0x4cc0cf888f10c2 0x894346816f02ca 0x12e434785871546 0x9bc08f830b0612) (w 0xc2c074850f05a6 0xb4c13f8309061a 0x27c05580e5023e 0x52c37a800f0092)) (q (w 0x80c3b485871546 0x1ac108409f8006 0x52c3ba875d00ee 0x2494439890d122e) (w 0xc1445340778b16 0x1bd4024807704fe 0x3c04f80030296 0xc041858d9680ef))) (q (q (w 0xd040108873121a 0x1762055c8bd0686 0x33a072c86b0b56 0x1e443af84a30786) (w 0xd040558207010a 0x243445e814b0f26 0x14a45b8892d10e6 0x161c5518917123e)) (q (w 0x9cc6cb4085924a 0xb4c13f83090616 0x840728085023e 0x247c294892d16e2) (w 0x21cc4928d7500ee 0x1da404f8917121a 0x80c37a87751546 0x124001814b0b0e)))) (q (q (q (w 0x8e4100400f801e 0x89434681470662 0x7f41a384b90d1e 0x1bd4384860307fe) (w 0x13ec47f40218296 0x208c25288010042 0x21bc45d83ff03c2 0x17a2010c5d11216)) (q (w 0x182c137855f04a6 0x183c3c98713040e 0x12024c00f0296 0x8432a8049094a) (w 0x8402b800f0b16 0xdea002c58b001e 0x80200fc5a7003e 0xc3a010c1fd060e))) (q (q (w 0x208c16b81330692 0x8440084a505e2 0x1bd434787690436 0x80c08f81fd0d1a) (w 0x8940a585290972 0x22ec48e834707fe 0xc485886f122a 0x142e8800f0caa)) (q (w 0x18642d886b68043 0x129414f875d0da6 0x195438983010616 0x1632024c84f1162) (w 0xd5c24f81270b5e 0x12408f84e50c16 0xc7c55885f9017e 0x92c37a87930f42)))))))) (q (q (q (q (q (q (w 0x22d4438814b0b0e 0x15c307884f1166 0x3c00180050042 0x242c2c58248800b) (w 0x2472010c8bb04b6 0x248c1a3802107d6 0x76464640219176 0xe5c2388a2514ba)) (q (w 0x32a40858c4b0992 0x16cc2da81c9005a 0xbe409187130616 0xc7c30585211562) (w 0x158437a87931546 0x22dc35a814b0b0e 0x183c458884f1166 0xc002802100ae))) (q (q (w 0xa540ea4005801e 0x3e18c86e7016e 0x8672d850f0465 0x1a6a024c1dd0da1) (w 0x13e445e40578362 0x1fe07d807e80ef 0x2092042cdff101a 0x1dc09984f909f6)) (q (w 0x5e400040218042 0x264c266407783ca 0x106c1ca831d19f6 0x9bc65487ed11de) (w 0x22440c4876101d6 0x1a3445e825b06d2 0x27e18c80e3044a 0x9dc13982c30695)))) (q (q (q (w 0x62408f86870f9e 0x22dc18288910246 0x140a58793013e 0x22ec42788b10042) (w 0xe5204fc0031166 0x2e92055c977140e 0x196c53288e9074e 0x44c41140bf8592)) (q (w 0xc1418c88a50076 0x9dc13981e8819f 0xcaa072c1ef00f2 0x12e4035807102aa) (w 0x3a0c12f40e98632 0x144403780ab006a 0x3a43ee81ad11c2 0x32a4067892301ca))) (q (q (w 0x3ec07b88231002 0xc64188803b06be 0x24ac47f8305114a 0x27c010890b10de) (w 0x1df41e887b4806b 0xc640b780751952 0xe52067c005060a 0x133402a83a711de)) (q (w 0x1c415f40bf817e 0x42c1bb87c68217 0x1d84079889b1096 0x33c05f8ca90efa) (w 0x1a34071817f002e 0x52c11283190dea 0x14001816f060a 0x32a43b083ae817f))))) (q (q (q (q (w 0x5fc0a586f500ea 0x1418282250d1a 0x1f2067c021013e 0x1d1c07880410216) (w 0x219c48388a10016 0x2aa005c017083e 0x1f54020c94711de 0x2cb408040ab81c6)) (q (w 0x2a080cb710a4e 0x2aa005c0e310f2 0x240c42f889d01d2 0x1a340bf806f0632) (w 0xe5c1d38101044a 0x38c2c38aa3099a 0x33fc4e640ab8632 0x2c055831901c6))) (q (q (w 0x5fc18c814b0dea 0x1f1a005c2250d1a 0x226c425810b0366 0x1df43b080f313d2) (w 0x5fc00b800b1952 0x89418c86f50d1a 0x33c20f83050296 0x14001816f017e)) (q (w 0x2e01a809f0042 0xe52055c3771005 0x2b405780690072 0x23bc0d6807512ee) (w 0x209408588030fbe 0x3c4075826f1952 0x229c01f83850076 0x1bd434680e3060a)))) (q (q (q (w 0x89418c806f002e 0x21cc48083110296 0x1401a800b121a 0x2242005c09f0042) (w 0xd607180050546 0xe607182a31149 0x226c425810b1289 0x32a43be876101e6)) (q (w 0x5bc01a80390f56 0x52c37a80050016 0x1a340bf801701c6 0x841828319044a) (w 0xd415188a6806b 0x14182831901c6 0x47a005c00b0042 0xc14010c8a5055e))) (q (q (w 0x22ec1a388ff028e 0x107c03a40358016 0xe405487188073 0x22da01cc16f0466) (w 0xd5c33e84a504ee 0x9fc0aa84170eba 0x22c442788910312 0x19540a586f51562)) (q (w 0xc2c1e440698016 0xfc301874509ae 0x162c03c8069068e 0xc640a586f51562) (w 0x1401a803902fe 0x195418282250d1a 0x210421b40698016 0xe9c477839507de)))))) (q (q (q (q (q (w 0xfd403cc0e3099a 0xc640bf806f00d2 0x89437a868d0072 0x2c32a83050296) (w 0x77c0ca4039800a 0x1d846e48753028a 0x22cc45788910246 0x3a22034c0050006)) (q (w 0xc6437384d701e6 0x1d14185882b1136 0x1a41a3803f0c06 0x1a343448ab1060a) (w 0x52c11285870dea 0x1401a80391952 0x114a01ac00b0caa 0xe622d8b63126e))) (q (q (w 0xfe0a4841905c1 0x5540ca80490cf9 0x5140a0803f01ee 0x2ac413f83570342) (w 0x22cc45788910246 0x1a24458884f1176 0xc0a586f50b0e 0xfe00283050016)) (q (w 0x12641581470e99 0x5c03e833b1131 0xabc0dd80b7008e 0xc6437384d702fe) (w 0x221408d80490456 0x12cc01f83470c06 0x1bd413382250d1a 0xd400586550296)))) (q (q (q (w 0x2ac4034403f860a 0x1d8405340699176 0x32a403482f10092 0x1a343448267007e) (w 0x52c11285870dea 0x2c32a8035060a 0x5341ac8772806b 0x13405a80f901a2)) (q (w 0x1bd426f80770002 0x186201fc14b0f42 0x1f22024c53f0a7a 0x96c38d84410d2a) (w 0xe5c37a893b1272 0x13ec3ae86e904fe 0x38c08c88ab03b6 0x1eac3d385270592))) (q (q (w 0x2c32a8003018e 0x224445d8005006a 0x1062034c12d060a 0x1a241ab80bb0292) (w 0x3ec2c3811f044e 0x1400580691952 0x22cc45d884f1162 0xc1409188910006)) (q (w 0x140e5831900d3 0x10ac6544077806a 0xc14448806900ee 0x424082874a80d3) (w 0xb246ff81530f56 0x164063803b0e8a 0x52c37a8347023e 0x35b401c810c80ef))))) (q (q (w 0x29a4000806f11c2 0x21bc48a88a501f6 0x89434684df0caa 0x47c44280771952) (w 0x2c1828069068e 0xe600280350006 0x21401c8745014d 0x52c37a812d0266)) (w 0x47c44280771952 0xd41828069068e 0xd600180050016 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312449737668424247267662166745110),(1,136354945515551),(2,1116994969887047711),(3,1761313),(4,139104932995150),(5,1116994970491027487),(6,132506990543021),(7,19109822904841900322993826641530314778),(8,118211393142935),(10,2047628078051506941291794001784775734800301508877126688785),(15,8744319704667450179616),(16,614073270037829908083090120730),(17,136904701501641),(18,1117021915707818015),(19,14020966784797604536352),(20,120407127719969),(21,86871888511009),(22,14942407690241203429452),(23,129208120197234),(24,1085496717980836020),(25,16174932113),(26,1116994964317003803),(27,14698135585),(29,265742616732360733),(30,1080939785864765552),(31,2442101759366151978968425057591092927604711451),(32,71032324934638755090907250),(33,1823976541990764550),(36,208915598712892),(37,58830448975883),(40,10551947481160811274251),(41,837755302798901281),(42,1085496716705767610),(43,14228365457),(44,986406528108871734),(45,14429650968),(46,1139543212648317134),(47,14020939695025690091546),(48,136903493329049),(49,7890565455356656166736593024065546),(50,1035907085977788447),(51,14362787926),(52,1116994966061842463),(53,62126165319697),(54,138549069316129),(57,282267860447734166629275320337),(58,119861197521010),(60,8670938102372357783575),(62,23575307942155871548686342),(63,3209999211993493667871),(64,4868357730336064831845895062315120),(65,32038157726939636452900870),(67,5111677286176934997575028611407904),(68,17594266599438),(69,14698537099),(70,118211527426162),(71,8670956121173276352647),(72,103367400792108542871592982),(73,39880612835046621321395870992745816074),(74,1121528264047370440),(75,13577366650333038239821),(76,131948911796255),(77,792357796324554009355804409886),(78,623987673119892043589476409366),(80,34758794281953104350126102),(81,139104932913266),(82,1193230081073897613502191620003070664092303370),(83,12215099446),(85,1135020915282640920),(88,9150296715620778254352),(89,34458297014635613919461382),(94,299611715936464695078293176336),(96,8560329705974331482318),(97,1058456975187476648),(98,1139547611097423986),(99,8338914727845095194738),(100,96722920717973624549802014),(101,932347387983642648),(102,132504574214174),(105,1139539364089037007),(106,75264155653179249926963314),(107,2150183023828508639873210566041629),(108,34759827313132031034253338),(109,9187293788211378331798),(110,65892287042749350055206967),(111,9298140883638609731611),(112,1121498023584948377),(114,18777373877034661764033056755624828934),(115,86446092236734625036361754),(116,18777373827515850492025972285337903119),(118,9187564032779678744752),(127,129208120205519),(129,1769933346462318598),(131,837756402578964513),(134,623996742056138865518175526967),(135,70730646661362233630933022),(136,13892722831),(138,123615579906890551083130902),(139,71032915135853724371771415),(142,9187577553474702426318),(143,4026990624),(144,2121223767992764304133457803596774729419829073878620192774),(146,442401),(148,1058466322848489614),(149,76473745654669071705620632),(151,5050924178592620490187385294708848),(152,132501889859614),(154,86871620321313),(156,13651694059682874056754),(158,4746623645332425819207001845456928),(165,413),(167,4243016879569996300310),(168,8670956121173276205203),(170,14351814606019314769930),(171,7708246677015855167254775164534840),(172,14351832620417824284678),(173,542280003749715227038449917975),(174,581898015011997952938223976583),(175,86446239720617418101612566),(176,1085493960878817304),(177,14228791503),(179,76170370253894177145102426),(180,3579439764158967585178246059538173872339894287),(181,837755846246203408),(187,136905372598441),(189,792357796619945124310748626976),(190,8855274910680699306016),(192,10551785325735635435527),(193,1288046537603203086),(194,13892829217),(195,827030392371196752716760342545),(197,37783175091530654948974624),(198,11601353052495474909730381347532284220424931843977408671899665),(199,16979836961),(201,13423067166),(204,37783396483984737727635490),(207,32438411845661),(208,968323949811458074),(210,986390576868032528),(213,2194618929131117547133707317349356692469336431889643290630),(223,470970902724739800220033610110802264735750),(224,1612415116274950179),(225,16980517037),(226,15503909071),(228,14905419600110310195234),(230,517972787932028935),(231,93695994163116321102151711),(232,16926990841650492131721238),(233,120407127375905),(235,194621209362531),(241,1324114368224616454),(242,463918595677175822),(243,563013729055604768),(244,136122750940485778154724214206602305159174),(245,421969577030705656456758333513648002187274),(246,8855491060922825105507),(247,247611886318976968973818789919),(248,9150404802557564420126),(249,1121525515335147634),(250,86871888756769),(253,8043492071196191891480),(255,4036603680928788265304912242890043921801691168),(257,416),(258,1058472920723660914),(259,3758489632),(261,139104932995186),(262,1121512869139513513),(263,7707625170971742303089255634116642),(264,138549002207248),(267,109412398870107956041179215),(269,13355924648405873598509),(270,932347381339586576),(271,8855148803290304872478),(272,594280738806770214743078035488),(273,3189129079498501617188107814150684140422447110),(274,428),(275,30790016974870),(276,13892821145),(277,450647957179610338971116322833),(280,1860004240370647054),(281,981886983817388059),(283,1085454381278830623),(286,23575935203518019092471814),(287,562982392705581081),(289,517946946456313882),(295,96723215973965198516518944),(296,343),(298,9187564043225106022514),(299,2028387053007461865898507810070534),(300,9335174026810422042738),(301,174),(302,2292159897098957734867316498489366),(305,1711436585998639163),(309,14697111583),(317,277328793864097631546246447120),(318,1121528813869998255),(319,1441218405239021600),(323,11585037196439035723821),(324,986390583042785366),(325,63779392602162),(326,11585118278274758623263),(336,282280554095039643588122443794),(338,13355924648407215857675),(339,1414163272303001611),(340,13356005718149585920045),(341,517972787127312463),(342,131951999451169),(343,18136064266755552825303066),(344,856757880895007686586643243027),(346,4036603680928788265304912132200573380002644002),(350,9187564043223227007144),(356,15705358563),(357,4868357695575536308212293714706464),(358,10551947467966604615705),(359,927828394321231905),(360,115461137539186),(361,4026925088),(362,1558295504352665631),(367,93702598165047054264844328),(369,2312474499490454489182211777249312),(371,58829979664463),(372,1193225991038563485151610531389329626622017559),(373,6107578394),(375,460562359671187540424050270239),(378,247603725516224686323537100806),(379,14362001441),(385,1139543212648112304),(386,183),(393,16980516897),(396,17594266632214),(397,111829918476949987696984103),(399,3449203),(403,36574249064727902658232346),(409,517946396431958042),(410,63228026216474),(411,1121523862779265176),(412,126458267287752),(422,132501754617887),(430,139102113751193),(432,3189142691458380711835854386085780607027331094),(433,86442144147048117584379915),(434,1711502556964683836),(437,30829084315358019092299782),(438,916141522391061676920597569591),(441,777461105199692869254003482673),(443,13892788369),(444,3501638965414092419356260011880152476537847839),(445,175925887434784),(446,563012079787958289),(447,175925618933792),(448,1711436585461702715),(450,5801393134317497750423480742182943),(451,1085487367500546072),(454,522480784801194034),(457,1121528814138876111),(460,120410348306460),(465,74962256073004392680521758),(466,12027664488512367419398),(469,190221619118106),(472,76171477040524195503800350),(473,931042135182645058132087799841),(474,66527433523256),(475,8855491099960185692214),(476,113813010899089),(477,51509653890049997393332488773183012898),(478,136905372803229),(482,891425031574052344718489354278),(483,9187446934790850691186),(487,1085487363003785247),(488,16979796113),(492,96722109187342873920225336),(500,12175256455500821782538),(501,68727060914236),(504,16174915760),(510,4612203994514123972650),(511,68723436552224),(515,767579045237236939775961128998),(517,18438295717155610491609113),(521,596757829582484924594896044208),(523,83566574952471),(526,1657452763560927249),(528,9335174029561348718773),(531,1504246261309063238),(536,16174522513),(538,981871590655082529),(546,1053928081825472543),(547,9298280541413661278323),(551,187),(555,75264524660120517112094834),(561,14228791441),(562,132505379938449),(565,124258908258418),(571,1121514519010951282),(584,120410953375858),(594,16174522521),(595,963870379506655255),(597,1121528812528042168),(600,33801217365467661710479232388333880489371964375074),(604,432),(607,1540278906820018198),(613,5111707018196975146580953457221654),(619,32989308600346),(629,66528238829624),(633,1035946126091075698),(638,7505070978810781986970028349177906),(639,463919145969901590),(640,16980336840),(641,14698479773),(642,9187577554025263587538),(649,16980181149),(652,563012631691485213),(655,159),(662,194621209395299),(664,129208120270962),(665,15705333875),(666,15436898419),(667,4612095891077415190557),(669,37783174879837282938126358),(678,8389492795),(684,1116978477548183583),(704,32438814507037),(707,420),(721,4243215057748501389391),(741,563013732679901243),(753,37781108803955435071840278),(754,28723617905),(760,136901345615986),(761,1139547610090717298),(769,1441220604195176480),(772,68727060914235),(773,1693419988130267192),(780,1711436585663037500),(783,136905641074802),(784,921139219441970303187357696050),(786,124259512524914),(789,396364600662482975),(797,68723436568618),(799,16175030432),(800,16643981342),(803,1121528813870293106),(806,59487983428382150590640564383324520527),(809,136905573728361),(815,1058473471284658290),(818,1053921485226065969),(819,563012083009781840),(820,931043344219167655751412547668),(821,355801964828901393),(830,14315123789751604543522),(835,544997684231733304),(838,3514655),(839,3547451),(840,9187577556224219463794),(844,2028466291749516060052333485178886),(846,819742001720664094),(849,136905372541104),(855,1135044011470151795),(856,3547423),(857,14499591230488700059682),(858,544999334170386520),(859,14794739135668052885538),(861,3187015),(862,139104932528242),(867,30225285546889652440727562),(868,86445058993852977741291542),(871,1040451375120064627),(872,1396182408629731366),(875,3383607),(880,3547447),(881,1441220604195110944),(882,3383611),(883,32989308665882),(888,1135044009322422387),(892,86446239720617418101612558),(894,563012083009732650),(898,981902930159935603),(899,3285347),(907,10738704529),(908,8043708259925788049435),(909,10551893412126692392977),(910,1139547611030405333),(911,3514703),(912,139104932929767),(921,3514711),(924,1116992773749678110),(927,1139547610090455154),(928,3514715),(937,11437373169657520209951),(940,1080950781651591198),(942,138550948626493),(944,10551929453568162258970),(947,9187537018878160076914),(948,3416427),(951,15089999657227509891106),(953,960756330244797695200460029984),(956,1666466566462398514),(957,96768433111182),(960,3416435),(961,6368939089060312379133258705018920),(962,94906506713487256041439262),(968,13872496542763753201720),(972,1441184869798633497),(975,9335137998015014060238),(980,139104932405362),(981,120410952876146),(982,1558295503815794719),(985,9335174026812368273522),(987,1049465171444646094),(993,1441182120080048145),(994,9298240006267967594703),(1012,8486488680436113932402),(1017,16174547089),(1028,9298127397581155958898),(1040,981871589849776161),(1045,8043618185727237677083),(1060,1657386792527716369),(1068,139104932995248),(1074,1135044011469906035),(1076,8043744285425212391538),(1080,8634112156672665083962),(1082,8634112154473641828406),(1087,14698094737),(1092,1080950781652107297),(1093,1441184320109936669),(1110,1666451723256750181),(1126,7505070978810781734718419558088734),(1135,1116979579208007713),(1138,708174246064032567532456902743),(1139,1286289),(1146,32989040082969),(1156,208923651973180),(1165,1135009371148189728),(1171,517973337956999210),(1172,70730646787462470421659686),(1174,108203325485551235583762470),(1177,196819561537571),(1184,1504317179809054790),(1189,16174686377),(1191,12214255646),(1192,1135009372893020214),(1193,581900130853547722569569075361),(1194,8486484160886587252763),(1220,113812742217870),(1226,13208413748962376736809),(1230,1139543212648317130),(1244,3416379),(1245,2580767),(1247,1134987379708313724),(1249,16980254927),(1250,16980238496),(1254,2072776),(1266,108207347069405839422177310),(1267,3416445),(1282,139104932995256),(1291,8486484121853924925523),(1298,13208413754460270542886),(1301,8633787858466026315806),(1323,9298275992726473170974),(1325,1117021357562339383),(1326,13651153631026661179442),(1330,132505379938511),(1332,10551929453568162258958),(1334,1058466322848465038),(1335,1058472916629209118),(1338,1139543212648317098),(1342,11585073225236054728730),(1348,14698537120),(1361,3449191),(1364,950361788171845811),(1370,1794248),(1374,1121530463741853896),(1379,16174973137),(1413,1135039612953886928),(1414,13356005721448725102666),(1421,1638557),(1423,12765628834200219279389),(1430,1139539913509298381),(1438,931042135182645058132356423741),(1452,10551893412126692425745),(1453,819754099772031030),(1464,13208413754460270772294),(1466,136904701657257),(1473,136905574195431),(1481,8671005660219757420744),(1483,1121528264047263861),(1506,16980517024),(1526,16712106041),(1541,16711614581),(1564,1121523315976626377),(1576,1085496717980950733),(1577,14429634631),(1578,981871590654828571),(1582,127008761258150),(1589,136905574121529),(1590,11806479223655571611689),(1592,12618090908207934595091),(1595,1121528814004502732),(1596,1121523315976560841),(1609,127008761233513),(1617,86441553801713007995387935),(1626,136904701190297),(1629,1058466322848276625),(1634,13651113095330338922551),(1635,12212194965348715659298),(1650,136903225057464),(1656,111829918476942290041921591),(1658,11437499272096421175334),(1660,968390482010407062),(1661,128107534688406),(1668,13892845725),(1669,13892845713),(1672,1121528814205796553),(1673,111829881547431942942285874),(1676,12322888959833724805134),(1678,7600896314770914394139),(1686,810742502202261534),(1691,1139539913509036205),(1703,138553096478876),(1706,1085496717980590253),(1711,1121528814205984944),(1712,1558304301049831450),(1713,1139544862318485692),(1718,1058466322848104590),(1719,9298194954321929101383),(1720,1010267275345448851108805279782),(1726,4612208486017445126173),(1731,98967590600871),(1733,30225396254380090508771338),(1738,139104932765880),(1741,8486430102296889712670),(1742,71032878391039350506381512),(1743,1040418382992457758),(1744,11437499272096421175318),(1749,981870484633411611),(1753,14430126103),(1768,94911671576630870917136428),(1775,1035914785915191329),(1777,13959946393),(1782,13892821137),(1786,16174547101),(1788,71335294263840300300902575),(1798,41875732783973988844894913459260096719),(1802,711652309847171095),(1813,136905372786872),(1825,98967926169768),(1829,708177872841491411418101317646),(1830,6862891436128740794384),(1832,9150566947541339070491),(1837,9298140900131283918875),(1843,10537345169),(1855,109412029908202684592807978),(1860,2312442299146564760276648040136722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6418480b71d11 0x8415786e709ae 0x7f43d08049006a 0xd1c1ff814b023e) (w 0x14005830500d2 0x1bd40b48230800b 0x213c3ae880f06f6 0x1bc6b6400b917a)) (q (w 0x1d845348021825a 0x24407c81be806b 0x1ccc34685a30562 0xbda01cc2250e82) (w 0x23fa034c007066a 0x22ba03bc9150122 0x1dc4aa809104c6 0x8cc38c850f1cb6))) (q (q (w 0x1e8417b816f02e2 0x1c11287330296 0xbdc19a88fe80ef 0x399c6ef4085800e) (w 0x65c032881b013f 0xc00280a982de 0x1354268820e815b 0x240430786b50f22)) (q (w 0x20843fa88fb07a2 0x7040568039079e 0x1e843c9819b05ee 0xc7c4568aa30296) (w 0x1dc04280070b0e 0xe6001800502de 0x1dc01c833511a9 0xc002800705ee)))) (q (q (q (w 0x66c0ce821c8073 0xecc2d980bc80ef 0xd1c30786190d6a 0xf442b08e5b010b) (w 0xf3c41087f511f6 0x25547288077028e 0x1dd40cd819d05ee 0x22b40a587a10f26)) (q (w 0xc0b78587063e 0xe420f8005000e 0x156411488de80ef 0x21448040ad82de) (w 0x1fd447d83d10ac2 0x1a445783cf1042 0x107c03b80ad0152 0x1e8418f88ad0072))) (q (q (w 0x52c2c387750f26 0x674001800705ee 0xe6002816f0336 0x11cc1ee802d0cd1) (w 0x52c3c982eb0756 0x1e343a782250e82 0xb600382f70e0e 0x60c34c80191449)) (q (w 0x1a625b84d5096a 0x1de184861b02ad 0xc032c09f00c9 0x140b780390056) (w 0xac0ce80b0810b 0x27e002816f0072 0xe7c0f284e1097d 0x2a410e87188153))))) (q (q (q (q (w 0xbdc0b88173028e 0x2140b7819b033a 0x1400382250e66 0x3e40d58d188153) (w 0x358427f83e302ea 0x8943a0871f0382 0xbdc23d85871546 0x5bc1a640ad800e)) (q (w 0x1fb41e888bc815f 0xb429640b18f92 0x243411287411ac2 0x143c4718d6f16e2) (w 0x1c17b82ad0ac2 0x161c551816f0056 0x140578098805b 0xf8c03480ac8133))) (q (q (w 0x1dd400382f7012e 0x1584499868d0296 0xeac17585871546 0x39a034c2250e82) (w 0xac03482cf1cce 0xb4112868d02de 0x21404f80a9015e 0xc00280070072)) (q (w 0x2cf402440698132 0x1a404bc53f0a7a 0x1e4c3ba802d0132 0x2a4057814b0f42) (w 0x1401c8085013e 0x2ac3ef402d8006 0xac0cd819d0a1e 0xb4002803902de)))) (q (q (q (w 0x23941bb888880d3 0xa8204cc00705ee 0x1dc1ce84d50c56 0x31b4146819900be) (w 0xbac23d816b068e 0x52c3d087930dea 0x158449984b90d1e 0x67417b85871546)) (q (w 0x26404b80070336 0x2a4057802d00d2 0x5bc01c802b013e 0x1e843c98775010a) (w 0x14112868d0296 0xe4015819b03f6 0xa2016c00502de 0x9ac002403980ca))) (q (q (w 0x5dc12a4005805a 0xbf413b837e805b 0x19603d818080bf 0x17b42df857d078d) (w 0x1a614084650bd6 0xbe4306801f1abd 0x38ac5c1827d068e 0x86c258401f914e)) (q (w 0x247a03bc52903fe 0x246203dc9050316 0x216488812f0272 0x21ca03bc0770595) (w 0x6e40de88630dfa 0xbec11c8256812f 0x180c31d824305fa 0x241c49281ef068e)))))) (q (q (q (q (q (w 0x1940a586f510ce 0x26614c82250d1a 0x27e0fc81b706d5 0x2a624884f701a9) (w 0x368409f809f05c9 0x187c327409f8532 0x2b603786f88157 0x6e4023823b0105)) (q (w 0x5c121833301e2 0x11e0de80b2802f 0x29b41ca815d077d 0x314c49440838252) (w 0xe9c0088cf8815f 0x56c1444011872a 0x24445540b381c6 0x94405ac8b3115e))) (q (q (w 0x347438d8e4c816f 0x894346816f0632 0x1cfc55485f28177 0x33d418d860a817b) (w 0x202205fc2990c1e 0x3312067c7e909f6 0x20bc41d8a2b14ae 0x1f24221866681a3)) (q (w 0x146206ac8bd1156 0x20141a7883701ba 0x150c221842681cf 0x3543e483e1042e) (w 0x22f445788ab116a 0x353c0c940d5916e 0x2c2a078cdf50c7e 0x3ce22d8ab50afa)))) (q (q (q (w 0x96a07bc26904b5 0x355412d40f984ca 0x4161dc825a8203 0x96a084ccbb04b5) (w 0x34dc12d410b9bf2 0x23e047825a8227 0x96a049c09304b5 0x1a412d401f803e)) (q (w 0x46600382f680d3 0xd1408dc50f1009 0xb5c091c739023e 0xb5c002882f0762) (w 0x1a1c26a8198824f 0x4b641d8839104e 0xac23684a50269 0x1b8405f812f8a4a))) (q (q (w 0x52c25c87810f26 0x4b441f81910406 0x1ce441d818f108a 0x20bc093811905ae) (w 0x190205fc51f000a 0x1eda05fc0bf000a 0x4b6328864f0ef2 0xfdc09480f70b49)) (q (w 0x2cb438e83950e0a 0x77c11e40f78a6a 0x1ac3b08a690ea6 0x1ac441788b3116e) (w 0x4a60db84b90dc2 0x144469680e10419 0x6b408880db0ef6 0x20140718e150eb2))))) (q (q (q (q (w 0xa644458da10ea6 0x9bc20381d90252 0x1b840a586f5040e 0xb8a06dc41f0972) (w 0x213c45888b70252 0x14fc29c85f881c3 0x36e28f80da8253 0x13e441780fb02bd)) (q (w 0xbfc3f6835d035e 0x12e4358811301b6 0x19c29a8b2d138a 0x4e616b80bf01ee) (w 0x205c6f18ca30f09 0x143c27c89c30fc2 0xbfc1b982d3068a 0x1ac414c812901b6))) (q (q (w 0x161c18f84b90d1e 0x3dc59680670272 0x44c05f858b05ae 0x13e40af40db8a6a) (w 0x2c43e480eb11ce 0x110c0c340eb8caa 0x22dc455882f01d6 0x2af467d864a81d7)) (q (w 0x1324238828b0c1a 0x4b417c8da101c6 0x1ac428f80eb0532 0x89438f84b90dc2) (w 0x36c05f8587063e 0x3ec27c80b681d7 0x4e628f882e81ef 0x3ac03380db01ee)))) (q (q (q (w 0xf4470a40db85ae 0x1b8403f8da1043e 0x6dc12b407f8972 0x29a40e787610032) (w 0xd0c1a2811b01ef 0x1fc17d837305a6 0x12e434786e10d62 0x161c18f82990252)) (q (w 0x36c28f807f05fa 0x162c16b80eb00ce 0x36e28f818e80ff 0xb34058407f80fe) (w 0x1ac4417880f00d6 0x96406140eb8972 0xeac23883db05a2 0xf640758c5505d6))) (q (q (w 0x52c11286f50e82 0xbe428784f902fa 0x147c0c786bd0f52 0x1fe05f865500fe) (w 0x1aa061c705088d 0x8a43e487ed05fe 0x3ec36480eb9bda 0x1f1445780c300ce)) (q (w 0x1794346853505ae 0x1fc45e80bf116e 0x149437884468187 0x9e40d987c8827f) (w 0x1d7447a82d30fda 0x22ac09f814185de 0x1fc45b882f0186 0x5c18c40c3817e))))))) (q (q (q (q (q (q (w 0x62c4228e4b1cb6 0x161c358831f0252 0x1f1400bc2990972 0x30c29a807f0b16) (w 0x209413c8210828b 0x2494471803b03de 0x4a40c5884510e6 0xa640a28587063e)) (q (w 0x147c03f858b0186 0x1d7447a805a8187 0x4fe09f81a70352 0x6740a2c7170f91) (w 0x41e0c8882f020e 0x4644228e5b01b1 0x5260c88d0881b3 0x41c06c834701ba))) (q (q (w 0x18341e98c6a829b 0x51c1c681930136 0x1bd438b852502ce 0xd1c12180dd0296) (w 0xa6401b815381b2 0x2fc03f82ad020e 0x147c06181190322 0x55e0d38d088187)) (q (w 0x26fa01ac03500cd 0xd40458151011e 0xb5c422803b104a 0x22201ac4b90d62) (w 0x1f7a010c2af0042 0x3a403380e30082 0x396c1c2806f0632 0x21cc48689251c96)))) (q (q (q (w 0x30c16b807f108a 0x152a020c4b90d62 0x1f42ea88d90036 0x2a8c1be854d04ba) (w 0x1e8402483ff0b0e 0x180c15781430112 0x6e1a3814b0dea 0x19408a80471ae1)) (q (w 0x50c00d891111ba 0x161c55186b1055e 0xa5c16d82d90376 0x12e434782fb0f06) (w 0x1bd430183ff03fa 0xd1c0a587a10092 0xbfc065875c8037 0x1f2413c806b05a6))) (q (q (w 0x11e45b807f0212 0x50400080cf00cd 0x137c02388ab0166 0x213c06182d700fe) (w 0x1e2023c8b71166 0x105c0338229015a 0x57a037c2d701f6 0x1ac4061806f01d6)) (q (w 0x19a037c8b70972 0x1e616b80fb00ea 0x1e40af871b0289 0x11c03788ab0282) (w 0x30c03f88b7105e 0x1e0a023c4b90d62 0x7f417d802105b6 0xd1c1ff86030092))))) (q (q (q (q (w 0x1bd403f858b006a 0x12e4347814b0f42 0x9744714021808e 0x6c439890d124a) (w 0x162c16b80210166 0x30c03f80bf0c7a 0x21fc3f14021808e 0x21141a3823f0192)) (q (w 0x52c37a807f0042 0x8a43fa4021808e 0x180c15781471b56 0x1bd40208347047e) (w 0x19407240358296 0x24344928e4b11c6 0x162c01a801b10e6 0x1ac4061807f0c7a))) (q (q (w 0x8402380bf0972 0x32473387e28037 0x21140738347047e 0x1bd402380210036) (w 0x19a00dc07f0296 0xb5c07180fb0f56 0x6e28f801a8043 0x1f2201ac1490055)) (q (w 0x64440781a31a16 0x353c04a8b928083 0x1fc01a81571512 0x6c00381910186) (w 0x1f4c1b04035817e 0x3ec0a382d50f5a 0x339417c809b00d6 0x13ec58d88210782)))) (q (q (q (w 0x1c5c29282cf0382 0x6440158107055a 0x1ac40a586f50232 0x2a8c11287410972) (w 0x1fc01a851f0b0e 0x6e05f801b0186 0x17aa008c4770021 0x16fc22883ef0216)) (q (w 0x362e0800c806b 0x11e65189bb0519 0x367407c839101d9 0x147c02a84570106) (w 0x2ac63b865080ab 0x2ad44a986a280df 0x1e622d852502ee 0x1bb407d868d02bd))) (q (q (w 0x31546a78a7d019a 0x8cc00588ae80fb 0x7446d980668017 0xbe4005829900fa) (w 0x8cc25784a90c9e 0x33458d83950eba 0x17442c582d710ca 0xd429281910012)) (q (w 0x14d403c845b083e 0x2e28f80bf0036 0x1f60da83bd066d 0x1f42f8800d10d1) (w 0x147c008803300aa 0xd40bb85250016 0x6c22d80bf05ae 0xcfc3188d628017)))))) (q (q (q (q (q (w 0xc0c196894b1c86 0x4653a85010432 0x14041ed89411a21 0x21a02ac5bd133a) (w 0xa642c3831f0252 0xbfc077853a80fb 0x1bc1c7850280ff 0x180c01d82f91026)) (q (w 0x1bd400588e31066 0x2fc00d80c50296 0x245c07d80008107 0x161c55181c1108a) (w 0xbfc2058798810f 0x52c37a88451006 0x46008879e811f 0x17404ac8650671))) (q (q (w 0x1543cf405d8a6a 0x21fc47a87ec80ab 0x1c6c11187c906b2 0x1ac407d806518e2) (w 0x213c11287330972 0x1d7447a409b89be 0x6a40d387ed0157 0x22f431f809b105e)) (q (w 0x2d407d8138815b 0x19c1cf8055015a 0xb5c45988ab00ba 0x1c7c29a800b0036) (w 0x15605f82250e66 0x12e434786e106f1 0x161c18f82990252 0x69c055880280bb)))) (q (q (q (w 0x37c12140ab8352 0x2ac31f8df50eba 0x254033805d108a 0x440c5807d10e6) (w 0xc7c02a82990252 0x162c25c85870d1e 0x6c29a800b017e 0x3ec2f1401185ae)) (q (w 0x13ec05980ba80ab 0x176279806900ea 0xfc11984310f91 0x19c07d87610e36) (w 0xb5c28f882f00ba 0x22ac45988b1109e 0x22f400584b90d62 0x2fc00d80110416))) (q (q (w 0x1740138844807f 0x1e8437a851f0416 0x12ac235405d8296 0x40b0406998a2) (w 0x161c55181c10076 0x1d46cd89e480eb 0xb6416d80690a4e 0xbe417d8783051e)) (q (w 0xffc301804903fa 0x20c043823f068e 0x1bd4105858b09be 0x12e4347814b0f42) (w 0x17403385871546 0x4428f82d7007e 0x1a605f801b0016 0x235203ec3851089))))) (q (q (q (q (w 0x12e43588ca300ea 0x39c25287e28107 0xbec3c182db0106 0xffc301804903fa) (w 0x1a403e823f068e 0x1ac4347805d00ce 0x52c25c86f50f42 0x82c16b800b0b16)) (q (w 0x4400d851f007e 0x147c0834011817e 0x372024c011007f 0x1e7c024875d0a3e) (w 0x64400585350c7e 0x6446fa801b0022 0xaa005c01b0022 0x6440058df50a3e))) (q (q (w 0x2112005c01b0022 0x7c40c583450236 0x162c16b882f1072 0x4628f800b004a) (w 0xd040fb81b70775 0x47c1038cf50686 0xc7c09484b90dc2 0xa9a00dc2990b0e)) (q (w 0x1b0408186b30686 0x15b4309840703c6 0x26e437080fd01ea 0x12e411383b509d6) (w 0x2112015c2990406 0x1e0425b8a5d031e 0x46410182270056 0x20e441382d70d3a)))) (q (q (q (w 0x210c41f882f0532 0x4400580250a82 0x295c0f340118a3e 0x3742015c50f108a) (w 0x1b1436682df038e 0x1b94368801d0086 0x1bd409d81370dae 0xd1444580a1064e)) (q (w 0x15042c5802b100a 0x7614c88271086 0xae0c887f30269 0x20bc00e81910261) (w 0x9416b88430d3a 0x4628f80110016 0x2c012851f14dd 0x12a428240118022))) (q (q (w 0x7636783950c5e 0x962c3831f06d9 0x1266c38c5d1399 0x12431887210c95) (w 0x92024c11316ea 0x27342bc864b0c1a 0x124293801d00ce 0x13e416b800b0022)) (q (w 0x11e4265401d8a16 0x96422890101f6 0x38ac65a83170579 0x18346be880e8093) (w 0xbfc3f6864f0452 0x27202ec01105f2 0x8c07d805d1636 0x22bc23c801d117a)))))))) (q (q (q (q (q (q (q (w 0x440e2806701fe 0x8e09c82d70016 0x6341ed81050fbd 0x24944808845004a) (w 0x18f42c58873121a 0x3fc0e28067003a 0x8c16b800b0022 0x1fd41148816804b)) (q (w 0x2012023c04700aa 0x1f8c23c82290a6e 0x9403f8047106e 0x2c07f81c500ce) (w 0x147c011829905ae 0x41c0ab80408047 0x8c28f814c804b 0xe4c00580ff003a))) (q (q (w 0x692011c0110016 0x1d7416988f504f2 0xdca020c8b709f6 0xb4c347831f0252) (w 0xa6425c85870036 0x162c02084fb0eba 0x10600e800b0a82 0x1dca00ac0150cd5)) (q (w 0x1c5c3ae815f02aa 0x1c7c02880150f92 0x1bd434b87a10d62 0x52c25c82250282) (w 0x22f445788ab105e 0x150442788b1116e 0x5c011801d0016 0x147c020801d0b16)))) (q (q (q (w 0x4400e800b0d5e 0xab40c88152802b 0x4408380370532 0x147c00e80150232) (w 0x2c008801d0d5e 0x6bc08b80ba802b 0x147c292887f1b3e 0xe542bc80c1066e)) (q (w 0x1f145ba876707e6 0x162c01782050152 0x2c00885310f66 0x74a00bc01505ae) (w 0x5400b802f0a3e 0xf3401640178016 0x197c018861f072a 0x5c2b981f30d22))) (q (q (w 0x2c00880150a62 0xaa4310400b85ae 0xbec3c581e90a52 0x1d4c0ac8143013e) (w 0x1ac407d8a690ec2 0x80c3b484b90dc2 0x161c18f82990252 0x14a45cb85f88023)) (q (w 0x562c3831f0532 0x6dc0f58143029d 0x12e437080fb039e 0x20fa00bc2990232) (w 0x1da415480170c12 0x17f423e85f90406 0xa642c3831f0a52 0x88448a40178232))))) (q (q (q (q (w 0x9cc1a082f4803b 0x47c0db81df0172 0x1b8467a8da1040e 0xc7c14c81290972) (w 0x52c37a805f0b0e 0x219c03b89108047 0x4a410187691546 0xbe2c3831f0532)) (q (w 0x19c07182dd015d 0x1ac416b87610632 0x362a018c00b0972 0x9cc363403786a6) (w 0xdc08f82d305f6 0x22f41fe8b0d009e 0x22d445b805f09f2 0x1bd445888b310e2))) (q (q (w 0x2c10187690296 0x199473384168083 0xec0f7825d103a 0x2442023c83d11b6) (w 0x8a440d404f83da 0x20ec17f803b0ff2 0x3dc03340518036 0xaa430b87e300b6)) (q (w 0x1ac416b808f047e 0x80c3b484b90dc2 0x161c18f85f90252 0x2fb412740558532) (w 0x8a443f875d023e 0x16e0a586f505ae 0x15202ec00514ad 0x52c37a805f00b6)))) (q (q (q (w 0xc7c29485f90c1a 0x90a02dc2990b0e 0x185c0fe801304ae 0xf41a386030552) (w 0x219c492883f0596 0x14429485f900b6 0x80c3b4814b0dea 0x161c18f82990252)) (q (w 0x2c27c807b0116 0x129a009c51f0082 0x7417c825d025a 0x14a400d883b11b2) (w 0x4a416b81bd009e 0xf62c3831f0532 0x1ac453481cd0021 0xd1c064405b8972))) (q (q (w 0x640084069908a 0x19c0348a69039e 0x17c02a887f023a 0x52c37a82d7012e) (w 0x11c425c86e10d62 0xf42fc860d0bfa 0xa642c3831f00f6 0x26446e40118c7a)) (q (w 0x17e402e8011107e 0x161c18f807b007a 0x13e402082990016 0x2af2008c51f0026) (w 0x344c30680670e0a 0x3ac11940138bf2 0xb5c00280130062 0x21c44598587063e)))))) (q (q (q (q (q (w 0x22bc45b800b116a 0x3582018c0110272 0x11fc05280418096 0x1d042fe85f90942) (w 0x16b42c3831f044a 0x1da41f0858f0b56 0x104363404b8406 0x163c2d6804b0526)) (q (w 0xc44558e7f07c2 0x80c3b482250e82 0x22d443888b31162 0x22dc02f8011115e) (w 0xc6005814b0dea 0x20f401d850f1039 0x106018851f0016 0x1441b850f0f09))) (q (q (w 0x19c38280148097 0x1bd416b805f00b6 0x20dc017863d0296 0x12c31e801310b6) (w 0x147c02880410a52 0x12e434782d70caa 0x440058587063e 0x205a00ac0310532)) (q (w 0x23ec0b3803b1bda 0x17e402e8013106e 0x161c18f80510a52 0xb5c008829900f6) (w 0x147c018800b002a 0x218c02389188027 0xb5c0028122802b 0x3ec0e0825c8083)))) (q (q (q (w 0xb5c03384fd119a 0xc7c14c81291546 0x47401780478b0e 0x11c430680410c7a) (w 0x5401e85fd0bf2 0x161c18f82990252 0x4401880130caa 0x143c09e40158016)) (q (w 0x4f2025c00b14b6 0x2c096850f05f2 0x4841e089cc80a3 0x3bc07a80fd0946) (w 0x24423c8cf10b46 0x18f40288067073e 0x236c48788f90096 0x1ccc38f82d710c6))) (q (q (w 0xa6409482250e82 0x12e0058587063e 0x77c1e182a50749 0x24b45b886870046) (w 0x1aec3c686210602 0x1da4551867d0d6e 0x1bd402f81290406 0xc7c29485fd0296)) (q (w 0xd0c1a082990b0e 0x216c73f885280a3 0x9fc32040558372 0x13f202dc14b0dea) (w 0x1442598d130c9a 0xb5c00e805500b6 0x1da42c3831f1546 0x7614c800b0406))))) (q (q (q (q (w 0x8c2a382f90ca5 0x19c27e82a5073e 0x17e4238860d023a 0x2a8c16b85290bfa) (w 0x80c3b48587063e 0x285c17340238532 0x23dc17c812d00ce 0x74011801b11b2)) (q (w 0x161c18f82d70096 0xc400986550532 0x540b7800b0022 0xa940498da0802b) (w 0x86c4ca830104fe 0xb2c46e802f009e 0x195400a89111232 0x12e4370814b0dea))) (q (q (w 0x80c3b485871546 0x5600980310016 0x11c4306811d00b9 0xf402385fd0bf2) (w 0x1ec14c8587063e 0x2c00a80110026 0x212009c51f0062 0x4c040817b027e)) (q (w 0x440188299002a 0xc7c0a586f505ae 0x24a2008c00b0b0e 0x22ac1cf8d1305ba) (w 0x22cc45a88af016e 0x36c00840138016 0x21fc38b8052802b 0x4c45588490f92)))) (q (q (q (w 0x22dc45e85a9004a 0xc7c0a58775116a 0x4640c8800b0b0e 0x34200ec0150022) (w 0x147c0c24023800a 0x67438b87d6804b 0xbe0c8883d088a 0x67401480170421)) (q (w 0xa41c088448053 0xa6156814b0f42 0xbc01480391075 0x4400a801d0a3e) (w 0x5c47b40298016 0x46406c802f0556 0x54012829909fa 0x1c00e8587063e))) (q (q (w 0x147c00580110052 0x50c00c809e800f 0x3ec53487610023 0xc09c4015839e) (w 0x30e44e64017800e 0x1c00580198a66 0x31e44e6401d802e 0x9cc17a40298a66)) (q (w 0x1d4c103829b0526 0x19438d80b105fe 0x1d8402280291156 0x195400380fb14d2) (w 0x213c25c86e10d62 0x1bd445b805f1162 0xb5c033800b0296 0x5e00b801d0272))))))) (q (q (q (q (q (q (w 0xb5c001851f0e71 0x34a001c5410036 0x10743df401d82c6 0x1f8c41983d10ca2) (w 0x640338015107e 0x52c3ba82d7003a 0x2c25c86e10d62 0xbe40018d9505fe)) (q (w 0x1c2a080170036 0x5e28f818f0a3e 0x118c284875d07d5 0x50442485250f92) (w 0x52c3ba81c51156 0x2c45a88bd0b52 0x193c3ae83648033 0xbe417f87ed0452))) (q (q (w 0x37b43e4401d917a 0x1e8400e806b1236 0x22d445e85a90296 0xa600588b7000a) (w 0x108c1cb8c930ccd 0xc404d82328063 0x50442487c90e2e 0x29a43b080291156)) (q (w 0x20bc2d4801900ce 0xb5c45a88b7117a 0x1dd400b80070a66 0x2c25c86b10296) (w 0xc660586188053 0xb9404480110631 0x4625c86e10532 0x4442285cb107d)))) (q (q (q (w 0xa2c23884c901c6 0xbe414c864f0c1a 0x21fc06e40118036 0x1a43f183471cce) (w 0x440338015108a 0x6c03d800305fe 0x1c2a082d70052 0x1ac40a586f5002e)) (q (w 0x147c00584b90dc2 0xab41c0806c8007 0x5c0838007805e 0x2c0a587a10006) (w 0x1409c40038a3e 0x2f416384208023 0xc00582d70e7e 0x5405182c8802b))) (q (q (w 0x2c0018011002b 0x35400e806a802f 0xb5c47380c70f92 0x22dc112871f0b52) (w 0x52c3d088bd116a 0xb2400182030ed2 0x382014c8b30016 0x1e842d4841f003a)) (q (w 0x1d74417802900ce 0x22f40a5801107d6 0xc00588b5116e 0x200ec2d7002e) (w 0x164c00e88ab07c2 0x29a43b080450d8e 0x22cc014806701f6 0x1da4112868d0b52))))) (q (q (q (q (w 0x52c37a805f0406 0xd5c3ae835305ae 0x22c4427801107d6 0x2c45a8003116e) (w 0x64178017117a 0x16443b0804d006d 0x640eb8067161a 0x16a441780010a82)) (q (w 0x80c3b482250d1a 0xfac3b7875105ae 0x213c45888b50006 0x2c0a586f500be) (w 0x600b88bd116e 0x22ac38b88490f91 0x1d740008157034e 0x16a40a5877507d6))) (q (q (w 0x22d445b8017117a 0x2112000c03f0016 0x1bd408686030a3e 0x201200bc2d70296) (w 0xe8c0f88057068a 0x428380050a3e 0xc005801505ae 0x540028016802b)) (q (w 0x19a00bc00b0002 0x23427d802700fa 0x6611481af0a4a 0x209440e8609103d) (w 0xc16b803b0032 0x1e8437a80170002 0x5425c86b10296 0x182441e40038016)))) (q (q (q (w 0x1ff200bc845107e 0x23c11f87fb0c12 0x400a80170006 0x36c001c51f0016) (w 0x80c4f38006802b 0x2c00a80030002 0x10400840018a3e 0xe28f80010626)) (q (w 0x1cfc05e82c50d79 0xad414384b0800f 0x2a8c25c868f0a52 0xa6409482030ed2) (w 0x4617e8587063e 0xc103826f10b1 0xd5440740158002 0x1fb413884a505a6))) (q (q (w 0x5417f84b10162 0x213c45888711166 0x195400085d10016 0x161c18f8aa30c7a) (w 0x1a8c28940158006 0x222c0ff826f103a 0x1744005801b040e 0x1bd431e86550002)) (q (w 0x4a410187690296 0x6dc2c3831f0532 0xc25c86e119ea 0x28140004015802a) (w 0x82c001801505f2 0x4aa00ac0030002 0xb5c00a85730092 0xe00180010386)))))) (q (q (q (q (q (w 0xc0c88bc50001 0x1ac403883628007 0xa6c11340158972 0xf140ef804302aa) (w 0x1dbc0e4867d0eca 0x1bd41bd835306ae 0x5e2c38aa30296 0xc7c00ccc0b0bf1)) (q (w 0x4448b401d8b0e 0x21cc0ff401190e6 0x52c37a86030036 0xa6409482030ed2) (w 0x5a00dc587063e 0x6c43e487c3002a 0x17441bd875d1bea 0x213c0a586f50002))) (q (q (w 0x22f400588b51162 0x5e002863d0006 0x22bc20982330341 0xb4c13786a301e6) (w 0xbfc3f684a50eba 0xc43888b3002e 0x441780050016 0x2ec16d801c804f)) (q (w 0x22ac58f88af10fe 0x1fb4252880f004e 0x1400b82f905fe 0x8943a08001105e) (w 0x22cc0058871116a 0xc01140178a3e 0x302c087401d8016 0x8e433e827b00c6)))) (q (q (q (w 0x18ec1ff82a70372 0xbec17e8011068e 0x7431e801b05f2 0x12e434786b10ba2) (w 0xa64094807b0002 0xc2c3831f002e 0x4a008c51f0016 0x4640c880010c7e)) (q (w 0x161c18f8011004a 0x1c5c31f84348027 0x1b40788237051a 0xc25c868f0002) (w 0x4c14c80110322 0x1cc3e440118a3e 0x37d425281b1082e 0x44000837b0eba))) (q (q (w 0x4e001814b0dea 0x1294327875d1211 0x4c17c82ff0fda 0x22f40a587a1000a) (w 0x4e09c80010006 0xc16b80050761 0x17ac2d38030802f 0x209200dc06f08a2)) (q (w 0x19a00ec08f094a 0x84063839900ea 0x44164800105ae 0xabc0a3823f0076) (w 0x52c37a8603068e 0x205a005c0130016 0x51c00d800b070e 0x180c157826f05f2))))) (q (q (q (q (w 0x741a3823f07fe 0x1bd400880010076 0x5c001814b0f42 0xfc4037400b8026) (w 0xffc301826f05f2 0x4400b800b108a 0x4c001814b0dea 0x3832005c51f0002)) (q (w 0x44097401394ca 0x147c000800b0322 0x4628f81268017 0x1fcc01584a503e9) (w 0x147c00881910002 0x400186ae8023 0xb2001c0110016 0x440018647158e))) (q (q (w 0x20b2000c0010016 0x229a001c001060a 0x4092400b876e 0x9dc15b80d68023) (w 0xb4c373811f0472 0x5e0998345033e 0x228444d88910b16 0x253c00080a7101a)) (q (w 0x494182801b8002 0x17542a3401d8002 0x26241ed83970b1e 0x9e43e381050222) (w 0x80c2c08aa30ed2 0x203444e85290b0e 0x1c0054021814e 0x227c01082c9000a)))) (q (q (q (w 0x400e88911142 0x441828001129e 0xb4c13b800e803b 0x444d884b1122) (w 0x3c051800a801f 0x7441680050266 0x29c40683451142 0x400d889f1122)) (q (w 0x409283050a3e 0x2d6c03085148017 0x107c004810100f2 0x116c29281b502ee) (w 0x20b40028033006a 0x3e00080a70016 0x14d42f8800d16b5 0x5dc29281b5001e))) (q (q (w 0x14019845b014e 0x147c000800b105a 0x3e004801e801b 0x4448800b083e) (w 0x144a7400d801a 0x36000800d0037 0x16bc1f48295198d 0xaa44938595065a)) (q (w 0x741948018803b 0x8ac17c81fd028e 0xc7c3b486e3068e 0x1bd445389510d1e) (w 0x12e42c38203002a 0x224443a814b0012 0x227444f889b1096 0x4a004c0050002))))))))) (q (q (q (w 0x8ac415862500b2 0x1f1c0048007114e 0x2c20f80050066 0x4164889f1122) (w 0x16000894f001a 0x2c20f800f0035 0xc1400280011122 0xba2002c001024a)) (q (w 0xc64373811f04ee 0x5c09983450b02 0x2284053882d101a 0x4448884b1136) (w 0x1e008851f060a 0x7f415b8b5904f5 0xb4c37386b10472 0xd1425c819f023e))) (q (w 0x226c44a880d0266 0x1400088911096 0x405380070ba2 0x147c0088003060a) (w 0x89e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3938,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z985 18),(R Z1900 u97 97),Z2947⟩,⟨⟨Z330,(R Z4024 u23 23),Z330,Z330⟩,Z1218,Z2086,Z3325⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,(R u32 Z1401 32),(R u110 Z2363 110),Z3620⟩,⟨(R Z749 u31 31),(R u32 Z1632 32),Z2692,Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1046 u23 23),Z1959,Z2991⟩,⟨⟨Z384,Z4046,Z384,Z384⟩,Z1259,(R u34 Z2125 34),Z3452⟩,⟨⟨Z597,Z4162,Z597,Z597⟩,Z1447,(R u63 Z2402 63),Z3690⟩,⟨(R u32 Z789 32),Z1764,(R (R Z2750 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z194,Z3978,Z194,Z194⟩,(R u18 Z1087 18),Z2017,(R Z3092 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3500⟩,⟨Z631,(R u32 Z1501 32),Z2594,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,Z2783,Z3898⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4006,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1158,(R u112 Z2051 112),(R u110 Z3220 110)⟩,⟨⟨(R Z510 u66 66),Z4112,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2294,Z3579⟩,⟨Z667,(R Z1550 u96 96),Z2652,Z3795⟩,⟨(R Z938 u23 23),Z1866,Z2897,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3942,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u34 Z1911 34),(R Z2962 u123 123)⟩,⟨⟨Z341,(R Z4030 u23 23),Z341,Z341⟩,(R Z1230 u96 96),Z2093,Z3333⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,(R u32 Z1407 32),(R u112 (R u110 Z2368 110) 112),Z3639⟩,⟨Z755,(R u34 (R u1 Z1669 1) 34),(R Z2699 u114 114),Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1059,(R Z1982 u55 55),Z2997⟩,⟨⟨Z401,Z4051,Z401,Z401⟩,Z1271,(R u110 (R u98 Z2148 98) 110),Z3462⟩,⟨⟨(R Z615 u108 108),Z4166,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1464,Z2499,Z3706⟩,⟨(R u112 Z810 112),Z1778,Z2755,Z3877⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3982 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R Z2032 u48 48),Z3112⟩,⟨⟨(R u65 Z447 65),Z4093,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1322 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3517⟩,⟨Z637,Z1506,(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2794,Z3902⟩⟩,⟨⟨⟨Z288,Z4010,Z288,Z288⟩,(R u95 Z1169 95),(R u112 Z2055 112),(R u63 Z3265 63)⟩,⟨⟨Z517,Z4118,Z517,Z517⟩,Z1369,(R (R Z2301 u46 46) u61 61),Z3593⟩,⟨(R Z695 u46 46),(R u127 (R u95 Z1597 95) 127),Z2656,Z3803⟩,⟨Z953,Z1874,(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3947,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1010 82),(R u110 (R u98 Z1936 98) 110),Z2968⟩,⟨⟨Z346,Z4034,Z346,Z346⟩,Z1236,Z2102,Z3341⟩,⟨⟨Z556,Z4154,Z556,Z556⟩,Z1424,(R u110 Z2374 110),Z3665⟩,⟨Z777,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3967,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,Z1988,Z3004⟩,⟨⟨Z405,Z4057,Z405,Z405⟩,Z1282,(R u110 (R u98 Z2161 98) 110),Z3467⟩,⟨Z620,(R (R Z1471 u31 31) u61 61),Z2525,Z3721⟩,⟨(R u112 Z818 112),Z1782,Z2762,Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3986,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),Z2040,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z455,Z4101,Z455,Z455⟩,(R u82 Z1329 82),Z2226,Z3553⟩,⟨Z651,(R u32 Z1512 32),Z2624,Z3774⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2859,Z3908⟩⟩,⟨⟨⟨Z302,Z4014,Z302,Z302⟩,(R u32 Z1196 32),Z2064,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z524,Z4122,Z524,Z524⟩,(R u95 Z1378 95),(R u110 Z2311 110),Z3602⟩,⟨Z725,(R u32 Z1617 32),Z2673,Z3817⟩,⟨Z966,Z1882,Z2912,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3953,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u98 Z1943 98),Z2977⟩,⟨⟨Z353,Z4040,Z353,Z353⟩,Z1248,(R Z2112 u97 97),Z3415⟩,⟨⟨Z564,Z4158,Z564,Z564⟩,Z1440,(R u63 Z2396 63),Z3682⟩,⟨Z782,Z1751,Z2736,Z3861⟩⟩,⟨⟨⟨Z185,Z3973,Z185,Z185⟩,(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R Z3016 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4062,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1293 18),Z2185,Z3493⟩,⟨Z625,(R u95 Z1485 95),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,Z2778,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3996,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),Z2044,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,Z1343,Z2239,Z3574⟩,⟨Z663,(R u32 Z1516 32),(R Z2643 u119 119),Z3789⟩,⟨Z917,(R Z1850 u108 108),(R Z2880 u55 55),Z3914⟩⟩,⟨⟨⟨Z315,(R Z4018 u23 23),Z315,Z315⟩,(R u32 Z1202 32),Z2076,Z3319⟩,⟨⟨Z530,Z4128,Z530,Z530⟩,Z1394,(R u112 (R u110 Z2358 110) 112),Z3616⟩,⟨Z735,(R u32 (R Z1628 u31 31) 32),Z2681,Z3829⟩,⟨(R u18 Z972 18),Z1893,(R (R Z2934 u59 59) u61 61),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z995,(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z333,(R Z4026 u23 23),Z333,Z333⟩,Z1224,Z2088,Z3327⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,Z1403,(R u110 Z2364 110),Z3632⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1663 1) 34),Z2693,Z3837⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1052,Z1965,Z2992⟩,⟨⟨Z387,Z4047,Z387,Z387⟩,Z1260,(R u34 Z2131 34),Z3456⟩,⟨⟨Z608,Z4163,Z608,Z608⟩,Z1452,(R u112 (R u110 Z2476 110) 112),Z3691⟩,⟨(R u32 Z791 32),Z1765,(R Z2751 u125 125),Z3874⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3979,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1088 18),Z2021,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1306 18),Z2211,Z3501⟩,⟨Z632,(R u32 Z1502 32),Z2597,Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2787,Z3899⟩⟩,⟨⟨⟨Z275,Z4007,Z275,Z275⟩,(R u95 Z1160 95),(R u112 Z2052 112),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2297 u46 46) u61 61),Z3582⟩,⟨Z668,(R u127 (R u95 Z1592 95) 127),Z2653,Z3799⟩,⟨(R Z940 u23 23),Z1867,Z2898,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3943 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z342,(R Z4031 u23 23),Z342,Z342⟩,(R Z1232 u96 96),Z2094,Z3335⟩,⟨⟨Z548,Z4149,Z548,Z548⟩,(R u32 Z1412 32),(R u112 (R u110 Z2369 110) 112),Z3641⟩,⟨(R u95 Z756 95),(R u34 Z1719 34),Z2700,Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3963 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,(R Z1983 u55 55),Z2998⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,Z1274,(R u98 Z2151 98),Z3463⟩,⟨⟨(R Z616 u108 108),Z4167,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1468 u31 31),Z2511,Z3716⟩,⟨(R u112 Z812 112),Z1779,Z2756,Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R Z2033 u48 48),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4095,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),(R (R Z2220 u108 108) u123 123),Z3521⟩,⟨Z638,Z1507,(R (R Z2619 u55 55) u59 59),Z3769⟩,⟨(R u82 Z901 82),(R u34 Z1815 34),(R Z2802 u114 114),Z3904⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u95 Z1172 95),Z2056,(R u63 Z3266 63)⟩,⟨⟨Z518,Z4119,Z518,Z518⟩,Z1370,(R Z2302 u61 61),Z3594⟩,⟨(R u110 Z701 110),(R u127 (R u95 Z1598 95) 127),Z2664,Z3806⟩,⟨Z961,Z1877,(R (R Z2909 u119 119) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z2969⟩,⟨⟨Z347,Z4036,Z347,Z347⟩,Z1239,Z2103,Z3375⟩,⟨⟨Z557,Z4155,Z557,Z557⟩,Z1429,(R u110 Z2375 110),Z3668⟩,⟨Z778,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3969,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1072,(R (R Z2005 u111 111) u119 119),Z3007⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,Z1287,Z2170,Z3488⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3722⟩,⟨(R u112 Z821 112),Z1789,Z2767,Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3993,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1114 82),Z2041,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R u82 Z1334 82),Z2227,Z3559⟩,⟨Z653,(R u32 Z1513 32),Z2630,Z3784⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2871,Z3910⟩⟩,⟨⟨⟨Z305,Z4015,Z305,Z305⟩,(R u32 Z1197 32),Z2065,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,(R u95 Z1379 95),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z726,(R u32 Z1618 32),Z2678,Z3823⟩,⟨Z967,Z1886,Z2920,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1032,(R u110 (R u98 Z1948 98) 110),Z2978⟩,⟨⟨Z356,Z4042,Z356,Z356⟩,Z1251,(R Z2115 u97 97),Z3424⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,(R Z1441 u96 96),(R u63 Z2398 63),Z3683⟩,⟨(R u32 Z783 32),Z1752,Z2745,Z3864⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3975,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4063,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),(R Z2191 u59 59),Z3495⟩,⟨Z626,(R u95 Z1487 95),(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u97 97),Z2779,Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R u112 Z2045 112),(R Z3199 u61 61)⟩,⟨⟨Z497,Z4109,Z497,Z497⟩,Z1344,Z2243,Z3575⟩,⟨Z664,Z1525,(R (R Z2645 u119 119) u123 123),Z3791⟩,⟨Z925,Z1852,(R Z2881 u55 55),Z3915⟩⟩,⟨⟨⟨Z318,(R Z4020 u23 23),Z318,Z318⟩,(R Z1205 u23 23),Z2077,Z3321⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,(R u32 Z1395 32),(R u112 (R u110 Z2359 110) 112),Z3617⟩,⟨Z737,(R u32 (R Z1629 u31 31) 32),Z2682,Z3830⟩,⟨(R u18 Z974 18),Z1894,(R (R Z2935 u59 59) u61 61),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z997 82),Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z334,(R Z4028 u23 23),Z334,Z334⟩,Z1227,Z2089,Z3328⟩,⟨⟨Z542,Z4143,Z542,Z542⟩,Z1404,(R u110 Z2365 110),Z3633⟩,⟨Z752,(R u34 (R u1 Z1666 1) 34),(R Z2696 u114 114),Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z1971,Z2994⟩,⟨⟨Z396,Z4048,Z396,Z396⟩,Z1265,(R u34 Z2132 34),Z3458⟩,⟨⟨(R Z613 u108 108),Z4164,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1453,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3697⟩,⟨(R u32 Z794 32),Z1768,(R (R Z2752 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),Z2027,(R Z3094 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4087,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1316 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3505⟩,⟨Z633,(R u32 Z1503 32),Z2598,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2788,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z276,Z4008,Z276,Z276⟩,(R u95 Z1163 95),Z2053,(R u63 Z3235 63)⟩,⟨⟨Z513,Z4114,Z513,Z513⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2299 u46 46) u61 61),Z3589⟩,⟨Z671,(R u127 (R u95 Z1594 95) 127),Z2654,Z3800⟩,⟨Z950,Z1868,Z2904,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3944,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1008 82),(R u34 Z1924 34),Z2965⟩,⟨⟨Z344,(R Z4032 u23 23),Z344,Z344⟩,(R Z1233 u96 96),Z2096,Z3337⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,(R u32 Z1413 32),(R u112 (R u110 Z2370 110) 112),Z3642⟩,⟨(R u95 Z758 95),(R u34 (R Z1729 u2 2) 34),Z2710,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1065,(R Z1984 u55 55),Z3001⟩,⟨⟨Z403,Z4054,Z403,Z403⟩,Z1277,(R u98 Z2152 98),Z3464⟩,⟨Z618,(R (R Z1469 u31 31) u61 61),Z2512,Z3718⟩,⟨Z814,Z1780,Z2757,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3984,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R Z2037 u48 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4097,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1325 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3524⟩,⟨Z643,Z1509,(R (R Z2620 u55 55) u59 59),Z3771⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R Z2804 u114 114),Z3906⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4012,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1178 u119 119),(R u112 Z2057 112),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z519,Z4120,Z519,Z519⟩,(R u95 Z1372 95),(R u110 Z2307 110),Z3595⟩,⟨(R u110 Z713 110),(R u127 (R u95 Z1599 95) 127),Z2665,Z3813⟩,⟨Z962,Z1880,(R (R Z2910 u119 119) u128 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z2971⟩,⟨⟨Z350,Z4038,Z350,Z350⟩,Z1242,Z2106,Z3385⟩,⟨⟨Z558,Z4156,Z558,Z558⟩,Z1430,(R u110 Z2380 110),Z3670⟩,⟨Z779,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3859⟩⟩,⟨⟨⟨Z158,Z3970,Z158,Z158⟩,Z1074,(R Z2006 u111 111),(R Z3012 u114 114)⟩,⟨⟨(R u1 Z417 1),Z4060,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2172,Z3489⟩,⟨Z622,(R u95 Z1474 95),(R (R Z2538 u97 97) u114 114),Z3724⟩,⟨(R Z824 u96 96),Z1790,Z2768,Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3994,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),(R u112 Z2042 112),Z3177⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,Z1337,Z2231,Z3560⟩,⟨Z657,(R u32 Z1514 32),(R (R Z2641 u119 119) u123 123),Z3786⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2872,Z3912⟩⟩,⟨⟨⟨Z307,Z4016,Z307,Z307⟩,(R u32 Z1199 32),Z2067,Z3317⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R u95 Z1384 95),(R u112 (R u110 Z2356 110) 112),Z3614⟩,⟨Z729,(R u32 Z1623 32),Z2679,Z3826⟩,⟨Z970,Z1888,Z2922,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R u98 Z1950 98),Z2989⟩,⟨⟨Z362,Z4044,Z362,Z362⟩,Z1254,Z2117,Z3445⟩,⟨⟨Z568,Z4160,Z568,Z568⟩,(R Z1443 u96 96),(R u63 Z2399 63),Z3684⟩,⟨(R u32 Z785 32),Z1754,(R (R Z2747 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3976,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1082 18),Z2011,Z3071⟩,⟨⟨(R u1 Z424 1),Z4064,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1299 18),(R Z2193 u59 59),Z3496⟩,⟨Z628,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z2781,Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,(R u112 Z2046 112),(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z498,Z4110,Z498,Z498⟩,Z1355,(R Z2249 u48 48),Z3577⟩,⟨Z665,Z1535,(R (R Z2646 u119 119) u123 123),Z3792⟩,⟨Z926,Z1854,(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4022 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1212,Z2080,Z3323⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,(R u32 Z1399 32),(R u110 Z2361 110),Z3618⟩,⟨(R Z747 u31 31),(R u32 (R Z1630 u31 31) 32),Z2690,Z3832⟩,⟨(R u18 Z981 18),Z1898,(R (R Z2938 u59 59) u61 61),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z998 82),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z336,(R Z4029 u23 23),Z336,Z336⟩,(R Z1229 u96 96),Z2091,Z3331⟩,⟨⟨Z545,Z4145,Z545,Z545⟩,(R u32 Z1406 32),(R u112 (R u110 Z2367 110) 112),Z3635⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1668 1) 34),(R Z2697 u114 114),Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,(R Z1979 u55 55),Z2995⟩,⟨⟨Z400,Z4049,Z400,Z400⟩,Z1268,(R u34 Z2137 34),Z3460⟩,⟨⟨(R Z614 u108 108),Z4165,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1455,Z2488,Z3703⟩,⟨(R u112 Z807 112),Z1777,Z2753,Z3876⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3981 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),Z2030,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z446 65),Z4091,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1319 82),(R (R Z2218 u108 108) u111 111),Z3510⟩,⟨Z634,(R u32 Z1504 32),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u18 Z890 18),(R u34 Z1810 34),Z2793,Z3901⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,(R u95 Z1166 95),(R u112 Z2054 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z516,Z4116,Z516,Z516⟩,(R u95 Z1368 95),(R (R Z2300 u46 46) u61 61),Z3591⟩,⟨(R Z694 u46 46),(R u127 (R u95 Z1595 95) 127),Z2655,Z3801⟩,⟨Z952,Z1872,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),(R u98 Z1932 98),Z2966⟩,⟨⟨Z345,(R Z4033 u23 23),Z345,Z345⟩,Z1235,Z2100,Z3339⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,Z1418,(R u112 (R u110 Z2371 110) 112),Z3644⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3965,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,Z1985,Z3003⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,Z1280,(R u110 (R u98 Z2160 98) 110),Z3465⟩,⟨Z619,(R (R Z1470 u31 31) u61 61),Z2513,Z3719⟩,⟨(R u112 Z816 112),Z1781,Z2761,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3985,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u112 Z2039 112),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4099,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨Z648,Z1510,Z2623,Z3773⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R Z2805 u114 114),Z3907⟩⟩,⟨⟨⟨Z300,Z4013,Z300,Z300⟩,Z1182,Z2060,(R u63 Z3269 63)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,(R u95 Z1373 95),(R u110 Z2309 110),Z3596⟩,⟨Z724,(R (R u95 Z1600 95) u96 96),Z2670,Z3816⟩,⟨Z964,Z1881,(R Z2911 u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3951,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u110 (R u98 Z1942 98) 110),Z2972⟩,⟨⟨Z351,Z4039,Z351,Z351⟩,Z1247,Z2109,Z3392⟩,⟨⟨Z559,Z4157,Z559,Z559⟩,Z1436,(R u63 Z2394 63),Z3680⟩,⟨(R u32 Z780 32),Z1746,Z2732,Z3860⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,Z1076,(R (R Z2008 u111 111) u119 119),(R Z3015 u114 114)⟩,⟨⟨(R u1 Z420 1),Z4061,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1290 18),Z2174,Z3491⟩,⟨Z624,(R u95 Z1484 95),(R (R Z2539 u97 97) u114 114),Z3725⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,Z2776,Z3885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3995,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),Z2043,Z3195⟩,⟨⟨(R Z483 u2 2),Z4106,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1341,Z2233,Z3572⟩,⟨Z659,(R u32 Z1515 32),(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1841 98),Z2875,Z3913⟩⟩,⟨⟨⟨Z309,(R Z4017 u23 23),Z309,Z309⟩,(R u32 Z1200 32),Z2070,Z3318⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,(R Z1391 u123 123),(R u112 (R u110 Z2357 110) 112),Z3615⟩,⟨Z731,(R u32 (R Z1627 u31 31) 32),Z2680,Z3827⟩,⟨(R u18 Z971 18),Z1892,(R (R Z2933 u59 59) u61 61),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1044 u23 23),Z1958,Z2990⟩,⟨⟨Z378,Z4045,Z378,Z378⟩,Z1256,(R u34 Z2119 34),Z3451⟩,⟨⟨Z569,Z4161,Z569,Z569⟩,(R Z1445 u96 96),(R u63 Z2401 63),Z3686⟩,⟨Z788,Z1763,(R (R Z2748 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3977,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),Z2014,Z3085⟩,⟨⟨(R u1 Z426 1),Z4079,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1302 18),(R Z2195 u59 59),Z3498⟩,⟨Z630,Z1500,(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),Z2782,Z3897⟩⟩,⟨⟨⟨Z244,Z4005,Z244,Z244⟩,(R u95 Z1157 95),Z2047,(R (R Z3201 u46 46) u61 61)⟩,⟨⟨(R Z507 u66 66),Z4111,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1363 u31 31) u59 59),Z2276,Z3578⟩,⟨Z666,(R Z1549 u96 96),Z2647,Z3794⟩,⟨Z937,Z1855,(R Z2884 u55 55),Z3917⟩⟩,⟨⟨⟨Z329,(R Z4023 u23 23),Z329,Z329⟩,Z1215,Z2083,Z3324⟩,⟨⟨Z536,Z4131,Z536,Z536⟩,(R u32 Z1400 32),(R u110 Z2362 110),Z3619⟩,⟨(R Z748 u31 31),(R u32 (R Z1631 u31 31) 32),Z2691,Z3833⟩,⟨(R u18 Z983 18),(R Z1899 u97 97),Z2946,Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
