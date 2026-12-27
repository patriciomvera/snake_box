import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 16175177901) (lf 9518817198302440800262)) (node (lf 6493974569610265067656) (lf 4501284810151336230954) (lf 1056863) (lf 6493974569610265067656)) (node (lf 53330676293661) (lf 118211393151111) (lf 1335324) (lf 53330676293661)) (node (lf 7315365933) (lf 66526963769369) (lf 126456051843126) (lf 7315365933))) (node (node (lf 11208417415) (lf 1499191) (lf 132507057856689) (lf 11208417415)) (node (lf 30238650343447) (lf 35738221912093) (lf 3187075) (lf 30238650343447)) (node (lf 1384611) (lf 13893197963) (lf 12214255646) (lf 1384611)) (node (lf 4058562945234340462606) (lf 576514084926324816) (lf 117660629778496) (lf 4058562945234340462606))) (node (node (lf 11476787339) (lf 35737953558581) (lf 1099011914909499570) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 4228309039) (lf 3244411) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 1712209) (lf 12483584058) (lf 100617059360903)) (node (lf 62125695688721) (lf 495452590436827174) (lf 126457662455886) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 101717107875993) (lf 1117025763931635894) (lf 96216999387271)) (node (lf 3468267126078467915790) (lf 106115489988768) (lf 10200776728) (lf 3468267126078467915790)) (node (lf 15637881001) (lf 1761367) (lf 113261375242286) (lf 15637881001)) (node (lf 106114751733905) (lf 132506789159081) (lf 15436914790) (lf 106114751733905)))) (node (node (node (lf 1204363) (lf 1482805) (lf 7584211023) (lf 1204363)) (node (lf 7674638256168252833928) (lf 103916399648923) (lf 1007679) (lf 7674638256168252833928)) (node (lf 106113677861009) (lf 14564270279) (lf 12885426204) (lf 106113677861009)) (node (lf 12685025453) (lf 136354006221000) (lf 105565599039546) (lf 12685025453))) (node (node (lf 110510650499207) (lf 279253966913847318) (lf 132506990543024) (lf 110510650499207)) (node (lf 30238650327047) (lf 12685107381) (lf 3227941) (lf 30238650327047)) (node (lf 1482921) (lf 1695823) (lf 13825064990) (lf 1482921)) (node (lf 792729753094504590) (lf 1859683) (lf 131954281152576) (lf 792729753094504590))) (node (node (lf 13624500363) (lf 66524816023607) (lf 16712114357) (lf 13624500363)) (node (lf 7969822190145161576584) (lf 35738222010417) (lf 95667175669776) (lf 7969822190145161576584)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 14362632278) (lf 8486285992611741450374)) (node (lf 106114751783085) (lf 128108608413863) (lf 14362083414) (lf 106114751783085))) (node (node (lf 113811198697607) (lf 136901614280857) (lf 16712114409) (lf 113811198697607)) (node (lf 35736342749213) (lf 680003) (lf 100065759117336) (lf 35736342749213)) (node (lf 10994520700901422022666) (lf 423386199232135190) (lf 126455514972206) (lf 10994520700901422022666)) (node (lf 7084346957107568115856) (lf 9150634525732254580904) (lf 16242221170) (lf 7084346957107568115856)))) (node (node (node (lf 1543626759) (lf 16443154611) (lf 7449731119) (lf 1543626759)) (node (lf 10403111059) (lf 103366643826858) (lf 576527829895462974) (lf 10403111059)) (node (lf 319523) (lf 15638077641) (lf 1875996) (lf 319523)) (node (lf 15906218125) (lf 1663131) (lf 12483035194) (lf 15906218125))) (node (node (lf 110512261177481) (lf 101717107859607) (lf 64329148424243) (lf 110512261177481)) (node (lf 100615582834823) (lf 864795044787683500) (lf 3162411) (lf 100615582834823)) (node (lf 1876149) (lf 4058707078566841466894) (lf 1875998) (lf 1876149)) (node (lf 96218677297294) (lf 1876195) (lf 14362001475) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 66524816023593) (lf 2040023) (lf 25840603766799)) (node (lf 32437673615379) (lf 4722659249834531618848) (lf 113259361976336) (lf 32437673615379)) (node (lf 3825541159) (lf 132505178546321) (lf 16107462768) (lf 3825541159)) (node (lf 97318524493969) (lf 1908841) (lf 131955757547606) (lf 97318524493969))) (node (node (lf 927837190414786694) (lf 136901614182553) (lf 8255332411) (lf 927837190414786694)) (node (lf 53328528793625) (lf 1630279) (lf 117657945423896) (lf 53328528793625)) (node (lf 12550774955) (lf 14430134471) (lf 102266795671606) (lf 12550774955)) (node (lf 1466419) (lf 15235375275) (lf 136354877866086) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 12685058197) (lf 4722875450107926216784) (lf 11208302727)) (node (lf 14161436819) (lf 102816283967642) (lf 8657969249) (lf 14161436819)) (node (lf 1400995) (lf 15638012041) (lf 16643981340) (lf 1400995)) (node (lf 2287612463763440320526) (lf 6510338079) (lf 133053390143546) (lf 2287612463763440320526))) (node (node (lf 1138699) (lf 12282388647) (lf 16443662563) (lf 1138699)) (node (lf 118209782145159) (lf 4362592287) (lf 3244397) (lf 118209782145159)) (node (lf 88859811084653856798556166) (lf 114363102478534) (lf 16643981342) (lf 88859811084653856798556166)) (node (lf 35737416622121) (lf 1892455) (lf 16643981379) (lf 35737416622121))) (node (node (lf 25840603750407) (lf 136901614297269) (lf 1990839) (lf 25840603750407)) (node (lf 3468132018089646800910) (lf 106115288670369) (lf 126453501706256) (lf 3468132018089646800910)) (node (lf 15637749927) (lf 16309215443) (lf 100067235512366) (lf 15637749927)) (node (lf 132503030849681) (lf 132506789404841) (lf 15435874400) (lf 132503030849681))) (node (node (lf 97317584773263) (lf 67624059232299) (lf 1941693) (lf 97317584773263)) (node (lf 35736342732825) (lf 113812943986823) (lf 131951596797976) (lf 35736342732825)) (node (lf 11745452171) (lf 1777753) (lf 117659958689846) (lf 11745452171)) (node (lf 102816619602099) (lf 15168258218) (lf 102816619602099) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 1941677) (lf 1138823)) (node (lf 7674566190327676371080) (lf 4501284810151336230938) (lf 1056831) (lf 7674566190327676371080)) (node (lf 35736342700049) (lf 127007486173319) (lf 11677319196) (lf 35736342700049)) (node (lf 11879686315) (lf 119311441666201) (lf 131953610063926) (lf 11879686315))) (node (node (lf 13355901063) (lf 31339772698647) (lf 132507057660081) (lf 13355901063)) (node (lf 47830836387863) (lf 106115557187765) (lf 3293443) (lf 47830836387863)) (node (lf 1417379) (lf 13893197963) (lf 12482723870) (lf 1417379)) (node (lf 97318524510375) (lf 576514084926324768) (lf 12885688384) (lf 97318524510375))) (node (node (lf 13624270987) (lf 66524279136309) (lf 2007157) (lf 13624270987)) (node (lf 7969714099905612644488) (lf 4228309023) (lf 83572547584016) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 62128917192783) (lf 12886237248) (lf 127005875364007)) (node (lf 62126769446957) (lf 15638257891) (lf 131955220676686) (lf 62126769446957))) (node (node (lf 113809185431687) (lf 136901614297241) (lf 2039929) (lf 113809185431687)) (node (lf 1318945) (lf 106115221553312) (lf 10200793112) (lf 1318945)) (node (lf 8560118009301034123400) (lf 423386749323591750) (lf 117659421818926) (lf 8560118009301034123400)) (node (lf 132504104607913) (lf 136904835670185) (lf 16107044965) (lf 132504104607913)))) (node (node (node (lf 1335435) (lf 12416622771) (lf 7584210991) (lf 1335435)) (node (lf 10403094675) (lf 103916399583387) (lf 909407) (lf 10403094675)) (node (lf 10805772432) (lf 15638012103) (lf 13825064988) (lf 10805772432)) (node (lf 11879686285) (lf 119311374549144) (lf 12482797626) (lf 11879686285))) (node (node (lf 110511187370119) (lf 279253416822489110) (lf 132506722107568) (lf 110511187370119)) (node (lf 47832447049751) (lf 12685107373) (lf 3309861) (lf 47832447049751)) (node (lf 1876137) (lf 61028331806791) (lf 14362001438) (lf 1876137)) (node (lf 96768768688294) (lf 13060808269526108487714) (lf 133053792796736) (lf 96768768688294))) (node (node (lf 9664831626) (lf 66524279136297) (lf 1117027414004498612) (lf 9664831626)) (node (lf 1269787) (lf 4722659250934311747616) (lf 100065222246416) (lf 1269787)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 1335392) (lf 8486322021408760414342)) (node (lf 97318524526737) (lf 15504007367) (lf 14362124374) (lf 97318524526737))) (node (node (lf 783705509597364358) (lf 106115288604825) (lf 16712114361) (lf 783705509597364358)) (node (lf 53328528793629) (lf 811075) (lf 102264782405656) (lf 53328528793629)) (node (lf 102816082665643) (lf 14564384979) (lf 131953073193006) (lf 102816082665643)) (node (lf 8855301943827497320616) (lf 9150666052578913616040) (lf 16644874360) (lf 8855301943827497320616)))) (node (node (node (lf 2617368583) (lf 12685090997) (lf 1974385) (lf 2617368583)) (node (lf 12013723795) (lf 103366643826842) (lf 8658034801) (lf 12013723795)) (node (lf 352291) (lf 14027399305) (lf 15435874332) (lf 352291)) (node (lf 8707709976289488486540) (lf 14094516378) (lf 15369453626) (lf 8707709976289488486540))) (node (node (lf 110512261243017) (lf 12416639143) (lf 67627683438675) (lf 110512261243017)) (node (lf 118207768879239) (lf 4362592315) (lf 3318163) (lf 118207768879239)) (node (lf 1026919682631073954) (lf 4058707078016750108686) (lf 15435874334) (lf 1026919682631073954)) (node (lf 1450033) (lf 1908965) (lf 786499) (lf 1450033))) (node (node (lf 43432789811215) (lf 66524816023577) (lf 2039991) (lf 43432789811215)) (node (lf 32437673615371) (lf 106115557171377) (lf 117657408552976) (lf 32437673615371)) (node (lf 11879653543) (lf 114912791167120) (lf 16241279011) (lf 11879653543)) (node (lf 132503030849705) (lf 66528037642343) (lf 133055269191766) (lf 132503030849705))) (node (node (lf 927837190347636870) (lf 9150418326558640242840) (lf 207815952973882) (lf 927837190347636870)) (node (lf 35736342749201) (lf 56630687948871) (lf 10201333784) (lf 35736342749201)) (node (lf 11611234443) (lf 14430134423) (lf 105565330604086) (lf 11611234443)) (node (lf 32439284441139) (lf 15839543498) (lf 133057014022256) (lf 32439284441139)))) (node (node (node (lf 10134610055) (lf 16443220149) (lf 4722875450107926216752) (lf 10134610055)) (node (lf 10201768082) (lf 1548349) (lf 8657969217) (lf 10201768082)) (node (lf 1466531) (lf 8560262142083443769480) (lf 286750) (lf 1466531)) (node (lf 4058562945784431853606) (lf 6376054863) (lf 136351925076026) (lf 4058562945784431853606))) (node (node (lf 2885804043) (lf 12282290327) (lf 16443662515) (lf 2885804043)) (node (lf 819738705199775878) (lf 4228341815) (lf 3252619) (lf 819738705199775878)) (node (lf 100617059377319) (lf 114363102478478) (lf 11678277678) (lf 100617059377319)) (node (lf 62125695688745) (lf 495453140528414790) (lf 117661569302606) (lf 62125695688745))) (node (node (lf 43433863667727) (lf 106115288719529) (lf 1892567) (lf 43433863667727)) (node (lf 3468267126628559306774) (lf 869298094524989600) (lf 131951059927056) (lf 3468267126628559306774)) (node (lf 12416589993) (lf 14430134419) (lf 102266258800686) (lf 12416589993)) (node (lf 106114751766673) (lf 136904835915977) (lf 16107044960) (lf 106114751766673))) (node (node (lf 114909770817679) (lf 67624059232283) (lf 16376496316) (lf 114909770817679)) (node (lf 53328528777241) (lf 118210990497927) (lf 133051108442136) (lf 53328528777241)) (node (lf 12550758539) (lf 66526963769431) (lf 12214599734) (lf 12550758539)) (node (lf 102816485367955) (lf 1941613) (lf 102816485367955) (lf 102816485367955))))) (node (node (node (node (lf 1204359) (lf 8929043885775664726162) (lf 16175177901) (lf 1204359)) (node (lf 7674638247921714299016) (lf 4501284809600976371738) (lf 1007727) (lf 7674638247921714299016)) (node (lf 53330676293657) (lf 1035945575462789254) (lf 12214255644) (lf 53330676293657)) (node (lf 12684992683) (lf 136903762043033) (lf 133053121708086) (lf 12684992683))) (node (node (lf 13356032135) (lf 279253966913945638) (lf 132506990739664) (lf 13356032135)) (node (lf 47832447000599) (lf 106115557187757) (lf 3350935) (lf 47832447000599)) (node (lf 1482915) (lf 1663115) (lf 12885426206) (lf 1482915)) (node (lf 97318524510351) (lf 576514084926259232) (lf 15369502784) (lf 97318524510351))) (node (node (lf 11476885643) (lf 35737953558569) (lf 16712114419) (lf 11476885643)) (node (lf 7969822190145161576596) (lf 4228243487) (lf 9663905808) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 53331750412305) (lf 13825761358) (lf 127005338427527)) (node (lf 62126769446953) (lf 128108608643239) (lf 133054732320846) (lf 62126769446953))) (node (node (lf 113811198713999) (lf 106115288703129) (lf 576527280542253112) (lf 113811198713999)) (node (lf 18144022470681) (lf 581699) (lf 10939990040) (lf 18144022470681)) (node (lf 1400875) (lf 423386749323591702) (lf 11677728814) (lf 1400875)) (node (lf 132503030800529) (lf 9150666052579048063144) (lf 16108003440) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 12685058227) (lf 7449927759) (lf 1335443)) (node (lf 12013707411) (lf 102816351084699) (lf 909375) (lf 12013707411)) (node (lf 12886220952) (lf 13490512009) (lf 14362001436) (lf 12886220952)) (node (lf 15906250925) (lf 1728715) (lf 113262180548666) (lf 15906250925))) (node (node (lf 92919001391241) (lf 101717107957927) (lf 1990771) (lf 92919001391241)) (node (lf 100615582834835) (lf 12953559221) (lf 3326245) (lf 100615582834835)) (node (lf 1482925) (lf 4058707078566841499718) (lf 786462) (lf 1482925)) (node (lf 96768768688270) (lf 1089997568963535010) (lf 136352327729216) (lf 96768768688270))) (node (node (lf 11543879818) (lf 66524279136281) (lf 2040051) (lf 11543879818)) (node (lf 17044376608787) (lf 4722659250934311682080) (lf 102264245534736) (lf 17044376608787)) (node (lf 8486322024707295297670) (lf 114912858284177) (lf 15436374118) (lf 8486322024707295297670)) (node (lf 132503030849709) (lf 15504007335) (lf 15369683030) (lf 132503030849709))) (node (node (lf 927820697673220230) (lf 136902151184553) (lf 16712016057) (lf 927820697673220230)) (node (lf 18144022437905) (lf 1876169) (lf 105563317338136) (lf 18144022437905)) (node (lf 11745468587) (lf 14564384967) (lf 133052584837166) (lf 11745468587)) (node (lf 8855234388183685070992) (lf 15906660523) (lf 131956831289446) (lf 8855234388183685070992)))) (node (node (node (lf 9597689991) (lf 12416622741) (lf 62129856913489) (lf 9597689991)) (node (lf 14161207443) (lf 103366643761306) (lf 8658034785) (lf 14161207443)) (node (lf 811043) (lf 15638143177) (lf 16107044892) (lf 811043)) (node (lf 1433647) (lf 6510338135) (lf 126456320278586) (lf 1433647))) (node (node (lf 900812294115631238) (lf 12416639127) (lf 549502933931933746) (lf 900812294115631238)) (node (lf 118209782161559) (lf 4362592311) (lf 3228003) (lf 118209782161559)) (node (lf 1368103) (lf 114912858300615) (lf 16107044894) (lf 1368103)) (node (lf 35737416622125) (lf 1941733) (lf 15435874371) (lf 35737416622125))) (node (node (lf 43433863553039) (lf 106115288719541) (lf 1990887) (lf 43433863553039)) (node (lf 12550627475) (lf 106115557171361) (lf 9664462864) (lf 12550627475)) (node (lf 12416524455) (lf 131955422773392) (lf 16241680498) (lf 12416524455)) (node (lf 106114751783057) (lf 62129454243881) (lf 136353804124246) (lf 106114751783057))) (node (node (lf 1187857) (lf 9150449853405299277976) (lf 2007277) (lf 1187857)) (node (lf 53328528793617) (lf 118211393167559) (lf 15369175064) (lf 53328528793617)) (node (lf 102816082649227) (lf 14430036119) (lf 12214362166) (lf 102816082649227)) (node (lf 32439284424723) (lf 15839543466) (lf 136355548954736) (lf 32439284424723)))) (node (node (node (lf 11208351879) (lf 16443154581) (lf 4722875450107926020144) (lf 11208351879)) (node (lf 12080816274) (lf 35738222026781) (lf 8657838145) (lf 12080816274)) (node (lf 1859747) (lf 1663051) (lf 1335326) (lf 1859747)) (node (lf 4058562945784431853582) (lf 6376054815) (lf 12885450816) (lf 4058562945784431853582))) (node (node (lf 9597722763) (lf 828762948696850582) (lf 16309313747) (lf 9597722763)) (node (lf 963870385950048390) (lf 4228341807) (lf 3162491) (lf 963870385950048390)) (node (lf 96218610196615) (lf 114363102445710) (lf 12214255651) (lf 96218610196615)) (node (lf 35737416622097) (lf 495453140528414758) (lf 13825212494) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 106115288719513) (lf 1892535) (lf 96216999387275)) (node (lf 3468267126628559306766) (lf 106115490054320) (lf 133050571571216) (lf 3468267126628559306766)) (node (lf 11879653513) (lf 16309182611) (lf 105564793733166) (lf 11879653513)) (node (lf 132504104607917) (lf 136905372803273) (lf 16241279072) (lf 132504104607917))) (node (node (lf 114910844559503) (lf 67623924949035) (lf 1056891) (lf 114910844559503)) (node (lf 35736342732817) (lf 127007083520135) (lf 136349643374616) (lf 35736342732817)) (node (lf 6862972516324592599178) (lf 53332287348761) (lf 12214640694) (lf 6862972516324592599178)) (node (lf 133603213615283) (lf 1639370194458083372) (lf 133603213615283) (lf 133603213615283))))) (node (node (node (node (lf 1335431) (lf 8929061900174174208146) (lf 7584211047) (lf 1335431)) (node (lf 7674638256168252850312) (lf 103916399648939) (lf 1007711) (lf 7674638256168252850312)) (node (lf 53330676293649) (lf 14027399367) (lf 12482723868) (lf 53330676293649)) (node (lf 15906218155) (lf 136903761928345) (lf 136351656640566) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 279253966913945622) (lf 132506990739632) (lf 7305658333200028598407)) (node (lf 30238650327059) (lf 12953559227) (lf 3178789) (lf 30238650327059)) (node (lf 1417385) (lf 7315529805) (lf 548894) (lf 1417385)) (node (lf 97318524477583) (lf 4722803383716452892704) (lf 126456722931776) (lf 97318524477583))) (node (node (lf 13624369291) (lf 35737953558553) (lf 16443662517) (lf 13624369291)) (node (lf 7969822186296669536392) (lf 1581121) (lf 9663922192) (lf 7969822186296669536392)) (node (lf 8486322024707362447522) (lf 62127843434513) (lf 14362001443) (lf 8486322024707362447522)) (node (lf 62126769446929) (lf 15638257863) (lf 136353267253326) (lf 62126769446929))) (node (node (lf 113811198697611) (lf 136902151184565) (lf 576527279736946744) (lf 113811198697611)) (node (lf 18144022470673) (lf 614467) (lf 95667712540696) (lf 18144022470673)) (node (lf 32438747504683) (lf 423386749323493398) (lf 15369355310) (lf 32438747504683)) (node (lf 132504104607889) (lf 8855486620552901755048) (lf 16241279077) (lf 132504104607889)))) (node (node (node (lf 89070240874630) (lf 12148170901) (lf 7449927727) (lf 89070240874630)) (node (lf 14161191059) (lf 846779546229620890) (lf 778303) (lf 14161191059)) (node (lf 12886220944) (lf 14564335817) (lf 786460) (lf 12886220944)) (node (lf 15906349229) (lf 1728667) (lf 117660227125306) (lf 15906349229))) (node (node (lf 110511187435657) (lf 12416639155) (lf 67627817787443) (lf 110511187435657)) (node (lf 118207768879251) (lf 12953559213) (lf 3309863) (lf 118207768879251)) (node (lf 1876141) (lf 4058707078566841499662) (lf 827422) (lf 1876141)) (node (lf 96768768655502) (lf 827491) (lf 13825065027) (lf 96768768655502))) (node (node (lf 1171471) (lf 66524816023605) (lf 2040039) (lf 1171471)) (node (lf 32437673631771) (lf 4722659250934043246624) (lf 105562780467216) (lf 32437673631771)) (node (lf 1384489) (lf 132505178595473) (lf 16107044899) (lf 1384489)) (node (lf 106114751783081) (lf 1044962122311188646) (lf 126458199326806) (lf 106114751783081))) (node (node (lf 927837190414786698) (lf 136902151184537) (lf 1121530463204868280) (lf 927837190414786698)) (node (lf 35736342749209) (lf 1867976) (lf 113259898847256) (lf 35736342749209)) (node (lf 102815948431499) (lf 14564384919) (lf 136351119769646) (lf 102815948431499)) (node (lf 8855301943827363070096) (lf 15906463915) (lf 133056342933606) (lf 8855301943827363070096)))) (node (node (node (lf 10134560903) (lf 16443187381) (lf 62129856716849) (lf 10134560903)) (node (lf 12013756563) (lf 846779546229620890) (lf 8658034753) (lf 12013756563)) (node (lf 1368227) (lf 14564270217) (lf 16241279004) (lf 1368227)) (node (lf 61026049777679) (lf 6510338127) (lf 131953878499386) (lf 61026049777679))) (node (node (lf 900812294652559497) (lf 100617327796375) (lf 549502383035138098) (lf 900812294652559497)) (node (lf 118209782145171) (lf 4362592303) (lf 3342691) (lf 118209782145171)) (node (lf 56628540203047) (lf 114912858300559) (lf 16241279006) (lf 56628540203047)) (node (lf 62125695688749) (lf 2007269) (lf 16107044931) (lf 62125695688749))) (node (node (lf 25840603750411) (lf 101717107974297) (lf 1990871) (lf 25840603750411)) (node (lf 12550627467) (lf 106115557105825) (lf 15369109520) (lf 12550627467)) (node (lf 11342766217) (lf 131955422724240) (lf 16644333688) (lf 11342766217)) (node (lf 132504104607919) (lf 132506789404873) (lf 1876064) (lf 132504104607919))) (node (node (lf 88520417992845) (lf 1531963) (lf 2007229) (lf 88520417992845)) (node (lf 53330676293663) (lf 127007486189767) (lf 126454038577176) (lf 53330676293663)) (node (lf 12550791339) (lf 972895731106496662) (lf 113261912113206) (lf 12550791339)) (node (lf 63225878470707) (lf 15839346858) (lf 136355683172466) (lf 63225878470707)))) (node (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 4722875450107657584688) (lf 13355835527)) (node (lf 1237015) (lf 35738221977629) (lf 3162371) (lf 1237015)) (node (lf 10773348927599370633250) (lf 1695947) (lf 11677319198) (lf 10773348927599370633250)) (node (lf 4058562945784431820814) (lf 6375989279) (lf 113262583201856) (lf 4058562945784431820814))) (node (node (lf 10403045515) (lf 1515577) (lf 16309313715) (lf 10403045515)) (node (lf 1253401) (lf 4228341791) (lf 3187075) (lf 1253401)) (node (lf 127005338443943) (lf 113813011087502) (lf 12215148598) (lf 127005338443943)) (node (lf 62126769446959) (lf 495453140528185382) (lf 15369617486) (lf 62126769446959))) (node (node (lf 113809185431691) (lf 136902151184567) (lf 1761463) (lf 113809185431691)) (node (lf 3468267126628559273998) (lf 106115490054304) (lf 136349106503696) (lf 3468267126628559273998)) (node (lf 15637815465) (lf 133055269986450) (lf 11677491246) (lf 15637815465)) (node (lf 132503030833297) (lf 136905372803241) (lf 16643981408) (lf 132503030833297))) (node (node (lf 114910844690577) (lf 67623924949019) (lf 1056879) (lf 114910844690577)) (node (lf 53328528777233) (lf 127008023109831) (lf 245788) (lf 53328528777233)) (node (lf 4094009387) (lf 66526426882073) (lf 15369420854) (lf 4094009387)) (node (lf 102816619585683) (lf 1974509) (lf 102816619585683) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17e626a81c10ac9 0x17ee0e081c70ab9 0x17ec26481bf099d 0x10241cb832c8bf7) (w 0x10242e0432d8686 0xc3c17745fd880e 0xcfc183833a8bff 0x17b420585688c03)) (q (w 0x101c207856a8c07 0x1440ce46038c06 0x181e0de82ce8c0b 0x177a304c1370781) (w 0x13da305c5d907a6 0x104035460d8702 0x17c430685d88c1f 0x18461c182ee8c1b))) (q (q (w 0x184e15b82b50ab1 0x131a30ac2b901bd 0x124230bc5350692 0x9241124619880e) (w 0x4d41de461b856a 0x187e1a682ee8c3b 0xff425484bb0971 0x12a60bb81b087fb)) (q (w 0xb3a25cc1370335 0xa7428a4621837e 0x18961bd84648c47 0x189e28f81770a45) (w 0x18a62b982c30a49 0x18ae07b80f309a9 0x3a316c37b074d 0x66a317c11b0406)))) (q (q (q (w 0xf4c1df4631837e 0x18d61e984668c67 0x18de0d6804307ed 0x3c431cc0a101bd) (w 0x61c23d463b8586 0xffc212463d830a 0x190618f850a8c7f 0xb32321c3ff07e5)) (q (w 0x99409946458572 0x19262a4800e8c8f 0xb8a325c2b30599 0x1274292464d83c6) (w 0xaec291464f8a5a 0x150e2a1800e8577 0x3a328c54b001d 0x9ac32345418a82))) (q (q (w 0x194e0a181aa8c8f 0xace15982bf0a49 0xb8232ac53f001d 0x175232bc2af0392) (w 0x19662d085790492 0x15ec2bc837b0b0d 0x168c12485de8cb7 0x73c099465d8af6)) (q (w 0x15fc29f85590546 0x4ca29fc1890ae2 0xa422a4c5cd0a92 0x11ea32fc1190236) (w 0x191c330c3b5076e 0x1024294465f8cbe 0x129425646638a6a 0xad429044a5823e))))) (q (q (q (q (w 0xe741ca852c895b 0xb740c182908ccb 0xa9c1494667854a 0x19ae0bb81aa8cd3) (w 0xb72336c2c10ab9 0xff408f466f83ae 0x124c24d85ac87fb 0x14b424a85388ce3)) (q (w 0x124c24c85de8ce7 0x168c24a85ac8ceb 0x127424b85de8cef 0x12542c346778cee) (w 0x77417046798af6 0xafc2ad467b855e 0xaf4291467d8a3e 0x6c215ec67d058a))) (q (q (w 0x1034294467f8286 0xa7428946818a66 0xa742cc46838b2a 0xadc28f46858a2e) (w 0xb142ae46878a4a 0x14d2343c6870572 0x14d420385330c66 0x14ec00746338a66)) (q (w 0x16ec20685ce8d13 0x15162a2800e8d17 0x19942e483990a55 0x17641cc85328ccb) (w 0x1a3e107809c8d1b 0x1a4629883990bad 0x1a4e2a583990a39 0x17c2319c6330a71)))) (q (q (q (w 0x6b234ac5d9092a 0xb140cf469782ea 0x52608b81488d33 0xfa234dc1590855) (w 0x1a7621484270622 0x1a7e09d81cf035d 0x165429980cf0a25 0x176c24a85f48d43)) (q (w 0x7e414846758cea 0x15ba352c2a30d47 0xfda353c56306f6 0x181a354c185031e) (w 0xa0a303c48f0902 0x5540a346ab83ee 0x147c30384c68d5b 0x131a303c06900c6))) (q (q (w 0x14a40318607020e 0x1192303c399072e 0xc0419f46af8702 0x116c22b85ee8d63) (w 0x173c22a85d28d67 0x84c14946b38d66 0x5940d046b58416 0x129c25f849e8d6f)) (q (w 0x175235cc11f0002 0x1af62f886bb88b6 0x1afe22784510b9d 0x11442e946bd8d7a) (w 0x115c2ea46c1889a 0x1b1636085f70d87 0x1b1e2bc84590ba5 0x1b1c22f84570b09)))))) (q (q (q (q (q (w 0x128424f80008d8f 0x12861838304893f 0x8a2357c24d0d5d 0x128419d46c9849a) (w 0x1b2e19084a1867e 0xb32366c6590595 0x6cc16746cf8366 0x91c12484fc8da3)) (q (w 0x51e08b81468da7 0x1b562ac82490ab9 0xbba36bc24d08c9 0x4dc0d046d98696) (w 0x4741d883ac8db7 0x11402383f88dbb 0x5941fd83f48dbf 0x1b8e18f833e8dc3))) (q (q (w 0x109c214831106a5 0x16f41cf852c8dcb 0x10402183f88dcf 0x1bae12482ce8dd3) (w 0xfd2376c3490831 0x4dc11246ef87fe 0x14a2378c48f0aca 0x1b9e37383970732)) (q (w 0x940d746f3863e 0x1bde0bb81ac8deb 0x13ca37cc3d30dd9 0x14d237dc4e30732) (w 0xfcc1fd83ff0df2 0x12041cc84c70dba 0x1a3422b86f30916 0xb7237cc66508b6)))) (q (q (q (w 0x106c0d986fd88f2 0x182c1fd848b0902 0x1b741f983ff0bb6 0x115c22886f30df2) (w 0x1bec084866508b6 0x177a37dc23f049a 0x114437d85390732 0x92429246fb8cca)) (q (w 0x19741cc85390dff 0x1c06110866508a2 0xe6429046fb8df6 0x1bec332845f0af6) (w 0xab40f081328df7 0xb7c37c83f90306 0x1c0429c83ad05c6 0x1484228845b08ae))) (q (q (w 0x1bcc33286910d26 0x1be61cc86fb047e 0x10da380c47907e5 0xfec20e443783ee) (w 0x1c1638082de8e07 0x1be637c845f0cc9 0x1c1e227844d0759 0x1c2622c845d0759)) (q (w 0x115c32e83ad0e09 0x199422f845108b6 0x1bec37c854b0bae 0xeb22a5c23f0de6) (w 0xbd41ab46f9823a 0x67237dc33f0676 0x123c24585650bf2 0x43c32382dc8bf3))))) (q (q (q (q (w 0x17e40d284790216 0x13c20181650d26 0xfcc1ff85db07f2 0x1bcc22b86910df2) (w 0xe4a2fcc66508b6 0x3c382c0d506b6 0x1c2e032806302fa 0xfcc20186930bf2)) (q (w 0x1be41fc80410dce 0x199422d84570d22 0x10438545f98de6 0x1c2c37684c68e17) (w 0xe6429c853507a6 0x1a4c24584810bf2 0xfec1fc868d08a2 0x1be41f983ff0806))) (q (q (w 0x199422d84570d22 0xbba240c6e70de6 0x17e619f848b85ea 0x199434886e70902) (w 0x17e437344818de6 0x1bb637986650d22 0x181e1cc86070a49 0xb7c30386f10af5)) (q (w 0xa4c0f882050416 0x11e4007806902fa 0x12042a5839306b6 0x1a3422f86e70d26) (w 0x100c37683f90082 0x115c34886f907e6 0x1206379866508b6 0xd5c187838f06ed)))) (q (q (q (w 0xc04031801b0672 0xfcc1ff86ed0dce 0x116c22b86910df2 0x152e24086f30cca) (w 0xdda303c693001d 0xbbc17a8339061e 0x152c303835b0122 0x1be41fc80410902)) (q (w 0x1a44373845b08ae 0x120637986ed0cca 0x89a2a5c137033d 0x2bc1bb46078142) (w 0x7dc11346658c22 0x1a460eb85348d1b 0x1a4e0c281890359 0xe4a373c1530359))) (q (q (w 0x96c16e437386e6 0x1bc61a5833c8ddb 0xb32379c3d70849 0xc7c1c946f98536) (w 0x15ac0de84da8e17 0x1072386c195037e 0x9342d6470f8bf6 0xd661ac83928e23)) (q (w 0xce2389c2ff067d 0x4b40f7471585ea 0x10a40af83e88e2f 0xfec1f94719884a) (w 0x1c7611f82268e37 0x106a38fc3250725 0xc7c19c472187a6 0x1396272800e8e47))))))) (q (q (q (q (q (q (w 0x1c96171821305c1 0x7ce0f981f50d71 0x9ca090c121001d 0x7d617082df02b6) (w 0x67a35cc3d3083d 0x1ca626987278382 0xa52395c2010531 0x62416f472d854a)) (q (w 0xd1c20e472f85c6 0x4ac01882ee8e63 0x1cd61a483a68e67 0xb2a39bc29d0c95) (w 0xe8a39cc48908fa 0x1cee243847d06fa 0x156439ec0510995 0x1d0624380da8e7f))) (q (q (w 0x1d0e1ce80a301b5 0xeb622b845b0759 0xb2a3a2c0cf0e85 0xfc414c4747892e) (w 0x1d260f1842687e3 0x1d2e2048343065d 0x86e108821b0521 0x36a3a6c05301b9)) (q (w 0x119a3a7c2bf019e 0x6c23a8c3d30702 0x104424846e78dce 0x1d5630184908ea7) (w 0xfe23abc3430831 0x2941b34759864a 0x14c1a2832e8eb7 0x1d7e02980de8ebb)))) (q (q (q (w 0x36a3b0c0ab06cd 0x1caa3b1c2c30156 0xe041d1476582f6 0x1da60f082e28ecf) (w 0x5223b5c345074d 0x32c3a1476d82a6 0x1dbe16185588e87 0x139a3b8c3d30775)) (q (w 0xb0c3034773816a 0x1dd602780de8c0f 0x1d5a3bbc3410749 0xb8a3bcc40d07a6) (w 0x7c19c46478c8e 0xd041d0477b8676 0x1b5e1bf86d68efb 0x78c215816105c5))) (q (q (w 0x1e060f182dc8eff 0x1e0e19c877b0609 0x1d5a3c2c3430839 0x3d428f47578932) (w 0x3ac1d247878992 0x1a1c15382bc8f13 0x139c0f386468f17 0x3d4078855d0992)) (q (w 0x159c29d80e301ee 0x191e35383a28a77 0x147a3c6c0a101b5 0x14c197478f81ee) (w 0x1e4e06b83928f23 0x10a2196c2f30659 0x1dbc28f47778eee 0x1b5412987728edf))))) (q (q (q (q (w 0x1e2428147738aba 0x147c17987608f13 0xa1c0c2817c8ec3 0x91e12382ce8f2b) (w 0x81a347c08d0d1d 0x45c0a642078236 0x112e1db844a829b 0x5f2102c11b0409)) (q (w 0x45c0a5417d8232 0xf961d983e48297 0xfaa1f3c3b307cd 0xecc1f443eb8766) (w 0x1ab608b86ac87d3 0x1c22383c11d0e0d 0x4741d64709823a 0x1e5608d8794875b))) (q (q (w 0x4e2089c11302d1 0x4541d541398222 0x5a61cc863a822b 0x197a1d5c4950d5d) (w 0x126439a463b854e 0x1abe16182268cbf 0x1d1239ac39506cd 0x12741d14745857e)) (q (w 0x1e661cb83a68f2f 0x36a3a6c39f0e99 0x12643bc479b8732 0x1e7624c84188ef3) (w 0x1d6a3a8c4950ea1 0x128c000475b86fa 0x128e253811e8003 0x11ca08fc4ab023d)))) (q (q (q (w 0x12f423944a78982 0x12ae25f84b088e7 0x12d2239c4bf08e5 0x12cc00044b18976) (w 0x45e08b800e8003 0x3a092c125001d 0x464007411d823a 0x46e08d800e8233)) (q (w 0x3a091c123001d 0x153400744b38a3a 0x12ee2aa800e896b 0x3a25ec551001d) (w 0x155c00744bf8a02 0x1e0038132801f 0x4ca005c00b0265 0xbac08a400d801a))) (q (q (w 0xe743b14115875e 0xebe1cb874a8267 0x1d32260c0e50e89 0x1c08d450181ea) (w 0x2ac357451d8016 0x154612982ca8a9b 0x10a22aac3470f21 0x1c34445578da2)) (q (w 0x774357c00b001a 0xb7c170826b04ca 0x2ac06f46d18ace 0x99c13686ae8e8b) (w 0xfec20c474b8ace 0x1e4620484908ec7 0x3623cfc01d022d 0x11c424840d980a6)))))) (q (q (q (q (q (w 0x199405986888f43 0x77415282e08f47 0x1d5622787548f4b 0x109a3d3c0cb0265) (w 0x159c35747a98802 0xab4171826b0d5f 0x1e3c368855c8f57 0x1ebe07183a48f5b)) (q (w 0x140a29dc53b0a3d 0xc1c21247b181f6 0xc4421347b38616 0x87406347b58852) (w 0x1ee60d9864a8f6f 0x13240f387ab0da1 0x38c08080ff0aba 0x1aba3d5c7b109ce))) (q (q (w 0x15a23ddc2ad03c2 0x1ef6248840d08b6 0xf5c3dfc77d0c7d 0x159c206856905de) (w 0x1e4624887910ad6 0x1f0631f83d705dd 0x1e463c887bd0d4d 0xbbc3d987a306ed)) (q (w 0xfcc192838d0ace 0x1e8e1ff845b0dba 0x112a38fc0d70e3d 0x1f042b547bd8422) (w 0xe842b383410686 0xe4414947c38d4e 0x7e43e3c2a90f8b 0x7940ef83f30d5e)))) (q (q (q (w 0x15ac26483ff0852 0x1b741a08343068a 0x1f2435383a08f93 0x11c42ad87c308c2) (w 0x11543c8c7910ada 0x1f261a183a68f87 0x15623e5c2a70529 0x1f0c2b484590ec2)) (q (w 0x1d863c885630d4e 0xa543c8c20d0409 0x1eac2ab47c38532 0x77c1bb855d0ee6) (w 0x18fc264831503ce 0x1ecc3da8341068a 0xc5431f477387fe 0x1dcc1d04315861e))) (q (q (w 0xfcc22d86dc8ee7 0x140c2b78773071a 0x1d842b382ef07fe 0xc543d184e70702) (w 0x159c17787610ade 0xe94075851e8ee7 0x140c3b9856b0686 0x1d4612687508a07)) (q (w 0x140e3b084570a05 0x1d8615281710529 0xb8a281c5030ac9 0xd0c1d2477383ce) (w 0x1f361ee863e8f57 0x1f3e1a083430ad6 0xbba3e8c4790529 0x1f3c3c44387870e))))) (q (q (q (q (w 0xc74196478985de 0xa5404b82048f9f 0x159c3c447d38522 0x140e281851f0aca) (w 0x1aba3c4c1070749 0x60c0f447d58892 0x1f6608287968faf 0x11ea3edc3fb0f39)) (q (w 0xa9416e47dd880a 0xce418487828fbf 0x1f8e0c3817c8fc3 0xa4a3f2c40308f5) (w 0x3541c9809908f2 0x1dec020868902fa 0xfe41f981870676 0x1ebc16f47e7863e))) (q (q (w 0x13223d7c74b054e 0x1574177834d0f12 0x1d54238855b0f5e 0xd041fc81870ada) (w 0x140c2b0831f07e6 0x1f9c36c85670e0e 0x159c38385030ac2 0x10419d455b8aca)) (q (w 0xe223aac32307f2 0x1d8c1f94389862a 0x5f438286888f13 0xfe40c387550ef6) (w 0x1aba3aac31f07e6 0x76c3dd47af855a 0x1f6a3ddc2e305be 0xc7c3aa83f30682)))) (q (q (q (w 0x15842b5860307a6 0x1eba3edc5690a06 0x1eb43bf87af855e 0x1ec43c784e70aba) (w 0x1df42b283a301c6 0x156c2b7845b0fb6 0x1df62b383ad0aca 0x1aba3bfc1090f75)) (q (w 0x9ac13287af0fca 0x71425247ad8efe 0xd043b141c38386 0xf4c18f875507e6) (w 0x140c2b0856b0c06 0x116c2b48567075a 0x1d8e18f83f28eab 0xe0427383790f45))) (q (q (w 0x156c2b7877d0eaa 0xa9c14847558aca 0x89e21882268efb 0x14ea218c7ad0f0d) (w 0x1e3c2ae86d10d52 0x14ee18f87b109ce 0x1b4611f877f0da9 0x10c43bf82170895)) (q (w 0xd24273855d0992 0xe8c1d087b10f1e 0x156c3aa86a70ad6 0xf0c3df44318aca) (w 0x10c41ff83f30dba 0x156c3aa86a7063e 0x10c62b285030ac2 0xb7c17081db0c75)))))))) (q (q (q (q (q (q (q (w 0xc2c19c455b854e 0x1d56191833a8dab 0x1dfe1ae80d50725 0xbba38ac34b0e29) (w 0xf643a44315862a 0x1e3e10182988f0f 0x191e22b844d0c8d 0x156412686d109cd)) (q (w 0x11641a484c908ce 0x15ac1e984570d4e 0x11342b784550ad2 0x113422b86a70742) (w 0x191c071853a8da3 0x140c2b084310da2 0xc2439144318aca 0x140e3d782de8613))) (q (q (w 0x1d2c357844908dd 0x1094215840503c6 0x11ec0ee87d48a77 0xb72323c7af0852) (w 0x191c20284210e96 0x14ee29d83df0f5e 0x191e2b3831105dd 0x1ebc357844908f5)) (q (w 0x1b46213874903ba 0x1d2e23a874b08dd 0x15aa3d1c44708f5 0x159c2b28499062a) (w 0x12542b247ad8862 0x14ec2b547af8ade 0x125424c855d0ade 0x1eb42188565093a)))) (q (q (q (w 0x1b44202874a8a77 0x12642ae856b0c8e 0x1eb42188565093a 0x10c621887af0a76) (w 0xef229dc21705bd 0xd241d2455d8752 0x1b4612e876e8c8f 0x6723a5c1750529)) (q (w 0x94c2c347ad82ca 0x1ec60bb82988f5f 0xb323ddc6cf0359 0x83414c47bf837e) (w 0x19523edc2950fab 0x1c2bf800d0016 0x1fa620685768fcf 0x6b23f5c1770529))) (q (q (w 0x52c0d847ed839a 0x940d847ef8dce 0x1fce0ec81ae8fe3 0xb8a3f3c57f0fcd) (w 0x14823fac1e104d6 0x99416f47f781d6 0x1fee07885208ff3 0xfa23fec065035d)) (q (w 0xf1c185878308a2 0x1ffe0ac814a87d3 0x1f9a09fc13f0355 0xa42400c2a50546) (w 0x1f9a401c295012e 0x13fa402c26504d6 0x1ac19d40ff81fe 0xc04031833c900f))))) (q (q (q (q (w 0xa5e23c82969013 0x812405c34b0671 0x73434e480d8422 0x24c08d480f824e) (w 0x204e18382ee9023 0x6c240ac1350455 0x1cda40bc119022e 0x1f8c1f9473781fa)) (q (w 0x204c19d47e387f2 0xc7c1fc4813867e 0x206e0e084cc9033 0xefa255c4ab0945) (w 0x7743ef43bf826e 0x20760df819c8fbf 0x17623c9c35f0f25 0xbe4378481f826e))) (q (q (w 0x1b2605286c88de3 0x81a182c30b0609 0xf742124207841a 0x15402d84c69043) (w 0x14a402884d09047 0xd1c20f48239046 0x184c3368572904b 0xb1416085208c27)) (q (w 0x209e02d80de8cdb 0x1f2240fc81f0af5 0x6fc34c48298932 0x149407a84ce9057) (w 0x33c285482d8b46 0x1d5a417c58d0a52 0x33c28a47578812 0xfd2418c5970a6a)))) (q (q (q (w 0x6fc2cf48338802 0x167c02d8524906b 0x13740ea85aa906f 0x2c00384ba9073) (w 0x724003483b8bd2 0x72428e483d839e 0x1c2a0483f839e 0x1482420c5930016)) (q (w 0x45c0d542bb8576 0x210e00580070232 0x1a422c5310015 0x211425948478a62) (w 0x1f9c1618845908e 0x211c298800c908f 0x12ca423c7e70586 0x6ac00e803f01aa))) (q (q (w 0x5ac424c295035a 0x6ac01f879e9097 0x3540b5879f835a 0xa94426c16b052a) (w 0x9ac132825d108e 0x97433686d0909f 0xafc2b846d1909e 0x214615d884f8586)) (q (w 0x2102368c25d0da2 0x342594841801a 0xb0c298883d0016 0x99412e81c90fce) (w 0x1dba368c6d104d6 0x974368866d8cda 0x1dbe401879e8da3 0xa52421c00d1085)))))) (q (q (q (q (q (w 0x2134421476f8ede 0xae425648538a62 0x3f416844ad8c52 0x14c4006884481fb) (w 0x18a6225847a85a3 0x624422c22f0521 0x215616885230306 0x214c14d80fd09fd)) (q (w 0xa6207ec1c70906 0x174259885781aa 0x5040d680fd098e 0x3f6168816b0356) (w 0x14d434e818f10a5 0x6ac0a1822d01fa 0x5ac298823f10aa 0xacc292852305a2))) (q (q (w 0x98413182570d0e 0x150a07ec6d1095a 0x5d40038263801a 0x2114429c5a502d6) (w 0x1624343825704c2 0x3f415c84ad0566 0x2c13148558da2 0x1e7a131c5a5000e)) (q (w 0x216e14c885981aa 0x21540c481ab045a 0xae42c4885304c6 0x12b412b826101fa) (w 0x3f636882b30d0e 0x168212bc35b06ed 0x2641c946d186f6 0x21761a283a490ab)))) (q (q (q (w 0x8bc1fa818f0521 0x168242fc1710e12 0xa42430c5a705e6 0x5540d548638426) (w 0x100c314486582b6 0xaac3e948678556 0x21ae225863c90d3 0xfd2436c405101d)) (q (w 0x21c60b6886f8806 0x21ce0b586930529 0x6a2431c20b10c5 0x170a43ac15b02aa) (w 0x1a7243bc3450692 0x21ee09788798802 0x197a43ec6350b51 0x120c3b5487f891e))) (q (q (w 0x5b40d5476b891e 0x13243b585609103 0xffc21348838aca 0x1594160857a910b) (w 0x160c160856a910f 0x15e416085629113 0x2236222847a9117 0xbcc1a380550661)) (q (w 0xb7a02ac48f091a 0x5dc431488f8546 0xb7c29f82e29123 0xa8c0fd828e8a7f) (w 0x6940e481cf001a 0x195416184b29127 0x225e0bb83f8912b 0x1cc624684830e61))))) (q (q (q (q (w 0x226629682c30af5 0x226e2c182c30a69 0x1d9e24784830ecd 0x14fa44ec17710c9) (w 0x12b4336819504ee 0x2244336489f8586 0x2274400489f913e 0xb0c33684ad05c2)) (q (w 0x19b40ca82770a7e 0x211a29fc2c3095a 0x227c29f81c9039e 0xb7a29fc4ad0cda) (w 0x14a2448c2a31122 0x22761a083470ef6 0xa421c7c38f0881 0x9dc16f820b0c4e))) (q (q (w 0x211c151853f032a 0x12b433681c9039e 0xb440aa866a8c4f 0xb8417182a50546) (w 0x19b4256853f0c4e 0x6c01081ae8c4f 0x74c0e682d0908f 0x63c0c6884a913f)) (q (w 0xa640c488589097 0x20ca450c2010522 0x102c20f48a382da 0x229e0ad8426914b) (w 0x22a60ef81e505a1 0xe9a455c2a705b9 0xe92243c48708fa 0x22b62928107093a)))) (q (q (q (w 0x22be22482a908f5 0x22ba3ecc4810fb1 0x56c23748b187fe 0xf7c212842b08ea) (w 0x14943ec84e29167 0x17fc21581e3070e 0x14b41ef853106f2 0x78c45684c6916b)) (q (w 0x1f62456c3411152 0x9c429284e306fa 0x109c23a846f04da 0x14ac45a88b3115a) (w 0xf7c240852d08a2 0x22b613688aa8fb3 0xb42459c1e31155 0x5f23ecc8b10fb2))) (q (q (w 0xfcc4428049113e 0x14c438383ff07ea 0x22c63ec83df0252 0x14dc27180a50d19) (w 0x9a429082bb0a56 0x114c228844d047e 0x22d6224852308de 0xbba45bc3ff08f5)) (q (w 0x22d445cc3dd0a62 0x1f663ec88b105a2 0x18fa458c3dd05dd 0x22e43ec85310bfe) (w 0x22d6411819c8fb3 0x19b245cc2a9116d 0x22ee0fc820b0cde 0x124245ec35105dd))))))) (q (q (q (q (q (q (w 0xc7c19d48bf8816 0x1a9e35385649183 0x230e2c3837f09d1 0x13ca1f5c31107d5) (w 0x177a462c37b06fe 0x231646284fd06fa 0x231e2e4838109e1 0x23260e7825b05c5)) (q (w 0x231646288c70ba9 0x1772463c45f0c91 0xb72465c4fb06fa 0x6aa466c1c9055e) (w 0x4ec16848cf8082 0x117c36885ac91a3 0xdec29546d188a6 0x234e229845f0a72))) (q (q (w 0x9dc15f82bb0a5a 0x18de0bc86368577 0xb42467c8cf035d 0x14da46ac1e303ba) (w 0x5640d748d788aa 0x3943c648d982be 0x1cd617987348f1b 0x236e2bc82b50b41)) (q (w 0x18ac26381070a59 0x23760bb821a8c57 0x237e2c183430aed 0x15da470c4991149) (w 0x1dec40348e380b6 0xa7408082cc900f 0x1c1e1d8870691cb 0xeb2384c3b10e11)))) (q (q (q (w 0x14fc42743ad8762 0x201612e88048a7f 0x1fd2416c62b1059 0x3428e484f8212) (w 0x239e1a588208a3b 0x1fb2436c12f10d9 0xe743a247ed82da 0x1d16097885e873b)) (q (w 0x219a3d5c4990f55 0x1024412485f825a 0x1d062448740904b 0x20721cac3950eb5) (w 0x49c43d475b856e 0x15561cf8554903b 0x6722a8c4950aa1 0xad41234867856e))) (q (q (w 0x21ee24a83a6848f 0x188206cc39b01b1 0x125c2ab48e9856e 0x1bc001807091d7) (w 0x1c6161839c80df 0x20a23d5c3970f55 0x4bc4074397872e 0x20a610688ba901f)) (q (w 0x15422aac4090aa9 0x126c4744551820a 0xf3421f86dc9177 0x1ef621d87bc91d3) (w 0x1dc2420c5931081 0xc7c4094771880e 0x941e487fe91db 0x1ffe13b88508793))))) (q (q (q (q (w 0x23be12a82ad05b9 0x95416e48f19086 0x210a47ac84311e7 0xef247bc25b04aa) (w 0x95435748f987a2 0xed421348fb84b6 0x50c44048fd8766 0x23dc12d887911ff)) (q (w 0x9dc15e82bf0a62 0x203a43cc7ff0566 0x63e0c781850ca6 0x194e0a1813b0d39) (w 0x1b419b870907e5 0x81a480c8cf035e 0x1400d823d08b2 0x6bc03d8901040f))) (q (q (w 0xffc29884290ca6 0xaf443c82e305ba 0x9dc15f87ff0566 0x1ffa329c7ff08a6) (w 0xd0c3cc487988a6 0x240e22e87fe9203 0x14d429c86350a65 0x194c15d82bf0906)) (q (w 0x21fa31ac23f10f2 0xafc32985350576 0xb8c07184c70a5a 0xb4243fc2bf0566) (w 0x1f242964905855a 0x14d443f87fd0a52 0x123c24182e301c6 0xacc32982bb057e)))) (q (q (q (w 0x241231ac9030c6a 0xbcc319487f919a 0x8fc43f82dc8c67 0xacc3ff86350276) (w 0xaec2418467057e 0x14cc43c853907a6 0x14d43ff86350286 0x5f215dc2bf0ca6)) (q (w 0x18d61fa83f30092 0xaee13b82bb0579 0xb7a169c2d308f5 0x9dc15e465391f6) (w 0xaec0ea84c690f3 0xd241598879057e 0x13541a385bc90ff 0x1a403384b29207))) (q (q (w 0xafc43f852c920f 0x14cc35c853890ff 0x1234241845d08a6 0xaec0d987ff057e) (w 0xf4c2fb46b990fe 0x3440b47ff8bde 0x242632f85d890ff 0x1c005800d001d)) (q (w 0xc365490b8bd6 0x242648484d8921b 0xffc487c39107e5 0x108e21183f29223) (w 0x21e435c86910565 0x148a159c2bf0576 0xa6215dc2b30cd6 0xafe374803f11d2)))))) (q (q (q (q (q (w 0xacc29181d71155 0xb540bb88488d23 0x75c159852305ab 0x1e9447b46918d22) (w 0x75c47e862705c6 0x1a4615985230d22 0x165235cc13b0cd5 0x6bc2c681430e6a)) (q (w 0x2126159807b069e 0x212443cc3ff0851 0x75c2c8837d0216 0x2dc3d884eb0b1e) (w 0x2b404f80910126 0x1ec442840b78566 0x2de05b80930122 0x63a424c0910f61))) (q (q (w 0xb8429f88f704be 0x14fe0eb88fd05c6 0x6ac467816b0a81 0x23f415988f70462) (w 0x63a118c1d7108e 0x19bc0eb818f88a6 0x1a4429f80b70462 0x150411d88ce9227)) (q (w 0x14fc05b81d7108e 0x48248ac2b30d22 0xa8c421813b119e 0x8c43378913122a) (w 0x2dc0eb884711fa 0x812118c6910a7e 0x10c151829906b2 0x3f40d6879f0cde)))) (q (q (q (w 0x195405e80bb02ea 0x211c05b823110a2 0x1a4429f82c303ae 0x214407e88aa816f) (w 0x75c33540bb83ae 0x7437b423190a2 0x21440eb82310cd7 0x211e1a7810a8463)) (q (w 0x10ac40181591001 0xb0c02e807b112a 0x6ac11886910a7e 0x75c4288177035a) (w 0x6b415f81aa82b3 0xafe428817703ae 0x200c423869b1001 0x56415f889500da))) (q (q (w 0x8c40bb81ab035a 0xb0c0eb88510176 0x1b205dc6910a7e 0xa8c4214159807e) (w 0x8b41484231854a 0x6ac09d82310cde 0x8b605d81d711fa 0xa1c118813b0479)) (q (w 0x8b40b588f70cde 0x2ec05b81d711fa 0x4ec1568840816f 0x63c05b82b30176) (w 0x8cc05d81d70cde 0x61c407418f8176 0xfca116c8f711fe 0xffc118c429066e))))) (q (q (q (q (w 0x75c0d78709057f 0x1b403d8878866f 0x233c0d7866f040e 0x2dc0c7833703ae) (w 0x8b4348853f0176 0x63c0d580bb11fa 0x2de05d845303ae 0x63e46a82c50d5d)) (q (w 0x19b2116c0910525 0x12ca19bc0b708a6 0x8f229fc689058a 0x1a2600280910292) (w 0x14b4469876b0a51 0x220a348c2c5098e 0x9437186910d4e 0xcdc058823d003a))) (q (q (w 0xb7c07182dd03ce 0x1174344853f08be 0xa4c022812904aa 0xaf435288290546) (w 0xb7a29fc0b70cda 0x1a2616e81e70216 0x19b412a82bd0546 0x1bb229fc53f016e)) (q (w 0x78c0c7469183c6 0x63e29f80b703ba 0x19b447d82c505a1 0xaf229fc53f016e) (w 0xaf605b818f1156 0x207234dc44b0fb9 0x96c29f845d066e 0x2dc336818f057a)))) (q (q (q (w 0x63e401800e816f 0x1c005800d0239 0x7e428e42bd8762 0x1a437a833e866f) (w 0x9b40e782dc8a7f 0xf9c18886d48ddb 0x35442a82928dab 0x1dae0bb876e8deb)) (q (w 0xa9415181e105a1 0x6c2400c2df05c6 0x78419b480f80c2 0x804148481d83b6) (w 0x211e46283a29053 0xfd4450845d0db9 0xacc29181771096 0x215641284c69097))) (q (q (w 0x1cc2441c03f0965 0x1a1c0e985350366 0x200c483473187f6 0xacc29181770952) (w 0x12b409d87310a52 0x22e429a47318d0e 0x148c241846707a6 0x85c29c823f0566)) (q (w 0x14e41bf845d0a66 0x14ac07e84e308a6 0x148c0b582d108be 0x225625686870566) (w 0x96c0ad82bb0d0d 0x5c416842bb8466 0x148c15d889504aa 0xb6416a42bb8566))))))))) (q (q (q (q (q (q (q (q (w 0x148c256866d0c4e 0x219434342d58566 0xa9413a489584b6 0xa44431889505a2) (w 0xb54229822f0576 0x9d607e82b30a46 0xa940b8882910bd 0x131c32388988577)) (q (w 0x226c07188ab03aa 0x12b433686270176 0xacc291848f0906 0x1d5c29640bb84ea) (w 0x5040d842d58a6a 0x225644f81aa891f 0x2ea44cc0910531 0x7fc42b48a188a6))) (q (q (w 0xacc29180bb10af 0x23560ff82909173 0x1e2c15482ab11a1 0x234605d82b30a46) (w 0x744483801b02b1 0xaac3cf81b105a2 0xacc291878b0552 0x6c44141599172)) (q (w 0x23440ac823c9107 0x148c14c80bb04ea 0x1ba425441598566 0xf4c42a852891a3) (w 0x14cc48381b303a2 0x14d422e81b10356 0xaac19b813b112a 0x228429c84830a62)))) (q (q (q (w 0x56405d81f91172 0x5663c582b30a46 0xacc29180bb0d46 0x148c44f876e8f17) (w 0x2dc34381590566 0xf4c29a88558f16 0xa4244ac8a10a72 0x227e159852302b2)) (q (w 0x18a447bc3fb0835 0x123424188ab0366 0x56441488a104ea 0x1e2c15985230176) (w 0x149444a88550a6a 0x215613a82dc8f17 0x1e7c0e88731098d 0x14c4425833707ea))) (q (q (w 0x148c14a88b90176 0xb1c34381590566 0xee436e889f0f16 0x148c05d81591052) (w 0x117429941598566 0x1a1a0acc0bb02b2 0x564159852302ee 0x1b8c31985288e63)) (q (w 0x14cc0a4852b004a 0x7b403c845d08be 0xb7c0c181a302a6 0x56405d827505ba) (w 0x228409a8731016e 0x1cc41598523054e 0xacc15385228347 0x1b8c29446338e62))))) (q (q (q (q (w 0x78428f84c700aa 0x14cc05b8535039e 0x1cc444182dd08ba 0xa4c04884b30046) (w 0x8f415985230c66 0x9d40d1845f0a56 0x1cd429440558176 0x7b403f852d067a)) (q (w 0x1540bb8731016e 0x8c05884e306fe 0xb7c04888830966 0x14ac319829305ba) (w 0x27c33385330a72 0x8f422e845308be 0x9d415985230346 0x15639881590176))) (q (q (w 0x15414388550e61 0x2460ac82b30a46 0x107c44e83ef0c51 0x114c299853907a6) (w 0x6cc40e84c708ba 0x7fc14384b30122 0x14c402a820103f2 0xacc291848d0906)) (q (w 0x2dc29a81590176 0x42440040558e62 0x5640bd80548123 0x4fa02ac2b30a46) (w 0x101c29940b1839e 0x56603d806c8177 0x13920d1c2a90525 0x1c27a800b001a)))) (q (q (q (w 0x5ac401427589ea 0x340038118850f 0x2c003854489cb 0x6aa27ac5bf001a) (w 0x4dc2bb451f827a 0x19f421846338b82 0x19f608c86ee8ccf 0xaf4006800b000e)) (q (w 0x1e0445b83b70892 0x19f2398c2dd03ba 0x19f615682af057a 0x4dc3ec80510d31) (w 0x75c26b8503081e 0x17840d981e705ae 0x113c00384d791fa 0xabc15684530fce))) (q (q (w 0x2f406045038e62 0x79c16b80350716 0xecc47e809d08de 0x19f400582ed076e) (w 0xabc156845308a2 0x3201ac5030e62 0x113c3f3803509ae 0x1cc415682af08a6)) (q (w 0x2f623886aa806b 0xf7c16bc1e31109 0xb4c2134035806a 0xd4236846b07fe) (w 0xb4e153847a806b 0x13c21c5c8fd1085 0x1942235c0ab0142 0x11b6005800d000e)))))) (q (q (q (q (q (w 0x13ac29180a30b1d 0x13a4051857889af 0x175c236446b88d6 0x3400384b488db) (w 0xb7a281c5e10016 0x3441d4651855a 0x161c09b85f08cfb 0x1cc624084908d57)) (q (w 0x15c23c0c34f0855 0x115c22c858f0156 0x1f9e1cf83328f17 0x103c179805b0665) (w 0x20ee15982829003 0x66a425c17110dd 0xbcc3f3485582ca 0x12dc08a83bc90df))) (q (q (w 0x220e02d85bc877b 0x2256208805b0d31 0x15244ec40f0921 0xb1402a489f8572) (w 0x22e636c863e9143 0x16a23e0c6d90f81 0x7aa2fdc70d0bf6 0x75417041eb82b6)) (q (w 0x241e0ed82e091ff 0x244e179840d0661 0x44a48ac0510a55 0xee0cd819f0076) (w 0x1292089c0d70c91 0x2302121c24b0486 0x16ec26984a580ca 0x245e1a083430692)))) (q (q (q (w 0x1a5a48cc1790359 0x19c0d6469780ba 0x247618f877a9237 0xb2a366c44d0d99) (w 0x7342a4491f8566 0xacc248492183a6 0x249615987309247 0x13c2493c0f70b91)) (q (w 0x3ac286492982d2 0x134c073850c9257 0xacc366492d83aa 0x2a6054849e925f) (w 0x221224fc92f0b41 0x19c424f43d987b2 0x125c375449f889a 0x10b42d082b30d8a))) (q (q (w 0x19c62bc858f0366 0x24be2a48447116d 0x127e286829d093d 0xbba48bc9170749) (w 0x24ce1ff89318f6a 0x127c2d049358b9a 0x19c42c789350ba2 0x19c624d82ce893f)) (q (w 0x248a472c49d11c9 0x11c4141493588e2 0x7dc24f85d28507 0x172224fc5790b1e) (w 0xa0c2e94937893a 0xacc1658659089a 0x143449b80cf0b42 0x1432141c52b0b42))))) (q (q (q (q (w 0x127c2d08283053a 0x168429589270b1e 0x127e23889248507 0x186205ec2b30179) (w 0xd5c19d493788e2 0x191c2e4433b8c02 0x124c0ea84d30902 0x24b42ea81d70ba2)) (q (w 0x102420e43578a56 0xd5e1ab8282925b 0x24c249cc1611109 0x120448b493b8b9a) (w 0x17542e4892b092a 0xd5c23c893b0ba2 0x211e2408846922f 0x24ee2ea85c9092a))) (q (q (w 0x17423bbc4050eed 0x152426987770c8e 0x24ec132826b0212 0x24ac48b82e105ba) (w 0x125424083570506 0x174a1abc5d50b92 0xd5c295464788e2 0x118c20386bc86af)) (q (w 0x1b0235ec0350ba2 0x126435e892308e2 0x12042e480350ba2 0xd5e2c7828306ae) (w 0x152235ec44d0ba5 0xacc44e4777855e 0x245e1598224913b 0x7dc140c2b30501)))) (q (q (q (w 0x24ee0f387809257 0xb7a054c0a70151 0x11c435e493d84ce 0x1dde15687768d7b) (w 0x10442e887c10b75 0xd5c2b185cd0816 0xacc44e85cf0922 0x12041ab85630b1e)) (q (w 0x1f062e485d5092a 0x17340db89330ba1 0x15c29541b78366 0x17441ff869c913b) (w 0x22740f9814f0376 0x66c00881b3036e 0x17342e585b10342 0x4dc1dc82b30a8e))) (q (q (w 0xf4c16b85d08023 0x1ddc497414f87a2 0x53e1e9814f0ba2 0x53c2e881dd1109) (w 0x8a20a7c3d107a6 0x4609b82b30022 0x6dc0f980590a55 0x16c40d0819b113a)) (q (w 0x92c15985470b96 0x9f400881370baa 0x163c1ab8563090a 0x4dc48b40118af2) (w 0x163c1ab85630af2 0xef2008c7c10022 0x66c0db81bb8486 0x4dc15985470b96))))))) (q (q (q (q (q (q (w 0x6dc0b381ba836f 0x172c09b814f0022 0xd5c2b185790a8e 0x174c24285d50506) (w 0x1acc2c787c108e2 0x463e0858f08e2 0x102c24089230b1d 0x174424c83570ac6)) (q (w 0x17241418011006a 0x16402b8000829f 0x4435e814e80af 0x11ac29540118b1e) (w 0x53e374881280b3 0x59e0c1818d07ed 0x1d8a0dbc40f0f41 0x1c2434581bb87fe))) (q (q (w 0x11ea0f9c01108ba 0x74c49c42438426 0x90e10b82428497 0xacc0f987a10d8d) (w 0x127424082210b1e 0x16842e880110b92 0x1b1c49b85ce83e7 0x8842c782b308ba)) (q (w 0x442e4849d0902 0x1bca0f9c1f30b42 0xacc30c427d86a2 0xb5e493852a8507) (w 0x16821abc04302cd 0x1ddc48342d785ae 0x7cc12a825b0a92 0x7843bb43bd8022)))) (q (q (q (w 0x7cc1de82df05c6 0x1a2e1248504877b 0x161235ec1bd0dd5 0x4cc29c46f38266) (w 0xd0404247638b0e 0xb9417483688f83 0x14d422a80ba913b 0x245e03386e68177)) (q (w 0x1a02304c2f30c11 0x5dc407492388aa 0x249e03481b0901f 0x1c2497c4110b79) (w 0xd0c26d4937809e 0x1702268c87709a2 0x24fe2088877881e 0x1d4e248875310ed))) (q (q (w 0x13a243bc8e30a41 0x13b23d7c6d30f5e 0x138a369c6d30e22 0x1c461b0846b014a) (w 0x209a419c1711065 0x4ec0d748e38146 0x2c272494183a2 0x250e099857a89cb)) (q (w 0x136a2a5c40f0a95 0xdec32f494587fe 0x252632f85f2928f 0x19f2310c2490c41) (w 0x1c42b9467d8bd2 0x6fc3c2494b906e 0x104420585c28f0b 0x253e0998582929b))))) (q (q (q (q (w 0xf624a5c94b0a49 0x6fc41b495183ca 0x172424e85a092a7 0xefe17983be92ab) (w 0x219a4abc0cf01b9 0xae4167495982ca 0x68a4adc0f7093a 0x15124aec00b066e)) (q (w 0x17124afc0d701aa 0x1aac44a496188e2 0x188624b862092c7 0x186a016c02d0181) (w 0x41c2624965826e 0xdec23349678202 0x14624b4c49d0492 0x9242e3468b8d16))) (q (q (w 0x3425f496b8aee 0xb3225fc00b000e 0x1e8429b496d856e 0x1c00684bc92df) (w 0x3ac28449718016 0x25d6238858892e7 0x141a4bbc18309c9 0x2ac115497981d6)) (q (w 0x25f6157869a92f7 0x25fe15782ad0579 0x131607580f50989 0x7b23fcc2ad0ff1) (w 0x1dca4c0c129025a 0x3fc26347738212 0x16c29140ff898a 0x206c2cb49838b1a)))) (q (q (q (w 0x261623885369037 0x15524c3c0eb0e9d 0x251c2954555863a 0x251e29a8539098e) (w 0x143a35bc6b707f1 0x208c06e498981ce 0x263619281209317 0x14b24c7c2a5120d)) (q (w 0x77416e49918266 0x3dc07884ec9327 0x3dc08284e2932b 0x3c407584e0932f) (w 0x138c07d84fe89c3 0xffc3c344e189c2 0x25c62f289709333 0x238c2c689870a15))) (q (q (w 0x17b24cdc0a31142 0x1f242e8499d85e6 0x13943be499f8b76 0x268e33083371343) (w 0x19324d2c3d30b4d 0x76c16d464d84b6 0x26a618f87e2934f 0x180a4d5c8a10921)) (q (w 0x238c2e249ad88ba 0x238c2c649af81e2 0x25f2471c9ab08e2 0xffc31a497d825a) (w 0x11744be86dd0c6b 0x266e078899a9363 0xc7c3f186e91219 0xd840ca845d0e12)))))) (q (q (q (q (q (w 0xa4a4cdc99b1367 0x3c410087438e86 0x95434449b5854e 0x25f419b829109ca) (w 0x1a261538661006a 0x198442f83370e85 0x26d40788453054e 0x23023a1c99b1142)) (q (w 0x7b403c899b80fe 0x139412a88f305be 0x114c384885f07f2 0x23ce1538661063e) (w 0x18d44d7894d11c5 0x1c244d980f1032a 0x1d0c09388a108b2 0x26be0f0810a91c7))) (q (q (w 0x238c15388ab05be 0x1d0e05f874304b6 0x238e2e2834509b9 0x1b1c2c781b70b9d) (w 0x1d0c450822108be 0x114c2ea41b788ba 0xfe24d9c38108be 0xabc4c949b582f6)) (q (w 0x1a2412d88b29327 0x1c244be86350d13 0xd405f819508b2 0x1f9615787e49167) (w 0x117c4cf444b8896 0x26e63d085f6936f 0x1d0c07889b3136d 0x78447949b79166)))) (q (q (q (w 0x654455865f09a6 0x96c2a449bb8ba2 0x114c42f89bb04aa 0x11644db89b308be) (w 0x3c43a188b3036e 0x1d0e3e48528836f 0x103c291845912dd 0x1f2622e85331142)) (q (w 0x23cc3a1485f836e 0x22ac32f84c703c2 0x14d415382df01c6 0x2fc42f84590d12) (w 0x6dc46981b7032a 0x96c15d82d08d13 0x217c344825504be 0x6340f641b7836e))) (q (q (w 0x146402889568d13 0x26c23a1c59b09be 0x217e01a819508b2 0x116427d8471117d) (w 0x217c27c84eb1142 0x24343f1485f836e 0x22ce22e831f08be 0x244a316c3430c59)) (q (w 0x78425f48bf8686 0xb8c3978511055a 0x38c07584c505be 0xd43b98742898b) (w 0x16c45f472f84ba 0x1d0e2f985ef0b8a 0x16542c68983117d 0x1d0e3a184710b2e))))) (q (q (q (q (w 0x166a3b9c6470b1d 0x1cbc30184531372 0x217c22c845d1142 0x180c4d5472f832a) (w 0x174c31685c4917f 0x163a316c4710be6 0x22fa316c62d0e86 0x1ba43f14743832a)) (q (w 0x1d0c31688b3063e 0x118c0ca89b108be 0x116422e86dd0e5e 0x1f2442f825d098a) (w 0x18b60848768898b 0x269a25fc511097d 0x244414946e9854a 0x19843ef872f866e))) (q (q (w 0xe441fb4743854e 0x7b434481830f96 0x116422e86dd0e86 0x1a2626288ab032a) (w 0xfe4065831f1315 0xb7c07188a10f96 0x228445a4769854e 0x1f7e30284da8f93)) (q (w 0x1f7c20e8341100d 0x5941f7817b0f92 0x114c31483fb0ed2 0x116422e86dd0c06) (w 0x654344812903c6 0xa9c45581b31142 0x23cc2774689898a 0x102c0b2819d00b6)))) (q (q (q (w 0x207427c84590efa 0x1a2408481e703c2 0x65445582df0366 0xa9c33081b71142) (w 0xaec13a4689898a 0x95412e825f04b6 0x1a2626281b70d12 0x1d0a048c25d0121)) (q (w 0x22ac22e81e30dba 0x114c22f89468ed3 0x116404880ff0ed2 0x131434484e304ba) (w 0xdf42e84091836e 0x197c2cb41b789f2 0x6460c8804c86fb 0x1c42262c1950bf5))) (q (q (w 0xacc14245fb8442 0x1a261cd8912850b 0x25f21ccc399130d 0x4b42254711806a) (w 0x81e00e82068897 0x1e32116c0930459 0xe6c400478d8586 0x1c8624987208737)) (q (w 0x1a72304c40d0c11 0x4b434d469d91fa 0x1e1620887848d37 0x152a35ec2b70d79) (w 0x10341df454b8582 0x18861608620877f 0x672232c49508c9 0xedc45c47c98822)))))))) (q (q (q (q (q (q (q (w 0x1bae15a86ea8fbf 0x209a3f1c2c10341 0xb04115439f873e 0x201e1c882949003) (w 0x1c82346c2b30d19 0x126c3c24721880e 0x1af624b86bc8f0b 0x1baa40ec2b311c9)) (q (w 0xb141cf4497892e 0x209e02187928dd7 0xfd414883b50a39 0x139414846a58d4a) (w 0x1d1647e822f0e8a 0x26820c3c18709c9 0x102c49a485f8a3a 0x22d612a86509167))) (q (q (w 0x96c12a82d90e89 0x14b23a2c2a70ed2 0x182c47b48b98122 0x6cc4c085db0c52) (w 0x42c12e88ab0ed2 0x1da61538091032a 0x16f4391807b0dc5 0x28c1b382f105e6)) (q (w 0x1da408488c509e6 0x172445c845d0bb2 0x1e842c847698122 0x228404885dd0ed2) (w 0x22e623884cc8ed3 0x11c427548bf89ba 0x180a489c4fb11cb 0x1d160ca845d0e8a)))) (q (q (q (w 0x1d1422e89b10c05 0x114c22c81950ed2 0x1da612a888e8e8b 0x242a447c40b033d) (w 0x19f24a3c2a50546 0x16424abc2a50546 0x2442ee85db1166 0x22ce3a282df054e)) (q (w 0x100c0c383370ef9 0x127a4b7c6610c52 0x17742ed85910816 0x244459825b12de) (w 0x21024c3c745116a 0xa9c157867d126a 0x22cc12d89ad130e 0x22ce3a288b5032a))) (q (q (w 0x193433d809108d9 0x114c3a288b3116a 0x1d161a386888123 0x24244ec89d0b61) (w 0x5dc352409188b2 0x133432f85908d4b 0x1642459c2b30b2e 0x22cc49ac58f06f6)) (q (w 0x10342e148b38566 0x1aba2fec5fd0bda 0x1abe33382a3054a 0x261e2ec840d0b79) (w 0x3fc26a89890a59 0x194e357865281ff 0x194c0eb87250715 0xdec2ec438b8c9a))))) (q (q (q (q (w 0x1abe072850e8ca7 0x1baa302c1c10c09 0x1cd42b24989813e 0x15824c5c5630d4e) (w 0x139c051898b11e6 0x132408481e100aa 0x158c07185650cbe 0x1a9c2b585690862)) (q (w 0x24422588fb05ba 0x25ba264c45f054e 0x13243b482df04b6 0x1d0a264c459054e) (w 0x1b7434d89a304aa 0x132422c82a70d22 0x1a940e786b88993 0x132436e82a70896))) (q (q (w 0x75c43688f48993 0x116426444e78d22 0x199c22f80908993 0x22cc2cd40918992) (w 0x11c44a445698566 0x101c2ca437d86fa 0x101c2ec46a58b2e 0x38c2b446a78bb6)) (q (w 0x242c1bd846c8e87 0x250442047698a92 0xb742c682ad00ca 0x164426b81d50e6a) (w 0xacc3a1858f0b2a 0x267c2e444d7918a 0x1d0e4c285228b1f 0x244c05187750d3d)))) (q (q (q (w 0x2104238867c8eeb 0x17bc23885949167 0x1ff43ba858e91e7 0x23143a188b30276) (w 0xb74156849103aa 0x135c071810b03aa 0x135e26480910896 0x163e2c884710bb9)) (q (w 0x12fa1bec8bf06fa 0x1ddc16882750982 0x19416e8941055a 0x23b213ac10b03aa) (w 0x9d435244c1809e 0x112c26484d70bfa 0x22cc14142758122 0x21044b885030507))) (q (q (w 0x132413a825504b6 0x15a424842758896 0x132407182750212 0x1dd6238859689af) (w 0xdf426b47778be6 0x132407182750212 0xcee18f833a86fb 0x1bf226bc4071211)) (q (w 0xfe41f9833b034a 0x1b741be85fd063e 0x9d4084825d0122 0x17441bd85da84bb) (w 0x11c42cd433b8bea 0x24d237ec5f706fb 0x163c37e837b0c8e 0x173c32985f08c8f)))))) (q (q (q (q (q (w 0xcec3238491080e 0x9d4084856904ba 0x166a12ec0e30992 0x116412e4275926a) (w 0x15a60e782e284bb 0x140c26482831081 0x24432b88c912e2 0x117c22c825d116a)) (q (w 0x21e4118815884bb 0x1a7c467820707fe 0x139c36e825b0276 0x23bc22c88430716) (w 0x6540eb886d11fa 0x1174264825d0122 0x5660b584e48123 0x81e2fa84070be1))) (q (q (w 0x1a22118c05d1231 0x94c45d425d8686 0x26544cb85248507 0x132632f84ce8717) (w 0x1a1a0a4c1570291 0x254c0d044e78122 0x3543d846538336 0x101c25a47fd83fe)) (q (w 0x227c2d444b5897a 0x232607b85349083 0x1622467c1771031 0x117c0f948f5913e) (w 0xaac4ae48fb86f6 0x246606b8909852a 0x1d9e1c5876709d9 0x245c25080471211)))) (q (q (q (w 0x214a49ac59f00ce 0x250606a82990346 0x24d23b3c0910ecd 0x16842a1873502ea) (w 0x169404f80b5015a 0x4ec48c40b58b4e 0x132248cc1750b4a 0x5d448c81b100ba)) (q (w 0x8f409d89408993 0x2d4264854303fe 0x2d6048876701fa 0x1b4405a80eb00a9) (w 0x139c44f80910a12 0x2104159809111ea 0x1f441fb40b58122 0x24240b7895c8993))) (q (q (w 0x139e36883a282df 0x139c3b3c9730a49 0x1f463cb84e78122 0x1e4a420c9590531) (w 0x242600488f5864a 0x117c48447658eca 0x7fc08c490988b2 0x170248cc2950526)) (q (w 0x1be448c4935863e 0x10c427381bf1212 0x3544634941816a 0x1f441bd894101ae) (w 0x3dc08084fe8fa3 0x139e27387d109ff 0x170c03987c10f31 0xb343868701063e))))) (q (q (q (q (w 0x1c243b68149009a 0x13e413080ad047a 0xa6c15584e50aa2 0x246414c81a30676) (w 0x242425e81ff08be 0x2442d480b50862 0x12f2039c4e70bca 0x1cc06b80ad81aa)) (q (w 0x139c2d488c909ce 0x17c3aa40738122 0x115c3d085aa8293 0x16241d1837b03e6) (w 0x139e4b0858c84c3 0x1e5a386c8fb0745 0x244130875591f6 0x1ce03980b50c06))) (q (q (w 0x1cc130c4ff0ecd 0x116445940738122 0x4960908123024a 0x1d9e23884590b55) (w 0x5ba365c6cb0bf9 0x23441fa813b076a 0xa6410086dd02ea 0x1d9c2c4420182ea)) (q (w 0x1db622c87428ecf 0x1c323acc1790eb1 0x80603980910402 0x1b2e01f845f0d95) (w 0x1e7c0d988f707ed 0x114023800907a6 0x1b2e03982010d96 0x169c3cf86830f71)))) (q (q (q (w 0x11406b86cb0b2a 0x1cc04880090402 0x1a0e05a84908403 0x1b2e0bb81ff0531) (w 0xc7c409806509ad 0x135e20385e10bfa 0x105e1d38417059d 0x12d436588fb09ad)) (q (w 0x80403980910d06 0x46c08c829889af 0xd243ce4683824a 0xfcc03283fb117e) (w 0x1b74242831f0942 0x1e76238858c8f2f 0x1e5e3cb890109cd 0x1b2c0f9837b08b2))) (q (q (w 0x11642f747a187a6 0x1b2c3dcc59508e2 0x135c341845f0f42 0x135e10080730122) (w 0x80406a84b50921 0x169a341c4d7016a 0x24405a86190eaa 0x105c24840b58d06)) (q (w 0xfe418f895e882f 0x19241bd81771202 0x49622f8125023a 0xf4c22c845f0f2d) (w 0x49406a87b911f6 0x24410084d7016a 0x1ce048826100e6 0x1cc1d1845f0675))))))) (q (q (q (q (q (q (w 0x24403985a91192 0x124415c853880e7 0x17c420380910b5a 0x15ba05ac0730bea) (w 0x71c0df84df0462 0x166c28c881d0366 0x15ba092c5ad0eca 0x246414d86cb0f7e)) (q (w 0x2d4092800f0912 0x1cc2fa80910b5a 0xc7c3d585c68403 0x80437e835d0726) (w 0x1cc2fa8125001e 0x49622f80b50122 0x1cc06a80d7001d 0x116437e4125824a))) (q (q (w 0x2d603980b5024a 0x16b405a80f70a71 0xa62039c09100e6 0x2d636581770236) (w 0x18d437781850d35 0x74c09d81aa824b 0x1bbc0c286348403 0xae600487928463)) (q (w 0x1d2c48c40498092 0x1b2c47a80b48677 0x2464024829489af 0x104449a83f28093) (w 0x10c424883ff081e 0x1b7403980910d0e 0x15be23c89308923 0x1246248845f09ad)))) (q (q (q (w 0x18662ca840d0b19 0x124624880910e19 0x1242341c8610b3d 0x6cc420449188b2) (w 0x17342dd805b0ade 0xe8c1bd86d111a6 0x1c7c18f80490f2a 0x2441c986ef08be)) (q (w 0x10c403986dd090a 0x190a024c4910912 0x1b740398049071a 0x12636e8073024a) (w 0x117c26b86470745 0xc6a024c4910092 0xce2248c3e10e66 0x116402444d78db2))) (q (q (w 0x11c01f84a08093 0x1b4636e89108943 0x12622c804900e6 0x122039c34f0291) (w 0x138a024c09104c2 0x5620a4c5350506 0x5660d781b102b6 0x219a386c03f1219)) (q (w 0xed421247338366 0xc8415c43b38766 0x1d5622786dc8e97 0xc6a02cc5fb00b1) (w 0x16411445fb87ca 0x1e4e0ee84e48ecb 0x1e562c189650bd9 0xa4c0d182ab09c9))))) (q (q (q (q (w 0x18fc09286ef07c2 0x62c026479785da 0x15aa041c083010e 0x5d43f7418b8f2a) (w 0x1e562f282ee8ad7 0x2723d0c3030dc5 0x1ee606180c9042a 0x3e627580f90a0d)) (q (w 0xe8a369c6d30ae5 0x120442e43a38902 0x167c20685a68f83 0x15a613585688fa3) (w 0x14b242ec1b311f9 0x9842d1850f01d2 0x36e24080da917f 0x247a463c3ff0f69))) (q (q (w 0xd0c29a48c9853a 0x12742d448d18a52 0x12542e348d38932 0x125448548f58b7a) (w 0x78c0ee88f788da 0x188e31185a891f7 0x132a3dfc2b70f7d 0x1d72480c4d9026e)) (q (w 0x120406e475d8902 0x24260b287c881bb 0xe9248fc82310cd 0x1d7426643a58902) (w 0x24c606580dc8ebb 0xb2c0d9829b0edd 0x1d4e2408752926b 0x21524a0c0f30e99)))) (q (q (q (w 0x4dc2c148558366 0x12043c649498bda 0x18e624086388f1b 0x176a49ac935059d) (w 0x1e4a4a9c5150202 0x1984177479383c6 0x7f40e7851c92b3 0x19840bb877d0ede)) (q (w 0x120406f495d854e 0xd8e240836281bf 0x3821d3c481074d 0x12041d040e18902) (w 0xd9e24083668743 0xd921b4c48106d1 0x120419743658902 0xcc62408330865f))) (q (q (w 0x1852199c4810665 0x120432f46158902 0x1d3e240874e8cbf 0x21ea218c4810861) (w 0x1204333487b8902 0x1d7e240875e8ccf 0x24244ec4811139 0x120402440918902)) (q (w 0x105e24084168093 0x8dc08d801b0361 0x6c247448183fe 0x126401a85f2891f) (w 0x258606780dc92bf 0x16623580590a41 0x11ae47e81d70861 0x20024b2c2f106cd)))))) (q (q (q (q (q (w 0xc741974801826e 0x25ce00e814a92df 0x134a4c2c05101bd 0x28430a4915922a) (w 0x71e0e386449317 0x37a4cac0cb01b5 0x13c30a4997809e 0x268645d856c933f)) (q (w 0x17124d1c74d0b89 0x43404049a7872e 0x26ae1a083a48103 0xe9a40ec81d0a2d) (w 0xd041d049ad8682 0x26ce20587309363 0x19f24dbc1e10cf9 0xb8c4dcc26b04ca))) (q (q (w 0x14dc07585169377 0xb6016867c937b 0x17724dbc9b705c5 0x17a417749bd937a) (w 0x1f9e02d87e6937f 0xb1418e87ad07ed 0x1024197841d07f6 0xc261878308865f)) (q (w 0xc3e450840b0c09 0x181624a895f0bed 0x16a2450c04f0665 0x50425447458e8a) (w 0x8fc241887c92bf 0xbc411a802690fb 0x167c378803706ce 0x32c06a80d90a86)))) (q (q (q (w 0x76426780ed0d6a 0x21f40d881af02ea 0x12b409482590b5a 0xacc2c486870b4e) (w 0x149407e84ed0146 0xacc2c485a502b2 0x9640ac40378d0e 0x169401b837f0b5a)) (q (w 0x12b434382b30b12 0x226201bc0fd09da 0x117443040d983fe 0x8d6341836682b3) (w 0x150c0ff80d90479 0x1a1c09d8927122e 0x9661598589095a 0x56426783470661))) (q (q (w 0x13c0e885a90b3e 0x12a435c820104b2 0xacc2c4848d02ee 0x117c25686870276) (w 0xd5c0d84159895a 0x5d411b83370356 0xacc06b858884b3 0x5be2d284ad02de)) (q (w 0xcc6159858902b2 0x1840e68745099d 0x214c0d881ab009e 0x7fc19b811b0b42) (w 0x169411e845f03f2 0xacc2c4833102b2 0x12b4343845d0b4e 0x5043fe854282b3))))) (q (q (q (q (w 0xacc2c4833102b2 0x12a20acc4ad0d0e 0x150c0a0801b8036 0x162434384ad0ffa) (w 0xcc40ac83478566 0x19c11d81b082b3 0xacc2c4834702ea 0x5642cf84ad0d0e)) (q (w 0x46c11c89268477 0x35408b423983fe 0x8f414c8141068f 0xcc40ac859f0472) (w 0xacc2c486870476 0xacc2c48177095a 0x1242d141598d0e 0x16b422e8483000a))) (q (q (w 0x8d211cc4ad08a6 0xdfc11c854300d2 0x16842d680a3006e 0x117422f84530466) (w 0x13b425686870a4a 0xa6201bc15901fa 0xdc0ba803f045e 0x162425681590d0e)) (q (w 0x21d40b740a38566 0x1a1c01b81750146 0xde159858902b2 0x14e2051c0430571) (w 0x1c43f40fd8fb2 0x5663f6800b8016 0x11b20b7c4830ebd 0x168a117c263093a)))) (q (q (q (w 0x8ce46985db0936 0x4c4095812f045d 0x9c413484e4845f 0x8e643187d2846b) (w 0x15ca11dc1f70a99 0x239a15cc57b093a 0x8bc198c2ef07fe 0xbba1abc6770466)) (q (w 0x12742de437f8f9a 0x1b4a1abc3570b3e 0x2ac0b744ad8f5e 0x135424e84ce82df) (w 0x1ae61ee842a8d0f 0x8cc33b822f06fd 0xae40b7895486ff 0x193c33b845308a2))) (q (q (w 0xbbc1bf83510d0e 0x8be119822f117e 0x8ce1c580ef0b45 0x372117c22f06ad) (w 0x8bc39842b980a2 0xcc61d9833086af 0x26aa1bfc89f006d 0xe2e117834f105a)) (q (w 0xd2c1c585d705dd 0x229c23743318662 0x184c218434b87be 0x24fc45185608717) (w 0x193e0e6884c8c27 0x1cc233bc5bf05dd 0x114c2bb859f056a 0x11ba343c22f0662)))))))))) (q (q (q (q (w 0x13d4177824307ba 0xd2e1ff85bf0696 0x13d41ef81d31109 0x1c1c309834b0892) (w 0xcc4343893f0ac2 0x18cc0cd434b889e 0x6cc2c681770ac2 0x17140b288c708e2)) (q (w 0xad422686ef0cee 0x1c1c242859f0aee 0xd2c227833108a6 0x158431986308663) (w 0x114c1fa816502ee 0x122419885c30b3e 0x1714238858d090a 0xe441fc434b889a))) (q (q (w 0x91a309c29507bf 0x184c2c6424781de 0x11e422685c508e2 0x114c319434b8696) (w 0x5dc2b081bf0336 0x11c42c6834b02ca 0x170c2cf844d0b8a 0x1c1c24284890662)) (q (w 0x25ac2cf419b889e 0x10a61a784288697 0x4fc1e287a90a91 0x15860bb89210356) (w 0x14aa1dec0e30779 0x143413584f101ca 0x14ac072850c8cef 0xa8c16f826509e2)))) (q (q (q (w 0xb8a072c0e3077a 0x3942a481e10cee 0xb5c07183bd131e 0x1434073852a81cb) (w 0x372072c0e509a6 0x14ac07282d7809e 0x8bc1d143bd8196 0x19de1a483a489e3)) (q (w 0x5ac15281c90edd 0xa8c15285488d0f 0x6b44b981aa854b 0x1d160df82468da7) (w 0xa960f082a505bd 0x22ea3d4c6591175 0xa843df47af81ca 0x15e24c8057023e))) (q (q (w 0x15c06680a701b5 0x14343d782450482 0x16c42a385cb0b42 0x14ac2bc888b01ca) (w 0xa9417140578ac6 0x13c4cd88aa814f 0x15c053805b0b76 0x158c008852b122a)) (q (w 0x6fc2a540578b92 0x3362b185790b42 0x172408489290a55 0x15e400880cd014e) (w 0x4dc02b872900ae 0x158c205888b0af2 0xaf 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,1116972981198831736),(8,117660227911766),(13,842269348727021703),(22,40212879281571180919325734689263722610),(26,16712081601),(27,12885426239),(29,737845511161783546451987890214),(36,74961887142613322904313953),(42,516126),(43,64684320570952583238967382),(44,117659959230487),(55,113261375783055),(56,391843406298734606),(57,132505043869835),(64,58034933280043013632000136),(65,7674566190327676354696),(72,136352395354240),(81,1089988770118361227),(83,64684652634869408860348502),(84,117570471175457090184601610),(86,8855279413732316332144),(88,1040437628540108969),(90,6899906538516784431238),(91,16174817343),(93,133606769811486),(94,517946946456313882),(108,842273747041968275),(109,279240771163602966),(110,279240771163602958),(111,279240771163570190),(112,279240221072211982),(114,14362001441),(124,837753097937174561),(126,132502694854686),(127,1179681),(137,7896048721899956518998),(138,23757471843),(139,91819019944070),(140,94018043199622),(141,98416089710726),(142,124804368777350),(144,92918531571846),(145,95117554827398),(146,9150675064176080535726),(153,391843406298734618),(156,10847144907794660253702),(159,1040428282691272873),(163,1035927981531660455),(164,72541157532047450380173342),(165,1035927981128999046),(166,1035927981531652230),(167,1026944973747601547),(172,8892357563210836279438),(179,13557440685),(180,436879402505281550),(183,38991067771855225626026001),(190,837765199746654346),(195,1067478468093370536),(197,594280738807008908822534692914),(199,74960337634145321691955320),(200,15905955978),(205,9187451439489452302414),(209,102816485359770),(219,8855401009271242760281),(221,16175087823),(225,123616834470152191827386402),(227,38689795484595755224915985),(245,8855301948225745174700),(249,117660630597718),(250,74960522106096258303393944),(256,1085468127255675049),(258,1089971177462849682),(259,1117024664419237999),(269,134702725243050),(275,35365323348697714247786518),(278,103366643605651),(279,1572993),(280,1085491767695327406),(281,864774693553692697),(282,9187505471138766872729),(284,8929070911222122463402),(285,4243142982560129671199),(289,15839207605),(291,4722659247085215539225),(293,132503567720617),(299,972895730300797075),(300,564557181948514960797456326795),(302,4169428084752130891790),(304,12885696545),(305,864790096045736000),(314,1117010367815032890),(318,1085497268072161425),(320,549472143847866410),(321,4464621008332886638617),(322,549471593488007194),(323,846779546028318867),(331,1067455927970775194),(345,516155),(348,2287607951916737445905),(349,1116998823010820269),(350,124806650757288),(351,1085491768903205007),(360,98967590600734),(361,134156257861819),(362,1080923291176787998),(363,644048833722179610),(386,1049465171377447046),(388,14564319433),(391,508932599234945041),(394,16175104217),(406,4169428084752130891850),(407,316946805163296326203885215758),(408,1121528812863488078),(409,495439394686681102),(411,8412557571359201657000),(413,6936818045462168944774),(419,842264949942206598),(421,9150512907648506642489),(427,105561304449086),(428,133605092835482),(433,48384350765126),(434,48384350765078),(435,48384350666774),(436,47834259308566),(441,118211057238167),(446,1116994970424639603),(447,1572927),(451,136904500256921),(452,136355616858326),(453,105565331505198),(455,1099011914909237403),(458,436896997308817433),(459,508960090113040416),(460,436881601528569878),(461,3800421135787424604191),(462,3210012722241076453390),(463,2914864812663677116438),(464,70375254458448),(465,70375254458400),(466,70375254392864),(467,576514084523606048),(469,544999333096251417),(470,1859799),(471,508960089509019662),(473,16175112400),(478,963855542005710910),(479,3837386685927263756335),(484,128106460790951),(492,132506654736553),(495,15167996059),(498,1117024664621465768),(499,1080992019110232232),(500,8597119600884155211944),(501,1117024664621293736),(504,1022428728394137754),(510,32946918275615548856664098),(523,2596450520792732915868402887098400),(529,1085491769037635761),(532,1085497266461343889),(536,11677450286),(539,4501523521823851372599),(549,136355683770541),(562,544999333096521784),(565,1085493417230188590),(566,98967590600800),(569,213863266926650),(576,56524034381555443589898378),(579,553996086386753568),(581,125358755668167),(583,824254950485975175),(584,72845750562080487002939537),(587,544971292731113504),(591,70376462598203),(592,8486466158036507517062),(593,14315123789751604543522),(594,114363102257297),(595,217711557623866),(596,102816082608270),(597,11031603344631304355874),(598,1116998272919207993),(600,3252579),(601,80273610948638),(602,8855473063568490938479),(604,33249260347934903160397866),(605,1089951383434608754),(606,1080944184179867760),(607,98967590600732),(608,15302516751),(610,1080969473349263407),(612,111063225155738),(616,1080977169931051089),(619,1085492868415045830),(624,10201341985),(626,1026919682631098536),(627,1089984372004577358),(632,105559626547232),(634,927840490828922958),(639,6510092321),(640,3579024168757156331537),(641,1035926881885814886),(654,1026919683100868776),(655,792729753094529159),(669,1103488024195801248),(671,932356185352691847),(672,837749804301860922),(673,864771402066083904),(674,927821796849270862),(676,963869287847886934),(677,463901001410535438),(678,391843957598208031),(680,4464548950739855573017),(682,914292852065034257),(683,596758433233332586776451547168),(685,869297543158374545),(686,1022377595532795942),(688,596756922777421719937029103702),(692,869290946692645017),(693,69520134529876093897367686),(695,132506453516464),(711,133053390217312),(764,1026938926433648782),(765,5030631862445675805811126671048840),(766,131956832059503),(767,15302598865),(768,113813011112078),(769,131956831797359),(770,1089977221353717857),(771,252231819058208793),(772,3800470679781707800623),(773,1117019159009239136),(774,1117019161626460249),(775,783720353071489158),(776,125358889951385),(777,124257431937194),(778,292751570045681678),(779,1080943081916342302),(780,1035941176476033082),(781,544971292731129894),(782,752161617890566242),(783,125358353014929),(784,4464621008333423632416),(785,1080969471201878075),(786,4722911482202741727288),(787,102816552321087),(788,1117025764334076084),(789,9664208929),(790,869295894494912657),(791,1094477525801844870),(792,34156212980577554080808998),(793,8486430115490425069607),(794,1085491767493902508),(795,129754184671371),(796,2287643980713756401678),(797,869297544836251801),(798,16375980203),(799,16175136976),(800,13623738396),(801,16175087818),(802,4722659249833994616863),(803,9150675049329988690009),(804,963850593868234838),(805,4722659249834732945440),(806,1085473625350676640),(807,1085470876840091821),(808,106115221594272),(809,510089328794377766164209418278),(810,819735405792378934),(811,106114617548960),(812,9150548936445525671993),(813,1117010367546597430),(814,1116998272918749241),(815,508960090112655377),(816,1876156),(817,131955220668446),(818,8412683686993449918611),(819,12483674158),(820,106115422896282),(821,842269899086946439),(822,12215238719),(823,1085473625686343855),(824,4169256928722756698144),(825,16644055070),(826,16644964481),(827,576522881220214801),(828,136351656714294),(829,132504104575136),(830,1089970077414260850),(831,1040432130981970062),(832,126457662529566),(833,8486466157489234174016),(834,1089973372055986237),(835,106115422871725),(836,463918595744325646),(837,1116992767508553756),(838,517946396499173398),(839,1466517),(840,1085473625686335657),(841,103915594293390),(842,136354877939814),(843,842269899086766219),(844,4058499894839288782862),(845,1117025764669620397),(846,9150670557827942449320),(847,869295345141883022),(848,126456320278555),(849,846779546565255338),(850,1080990366889271354),(851,131956831281248),(852,13557538989),(853,9150620988537844391975),(854,1035929631336022183),(855,52778772979737),(856,968387732895285383),(857,7651246166),(858,102816753819802),(859,68311761788262374055395342),(860,1121528812326690992),(861,136354944974934),(862,4464404830053214715921),(863,16710942806),(864,16711041110),(865,136355750281302),(866,8053997654),(867,7651115062),(868,4464503913093844484121),(869,842273747377537171),(870,40379641283045987030056183532391727136),(871,6530723898583773839392),(872,133057082081435),(873,8486322025807343861928),(874,8855486620551492485288),(875,4722911482202070376473),(876,132506453680335),(877,33249260347934903093248014),(878,16242229475),(879,15167873163),(880,15167496235),(881,13893157006),(882,1085497266394235024),(883,96218677321870),(884,7121285486748886106257),(885,355810211233259542),(886,1121502422705234089),(887,16175087786),(888,1085481323139809415),(889,73146727214986083770294298),(890,111063292403859),(891,102816149790862),(892,6973445756352802979872),(893,8855405543113480077454),(894,1117025760978100344),(895,864757652734271518),(896,15168258237),(897,8744333213820420489264),(898,118211057508499),(899,2040035),(900,1859767),(901,14094557338),(902,1035945575932190859),(903,475421568671978078040807538768),(904,133057081778349),(905,1040449725315760270),(906,1085485721589465289),(907,8855301946026721869968),(908,74962293209726508034818248),(909,15168258157),(910,833200019615399958),(911,14094393483),(912,544997684567400496),(913,13960339654),(914,106115020226720),(915,34156212967058508257304590),(917,1094477526070542490),(918,869297544030929050),(919,596756016046046427227618640040),(920,70376932360254),(921,6530642833789474390030),(922,3800466176732373311510),(923,4722659249284238778385),(924,553978492321464352),(925,553996086319251481),(926,6715263390866586460175),(927,6715398548333900587023),(928,553960348433203222),(929,133053390217246),(930,38689795484593007452479513),(931,4464404833902378024992),(932,1085497268139204777),(933,1089988771460898955),(934,2914864804417272758289),(935,265729972281516054),(936,4464621029226963197977),(937,8486430085806564032559),(938,16712089827),(939,508966138500882511),(940,15168037003),(941,4169459592354651783182),(942,460557220002388177728395755551),(943,2914864804417272725521),(944,106115422855322),(945,9150404781668655431706),(946,64684246648806723102892070),(947,864793395318448192),(948,9150548929847785488473),(949,103366643810479),(950,102266863312926),(951,846779546095444138),(952,544997684231815238),(953,1089988770051088470),(954,1080966173405634672),(955,1090003063702249584),(956,4464621031976145264719),(957,114363102478471),(958,106115422896298),(959,133604220297363),(960,1085495067438088337),(961,8486466158589753508040),(962,4169450602749730758703),(963,1085497268072095913),(964,68311761869355209122971728),(965,1094476967924981783),(966,247715023881977881),(967,1094477525197996179),(968,1089975025887764626),(969,8892357570357997478059),(970,16107765872),(971,5030636817530747886153929346891930),(972,4722803380417381130272),(973,3578947591070816616470),(974,927843786075037774),(975,792729753094414482),(976,127007485706375),(977,133606502006965),(978,1085473625619144864),(979,698105774689484831),(980,5030567478077582873195647062106144),(981,62128917176352),(982,6309281903255759478798),(983,7895715417588943487023),(984,102816284008602),(985,132506990485703),(986,132506990485680),(987,74054676273597726984421512),(988,7969714099905612628104),(989,433330398336668531378723717152),(990,16645005491),(991,4722875425365692899360),(992,576514083919233041),(993,8929066404872709161106),(994,111613048217778),(995,111612981059762),(996,2914864813214439653390),(997,106115422830746),(999,7489887057315329925199),(1000,1035941176878686272),(1001,8929070911221921120426),(1002,851283146058317978),(1003,7084346957107501006992),(1004,136905372303390),(1005,102816485294234),(1006,134156593365165),(1007,134706349539535),(1008,8486479672687237652682),(1009,4058531420036948869134),(1010,16376144045),(1011,4058639521273291857951),(1012,927841586246377526),(1013,103366643802266),(1015,8486322025257252274310),(1016,896312544523829383),(1017,1085463728604979342),(1018,869287647553724561),(1019,819708462119526429),(1020,106115020095641),(1021,819708462119526425),(1023,9150675058121249792105),(1024,463901001544753174),(1025,103366643761299),(1026,869296444452053046),(1027,111613048217770),(1028,968388282986668167),(1029,1085481323207401670),(1030,1103514961828012178),(1031,842269348726972551),(1032,98416425255046),(1033,125358218756238),(1034,752135226322731030),(1035,788210208669253766),(1036,15168299178),(1037,8855274904080005603375),(1038,8928737595363619725360),(1039,1035927976296177703),(1040,1121528814205796553),(1041,113259361722383),(1042,4722875446807444717585),(1043,8929188004809816531083),(1044,1094478076094898346),(1045,34156212980569307139530766),(1046,12886081569),(1047,113262180548635),(1048,131953878499355),(1049,132506319282349),(1050,7600923311624432263215),(1051,927847080649941007),(1052,8929021365024385925136),(1053,549472143847866394),(1054,8412584591307564245127),(1055,68915892971992665942253714),(1056,463043377573797680209449050126),(1057,8412526042313250930856),(1058,846779546699489450),(1059,9150548914451669327904),(1060,842270998598443155),(1061,15168135341),(1063,106114214731921),(1064,12483739711),(1066,6530917578106762289190),(1067,102816619511955),(1068,842269899086971035),(1069,842270998665748650),(1070,16175112241),(1071,8412584595156056244392),(1073,102816753819818),(1074,101716571013289),(1075,4058576456583313965070),(1076,8929066404873380405418),(1077,1117025760575856811),(1078,1117025214175502509),(1079,33249260460538089728892942),(1080,15168037037),(1081,842269349196808334),(1083,927841582420713487),(1084,16174940336),(1085,544988887132012576),(1088,96768768712870),(1089,927794302950825999),(1090,16175136944),(1091,100067235856447),(1092,1080963977804906559),(1093,963870387493060671),(1094,136905507045564),(1095,4169243410226689130510),(1096,869297544567840928),(1097,564558995484809328130700501135),(1098,355810761995763743),(1099,124258371461295),(1101,131953610063935),(1102,14361845782),(1104,644075225155715142),(1106,4722875446807511826479),(1108,1085466478122246174),(1109,106115422945456),(1110,1121502422638133417),(1111,136905036882101),(1112,136905372803300),(1113,8929061900173704495227),(1114,106115154485408),(1115,16376537276),(1116,837748703783444496),(1117,508942495779250208),(1118,132506453680273),(1119,1572897),(1120,13960339598),(1121,9150404799260976144438),(1122,136353804386393),(1123,16174882992),(1124,4722659249284775673885),(1125,1089954680358510679),(1126,106115221545133),(1127,124258707005615),(1128,1080977166776803358),(1130,846779546565165203),(1131,15503081502),(1132,128104850071694),(1133,963875885588070463),(1134,134702725243055),(1135,8855364996965891448886),(1136,4169432588351288246319),(1137,8929151952371149709393),(1138,837753101829955608),(1140,15235178663),(1141,596758433233301061579059953696),(1142,15302516878),(1143,106115154485424),(1144,68915892985501815422681256),(1145,1089997566144110694),(1146,136353267327054),(1147,1116991675178483841),(1148,1049399193229869094),(1149,9150670534185087017089),(1150,16175112368),(1151,869298093920878737),(1152,8486322008206566809616),(1153,927820695659610193),(1154,869298643475431454),(1155,869298093786661009),(1156,6309142291667310993422),(1157,1116991675178483832),(1158,1035945575932084363),(1159,15839543451),(1160,16175087771),(1161,1089973374606598168),(1162,963849490866233359),(1163,932341341543014539),(1164,6936818045460759527558),(1165,932341891634380939),(1166,13960339591),(1167,62264992867878327208501290),(1168,8892294512816187367510),(1169,133604488110110),(1170,70376932360251),(1171,932341341542989959),(1173,4501523500931586908202),(1174,4722875449006535335984),(1175,113257147531311),(1176,698092029250625550),(1177,16175104176),(1178,463042471469809844390505938976),(1179,644062579161038879),(1180,132503567728809),(1181,1085495067438227601),(1182,1121502422705283232),(1183,126457662529583),(1184,2914878331708829286417),(1185,6715047236225407901722),(1186,130301792485392),(1187,9150454359204419666040),(1188,8855473083357954695207),(1189,62266764079580672197779488),(1190,131955220668463),(1191,72542264296171569928200218),(1192,132506654679185),(1193,131948912058401),(1195,8929093430319905046642),(1196,1638588),(1197,436884901741330463),(1198,1094480824873902252),(1199,842273747377438855),(1200,2287661995112265916430),(1201,614087779435331775747003375647),(1202,109407313256470),(1203,79171347292193),(1204,4464580493531110973495),(1205,9150512902143969075257),(1206,4722659249833994739744),(1207,914291202865094670),(1208,1080962878159519856),(1210,864793391291850816),(1211,1026919682966642856),(1212,837722860897443871),(1213,3210012722242284470303),(1214,1117025764669661357),(1215,124807523311784),(1216,1080963428250927248),(1217,927843781712404495),(1218,2287607951916737413137),(1219,126457662529632),(1220,680086977596620831),(1221,2398324445156013711374),(1222,111611772813446),(1223,869297544030847121),(1224,432393396674625562),(1225,132504104665261),(1226,698092029250625558),(1227,644048833722179606),(1228,132506654875817),(1230,8855473044873370263623),(1231,644050482989621270),(1232,73146432067095200283426848),(1233,599225242899971096030614863889),(1234,8486367031562886520896),(1235,73147612658715919842476064),(1236,1017927327722881162),(1238,941322697374892064),(1239,869292046204280984),(1240,114907555831896),(1241,576527830096527407),(1242,124258371461259),(1243,599221316474133020535635976306),(1244,8929093428119875035250),(1245,73147133322625620112515186),(1246,16241279009),(1247,16241983602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c4c087ad0fa5 0x134c48a81c11156 0x158c205888b0826 0x15c2e7801108aa) (w 0x16c46085ba819b 0x1fc03c80e501be 0x42402c80a71156 0x222c00880cd014e)) (q (w 0x1852053c52b0ac6 0x26410240cd80b2 0x39422787a8823f 0x173c2b180a70b42) (w 0xc0c324405780ae 0x8fc3d78562814f 0x4244c742a580ae 0x21ac11c450d8c76))) (q (q (w 0x134c48a87268a8f 0x4dc3b2840b0a1a 0x222c2bc84550b9e 0x168402b823f0ac6) (w 0x29a286c011054a 0xc7c37184610dea 0x13c02d85bb0e96 0x39406f85630022)) (q (w 0x1684153850d1116 0x29e02c8011054a 0x9b4133817109c9 0x143411c85cd014e) (w 0xa942d082a700ae 0x151c31d40a78022 0x1434053826f04ca 0xa942d082a700ae)))) (q (q (q (w 0x223411c40578022 0x14aa053c183031a 0x5dc49a405780ae 0xfd2286c0e5054b) (w 0xaa440345478e0e 0x12a40d681530a92 0x440bb870707f2 0x13c1d785c88b97)) (q (w 0x1c1c1fc831d0b96 0x15c0bb85470806 0x20622e5c0110cb2 0x4402b81770e0e) (w 0x172e32c85cb0b76 0x1432324c145124d 0x8bc46d85a10b96 0x2572286c01100ae))) (q (q (w 0x143402b85cb8d0e 0xb0c29547278022 0x12a40a281128e53 0xef40bb87eb1006) (w 0xf7a089c7eb0e52 0xa9c3f581130dba 0x15e428681770e4e 0x11ea02bc01100ae)) (q (w 0x1bba089c2a90436 0x90c31443bd82ee 0x14361c3846e87bf 0x15c2e883bd0021) (w 0x75c24b85a08e4f 0x17442bc80e50366 0x216a24bc5d500ae 0x113c24b876f041a))))) (q (q (q (q (w 0x15c2e886dd0ac2 0x125e008872702ee 0x6cc11782cd0b41 0x1f4c1ec87870536) (w 0x39408988690a92 0x4436e84971116 0x158602b85d107fe 0xbbc45e81e9118d)) (q (w 0x152422486590aae 0x8bc44585cd01ca 0x17441ff847b0b42 0x113c31441e980ae) (w 0x1be436e812907fe 0x6cc2d0822f01ca 0x152415481e88df3 0x1be41ec41e98022))) (q (q (w 0x174424b888b03d2 0x15840b886dd00ae 0x1d3429543d98022 0x173407286d90b76) (w 0x15841e184248ac3 0x79c0d184d30196 0xf7c31488ab0422 0xf6401a82a705a6)) (q (w 0x125c445801107fe 0xf6636e80570ba2 0x134a2b0c2490e8d 0x1f0426946f98d7a) (w 0xc7c2dd88bd0b92 0x173407283ff07e6 0x1c9e1ec80570ba2 0xbbc1c882110f2d)))) (q (q (q (w 0x15240f488af05a6 0x18fc0b883f302be 0x173437783ff10f2 0xf6424b80570ba2) (w 0x14321ecc7270022 0x108622488af0842 0x125e43c88550ddd 0x1722393c3ff0485)) (q (w 0x174401a85d5092a 0xf661ec822f00ae 0x44153893905b9 0x152402b85d103c6) (w 0x77422a869c8e53 0xd41ec8127080a 0xb4a3a3c0570ba2 0x1d1c394844707fe))) (q (q (w 0x441ec80570ba2 0x111c490876a8e53 0x174400883d9116e 0x394366474780ae) (w 0x168446d822f07b2 0x1b363a3829b0e52 0x3942ab88bd0df1 0x22f421545578b9a)) (q (w 0x1af416784d30366 0xbbc1f085cd01ca 0x1b1412485630b9a 0x8bc46d85a1085a) (w 0x15c2e883d90e52 0x39636685490af2 0x1ca4072812903d1 0x19642ab40e58d9a)))))) (q (q (q (q (q (w 0x193c44685630baa 0x15e407282ab080a 0x441ec80570ba2 0x1ca42d088db045e) (w 0x15e20787308023 0x25da072c40f0971 0x56e17082df02b6 0xc120f4c22f074d)) (q (w 0x10343984305878e 0xf6606e8534878f 0x200c1f0c0d70979 0x2b225cc1410676) (w 0x50419d84b902ea 0xaa41558970815b 0x6c2056c13b015a 0x2b422c845f104e))) (q (q (w 0x25c219dc1750012 0x84c0d588650312 0x134e422823c8973 0x21ba2abc4530121) (w 0xc7429a85c30bfa 0x5dc1fc804f00d2 0x158e36e85ed0952 0x17422bcc0f30599)) (q (w 0x116422e845f0ac6 0xcec0ff84bd015a 0x8f425c84d28677 0x2b60bb80ad0676) (w 0x6c4247803f0979 0x5041f0423d815a 0x2b406c8299047a 0x14d40798644847b)))) (q (q (q (w 0x20fc26d822f0b52 0x6ac240805d0366 0x8f40fc82370362 0x2b406c85e50536) (w 0x6c401f848081b3 0x3641488295046e 0x1462056c177015a 0x1c206cc5ad01d2)) (q (w 0x3a62c28537137a 0x8de21d84770525 0x4fa11ec2fd079d 0xfb43be42fd83a6) (w 0xcee21c843f05a6 0x17ba1f0c3150661 0xdec1d1405780ae 0x10fe40e85dc8877))) (q (q (w 0x2ac240c45b0ba5 0xc8c0bc83f8891f 0xc8e242819c82f3 0x16c19182790c95) (w 0xb0c02a427988fa 0xf601e804c8647 0x53a25cc70307e5 0x1c42e9414f863e)) (q (w 0x1e342c244d386b6 0x7740f1867c8ac7 0x19161bd83968b9b 0xe9a327c02b018d) (w 0x57c31f46598c8e 0x23c06346bd90f2 0x9c4228835f012a 0x1802019c033070e))))) (q (q (q (q (w 0x16c197408f863e 0x54c254409588fa 0x17ba197c177035a 0x82c0ad46cd891e) (w 0x24c442046f985be 0x1c0e0df84850912 0x1b5e23e842f0dad 0x143613484490a19)) (q (w 0x1ca6244847d059d 0x71a044c1090111 0x37a0e3c49b01e6 0x73428e4747858a) (w 0x7e410081ab0e9b 0x14d424c852c8ecb 0x1e1e30187308edf 0x1e5e29a81bf0a49))) (q (q (w 0x1cc43d4c2b7006d 0x6dc2ed47ad845e 0x1ebe41a85c2836f 0x176a3e6c05b0a65) (w 0xfd2268c4d11206 0xd447a47ed82ee 0x11433f84a08ffb 0x207603386548943)) (q (w 0xfe4403c2a7100d 0x5dc3be88e9104f 0x200c40e483586fe 0x20d40bb89270362) (w 0xb142ac837f054e 0x15dc16182b30ae2 0xdfc2ab80550586 0x207639880558906)))) (q (q (q (w 0x19d241ac8311075 0x155a41dc55708a6 0x22d447b48418cea 0x193601a864d0cf6) (w 0xd422c87090249 0x155a422c83b0cf7 0x25f22abc83b0ffa 0x97c12d884308b2)) (q (w 0x9560eb88fd04aa 0x95447e88cd11e1 0x1b7415f425583ae 0x117412a869f08b2) (w 0x20ec422855703ae 0x198436e872e84ab 0xa9c22e87110d22 0x95622c883b04aa))) (q (q (w 0x171a12dc37b074d 0xae426e425f8506 0xa2e14588588507 0x21a22abc35b0cc9) (w 0x35c25d472f825a 0x18a43db847a9077 0x35441d47b787be 0x61e1da81869077)) (q (w 0xb6a422c37b08c9 0xdfa16dc1e104d6 0x8ba05bc89b016e 0xd419846058c0a) (w 0x213601a822e8663 0x8ba05fc0bf0465 0x42416d42338ffa 0x1efe24d87be85b7))))))) (q (q (q (q (q (q (w 0x19da072c2c101c9 0x10443f346778932 0x1ff615989608fcf 0x122326c64d045d) (w 0x3bc4c54049892a 0xade15b863090a7 0x6721d9c3b30e31 0x103c36d4631858a)) (q (w 0xb1616289848db7 0x1d1213cc2b304f1 0xd41f0449b8936 0x29e0c480a687c3) (w 0x1432019c12b0065 0xfc250450d8262 0x1c6624984668943 0xe7a329c7a90ca5))) (q (q (w 0x127420b439f8586 0x1262318048882f 0x1b6a15bc40b056d 0xc250449d8582) (w 0x194e20586528943 0x1082248c3510921 0x994003442184d2 0x16c218400784d6)) (q (w 0x8de11b844084d7 0xa9c149833b071d 0x48606a8120871f 0x1d8a220c1330b0d) (w 0xaa415e46db908a 0x1bfc29047458556 0x160c1cb857a8dff 0x6f402886308ec7)))) (q (q (q (w 0x202630f88088f53 0xd4a42ac69108d9 0x1a7c35e88c700f6 0x75c43688ef1086) (w 0x193422e82550652 0x17ac33d82558122 0x116436881a286a7 0xaec48583370c9b)) (q (w 0x11741a982a70d22 0x19ea1a9c8410bd6 0x12542eb825504ee 0x1a46420809106a6) (w 0x1a442c881f90c99 0xd4c048849508ba 0xaec42a464d9082 0x21040488495054e))) (q (q (w 0x95433d864d06a6 0x210404884950bae 0x198442f409186a6 0x114c0484255854e) (w 0x13ca0f4c1e90123 0x1b4a15dc4e10d5e 0x1eac2cf435382da 0x14004806c8c9b)) (q (w 0x1a4605086ea8cf7 0x17d234fc6ff0a71 0x1abe2c185a90492 0x14e427187510a69) (w 0x14b429985210da3 0x5260a485388dff 0xdfc420c09110a1 0xdfc34f867090a3))))) (q (q (q (q (w 0x220c29646718a4a 0x170c12f84ee90ab 0x19c60df867084bf 0x16c2e1485b8a6a) (w 0x74c3a6485f8a6a 0x171c20685f08e9b 0xd7e1af839290c3 0x61e1f9818707f1)) (q (w 0x169a1abc03706ad 0x108a434c5a9080e 0x26742e14335866a 0xd9c05289128847) (w 0x1612052c379070e 0x294435c57108e2 0xc7c27382f3014b 0x23cc22984510022))) (q (q (w 0x4bc459486f889e 0x29443ac1310256 0x114c228801105e6 0x1f82052c44f11e6) (w 0x21bc228844f0bfe 0x29427347e190ea 0x1fe42c440a58fc2 0x141c07d81011226)) (q (w 0x3ee07189bd08e2 0xc2c3d5872309cd 0x1cec48943118622 0x1ddc188846f04d2) (w 0x112443a82ef116e 0x3ec2288773014a 0xcc418f86d484d3 0x113c09480a509ce)))) (q (q (q (w 0x12dc0e182cc8623 0x122423e83bb022a 0x179c2d582f3090a 0x10cc1dd41c38aa6) (w 0x244c063809f06d2 0xf9c18c81c3072a 0xc4417988b10eee 0x864109846f07a2)) (q (w 0x3ec134829b055a 0x8240948875090a 0x294229886b0892 0x11443b9844f11e6) (w 0x21d417740fb8b1e 0x11a431e83f48387 0xf8c36e88b30806 0x70e07d81c307b6))) (q (q (w 0x23cc3b987cf030d 0x139c227870708a2 0x84e07d858f0eee 0x5b410987551351) (w 0x5ce07d88b302e6 0x139c18e832d0b1d 0x11c42d54213863e 0x5cc2a342698b12)) (q (w 0x3ee07d88b30806 0x3e64de847101f1 0x163c228873b0ee5 0x9b4489826901f2) (w 0xfca07cc0fb04e2 0x23cc3b984750426 0x11bc227870708a2 0x2943bb81c301f2)))))) (q (q (q (q (q (w 0x163c4b383a4814b 0xbbc4108341117a 0x29401a83ff04d2 0x42052c47d10ea) (w 0x167a07cc1f30122 0x29207dc5a90686 0xf4c38c40a5889a 0x70e20385e082e7)) (q (w 0x30e06482150185 0x167a01ec03d010d 0x56a043c50b053a 0x326149829503fa) (w 0x1ae20f9c22706c9 0x15ea109c2ef0db2 0xc2417742159322 0x9a631f85a8844f))) (q (q (w 0x1054398842f0c0d 0x119c1e8863f0b52 0xe0401b822f0756 0xe0411783a70682) (w 0x15cc2d684ed017e 0xeb41fc40bf895a 0x1a0c1ff827c84e3 0xca41d783330b52)) (q (w 0xd8411787c1099e 0x11642b94309890a 0x149402780710623 0xc42196c4570b42) (w 0xc461bd83670156 0x1684188844d0b59 0x20b403186830b46 0xcb422a84570a4a)))) (q (q (q (w 0xcb631787b08623 0x1ff2199c7fd0b11 0xd962848525117e 0x1cac2b988bf00e1) (w 0x13c02083650b12 0x98418440418a4a 0xc741ab85a305de 0x1c2c1c9859f0fa2)) (q (w 0x13c020854306ba 0x1061dc83110b4a 0x149402788bf0665 0xfc2a180d50a12) (w 0x169a020c3110082 0x1682020c04108aa 0x9a2020c04108ae 0xf02130c3d107a6))) (q (q (w 0x1d5a134c137081e 0x125c2d486530dc2 0xeb401b85a304c2 0x4dc20784510b5a) (w 0x117c2b9845b0b4e 0x59432942618b3e 0x8bc20c83fb07ea 0x169c09b840f075a)) (q (w 0xc2622f857308b6 0x1bbc0b288370341 0xeb401b83090b52 0x116c2d38137081e) (w 0x9841a0845f0ae6 0x6cc41b87c884c3 0x16a4377888502ca 0xdc13083d107a6))))) (q (q (q (q (w 0x169c22885ad075a 0x1ada130c59f08b6 0x103c1d68037063e 0x15cc22d85a7026e) (w 0xc26130804f08be 0xc242d2831f0bf1 0x18c371426184c2 0xbba184c0910a86)) (q (w 0xc2417c80910b4a 0x21ea17cc0910a86 0x1c2419a430986f6 0x1b8c181873110d2) (w 0x8bc19480551182 0x150c0348141035e 0xc0e04887670122 0xc0e18187091351))) (q (q (w 0x1492188c06912bd 0xd7c065882d0572 0xc44218831f08b2 0x133c2a1832900aa) (w 0xbe604882f90606 0xfec117870f1289 0xfcc1fc81650f52 0xca402a84310dba)) (q (w 0xc0e18f877b0682 0xc0c20782b909b1 0x32c19480550862 0xc0e18f835f0c56) (w 0x103c36c84b90a69 0xc0c2638533037a 0x117436e83f3076a 0x10c418f877b0682)))) (q (q (q (w 0x24411780550622 0xbe6194845905f2 0x1b741f983b51025 0x18c22c831f08ba) (w 0xbe6002800305f2 0x14d2181c37b06c5 0x1762188c4db00a2 0x96e2e785f104b6)) (q (w 0x2382199c091117d 0x191c0f44335837e 0x117c2c7833308a6 0x7a648e834108b2) (w 0x7a60f4845f05f1 0x4721abc45f0e95 0x1c021b1c3f910ae 0xd5c48c83658e12))) (q (q (w 0xda622c81e9063e 0xd8c1b480d50231 0x7a422c831f06ae 0x191c4d8872286af) (w 0x163c024845b05ee 0x8bc43a86fd05de 0xd5c05281e90122 0x19c2b541e988b2)) (q (w 0x4a438b43578006 0xda60b2828486c7 0x15ec27986c90bbd 0xeee033800e8757) (w 0xb4c31482110f8d 0x23621edc3ff054e 0x21e4442869d00f6 0xf6c0be81d70dca)))))))) (q (q (q (q (q (q (q (w 0x1bbc1f98325063e 0x116c228844b07fe 0x92c34e43e7875a 0xf6c0be81d705c6) (w 0xffc37783f3064a 0xeb422d84510896 0xd243c4417d87ce 0xc7c1d785c487b7)) (q (w 0x121423e83db063a 0xb7c10c867c875f 0x27c4dc884f018a 0x3160b480df09f6) (w 0x5a4062861109f5 0x1b1c4de84890bd2 0x116c3ff83af09ba 0x5f42f98361075a))) (q (q (w 0x13ea062c4510896 0x137406281090ea2 0x5f42f987ff075e 0x116c35986c708a2) (w 0x3161d683610d8a 0xdfc04883230b09 0x5a4302873082d3 0xf6e0b487308433)) (q (w 0x5a406f854b0d99 0x70402880910b0a 0x137429b856d0383 0x1bac2e243e781c6) (w 0x2ac0be85d2882b 0x14dc0488585082a 0x264385441581c6 0x17cc20a80970833)))) (q (q (q (w 0x13ea1f3c56d07ce 0xb8c11f89b90c0e 0x7042f985cd0f4a 0x7064de80910b0a) (w 0x70220ac7611371 0x7c42b684dd07ce 0xb20e0c1fb0a6e 0xb608484150dd2)) (q (w 0x5a438e86e9136d 0x2442c284fb0142 0x1bac38585c487cf 0x161427d80a10ada) (w 0xb41f380e30122 0x7ec04c808d0382 0x14dc0f880970126 0x16c47685c4805b))) (q (q (w 0x7062f48747009e 0x15b405082df01c6 0x82c3c885370b0a 0xf9e048802d040a) (w 0x5f42e980ab0381 0x1f0c0b2830f0be6 0x2442c2810909ba 0x13ec16f89bd0a6e)) (q (w 0x82c3c8856d07ce 0x706048802d040a 0x158a1f3c44f0bdd 0x42414144158122) (w 0x5a416f841509f6 0x82c3c885370ada 0x32c048802d040a 0xb64de81c10a2e))))) (q (q (q (q (w 0x26e416f862d12ad 0xae20e0c109131e 0x70426e428381ce 0x145c2b681690506) (w 0x3a424e86b28507 0x137402880910b0a 0x15b40e0829902ca 0x14dc01682830196)) (q (w 0x16140b48638805b 0xb429b84fb0122 0x70649e815a805b 0x1772016c9bd0059) (w 0x17a447642838c0a 0x14dc02d82b98b8a 0xb62b6802d009e 0x10561c089bd072d))) (q (q (w 0x26f42cc87fd0a2d 0x15b4016853700b6 0x10ce0a789a8885f 0x5a42f484c101bd) (w 0x161429b80a1137a 0x119e21785c50122 0x1c9417086a90579 0xf2c371872300fa)) (q (w 0xc7c219884f0dba 0x171401685e90212 0x1f623384fb085e 0x15e2b6816900ad) (w 0x14dc028839d0d65 0x2442c2856d02d2 0xee403e84dd137a 0xdec2fb405180ae)))) (q (q (q (w 0x26b439140578d66 0xeb41e585dd0c8e 0x14405284330dba 0x17144de802d0bd2) (w 0x2682016c283085e 0xb42d58253020a 0x1f611783da80a3 0x1544221829b116d)) (q (w 0xe0402885f308ca 0x16ac27d816904a6 0x4142784051805a 0x1b02082c02d0b56) (w 0x17dc27d81051196 0x103c1f3405180a2 0x94e016807c820b 0x252028c0510bb9))) (q (q (w 0x16ac0df85dd0686 0x1c2a04ac56d005a 0xa0e41d84bb09a6 0x10cc36e848f0731) (w 0x16142ee85e90b32 0xf6e04a85c503d2 0xa0a1f3c0950571 0xf9c027806300be)) (q (w 0x17140f4858507b6 0x1cc428b89bd012a 0x8bc2b681690816 0x8bc21d405f805a) (w 0x174c2ee802d137a 0x4142b6406388b6 0x25403185f6812b 0x2562b6840f0bde)))))) (q (q (q (q (q (w 0xc7c03186dd0c85 0x1eda031c05f0be6 0x25dc1d983190552 0xffc31f81250dde) (w 0x17a443c86bd062a 0x17cc36e846300a2 0x17144de898900be 0x15b2082c56d00c6)) (q (w 0x26f403185c50dd6 0x161405586b280c7 0xee4031828388ba 0x17a445e4063820a) (w 0x18e02f85f300c6 0x24c4082c96f0725 0x77c210867c862b 0xd042f488790d7a))) (q (q (w 0x15b40b4805b062a 0x25412980a5137a 0x17cc03185f700a2 0x20ec385405180be) (w 0x1442e2834f123a 0x17dc052805f0be6 0x14604a825300c6 0x247402784d30975)) (q (w 0x26f41a780731182 0x18c2fb84530b0a 0x146028805f0be6 0x17dc22980e90d89) (w 0x1442e2805b00c6 0x8bc1d240518ada 0xb601689bd0bba 0x1cdc28b405f8682)))) (q (q (q (w 0x183c1ff83f680c7 0x238c460831f123a 0x177433b85f3005a 0x17c02884dd137a) (w 0x10542fb402d8a6e 0xdec2404051814a 0x11fc4de83a700bf 0x101c2f7844f0bee)) (q (w 0xbdc17740738be6 0xd2426e8065067a 0x17142f480730682 0x17cc20385ef0812) (w 0xe8a039c5dd005a 0x177402f85dd137a 0x17cc22785f70926 0x128c1ea841a80bf))) (q (q (w 0x145c1fd829f0542 0x1dac3f684730366 0x179c2a9868504ee 0x25623e802d0536) (w 0x3a60bb8807112d 0x14c2e2831f0df5 0x31441c81d5009e 0x13ec4dc85dd05ba)) (q (w 0x9ec28b84610f1a 0x16140748599014a 0xa6c04a85ab0122 0x17bc03985370be6) (w 0xb402f86dd10e2 0x2563a885f680bf 0x1f20efc32707f9 0x16aa02fc05f00e6))))) (q (q (q (q (w 0x244039c32f133e 0x17a43d887c304b2 0xb40ba8009013e 0x5d616685aa80fb) (w 0x212200dc0210035 0xb400d84bb1022 0x8403e85368043 0x12a41e686dc80fb)) (q (w 0x8403e803f0dbe 0x5d2010c9bd005a 0x36a03ec1b303ae 0xd4a129c169091e) (w 0x5a403e4259824e 0x17a4499407d805a 0x75c21f85aa853f 0xa86016829f0366))) (q (q (w 0xa840b4805f0599 0x17e0d985ab045e 0xa842f986770bb9 0xb402f82c71072) (w 0x17bc052809480bf 0x265c37b40958b0a 0xc660b485008543 0xb40e581d10cf9)) (q (w 0xee422780568397 0x5040a1804880af 0x6bc1e4833c8287 0x1c8c182842a864f) (w 0x17a40be853f0db2 0x1daa0bec31f005a 0x1962182c02d054e 0xcf60528605137a)))) (q (q (q (w 0x13ec25d83070aad 0xeb404a8759137e 0x17a41a0833d08b6 0x256016831f0a7e) (w 0x14dc1a480c50679 0x129446084dd009e 0x5f42f98305012a 0x121a04ac091005a)) (q (w 0xc141a180a50c8e 0x2542e289bd0be6 0x14dc02983ae818b 0x13ec4dd810909ba) (w 0x1acc02883ad07a6 0x2941b0844b0bee 0xa7c2f98305018a 0x14610c80950b8a))) (q (q (w 0x26f446482490d8d 0x145c2fb83610c0a 0x16ac10c8599014a 0x47c385409580a2) (w 0x47a0bec1e9018b 0x17141a1810508be 0x13c3d8820d02fa 0x1dac37b817710b2)) (q (w 0x2560168219012a 0x25604a829f0be5 0x9242c281e9134d 0xa7c2f989bd0e72) (w 0x17dc02885ab0d0a 0x86404a80a50c8e 0x14dc05582a080a3 0x7425d86cb0b0a))))))) (q (q (q (q (q (q (w 0x5dc05188590356 0x2542e980510dee 0x7601689bd02d2 0x5a403a82cd1071) (w 0x6cc30289bd005a 0x7ba028c29b003a 0x1d60c481290546 0x1d433e81cf02e9)) (q (w 0x26f401681690826 0x62414d81b30c0a 0x17ca028c01d00a2 0x18144de805100fa) (w 0x268a028c01d0536 0x72c3e984dd05f2 0x32c00e89bd02d2 0x14429b87eb1076))) (q (q (w 0x1bca04ac02d02ee 0x26f41b0809503f2 0x5dc29b82910196 0x25601680510fd6) (w 0x1fac29b80cb0631 0x31a051c02d00a2 0x186c27d85f7070a 0x203c09a8019048e)) (q (w 0x6cc01684dd1072 0x1a419f40218042 0x1612082c31f0602 0x7e4431820f0042) (w 0x171405184dd0396 0x14dc04a85d3020a 0x1fac148883b03e2 0x1814016817700a2)))) (q (q (q (w 0x26f402f4021803a 0x760108599003a 0xe8a010c3270855 0x14630289bd00ae) (w 0x1442f7840d0571 0x171436e82bf003a 0x17bc20385f3081a 0x1612028c01d00a2)) (q (w 0x14dc4de845d04a6 0x11ec46e868480af 0x19f40eb85ab07fe 0x14401681cd03a6) (w 0x18144de807d0536 0x15c2f7405f80a2 0x7402f85f3080e 0x14418f816680af))) (q (q (w 0x101c14185ee80bf 0x18a03ec537003a 0x75c2d581b30c0a 0x1f42f981d909ba) (w 0x1faa031c051005a 0x2562cc81770faa 0x17cc0e9867d00c6 0x32c028802d00fa)) (q (w 0x1ca031c05f00ae 0xa64106867d039e 0x26f401681770fd6 0x15c06580510a6e) (w 0x145a02fc06300be 0x17c2cc8063819e 0x15a02fc0570a6e 0x19f404a853700c6))))) (q (q (q (q (w 0x10242f981d3039a 0x15c065805f0b8a 0x76028801d005a 0x1772016c145101d) (w 0xf141fa401d803a 0xd6400e4051884e 0x17e22b801c80af 0x72031c4550039)) (q (w 0x2f400e4073889a 0xa9c06b87ea80fb 0xc8c32f84ca812b 0x250c1bc80dd016e) (w 0x14d432f852c8147 0x31c1bc80a3098e 0x12a402780150216 0x25408d801b028a))) (q (q (w 0x200c10780e90dba 0x1fac0bb80cb0522 0x172c15380910022 0x224416c80e303aa) (w 0x560eb81cf04aa 0x25629c887b0a59 0x5416e81770471 0x562e582a70122)) (q (w 0x172c00a816b0e5d 0x12642bd40158122 0x5c439740a38b06 0x29c0fa40b78122) (w 0xa9c04882df05c2 0x1b6c10a40a7825a 0x137c07a85de823f 0x15342bd40f58a72)))) (q (q (q (w 0xdec1d041678c4a 0x3d40b3852d0c2e 0x11ec0f88443023e 0x63406582910cea) (w 0x263c0ad823f04de 0xb7c17087a50192 0x4b415386610022 0x372064c091016e)) (q (w 0x47c00840f58e7e 0x9bc11f80c901c6 0x1534296411f8122 0x19a40f888450af6) (w 0x8fc008811f0196 0x10ec10a411f8122 0x18f433a872d0196 0x4408f84430fba))) (q (q (w 0x3240718091054e 0x2ac4c2411f84de 0x47c2c3853909be 0x19b4218801104de) (w 0x42407180150122 0x4cc07a411f8192 0x185c1d240f58122 0x32c33a80f50a5a)) (q (w 0x60c0c6872d111a 0x42408f88ab1326 0x4433680c901c6 0x2dc00a82a70122) (w 0x22ac0ed810a8193 0x1f92053c0c9014e 0x49c0968273088a 0x24405b80c9014e)))))) (q (q (q (q (q (w 0x9544d788ac814f 0x1f4c0ad80a7016f 0xa9c330844d0122 0xfbc37a40c98892) (w 0x24422687d3040a 0x3d615380c905a6 0x209c1f7828d06bd 0x1c1c22680f503f6)) (q (w 0x26a07ac0c905a6 0x99c10f408b8116 0xa440e0808b016e 0x198406480f50526) (w 0x14b2045c0a7054e 0x22aa04dc4d5058a 0x2443e982391302 0xe3c23040b7854e))) (q (q (w 0xb7c0fa82170416 0x32604582a70122 0x3d622381fd071d 0x211a08fc81f0755) (w 0x10c408f80c901c6 0x440458675002a 0xe5c444411f8122 0x24408f8055110e)) (q (w 0x38c04588c5002a 0x78c49940c98192 0x24423080f504aa 0x32405382a70cc2) (w 0x230c1d140c98116 0x22c2c384950022 0x24427487fb0122 0xf3a08fc0910af6)))) (q (q (q (w 0x8e41ef83ed12ca 0xb740aa816108aa 0x55604882a703c2 0x1cc43a082d50a51) (w 0xf441f58339129a 0xbc41148135079e 0xfbc1f683fb06ce 0x1ad443182430196)) (q (w 0x19d412a80e3047e 0x5861f7880682b7 0x3d433481fb06bd 0x59e4ca80a704aa) (w 0x58423d82110f89 0x19b40b34161854e 0x1640aa825502c2 0x22c06480e3118a))) (q (q (w 0x29c0488011002a 0x230446883a682cf 0x1e403f81670a5a 0x10c433a815b1156) (w 0x231402c81550cda 0x22c064811f01c6 0x29c0488011002a 0x79c39382dc80ff)) (q (w 0x1640aa825500fe 0x29c1538011118a 0x42c06480910116 0x3260f9846480ff) (w 0x4ca085c3ef05a5 0x32429641558576 0x4402c81550a72 0x7411f8627023e))))) (q (q (q (q (w 0x231435a80cb01ea 0xb7c045809103ea 0xfca03fc2a700fe 0xf34045c3ff02c2) (w 0x54c12a814703da 0xb7c08488ab0122 0x5415380a70c76 0x22c12a40c980fe)) (q (w 0x29c31d88ab03c6 0x1b7c090408b80fe 0x11d423740f583da 0x7b40af8661070e) (w 0x5415382df0212 0x29c03f863b1156 0x118411e82ee823f 0x48615386610122))) (q (q (w 0xa340908475071d 0x3d408f81ed02be 0x22c45581090192 0xa9c053863b05be) (w 0xa9c309807f002a 0x18c4339408b921e 0x27c04d83a508fe 0x208c1898341018e)) (q (w 0x5941c482ef0c7e 0x8744c0816109ae 0x198423d86290436 0x6cc048866d0862) (w 0xb7c08480e31156 0x5415380a70c76 0xfb405b409b80fe 0xf0c1e5809b07fe)))) (q (q (q (w 0x22c19d87070dba 0x29c31d82df0212 0x22e03f8015054e 0x5f204dc9010455) (w 0x394411853308aa 0x102c24c8731033a 0x24429085350a5a 0x2de3e581650cd2)) (q (w 0x208c04d84550189 0xc3c26580ab0e8e 0x1f2c0b284310122 0xe7204dc66903e2) (w 0x24404d85830622 0x10c44c080b70862 0x84445b409b8366 0x19a404d8793016f))) (q (q (w 0x38c084808b0f96 0x19b431d88ab05be 0x198400a80a700fe 0x560488011054e) (w 0x1fe2c884950b35 0x42045c1b301c9 0xab447b409b8d12 0x18a2053c22f055e)) (q (w 0x16c33940c5885a 0x165c24c85908193 0x25c424c846c81eb 0x48649580f4823f) (w 0x5562ec84990bd9 0x56e2de84990b85 0x520afc2c50999 0x82c16e416788a2))))))))) (q (q (q (q (q (q (q (q (w 0x5d648483f482d3 0x8bc0c6c45b0029 0x1f622a807c8383 0x8bc1368267023d) (w 0x120c4bd876e8397 0x113400e81f70022 0x28c228801501ea 0x4dc1178091109a)) (q (w 0x24442680a302aa 0x256207ac44f045e 0x8bc33a8999014e 0x70403f415581ea) (w 0x19e423e843503ee 0x7445b84430122 0x24cc0ee88f70f46 0x8bc4cc80a70cc2))) (q (q (w 0x1fe07a867507fe 0x32403f83a902e9 0x5541eb87df0466 0x198449988b70366) (w 0x8bc2418999014e 0x1fe07a867507fe 0x19e4330808b1265 0x1fc34a822f0122)) (q (w 0x3d433a86ef02ca 0x22c15382308117 0x3d433a8195045e 0x25fc47c87488117) (w 0x4dc33a83ff08fe 0x24407a86790d2a 0x1fc04583a9045e 0x24cc3d188fa814f)))) (q (q (q (w 0x22c1d886dd014e 0x3d433a83ff00fe 0x23f4499407f845e 0x19d4053c1d70117) (w 0x8bc241807f0862 0x32401a81ca8193 0x126426a40f5845e 0x6943004155928a)) (q (w 0x1dba0bac819063e 0x5540ba815b02de 0xbbc22880110e0e 0x1984224847b0146) (w 0xb7416f80e303aa 0x3d4241807f0862 0x8bc04880c9006a 0x32401a86ed023e))) (q (q (w 0x120c03f8431045e 0x18dc03b804a8193 0x5b420181ad0326 0x10c406486570392) (w 0x12e117848300fe 0x1de025856f0ce9 0x113400e81210145 0xa6c048847d006a)) (q (w 0x594117804b054e 0x1dc09588f68147 0x8bc02582ad055e 0x1da051c0a300ef) (w 0x12c23c83f50e0e 0x10e400e40778146 0x75c0e7811e8147 0x120c03f843100ee))))) (q (q (q (q (w 0x8bc02582ad055e 0x177a03bc7310097 0x185203fc51901d6 0x1fc22040c98156) (w 0x116c29c84a10baa 0x3d60658649001e 0x1c3400782f90881 0x47e07a80cb06c2)) (q (w 0xd5c22c86dd112d 0x1fc0994047808e 0x1752090c0cb0a72 0x11c0078105023e) (w 0x37c29c404781ea 0x47e1948055009e 0xa6c19480550f75 0x47c02589470b5a))) (q (q (w 0x17d4351815882ab 0x19fc2f885eb080e 0x7a419480550e62 0x3a0acc04b02aa) (w 0x564033806911aa 0x20540d8415982aa 0x161c1948055023e 0x55414781f102b2)) (q (w 0x564090858682ab 0x1fbc0aa81050baa 0x1e7c0ac81a701ea 0x6c207ac15501aa) (w 0x35407a89270776 0x3cc08f40f582aa 0x3540d588930b5a 0x245c034800f0bd6)))) (q (q (q (w 0x1b9c03284df0a72 0xa640be8730823f 0xca402a85f1080e 0x74c2fa878f0252) (w 0x1a400780d50356 0x48602586e7122e 0x11742c380ab0d75 0x47e29c811f0242)) (q (w 0x175427e8611018d 0x2342f580ab0142 0xa640f888110456 0x14e4432832900aa) (w 0x3c06a8157026a 0x161c48b86e700d2 0x175202ac11f0276 0x1fc22d80f50156))) (q (q (w 0x161c0c485390da6 0xa643ed81ff1216 0x3d602a80d51006 0x1a4c48d80690245) (w 0x1f6c14a890b0312 0x11a02ac0f500aa 0x14e402a80f500fe 0x16b40e385f4808f)) (q (w 0x17441f874d09be 0xa643c781b10356 0x1f6c29c82950536 0xd642ea40558bd6) (w 0x1464073875f0156 0x6b434b804309be 0xc8c02a814b02a6 0x161c02385c70a72)))))) (q (q (q (q (q (w 0x6aa001c0030e56 0x2ac36140438366 0x19ac0d4804f0c2a 0xa6c367872b0b0e) (w 0xa542c383230a72 0x16b406c804b0e56 0x147c4a340558a72 0x1f6c2f58055107a)) (q (w 0xa64001862f052a 0x1842bc84de8007 0x10c29c837f12be 0x1e4404881410b5a) (w 0x12c00280030536 0xfd2021c18f052a 0x10c00186dd08f2 0xa6400186dd0eb2))) (q (q (w 0xa54155890a8007 0x21cc48540438fb6 0x1560bb87db065e 0x1e42021c1770085) (w 0xa5414c867b08ba 0x4fc0e8845500aa 0x5dc02380430006 0xf4441285f48087)) (q (w 0xeb400a40558096 0x22dc1b18055079e 0x1dac0d980470b8e 0x5dc22a87d309be) (w 0x16b407980dc80ab 0x1174406805480bb 0x237445b405588aa 0xa243b585eb0e9a)))) (q (q (q (w 0x5841b1407f8086 0x5dc36e87d3112e 0x25042d640d98512 0x1fc06c81fd107e) (w 0x32c2f585870586 0xa243b580970b8e 0x11c26f85390086 0x155444b407f82ee)) (q (w 0x20a43b286dd0bea 0x14e426f805500fe 0x3c0d38061003e 0x17ac14480970ed6) (w 0x11c2e38043007e 0x20f402e401f82ee 0x1b433d879f00ea 0x11c2f5804f0a72))) (q (q (w 0xa44021803f0196 0x15626f8177003e 0x15403080d5001d 0x216202ac043007e) (w 0x154021817703b2 0x1e7c0eb805c80db 0x15403684df0cf6 0x5dc0658047009e)) (q (w 0xdfa021c0430a72 0x7c1488043054e 0x1ec4218401f82ee 0x131c07784c28087) (w 0x40c07984e2808f 0x114c4304047808e 0x10c419481410092 0x220202ac48d0822))))) (q (q (q (q (w 0xd1412d405d839a 0x114c0ec806d89b2 0x17f424684110862 0x12c2068329130e) (w 0x6bc030806c80eb 0x114c2f8804900ea 0x261c24684110862 0x154025840d0652)) (q (w 0x249202ac329130e 0x12c24f406d8096 0x12c4a6849e80eb 0x1fc0b3898280ff) (w 0x207203fc01d03ce 0xd44c040978096 0x12c3a940d9832a 0x1fe03f80d881cf))) (q (q (w 0x5422d86330451 0x284126807709ce 0x253429485c709de 0x3660ca80910cda) (w 0x138c46883810129 0x21dc06c805b0a72 0x38c08488550122 0x1fe41181e700fe)) (q (w 0x7204ac4590039 0x18bc00e40d983fa 0x3d621e801c81e7 0x812081c04b059d) (w 0x12c1d3411f885a 0x48e02583a28243 0x107209dc35d0039 0x12c20d41558096)))) (q (q (q (w 0x56e216846082b3 0xb2a0b0c2030039 0x12c20f416d8096 0x63e025864a82df) (w 0x1e620c9c42d0db9 0x1dfc00e41a58096 0x6a60258736834f 0x1a6a0d6c04b1149)) (q (w 0x1e2c00e41af885a 0x71e491801c8383 0x25b205dc0bb0039 0x10b43e941cb8096) (w 0x76e2168710839f 0x4920eec42d0b1d 0x10b43a14125885a 0x7be02587c083db))) (q (q (w 0x720f9c42d0f21 0x12c1e341f58e56 0x7f6025892c83f3 0xca101c04b0549) (w 0x12c21d4033885a 0x82e21687c2840b 0x1cba106c2370039 0x10b41af420f885a)) (q (w 0x856216886a8423 0x26ca020c0410039 0x12c3c342178096 0x76196801c8433) (w 0x5f2025c04b0971 0x10b403f417d885a 0x86e311859680ff 0x70e3ca81c305dd))))))) (q (q (q (q (q (q (w 0xde03b82b5006d 0x1b210ec01506fd 0x48a10fc571042a 0x15ec28283790fee) (w 0x87610e88508453 0x141429080eb0af5 0x25e1948096845f 0x1ed40c480a308f5)) (q (w 0x8c609782ef080a 0x49c09689770ddd 0x4bc17788c7025e 0xda118c231025b) (w 0x29201bc23103b6 0x8c40c980371066 0x10441984037889e 0x10940e685ff0716))) (q (q (w 0xbbc1ee80370f6a 0x76c202812f0442 0x21b409240378462 0xdc0d782ab0326) (w 0x1c400841db8462 0x6141e183f48467 0x6240ed8405084e 0xde1188037035e)) (q (w 0x49e093816b0da5 0x175c29880eb0a21 0xbbc017808882d7 0xf2044c1e7117a) (w 0x22f41778089005e 0x5ac29684e1007b 0xdc07180ff03ce 0x22645f8091045e)))) (q (q (q (w 0xdc044803d0575 0x5ac04881e7045e 0xf607188bf01fe 0x22615d84e10a59) (w 0x195c2b482ad08d9 0x85c2b2418591fe 0x3ac2ed81dd030a 0x85a0c2c0e30ab6)) (q (w 0xab425f418988e2 0x199c47f86570ad2 0x61428385150312 0x24120c2c0e30ab6) (w 0x62647f86570ad2 0x14d40c482170861 0xc8c2ad818503da 0xf445f8091045e))) (q (q (w 0x61607f808901c6 0x7e20c4c22f0f55 0x9e42ac41af8566 0x6cc0f381d90ae6) (w 0xd041a288790996 0x1cc32d81af0242 0x6242c180630b02 0x15ec02f8571045e)) (q (w 0x76e46c800a8313 0x196c11787630aed 0x8de23c87ec842f 0x11aa11cc85d0bc9) (w 0x140c17681c3081e 0x70e098812b025e 0x1cc02f87690245 0x175c097812b0262))))) (q (q (q (q (w 0x17ac1028548847b 0x1d40e1844f08b6 0x4ac098816b047a 0xac42c985d7025e) (w 0xedc23d812f0262 0x8e40e5416b876a 0x1444080829b0f56 0x4bc12a82630bae)) (q (w 0xc7c2df87ed0862 0xec40958131030e 0xed41db847b02d6 0xb043f685668257) (w 0xed41d880910afe 0xdfc09582b30b26 0x594072412b8256 0x9241bd8416825f))) (q (q (w 0x14cc20780968263 0x6fc0ac416b83d2 0x25e0f48096830f 0x70e08c811d07f1) (w 0x7a6299879b0bb1 0x17fa11cc12b05dd 0x4ac308423d8256 0x91e09585f88487)) (q (w 0x32129c12b0cc9 0x4ac1c3400d8256 0x99e095851c84b7 0x210a136c12b0db1) (w 0x4ac19b426f8256 0x9e609584e484e7 0x122a141c12b09ad 0x4ac3c942898256)))) (q (q (q (w 0x8d60958234851b 0x25da005c12b0015 0x4ac30f428f8256 0x53e095814e853f) (w 0x2022150c12b07c1 0x4ac3b242a58256 0xace09588128563 0x84a003c12b000d)) (q (w 0x4ac3a642138256 0xae609588ec856b 0x1be215dc12b0865 0x4ac11342bf8256) (w 0x4ae09581da844f 0x76e2d880ab1139 0x6cc04542c38a4e 0xb2e1248103058b))) (q (q (w 0x10da0edc45b03b5 0xb3617482eb08e2 0xc0a0edc1db0a4d 0xb0a167c2e905ca) (w 0xb6616682d580be 0x64c16c83bd0b15 0x162a16cc1db05aa 0x9a42af42df859a)) (q (w 0x16d417582e505b2 0xb9413442d983b6 0x1dc42dc426985d6 0x16ca174c5b505c3) (w 0x6fc160810301ee 0x92429382d90b6e 0x9a42da40f78b72 0x157c2ce80f7089e)))))) (q (q (q (q (q (w 0x5661e8815881ef 0x54228818d05d1 0xb642db82eb05ca 0xb3402f40f781ee) (w 0x3de16180f70b16 0x3da134c0a505c1 0xb540c982df119e 0x16d4203806c8583)) (q (w 0x162c13482d90b6e 0x16dc2da82eb05ca 0x2284254406d85b2 0xb042d780f705ce) (w 0x101c1e0813500da 0xb9417582d90b6e 0x16e2036c1db0b6a 0x117c22985b1059e))) (q (q (w 0x1b62d9806d0aea 0x5043ac83470169 0x3de0bb820a816b 0x48a077c0ef0d21) (w 0x236434e40f181e2 0x14c26681d9110a 0xeb4321831f0f3a 0x13c23883ff08b6)) (q (w 0x1eac0ee4053814a 0x91a0a0c79d030a 0x1dd40278141063e 0x14e238852300a6) (w 0xc7c15d87130325 0x11c424484311306 0x202029c053009e 0x1ab40a381531156)))) (q (q (q (w 0x10c44118081804e 0x13c244800501ee 0x78403f825481ef 0x208c0418085021a) (w 0x52a03fc04d009e 0x10c40a0c4a9065e 0x8f418b80f700fe 0x13c24483770486)) (q (w 0x8e41c8845f063e 0x64c425804d071a 0x18ca07bc05308b6 0xa6c0e5414b8f9a) (w 0x984063868f0526 0x21408481b303d6 0x10c4411807f0106 0xc1c185863f0282))) (q (q (w 0x3dc1b682fb061a 0xe4411c8185009a 0x116c0c9845f1096 0xc7c029804f0912) (w 0x97c02d8148809b 0x225c0a2819281ef 0x2020a0c4a9102e 0x21411e809d018e)) (q (w 0x51c09481530322 0x64c1f9845f0d5a 0x50421886b11046 0x13c029804d0e0a) (w 0x6600c80250912 0x62012c10d0105 0xbec11c401988b6 0x9c01482388103))))) (q (q (q (q (w 0x1ac441180190102 0x13438281410862 0x70c244804f00a6 0x66029804d0e0a) (w 0x9aa026c7050385 0x12cc08b85450952 0xa5c1fa4081809e 0xdd424880f68107)) (q (w 0x20dc13c845106de 0x208c11c82a70552 0x212c041822d010b 0x10c41d680d5015e) (w 0x20406a87b1030a 0x1224408804d063e 0xe04078404d8032 0x20629188e503ba))) (q (q (w 0x2941be8541015e 0x64026808388e2 0x114407b8836809b 0x8c371885509c2) (w 0x122400d8431009e 0x2be00c804d0166 0x2ba063c39104e1 0x2cc00b802506a2)) (q (w 0x122400d84311046 0x13c00c80230dc6 0x7a2012c04d0472 0x1fc1a8879b0da2) (w 0x21542288025031a 0x5c04f8239030a 0x208c05c88770166 0x1b8c244801b0862)))) (q (q (q (w 0x13c00c804d0046 0x5e06381710196 0x1410583ef06e5 0x13400b80190172) (w 0x11ec3de8292804b 0x82c2288171010a 0x1b8c05980b9000a 0x6c218804f0046)) (q (w 0x1340c280170912 0xdf200bc0250032 0x2cc00b80a50102 0x5e2388019009a) (w 0x14c0bd80d70991 0xb4a00bc017064a 0x1f6c00540198f7a 0x2e0bb832f10e6))) (q (q (w 0x1f8a00cc0190cd1 0x1ca40df85831292 0x116c228801904c2 0x15a00cc48508be) (w 0x3b4292401b863e 0x8e02384ed099e 0x862012c1070ced 0x2443364047832a)) (q (w 0x116c0c980e8809b 0x13610e8841009a 0xdfc026805f0439 0x1da029c1f9009b) (w 0x32c005407f809a 0x2060388133009e 0x176c1b081b70245 0x2be10285da810b)))))))) (q (q (q (q (q (q (q (w 0x1742059c04d07b1 0x32c03e40b98266 0x1f606a821b0b2e 0x1f603e845d0b05) (w 0x1da063c40f00fd 0xaca074c04d0eea 0x3a42fe831f05ae 0x2442d48953012a)) (q (w 0x13406a85350196 0x3c61b483f881db 0x1dd406585fd063e 0x160c06a859703ee) (w 0x1dd403b819301da 0x2e207bc04d01aa 0x160c29a80cb00be 0x176a05cc0f701da))) (q (q (w 0x3b628a853501d6 0x253c2e840b98172 0x32c03e809108b6 0x1f607680b90a6a) (w 0x165c28a80ed0e9d 0x174405cc5350156 0x3de04a858300be 0x1407983f10419)) (q (w 0x1f409d839301ee 0x86c41a40f38012 0x1dd40f880910b2e 0x2e42c140f781e6) (w 0x17f205cc5d101ee 0x1dd405c807708b6 0x1f4385804d01e6 0xbd412940b98132)))) (q (q (q (w 0x41e03e841881ef 0x64c0c582370fd5 0x11442fa80f308b6 0x42c3e5410d80fa) (w 0x7c408685a90217 0x1f404c81ff0726 0x217c1ce40998172 0x10c4086c04d0a6a)) (q (w 0x4042e881ff0b06 0x13428a85a90bb6 0xfd438385f4822f 0x5dc14d84790ac2) (w 0x16a408081170fd6 0x160c00a85150bb6 0x2e403e810703fe 0x13e204cc04d0132))) (q (q (w 0x6cc0b18235072a 0x160c211814d0396 0x10c4229844f07c6 0x12205cc04d0ba2) (w 0x4062b0858308ba 0x25c401880b90bea 0xa4c0d181710536 0x16a411c80050532)) (q (w 0x1ec42ed81ef09b6 0x13403e870b0b86 0x5941f780188063 0x5c22886af0532) (w 0xe4c085803108be 0x2643d8843101e6 0x40200cc04d00fa 0xcc0424031809a))))) (q (q (q (q (w 0x1414d80310bea 0x8e41ad85d101e6 0x68c0b889710bb6 0x16a404c82990526) (w 0x1f400c835b002a 0x19a44a985a88033 0x6604c807d0032 0xc602684110085)) (q (w 0xd6c2e880ed00e1 0x13c15c40438a6a 0x10e2c18043010b 0xd9205cc9370571) (w 0x240028919063e 0x2ca002c04300fa 0xae402780ed1062 0x1603e870b000a))) (q (q (w 0x10e0028015022d 0x10a059c4510f79 0x1f404c80b30fd6 0x1da021c07d0526) (w 0x1f400285c30062 0x11dc00c4031809a 0x26200cc0430062 0x66021801908ee)) (q (w 0xd9a018c0f301d2 0x10e05581210656 0x86203bc04d0ac1 0x13406d407d809a) (w 0x2ce026819e8133 0x67206dc04d0331 0x1340d040e9809a 0x3ce026810281db)))) (q (q (q (w 0x37206fc04d01bd 0x13407040dd809a 0x406026816c81c3 0x8aa081c04d0449) (w 0x1344754107809a 0x603680008217 0xea08bc04d0861 0x1343e4403b809a)) (q (w 0x1b603680a88243 0x105a054c04d0ebd 0x1344474123809a 0x52602682028283) (w 0x39a0a6c04d0629 0x13409840e7809a 0x54e02682ca8263 0x45a023c04d008d))) (q (q (w 0x32c04c404d8dd6 0x19e03384bc82c7 0x160c2bd86770995 0x62e0c982ba82db) (w 0x53a0c8c0f5029d 0xc8402b845b0326 0x8440c883928333 0x2619081990012)) (q (w 0x11419082711219 0x1fa022c009007e 0xf2c0a7419183da 0x2401f8045067e) (w 0x29403f40098642 0x1164058782807f 0x1fa0ccc04f01b9 0x1843f9419d8cc6)))))) (q (q (q (q (q (w 0x1a84206882e80c3 0x1f440c78618833f 0x6de22d80f88343 0x1b8a0a6c3430299) (w 0xd2c07941c3809e 0x8fc09a810283b7 0xa6c0b282dd0356 0x2f60fb80bd050a)) (q (w 0x222081c9790a45 0x11b209ac0e30fea 0x3ae25f82d101d6 0xb6c07580e3120d) (w 0x4d407541dd8112 0x1942075c1dd055e 0x224075826501c6 0x2ca044c8bf01fe))) (q (q (w 0x19408b40eb826e 0x4e009810681ff 0x45a09ac1cd022d 0x20408b41dd8d0e) (w 0x1b5c126854c8103 0x14920f0c21503da 0x45a05fc5a3017e 0x29c08b400b8016)) (q (w 0x7a61cb86eb09f2 0x9620a4c149022d 0x45a0e4c0910392 0x425741eb912e) (w 0x1fa42c040018272 0x7be34081908273 0x149434f81230a69 0x7e6352807e83e3)))) (q (q (q (w 0x1602093c1cd024d 0x1fa0e6c583080e 0x10342c041ff90d2 0x2ac0c485768407) (w 0x19e03480668313 0x8362cd81530ae1 0x6a626f81a90a31 0x85614e81530a09)) (q (w 0x197422d823b01f1 0x146210cc5910af6 0x116c07c80ab0732 0x86e2cd85870bbe) (w 0x116c10ec20501f1 0x117410d8219044b 0xce210cc08900c6 0x3e210dc2f7069a))) (q (q (w 0x1843ae422b80be 0x15c430c80490286 0x1862c6859b0b22 0x15404382c5031d) (w 0x86422f847100fe 0x16040d7857680ab 0xc74030847100aa 0x64c1ff812507e6)) (q (w 0x54c2cd40558432 0x8540d0406180aa 0x6cc0ec81a900fe 0x49402a82210116) (w 0x18423882190326 0x8640c981ba80ab 0x1c5411c405580aa 0x21e067851880c3))))) (q (q (q (q (w 0x1542cb87ab0b19 0x19401284cc8287 0x50c15d831f0566 0x86402a81930b2e) (w 0x1403382b8804b 0x9603a8024800b 0x94033c0750b21 0x12403482b2804b)) (q (w 0x3dc11c4143863e 0x3e408284b506b6 0x101c09181310c1a 0x50c0e68249000a) (w 0x241038603090a 0x86401286a70bfa 0x6040ef402580aa 0x944164872102de))) (q (q (w 0x1fa02ac3d3049e 0x1f4207bc02512ea 0x8640c980f70376 0x944ba81ff004a) (w 0x1c407c40258432 0x48e012809481ef 0x165c1e989690b21 0x3e40918571041a)) (q (w 0x8642cd859500be 0x2ac1154131804a 0x48c34587388287 0x1fc09880cf04f6) (w 0x60609980f882df 0xc2437883410765 0x9b4460418f8092 0x62602f80f90312)))) (q (q (q (w 0x161c0c0c05f0301 0x6a6102857a8343 0x17c07c80990156 0x48c0b781a18342) (w 0x1ecc141416f804a 0x6be1ff831f0472 0xd2a0ddc20710c2 0x4020ecc2490406)) (q (w 0x6ec04a81d9042a 0x9410c816f0262 0x9b43d980448203 0xc7c02f83ff0472) (w 0x9410c8101008b 0x3e410286a68203 0x5bc0dd810100be 0x3a080c0250432))) (q (q (w 0x1c2c15c813b00d2 0x33c28441318012 0x62404c413b8b12 0x94020813b0246) (w 0xc2411541238202 0x9409180fb0277 0x3ee08085a30b5a 0x9407d80410571)) (q (w 0xfc012c8bf0202 0x9140e280f281f7 0x40612d84ee81e7 0x1bbc31a81830115) (w 0x5be03a858c8247 0x20c1c3ff0dc9 0x37a000c1510222 0x1fe41374111802e))))))) (q (w 0x4242b4865703aa 0x6de05581b682a3 0x7840f481511171 0x116c07c82750152) (w 0x1fc026859b0122 0x5bc03381b700ea 0x4d80c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30829711536184471387717638),(1,74961887160650264221007992),(2,131955288301680),(3,869296444452053127),(4,1695883),(5,102814673125422),(6,98967590600851),(7,1116972981198831736),(8,14362787926),(9,247725468772589575),(10,14362878139),(11,118205755318287),(12,131953945895024),(13,118211392782450),(14,6899870498173819601010),(15,1116995523670302840),(16,72845455409661261185933454),(17,105563317993505),(18,136352328269855),(22,1040434330005020807),(24,131951261253742),(25,9187428918740993122419),(26,16712081601),(27,16174653495),(29,90069032106221259437998118),(30,1974305),(31,16711630958),(32,105562713768000),(33,274852008419498889359955066911),(34,132506587881586),(35,131956831371311),(36,1035928528602734689),(37,8338838110571235770416),(38,5030609572270565101921783620304927),(40,8892393620045468876967),(41,8188125263),(42,2454451369739991136316932038795298),(43,118211057238130),(44,117659959230487),(46,132502896615590),(47,1761394),(48,132505581248714),(49,1892466),(51,102262299803744),(54,14351814606019314769930),(55,113261375783055),(56,391843406298734606),(57,2039922),(59,544971293066715168),(62,131956831797370),(63,999534),(64,6899474126974610571295),(65,64986625673201157122515059),(66,1695759),(67,1116958682245226523),(68,33),(69,1974448),(71,13893181582),(72,1581239),(74,1499250),(75,13893034094),(76,17594266632214),(77,7896026175310087708686),(81,16443531378),(82,16711630971),(83,16174817455),(86,1080966727188471920),(87,1080930438539304992),(88,1040437628540108969),(89,495422350444249102),(90,1017916332405285031),(91,132503769096371),(92,932292955312750623),(93,131949046652958),(94,477898054357129757973509759002),(95,9150449851754152353856),(97,7969808679346279465096),(98,1117022462577901683),(99,8188125231),(100,3210026233039958564878),(102,64684246648808370759524366),(108,102816485367922),(109,216198623455920142),(110,17594266632206),(111,17594266599438),(112,17044175241230),(114,463901001410535466),(115,126457662619695),(116,495422350444281870),(117,4058747597217511890958),(118,495421800352890894),(119,2914878327861612371993),(120,8338838115515615297562),(121,508942495712092192),(122,15235440754),(123,7896044163317096505358),(124,14362820694),(125,105565599416351),(126,132502694854686),(127,113809185431598),(128,1121515618051932184),(129,102261091418145),(130,118211392954503),(131,30239925518358),(133,72846488431799445993488416),(134,72543149739887109530312736),(136,7932653957673340100630),(137,129754922918058),(138,23757471843),(139,1425454),(140,94018043199622),(141,98416089710726),(142,124804368777350),(143,819754100241612915),(144,355810761995796494),(145,132506319274158),(146,9150670552327431503987),(147,8892366574258851537069),(149,1049437680969285774),(150,16175087789),(151,770172164820566063),(152,9150517401900406472818),(153,391843406298734618),(154,132503030833198),(156,1035941176207597622),(157,6862733793653538029600),(159,1040428282691272873),(160,508933149326360590),(161,837732206544936983),(163,1035927981531660455),(164,842208868204658720),(165,69520835506110756309753871),(166,519968972712984417544630951950),(167,15168299147),(169,1085434035012296736),(170,508967238280806448),(172,1049400842967154736),(173,1117019165787865203),(175,56220363535608104033181718),(176,102816350888050),(177,85214298890262),(179,16711688379),(180,869298094323687600),(181,1035941726029996062),(182,1080963975791165472),(185,544997684231733304),(186,1017927328729538735),(188,124258706907275),(190,7637762792865307517043),(192,6862702236016190939162),(193,132504977014928),(194,942113),(195,4169459615997977174063),(196,72844643640310032886915095),(197,1035941726232363123),(198,15503728827),(199,337600155766162157794867645703721449087008),(200,102262299803678),(201,15436898419),(204,78617229123610),(205,9187451439489452302414),(206,131955220758558),(207,1035941176476033051),(208,74960263824620235276935194),(209,102816485359770),(210,436897547735916576),(211,111063224967282),(212,819721658473824288),(214,508963937866612783),(215,1974479),(219,1040433772195209239),(224,837732206746263575),(225,13893156879),(227,113257348980766),(228,126456790638765),(229,292766964349526048),(230,1080990366620835894),(231,6936818044912748806259),(237,614080526249628192074428186656),(238,106115422855214),(245,124258371461166),(246,102262836715550),(247,1035941176476065822),(248,5030631850959625753508387320234014),(249,851280397144834163),(250,842273747041992818),(252,1080990366889361466),(254,508966136890122288),(256,1085468127255675049),(258,66526963752992),(259,1117024664419237999),(261,6899902032168378056819),(263,842273197487636595),(264,963881381267652723),(265,136905372590256),(267,9150666042132076609590),(268,1117019714067316767),(269,1040445326933696657),(270,963872582959636512),(271,837769593967460406),(274,1040433776624934944),(275,1777871),(276,14564114486),(279,12214255649),(280,16174653554),(281,7896026148918587023374),(284,200),(289,14564384921),(293,132503567720617),(299,972895730300797075),(301,16711884953),(302,4169428084752130891790),(304,118210385412143),(305,864790096045736000),(307,98968060395688),(311,810744701695393960),(313,842273747646120104),(314,1117010367815032890),(316,98967590625448),(318,1085497268072161425),(320,549472143847866410),(323,846779546028318867),(324,14430101703),(325,851283145722814619),(326,1085473625149415595),(327,98967926169768),(335,14027448465),(336,16712081486),(338,118211392708743),(344,72844680538322124993282214),(346,1085466478256726191),(347,508942495175229478),(348,1695886),(349,124258706997422),(350,124806650757288),(351,869298094189404320),(354,1974321),(380,963884132261617799),(382,1085494515534741673),(388,544988887064903712),(409,1499169),(410,4169432588351288385583),(421,9150512907648506642489),(427,8486434621845811880075),(433,1080969475833340048),(446,1116994970424639603),(460,436881601528569878),(461,3800421135787424604191),(463,2914833287466285522966),(478,132506319282351),(479,3837386685927263756335),(498,1117024664621465768),(500,8597119600884155211944),(532,1085497266461343889),(589,4169256924873861881881),(593,14315123789751604543522),(595,217711557623866),(596,102816082608270),(597,11031603344631304355874),(600,3252579),(606,1080944184179867760),(610,1080969473349263407),(616,131955220938833),(634,927840490828922958),(639,6510092321),(646,136904768397465),(669,1103488024195801248),(672,837749804301860922),(673,864771402066083904),(686,1022377595532795942),(765,5030631862445675805811126671048840),(766,131956832059503),(769,131956831797359),(772,3800470679781707800623),(773,1117019159009239136),(779,1080943081916342302),(780,1035941176476033082),(782,752161617890566242),(784,4464621008333423632416),(793,8486430115490425069607),(794,1085491767493902508),(800,13623738396),(801,16175087818),(802,4464621025927757422624),(804,1040445325121503367),(806,7600923311625707454496),(807,65289410679054060817121415),(810,819735405792378934),(814,1116998272918749241),(820,106115422896282),(823,1085473625686343855),(824,614076294640013903875803447326),(829,113259563843727),(832,126457662529566),(838,517946396499173398),(844,4058499894839288782862),(846,9150670557827942449320),(847,1116998272918429726),(848,126456320278555),(850,1080990366889271354),(851,131956831281248),(853,9150620988537844391975),(858,102816753819802),(863,16710942806),(885,355810211233259542),(887,16175087786),(890,111063292403859),(895,9150666050926558773278),(897,3793251339715486174726322009661454),(901,14094557338),(909,15168258157),(911,14094393483),(912,544997684567400496),(913,13960339654),(914,106115020226720),(921,6530642833789474390030),(922,3800466176732373311510),(926,6715263390866586460175),(930,124807254859944),(931,211686776753012750),(936,4464621029226963197977),(939,508966138500882511),(940,15168037003),(941,4169459592354651783182),(950,102266863312926),(956,4464621031976145264719),(957,114363102478471),(958,106115422896298),(960,1085495067438088337),(962,4169450602749730758703),(971,1080969466973904926),(975,792729753094414482),(976,127007485706375),(979,698105774689484831),(982,105561304449071),(983,8855365002462174257199),(984,102816284008602),(988,7969714099905612628104),(991,508942496047685664),(997,106115422830746),(1003,7084346957107501006992),(1004,136905372303390),(1005,102816485294234),(1011,355825057190502431),(1014,129757540212911),(1015,8486322025257252274310),(1016,896312544523829383),(1024,463901001544753174),(1025,103366643761299),(1026,869296444452053046),(1027,111613383762090),(1036,15168299178),(1037,8855274904080005603375),(1039,1035927976296177703),(1041,113259361722383),(1045,34156212980569307139530766),(1047,113262180548635),(1051,927847080649941007),(1063,106114214731921),(1065,292764214429425678),(1066,113256140496911),(1068,842269899086971035),(1069,614090802119094909274379517982),(1071,1080977167783157775),(1074,101716571013289),(1075,4058576456583313965070),(1083,927841582420713487),(1090,16175136944),(1098,355810761995763743),(1108,1085466478122246174),(1109,106115422945456),(1111,136905036882101),(1115,16376537276),(1117,508942495779250208),(1119,1572897),(1120,13960339598),(1123,16174882992),(1128,1080977166776803358),(1131,15503081502),(1135,8855364996965891448886),(1160,16175087771),(1167,62264992867878327208501290),(1175,113257147531311),(1181,1085495067438227601),(1183,126457662529583),(1189,62266764079580672197779488),(1190,131955220668463),(1192,132506654679185),(1196,1638588),(1197,436884901741330463),(1201,614087779435331775747003375647),(1205,9150512902143969075257),(1215,124807523311784),(1216,1080963428250927248),(1219,126457662529632),(1222,111611772813446),(1228,132506654875817),(1234,8486367031562886520896),(1242,124258371461259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a340688001020d 0xfc026400183ee 0x1360318091043e 0x13417f81c301bd) (w 0x1fc102837c809b 0x6dc02680f900ce 0x18c048821f007e 0x19e10e8586809b)) (q (w 0x1d604280f70122 0x2e4054c0910af5 0x1d622d80f900ea 0x7dc0388197020d) (w 0x24420885770156 0x244053821681a3 0x6069800081ef 0xee403880130266))) (q (q (w 0x1d406880ab03ee 0x34408b80f7009a 0x34607c8075009a 0x16342b882750085) (w 0x1d4026809101a2 0x4c000404381f2 0x1c409980ab03ee 0x164407c80a9125e)) (q (w 0x1d402683b90086 0x614227806308b6 0x4e0eb80bc8003 0x1fba000c00100c5) (w 0x1a82021c33f0fe2 0x142fe404d8002 0x4026807f080e 0x64c0fb80f0800b)))) (q (q (q (w 0x17c10e404d863e 0x134039820700eb 0x24400081cd0bfa 0x403f80050d4e) (w 0x2941028518800b 0x14238805f01f2 0x136067850f019e 0x19e2bd805f00cd)) (q (w 0x11c4052804d0341 0x1f4002c091000a 0x16c320404d8002 0x21a02bc05701be) (w 0x29402b80f9040a 0x11c40a180cf0196 0x15c40085d880af 0x15e238827f0286))) (q (q (w 0x26402684710285 0x4002811700ae 0x11c40528067009a 0x160448091009a) (w 0x861a780650041 0x182026c001033d 0x75c0c14057863e 0x84c0ad4061800a)) (q (w 0x244030806580ae 0x186000800503ae 0x2440308021033d 0x1fc000800503ae) (w 0x13410281308043 0x84039805f01f2 0x12010c0cb00fe 0x840c080210026))))) (q (q (q (q (w 0x15c02985768027 0x4c2c080050122 0x56a026c0010122 0x140268091006a) (w 0x664095404d8002 0x20143378885055a 0x7240eb809100b2 0x13402f80990002)) (q (w 0x4e00280130042 0x1fc08b82bb127d 0x400981930043 0x1fc00d893e809b) (w 0x24fa029c0cb0002 0x14c07c807f0172 0x4c0268001022e 0x13602681430132))) (q (q (w 0x45c029c0c70b01 0x2440008013009a 0x1fc03289868027 0x64c010809103ae) (w 0x8600280130002 0x13600980cf0a1d 0x4c04881810af5 0x4e0448021009a)) (q (w 0x161a010c0a70009 0x29404880ab040a 0x20ba026c05f01f2 0xea435085050c12) (w 0x24402f80f90246 0x33c02281170002 0x13202cc4710002 0x8402c809908e2)))) (q (q (q (w 0x622010c0050026 0x21540f380e100de 0x33c05381170116 0x404880450a1e) (w 0x16002801308e2 0x1600280890041 0x4e002800103f1 0x2ac07c80570c31)) (q (w 0x1fc00980910ae2 0x37a009c0050002 0x1fc30c8013010a 0x164408180050002) (w 0xbd412b4013800a 0x41411c8541044e 0x17c010c19302f2 0x404f80ab01f2))) (q (q (w 0x11600280910ae2 0x3e401081050105 0x166c0c98179040a 0x58c00d4021814a) (w 0x114010820501f2 0x4c052859b0b22 0x17ea00dc001000a 0x274084812906aa)) (q (w 0xac003864f0f72 0xd6c1b882390a82 0x5c3ac814d06d6 0x13ac0e484850326) (w 0x165c00d858d0ea2 0x165400980a50b36 0x3e404f85910002 0x24400285710156)))))) (q (q (q (q (q (w 0x15c405580f900be 0x56a003c0050122 0x29400080910222 0x9d439a40218026) (w 0x1c010805f01f2 0x16542c8801b0b1a 0x1400980a50002 0x42401787b8800f)) (q (w 0x90c1ad881b0472 0xaec2c6814d0282 0x12142c88193002e 0x45c09b80130b2e) (w 0x27c0008595000e 0x28427580ab01f2 0x70400280910ae2 0x157415d4021800a))) (q (q (w 0x165408b8137090a 0xac375858c8057 0x166c2cb83d30042 0x1c08b8013014a) (w 0x142ca80910ae2 0x15c2003c0890002 0x62c00280910286 0x57a010c0010036)) (q (w 0x8401583d11276 0x15c4000801b022e 0x1c00280130122 0x60c427869c8037) (w 0x64c1ff812503ae 0x28427581c1014a 0x4c04885710002 0x6002801b000e)))) (q (q (q (w 0x45a003c0a7000d 0x16340008007073e 0x1404885710036 0x600285910206) (w 0x1d2002c1cd00fd 0x294000853903da 0x14e2003c0010a5a 0x14cc227845b043a)) (q (w 0x42968535080e 0x1e003807f035e 0xb8c392824b04dd 0x4e01a812503ae) (w 0x4a00dc0010a41 0x40f74013806e 0x7b40ce4021800e 0x22da015c0070002))) (q (q (w 0x4c4bf82bd0a76 0x8401580371332 0x4468813a8027 0x8401f85388043) (w 0x4c003852d038e 0x25fc45b40078002 0x18d404580a303c6 0x1c010c231014e)) (q (w 0x24400d40078026 0x14e2003c0070027 0x408486170276 0x1bfa003c02b000e) (w 0x1c000809111ae 0x405d803f0056 0x429640078056 0x11c40104007800e))))) (q (q (q (q (w 0x1c000852300fe 0x8940d786808037 0x4003803701fa 0x6000852d0036) (w 0x14cc003c4070321 0x6540a3401b8a6a 0xae0bb81168043 0x45a01ac069022d)) (q (w 0x4f408b4045828a 0x15e0ca806a809b 0x45a02cc1ab022d 0x6c408b406183a6) (w 0x19e0ca860280cb 0x45a034c1d1022d 0x1e7c08b406b827e 0x1d6432811680df))) (q (q (w 0x45a03ec4a9022d 0x216408b4083850e 0x2660ca8980810f 0x45a04ec1950575) (w 0x6543eb40a38402 0x2a63d88116814f 0x45a056c0ad022d 0xef408b40bd8fda)) (q (w 0x34617e8116819f 0x45a069c649022d 0xac408b40e18516 0x3de15a811681e3) (w 0x45a00ec01d022d 0xb408b410386ae 0xe0018116805b 0x45a00fc01f022d)))) (q (q (q (w 0x5d408b405d80ba 0x41e0938116820b 0x45a05ac0b5022d 0x10c08b40b18162) (w 0x4c04480008087 0x4e20080508003 0x5cc1bd805f0a55 0x14e42968535000e)) (q (w 0x4012869f0a66 0x13fc29640078442 0x1c29281530a4a 0x1e00080250a72) (w 0x1a028c0670f59 0x101c28a4109807e 0x1a9405583990a26 0x88400384510022))) (q (q (w 0x14cc20385348223 0x42608486a70222 0x42088c7a70021 0x41410941178172) (w 0x42400381930472 0x1c0398193013a 0x148c30c80fa813b 0x112445b40fb8002)) (q (w 0xa04030828f0536 0x1bbc11c8165118e 0x29407d819303ee 0x1cc084809d000e) (w 0x29404e80e7000e 0x8642914007800e 0xdec0f8409d8002 0x1a073c5390a5a))))))) (q (q (q (q (q (q (w 0x11c407340fb88b6 0x1c10c8221013a 0x3ec11080110002 0x14e204ec001117e) (w 0xf429280fb82a6 0x27400080070432 0x1c227800700c6 0x4012801a800f)) (q (w 0x1600380048037 0x1c29080bb012d 0x6e00d8001004a 0xf6003845d0a41) (w 0x6c04ec001004a 0x6c05280048037 0x5b2002c01b08a6 0x117400382b901fe))) (q (q (w 0xccc1174005800a 0x1600280070037 0x148401283290541 0x2ee0038001000a) (w 0x12401a83ff031d 0x1422f80f90a72 0x14b400080250176 0x2ec2298001004a)) (q (w 0x1422e80ba800b 0x1482002c0070036 0x94002800702d6 0x31c299401b8002) (w 0x9401e801a8177 0x113c029401b8002 0x6c00380a5000a 0x23c10d8056800b)))) (q (q (q (w 0xf6004831f0472 0x1600d84530009 0x1fc003876d0a41 0x401280050d02) (w 0x1c09c4001813a 0x2002c453000a 0x113c0008005007e 0x1613b80018002)) (q (w 0x167a003c8070001 0x16b42d189a50eae 0xfec18f80070b52 0xac0c980bd07f2) (w 0x17c00a40078002 0x45430e401b8002 0x10425883d300ca 0x129c2d485ad0b4e))) (q (q (w 0x14000802b0036 0x522003c00700fe 0xfe000802592d6 0x44020c01701b9) (w 0x14d410580810196 0x401585830032 0x1de432e81488033 0x15e00082c7117e)) (q (w 0x21c1a181b302a9 0xfc02b80030bbe 0xfe418f807f0032 0x64c45f80bd07f6) (w 0x400382c70056 0x17c412481488007 0xb1c45f80030b02 0x472001c001000e))))) (q (q (q (q (w 0x10c0d381eb006a 0x40158103063e 0x9600080250033 0x17c29a80810ba1) (w 0x69201ac0010b06 0xd0c02f801106f6 0x17c0408010807f 0x42bd852d0087)) (q (w 0x161c021853880af 0x15c0008035007e 0x1c16388bf004a 0x1c8405640038006) (w 0x40c980bd07f6 0x17041a181fc800f 0x7c0d980070bb2 0xfec03e8059063e))) (q (q (w 0x64c05e80b507f2 0x400180ad0056 0x62001c003012a 0xc7c0f58193012a) (w 0xe4410540078002 0x11e440140198002 0x2f41fc80010032 0x1cc000802b0326)) (q (w 0x114c00385fd0006 0xe00385fd0006 0x2003c1670001 0x364000401983f6) (w 0xd61518000804b 0x201fc2a90001 0x5ec000404382e2 0xae015800080af)))) (q (q (q (w 0x203ec0d70001 0xa44000408181aa 0x27614a8000811f 0x2052c2930001) (w 0xa9c00040ad8532 0x3560b08000817b 0x206bc2ab0001 0x1f2c00040d9834e)) (q (w 0x3fe455800081f3 0x2081c8af0001 0x9cc00041058d6a 0x45638f80008213) (w 0xea091c6f50001 0x68c0004005800a 0x20e04180008077 0x2092c77d0001))) (q (q (w 0x26d40004087810e 0x4ae0fa8000824f 0x2098c1cf0001 0x44c00040a98152) (w 0x33e06780008227 0x2099c1dd0001 0x38400041398e8a 0x3c6078800081c3)) (q (w 0x209dc20b0001 0x1c0c000413d83d6 0x5061078000827f 0x20a1c6690001) (w 0xbe4000401d803a 0x5600a8000828b 0x2016c02d0001 0x7c00041478fb6)))))) (q (q (q (q (q (w 0x41e0838000803f 0x20a4c18d0001 0x2c00040b5816a 0x1a7c1bd81728003) (w 0x2e29a85330a72 0x33e0018193019d 0x18409cc1390ddd 0x18604780ad01c2)) (q (w 0x263408a80f5024d 0x164037804d003a 0x9406a80f704ce 0xc08380cf00c2) (w 0x64c05a401d8056 0xac054812b01e2 0x42409c808e804b 0x28c0128087026a))) (q (q (w 0xe00e80030056 0x7600680d70105 0x960f98169023d 0x1360ae815700b1) (w 0x160c2d480770be9 0x8e060802280b3 0x51c09d81330019 0x3601580030162)) (q (w 0x43c06080cd017d 0x5f422d801101ce 0x1d402680690cf6 0x34001801d00d6) (w 0x2340a38001009e 0x2a4015813b0126 0x5040a382668003 0x8a00ec02b0152)))) (q (q (q (w 0x47c034808d0126 0x4a40358075009a 0x3400080e3003a 0x18c01580a90006) (w 0x4c02e40018006 0x2a40a3826701ee 0xac001800101a2 0x1f408e813c8003)) (q (w 0xc069831f0102 0x150a006c02b0002 0x23c0a4829b00ee 0xc00786550236) (w 0x403e80810056 0x15ec03b85a2801f 0xa6c00884d10612 0x5241b1813108b6))) (q (q (w 0x7c0168001010e 0xc015804500ca 0xaf2006c00d001e 0x4d437783ff0226) (w 0x340688001010e 0xa000c0030056 0x18c00088bf0292 0x113c001845d0006)) (q (w 0xfbc09140018006 0x114405e8003818a 0x3e40a18015023e 0x3e0288000801b) (w 0x56c13080170eb5 0x594007800100ce 0x3e14d88bf00b2 0x3c0528003023d))))) (q (q (q (q (w 0x11c0004003801a 0x4e4a58010801f 0xadc07480e50295 0x21dc433401d837e) (w 0xefc1308010803f 0x167c1e980010ae6 0x3440c85a70b5a 0x2011c1930006)) (q (w 0x22542e3402b8c42 0x64c40c802b0d56 0x8c0018001037e 0x6b446f857a8057) (w 0xac2c0858707a6 0x6fc0c980031032 0x8c33880010046 0x4ea011c001001a))) (q (q (w 0x403380230062 0xe00688bf0006 0x160bf84ab0009 0x8e4050803309d9) (w 0x1c2c15c804f0e8e 0x114400840238002 0x1d1c016c0ab0057 0x98c0118837008b)) (q (w 0x15cc29280030086 0x15ca011c001001a 0x20642cf86eb005a 0x64c00085250046) (w 0x392011c003001a 0x13da026c001037e 0x13c42982390066 0x13400e870b0572)))) (q (q (q (w 0x19c0b2804304f2 0x7600080230006 0x66a019c6990001 0x126c019805b0202) (w 0x1d1a019c001037e 0x18cc02d88bb0446 0x64c00e88190066 0x8c001800d00ce)) (q (w 0x4fa00ec001001e 0x40be82b9009e 0x6fc0338165003e 0x74000800f0046) (w 0xac12e857a803f 0x7c40c857710ee 0xc0c9801d0b02 0x6fc097401d8002))) (q (q (w 0x7429085330046 0xa6c04e401d8002 0x7400081bf0396 0x1144108401d8046) (w 0x217c022401f863e 0x160c29a8003003e 0x7400080670062 0x22a001c00d117e)) (q (w 0x24fa006c0f9051a 0x4001807f035e 0x7e01680de803b 0x5940ad873304c1) (w 0x64c00086ef0116 0x56a015c4850047 0xae015802d802e 0x59446381b30241)))))))) (q (q (q (q (q (q (w 0x1bbc15080338472 0x16c15040438002 0x4006802b0086 0xb4011402b8326) (w 0x1214015800d0fb2 0x64c001801d025a 0x13dc1e8850c8007 0x564237400d830e)) (q (w 0x161c081844907f6 0x8fc2be853d00aa 0x8e05b80a4803b 0xae0078003006a) (w 0xb6000808501b5 0xb40cb80c90d7d 0x169c2998001127e 0xce2016c02b00fe))) (q (q (w 0x51a01ac12907d2 0x1e04214803507de 0x13640d9893f069e 0xb403f8001037a) (w 0xac2d3800f0006 0xb40b28146805b 0xd44085402d8006 0xffc0458959014e)) (q (w 0x17c4124803f0dde 0x64c00085a7005a 0xac00780030252 0x40298001018e) (w 0x8e01f8022801f 0x169c1fd88530019 0x17b400080070206 0x27c03c8026800f)))) (q (q (q (w 0x1d1c04c82fb0052 0x15c16e82390232 0x3e40828019057e 0xfc00080150286) (w 0x3431085a6801b 0x4a401080070be2 0x1702003c5ed0002 0x4027805b0572)) (q (w 0x6401180068033 0x41407f40078a66 0x409786ee8033 0x4dc24280b28047) (w 0x96c0cd40298002 0x13bc2de895b0696 0x542e1859f0936 0x13c00b805b0572))) (q (q (w 0x2014c0010052 0x1e14296402b81d6 0x22ec34f810307f6 0xae400a85290a4a) (w 0x14d4015804f002e 0x1c00080230052 0x64c001800f090a 0x1c8c1448010800f)) (q (w 0x168c32680b9053e 0x6cc00c84c50b52 0xa9408c40238002 0xc6a014c819029e) (w 0x12f417d802700f6 0xe0c01780c30072 0xe7c27c809f00da 0x8e401485c301de))))) (q (q (q (q (w 0x7c1f280710022 0x153c2f180310946 0x8c0df81b9036a 0x131409480210412) (w 0x7e00081b30032 0x13c02d82b90f5d 0x12140458019003e 0x40c98003001e)) (q (w 0x1e5a00fc0070366 0x6cc00f80190116 0x1e0018001000e 0x5940d9887701d1) (w 0x4377808b035e 0x5c006401f890a 0x7445d400d802a 0x342b985830396))) (q (q (w 0x3611484850002 0x6cc0df80190ae5 0x148400f8583001a 0x64c00780070b02) (w 0x400181290042 0x64c4884003830a 0x1e0018001008e 0x6cc0b280250249)) (q (w 0xa006c0b301da 0x1c06580410222 0x405d80078006 0x5c040800c801f) (w 0x103c0018015001e 0x40038533026e 0xadc00287be801b 0x22ec12081bf01e6)))) (q (q (q (w 0x3429289110a6a 0x14bc299840f026e 0x64c00080070a36 0xa7c46040058006) (w 0x37402788770e7a 0x32c00080050a42 0x54c07e40038006 0xc0a48525006e)) (q (w 0xc0a4852510b6 0x16001844f0002 0x8ca003c7a10079 0x36002800308b6) (w 0x256401f895109e9 0x3402d882304fa 0xdc00280030002 0x116c001400f87fe))) (q (q (w 0x20dc3d781da802b 0xc0a4800d00b6 0x36000800f000a 0x34007c44f0005) (w 0x1c40278006801b 0x4400680030002 0x2002c005002a 0x6a400840078dd6)) (q (w 0x3c001845b0b0e 0x6a42c34003800a 0x3622e8002800b 0xa007c45f0005) (w 0x19142d0401588a6 0x16a42cf85ad0b46 0x5341c6804a802f 0x1c6a00cc05b0686)))))) (q (q (q (q (w 0xbcc3f38187063a 0x6430585d90b92 0x6600081bf0326 0x16f42e382050b75) (w 0x5c000894d0032 0x2bc2e840178122 0x3400180170bea 0x14e200bc015001e)) (q (w 0x117c29584530c8a 0x5c29a85290006 0x168200bc0170a5a 0x190c22f831d0736) (w 0x64c048859f0002 0x5c00180910b4e 0xcc3774019801a 0x64c02d801d8002))) (q (q (w 0x42401d401f8002 0x247a011c4f50043 0x5940d9802303ca 0x7c37789110116) (w 0x64c00b8003025a 0x64000800d127e 0x79401088a88033 0x244400e808b1046)) (q (w 0x400c85290006 0x5c0068193025a 0x660018097002f 0x342f880490bb1) (w 0x400c840f002a 0x5c001800f028a 0x3603980038112 0x18a007c00300bd)))) (q (q (q (w 0x3ec29040158006 0x66001801a802f 0x207c42a882b0bb5 0x6e033852d0b46) (w 0x2009c0130001 0x9244b1401d821a 0x4c0df895b0696 0x14b2009c0010036)) (q (w 0x4400e80130016 0x2e0068015001e 0x160443b88df0135 0x2c2bd805f0aee) (w 0x2e00a80030002 0x1492009c00f022d 0xd043bd401b90b6 0x160432a83d3066a))) (q (q (w 0x15cc2bd85870b06 0x2406c801b0026 0xc000800b063e 0x167a004c00d002a) (w 0x2ac003400b8dd6 0xb144ad40078022 0x400580070696 0x2400780110156)) (q (w 0xe7c2de4007801a 0x4400080ab000e 0x5c2924001801e 0x1400680090002) (w 0x6bc006800f0022 0x22fc00180950012 0x32 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h79 h95 h97 h109 h110 h111 h117 h123 h125 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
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
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,(R u117 Z2783 117),(R (R u1 Z18 1) u2 2)⟩,⟨Z400,(R Z1469 u157 157),(R u63 Z3235 63),Z400⟩,⟨Z793,Z1790,(R Z3942 u78 78),Z793⟩,⟨(R u18 Z1094 18),Z2242,Z4044,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,Z2898,(R u65 Z128 65)⟩,⟨Z518,Z1514,Z3318,Z518⟩,⟨(R u82 Z901 82),(R u109 Z1893 109),(R Z3964 u79 79),(R u82 Z901 82)⟩,⟨(R Z1155 u151 151),(R (R Z2456 u46 46) u176 176),Z4068,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1395,(R Z2963 u125 125),(R u65 Z232 65)⟩,⟨Z612,(R u63 Z1571 63),Z3869,Z612⟩,⟨Z960,Z2011,Z3986,Z960⟩,⟨Z1192,(R (R Z2620 u59 59) u179 179),Z4108,Z1192⟩⟩,⟨⟨Z332,Z1428,(R u123 Z3068 123),Z332⟩,⟨(R Z750 u143 143),(R (R Z1656 u95 95) u128 128),(R Z3918 u78 78),(R Z750 u143 143)⟩,⟨(R u82 Z1011 82),Z2170,Z4022,(R u82 Z1011 82)⟩,⟨Z1225,Z2692,Z4142,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1288,(R u63 Z2814 63),(R u65 Z28 65)⟩,⟨Z405,Z1479,(R u63 Z3240 63),Z405⟩,⟨Z820,(R u98 Z1827 98),(R Z3946 u78 78),Z820⟩,⟨(R u82 Z1113 82),(R (R Z2270 u106 106) u112 112),Z4050,(R u82 Z1113 82)⟩⟩,⟨⟨Z174,(R (R Z1366 u59 59) u155 155),(R (R Z2909 u119 119) u128 128),Z174⟩,⟨Z529,(R u126 Z1533 126),Z3491,Z529⟩,⟨(R u82 Z907 82),Z1958,(R Z3969 u79 79),(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),Z2488,Z4075,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1401,(R u126 Z3004 126),(R u65 Z239 65)⟩,⟨Z616,Z1617,Z3900,Z616⟩,⟨Z966,Z2031,Z3996,Z966⟩,⟨Z1210,Z2630,(R Z4115 u112 112),Z1210⟩⟩,⟨⟨Z345,Z1436,(R u123 Z3099 123),Z345⟩,⟨Z780,(R u34 (R u1 Z1668 1) 34),Z3923,Z780⟩,⟨(R Z1048 u53 53),(R (R Z2196 u59 59) u171 171),Z4028,(R Z1048 u53 53)⟩,⟨Z1229,Z2697,Z4148,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),(R u63 Z2826 63),(R u1 Z99 1)⟩,⟨(R u65 Z443 65),(R (R Z1495 u95 95) u125 125),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R Z3954 u78 78),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1121 82),(R u110 (R u109 Z2311 109) 110),(R Z4056 u112 112),(R u82 Z1121 82)⟩⟩,⟨⟨Z186,Z1375,Z2922,Z186⟩,⟨Z546,(R Z1547 u78 78),Z3517,Z546⟩,⟨(R u82 Z914 82),(R Z1983 u167 167),(R Z3974 u79 79),(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),Z4081,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,Z1412,(R u127 (R u123 Z3050 123) 127),Z308⟩,⟨Z630,(R Z1632 u160 160),Z3906,Z630⟩,⟨(R u18 Z972 18),Z2056,Z4010,(R u18 Z972 18)⟩,⟨Z1214,Z2647,Z4120,Z1214⟩⟩,⟨⟨(R Z351 u79 79),Z1440,(R u63 Z3137 63),(R Z351 u79 79)⟩,⟨Z784,Z1746,Z3929,Z784⟩,⟨(R u117 Z1058 117),(R u123 Z2210 123),Z4034,(R u117 Z1058 117)⟩,⟨Z1235,(R u117 Z2745 117),Z4156,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1331 82),(R Z2880 u184 184),(R u65 Z117 65)⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R u63 Z3272 63),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R Z3959 u78 78),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1150 u151 151),(R u63 Z2392 63),Z4062,(R Z1150 u151 151)⟩⟩,⟨⟨Z194,(R u123 Z1382 123),(R u123 Z2940 123),Z194⟩,⟨Z558,(R u63 Z1563 63),Z3813,Z558⟩,⟨Z940,(R (R Z2005 u111 111) u119 119),(R Z3979 u79 79),Z940⟩,⟨Z1187,Z2594,Z4099,Z1187⟩⟩,⟨⟨Z317,Z1424,(R u127 (R u123 Z3057 123) 127),Z317⟩,⟨(R Z746 u143 143),Z1649,Z3912,(R Z746 u143 143)⟩,⟨(R u82 Z1000 82),(R u109 Z2102 109),Z4017,(R u82 Z1000 82)⟩,⟨Z1218,Z2680,(R Z4135 u112 112),Z1218⟩⟩,⟨⟨Z387,Z1456,(R u126 (R u110 Z3223 110) 126),Z387⟩,⟨Z789,Z1779,Z3936,Z789⟩,⟨(R u117 Z1065 117),Z2223,Z4039,(R u117 Z1065 117)⟩,⟨Z1262,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1262,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R u126 (R u117 Z2788 117) 126),(R u65 Z24 65)⟩,⟨Z401,(R Z1470 u157 157),(R u63 Z3236 63),Z401⟩,⟨Z794,Z1791,(R Z3943 u78 78),Z794⟩,⟨(R u82 Z1103 82),Z2258,Z4046,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1349,Z2901,(R u65 Z129 65)⟩,⟨Z519,Z1527,Z3325,Z519⟩,⟨(R u82 Z902 82),(R u117 Z1894 117),(R Z3965 u79 79),(R u82 Z902 82)⟩,⟨Z1156,(R (R Z2458 u46 46) u176 176),(R Z4070 u112 112),Z1156⟩⟩,⟨⟨(R u65 Z233 65),Z1398,Z2965,(R u65 Z233 65)⟩,⟨Z613,(R u63 Z1572 63),Z3895,Z613⟩,⟨Z961,Z2019,Z3988,Z961⟩,⟨Z1197,(R u123 Z2622 123),Z4110,Z1197⟩⟩,⟨⟨Z333,Z1430,Z3071,Z333⟩,⟨Z777,(R (R Z1657 u95 95) u128 128),(R Z3919 u79 79),Z777⟩,⟨Z1021,(R (R Z2191 u59 59) u171 171),Z4023,Z1021⟩,⟨Z1226,Z2693,Z4145,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1316 82),(R u63 Z2815 63),(R u65 Z29 65)⟩,⟨(R u65 Z437 65),Z1481,(R u63 Z3244 63),(R u65 Z437 65)⟩,⟨(R (R (R Z825 u78 78) u79 79) u112 112),(R u98 Z1828 98),(R Z3949 u78 78),(R (R (R Z825 u78 78) u79 79) u112 112)⟩,⟨(R u82 Z1114 82),(R (R Z2271 u106 106) u112 112),Z4051,(R u82 Z1114 82)⟩⟩,⟨⟨Z176,(R (R Z1367 u59 59) u155 155),(R (R Z2910 u119 119) u128 128),Z176⟩,⟨Z531,(R u126 Z1535 126),Z3495,Z531⟩,⟨(R u82 Z909 82),Z1964,(R Z3970 u79 79),(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2513 u53 53),Z4076,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z1403,(R Z3015 u106 106),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨Z618,(R Z1629 u160 160),Z3901,Z618⟩,⟨Z967,Z2043,(R Z4000 u112 112),Z967⟩,⟨Z1211,(R u123 Z2634 123),Z4116,Z1211⟩⟩,⟨⟨(R Z347 u79 79),Z1437,(R u123 Z3101 123),(R Z347 u79 79)⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),Z3924,Z781⟩,⟨Z1051,(R u123 Z2199 123),Z4030,Z1051⟩,⟨Z1230,Z2699,Z4150,Z1230⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1325 82),Z2859,(R u1 Z100 1)⟩,⟨(R u65 Z446 65),(R (R Z1496 u95 95) u125 125),(R u63 Z3269 63),(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R Z3955 u78 78),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1126,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4058,Z1126⟩⟩,⟨⟨Z187,(R u123 Z1376 123),Z2929,Z187⟩,⟨Z547,(R u63 Z1557 63),Z3756,Z547⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1984 u167 167),(R Z3975 u79 79),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,(R u98 (R u82 Z2583 82) 98),(R Z4085 u112 112),Z1182⟩⟩,⟨⟨Z309,Z1413,(R u127 (R u123 Z3051 123) 127),Z309⟩,⟨Z632,Z1643,Z3907,Z632⟩,⟨(R u82 Z997 82),(R (R Z2059 u102 102) u112 112),Z4011,(R u82 Z997 82)⟩,⟨Z1215,Z2652,Z4121,Z1215⟩⟩,⟨⟨(R Z352 u79 79),Z1444,(R (R (R Z3149 u45 45) u53 53) u62 62),(R Z352 u79 79)⟩,⟨Z785,Z1763,(R Z3931 u112 112),Z785⟩,⟨(R u117 Z1059 117),(R u123 Z2212 123),Z4035,(R u117 Z1059 117)⟩,⟨Z1236,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4162,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1332 82),(R Z2881 u184 184),(R u65 Z125 65)⟩,⟨(R (R (R Z507 u66 66) u78 78) u106 106),Z1500,(R u63 Z3273 63),(R (R (R Z507 u66 66) u78 78) u106 106)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R Z3961 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1151 u151 151),(R u63 Z2399 63),Z4063,(R Z1151 u151 151)⟩⟩,⟨⟨(R u1 Z206 1),(R u123 Z1387 123),(R u123 Z2942 123),(R u1 Z206 1)⟩,⟨(R Z559 u79 79),(R u63 Z1566 63),Z3854,(R Z559 u79 79)⟩,⟨Z948,(R (R Z2008 u111 111) u119 119),Z3982,Z948⟩,⟨Z1189,(R (R Z2615 u59 59) u179 179),Z4103,Z1189⟩⟩,⟨⟨Z320,Z1425,(R u127 (R u123 Z3061 123) 127),Z320⟩,⟨(R Z747 u143 143),(R Z1653 u95 95),Z3914,(R Z747 u143 143)⟩,⟨(R u82 Z1007 82),(R u109 Z2103 109),Z4018,(R u82 Z1007 82)⟩,⟨Z1222,Z2681,(R Z4137 u112 112),Z1222⟩⟩,⟨⟨Z388,Z1457,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z388⟩,⟨Z790,Z1781,Z3937,Z790⟩,⟨(R u117 Z1069 117),Z2229,(R Z4041 u112 112),(R u117 Z1069 117)⟩,⟨Z1267,Z2753,Z1267,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1285,(R u126 Z2794 126),(R u65 Z25 65)⟩,⟨Z402,(R Z1473 u157 157),(R u63 Z3238 63),Z402⟩,⟨Z796,(R Z1796 u97 97),(R Z3944 u78 78),Z796⟩,⟨(R u82 Z1107 82),Z2259,Z4047,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u59 59) u155 155),(R (R Z2906 u119 119) u128 128),(R u65 Z130 65)⟩,⟨Z522,Z1528,Z3328,Z522⟩,⟨(R u82 Z903 82),(R u117 (R u109 Z1898 109) 117),(R Z3966 u79 79),(R u82 Z903 82)⟩,⟨Z1158,(R (R Z2459 u46 46) u176 176),Z4072,Z1158⟩⟩,⟨⟨(R u65 Z237 65),Z1399,(R u126 Z2992 126),(R u65 Z237 65)⟩,⟨Z614,(R u63 Z1573 63),(R Z3896 u78 78),Z614⟩,⟨Z962,Z2020,Z3994,Z962⟩,⟨Z1200,Z2624,Z4111,Z1200⟩⟩,⟨⟨Z336,Z1432,(R (R Z3094 u59 59) u188 188),Z336⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z3921,Z778⟩,⟨Z1023,(R (R Z2193 u59 59) u171 171),(R Z4025 u112 112),Z1023⟩,⟨Z1227,Z2695,Z4146,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1319 82),(R u63 Z2823 63),(R u65 Z31 65)⟩,⟨(R u65 Z440 65),Z1490,(R u63 Z3245 63),(R u65 Z440 65)⟩,⟨(R (R (R Z826 u78 78) u79 79) u112 112),(R u98 Z1829 98),(R Z3950 u78 78),(R (R (R Z826 u78 78) u79 79) u112 112)⟩,⟨(R u82 Z1115 82),(R u110 (R u109 Z2307 109) 110),Z4053,(R u82 Z1115 82)⟩⟩,⟨⟨Z184,Z1369,Z2912,Z184⟩,⟨Z541,(R u126 Z1539 126),Z3496,Z541⟩,⟨(R u82 Z910 82),(R Z1979 u167 167),(R (R Z3972 u79 79) u112 112),(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2538 u97 97),Z4077,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z1404,(R u127 (R u123 Z3045 123) 127),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨Z619,(R Z1630 u160 160),Z3902,Z619⟩,⟨Z969,Z2044,Z4006,Z969⟩,⟨Z1212,(R u123 Z2635 123),Z4117,Z1212⟩⟩,⟨⟨(R Z348 u79 79),Z1438,(R u123 Z3106 123),(R Z348 u79 79)⟩,⟨Z782,(R u98 Z1737 98),Z3925,Z782⟩,⟨(R u117 Z1053 117),(R u123 Z2204 123),Z4031,(R u117 Z1053 117)⟩,⟨Z1231,(R u117 Z2733 117),Z4154,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1328 82),Z2865,(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R (R Z1497 u95 95) u125 125),(R u63 Z3270 63),(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R Z3957 u78 78),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,(R u63 Z2388 63),Z4059,Z1129⟩⟩,⟨⟨(R Z190 u66 66),(R u123 Z1377 123),(R (R Z2934 u59 59) u185 185),(R Z190 u66 66)⟩,⟨Z548,(R u63 Z1560 63),Z3769,Z548⟩,⟨Z917,Z1985,(R Z3977 u79 79),Z917⟩,⟨Z1184,(R u98 (R u82 Z2586 82) 98),Z4091,Z1184⟩⟩,⟨⟨Z310,Z1421,(R u127 (R u123 Z3055 123) 127),Z310⟩,⟨(R u109 Z663 109),Z1644,(R Z3909 u112 112),(R u109 Z663 109)⟩,⟨(R u82 Z998 82),(R (R Z2061 u102 102) u112 112),Z4012,(R u82 Z998 82)⟩,⟨Z1216,Z2654,Z4122,Z1216⟩⟩,⟨⟨Z353,Z1446,(R u126 (R u110 Z3220 110) 126),Z353⟩,⟨Z786,Z1777,Z3933,Z786⟩,⟨Z1063,(R u123 Z2216 123),Z4036,Z1063⟩,⟨Z1247,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4163,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1334 82),(R Z2883 u184 184),(R u65 Z126 65)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1503,(R u63 Z3274 63),(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R Z3962 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1153 u151 151),(R u63 Z2401 63),Z4065,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1388 u95 95),(R u123 Z2952 123),(R u65 Z221 65)⟩,⟨(R Z564 u79 79),(R u63 Z1568 63),Z3865,(R Z564 u79 79)⟩,⟨Z949,(R (R Z2009 u111 111) u119 119),Z3983,Z949⟩,⟨Z1190,(R (R Z2616 u59 59) u179 179),(R Z4105 u112 112),Z1190⟩⟩,⟨⟨Z329,Z1426,(R u127 (R u123 Z3062 123) 127),Z329⟩,⟨(R Z748 u143 143),(R (R Z1654 u95 95) u128 128),Z3915,(R Z748 u143 143)⟩,⟨(R u82 Z1008 82),(R u109 Z2109 109),Z4019,(R u82 Z1008 82)⟩,⟨Z1223,Z2690,(R Z4138 u112 112),Z1223⟩⟩,⟨⟨Z389,Z1465,(R u63 Z3232 63),Z389⟩,⟨Z791,Z1782,Z3938,Z791⟩,⟨Z1070,Z2230,Z4042,Z1070⟩,⟨Z1268,(R (R Z2778 u53 53) u62 62),Z1268,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1286,(R u63 Z2811 63),(R u65 Z26 65)⟩,⟨Z404,Z1478,(R u63 Z3239 63),Z404⟩,⟨Z797,(R u98 Z1826 98),(R Z3945 u78 78),Z797⟩,⟨(R u82 Z1109 82),Z2269,Z4048,(R u82 Z1109 82)⟩⟩,⟨⟨Z139,(R (R Z1364 u59 59) u155 155),(R (R Z2907 u119 119) u128 128),Z139⟩,⟨Z524,(R u126 Z1530 126),Z3488,Z524⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R Z3967 u79 79),(R u82 Z906 82)⟩,⟨Z1161,(R Z2460 u176 176),Z4073,Z1161⟩⟩,⟨⟨(R u65 Z238 65),Z1400,(R u126 Z2998 126),(R u65 Z238 65)⟩,⟨Z615,Z1606,(R Z3897 u79 79),Z615⟩,⟨Z965,Z2021,Z3995,Z965⟩,⟨Z1202,(R u123 Z2628 123),Z4112,Z1202⟩⟩,⟨⟨Z342,Z1433,(R (R Z3096 u59 59) u188 188),Z342⟩,⟨Z779,(R u34 (R u1 Z1666 1) 34),Z3922,Z779⟩,⟨Z1025,(R (R Z2195 u59 59) u171 171),Z4027,Z1025⟩,⟨Z1228,Z2696,Z4147,Z1228⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1322 82),(R u63 Z2824 63),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z441 65),(R Z1494 u95 95),(R u63 Z3246 63),(R u65 Z441 65)⟩,⟨(R (R (R Z827 u78 78) u79 79) u112 112),(R u98 Z1836 98),(R (R Z3952 u78 78) u112 112),(R (R (R Z827 u78 78) u79 79) u112 112)⟩,⟨(R u82 Z1120 82),(R u110 (R u109 Z2309 109) 110),Z4054,(R u82 Z1120 82)⟩⟩,⟨⟨Z185,(R u123 Z1371 123),Z2919,Z185⟩,⟨Z542,(R u126 Z1541 126),Z3505,Z542⟩,⟨(R u82 Z912 82),(R Z1982 u167 167),(R Z3973 u79 79),(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z4079,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1407,(R u127 (R u123 Z3049 123) 127),Z300⟩,⟨Z621,(R Z1631 u160 160),Z3903,Z621⟩,⟨Z970,Z2047,Z4009,Z970⟩,⟨Z1213,(R Z2643 u119 119),Z4118,Z1213⟩⟩,⟨⟨(R Z350 u79 79),Z1439,(R Z3123 u128 128),(R Z350 u79 79)⟩,⟨Z783,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3928,Z783⟩,⟨Z1057,(R u123 Z2206 123),Z4032,Z1057⟩,⟨Z1234,(R u117 Z2736 117),Z4155,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1329 82),Z2869,(R u65 Z116 65)⟩,⟨(R u65 Z449 65),(R Z1498 u125 125),(R u63 Z3271 63),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R Z3958 u78 78),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1148,(R u63 Z2390 63),Z4061,Z1148⟩⟩,⟨⟨(R Z193 u66 66),Z1381,(R (R Z2938 u59 59) u185 185),(R Z193 u66 66)⟩,⟨Z554,(R u63 Z1562 63),Z3774,Z554⟩,⟨Z935,Z1988,(R Z3978 u79 79),Z935⟩,⟨Z1186,(R u98 (R u82 Z2587 82) 98),Z4095,Z1186⟩⟩,⟨⟨Z314,Z1423,(R u127 (R u123 Z3056 123) 127),Z314⟩,⟨(R u109 Z664 109),Z1646,Z3911,(R u109 Z664 109)⟩,⟨(R u82 Z999 82),(R (R Z2063 u102 102) u112 112),Z4014,(R u82 Z999 82)⟩,⟨Z1217,Z2679,(R Z4134 u112 112),Z1217⟩⟩,⟨⟨Z381,Z1447,(R u126 (R u110 Z3222 110) 126),Z381⟩,⟨Z787,Z1778,Z3934,Z787⟩,⟨(R u117 Z1064 117),(R Z2218 u111 111),Z4038,(R u117 Z1064 117)⟩,⟨Z1248,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4165,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1337,(R Z2884 u184 184),(R u65 Z127 65)⟩,⟨Z512,Z1512,Z3317,Z512⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 (R u109 Z1892 109) 117),(R Z3963 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1154 u151 151),(R u63 Z2402 63),Z4067,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1394,(R u123 Z2953 123),(R u65 Z231 65)⟩,⟨Z565,(R u63 Z1569 63),Z3866,Z565⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),Z3984,Z950⟩,⟨Z1191,(R (R Z2619 u59 59) u179 179),Z4107,Z1191⟩⟩,⟨⟨Z330,Z1427,(R u127 (R u123 Z3063 123) 127),Z330⟩,⟨(R Z749 u143 143),(R (R Z1655 u95 95) u128 128),Z3916,(R Z749 u143 143)⟩,⟨(R u82 Z1009 82),(R (R Z2114 u97 97) u106 106),Z4020,(R u82 Z1009 82)⟩,⟨Z1224,Z2691,(R Z4139 u112 112),Z1224⟩⟩,⟨⟨Z399,Z1466,(R u63 Z3234 63),Z399⟩,⟨Z792,Z1789,(R (R Z3940 u78 78) u79 79),Z792⟩,⟨(R u18 Z1081 18),Z2233,Z4043,(R u18 Z1081 18)⟩,⟨Z1273,(R u126 (R u117 Z2781 117) 126),Z1273,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
