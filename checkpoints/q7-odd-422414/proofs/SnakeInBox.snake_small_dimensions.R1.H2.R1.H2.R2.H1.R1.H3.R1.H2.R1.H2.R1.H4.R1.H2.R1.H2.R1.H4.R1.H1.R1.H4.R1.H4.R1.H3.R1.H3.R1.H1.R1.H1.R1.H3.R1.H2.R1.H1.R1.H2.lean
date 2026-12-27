import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2520130 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416524425) (lf 123709085524113) (lf 139104060407996)) (node (lf 96217938911367) (lf 97318524526737) (lf 9150593986187843240136) (lf 9664413712)) (node (lf 7896026202252887867526) (lf 1116994424628641944) (lf 61029808365607) (lf 737315)) (node (lf 87421510402190) (lf 56630687899719) (lf 62129856716849) (lf 737358))) (node (node (lf 11208417415) (lf 129205167038635) (lf 14564368595) (lf 1056893)) (node (lf 936828446616682632) (lf 102816619602099) (lf 68725987057693) (lf 117657945423896)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 136905372803241) (lf 102266258800686)) (node (lf 2214830097) (lf 14564335817) (lf 2007157) (lf 136353804124246))) (node (node (lf 9597722763) (lf 11879686285) (lf 423386199232135190) (lf 3309861)) (node (lf 99516071190675) (lf 1499191) (lf 6376087583) (lf 10469720092)) (node (lf 102815008792731) (lf 1135011022429913260) (lf 129207784521898) (lf 117659958689846)) (node (lf 1417379) (lf 6241787981) (lf 2039929) (lf 138553498501216))) (node (node (lf 1171471) (lf 97318524477583) (lf 123709622509781) (lf 3178861)) (node (lf 47832446984199) (lf 3825655849) (lf 15101264080) (lf 123155906297886)) (node (lf 846763051944411276) (lf 576494841190809632) (lf 8855504637150434525356) (lf 15369453626)) (node (lf 100616656707719) (lf 4058707078566841499662) (lf 1007723) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 1400875) (lf 1080978823225868432) (lf 1056863)) (node (lf 783713206245908614) (lf 132503030849681) (lf 4501428942933745877018) (lf 128652524994576)) (node (lf 48932092911641) (lf 4501284810151336230954) (lf 15638257891) (lf 1335397)) (node (lf 87421510402190) (lf 98531217821732469624815622) (lf 132506990739664) (lf 15435874382))) (node (node (lf 110511187370119) (lf 129205167022219) (lf 14832836821) (lf 8657969249)) (node (lf 1204243) (lf 1482805) (lf 123709890863261) (lf 126454038577176)) (node (lf 32437673631771) (lf 4094124061) (lf 1925227) (lf 11677679662)) (node (lf 6509830161) (lf 14564270217) (lf 139104933028053) (lf 1876058))) (node (node (lf 11476787339) (lf 15906218125) (lf 53332287348821) (lf 3350935)) (node (lf 117110136348821) (lf 279253416822489110) (lf 1843297) (lf 128653330300956)) (node (lf 102815008776331) (lf 516143) (lf 110016382146554406048989228) (lf 15369420854)) (node (lf 1876137) (lf 14832771277) (lf 576527280542253112) (lf 16108003440))) (node (node (lf 25840603750411) (lf 792729753094504590) (lf 136904298930391) (lf 3187075)) (node (lf 118207768879251) (lf 66524279136281) (lf 106993846205060452603936802) (lf 131951999451166)) (node (lf 8117414155484147122316) (lf 614467) (lf 7584211047) (lf 136351925076026)) (node (lf 6715398561535624495238) (lf 53331750412365) (lf 8255266875) (lf 6715398561535624495238)))) (node (node (node (lf 1543626759) (lf 58827831894059) (lf 5839151123) (lf 1007679)) (node (lf 2951695242168969052172) (lf 1080961229026328744) (lf 53332555817045) (lf 85772107743256)) (node (lf 101715094462601) (lf 103916399648939) (lf 1044962122311188646) (lf 15704342563)) (node (lf 53328528793629) (lf 117661167575174) (lf 1085497268139327664) (lf 16912449614))) (node (node (lf 110512261243017) (lf 3288703019) (lf 14832803989) (lf 3187075)) (node (lf 10403094675) (lf 12148170901) (lf 1008927826794610844) (lf 138548666662936)) (node (lf 50029859659795) (lf 103916399665309) (lf 4501501009324950700106) (lf 126455514972206)) (node (lf 417827) (lf 50033081294923) (lf 1117027413064843444) (lf 16643981402))) (node (node (lf 13624500363) (lf 61026184060943) (lf 66526963769431) (lf 3293509)) (node (lf 30238650343447) (lf 101717107859607) (lf 4722803383716721393696) (lf 10940039198)) (node (lf 1286173) (lf 4228341791) (lf 132507057873069) (lf 136351656640566)) (node (lf 1026919682631073954) (lf 14832738445) (lf 16712016089) (lf 16913309820))) (node (node (lf 43433863536647) (lf 1450033) (lf 136903762043033) (lf 86871082516496)) (node (lf 100615582834823) (lf 101717107974297) (lf 860261) (lf 11678277678)) (node (lf 18144022421519) (lf 1679561) (lf 7449960527) (lf 737347)) (node (lf 3825541129) (lf 62127843434513) (lf 4722929499901061333052) (lf 3825541129)))) (node (node (node (lf 11208302727) (lf 102816082665643) (lf 1744981) (lf 576527829895462974)) (node (lf 114910844559503) (lf 32439284424723) (lf 68725718605901) (lf 100065759117336)) (node (lf 119309428007049) (lf 846779546229620890) (lf 136905372803303) (lf 16644333688)) (node (lf 2214846481) (lf 5973352521) (lf 67077994725458) (lf 15369683030))) (node (node (lf 1812062219) (lf 11879686315) (lf 48934106587159) (lf 3162391)) (node (lf 12013756563) (lf 16443187381) (lf 6510338127) (lf 100066027552796)) (node (lf 50031738707987) (lf 139100906021021) (lf 129758144512202) (lf 138550143057966)) (node (lf 1466531) (lf 129206375243915) (lf 1892567) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 4058562945784431820814) (lf 66526426882073) (lf 3162467)) (node (lf 47830836371475) (lf 12282388631) (lf 123709890961617) (lf 10603749406)) (node (lf 103914386186381) (lf 4228358201) (lf 139104396091565) (lf 117660227125306)) (node (lf 56628540203047) (lf 61028331806735) (lf 1024123) (lf 138553901154406))) (node (node (lf 87420906365063) (lf 7583703087) (lf 136904298930377) (lf 102264245534736)) (node (lf 118208171532435) (lf 136901614280857) (lf 1908965) (lf 1335363)) (node (lf 3468267126628559273998) (lf 1876173) (lf 7449731119) (lf 16107044931)) (node (lf 15637749927) (lf 132506252353741) (lf 139104127525053) (lf 15637749927))))) (node (node (node (node (lf 1138823) (lf 15637881001) (lf 132505178546321) (lf 1139544861982818492)) (node (lf 711647915559436422) (lf 132503030849709) (lf 9150562459341049888920) (lf 123154966773776)) (node (lf 7896026205551422750854) (lf 1116994424494424216) (lf 495453140528414790) (lf 1335386)) (node (lf 10671571094) (lf 56630687948871) (lf 132507057856721) (lf 15033172046))) (node (node (lf 13355901063) (lf 102816082649227) (lf 14832804051) (lf 8658034801)) (node (lf 936845489248256140) (lf 102816485367955) (lf 139103322218709) (lf 10201284632)) (node (lf 972878684850667656) (lf 1548349) (lf 132506789159081) (lf 11677491246)) (node (lf 6509830173) (lf 15638077641) (lf 8389599349) (lf 138552827412566))) (node (node (lf 10403029131) (lf 15906250925) (lf 14564384919) (lf 3162411)) (node (lf 117108257235091) (lf 279253966913945638) (lf 6376054863) (lf 123155772080156)) (node (lf 102814874558611) (lf 1135011022027194524) (lf 1941613) (lf 12214550582)) (node (lf 1482915) (lf 14027432139) (lf 66528306077785) (lf 15436914790))) (node (node (lf 25840603766799) (lf 96218744414351) (lf 136903762043093) (lf 3244397)) (node (lf 84023517546404981246148614) (lf 3825655833) (lf 123709823844560) (lf 15369224222)) (node (lf 990878240020267148) (lf 576494840922374176) (lf 9298226494919463764140) (lf 126456320278586)) (node (lf 100617059360903) (lf 4058707078566841466894) (lf 1007707) (lf 138554572243056)))) (node (node (node (lf 1335435) (lf 32438747504683) (lf 1728595) (lf 1056831)) (node (lf 783713206178758790) (lf 132503030833297) (lf 4501428942933745811482) (lf 131951059927056)) (node (lf 84122774184073) (lf 4501284810151336230938) (lf 128108608643239) (lf 1876131)) (node (lf 18144022470681) (lf 127008023060679) (lf 132506990739632) (lf 15704342606))) (node (node (lf 92919001391241) (lf 6862972516324592599178) (lf 16443449557) (lf 1056881)) (node (lf 1812127763) (lf 4094107701) (lf 139103322218653) (lf 128653061865496)) (node (lf 50029859676187) (lf 8389107771) (lf 61030211084387) (lf 123156980039726)) (node (lf 1335331) (lf 15638012041) (lf 139104933028021) (lf 15435874394))) (node (node (lf 13624270987) (lf 8707709976289488486540) (lf 66526426882133) (lf 3178821)) (node (lf 954862087250813074) (lf 101717107957927) (lf 53332555800657) (lf 131951865233436)) (node (lf 711654513434574986) (lf 516127) (lf 110016824881924623227781164) (lf 126456051843126)) (node (lf 1482925) (lf 15906513101) (lf 576527279736946744) (lf 16643981413))) (node (node (lf 43432789794827) (lf 96768768688270) (lf 123709622509721) (lf 3219847)) (node (lf 87421443301511) (lf 8120639541) (lf 126459139874978) (lf 136350046027806)) (node (lf 990895282651824268) (lf 680003) (lf 7584211023) (lf 138550948364346)) (node (lf 8486322024707362447522) (lf 53331750412361) (lf 8255135803) (lf 8486322024707362447522)))) (node (node (node (lf 4764852231) (lf 58827831861259) (lf 6107586579) (lf 909407)) (node (lf 2951695242168969052168) (lf 1080961228892078224) (lf 53332555817037) (lf 86871619387416)) (node (lf 119307280507017) (lf 103916399648923) (lf 1908841) (lf 15704809578)) (node (lf 18144022437905) (lf 126457260597382) (lf 7852548179) (lf 14362034262))) (node (node (lf 900812294115631238) (lf 4094009387) (lf 16443416725) (lf 3227907)) (node (lf 12013707411) (lf 16443154611) (lf 1135028616360984732) (lf 86871887822876)) (node (lf 32437673615371) (lf 139100906021045) (lf 4501501009324950700074) (lf 128654538260526)) (node (lf 811043) (lf 58829979639883) (lf 2040039) (lf 16912449626))) (node (node (lf 86321394720907) (lf 25841409253391) (lf 53332287348761) (lf 3342661)) (node (lf 47830836387863) (lf 12416639143) (lf 4722803383716721328160) (lf 95668115193886)) (node (lf 86322065875085) (lf 4228309039) (lf 139104127639757) (lf 138550679928886)) (node (lf 1368103) (lf 15906480269) (lf 136905641238745) (lf 128658296356966))) (node (node (lf 43433863667727) (lf 3288719405) (lf 136904298930389) (lf 10939924496)) (node (lf 118207768879239) (lf 101717107875993) (lf 893029) (lf 12215148598)) (node (lf 17044242358287) (lf 1745097) (lf 7449960495) (lf 15033172035)) (node (lf 7046897705) (lf 62128917192781) (lf 4722929499901061201980) (lf 7046897705)))) (node (node (node (lf 10134610055) (lf 96218878664843) (lf 5973385299) (lf 8658067577)) (node (lf 97316510998665) (lf 3959873587) (lf 68725718605853) (lf 102264782405656)) (node (lf 828746454143238280) (lf 103366643826858) (lf 132506789404873) (lf 16912449571)) (node (lf 53328528793617) (lf 14027399367) (lf 67077994725426) (lf 126458199326806))) (node (node (lf 2885804043) (lf 12684992683) (lf 423386749323591750) (lf 3244315)) (node (lf 14161240211) (lf 12685058197) (lf 6510338079) (lf 102265050841116)) (node (lf 85232590831888008332066826) (lf 139100905971869) (lf 129758144512170) (lf 102266795671606)) (node (lf 1859747) (lf 13691871370) (lf 1892535) (lf 128657893703776))) (node (node (lf 112710479126669) (lf 4058562945234340462606) (lf 66526963769429) (lf 3309923)) (node (lf 30238650327047) (lf 828762948696850582) (lf 123709823844560) (lf 10603839518)) (node (lf 121506572230797) (lf 279256166004293664) (lf 139104127393965) (lf 12482986042)) (node (lf 100617059377319) (lf 43435743043599) (lf 8389615723) (lf 131957099724906))) (node (node (lf 96216999387271) (lf 3288670225) (lf 123709622395033) (lf 9664225296)) (node (lf 100615985488007) (lf 136901614182553) (lf 1941733) (lf 1335374)) (node (lf 3468267126078467915790) (lf 1876181) (lf 1974385) (lf 16643981379)) (node (lf 12416589993) (lf 123709085556881) (lf 139104597410012) (lf 12416589993))))) (node (node (node (node (lf 1204359) (lf 15637749897) (lf 132506252353681) (lf 1056891)) (node (lf 783705509597364358) (lf 97318524493969) (lf 51133398278171) (lf 15369109520)) (node (lf 1253401) (lf 1531963) (lf 495453140528414758) (lf 15033172003)) (node (lf 10671571086) (lf 47834057990151) (lf 132507057856689) (lf 827470))) (node (node (lf 84122371432583) (lf 129205167055019) (lf 16443416787) (lf 8658034785)) (node (lf 936845489248256136) (lf 102816619585683) (lf 123709890928797) (lf 123155503644696)) (node (lf 972878684850651272) (lf 4094124085) (lf 9150634525732254580904) (lf 11677581358)) (node (lf 2214797329) (lf 14027399305) (lf 8121131061) (lf 15033172058))) (node (node (lf 11476770955) (lf 12684992653) (lf 972895731106496662) (lf 3244331)) (node (lf 99516339658901) (lf 279253966913945622) (lf 6376054815) (lf 15369207836)) (node (lf 102814874558603) (lf 516155) (lf 68727060930667) (lf 123157516910646)) (node (lf 1417385) (lf 14832738507) (lf 576527280542384216) (lf 15704342629))) (node (node (lf 43432789811215) (lf 792729753094504590) (lf 119311441764505) (lf 3342709)) (node (lf 87421443301523) (lf 8120639543) (lf 1859683) (lf 126454441230366)) (node (lf 990895282651873428) (lf 576493741410746400) (lf 9298240007367613317292) (lf 128655343566906)) (node (lf 127005875364007) (lf 4058707078016750108686) (lf 1007675) (lf 138555109113976)))) (node (node (node (lf 1335443) (lf 58827831877675) (lf 6107619411) (lf 1007727)) (node (lf 1187857) (lf 132503030800529) (lf 4501428942383386017818) (lf 136349106503696)) (node (lf 101715094462613) (lf 4501284810151336165402) (lf 15638257831) (lf 15435874339)) (node (lf 18144022470673) (lf 118210990497927) (lf 132506990543024) (lf 16107044942))) (node (node (lf 110511187435657) (lf 8633859947400709554314) (lf 14564368533) (lf 1056865)) (node (lf 5570224147) (lf 12416622771) (lf 139103053717661) (lf 131951596797976)) (node (lf 50029725442067) (lf 68723570860061) (lf 61030076801067) (lf 11677769774)) (node (lf 319523) (lf 8560262142083443769480) (lf 139104664330421) (lf 15704342618))) (node (node (lf 11476885643) (lf 1433647) (lf 48934106603545) (lf 3195205)) (node (lf 954862087519248530) (lf 101717107957911) (lf 53332555800609) (lf 136349911810076)) (node (lf 837755303000948874) (lf 4228341815) (lf 139104396091627) (lf 128655075131446)) (node (lf 1876141) (lf 14027432077) (lf 16712114409) (lf 16644874360))) (node (node (lf 25840603750407) (lf 96768768655502) (lf 136903762043081) (lf 83572547584016)) (node (lf 100615985504407) (lf 8120639529) (lf 128658163130530) (lf 138549069316126)) (node (lf 1302559) (lf 811075) (lf 7584210991) (lf 639043)) (node (lf 8486322021408760414342) (lf 62128917192783) (lf 2072701) (lf 8486322021408760414342)))) (node (node (node (lf 2617434119) (lf 90068884478223274941366282) (lf 118211795902611) (lf 909375)) (node (lf 114908697059469) (lf 1466419) (lf 68725987057755) (lf 10939990040)) (node (lf 119309428007063) (lf 103916399583387) (lf 66528037642343) (lf 16107462768)) (node (lf 2214846489) (lf 1646665) (lf 7852417075) (lf 123159664394326))) (node (node (lf 900812294652502150) (lf 4094009357) (lf 9003002018649834406036) (lf 3293443)) (node (lf 10403111059) (lf 12685090997) (lf 6510338139) (lf 10940022812)) (node (lf 50029859659787) (lf 103916399599773) (lf 4501501009324950503466) (lf 131953073193006)) (node (lf 1368227) (lf 50033081278475) (lf 2040023) (lf 15033213024))) (node (node (lf 112709673787531) (lf 4058562945784431853606) (lf 66526426882121) (lf 3211591)) (node (lf 47832447000599) (lf 100617327796375) (lf 4722803383716452892704) (lf 100066161770526)) (node (lf 103914386186389) (lf 4228309023) (lf 139104127639725) (lf 12482797626)) (node (lf 30239724216359) (lf 44535523139655) (lf 136905641107641) (lf 131956831289446))) (node (node (lf 87420906365067) (lf 3288719401) (lf 123709622493337) (lf 95667175669776)) (node (lf 118209782161559) (lf 136901614297257) (lf 958565) (lf 12482723875)) (node (lf 3468267126628559306774) (lf 1876169) (lf 7449927759) (lf 15435874371)) (node (lf 11879653543) (lf 62128917192777) (lf 4722929499900524331068) (lf 11879653543)))) (node (node (node (lf 11208351879) (lf 129204361732267) (lf 7852433491) (lf 8658067569)) (node (lf 114910844559501) (lf 3959840787) (lf 68725987057749) (lf 10201096216)) (node (lf 972861642219094152) (lf 103366643826842) (lf 132506789404841) (lf 16912769148)) (node (lf 6509830175) (lf 14564270279) (lf 67077994594354) (lf 128657222615126))) (node (node (lf 5033287691) (lf 15906218155) (lf 423386749323591702) (lf 3178789)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 6376087639) (lf 10469621788)) (node (lf 87421711769747) (lf 139100905906333) (lf 1062978719843958954) (lf 12214362166)) (node (lf 10773348927599370633250) (lf 1679437) (lf 1761463) (lf 131956428636256))) (node (node (lf 918828891648401546) (lf 97318524510375) (lf 66526963769417) (lf 3342691)) (node (lf 47830836371463) (lf 1515577) (lf 15101296856) (lf 117658348077086)) (node (lf 121508719730843) (lf 576494841190875184) (lf 9298240007368016167116) (lf 123157785346106)) (node (lf 96218610196615) (lf 61028197556239) (lf 8389615707) (lf 136355146301546))) (node (node (lf 96217938927759) (lf 7583703081) (lf 136904298930329) (lf 9664315408)) (node (lf 118208171532423) (lf 1116994424628740264) (lf 2007269) (lf 14362001443)) (node (lf 87421577519247) (lf 125358554317000) (lf 62129856946257) (lf 16912449603)) (node (lf 11879653513) (lf 132505178579089) (lf 139104597409980) (lf 11879653513))))) (node (node (node (node (lf 1335431) (lf 8560118009301034123400) (lf 1008921229187940496) (lf 1056879)) (node (lf 783713206245908618) (lf 132503030849705) (lf 4501428942933745877066) (lf 126453501706256)) (node (lf 48930482233367) (lf 33539064487979) (lf 495452590436827174) (lf 15033720928)) (node (lf 10671538318) (lf 56630151012359) (lf 132507057660081) (lf 1876046))) (node (node (lf 92919001325703) (lf 129204361715851) (lf 14295916693) (lf 1056889)) (node (lf 936845489248239752) (lf 819754100241744018) (lf 139103322218701) (lf 15369175064)) (node (lf 1269787) (lf 4094124077) (lf 9150666052578913616040) (lf 117659421818926)) (node (lf 6509830169) (lf 15638143177) (lf 112434676557187076642734132) (lf 827482))) (node (node (lf 10403045515) (lf 15906349229) (lf 1777753) (lf 3326259)) (node (lf 117108525703317) (lf 279253966913847318) (lf 6375989279) (lf 126454307012636)) (node (lf 102815008776339) (lf 516151) (lf 68727060930637) (lf 12214640694)) (node (lf 1482921) (lf 15906480331) (lf 576527280542384184) (lf 15705350250))) (node (node (lf 43433863553039) (lf 96768768688294) (lf 123709622509769) (lf 3252619)) (node (lf 100615582834835) (lf 66524279136297) (lf 7181492323) (lf 128653464518686)) (node (lf 990895282651873420) (lf 581699) (lf 7584211051) (lf 131953878499386)) (node (lf 127005338427527) (lf 1712209) (lf 8255266907) (lf 127005338427527)))) (node (node (node (lf 89070240874630) (lf 32438747488267) (lf 50033618214931) (lf 1007711)) (node (lf 44532435656719) (lf 797232803100295312) (lf 1810525) (lf 138548129792016)) (node (lf 119307280507029) (lf 4501284809600976371738) (lf 15504007335) (lf 15436374118)) (node (lf 2214846493) (lf 127007083520135) (lf 132506722107568) (lf 16643981390))) (node (node (lf 110512261177481) (lf 8633913990596238000266) (lf 16443482325) (lf 3162371)) (node (lf 10134659219) (lf 12685058227) (lf 139103053652125) (lf 136349643374616)) (node (lf 50031738724379) (lf 8389107741) (lf 58830516477995) (lf 15369355310)) (node (lf 352291) (lf 1663051) (lf 1135043461982748852) (lf 16107044954))) (node (node (lf 13624369291) (lf 26941189349415) (lf 53332287348809) (lf 3227973)) (node (lf 1237015) (lf 12416639155) (lf 4722803383716721393744) (lf 138548935098396)) (node (lf 837756402512576650) (lf 4228341807) (lf 132507057873101) (lf 131953610063926)) (node (lf 1876149) (lf 15906611405) (lf 16712114393) (lf 16912449637))) (node (node (lf 43432789794823) (lf 96218677297294) (lf 119311441666201) (lf 85771570872336)) (node (lf 118208171548823) (lf 8120639513) (lf 827491) (lf 11677319203)) (node (lf 18144022454295) (lf 11953940565911115726914) (lf 7449960551) (lf 14362001475)) (node (lf 3825541159) (lf 53331750412305) (lf 4722929499901061333084) (lf 3825541159)))) (node (node (node (lf 9597689991) (lf 90068884532266470469812234) (lf 14228807826) (lf 778303)) (node (lf 114908697059465) (lf 32439284441139) (lf 53332555816989) (lf 95667712540696)) (node (lf 119309428007061) (lf 102816351084699) (lf 108807456308923179341512744) (lf 16643981347)) (node (lf 53328528793625) (lf 5436416071) (lf 8255201331) (lf 14362124374))) (node (node (lf 1138699) (lf 7315365933) (lf 1761367) (lf 3326211)) (node (lf 12013723795) (lf 12416622741) (lf 6510338135) (lf 95667980976156)) (node (lf 50031738740763) (lf 139100906021037) (lf 4501501008774590709802) (lf 136351119769646)) (node (lf 1400995) (lf 58829979607051) (lf 2039991) (lf 15369764960))) (node (node (lf 112710479093899) (lf 4058562945784431853582) (lf 48934106505241) (lf 3318163)) (node (lf 30238650327059) (lf 12282388647) (lf 4722803382616941264928) (lf 102265185058846)) (node (lf 121506572230805) (lf 4228243487) (lf 139104396091597) (lf 12482887738)) (node (lf 30239724199943) (lf 61028331806795) (lf 1121530463204868280) (lf 136354877866086))) (node (node (lf 96216999387275) (lf 3288719377) (lf 136903762026649) (lf 100065222246416)) (node (lf 100615985488019) (lf 136901614297241) (lf 1876195) (lf 12483584058)) (node (lf 3468267126628559306766) (lf 1745101) (lf 7449927727) (lf 15704342595)) (node (lf 12416524455) (lf 62128917192721) (lf 139104664527069) (lf 12416524455)))) (node (node (node (lf 13355835527) (lf 102815948431499) (lf 7852499029) (lf 8658067553)) (node (lf 792713258540826760) (lf 92484965266054652776169490) (lf 68725987057741) (lf 10201186328)) (node (lf 972878684850667668) (lf 103366643761306) (lf 136905372803273) (lf 100067235512366)) (node (lf 2214830105) (lf 13490512009) (lf 67076786634802) (lf 131955757547606))) (node (node (lf 2885902347) (lf 12685025453) (lf 423386749323493398) (lf 3227941)) (node (lf 86321931657363) (lf 16443154581) (lf 6376087631) (lf 117658213859356)) (node (lf 87421711769739) (lf 851282596235411612) (lf 129758144315562) (lf 12214452278)) (node (lf 1384611) (lf 5436448843) (lf 136354878636214) (lf 136354475212896))) (node (node (lf 918828892453707914) (lf 97318524510351) (lf 66526963769369) (lf 3211625)) (node (lf 47832447049751) (lf 3825655861) (lf 15101296848) (lf 10603937822)) (node (lf 121506572181645) (lf 576494841190875168) (lf 9298240007368016167084) (lf 12483076154)) (node (lf 127005338443943) (lf 4058707078566841499718) (lf 8389615675) (lf 138554169589866))) (node (node (lf 96217938911371) (lf 7583703057) (lf 136903761928345) (lf 117657408552976)) (node (lf 118209782210711) (lf 1116994424628740248) (lf 1892455) (lf 14362632278)) (node (lf 87421510402190) (lf 47834058006599) (lf 62129856913457) (lf 14362001486)) (node (lf 15637815465) (lf 132506252353737) (lf 139104597278908) (lf 15637815465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9e2b4856b0f11 0x1fa61b3836d0a05 0x14160d681b30a09 0x1cc23f5c3a106f9) (w 0x1cd23f6c7d50ada 0x1fb63f685690aee 0x141a3f7c27706c5 0x4dc0ba47f183b2)) (q (w 0x11bc1be47f38696 0x1fde28a85c48feb 0x1fe61a483470e3d 0x18623fdc34b02f1) (w 0xb9416147fd8ad2 0xf0c3f547ff868e 0x200e112826e9003 0x1b2a402c27906c5))) (q (q (w 0x2d40c248078652 0x89436b4809830e 0x144c2e2480b8da6 0x179c2f4875a901b) (w 0xd141a3873a901f 0x159c2b787d49023 0x205609b81769027 0x1a0a40bc21104ad)) (q (w 0x1c8240cc19d0332 0x622390c349068a 0xcac1ae481b81fe 0xd3c13c8254903b) (w 0x207e28a85ca869f 0x12c29f48218c36 0x8f42fe482384d6 0x15342c448258476)))) (q (q (q (w 0x20a61a58360904f 0x61a415c47b09c1 0x3bc0c1482d81de 0x20c63698727105f) (w 0x1fc419c6ff001d 0x11ac077811c906b 0x20e603f800e906f 0x1ce241dc71f0de6)) (q (w 0xd8241cc71d1072 0xffc270483d868a 0xd361a686d6907f 0x21063ad85dd0ed5) (w 0x1f02421c62d0eb9 0x18b43d248458c42 0x1c0e381800e908f 0x21263ad8143028a))) (q (q (w 0x3a425c71d001d 0x1bdc00747078e0e 0x213609e813f0def 0x213e25384a306f9) (w 0x1e4a3fac4650fe9 0x1dfa428c4bf0986 0x1dfa429c4bd097e 0x1b7242ac6db098a)) (q (w 0x215642a84c70986 0x17ea385c70b001d 0x17ea42bc4fb09fa 0x21661be85b10796) (w 0x3a42dc0b50205 0x86c135485d8de6 0x1d0417287a090bf 0x1d1417287be90c3))))) (q (q (q (q (w 0x21962ec85f290c7 0x1bfe3cc86ff03a1 0x17f2433c64b06dd 0x742434c4fb09fa) (w 0x1b6a38ec7d10e3a 0x1b52435c6e90ad6 0x1fc0c2486d868e 0x21c6072818290df)) (q (w 0x1bcc0078873828e 0x51c38146f38e76 0x89413348758292 0x21e603f818890ef) (w 0xd1c39f487b8292 0x21fe112853e90fb 0x213a440c3470e89 0x1bb4374888387fe))) (q (q (w 0x189c37548858dc6 0x22262068488910f 0x1d3a445c6270f41 0x220e3a487531106) (w 0x223637086250dd5 0x223e31686270f7d 0x203c3b285eb0f59 0x1ba42b386e6901f)) (q (w 0x224e0f2826e9123 0x225637285750db5 0x225e36d85710dcd 0x226619583290d9d) (w 0x1ce244dc5d90c31 0x1f7a44ec6b7065e 0x1b4a44fc6c9065e 0x3a450c34b0692)))) (q (q (q (w 0x55c06648a38de2 0x1e6a452c0b10862 0x3a453c77f0aea 0x139c37346fb8df6) (w 0x22ae15880cc9153 0x1492456c22304d5 0x22be2c6858b0746 0x22c62b785690fb5)) (q (w 0x1d8c37281290d8d 0xe841d3858e9167 0x1f6c2b98734916b 0x15b42b38732916f) (w 0x114439b48b7916e 0x15cc3dd48b98e4e 0x126c3d248bb8e56 0x14fa45ec6c30f82))) (q (q (w 0x159245fc23b048e 0x1722460c4fb0796 0xcbc1af48c38b46 0xc040e382fe918b) (w 0xc0614d830a85ff 0x231e273860f0b35 0x1160228049013d 0x23260e281cb05f9)) (q (w 0xa3a465c1a306bd 0x7dc0f548cd83f6 0x233e205859883d7 0x183c468c29b0b35) (w 0x23560a3818291a7 0xeb246bc13d0305 0x12d43c048d98406 0x3e400748db8972)))))) (q (q (q (q (q (w 0x13ec2b148dd81fa 0x237e304881e8ac7 0x238615682b50639 0x238e3c184bf0f49) (w 0x18f4472c6690c5d 0x1a02473c1bd0002 0x1baa474c87500f2 0x236c47148eb8b46)) (q (w 0x168c2d987a091b7 0x332471c7a30f36 0x16e43d048ed885a 0x16d43cd48ef8fae) (w 0x962477c8ef0b66 0xb943ee48f184ee 0x23ae47586ec91e7 0x219247ac27704ad))) (q (q (w 0x18bc00048f7865a 0x15142fa462f8c62 0x23e62d1859c8c63 0x8ba47dc2e9058d) (w 0x23f6137826d0472 0xd8a47fc27106c1 0x6dc137490184e2 0x23f647e8903836a)) (q (w 0x241617182e50d5d 0xb1a483c2e50e3d 0xba42e4490983b2 0x24360ec825a9217) (w 0x243e0dd84f709d5 0x2446026804f0a81 0x17d2489c5430a75 0x168c3df49158a86)))) (q (q (q (w 0xe8c20349178b6a 0x150248cc58b0b1a 0x96248dc0490096 0xb941b1491d83b2) (w 0x24862a6853a923f 0x9aa491c32906bd 0xa6c1614925844a 0x24a619185fe924f)) (q (w 0x167a495c54d0bf5 0x16cc275492d8536 0x24c62dd84ea925f 0xb12499c42b0b61) (w 0xb1249ac2e901a2 0x33c16349378536 0x180415e85fa9273 0x8ec11f826a9277))) (q (q (w 0x24fe0fa826a927b 0x9bc0fa802103d9 0x134137494184d6 0x102c2cf48fd91fa) (w 0x250e1d482068817 0x135a4a2c51b0b11 0xa5416144d787ee 0x25261918360928f)) (q (w 0x16224a5c0f90305 0x10bc300494d8a86 0x25462d18790929f 0x172a4a9c27104d9) (w 0x9dc34549558a26 0x255e12682790e6a 0xa4a4acc42906f9 0x7fc292495b8396))))) (q (q (q (q (w 0xdf24aec5890b1a 0x23ea4afc46108ce 0x11e41be48fb8c2e 0x258e2d1859892c3) (w 0x17ba4b2c95f09c1 0xa6c2ce49678a86 0x23ee0ec88fa92d3 0x3a4b5c22704dd)) (q (w 0x12fc3d446958d2a 0x2394325496d8f0e 0x239a325c36f0002 0x1ec214bc2970532) (w 0x3a472c78f097e 0x12fc37d41bf837e 0xffc1be496f8e06 0x25ce03a818492e3))) (q (q (w 0x25d63a184bf0e7d 0x25de34f84bf0d45 0x25e627083c909b9 0x25ee1b883770906) (w 0x21443c084bd0efd 0x137c1d084dc90a3 0x25fe21585fa92fb 0x260639284c30e4d)) (q (w 0x260e3c9812f0d7d 0xbe0e4802f06f9 0x13521cec39d0721 0xf9c1f0498587ee) (w 0x2626194883c930f 0x1eba4c5c5eb0f5d 0x34c0ba498d8bce 0xcac185498f898a)))) (q (q (q (w 0xfec26f499186a2 0x12d430f86189327 0x13ae2dc84ea932b 0xec61d883b50c95) (w 0xd7a462c6211189 0x18ac30c49978c4e 0x144c2d085c49333 0x11ec23a837c9337)) (q (w 0x25862398960933b 0x122a4b8c3f912e1 0x267e2f383b30256 0xc6a4d0c3b30a6d) (w 0x5da4d1c2b3057a 0x117c2e549a580ca 0x5c01a49a78a2a 0x9ba4d4c0a70146))) (q (q (w 0x804019493f927e 0x26b617785ca9357 0x1ca24d7c7ed0c31 0x35421f49b18bba) (w 0x26d603a817e9367 0x13424dbc12b02e9 0x37c0ba49b9892e 0xfac26a49bb86aa)) (q (w 0x26f624a84d087d7 0x13524dfc5130a05 0x123c26849c187de 0x27161f786749387) (w 0x17ba4e3c383087d 0x128426849c9892a 0x27362ba86189397 0xce435b49cf8e62))))))) (q (q (q (q (q (q (w 0x274624a84970e72 0x1a5a329c65306dd 0xd5438f49d3823e 0x1fde3fb873493ab) (w 0x1a5a4ebc5150a05 0xf9c26949d981ea 0x277624a84ce93b7 0x1cc24efc5dd0c31)) (q (w 0xe0c1ef47f78fee 0xcb4097830a93c3 0x279642784dc93c7 0x26424f3c1a709a1) (w 0x11644854991826e 0x27ae48385ca93d3 0x18624f6c3830875 0x193c1b749ef8982))) (q (q (w 0x27c60d384d48c9f 0x27ba328c65106dd 0x67c1af49ef8bba 0x188c2e249f385de) (w 0x1e400749f58a2a 0x4fc46e8187027a 0x20c436986b70cea 0x1bc40ce81a30352)) (q (w 0xe0c28146f1886e 0x14e402883ba9063 0x275436948dd8a76 0x241c17789d893ab) (w 0x276625185fa920f 0x123c24a85fb0e71 0x137c21484e093ef 0x27ee28c858893f3)))) (q (q (q (w 0xd8a4fec61d0c31 0x2cc45549ff85c6 0x7a60da81e89157 0x13b22d8c4fd0b61) (w 0x6e415344ed8376 0x8ae0db822a854f 0x8b2117c1b7045d 0x6d40f6422d836e)) (q (w 0x16be27e85ae83db 0x149a2b0c4fb0ac1 0x13ec2b2452789f2 0x157627d855c8acb) (w 0x14922afc4fb0abd 0x6d40f5452589f2 0x24ce27e893283d7 0x24c2497c1bb125d))) (q (q (w 0x6ec27549318376 0x8560d7821489d7 0xe2228bc4f10a2d 0x6bc10b438986ce) (w 0x169e27a85a6842f 0x152a14fc1b1053d 0x13cc2a4454b89e6 0x13a60d984e889e7)) (q (w 0x25aa2a4c4c10fe5 0xd1440e47f380fe 0x240e4818940903b 0x26524a0c6291309) (w 0xd5449a496b8bba 0xec61b483b0926b 0x13524c2c62d09a1 0x131c4d249958972))))) (q (q (q (q (w 0x280625a89bc934b 0x122225dc4bb02e9 0x188444d4a03896a 0x269e31289a69137) (w 0x21624d9c4531365 0x18a426b485990ae 0x18d631a800089af 0x231bc6370001)) (q (w 0x18f40de40018c66 0x18f631f81bc8c67 0xdba0dec6410379 0x19a432c436f8c9a) (w 0x18e633486388c7f 0xdba320c6690c85 0x199c000436f8cd6 0x18f6333863c8003))) (q (q (w 0x18d2321c6670c9d 0x195c32846358cae 0x191e32486468c9b 0x3a31bc6490c6d) (w 0x70c00741b5836a 0x6ee0dd800e8387 0x3a0d5c1ab001d 0x6e400741b7836e)) (q (w 0x7060e0800e8373 0x3a324c6f9001d 0x1b44007464f8e12 0x195e387800e8ca3) (w 0x3a32cc715001d 0x1c6400746678d6a 0x19ae389800e8cd3 0x742007c673001d)))) (q (q (q (w 0x2c0e84007800e 0x3600681d08017 0x746277836d09d1 0x2072274c4f709d9) (w 0x13144dd44ed8c42 0xd3e2b6834e8ce7 0x27ba35ac61f1401 0x112c32646d18c3e)) (q (w 0xecc4f0445588aa 0x15bc30c464d8ade 0xf9c32687248df3 0x2c00381b88e13) (w 0xd7c49487388e1f 0x1c562f386188e27 0x40238cc3b3090d 0x134116481d8036))) (q (q (w 0x26ee0a5831c9253 0xc8418e823b0459 0x27be195883c93c3 0x1232502c1370615) (w 0x123c2434a078766 0x35421e4a098766 0x4ac3394a0b8e3e 0x283e2ab895c941b)) (q (w 0x186238ac5710e29 0x15c430c48b7916e 0x163c12185629423 0xbbc1af4a138b12) (w 0x1c9425f8728942b 0x28660a0831c942f 0x286e1c2837f0c95 0x287607d80f70375)))))) (q (q (q (q (q (w 0x32a4cfc49b133d 0x58c0b380af0576 0x12a44c94a1f8306 0x2886024822c9327) (w 0x228a511c9010b19 0x2896005800d000e 0x1232513c2ef0b91 0x4ac4c74a29824e)) (q (w 0x28ae06f8178931f 0x1c22516c89d0be5 0x28b2384c725097e 0x1ca42f184a5091e) (w 0x128c39c87370b46 0x1662516c72f06fa 0x150c46e4a2f89ca 0x22743fc85f5116e))) (q (q (w 0x16dc39485e30e72 0x1294251890f091e 0x16cc516872f06fa 0x16d44c048b7945a) (w 0xd7a45bca2d116e 0xb7444e81a10ff2 0x1ccc46e85830bae 0x1adc20287090cea)) (q (w 0x27e42d987310e52 0x128c2db85b50e4e 0x22dc2d9890f094a 0x1cbc1be842f0852) (w 0x4bc2444709945a 0x28b62f18618916f 0x178c24d832f0be5 0x3dc4514a318b46)))) (q (q (q (w 0xce42ff4a3381f6 0x28de11e8564946b 0xb7448382ef13a5 0x274e2b58618920f) (w 0x13724d7c5b9135d 0x168c3fb4a398e12 0x28ee00e81b48fef 0x1fe42dd881f0e61)) (q (w 0x282a51ec73505de 0x28f451687ed0b76 0x11d434b84470e6e 0x28e42308727081a) (w 0xec2505c72f06fa 0x28fe1c28a3d86fe 0x16ec39289ed0e61 0x1c9c20684470ff2))) (q (q (w 0x2906397837d08c2 0x15d438f85bb0e61 0x1c4c2d186191216 0x10143928675034a) (w 0x1a5c52082ef13f2 0x28e422384750856 0x1cdc384872f06fa 0x2372389ca0b0bc6)) (q (w 0x16e43984a0b8a9a 0x27b2521c9cd1483 0x1e40c349ed881a 0x291e2d189f4948b) (w 0x1862524c4e70a61 0x274c39a4a4b8bc2 0x1c4e3898728949b 0x1c4c26e84611301))))) (q (q (q (q (w 0x1c26384872f06fa 0x1c4e2b883b307bd 0x28e247bc49b11ed 0x1cbc1be870908e6) (w 0x260620685988e13 0x162a51cc5750e61 0x28443994a4f8aa2 0x294e15e860094a3)) (q (w 0x16c242cc93b10b1 0x25e438442bd857a 0x295e2f1848694ab 0x5040c1810f02c5) (w 0x43e1a586d30e42 0x28be2f18a2f0a71 0x28be51787190e65 0x168c2f18727081a))) (q (q (w 0xf141e7848f0e6e 0x291c39a4a598e12 0x29642dc873112ba 0x1c2439783cf0792) (w 0x126c5174a598e6e 0x25ec206810f0d6e 0x1cdc2d185e30e4e 0x137c1e683cb0786)) (q (w 0x43c2dc87f6821f 0x1c2452c84df07f2 0x2162087c4470e6e 0x1ce425384df0796) (w 0x1c943848377021e 0x1622087ca550e52 0x1fde2d1854f101a 0x1fdc26f8a090e65)))) (q (q (q (w 0x1c242068a4d07f2 0x1c9a406c7370bc6 0x111c2f1880d1486 0xaf4300480d8e4a) (w 0x137c1e588598bf6 0x43c4068739094e 0x2954394870906ee 0x20361e28538821f)) (q (w 0x2612504c72f1449 0x2ac31b4a258346 0xecc29a848d007e 0xe142498653145f) (w 0x10ec21e848706fe 0x1ccc20c85710766 0x150c2ab854d06fa 0x1bbc391872d0e5e))) (q (q (w 0x162414684069487 0x1cc452cc51d0b16 0xcf450486190aea 0x180435b85ad06ee) (w 0x123c24b89f710b2 0x1c942f1840d1486 0xf542674a438e56 0xe221eac43b090e)) (q (w 0x178c4e940138026 0xcf452c8a088713 0x145a2d6c5ad06ee 0xecc52441f383e6) (w 0x150c2a687330a2f 0x16e452187269493 0x15d42b587310e6a 0x27aa521c725145a)))))))) (q (q (q (q (q (q (q (w 0x25742c485bb0a26 0xf9c38a87330a9a 0x1cd439c872f099e 0x27ae39b85e313a6) (w 0x27aa1eac40d07a9 0x1ca4392872b1486 0x241c1af49eb8e72 0x216430084330646)) (q (w 0x27de247873713ee 0xf841ef84e70025 0x153439983b30a62 0x27dc2a183890e6a) (w 0x15344fb40138bc6 0x15ac2b887350e66 0x132c1b786550026 0x1c8c3968493099a))) (q (q (w 0x116c228845d1172 0x12bc1be40138e6e 0x132e3008389895a 0xc8c48382bf0bf9) (w 0xa2c504836106c6 0x163433a8271051a 0x133626983e707de 0x167a32ac5e31491)) (q (w 0x15d4520490789ca 0x22e43948725145a 0x17f24f5c72b13d6 0x68c2d086b70676) (w 0xa2c2898a090b8a 0x19d42c68589051a 0x134426783e707de 0x10a44bf46758e72)))) (q (q (q (w 0x195632a8a4092ff 0x22e24fbc97f10b1 0x1cdc22f86970de2 0x13362a684cc8de3) (w 0x17bc432823709e5 0x198c26687390b46 0x1bc426983e90c86 0x111c39a87230e5a)) (q (w 0x1cdc22d845d1172 0x16e44ae42378e66 0x274c5088236899b 0x1ce42a68674846f) (w 0x17bc289894c89e7 0xf9c27985a30b8a 0x1cdc11b8a51099e 0x4a11bc9d30e6a))) (q (q (w 0x8dc24a8739088e 0x13ce32a87388027 0x190e4f5837310b1 0x13ce27987390992) (w 0x150c2a68a2f0e65 0x194c32186ef0e46 0x10f421d838506fe 0x1cb42798727081a)) (q (w 0x124c24784c90e46 0x8dc24a87390922 0x4e00989d30e6a 0x17ec30083730b59) (w 0x1cc4399854d10b2 0x1adc00985750ae2 0x123c24a84970e72 0x13244e98735046e))))) (q (q (q (q (w 0x16341d1858a8027 0xdfe138883c846f 0x197c2e281f30b91 0x4c39441f386de) (w 0xdbe1f684d48027 0xa9a279c9c51329 0x190e18f85ad855e 0xe9c41346558642)) (q (w 0x178c394465f8742 0x51418f40138026 0x1fda33ac2290cc7 0x1cdc1fc8a55088e) (w 0x1bc6009872b0e12 0x29423fbc97109bd 0x16ec51c46f18de2 0x1a5c485871f145a))) (q (q (w 0x1ca4270844708f6 0x1cac1ff87370b46 0x1bc639c86f10026 0x2932485c2210ac9) (w 0x1bc639c89b10de2 0x242e2a0890b0a71 0x25363fb846109b9 0x26560878467107d)) (q (w 0x26c61b8851b1425 0x20fa087c97d021d 0xe141d849c58cbe 0x10f4220844b0763) (w 0x4b43698183019e 0x122424381270256 0x1cdc377872d081a 0x26ba096c5e3072a)))) (q (q (q (w 0x178c0968727132a 0x213c25586b70e52 0x1bc4397810f091e 0x2162009c0130e56) (w 0x2bc066410f8aae 0x2822096c123024a 0xecc1f046ef866e 0x15041e78a368de3)) (q (w 0x191410a472d8a72 0x155c2fd42158c7a 0x11b4231837c8c7b 0x11fc23b837c88db) (w 0x10a41e487ea88ff 0x1fae2a785888c8b 0x26562aa83370c01 0x26be2d583330bfd))) (q (q (w 0xc6c18f80b9054d 0x155419e860093a7 0x4e2d9801293d7 0x273a508c02b0245) (w 0x4e39485e30026 0x1c261b983770e11 0x1faa4e7c971104d 0x69c4c247eb92e2)) (q (w 0x28be14585909427 0x12ea51bc2470bfd 0x16404f44bb819e 0x29060d184d29473) (w 0x1bba521c5590bf9 0x153c1be46ef856a 0x2936206843a9493 0x2162528c5e10df1)))))) (q (q (q (q (q (w 0x120252ac37d0aa6 0x29662a6865f12fe 0x219252dc0c30179 0xdcc25848658b46) (w 0x133c2be85ee94bb 0xf144ac457d8b46 0x197c4bf837c94bf 0xddc2404a618a9a)) (q (w 0x4c392448186e2 0x298e14a859e8027 0x43a532c5a30b89 0xddc2b0410f86ee) (w 0x29a6206843c94cf 0x60a535c13d0301 0x213c52a4a6d81ee 0xa7c323865294ab))) (q (q (w 0x191e4f68730853f 0x122a537c62d0e55 0x188439c4a71892e 0x11e44274a738026) (w 0x17ea53ac4e109be 0x18ac39a4a778b9e 0x14643234a798026 0x11a42ab87270b12)) (q (w 0x191e397844712c2 0x16d4393840d090d 0x147c41387330766 0x191c26d848f109e) (w 0x1c9439486050e5e 0x189c39b464794de 0x4c323801314f7 0x29ea323ca7914e6)))) (q (q (q (w 0x1cbc1fc801312c2 0x160e2c185fa94f7 0x25c42518a7b09b9 0x1cbc5398a790c8e) (w 0x295a009c01314de 0x174c2fd4647881a 0x17f2397c5570b12 0x182c2f84a578486)) (q (w 0x3b40c34a6f8c22 0x29e62ee874294e7 0x29ee3a685710e7d 0x217253ec223063d) (w 0x82412b4a7f827a 0x1ae44c4873a9503 0x2a1625089849507 0x1d42543c56b0e7d))) (q (q (w 0x8941904a8985de 0x2a3602681b69517 0x2502547c20904d5 0x4fc53f4a9188be) (w 0x2a4e114832094ff 0x1cea54ac27f06c1 0x176c3184a978bbe 0x2a6613c83608c63)) (q (w 0x2a6e25484a506f9 0xc82512c4971449 0x217254ec31f055e 0x2a7e3a4800d0016) (w 0x259a550c4a30c01 0x25843a885890b46 0xdc430686070e92 0x15ac3a788270ea6))))) (q (q (q (q (w 0xe9c1d085710e9a 0x133c1f7867692cf 0x181c22388b50512 0x1d142bc871f0c26) (w 0x259e2b5874f12ce 0xa2433b81a71381 0x11e434c8745116a 0x181c223874908fe)) (q (w 0x15ac3a783710c26 0x7ca551c5790e3e 0x15d4303849f093a 0x289c34c41f38ad6) (w 0x1cf40f9874508f6 0xe5430384470e8e 0x2a8c3a885a312ce 0x15ac3a788270ea6))) (q (q (w 0xe9c2b8874d0742 0x1c54f41f38e7e 0x243c406892a872b 0x153453085190ba6) (w 0x17442c4449d904e 0x12541ea873e893f 0x258423687450e82 0x12743a9849f0a9e)) (q (w 0x183430384470e92 0x27221eaca7b0c26 0x12762d1860d0c0e 0x10a424e84df0e89) (w 0x153c2a6837d0ea6 0x29ec0f987490a86 0x181c2238a64893b 0x1d4424e85890a26)))) (q (q (q (w 0x133452c449f87aa 0x1d4c530810f109e 0xf543a8849d093e 0xf5653d81f30e92) (w 0x99a24ec5750e7d 0xf543a1449f8a1a 0x127624e874a87ab 0x1d3a3a3c3390c01)) (q (w 0xf561ea8967950e 0x27724e4c07b04d9 0xf9c52cc6130c0e 0x1d3c1fc87450e86) (w 0x299622383d50ad6 0x29943a985b3021d 0x15d43a587490c8a 0x29961ea856b0e9e))) (q (q (w 0x184c303844713b9 0x1d3c495875307ce 0x29941be842b0ad6 0x1d241ea864503e6) (w 0x181c2d18a2693bb 0x11cc4ce87510d32 0x1d4c3a189dd0e8a 0xf5432284471256)) (q (w 0xdf4215856b0e9e 0x7ce3a481f314ca 0xc7a1eac28904d5 0x7cc39f49dd844a) (w 0x289e487854083e7 0x29ea532c28304d5 0x7b413741f383e6 0xabc2ff4aa3927e))))))) (q (q (q (q (q (q (w 0x11cc3f58960954b 0x2a9e144826c8fd7 0x2a7a554c1410309 0x14443a981df0666) (w 0x1d2a54fc4e91186 0x111c2d98aab93da 0x185c2238a68955b 0x2abe06787410e86)) (q (w 0x185c3a18aad0b7d 0x2043794ab18e82 0x18445144ab3830e 0x1d4a514c7430c2e) (w 0x2f418888c30bfe 0x10a4216842b0842 0xe7428883a70906 0x624040883b04c6))) (q (q (w 0x2acc34c82ef1452 0x1d4455884e9081a 0x182c2238223155a 0xd241a288110c2e) (w 0x1d041a586d50ff2 0x1d0c39f83b3155e 0x7fc24f442b8e9a 0x1d4c19b800d153e)) (q (w 0x1d442df82ef1186 0x27b43a585b30e92 0xc7c1518ab30d32 0x20ec1ce81470642) (w 0x182c223807f0102 0xd241a288110c2e 0x1d041a586d50ff2 0x10ac3a1873f155e)))) (q (q (q (w 0x28a60f38aaa873b 0x9bc0a4814710ba 0x1cfc215839d0312 0x1fe44088617088e) (w 0x1d043a1834b0daa 0x28a4137439d955e 0x2172215c2250102 0xeea514c149028e)) (q (w 0x2a7e2a0853b078e 0xc8403f8295120e 0x1cfc2158a290312 0x185c3088447081a) (w 0x1d043a1834b0daa 0x1fe41ce8225155e 0x110c0c3439d9022 0x20451481828857))) (q (q (w 0xd2c36a84430856 0xe761ce88110ff2 0x5aa1cac7490729 0x26a2215c1670162) (w 0x81605382050756 0xeae11f82430c01 0x99a221c1f903d9 0x2e418d490783be)) (q (w 0x8fc2c649a9863e 0x594122805c9557 0xecc2454aad82c6 0x5da558c73f155f) (w 0x16c2559c12b0982 0x150c2994425884a 0x2ade15982a6956b 0x2ae605b801b0371))))) (q (q (q (q (w 0x2aee0e28283115d 0xd0a55ec2e306bd 0x2afe11f82af855e 0x239a560c0b70371) (w 0x88c32a42338466 0x2b1613f89ee9587 0x2b1e0db81b504dd 0x2b2607e80f90e05)) (q (w 0x2622565c0fd030d 0x3e434a49898342 0x21841b14acd8d42 0x2b460ec8656959f) (w 0x17fc2fe83cf0961 0x2b5613c89fe95a7 0x2b5e1b684ef11cd 0x159256cc2110611))) (q (q (w 0x9e412b4adb848e 0x3ec07b883295bb 0xc004810095bf 0x2b8e0e9825495c3) (w 0x2b9607280eb0e05 0x2c40c14ae7830e 0x2bae13b836095d3 0x61a576c5a30f65)) (q (w 0x22d452449399272 0x4fc0c24a498b1a 0x2bc6273859a95df 0xf1e29d83c70a81) (w 0x2bce03380730ce1 0x2bcc36d80630cf9 0x236c234885495e7 0xd5c1a986d495eb)))) (q (q (q (w 0x2bde039817886af 0x1af257cc1410305 0x2bee3ab86db0252 0x206257ec5510a75) (w 0x18ac3f14aff814e 0x2c0e1c183e49603 0xf1c29d8adb063d 0x185c3088a7095b7)) (q (w 0x2c162db876894e3 0x2c00381b704cd 0x2c1e0058007036a 0x1d8400580070ded) (w 0x2c00387029613 0x2c3604081869617 0xd3436a4b0f81d6 0x185c308848a869b))) (q (q (w 0x2c4e2d188f69623 0x7402389a90ca1 0x86418f826b04ce 0x99c0238a3a962b) (w 0x10345014a3b84d6 0x2c660068b08962f 0x2752538c3b314e1 0x52418f435786ae)) (q (w 0x2c6e4d48a3a93ab 0xc7a583c00d160d 0x2c7610c8b1b9636 0xd9258fc34b10d9) (w 0x10342ce4b218342 0x2c9621184169647 0x1b8c003800b0ca1 0x2ca61f886f0964f)))))) (q (q (q (q (q (w 0x2c9e371800d164d 0x2cae2fe842f0b61 0xb3c18d4b2d8c02 0x1b5c11c823f165f) (w 0xb4c1334b31964e 0x1b5c59382191662 0xbcc17888a1068a 0x18545944b31963e)) (q (w 0xd2c5984b298c2e 0x163c1e585629663 0x51c0c44b338b16 0x2040e14b3581ca) (w 0x2040db4b3780fe 0xa0c133826d0436 0x18541c185069673 0x2cf61f784d29677))) (q (q (w 0x185c30a83ef0de1 0x2d060c18b30967f 0xc6a5a1c931153d 0x7dc1334b45856a) (w 0x2cac4ca4b4783f6 0xf92595c3370aaa 0x2d2630b86150766 0x2d225a5c611162d)) (q (w 0x2cfc43e4b498706 0xcdc4e94b4d80c2 0x253e4a785b0969f 0x14ea5a8c0290239) (w 0x2d5610e8b538aaa 0xc7a5abc0810311 0x6125acc219127a 0x3b407580e51076)))) (q (q (q (w 0xd1c1a48b311682 0x2d161568b449683 0x1fe439d8b0f1451 0x2d041a383451662) (w 0x16be4a785ae96b7 0x253e24a84970d9d 0x1c1a5aec1e304dd 0x2d7e3ae8149028e)) (q (w 0x2d865988a7316b5 0x1d8a5b1c1cd1685 0x16f42dd87591606 0x1d6c5b187650766) (w 0x185c30a81470eae 0x2d845ad807f00c2 0x70459883451682 0x2cc45b0808100fe))) (q (q (w 0x1bbc2ad85fc9607 0x111c4ce88c30e72 0x1c2406685b1023a 0x156e39b81cd05ba) (w 0x1cac5388b430e65 0x182c00b87250ab6 0x3b417982f1024e 0x1ca45ad82f7039a)) (q (w 0x1adc0a381491146 0x2d0459887210282 0x1c265b08b030692 0x2c0e0a387610019) (w 0x2c325b1c4971695 0x2d961a48a0901da 0x1f41388b21001d 0xc6c1378b070646))))) (q (q (q (q (w 0x1c2c0dc81b50cce 0x2c240a4814116ca 0x182c3848a091606 0x2d041a4834505ba) (w 0x2cc45ad82f305e2 0x2c0c5b281b68e13 0x1caa581c04d068a 0x5c3928a710ab6)) (q (w 0x1ca435b873316c2 0x182c0a082210432 0x2c0c07681270692 0xbc417b82f30e12) (w 0x145988b4116b6 0x78c040826c8ab7 0x2c0c11c855b0e42 0x2d045ad82f105e6))) (q (q (w 0x1daa2adc7091662 0x16bc4128b110936 0x1aec3ad87570766 0x1bdc10e813d0eca) (w 0x13409383450e42 0xbcc581823d0476 0x2d045ad82f105ee 0x20962ad87091662)) (q (w 0x20940a382191145 0xd245988b030ab6 0x1345ad82f305e2 0x1a8a2adcb410e12) (w 0x163a384c7b108be 0xfc41f1482592e2 0x185c30589c094e3 0x1cac4d387349383)))) (q (q (q (w 0x2c0e39b86970e62 0x1aea584c9a70ecd 0x162a588c75d092e 0x1344814b218a9a) (w 0x2d0609e894a9663 0x12a426f83cd02d5 0x252e0a3894a96b7 0x20403e807f001d)) (q (w 0x156c2da82fe96c3 0x2d9e1a3874c96cb 0xd1c3a18b290e9d 0x2d962de8b649653) (w 0x93404083471075 0x280e24a8a0296d3 0x28225b5c3470e85 0x12843d94a098692))) (q (q (w 0x13444a7c94f0d82 0x2dbe2d1868e96db 0x17225b8c60b0b91 0x12418f4b73888e) (w 0x12ca5bac149030a 0x1c9a5bbc4dd12f2 0xc725bcc74106a6 0x2ae65ba81851572)) (q (w 0x9c09188ed0235 0xf3c2b0402781d6 0xd1c587869891db 0x6125bacb1f0ff2) (w 0x1fc3794b7b9452 0xc143fc86f396f6 0x2dd658f8b750d32 0x2dd25bdc1490309))))))))) (q (q (q (q (q (q (q (q (w 0x51c0c24b75868e 0x2dfe1a3869896fb 0x2e063fc8b690309 0x89454f4b838282) (w 0x2e1e1a38394970b 0x2ac25c4c3470d71 0x200c5b386170c22 0x49c3a181870042)) (q (w 0x1372558c7f91452 0x123c24b8881073a 0x2e241a387431562 0x2e045c187f916d2) (w 0x2ac61a38752873b 0xe725b4c3470ced 0xbfc1034b7d96fa 0x138423c83a70752))) (q (q (w 0x137c25284a906fa 0x2ca25c0c1c9020a 0x2ca60e484a512e2 0x2ca40b183cd1559) (w 0x2daa594cb691702 0x2bc5948881169a 0x98c5c38b670306 0xcd4198822504be)) (q (w 0x245ba831d0642 0x21f4030839d028e 0x1fe45be807d16d2 0x185c30a89869653) (w 0x250a4c3cb6b0766 0x138417f884f074e 0x22044c38a7509be 0x2d9c0e48b6b167e)))) (q (q (q (w 0x89412f8263170e 0xc7419083370666 0xe740a38b75020a 0x1f45b4887d00c2) (w 0x12ca17fc7f916fa 0x17ca440c37106e6 0x182c24385370b26 0x126c30b86150c22)) (q (w 0x8945b38b6b0766 0xc7419083230412 0x1fe443e839d028e 0xbfc5588b291712) (w 0x164e05b818285ff 0xbfe1ce814705fe 0x25f21cec94f1179 0x1514537487d9102))) (q (q (w 0x22f62a286e69103 0x23b62fe88ed0bfd 0x89459949438572 0x7744e4494f84ce) (w 0x88c0db8b2703bb 0x1dc0da49878432 0x261c135826700f6 0x29be24d86de930f)) (q (w 0x2ca603d80770ca1 0x137217fc2ff163d 0x10041be4b3f88fa 0x841364b4d87f6) (w 0xa0c5934b678036 0x213c2584b69850e 0x2dd621783890792 0x2c5612382431629))))) (q (q (q (q (w 0x2bf25bec6e31261 0x177436f4b81843a 0x1b8c4278b838dda 0x9b4024822e9713) (w 0x7dc0e28b471717 0xa345934b8d83f6 0xb408e4b8f8516 0x2e4e2f186de9723)) (q (w 0x26c61b989711361 0x294e2a68a531255 0x2dd62fe8b750c01 0x134a5cac5190b15) (w 0x1bc25cbc1a90c5a 0x18413546f1897e 0x22de2f588b69733 0x2e6e2d583330bf9))) (q (q (w 0x2c7c5cec62d0c31 0x2e8626488db173f 0x284e26488db1425 0x2e825d1c9ed0db5) (w 0x16cc37285e10ade 0x11e441f4ba18b6e 0x2e843708ba5909e 0x26bc5cd854d0dce)) (q (w 0x7ec2eb49af8dc6 0x14842c4858f0bee 0x213c4428479174f 0x2ea62bd85ed0dc6) (w 0x1a4a5d5c62d09a9 0x16242ab847f1426 0x148437184470c8a 0x2eb65d486e1091e)))) (q (q (q (w 0xf9c5c78b970ce1 0x1a4c2298a12972f 0x162c2fb85d705f6 0x1b745d68ba7172e) (w 0x2ea446d86e10b6a 0x2e7a509c521091e 0x1b9c2b785e10b6e 0x16cc37285211642)) (q (w 0x2e5e2da86dd096e 0x2e5e5cb84dd0dc1 0x1b9a5cfc97109b5 0x1a4a5d3c8271496) (w 0x1b6c09683831366 0x18b45d385870e8e 0x16a45cf88db0dc2 0x1b4c1ab85d70aee))) (q (q (w 0x2e5c5b481fb03fa 0x1b5450985210dc6 0x1b942da86dd0b6e 0x18b41af43578b66) (w 0x1a4c37081a305c6 0x11fc4b086b3163e 0x17fc2ab83230672 0x1b541ab85cf0bf6)) (q (w 0xd5e50986e30b6e 0x2c9a3a3c8a90b35 0x8aa1abc9af06ae 0x14e4590805116d2) (w 0xa6c3a3854d0a76 0x24bc2d986d50dca 0x14840e386e30b6e 0xd5c36b85e50b42)))))) (q (q (q (q (q (w 0x18b437c86e6935f 0x1b940fd8b210bca 0x1b5c4d785b30bae 0xd5c29085b7069a) (w 0x23c24d7c4c911b6 0x1b4c3388af303b2 0x1b9444a8b8d080a 0x16a42d9892b0b1e)) (q (w 0x1b5437181fb173e 0x2ea429085b7069a 0x175c2d48b9e8da7 0x26bc3708ba90da6) (w 0x1b4e1ab86e30a42 0x1b7434980d5126d 0xb7417c86d5069a 0x1b5c2eb85b70b6a))) (q (q (w 0x102c21a48f18b56 0x10d62a685fc8817 0x1b7c359840d116d 0x26be371848f0712) (w 0xaec2ab840b06f9 0x24ac2ff85fb1152 0x179437184b7135e 0x213c2c184da8817)) (q (w 0x1b7414d840b0dc2 0x147c2db85b50daa 0x16ac2d986e511e2 0x1b5c37186d3164e) (w 0x213c31e440b86ae 0x167a25bc6e312c2 0x236c5ce4583881a 0x17a428f84b70dc2)))) (q (q (q (w 0x174c49586e70ade 0x1aca28cc5190dca 0x14641c486df144a 0x12dc46d86e1068a) (w 0x1b5c371851f0ba6 0x12de205844706ae 0x1b8228cc5f90b11 0x17f42ab8ba112c2)) (q (w 0x14642d588270dce 0x2c9a28cc6e30c8a 0x12dc20585191426 0x17e631689fe8a33) (w 0x9c45c786710352 0x16dc2c786d5069a 0x11fc4b086930dc2 0x173c37185fb0aae))) (q (q (w 0x1b840d48baa869b 0x1b8c4bf897115ea 0x161c33883e7088e 0x27c22e7c34d171e) (w 0x1a4c46d86e10c5a 0x162c2ab847f12c2 0xf9c22386e30b9e 0x12dc2058357069a)) (q (w 0x16ac2fd434d8a32 0x1b9431686f8896f 0x1b8446d83450b66 0x17a425b855712c2) (w 0xd342d5892b0dce 0xd5c36b840b0a32 0x68c50a434d8dc6 0xc8c19d83450d66))))) (q (q (q (q (w 0xd5e31286d70bfe 0x123c312845913cd 0x1b6a1abc69306ae 0x1b9c407848f155e) (w 0x17b42bd8885104e 0x1acc36b86df025e 0x221c4f9440b8956 0xc8c19d83450d66)) (q (w 0xd5c370840b0bfe 0x1b7434986eb0dae 0x102e2f386de86af 0x1b9c44388970c32) (w 0xd5c19985fd0a9a 0x2e8c3724357869a 0xd5c58f86df0b76 0xd3437586dd08b2))) (q (q (w 0x221427043578d26 0x15ec2f686e312be 0x14662fe85570bfe 0x279a2e7c40306f9) (w 0x1bac370888d08be 0x17fc2478693069a 0xccc1ab85190666 0x14661d3852686af)) (q (w 0x211231ec4950dbd 0xcf430146d38c5a 0x69c2fc46f98712 0x1cae45c872a8bf3) (w 0x1a6a422c55b023d 0x1c9a442c76908b2 0x16dc2de873708b2 0x1a82443c71f0d2e)))) (q (q (q (w 0x149a446c6990b7a 0x116433445278746 0x116435248b98d2a 0x114c3df48f188a2) (w 0x1a82478c8f10d5e 0x10224d7c79508be 0x1e824d9c37306ee 0x22da478c8f1135e)) (q (w 0x114c3bf49af892e 0x16f441949e78d3e 0x27ce024826693e3 0xca4ffc1db164d) (w 0x89c4114a13874a 0x27ce4f9826c9047 0x28561b8899d107d 0x2bd60ff81f904d9))) (q (q (w 0xc825c6c5211665 0xa945cbc18904c6 0x1fc4564ba181ee 0x185c3088a069747) (w 0x5240a381b4940f 0x2ea61a38740974f 0x206433881a90dc1 0x2eae094830a9033)) (q (w 0x18da5d6c0c50249 0x205a5d7c65300d2 0x68c1b048178ae6 0x3ac42e4bb18652) (w 0x13dc4974bb381ca 0x24c627b8930925f 0x2c92275c4f709d5 0x3fc56f4b258176))))))) (q (q (q (q (q (q (w 0x2ece0768bb295bf 0x1c3a5dac62113dd 0x186c432470f801a 0x18c630e863090cb) (w 0x29125dbc4bd14d1 0x12fc3264bb981d6 0x278e2ee89e28c9b 0x20524cfc4bf133d)) (q (w 0x12fc4f648158982 0x263e0c5898e93db 0x2b5a262c4c51455 0x72c5954a2b8366) (w 0x230e30d88c295af 0x2b12266c5b50999 0xd1c56a4ac58c56 0x2cae1a48adc95ab))) (q (q (w 0x1be2542c1a31509 0x71c01346f9839a 0x2e360e28b8c804f 0x17ba5ddc61b0c31) (w 0x186c5184bbd8c3a 0x2efe31085f29463 0x121a5e0c4bd0919 0xd2412b4bc3897a)) (q (w 0x2f1e2b886f0978b 0x13525e4c56713f9 0xd1c2fc4bcb8c4a 0x20161a488048bf3) (w 0x18622bec6130af9 0x189c5114613898e 0x2f3625a84d09447 0x21e04380030111)))) (q (q (q (w 0x2932044c3511029 0xd542624351897a 0x205625a8a24898b 0x2b0a512c1cd1575) (w 0x18ac56a4a4d8012 0x2b0e2b68b2a9577 0x2eea013c005004d 0x15c44d04ad58bb2)) (q (w 0x1c5625f87149657 0x2f224f7c62d13dd 0x12f43234bbb8bb6 0x201631588048c8f) (w 0x2c622bec6070af9 0xcbc5df4b198ec2 0x275e2b489d69793 0x2c5a5e7cae10299))) (q (q (w 0x1a3a5e8c497025e 0x8ba5e9c79107de 0x27ce13389f3047a 0xeea5eac3710ac5) (w 0x12545a54bd78786 0xde427d88dc9697 0x13ec2c54bd989ee 0xe0c3ec4bdb89f2)) (q (w 0x76c4574bdd8f22 0x2f542924bdf83ca 0x2f5609e8a6c8a4b 0x28ea538c38314e1) (w 0x27043464be1809a 0x271e30b89c697c7 0x60a5f2c07f15dd 0x1441154be781da))))) (q (q (q (q (w 0x61a028c53b0a72 0x10345e0422b80fa 0x2fa652386ec9783 0x1b925f5cbb70dbd) (w 0xf1c2b24bed8b76 0x3456345658a76 0x2c006866897df 0x6225f8c7cd000e)) (q (w 0x2edc3ca4bf381ee 0x168c3d14bf58f4a 0x2fe605a814a97ef 0x20a10ec21d04cd) (w 0x2d2c4254bfb808e 0x2ff60ed82da9697 0x21925ffc0b50639 0x15643004c018936))) (q (q (w 0x15642d78a429807 0x30162de87269487 0x1cda603c4a912bd 0x140a54c098b6e) (w 0x2c00681ba9817 0x1c3a606c4f7000e 0x340da4c0f8542 0x304e273859e9823)) (q (w 0x1d4260ac5a30fc5 0x13c0a54c178b46 0x20c260cc9a9063e 0x185436e86e51152) (w 0x306e1128b1a9063 0xb6a60ec1e7121d 0x22043734c1f83c2 0xcc415083189103)))) (q (q (q (w 0x308603d826e8633 0x1942611c8f109a1 0x2df429d4c2583c6 0xd1436b8225162a) (w 0x2df65b488a0962b 0x1942613c07b0ca1 0x16dc2d84c29808e 0xddc1e785ff1857)) (q (w 0x15860e281c70ac2 0xf841d785bb144d 0x1584112880300c2 0x76c30b861507e2) (w 0x1ba41a286d7163e 0x158636d88a1050e 0x157c11289310ac9 0x7141a286d70ac2))) (q (q (w 0x15864508287163e 0x185430888a90a65 0x1942616c6e70a8a 0x30b43764c2f96ce) (w 0x2fae22c8bea985b 0x23ac28a83570dd1 0x185c30585c90b96 0x156c16e83450dae)) (q (w 0x16ec37282b90dd6 0x1a4c2db86eb08b2 0x25542de86dd0ab6 0x1bac22c82dd0c16) (w 0x1b742ad86930b6e 0x1b5c10c8b270b7a 0xd5e58f88a1068a 0x150c2c5881f0dd1)))))) (q (q (q (q (q (w 0x1854308860b0a66 0x1b5c43b88a90dce 0x7ec45086e5068a 0x16ec16982dd0406) (w 0x1a4c2de86dd08b2 0x8241ab86eb0ab6 0xd5e0e5894285a7 0x2d141818b471141)) (q (w 0x1b5c43685b705a6 0x2eda169c55b068a 0xcdc593453388b2 0x2cb453385b0903f) (w 0x2da4133494391da 0xc660a2831892ab 0x207a533c5b710d9 0x76c60086ed0666))) (q (q (w 0x50c16d86b30dbe 0x26a41908323016a 0xa9453386eb05a6 0x207e1a286d710da) (w 0x228258fc2a50635 0x3094450481f903e 0x21b41a286d7028a 0x1bb460086de96d3)) (q (w 0x1acc1918a670dd6 0xd1436b832116d2 0xcdc4ff4b69903e 0x1b5c5b488a10666) (w 0x30a24ffc86d068a 0x9bc4504b698036 0xb4c4ff82db16d2 0x1b5c190881f10da)))) (q (q (q (w 0x246c40149ff868a 0x1b6c5388670984b 0x1b9436e8061050a 0x16ec2de826f04ce) (w 0x303c0ed89550dd2 0x185c30a86e3066e 0x1b5c4ff886d0542 0x2b6c4404a71868a)) (q (w 0x1bb418983231262 0x1ba45338a7111d6 0x21b44ff82a112aa 0x1d1a440c3450dae) (w 0x79460786e5162a 0x29c4475888103b6 0xa5453386110dc6 0xd1436b886d13fe))) (q (q (w 0x1b5c18d88819142 0x90c5964955868a 0x90c29d49ff9286 0x15843384a718aca) (w 0x303c29d8a3b050a 0x207c43686e3162a 0x22041a286d7063e 0xa543a385619142)) (q (w 0x184427f890f12aa 0x25562dd886c8e8f 0x1d1e436874717d9 0x243c2b089ff1475) (w 0x207c2bd88a112aa 0x23ac18d82a1063e 0x21b44408a670e8e 0x22822b0c3450dae))))) (q (q (q (q (w 0x15843748b7d1476 0x220418d831f0542 0x21b41a286d7103e 0x1ba44a18c2c8ac3) (w 0x1b5c11282190412 0x1b942db8561068a 0x81a3a3c86d0b76 0x1d1c5be826d002e)) (q (w 0xa9460782d70ca2 0x21b416986e30542 0x1b5c2b082230432 0xe0c36d4207868a) (w 0x1a4c22c8617087e 0xb6c06780f10c2f 0x228443682d303c6 0x74c59d86da8e8f))) (q (q (w 0x1d1c32880b505b6 0x1584111886d05a6 0x22841a286d7063a 0x1b742db86eb040e) (w 0x16ec37288a90b7a 0x1b5c450822510da 0x1b6a103c561068a 0x16f410385131062)) (q (w 0x2284112886d0b76 0x81e2b083450dae 0x3c437286170dd5 0x1b742dd85b7019e) (w 0xb4c0f185bd05b6 0x81c18888a110da 0x185e1a286d70ac2 0x1ba45ef85251665)))) (q (q (q (w 0x9745938333185a 0x86410486e303b6 0x15841a286d7044a 0x97643685b709fe) (w 0x33c0738beb0d25 0x16dc375825d05b6 0x81c188886d05a6 0x228411186170ca2)) (q (w 0x81e2b083450dae 0x2fb212ec4591185 0x21b42de86dd040e 0xb4e1508942840f) (w 0x163a292c8650dd5 0x1144268456193b6 0x1d1e31886e68c2f 0x207e5a28b471819))) (q (q (w 0x236a418c3330639 0x168c5e4486d89c2 0x10dc07e8acc9103 0x2c00686949153) (w 0x255635380070d4e 0x3400580070cd5 0x8644d449db8f8e 0x3400381b694cf)) (q (w 0x2c00386fa959b 0x1cfa58ac787001a 0xc3259dc78903b2 0x15cc3e94b7d868a) (w 0x1c840094bc98aee 0x4a609486c097bf 0x2b6240bc345102d 0xecc3d24ad9868a)))))))) (q (q (q (q (q (q (q (w 0x17a41864beb8f06 0xc062f2830097db 0x1d5a094c1370251 0x1d6c3ac8c2993da) (w 0x3443504c2d8ec6 0x18942694c3181be 0x1c1c24b87029867 0x1c3834c358cce)) (q (w 0x249a61bc00b001a 0x8bc1354927868a 0x1aca117c003003a 0x1b6a61cc12f026e) (w 0x7b261dc4bf0982 0x7ae0fb81eb045e 0x30c434c80d30e81 0x30fe005800e987b))) (q (q (w 0x195a61bc7b7186d 0x1f0c005800d000e 0x310626383e48f87 0xd7a621c3450615) (w 0x9e41ae4c458342 0x312614a87fe988f 0x31025a9c22116a5 0xa641644c4b8706)) (q (w 0x25a2626c3450156 0xd2c1034969881a 0x31461a28618989f 0xca629c8db0c31) (w 0x1e2a62ac3a5012e 0xa4262bc5790ae6 0x189c3f04c5983f6 0x1f41ea4c5b8c56)))) (q (q (q (w 0xe0c2ba83e298bb 0x1e742b3879e98bf 0x92412180a298c3 0x318e09f88328493) (w 0x318c0c24c65961e 0x50455c818298c7 0x319e2f187929573 0x1b72634c2471635)) (q (w 0x11741f54c6b9572 0x31b603e8aa887d7 0x20ca637c2a30639 0x4f44384c718286) (w 0x177c5fb88d098e7 0x1f40c248d18f46 0x31de09b879298eb 0x22b263cc22704d5))) (q (q (w 0x82457148ad80ee 0x31ee09f897295c7 0x2ed263ec0811065 0xd141af4c7f84e2) (w 0x320e19586211903 0x1bfa642c4050b19 0x3142643c2870506 0x314a644c6210bbe)) (q (w 0x28143c94c53868a 0x15c43bf4a05868a 0x13742528b4c9917 0x2674647c4e1191b) (w 0x19fc35f8c919326 0x6740cc818f0f2a 0x324e0ca86a10f32 0x244a502ca050db9))))) (q (q (q (q (w 0x23442f8820909ca 0xd1447788e30612 0xcac31085df0bda 0x1e7445384ff0536) (w 0x14b446848e38e82 0x15bc477829b0612 0x17b43a0834511c6 0x1afa296c32b0bbe)) (q (w 0x6940d086a118e6 0x20403f867f1066 0x13441948d180fa 0x244e0728a6a91c7) (w 0x29ae1a288510c31 0x32563ac86210bbe 0x310a64bc3ef0cfd 0xb946414c99824e))) (q (q (w 0x1d642968c949937 0x9ac5b388e28a5b 0x319435f48e3816a 0x2d40d281a10d42) (w 0x23464688187030a 0x5dc1868061151d 0x184136430d868a 0x260e4c18c42951f)) (q (w 0x18ba632c49b0f25 0x2af43504c9581b6 0x30f42a48792957b 0x2dc05c81828a93) (w 0xcec19e86fe993b 0xc36306830c993f 0x1e72650c51d1641 0xe22645c54d1916)))) (q (q (q (w 0x328e2ac8601046e 0x1582652c5eb0f25 0x18b41b045618886 0x110a653c3450f2a) (w 0x7e44f94443803a 0x328c2a688250dfe 0x328e25586010f32 0x1e7c590856f0f39)) (q (w 0x77c0fc879b0ad2 0x32ae01680a49953 0x1e82653c271194d 0x20f459fc627167e) (w 0x169a653c271194e 0x1404477441d883a 0xec0bb45018b82 0x36c5158133061e))) (q (q (w 0x166c28082c901ae 0x4ce14d85e5068a 0x140614189eb18c1 0xb842ff85a10265) (w 0x1d041a2836310c2 0xc9c19182710f46 0x1e5431688db064a 0x236c3ca862d18a2)) (q (w 0x294c37f41338bca 0x15c43cf879d050e 0x3142280c5010ad6 0x140459f85a78bca) (w 0x1e8c099877f10aa 0xc32099cca70dba 0x15bc3cd430d98ee 0xc3618687588a03)))))) (q (q (q (q (q (w 0x21841b1857f0b8d 0x1e6c2d986070f42 0xd14645879f0ad2 0x16843ac852d0f46) (w 0x14b43d185ff0c02 0x2812186c30d0646 0x1d0414d857f8bca 0x16a465149eb8eb2)) (q (w 0x1e543d0879f0b56 0x169c31686270c56 0x1d6429687a30bfe 0x4cc18689eb0646) (w 0x1b74296875910aa 0x1afc1948baa8267 0x179436e83450266 0x4ce3ac87410536))) (q (q (w 0xc363a0829b0eb1 0x30f417183450589 0x4cc35087410dba 0x2092099c759061a) (w 0xec18748258a3e 0x5dc06b80db0c5e 0x4dc2f5834502ea 0x1dbc170863301b7)) (q (w 0xc3e3a086fd0f2e 0x19fc3cf84031955 0x184319827b04fa 0x1e5c3b7817701b6) (w 0x9c409b83450dfa 0x1e54316830f06c6 0x1afc1c484ab0f26 0x15fc1938329064a)))) (q (q (q (w 0x1b743a083450f32 0xc34099854910aa 0x1b7429687a30eb2 0x59206dc6dd1926) (w 0x32a44198c9f017e 0x9ac133808100fe 0xc2c18481270412 0x1e8c3c985eb068a)) (q (w 0x14b406d830d06fe 0x39441a41338eb2 0x186213dc183030a 0x1e4c2f588530266) (w 0xd1455e8759068a 0x1372099c7410eb2 0x1e7c13ec7f708e6 0x189c31587950f42))) (q (q (w 0x592185c7990c5a 0xd72187c0c51932 0xa6c18786a105c6 0xa1464f86ff0bca) (w 0xc2c1a282710502 0x318a187c8d10cfe 0x6121bfc913161e 0x1f4115854991c6)) (q (w 0x4cc18788d10cfe 0x14b43d180db0616 0x20ca099c7590e82 0xdfc13d807f027a) (w 0xc3e06d827b961e 0xc2c1bfc3451201 0x249a185c6a105c6 0x15240c3457f83a6))))) (q (q (q (q (w 0x61c09e8c7c8a93 0x179462948358306 0x4f4057816490a7 0x20403f8833106a) (w 0x1d04187830b0a92 0x1d64099832301b6 0x274216816a8617 0x1e5426e84df169a)) (q (w 0x1e6413d86a1034e 0x1f42a488d10cfe 0xc8c18588d10cfe 0x19fa099c0db0266) (w 0xd14180430b9312 0x137c23a8b4c8603 0x9fc41e430f89ba 0x179414d8982885b))) (q (q (w 0x4cc35f83290e82 0x20ac5e741338eb2 0x8ac2008185016a 0x14b43d18799109e) (w 0x152606d807d0266 0x213c46d8a410f29 0x1e642c6823707ce 0x1ff241ac6bf091e)) (q (w 0x17041a288ef0bca 0x1e540d3837e907b 0xdfe13d86a10956 0x147c2d981eb0bad) (w 0x15644f984d111e2 0x22d411b85f70a9a 0x236c3cc8389091e 0xdfc2558795034e)))) (q (q (q (w 0x1d0413d86a105c6 0x14b43d180db0266 0x236c61141eb8eb2 0xdfe3508795034e) (w 0x1704477856910a5 0x9ec0f5879f06fe 0x14b43d187590956 0x36e099848f01b6)) (q (w 0x1afc1a28bb10f29 0x7ae138875901b6 0x9c40f585490615 0x7ae3ac80db0d7e) (w 0xca41a288cb0f29 0x21843ac80db0d7e 0x1524622867e84f7 0xca41a2886104f6))) (q (q (w 0x9ee3ac80db0d7e 0x15644f9822f0ac1 0x1e7c2d988350a9a 0x123c29687a3107a) (w 0x9ec0f587590266 0x1afc3ca81a311b6 0x10b43cf422f81b6 0x6841948799104a)) (q (w 0x128c2a4867f0d7e 0x7ac13d822f109e 0x1e8c3ac879901b6 0x1e7a06dc1330a5a) (w 0x18ac3ca87a1174a 0x1e6406d862d0c4e 0x36e099852d0f46 0x1dfa099c5770c31))))))) (q (q (q (q (q (q (w 0x8be39381eb8af2 0x8bc46d8c890f45 0x310a13dc75901b6 0x239a14cc299189a) (w 0xb7c107820b00e2 0x13b412a825905c2 0xcac0ec8299068a 0x292427040718bbe)) (q (w 0x1e7c33f840513f2 0x1e64138827904ee 0x9ec39384ed041f 0x21843ac80db0f46) (w 0xb7e1e7837c8533 0x1384170c58d116a 0x19fc20289f90fee 0x1e7c276827104ee))) (q (q (w 0x1e8c3cc81d9069e 0x1fda185c79d0422 0x10142c689f905be 0x9dc3cf867f1362) (w 0x1e6c276827104f2 0x1e6443082990616 0x1e8c13d87270e82 0x1dfa14cc75901b6)) (q (w 0x1bf43cb876f00e2 0xb7e1a2825480e3 0x23bc10780710f45 0x1642038c5c10e82) (w 0x11f41e783d1040a 0x101427084df12c2 0x9e413b879f0cfe 0x23ba102c79904e2)))) (q (q (q (w 0x84410282df03b2 0xa642e080710f3a 0x1c9c3a0827b045e 0xb0a038c75901b6) (w 0xd14184420f83aa 0x83e173820e845f 0x258213dc0d71929 0xa6626f84e10952)) (q (w 0x167a16fc19d0db9 0x19940e8859b083a 0xd140f5861885cf 0x18b446d80db0e4e) (w 0x1d6465287590f2a 0x11fc2fc86a083d7 0x7442d2859a8613 0xa5a0dec65b037a))) (q (q (w 0x197417342978022 0xc2e2a6858c85cf 0x2fb412d8039052d 0x1014185879d0422) (w 0x9d4139879f0cfe 0xb1c138827904ee 0x1e5c3b7835d0ffe 0x15dc31383450dfa)) (q (w 0x1014185403983b2 0x9e413b879f0cfe 0x1e741ae827384e2 0x9521a7c627068a) (w 0xa5a139c57704e6 0x96c163803d04ea 0x1e741a2853504aa 0xc1c300854304e6))))) (q (q (q (q (w 0xd1437e87970ede 0xc9c19181d90aee 0xe419486bf0956 0x9ce20284de8073) (w 0xe60ec80390ffd 0xd3a13ac34506b9 0x1e84430830d15b2 0x36c393807103d6)) (q (w 0x7442cd42978eb2 0x1ffc0ea86330c7e 0x17fc2d086fd0f2e 0x29aa01cc4ab0072) (w 0x1afc18680390ae6 0xc8c1938329064a 0x1d644308627052e 0x1c406d87270e82))) (q (q (w 0xb8201cc7a103d6 0x101433f41d58852 0xd6c3cc81a514ea 0x180c2d580ca852f) (w 0x2d6c1e683cb0856 0x13744b0847d08e6 0xca435f84ab0532 0x2792170c7990646)) (q (w 0x1a82183c47d142a 0x18ac3cf8307052e 0x8141a2879904ea 0x260a102c2e10e4e) (w 0x1a8423e84dd0956 0xa6c170820505c6 0x1c406d87410eb2 0x1d64652803903d6)))) (q (q (q (w 0x26d403c88328073 0x1254432407182fe 0x90c29f40db8656 0xff42e741eb8472) (w 0xa3414586fe840b 0xe42dd88a684eb 0xae415a85fc852f 0xc1e073883285c3)) (q (w 0x163a186c4031289 0x132a192c51b0806 0xd143fe430d861a 0xd3e51886be864f) (w 0x10221adc5b70071 0x18621bfc54d0aa6 0x1e843138345052e 0xa5e1ad87590bca))) (q (q (w 0xa5a1adc04b0775 0x258426e429790a2 0x10ae26f83fb083b 0x29d42158401109d) (w 0x10b60d286a08857 0x132e25289710531 0x20aa296c2f11759 0x68435f45358802)) (q (w 0x204c45887d28a93 0x1586172835e8aa7 0x173e2ed85dd0f59 0x17e63f284950f61) (w 0x1d0a31fc2191665 0x88c331465d8d6a 0x19960678bb68cc7 0xc74190823b0685)))))) (q (q (q (q (q (w 0x204e2b98a4a8fff 0x1102412c5a31645 0x17ca41ac36706d6 0x1af241ec4950bba) (w 0xe0c3f84853865e 0x21561128c208fe3 0x22c6123823f1729 0x1eca465c2a10685)) (q (w 0x159c3c648e38bc6 0x176447148e78ae2 0x15e42bb878891c7 0x251630e87bc9203) (w 0x135424a83ef0f01 0xb8c336498389a2 0xa0413549898cee 0x2a2434c49b18432))) (q (q (w 0x15c435549eb920a 0xd2434b49f38d3e 0x28ae0058acc940b 0x122247ac20911e9) (w 0x15dc48e44398872 0xefc0368bae923b 0x122c55984130836 0x134c26883990912)) (q (w 0xe662f1812b092e 0x106e268843902e9 0x1eea1f9c3f30c95 0x15b43c644398e2a) (w 0x148c2c74a418af2 0x228e1a488a29493 0x1ca439289ed0e61 0x29d638a86e694d7)))) (q (q (q (w 0x2a2605884330199 0x2af63f184950f5d 0x2b3634784950d01 0x52a31ec63d0dd9) (w 0x4ac3d74ad9808e 0x18bc3304b238d96 0x1b542b086ea8cc3 0x2cfe31687948ac3)) (q (w 0x300a5adc32f10c9 0x177c3d94bab867a 0x13d427885c4975f 0x1e4c06f874289e3) (w 0x2ec61048bc48b8b 0xfca5e7c34b0c31 0x113c20d84d30262 0xefc24543f38892))) (q (q (w 0x1eb21dfc49309a6 0x1afa224c5e30bc2 0x1e5c37e87930732 0x51463843998ede) (w 0x2fb602c8166889f 0x302a601c8e30c31 0x303c4184c0b8006 0x3461f4c218016)) (q (w 0xacc3874c23800e 0x2fb619e8bec987b 0x59261fc0c50235 0x2eba622c0c50676) (w 0xbcc5084baf8bd6 0x5140a187069423 0x314e2f587a4989b 0x31860d181a90cdd))))) (q (q (q (q (w 0x1942631c7150e99 0x15145de4c7181ce 0x1f8c2ed87da8a8b 0x1ecc2f387de977b) (w 0x10c408e45cf8b9e 0x26343ed4c778852 0x3ac03c817e931b 0xcd41988b2682ff)) (q (w 0x3226322816298fb 0x1e3a645c3310dfd 0x2fc264ac73f05ca 0x199a64cc39505ca) (w 0x327e0058007001a 0x2c6619e833b1631 0x19624dac13f1369 0x328e0058007001a))) (q (q (w 0x160a652c1a30d79 0x17ac36f45838536 0x162c1238b32994f 0x1f7c24a87ac9953) (w 0xd0412281629957 0x1e0c21c87a4995b 0x15e427387f08873 0xfce1f984d0995f)) (q (w 0x5cc31b83bf0ca5 0x1a6034806d02e2 0x10345db816f0911 0x4d41db848c80db) (w 0x8e4515416f8bce 0x1e720b9c1ff02e3 0x17a43ee43b78bc2 0x187c3f145e98ed2)))) (q (q (q (w 0x176c37646298c52 0x2ebc4204cb18dce 0x2ebe65386d69083 0x1eba540ca810635) (w 0x29e43a94ca79566 0x32ce0d386ac94f3 0x32d62f185e50eb5 0x32de0ce81a70d25)) (q (w 0x32e635185eb0d35 0x1cea65dc5e30d45 0x2c2a65ec7430bd6 0x1f246514b0b801a) (w 0x1a7c22f878e9947 0x2abe2f38aae997f 0x1da2585c7a91615 0x117c3364cc188be))) (q (q (w 0x134c65f83ef0d1a 0x1a1461143ef89a2 0x32e05980ca9847 0x32fe358845f0fc9) (w 0x1b32660ccc10d35 0x12545e94cc38942 0x2af25e9c4d509a2 0x32fa55ecacd1282)) (q (w 0x1f9265fc3ef092a 0x32fc5e94cc39986 0x32fe22986a897a7 0x142662c141063d) (w 0x28043ec40518a9a 0x1c244c14a018f56 0xfbc5e98acd0f66 0x1c2656a87e287df)))))))))) (q (q (q (q (q (w 0x260e00580071821 0x23b2566cbc90c31 0x17ac3c04a5794ae 0x262c3b34bd38eae) (w 0x1da458487629317 0x2c46588875a9613 0x1862608c51d1665 0x30545784cc79082)) (q (w 0x176438e4af18fb6 0x327e3628c9e9993 0x2cb2665c7ed1805 0xf2c1244ccd8b6e) (w 0x2912124c55f0aba 0x1284432455d81f6 0x2c26584869a8abf 0x1bdc425834515a9))) (q (q (w 0x4fc0c14ccf8cd2 0x1a34033878e99a3 0x315600b8c5499a7 0x2da2544c2bf1511) (w 0x3bc4544b6982fa 0x2c6619c8b189153 0x317a4f1c34513c5 0xad41ab44c38986)) (q (w 0x1c4e25f871286af 0x5ba4d7c4b5135d 0x179c595416f8982 0x2cae05b8bfe8983) (w 0x1fba1f5c4b907d5 0x15d43f844b98692 0x1fc65ed88ae8fdf 0x2e82457c1cb1485)))) (q (q (q (w 0x178c4b44a43828e 0x24761a9891c92d3 0x17222c1c5e30b05 0xd241ae4ba18c4a) (w 0x317e30d85c697ff 0x26da48fc347123d 0x131c57b49b7896a 0x12d625a8a6895ef)) (q (w 0x304a534c3530591 0x12f40364cd58bc2 0x12f6103856080db 0x2da22b0c5d913f9) (w 0xdd450a49fd816a 0x24de1a28936942b 0x83a1f5c62507d5 0x187c41e420f86a6))) (q (q (w 0x2abe25f8aae907b 0x247a2bec60d0af9 0x2f6c0ea491f8c4e 0x6460c889b683ab) (w 0x2bc2036c5e300d9 0x3dc0db49b7977a 0x26dc3ea4af181f6 0xd443b749b78fc2)) (q (w 0x2c5c4194b6986ce 0x49c2648875186a 0xf244ae4bbd8292 0x17f421784b106e2) (w 0x1642258c1cf0c02 0x12c45964cd78a26 0x33665c986188963 0x1a0266dc5bb0f71))))) (q (q (q (q (w 0x1fb266ec6790bd6 0x31ec3834cdf8b76 0x13844fc848299c3 0x33964bd840919c7) (w 0x3002442c8850eb1 0x126c35d432d865a 0x64c3514ce78eb6 0x1b3a674c6df0d02)) (q (w 0x13820c5c6ed0316 0x11d43fb4ceb933a 0xe0c3d54ced89ba 0x1862677c43f176e) (w 0x20d43b74cf1996a 0x33ce1238564906b 0x33d63ce84590d55 0x33de363812f0f55))) (q (q (w 0x62267cc1db10ed 0xa940dc4cfb862e 0xb6c07389ba99fb 0x2dbc26b8c149377) (w 0x1d7226bcabd16e2 0xd143b386791282 0x33fe2b48a00957b 0x1d663ac84510eb9)) (q (w 0x1e32680c345157a 0x1f9e3f387d50aea 0x1f62681c5a30d61 0x1f62682c7df14a2) (w 0x1e72683c7df0ade 0x15d43c145018a02 0x15d43c84d098f72 0x1942ba86869a17)))) (w 0x138450981249a1b 0x1f5c19387689a1f 0x688c7e1064f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95663820357678),(19,6789163014883785252999),(23,954875282531164297),(28,117660227911766),(34,792727552393306248),(40,76473450479738993033724076),(52,784729017297076280420919961491349480419040831662490533903),(54,3394610785512998576159),(56,64683398107634916270415958),(67,95668115996815),(68,409860003831472142),(101,954862089062776981),(109,563016480385097787),(135,1139547061341618381),(148,85765866643483),(150,65289816507438526236926088),(153,4722915978655341985839),(183,481935193410887691),(184,1026919682966642856),(185,1049464069583937707),(191,716157013416091783),(197,9297870667660967288857),(200,3579078211952684802070),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,67128488540723426890301970797761462306),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,194620672491619),(234,1085489020795486384),(238,792729753027223687),(244,819750800968704134),(245,129206173704365),(246,1035927981128999046),(249,119309226336310),(258,1085492868750647441),(259,10603716638),(263,544965794837422121),(266,2150183021712667094620374800023562),(267,10994736881380184383498),(270,1058442681200779430),(277,96217938968721),(278,1053937981860438154),(279,549472143847866410),(281,16616688737389691836617105506075492358),(283,132506990485680),(292,9298240007368015487118),(302,563016479713722393),(313,132506252443793),(314,8892294512816187121750),(317,117570471175457090184601610),(318,1121528813669064924),(331,14362820694),(332,1121521666642018461),(335,16617053857906804222975521130776256530),(339,100067639189650),(343,1135011021960085660),(350,136355885252797),(361,5132063720527541265758797658742956),(367,963857188186144801),(368,139104060121269),(371,1010196553258824402043478114354),(383,12550848575),(384,32989308706842),(387,64684283546847403920375894),(388,5050884557559301908313056056107056),(389,1139543212648169648),(390,626470506366937860168507170961),(391,1026944424863801489),(396,6899906541816393212043),(402,1085494517279621265),(403,614087779582941780778031128670),(406,563016479982182429),(422,9335174030106943537182),(423,7895909093817155543126),(424,50033685356614),(427,1139542662825058485),(429,13691871375),(439,38689795628729638756933664),(447,9335119983615363580048),(452,1139536064882999453),(458,819754099772031030),(460,35560013260086639237321209278726668319),(462,138553498763357),(469,139102986313901),(472,16617195862012337906097615703833329682),(475,128657222754390),(479,316949525873647335261576888346),(483,129207784546474),(490,1085463728873414798),(501,544988886527975456),(503,623996738809106552687289942048),(505,6428500119425677852294868208210423921533969781323886114193414),(517,86869673861150),(525,174244844558082705350558815082439755685914),(526,1121521666642116812),(530,136355885244596),(533,1139547610225057937),(534,963853888912629777),(538,1139544862318485692),(540,1053965466697728062),(545,1049465169229701263),(548,1917051),(551,7896048723000072126550),(554,122408203798455938494070850),(566,1121521666105204940),(575,1121521666105114777),(576,1117015867454570701),(590,126456051916854),(591,1049465718582927530),(600,626472622171612145606723076252),(602,436899197540294678),(603,1139547610761887925),(604,576491541783379985),(605,5571353593511147724826),(606,74960116142588953004081182),(608,481939042305957930),(609,463918595744325646),(610,391843406298734606),(613,9187564041576979865757),(614,8892393618398818992328),(619,41875550002093031296696268489987915808),(628,1917155),(629,1859799),(630,68723436617776),(632,70376865177688),(633,430846659723621842732498403360),(640,1053968771004096598),(642,60480119693347),(651,36876296268389996470952015),(652,1117024664621359272),(658,9150296698026713382942),(659,1117024664621293736),(662,7969817698090674757768),(665,544985588529569814),(666,123708548259985),(674,4612235521361185693788),(676,963856087935885329),(677,13429788193594314162220),(681,131957100691567),(685,12416393279),(686,100615985438855),(687,563016480384843805),(688,563012083211026494),(689,1135037413930401964),(690,9298240006267967209642),(702,37783396483990786719580248),(703,91813180801079),(705,441402797100326967),(713,98416962257043),(723,70376126922811),(726,103916064104594),(727,1117027413601517748),(728,136355885252788),(738,963870381855465495),(743,16913350779),(756,1117021362931589240),(764,1135043453593067613),(777,4722915982502626050079),(779,38690090776634818378260512),(788,138554572284001),(791,14351864145614343323654),(792,563012083009683516),(793,14315123789751604543522),(794,14942159955973048975366),(795,15089733908562725388294),(796,3186967),(798,1134993974026280990),(799,623994626214584604382704558251),(800,3186987),(801,6899902037117254189202),(802,125359158403281),(803,50583642497098),(804,80273610948675),(805,2028448957264014187361744988487686),(806,3948067152569081397327),(807,80273610948709),(808,711649014735487006),(809,15052993570294320398402),(810,842273197286178962),(811,1035908187906162790),(812,1080944184179867760),(814,6715177846115918069792),(815,1139543212648243401),(816,13466420430076284846086),(817,846779546028187787),(818,83019235524695),(819,702641815480746012),(820,1116972981198831736),(821,1053922586415644778),(825,391843406298734618),(826,1058449279075721355),(842,684627416971264024),(858,563003285842886688),(872,4612181467718820020255),(873,16913268865),(887,76471531802160004332847150),(888,4058765631409378418702),(889,463044587274601270700449153078),(891,837749804301860922),(892,9335151509361906786461),(893,80273610948686),(895,963869287847886934),(897,80273610948698),(899,1008886590141939808),(900,76171181617874153536995390),(901,125903880405126),(903,1026919683100868776),(905,481935193277063238),(906,576519582283063358),(908,36876185524866912287866959),(910,1135006073687965820),(912,12483674175),(917,9150593984535890436142),(918,9298240006267967611082),(919,76473745654662473696542925),(931,70727990181595180941410334),(940,8265105217604838694970),(993,1035926881885814886),(1011,16108011631),(1012,60480119693379),(1013,75264524660127665212891353),(1014,131956831797359),(1015,3800470679781707800623),(1016,9150670557827942449320),(1017,1058442130840871051),(1018,1026940026482163865),(1019,1085492869623152852),(1020,12215238719),(1021,423355959239426062),(1022,4722915984153504366654),(1023,9298001285247925452954),(1024,1026940026280878283),(1025,1058448728514674830),(1026,62126165450784),(1027,1080949679992578107),(1028,10671513742),(1029,8670739917045080899614),(1030,1062978719844114637),(1031,15704998011),(1032,12483739711),(1033,576519582484250671),(1034,53332421574685),(1035,481917598943272974),(1036,123155906691105),(1037,968374535870169230),(1038,7896026202252887867535),(1039,8375664084311025746090),(1040,4612231016111619637304),(1041,1062978716488294539),(1042,4612235524108488204338),(1043,1139543212648366288),(1044,576493740873744415),(1045,123709018415257),(1046,118208171548814),(1047,118208171557017),(1048,1139513522210095258),(1049,963850593868234838),(1050,117654052954134),(1051,8302003194510626160776),(1052,76168193357941247314985006),(1053,55011991514685236757053486),(1054,563013731606028348),(1055,132506252411081),(1056,16912957563),(1057,123157785616442),(1058,972861642219094079),(1059,15033442394),(1060,707150362641645626),(1061,1134987379708313724),(1062,6862904954082770862138),(1063,1139536065151606984),(1064,1753183),(1065,85770296213565),(1066,8670811983992216232071),(1067,16980418780),(1068,1139547061006074068),(1069,7896026205551691227270),(1070,819735405792378934),(1071,792729753295634571),(1072,1117010367546572857),(1073,1117015865104793657),(1074,68727597662268),(1075,14315123807345938333762),(1076,16980418748),(1077,131951999442974),(1078,14497218655),(1079,96217939001483),(1080,87421510426771),(1081,102815008759955),(1082,842260551895662682),(1083,1058448728581857446),(1084,788217356300238987),(1085,842269348257251467),(1086,138553566240924),(1087,1062978718233223343),(1088,563017031751532573),(1089,68010231755555856700014646),(1090,9150548933144977547322),(1091,783709904019308590),(1092,4501428942933745917978),(1093,136353804197974),(1094,83568655515672),(1095,16644833409),(1096,1080992564033478686),(1097,1040432130981970062),(1098,126454441304094),(1099,128653464559646),(1100,138548934582331),(1101,68726859481150),(1102,1135002774078464046),(1103,1135035759427665981),(1104,11678236735),(1105,783706608773414975),(1106,121508115734677),(1107,126458199400534),(1108,968361341193633816),(1109,116560246309013),(1110,842269899086766219),(1111,1139547061341356205),(1112,1121528813870096557),(1113,8486340030308973068315),(1114,132505715417264),(1115,3468402267056396263453),(1116,74959009283906837427200087),(1117,1053965469784858720),(1118,8633787863964255625246),(1119,129206173802669),(1120,1135039063399211180),(1121,68727597629496),(1122,562984042040131613),(1123,522476387560054834),(1124,136351858475181),(1125,76169300347255247863120028),(1126,833263249520951440),(1127,116006664962146),(1128,7895994680899423969297),(1129,522471439220564023),(1130,102815008735379),(1131,87421711728787),(1132,65289669010057027776749704),(1133,1835103),(1134,129758144512204),(1135,4464621029226829250616),(1136,102816753819802),(1137,2064507),(1138,16643981407),(1139,16107036779),(1140,6899798441129872670736),(1141,1135043456143368222),(1142,9335151511563211866284),(1143,8053899350),(1144,1117015867252736089),(1145,1117021357562339383),(1146,6309281903255692124174),(1147,4722929496600848326685),(1148,563017031751450674),(1149,36573806500493921026777110),(1150,8633913992245169840270),(1151,797207506949996576),(1152,15435948079),(1153,8486322025257252348046),(1154,136349642858551),(1155,1040428282691272873),(1156,3800308533151081553942),(1157,76171182131347189529133243),(1158,33249260347934903093248014),(1159,1884387),(1160,129207784136843),(1161,716158662683549838),(1162,8744333220418295660604),(1163,1008924522420543584),(1164,8892393616199057277072),(1165,129207784038539),(1166,463901001410535438),(1167,66524144861216),(1168,1139543212648317098),(1169,4722645738485893562397),(1170,1058448728581857422),(1171,32439351566374),(1172,1053937981860438171),(1173,1139544862318485724),(1174,549493036112371767),(1175,2040035),(1176,1859767),(1177,136355885293748),(1178,544965794837291033),(1179,32439351566358),(1180,5866704160675343032358),(1181,139104060407989),(1182,103915594293390),(1183,96218677321870),(1184,4169401061505165950993),(1185,76473708756678421285077164),(1186,1080987064529297504),(1187,806178421918326822),(1188,851250702478344224),(1189,118210050646163),(1190,1085492869623152855),(1191,623994626140594960057253593254),(1192,138546586230862),(1193,96218408665137),(1194,810742502202212376),(1195,131951059410991),(1196,1026942225639637192),(1197,1080963428250878096),(1198,74962293209726508034818248),(1199,1026944424662982860),(1200,1121521666642092236),(1201,563017031751581778),(1202,1026944424528707788),(1203,131953610055734),(1204,522467590392995895),(1205,563010433071145022),(1206,1876063),(1207,80273610948703),(1208,1085492869623087313),(1209,87421510361227),(1210,12214591542),(1211,10201325592),(1212,15101264077),(1213,1117016417008984216),(1214,15101296841),(1215,139104060383445),(1216,549502932791025751),(1217,1026919682631073959),(1218,436900847076180000),(1219,463043982848657011876903919646),(1220,819738704729284624),(1221,131953878589552),(1222,131957099815024),(1223,3357699268669660700697),(1224,4612235507613666000927),(1225,123708816728209),(1226,1139539913106481325),(1227,544969643799281696),(1228,549501284328915006),(1229,1103510010401333336),(1230,1026944424662892697),(1231,4612167953620597465117),(1232,36876296263881448235851818),(1233,134702725243050),(1234,2914864804417272758289),(1235,4464621029226963206169),(1236,103366643761299),(1237,900821639964467334),(1238,576527279736946713),(1239,436899197137412125),(1240,842269349196734606),(1241,131955691233424),(1242,716158662482206859),(1243,76171477301774766809415730),(1244,38689205319406831901343773),(1245,31240651167158655256664629150831812746),(1246,38690238350587407987572768),(1247,1049399193229869126),(1248,3579064710501799034897),(1249,8154037394664548139040),(1250,1139543212648308937),(1251,3800425643785434161174),(1252,792729752825897095),(1253,38690238350587407785787421),(1254,4722915978655342125118),(1255,76473450479742294387597524),(1256,57128644842754463595454510),(1257,846779546498138282),(1258,846779545692659851),(1259,544997684231815238),(1260,1139544861982859477),(1261,1053941280395296874),(1262,1058449279075868826),(1263,4722929493302515032126),(1264,8633918497494601515146),(1265,562999985160208413),(1266,1139536065151566024),(1267,963853889651286094),(1268,4722911482202070376473),(1269,136351656902713),(1270,463920795304517711),(1271,563003283695075360),(1272,824239005419749462),(1273,128653061906456),(1274,544999334170386520),(1275,1139547061006074073),(1276,15101239504),(1277,1121528814205984976),(1278,85222285762590),(1279,76473708756678421285077169),(1280,76170812714512378306953248),(1281,4612235510914348630042),(1282,95667712679960),(1283,3948013104425213616154),(1284,810743601982406719),(1285,1139543212648317132),(1286,3357699264821437128733),(1287,626472622171585122908373622984),(1288,7969817691493336531089),(1289,941344690761965702),(1290,132506252288153),(1291,11677720622),(1292,846779546229530781),(1293,16617114724944771795730637837180223498),(1294,1022417731398590602),(1295,66498742214450520209424524),(1296,1053937981860438159),(1297,72846488431799445792161824),(1298,9150670557827942441133),(1299,129208052957354),(1300,6899902026121131114550),(1301,1026919682631098536),(1302,576521231751929918),(1303,8892393620597372199057),(1304,68727597654045),(1305,6752292044734167334958),(1306,1139544860908806301),(1307,1139544862049927341),(1308,6494033123002691993736),(1309,792729753094414482),(1310,16617195862012337906097615151594356742),(1311,2028466291749552967052931537059858),(1312,16107036719),(1313,6899906538517657018515),(1314,87421241925767),(1315,563016481458937944),(1316,1085481872895901865),(1317,576521232624369726),(1318,842273197621723275),(1319,1085496718383251629),(1320,576519583088492606),(1321,1139543212648267957),(1322,76473708734157127096631496),(1323,9335151511563211866289),(1324,4612185971318447603792),(1325,64383048328715367900954771),(1326,1008927826257715356),(1327,1026942225639629000),(1328,9335137998015148269772),(1329,98414478770258),(1330,1085463729074946190),(1331,846779546028318867),(1332,247725470450499606),(1333,1035923577713123374),(1334,100615985512595),(1335,711637466842644509),(1336,9298240006267967250602),(1337,100615985504398),(1338,70727990195093884323217438),(1339,1139547610761887961),(1340,138550679920694),(1341,128655075172406),(1342,846779546028163211),(1343,6715331001493094449206),(1344,465521978620906287563681423374),(1345,56221765929555001138872352),(1346,563003286044213277),(1347,100063142338614),(1348,134700644655253),(1349,1058448728716075162),(1350,94018647244934),(1351,96768768655375),(1352,36574175444404033942659089),(1353,1058448728715903115),(1354,4722875423716425334801),(1355,837769594638655542),(1356,4722875423716425457696),(1357,1026944424931295389),(1358,102816485294234),(1359,129207784259722),(1360,1139540463198052540),(1361,8486322025257252274310),(1362,1139544860908757171),(1363,1085463728604979342),(1364,102815008792718),(1365,1085497266528559277),(1366,66498447057536491931697290),(1367,481935743771074586),(1368,138550679928895),(1369,3357586662186302021646),(1370,8744306190573187645482),(1371,134702389682322),(1372,103366643671197),(1373,508936997617008665),(1374,594278925565718316634610327584),(1375,1135011021960126620),(1376,98416425255046),(1377,62125561430030),(1378,563012079787966481),(1379,788210208669253766),(1380,968361341193633882),(1381,118208171458695),(1382,70730646526257541935513647),(1383,614082943732089349876553744416),(1384,69518621698681120282239015),(1385,9335151502765642449052),(1386,563016481257537598),(1387,1139547060938694829),(1388,711654513434574991),(1389,76171182131347188388020378),(1390,4169459590705384341518),(1391,824246153117778006),(1392,963870386017198219),(1393,6309538634823738196015),(1394,716156463526002778),(1395,716156462922023002),(1396,87421241958547),(1397,4722645739035045396497),(1398,138546586230874),(1399,87421711663243),(1400,824252750724522122),(1401,86871082655759),(1402,128104850071694),(1403,2914864812663677116438),(1404,102815008792726),(1405,837756402579128347),(1406,1085496717980573866),(1407,67707520536664406315245599),(1408,138554572284028),(1409,614090803521236669991085342766),(1410,102266863288378),(1411,8412526042313250930856),(1412,614090803521065521106926387256),(1413,98967590600794),(1414,96217938968711),(1415,96217938993287),(1416,1008908581582118970),(1417,4722929499349627396125),(1418,98967590600782),(1419,4501442453732628029466),(1420,1139514620849135674),(1421,846779546095444138),(1422,846779546095444141),(1423,846779546565165203),(1424,1139543212648366256),(1425,1080949679992332315),(1426,14832787611),(1427,810742502202261534),(1428,6457072074813548388382),(1429,103366643605651),(1430,1139547061005811892),(1431,846779546699489450),(1432,69519950030899164897984651),(1433,9298244509318241452204),(1434,842260551761551502),(1435,815247750492995727),(1436,8892118868581690892434),(1437,1035927975088218151),(1438,38689205319407381053177873),(1439,123159664664662),(1440,118208171581587),(1441,1058471269039947914),(1442,102816753819818),(1443,101716571013289),(1444,32342566113845914739662862),(1445,5111528740324577218890636028534810),(1446,1026944424327389329),(1447,9334894774494990540970),(1448,7969898747490334834823),(1449,1139539913509134509),(1450,1139539913509036205),(1451,788217356300238983),(1452,842269349196808334),(1453,68727597662237),(1454,824254950485901447),(1455,8264857502583775559738),(1456,788217355763310608),(1457,3579078225698727632922),(1458,14429921343),(1459,96768768532615),(1460,117653851799619),(1461,12214550591),(1462,76168082596386720312918048),(1463,1134986279055695888),(1464,544999332492337208),(1465,977351496004698168),(1466,9335115476167445512380),(1467,1135030815652741276),(1468,963870387493060671),(1469,102815008669835),(1470,549472143847800858),(1471,100065759191064),(1472,1085496717980590253),(1473,138549069307934),(1474,1058470169796796554),(1475,819754099772031039),(1476,8302030238648714092574),(1477,70729023428980979902275750),(1478,9298280541963685331113),(1479,8892141388778314014750),(1480,7969898747490334834833),(1481,10604208158),(1482,1121528814205984944),(1483,56523849896095909200216214),(1484,96768768688143),(1485,1139547610761617589),(1486,549499634189058110),(1487,8892357587952868196564),(1488,544999333096521784),(1489,842269899086880907),(1490,9335174030110702182621),(1491,842264950210781318),(1492,117659958689855),(1493,1139543211641249949),(1494,7969822201690302128264),(1495,102265185591326),(1496,770176012641493006),(1497,716156463526002742),(1498,68723436552224),(1499,50033685356566),(1500,87421443252359),(1501,563012083009699902),(1502,4340898692816707614918246707183713),(1503,563017031415988284),(1504,549489188157341722),(1505,4501419935184466886730),(1506,495422350444281870),(1507,481935193277063182),(1508,128658296397871),(1509,4464548966684519170080),(1510,4722803382617142657056),(1511,576527829895462943),(1512,4501442453182603550749),(1513,12483256398),(1514,100615985537171),(1515,14027415690),(1516,1925349),(1517,16175112368),(1518,1135033558256771143),(1519,102266259095598),(1520,792729752087707787),(1521,614061785242710218238216101920),(1522,96217939026059),(1523,100615985512601),(1524,76168156351846614456533022),(1525,123152483745867),(1526,9335043388333347782801),(1527,564555066033151200969620537478),(1528,1116991675178483832),(1529,824246153319178382),(1530,1008923970718334998),(1531,1135024761962668118),(1532,711654513434615946),(1533,711653962940539014),(1534,6789226075725204103318),(1535,576493741410746415),(1536,563016479982190621),(1537,1134977482224287806),(1538,100616991588398),(1539,8412728729038313152669),(1540,100616991866926),(1541,86871888846983),(1542,124806650757288),(1543,8412557571359201657000),(1544,76171219020334484220641449),(1545,549497985324171314),(1546,1135039055613829232),(1547,1116992771535577142),(1548,7490224873471770607772),(1549,1058449279075877039),(1550,124806315171975),(1551,6789226075724801294471),(1552,626466575550026989830371754123),(1553,810742502202146832),(1554,8670987630975357599883),(1555,52896334436872588398510110),(1556,6862652716215257718842),(1557,134704402981044),(1558,1035945574522355770),(1559,53199193135121246081597470),(1560,963853886832238615),(1561,4464548966684787605536),(1562,8264843986837359870045),(1563,1008905284121591904),(1564,711654509138894875),(1565,10603978843),(1566,1103507265045233832),(1567,6789217056979600720008),(1568,4058639521273291726862),(1569,549472143847866394),(1570,9335043392731394293913),(1571,4722875423716425531439),(1572,98414411309094),(1573,33249260460538089728892942),(1574,8264983604474263158880),(1575,1294399),(1576,576527829895462971),(1577,123153557487675),(1578,114910240563337),(1579,15704383535),(1580,1080965627274182828),(1581,16644964481),(1582,1085463728873529489),(1583,563016481660272696),(1584,85771571437601),(1585,70728875638809422381695030),(1586,963839045975851037),(1587,14362304598),(1588,8744598960837414461610),(1589,7896053243092507738142),(1590,842269348257308817),(1591,846779546430816403),(1592,55314186107630342338822174),(1593,87421711753363),(1594,96217939001489),(1595,995412625906122888),(1596,1058442681200525451),(1597,87421711687819),(1598,6973711525362110013470),(1599,97315168149536),(1600,576493741612138528),(1601,68723436617760),(1602,1085497267669303441),(1603,8892294512816187367510),(1604,68916778546300497022845068),(1605,64684505060910222651138134),(1606,8412728726288996737169),(1607,1026944424595398801),(1608,1026944420635943057),(1609,117653515804703),(1610,136351656296505),(1611,7895855035226115416143),(1612,9150404814659709632569),(1613,563016477834666016),(1614,12013789331),(1615,810742502202245148),(1616,9335137998015349260457),(1617,1080962878159519856),(1618,85768417165345),(1619,72539681526791032585560078),(1620,9298244509318241558704),(1621,1135035756072149085),(1622,623988277693617491513252724884),(1623,3948067150369521066031),(1624,1135035759562022942),(1625,1080947480969617441),(1626,1523835),(1627,86871619936289),(1628,102264782938136),(1629,10201554968),(1630,102266796204086),(1631,8486186877131357364311),(1632,9150422813660022513722),(1633,9298275991627162722397),(1634,846779545692659869),(1635,9297996753056431849534),(1636,1135006073687965819),(1637,76171182108800598988800062),(1638,1139540460714778804),(1639,623996740063494162398835490910),(1640,87421711728779),(1641,1116971880478531599),(1642,58830784970802),(1643,1085497266528452713),(1644,5829747648523970002974),(1645,123157584068704),(1646,102264246067216),(1647,131953677680751),(1648,67705712670180088998838368),(1649,9150598488137800417432),(1650,74962256266689966742110352),(1651,837755300987248698),(1652,711652313672663073),(1653,1026944424058912921),(1654,1085492869623152793),(1655,8485925660655717310486),(1656,837739906817835070),(1657,76171182140359338062487722),(1658,8634040080387332194393),(1659,1035913683047768091),(1660,8670811988390934077609),(1661,6899888521919587336334),(1662,842273747645841542),(1663,623991297757334950383647916064),(1664,4868332966698394938873449019858976),(1665,1134990677102207000),(1666,76170960747846425438306366),(1667,1135035764393869423),(1668,126458870489184),(1669,138546787508327),(1670,8486150853280932290575),(1671,557138306461838821665126088838),(1672,614090803521065507914465083486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520130,get4 s2520130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344e3e084510f45 0x34563b2856f0ec5 0x345e363856f0d91 0x34663d5856f0f59) (w 0x1eaa68dc5d90fc5 0x2a4433c4d1d892a 0x15f2548c69b0eba 0x4a68fc7ab092a)) (q (w 0x15c43c44acd959a 0x342e68587d89a43 0x348e3c689ed0f5d 0x30da5c5cb8b04cd) (w 0x349637f8bf108a2 0x1f843cf84510f79 0x1d663ac87689a4f 0x4a661c81290dbd))) (q (q (w 0x28aa61cc12f155d 0x2a443b34d298432 0x291c3b14a918ed2 0x1592695c76b0ece) (w 0xbbc4024d2d836e 0x34c617786949a5f 0x13241a482ef1605 0x29b2581cccb140a)) (q (w 0x1c846634d33828e 0x1fc5bd4d358fda 0x23c426b8d3116f7 0x3a26bcb030992) (w 0x5045de4d379282 0x1f430881851a73 0x135e6278b0309ae 0xa9407b8a4305b5)))) (q (q (q (w 0x2dbc4a08c149487 0xb740c4807d1742 0x135c52180f7028e 0x1324478834b040e) (w 0x6a45b044d79606 0x5240d386949283 0x34cc65b8941030a 0x89456d4b6f996e)) (q (w 0x34ee4878c030aa6 0x154c1128a711475 0x34ee4878d3b1806 0x159469ec2471351) (w 0x300c2a982250a76 0x243c5b784d71a76 0x2f5466744d79606 0x81c4e586bb18f6))) (q (q (w 0x18541a5876b1522 0x135c26488f1068a 0x2a46195883c9397 0x2c0e3f18c150f5e) (w 0x272c695861919fe 0x135c42084c911e2 0x300e0d3869a9397 0x69c30c85690d51)) (q (w 0x272c6598c03068a 0x2db226bc4d71082 0x16f426b49cb828a 0x19642b4865689af) (w 0x22840a48182999f 0x34ec43988a29a77 0x212a69dc8a101da 0x290c43d8657148e))))) (q (q (q (q (w 0x34ec627855b01da 0x290c43d8658948f 0xd2c10380ed1a7f 0x135c69d8a470ab6) (w 0x3b44a08186948f 0x16f41a4872a9a83 0xd2439a4d438992 0x290c43d89f09a8b)) (q (w 0x350c1a5820701da 0x135c2ad8a4708a2 0x2fa65f486e4948f 0x2b6a665ca471995) (w 0x291c30c4adb9222 0x350267fccff11c6 0x6745f48d4790e6 0x2fa666584d719fe))) (q (q (w 0x196256dc22315b5 0x89429d85651a7a 0x154c3844adb95b6 0x243c6658be915b6) (w 0x17646894709948e 0x16f43cd4adb8b7a 0x114456d86190ad2 0x16f46934adb8992)) (q (w 0x1324523870915b6 0x3402523cd350e13 0x8ac33c81a90b7a 0xd141a5820701da) (w 0x347c3ec4adb8992 0x2b6c42086190ad2 0x2c0c26b8709148e 0xa5a26bc7091a56)))) (q (q (q (w 0x2b6e2288a478b7a 0x281226bc70909ae 0xd243988515135a 0x3082384cd431a76) (w 0x9ba4d6c31f066e 0x52403f832105aa 0x195a581c22310f6 0x34cc34a8d31134e)) (q (w 0x8ac69b49a79606 0x156c0768a4310f6 0x269e1a58207134e 0x3b4521887b1065) (w 0x132422888f10ab6 0x351c5b74b038b7a 0x81c58189a717d3 0x2c22384c7090696))) (q (q (w 0x269e1a2869b05de 0x269c076822b1579 0xd2c10387210992 0x16f43ac49a78e12) (w 0x1aea55ec3450992 0x68c5f38d41027a 0x81c55e89a71806 0xd1438487210696)) (q (w 0x3dc5bd86588e13 0x21ec46a8658934f 0xd2c39a8207134e 0xd1438487670692) (w 0x26b410f8c208e13 0x19d410f894291ab 0xc7415282a10372 0x18624d3c339063e)))))) (q (q (q (q (q (w 0x1fb440282ef1976 0x2ae24d6c7090026 0x32dc3488abd8672 0x135c4d681a3034e) (w 0x2c265d88320935b 0xc74114821f05a5 0xb4e13c8949063e 0x4a5bdca2d0f55)) (q (w 0xb4e26b870905a6 0x199c19c81b7063d 0x1a412b41918322 0x2f2c06c841f07ea) (w 0x178c0c889f509a2 0x193c0d586490e06 0xc7410482a513e2 0x9e466c8949063e))) (q (q (w 0x6da034cb7b0026 0x64618f831d054a 0xb4c03441ab9292 0x1c2426b87ed17ce) (w 0x15042244069935a 0x243c02787ed0c32 0xfd60348709009a 0x5042de85e31779)) (q (w 0x26ea20fc14710ea 0x52c1528b1f15c6 0x178c424414b84f2 0x201430c82dd0296) (w 0x107c4a483050026 0x1a41fa801304f2 0x1a64d687090fda 0xc1a0a5c5e30f01)))) (q (q (q (w 0xb4c0d5430781ea 0x6ae384801304f2 0x16f4169c3990db9 0xe660098149028a) (w 0x16f40a1814705a5 0x11440d5839913e2 0x1a6384801300d2 0x135c5f389a70d65)) (q (w 0x1a40ce81a3135a 0x5240a286b28357 0xe660768c7085a7 0xfd60a381410ccd) (w 0xfd435981430ca1 0x68c0ce81ab05a6 0x28b43d7406980d2 0x1a603487ed0e12))) (q (q (w 0x1c0a0d5c7ed19e1 0x134220fc6f70bd6 0x2fc08d47ed9622 0x1c2403481aa9293) (w 0x2ebc536841e80d3 0x19441cc81828357 0x3b4348441f8d2a 0x11c0c389a7827e)) (q (w 0x13ec46a49ad975e 0x88c612853b03b6 0x1f9c30c84491377 0xfb45e94a2d921e) (w 0x1f9c30c8adb09aa 0x1a438484d7145a 0x28b6384861887db 0x1340278a270891))))) (q (q (q (q (w 0xfb43f38a2d144f 0x3416e8bfc87db 0x20c4191833706be 0x1e641528191060e) (w 0xc82183c8330d42 0xd8a571c225054a 0x28b22c0c4d50b02 0x178c3814a2d8fce)) (q (w 0x32d457184489623 0xfb40348a2d1622 0x2ec6667861896f7 0x219c008863901c5) (w 0x1b741df8ab302ea 0x463c987970d7e 0x125c2de86170f35 0x50c3fe87ab0d8e))) (q (q (w 0x2dec38483ed1762 0x2b6c1b7878881c7 0x38e38480e30ffa 0xb6a1b7c5810c31) (w 0x13ec00681db168e 0x26a429d8333066e 0x2e44878449044a 0x2c4465a8581816a)) (q (w 0x135c1f68b7b01c6 0x67435940e380d2 0x67420f43ed8346 0x4141f683390cc6) (w 0x1b6a30bcb6f1a8e 0x6743724639833a 0x107e0d3841e8e13 0xfb2588c3390321)))) (q (q (q (w 0x2dbe5b78d47028a 0x50c5bdc19d0ca1 0x2fa465a4bb187da 0x185c0ce8bae977b) (w 0x6740d546178012 0x6ae1f686171622 0x5445b7819d1359 0x185c5d88cb48c2f)) (q (w 0x32dc1f681050356 0x135c0718a2d177a 0x16044c540e380d2 0x282082ca270cb2) (w 0x26ec4c641ab805a 0x26322c0c98b121e 0x16044c5865915c6 0x38c03484d7145a))) (q (q (w 0x16040828a2c8b03 0x1a6071806909ae 0x1cdc3f083490ff9 0x12d2071c0690fae) (w 0x1e8406780ed11e2 0xd2c37585bd10f6 0x1f5c2b48b9d0992 0x1ec407180690fc2)) (q (w 0x1f45f1410580d2 0x156c0c488f10f1e 0x1bac2de8a4301ee 0x19a430c84c90696) (w 0x1f843eb8569020a 0x1a468880e300d2 0x41603f881a81c7 0x1a425ac5e30f61))))))) (q (q (q (q (q (q (w 0x3741f940e381c6 0x1dec38b87a102ea 0xd2c24b85bd0f96 0x51437586cd0f62) (w 0x49c03487e10292 0x1f8419380e3006e 0x106c3d0432780d2 0x1ec41a584970b7a)) (q (w 0x51c0a186eb0d9a 0x1a41938669024e 0x38e0348d1101c6 0xc9e0a381490cd1) (w 0x38e03484b501c5 0x1bac5ea8c7b0cd1 0x6a40ce86cd0d1a 0x1a603480e30346))) (q (q (w 0x1dfc0768071192d 0x30cc268845111e2 0x1af2038c0090992 0x1afc22880e393da) (w 0x204a1f9c4970d8e 0xfcc39487ad0692 0xaba038c86f00e2 0x2484190831f15fa)) (q (w 0x1c648780710452 0xd2439584f30e49 0x16221f9cacd0992 0xde427c84fb080e) (w 0x24fc141800b06ea 0x88c03f8ba30632 0x1a40388c7b07e6 0x24841f743758992)))) (q (q (q (w 0x31ec48783750452 0x1c6034807117ce 0x11441bac9ed0db5 0x1c437286df0dba) (w 0x2bf446540718b7a 0x8a44908321063e 0xfce58b850087df 0x186468b84970256)) (q (w 0x4ae48783ef0696 0x18dc0d881b30b3d 0x37406c83810ca6 0x6ce2068bb706a2) (w 0x37406c83970c95 0x4cc3868bb706a2 0x124c24884f11796 0x82455a438189a2))) (q (q (w 0xce418f860107df 0x1e6c3ce87a309ce 0x1ad45b4848f0702 0x2cb21c0cbc909a2) (w 0xce418f81c707de 0x1b44689441b91aa 0x1e643ce84e70836 0x2f241c084510f36)) (q (w 0xdc26488a10026 0xce4331438182da 0x114426884951a0e 0xe061c08bcf0a02) (w 0x24040b688a10c31 0x106e0b688a10026 0x2c20d828704d5 0x246c57e831909f6))))) (q (q (q (q (w 0x4ac1c082290a76 0x4ae487807100d2 0x1e0218ccd190c31 0x4ac3d5834b139a) (w 0x2d6a038c5bd00e2 0x4ae3d986c1073a 0x6441a489d109a1 0x169414f43819a86)) (q (w 0x2a42cc859f072e 0x212c273840d0876 0x124c65587a30fb2 0x1ad45b484f10922) (w 0x1862054c4d11796 0x1b1a14fc0710702 0x28045e68b11092e 0xa7c2bb879b08a2))) (q (q (w 0x1c41c080130b7a 0x1254536884a853f 0x2c0c1a5820709a2 0x30d21c0c34b040e) (w 0x2c4426484d114da 0x1c41c0834b040e 0x2c0c6274381853e 0xc821c0c29f0702)) (q (w 0x106e57182250372 0x2a422885010c31 0x38e07186c68153 0x2c4426884970d7e) (w 0x1c420d83810152 0x12d614f82c1060a 0x12d4228845f060d 0xe0418282c10152)))) (q (q (q (w 0x16f4038829f0836 0x1f44e08680853f 0x2c0c07b87810312 0xd2c1a482070e52) (w 0xc1c0998728860f 0xa7c03887030f56 0x4cc20d83188267 0xa7c0388703060e)) (q (w 0x4ce507837c80e3 0xf9c495899b104d 0xa7e2688bcb091e 0x2dc206dc0db0fb1) (w 0x1dac2d1883d06b2 0xd146164307868a 0x1c414b84510c32 0x15bc2ba878a8633))) (q (q (w 0xd6469087d286b3 0x1d8a18cc31906b3 0xe0622883451852 0x12d622889bd0ed5) (w 0x15d43c889511521 0xe0430c84b509af 0x12d406d8071052e 0xeea06dc071052e)) (q (w 0xe062a68539021e 0x114418c829f01b5 0x16f40348071052e 0xa7e628875a81b7) (w 0xa7c18cc5750f01 0x76c133429f8f56 0x36c14f44f1850e 0x36e2f1807180e2)))))) (q (q (q (q (q (w 0x2f417780e71975 0x21642128433132e 0x11444c2848f1256 0xa9419183330f26) (w 0x8a438181910b7a 0x238c22489210a9a 0x1096308890f196a 0x13ce490823b00a1)) (q (w 0x1a403880db0849 0x36e53e819080e3 0x6463b185750ead 0x1e8a159c2b31549) (w 0xbc1d644258bb2 0x50c5b6402f8a46 0x16064e580708a47 0x16963818b4b1065))) (q (q (w 0x49c2d28147189d 0x2a4424812a8b4b 0xc142e784c90b4a 0xb042c080a98b7a) (w 0x313c44d412b80e2 0x11442648d130a02 0x4ac03881490b7a 0x2a603882c10152)) (q (w 0xa7c18386b51a09 0x1d6a095c0a90b9e 0x4aa14fc345060e 0x2efa054c0a915b6) (w 0x1034501412b8942 0x238c381884b1066 0x243c48881270a46 0x1e4c227834e860f)))) (q (q (q (w 0x16f41838d1308a2 0x2a603880a90992 0x1f6214fc29f198d 0xa5c25a86b509ae) (w 0xc643d54307853e 0x2a414f83070633 0x2a60548adb0b7a 0x186468c89b91a2d)) (q (w 0xa7e0a48145189e 0xefc248816f0365 0x34e4268840d0ca2 0x193c32486571066) (w 0xa7c33587030b7a 0x6da0b7c071024e 0x5ba0d9c9211222 0x1c403481b30892))) (q (q (w 0x18620b7c0a9121e 0x16f41f9429f989e 0xa7c68c8d17092e 0x248418a84b0853f) (w 0xa7a183c90f0a9a 0x51c0a183070892 0x49c03484c902de 0x12220b7c0a900e2)) (q (w 0x4424b8175015a 0x1e4c3b786bf0dba 0x514008cc4f0b7a 0x49c16089f10292) (w 0x116c22f845100e2 0x42056c16f08ba 0xb0405681470286 0x117c2288071024e))))) (q (q (q (q (w 0x460b7845d08b6 0x243c0d98143060d 0x2b42248010815b 0x2a403880690992) (w 0x13241a287ec8023 0x2b60088cb50c32 0x2b468c88151a2d 0x5be4f686fa815b)) (q (w 0x4fc381865713e2 0x33c2056c071015a 0x4405681b3989e 0x2b60088adb06b2) (w 0xd143ad8b630d75 0xa7e65a82970c32 0x346468a8bd11a2d 0x4f42de8297053e))) (q (q (w 0x1c40568cb5024e 0xd6400881b30022 0xe0422889c2815b 0x2b448885bd052e) (w 0x1a4054890f00e2 0x69c33640118022 0x3b44b980698352 0x1b9c55786da80e3)) (q (w 0x1b7c1ba86e48153 0x1c420f40ad833a 0x1c60b68a6d0306 0xb7c056c4510159) (w 0x1c62de801100e2 0x6ce0a481a307e9 0x61c0d181a7134d 0x5bc381429f808e)))) (q (q (q (w 0xa7c0d98adb0cae 0x68c07186c082df 0x440b78451027a 0x1c400881b3148e) (w 0xfb40a28bb081c7 0x5bc056829682df 0x4403880e30b7a 0x1c60ce86e28023)) (q (w 0x30ec36f84c70f01 0x38e0ca869e815b 0x9b413781fb1a51 0x1eac25f8788853f) (w 0x1ebc25f878c85bf 0x254425f8aec860f 0xc821bac5c9069f 0x139c4eb43818446))) (q (q (w 0xfce2de8850877f 0x4ce23084670265 0x162220fc4df11b5 0xc8222fc4f909f6) (w 0xa5446344a185b2 0x12fc3ad44b18642 0x12fc3c844b58eae 0xd3c5df44c78f66)) (q (w 0x257c1e589f689af 0x237a291c4dd08d2 0x18242e34581888e 0x171e23384e08b4b) (w 0x291230bc1a10cd9 0x18241ba464981fa 0xfcc4ba4375888e 0x1e2c25f87ac8c97)))))))) (q (q (q (q (q (q (q (w 0xb7c4108306897f 0x131c1e785b9099a 0x2394174884f12be 0x107c4bb864b12da) (w 0x21b446d844708d6 0x13365928182883f 0x2142325c4590d3d 0x694337441f883e)) (q (w 0x185c348464f833e 0x1a2c0d286ac8c2f 0x1ad607e84448ca7 0x1ad2368c1c11a59) (w 0x2b420b896f071a 0x236c428846706e6 0x107c2e388508d6b 0xe34222441f91b6))) (q (q (w 0x1b460dd86d08b8f 0x284052824100bd 0x9060d2800e80bf 0x2142386c5b510a1) (w 0x107c46d84e108d2 0x1cae43780ac883f 0x20dc08f820118a9 0x136405680ef105a)) (q (w 0x11123c4c41f11b6 0x2b407e8187003e 0x61402484b08f97 0x252c3e5896f0292) (w 0xd3c21188d3096a 0x25b4056884f06fa 0x236c26c83f312ea 0x139c472841f0792)))) (q (q (q (w 0x21442dc82df097e 0x2b426684448963 0x12fe20f88db09b2 0xfcc03f8b310e55) (w 0x23ec4bb472b815a 0x1ad439580ef142e 0xe6c25f80cf01f2 0x23942dc82df0962)) (q (w 0xfcc4ba8851015a 0x12c642885b5083e 0xc1a35ac46b09b9 0xba44a684dd0b02) (w 0x25d44b6885111b6 0x236a2c0c8e507e6 0x3f44b7472b8d6a 0x1f4e42880ad01f2))) (q (q (w 0xb7c395858112ed 0x16d425888510b72 0x137446d44b190a2 0x51c0a486588b03) (w 0x204e3e4837c8fdb 0xba440ac0d5126d 0x183c19584d69037 0x239425a84c7091e)) (q (w 0x2dcc2c044b58e1a 0x182447282e9069e 0xfcc4ba8977096a 0x131c23484dc898f) (w 0x12d625a88db10a2 0x612263c14912e5 0x25bc26bc9111236 0xc1c4b884230f96))))) (q (q (q (q (w 0x13ac16f85a50a2a 0x236c26c894b0b72 0x214425880ad083e 0xfcc4ba82e912da) (w 0xb7c1ba858085bf 0x25d447282e9069e 0x1c3425a83f312ee 0x2534218878885bf)) (q (w 0xc1e46d841f12e2 0x1cac4bc83bb0e59 0x61c0c1804709d6 0x3bc46d846b0962) (w 0x21444b68307015a 0xadc45242df85be 0xc1e0c1811d0246 0x47409182b70199))) (q (q (w 0x236c291841e869f 0x135c3e9437585be 0x213c275839b097e 0x107c05688db06ea) (w 0x25b442884b105be 0xb7e3278616815b 0xdd634d819f0d75 0x1f8a1f9c0ad0c31)) (q (w 0x1f6a20fc6230c36 0x1f82211c8e70ad6 0x19ba258c61b0c3a 0x1b6a25ac199031e) (w 0x1e0a25fc6df14ea 0x6743dd45158c72 0x1e0c0d4867c8a47 0x16960d486808b03)))) (q (q (q (w 0x1b7a304c1a90d11 0x148c373460f833a 0x1a8c0cf86c08c2f 0x1b7c0c786c08c33) (w 0x18e60ca86908c3b 0x1342386c1a70d55 0x20fc54d44d1815a 0x2b41a289de8e57)) (q (w 0x182630487ba8e5b 0x1a0a3c4c0ad1679 0x1a603486a5034a 0x16323e5c1a70e0d) (w 0x15c43c047d398fe 0x183c3d248218f5a 0xa341458b0a907b 0xf241e7895c90a3))) (q (q (w 0x2286557868890db 0x1e2e47384230f15 0x3142463c40109c1 0x31ec33548cb815a) (w 0x22f645e86e891a7 0x134a20fc41f0fc9 0x63c31c48d5815a 0x236e033891c8c73)) (q (w 0x19f2244c0ad0911 0x1e3a46fc6db0332 0x189c3d848e58c4e 0x1c3638687ba91cf) (w 0x1b8247dcc390d85 0x25b61f686c3031e 0x25be3c185710f75 0xc920bac0ad02e9)))))) (q (q (q (q (q (w 0x3a408e43258512 0x153411b4975817e 0x262e1948c8092ef 0x1a024cdc37114b9) (w 0x1dc5bd49a78342 0x1e9447d8782935b 0x119c42748fb8f76 0x188431387e49373)) (q (w 0x1a54263866c9377 0x193a4dec19f0342 0x1a4433382d312e6 0x1aca169c16d137a) (w 0xb7a327c693033e 0xb4c07e818700f2 0x18e432742d39296 0x193e42987908c73))) (q (q (w 0x214e579895704ad 0x2a624dec18f0d9d 0x12c420f49c18692 0x12c631087b2883f) (w 0x270e34381d90ced 0x19c24e5c1c51821 0x79c4e449cd8f12 0x50c0db8a3a9393)) (q (w 0x2b40bb49d1828a 0x121e056848682ef 0x13824f8c141105d 0x27ac5ff4a0188d6) (w 0x283e0a181ba9407 0x283a50bcc7b0d29 0x50c37d4a0f828a 0x18845804a2d828a)))) (q (q (q (w 0x291e11181b6948b 0xd7c13883231635 0xf3c1e2887e94bb 0x5760ae831a94eb) (w 0x18a631489450f81 0x1d0a4a2c0650cf1 0x6843384a7d98c6 0x29741b14a918d66)) (q (w 0x2a96652878294bb 0x2b3636581a30f79 0x2b6e3df819d0dd5 0x2bce3a2819d0da9) (w 0x162257ec9a50ced 0x179c38c4b018a42 0x12d45484719815a 0x2a462708405096b))) (q (q (w 0x1f724a8c9510f1d 0x1f7a581c78f0ae2 0x134a588c7910ae2 0x2b424580ad07ae) (w 0x5e605681788917 0x135221dc0ad0875 0x2b40bd44d3815a 0x133e05684ce82f7)) (q (w 0x110221fc0ad087d 0x2b421e4441815a 0x1236056848c887b 0xf8a1f0c0ad07c1) (w 0x2b41ef43e3815a 0xf9605683e487bf 0x226a26ac0ad0ff5 0x2b44c247fb815a))))) (q (q (q (q (w 0x26160568ad49137 0x4a2d3c0ad0b4d 0x2b45424013815a 0x22de05688b6950b) (w 0x294256ac0ad1775 0x2b45e54a51815a 0x292e0568a4a962f 0x277a59ec0ad17bd)) (q (w 0x2b42b049df815a 0x266605689988ac3 0x22223fec0ad0ff9 0x2b46774889815a) (w 0x20d605688349697 0xdba008c0ad0021 0x6c13740ad815a 0xdbe15282d50372))) (q (q (w 0x1e8a5adc01b16b9 0x35421e4b5d8c42 0x1f6631087d896c7 0x1a3a3e8c6210fa1) (w 0x2da6310879100ce 0x1f7a5b6c6210f21 0xebc1f04b6f8c42 0x9ac00e81ec96e3)) (q (w 0x2dce1c1843e83db 0x9aa3f5c7eb0bad 0x1c62221c2670886 0xecc5e147198936) (w 0x34426a4b9d881a 0x2ec602981629747 0x13825ddc0f9030d 0x124c46a4bbd83aa)))) (q (q (q (w 0xe240b543e987d2 0x540f782329787 0x96412b80ab007e 0xd84155817902ee) (w 0x1564555401586c6 0x7be16e84b88157 0xfca119c0730029 0x8140d542598ada)) (q (w 0xfca0d5c4ad0712 0x11442674bcb8af2 0x191409244cf8c4a 0x29a5e7c163179b) (w 0x2825e8c11d0c8a 0x2740b5415b82b6 0x2f4e03f8a64813b 0x229626e88a50239))) (q (q (w 0x14fa549c1491525 0x15ac1f94bdf8796 0x2f860048be097c7 0x266212cc62b04b1) (w 0x16e41c949998692 0x1cc6204be9888a 0x2ffe22483f297fb 0x2662608cca1121d)) (q (w 0xb6454949998ada 0xb664988b8510f6 0xf7a610c06107c9 0x2d41904c2987ce) (w 0x10342204c2d854a 0x30e606784409867 0xc8261dc3f107c5 0x2afc1324c41859e))))))) (q (q (q (q (q (q (w 0x2afe10489a084cb 0x14ca628c3f107c1 0x178c1f94c6381aa 0x31fe247848698e3) (w 0x91611f8245014d 0x2f02640c49b1111 0xbdc0914c978766 0x1ab43a7868b005a)) (q (w 0x263c50689a5019e 0xfec27142f782ea 0xbdc345884f1026 0xbde3e4860b134a) (w 0x2d7422383510961 0x2f7436989bb08d2 0x1b4c4dd846916ba 0x152a4c7c9bb0b66))) (q (q (w 0x18844c7454b8cc2 0x263e1e283ba8cc3 0x1b3a4d2c6210ed5 0x12c42068621116e) (w 0x1b4c33084e08c43 0x188631089a4941b 0x16cc4d2c4c30fb1 0xf9c5b68b5d1376)) (q (w 0x2db44d28b5c97bb 0x26ec2d9806107ce 0x89431049a5941a 0x2f745b4801304d6) (w 0x2a6c48788dd0b0e 0x26ec305848f0b66 0xffc1fc840516ba 0x1b4c3e88a45141a)))) (q (q (q (w 0x1b4c33084dd134a 0xe0c2d987d887ff 0x2c0038bee8c43 0x2db438984b08cc3) (w 0xffc5b78a0d07ce 0x2db45ae89bb0c42 0x30da1ffc9bb0b6a 0x18ac3de44b18c5a)) (q (w 0x73425846218c5a 0x12c2369c1cf0392 0xffc5cd85fd066e 0x18b43dc47138a42) (w 0x156411d86028fa3 0x1e7c20687ae8fb3 0x35422049a58c56 0x283631687ba9377))) (q (q (w 0x12c20f6c1ed04cd 0xffc300893b0156 0x24264848012948b 0x1f7217cc2f90bad) (w 0x189c5f84b5d8c4e 0x2db62d9888e96d3 0x1b2a5b7c93b16d1 0x18ac3d74b9b8c56)) (q (w 0x2fbe31586e897bb 0x1e7a652c62b0d59 0x18b43c14cc78c56 0x139c30385029997) (w 0x104c14e859e999f 0x8342a5429d8c0a 0x181414e89a10426 0xe1c28285ed0c0e))))) (q (q (q (q (w 0xffc3038ccf06ce 0x139c66586210af6 0x155c2c485130a62 0x27b459f846d077a) (w 0xffc303860509ce 0x223c3698621088e 0x28344238ccb0766 0x1744413420d8fa2)) (q (w 0x188444783ff041a 0x16242e98712841b 0x211a109c621111e 0x2cfc665844713da) (w 0x210c109855708da 0x223c1ff87d1041a 0x223c2d986d30c42 0x19c3168682841b))) (q (q (w 0x1bc450642139996 0x19142c38a76853b 0x223c31083ff0da6 0x16cc3e84387841a) (w 0x181c3788846877b 0x298450683e71996 0x188436983ff07fa 0x2c8414e4413841a)) (q (w 0xf2c42385fb0ba6 0x181c1c38413080e 0x332c310888f07fe 0xe84369864507ce) (w 0x27b41de429d841a 0x118c59f8ccb088e 0x18841068205108e 0x84c1c3c88f0da6)))) (q (q (q (w 0x12dc2584213853a 0x223c1ff8283050e 0x1841f0429d8c42 0xecc55f860704d6) (w 0x24ac50684e7108e 0x1f4414e858b0ba6 0xe1c20383cb16da 0x19141d082130026)) (q (w 0x1b4c665820d07ce 0x181c302888f0c42 0x2d72106c3ff0c16 0x2392109c20d12c2) (w 0x1f5a14ec20d12c2 0xe1e106862712c2 0x13641ff897f0fed 0x2d8c35743bd841a))) (q (q (w 0xef2203c6270ea2 0x2dbc1ff43bd97b6 0x2582209c20d09b2 0xa0c143841310ae) (w 0xfe426c83ff077a 0x13ec4b043bd841a 0x104e10683f9077a 0x101e2dd840d080d)) (q (w 0x111c203862711dd 0x104c473899d09fe 0x8341fc83bd09f6 0xe1c4f6888a88c7) (w 0x104c4af88e708c6 0x111c1de84fb053a 0xf821dec20d07f2 0xecc303862719a6)))))) (q (q (q (q (q (w 0xa74530821311ce 0xf9c1ff837b08e6 0xef4009840507f2 0x832109c20d0c16) (w 0x215c1ff429d92e2 0xdec109829c86f7 0xc02109c20d09b2 0x27b4473429d8652)) (q (w 0x111c4af83871116 0x2da21bdc8e5041a 0xe1e0e781c9039a 0x239a087c4a7021d) (w 0x257c4ce888b080e 0xffc1c3810f06f6 0x25841bdc20d088e 0x123c5ce43bd841a))) (q (q (w 0x215c3cc87c70f52 0xffc30283bd0f0e 0xef6106837b08d2 0xffc1de84a70e5d) (w 0xef6106837b0426 0x13e42e9884f1255 0x84c1ff83bd104e 0x84e106837b08f2)) (q (w 0x1f521bdc5f70b11 0x16cc62d43bd8c56 0x27b41de44078426 0x11a46638447080e) (w 0x2f74106821318b6 0x18ac3c6420d8426 0x836109820d080f 0x1372109c4ab09b9)))) (q (q (q (w 0x2792209c621041a 0x16cc1de4463918e 0x16dc4dd874e88db 0x16cc1de83830c56) (w 0x316c2da8cc7081a 0x35418386ac877b 0xe944d28441019e 0x1f246638413109e)) (q (w 0x18ac1ff820d0c42 0x20ac1de8ca4860f 0x104c5ee884f060e 0x18ac1ff86210f92) (w 0xef6066811c860f 0x1d3c183838308d9 0x16dc3158cc718b6 0xecc323430798b6))) (q (q (w 0x2c8c0c782f688db 0x834663830717de 0x2f7431584a318b6 0x188420984ab1736) (w 0xbde62d85b507fe 0xe1c183c83f13c9 0xbdc10683ff111e 0x25c41bd8b9e870f)) (q (w 0xc1a1bdc5a90b9a 0x8341ff8b3f0f32 0x10341c385b505ee 0xffc10683068827) (w 0x211c20987a905ee 0x8fc2c544138826 0xf145808a4488e7 0xffc29c8a0b0786))))) (q (q (q (q (w 0x335c28143c5911e 0x2cfc2588383047e 0x181c2da86011276 0xf1450684e707fe) (w 0x223c5b687d1121e 0x193459f447985ee 0x11e41f384b18b6a 0xf1450687d1108e)) (q (w 0xbdc4478b6d121e 0x1f44258884688f3 0x2db448783c5141a 0x1622258c2f7111e) (w 0x11e429084b107ce 0xecc63f82f7111e 0x104c30283c5141a 0xbdc5b6890f108e))) (q (q (w 0x153428b8a0c878b 0x2db43e883c50a86 0xffc3038605108e 0x13ec18343c585ee) (w 0xf141ff820d05ee 0x11e62d489d88827 0x11e42fd84fd173d 0xbdc27e837a88f3)) (q (w 0xdee1ff83c5041a 0x2c2c3e1864d13b5 0x11cc1f381fb0dfe 0x17f42c4858b1416) (w 0xdec2eb85b505c2 0xffc4878479094e 0x104c17b83c5041a 0x213c2fd437b8b66)))) (q (q (q (w 0xdec2e6851f09f2 0xffc17b83c50826 0xc1c66542f7870e 0xffc2038787041a) (w 0xbde1f9820d85ee 0x8343ae89230d85 0xd7e106835e86f7 0x2dd21c3c20d11a9)) (q (w 0x1fe400943c58a9a 0x14e41e188dc87ff 0x24045c08724880f 0xa0c58e441386b2) (w 0x1cfc1a383f288e7 0x24aa23cc20d0b6e 0x12c62a68539131e 0x2c5429082871641))) (q (q (w 0x248411384b10b56 0x2404392892f0826 0x52c2d9847906b2 0x11e61128a5c8827) (w 0x184a258c18f0d79 0xf6c22044b78bba 0x21521edc48d02f6 0x1bc43ce44d9983a)) (q (w 0x14160cc81768a07 0x24fc1498b7103d5 0x1e7c2b582251476 0x51c0a488330102) (w 0x2342b58503052e 0x1412281c79f07e2 0x49c28186dd189e 0x85c12b801313ba))))))))) (q (q (q (q (q (q (q (q (w 0x8d40f886330c82 0x24404983230556 0x1bf43cb836106c6 0x15ac2bd8305041a) (w 0x1e741da829707e2 0x16b454940918766 0x2f9c0c180eb1066 0x1a840a088731572)) (q (w 0x6840d286dd0d7e 0xecc3ce80910332 0x15ac6284091852e 0x142c52786fe8127) (w 0x8946438267120e 0x85e6498c6a83e3 0x8d603d80250149 0x1e542028bbd04e5))) (q (q (w 0x20ca281c1a70557 0x145e5dc8c7b10e6 0x145c2a5cc930db9 0x140e28186a1052e) (w 0x140c35f81a30555 0x2ee426388328557 0xa5c0c786dd10e6 0x9d41988216898f)) (q (w 0x1b7210bc2970556 0x69c0ce86a10a2e 0x131c35042758f2a 0x85c35f82ab833e) (w 0x1c9c1918a02842f 0x258413c88331656 0x323c393807915be 0x2aa44b98af91326)))) (q (q (q (w 0x1e7c3cc8c6d1922 0x1afc14b820d042e 0x152a10bc54b0556 0x1afc14b82170282) (w 0xaac35f82750556 0x6a43ca4217852e 0xa5a13ac2170cfe 0xaae07581830282)) (q (w 0x19fc15581990db9 0x2f2c3bf42ab842e 0x19fc1558548898f 0x85c33f842d042e) (w 0x10b64d98a1e8557 0x140e50a8a9b19d9 0x1e7c3c980910125 0x2ea43bf82770a06))) (q (q (w 0x23445f380610e4e 0x1afc36e844f1552 0x6940d081990d42 0x19fc13a82ab052e) (w 0x5da048c799042e 0xae417e409380c2 0x6c08e42178baa 0xaae19a8c8a84eb)) (q (w 0x163a227c0951911 0xff405345178a3a 0x2fc0b1454980b6 0x155e01183ac8a97) (w 0xef2066c4310199 0xa421dec3730742 0x2352148c1c70396 0x7c1c843f787ee))))) (q (q (q (q (w 0x16a65d483f28723 0x1e4c39385e31331 0x173663887928b57 0x17461878535109d) (w 0x173647785690b99 0x1e741db856707e5 0x1d0417285cc8ba7 0x11e22e6c20d1752)) (q (w 0x2ea42e685d30122 0x11e601c85ab041a 0x16ae19989a30bf9 0x2cb22e6c2251241) (w 0xe6c1c845d385c2 0x77c28b826d0a22 0x15c41f943918a3a 0x17341db879d0efe))) (q (q (w 0x83401c84790f3e 0x14041f943b79752 0x147627f88ee8a03 0x17361388ba9159d) (w 0x1704289886118bd 0x249448d83ba8bab 0x14ec1e385410b0e 0x2442e643bb844a)) (q (w 0x163a2c3c61b0b82 0xe42c385d50776 0x2cca1ddc4790f3e 0x247a2c3c58b18d2) (w 0x1d0404885cd84e2 0x1dfc2b885a88bab 0x186c5fb83bb0f3a 0xedc21287a30a3a)))) (q (q (q (w 0xeec2e085be8777 0x175c18487948a3b 0x2d144d185850fd6 0x9c43cc83c70a76) (w 0x1e7c2808225190e 0x229c1f043098f42 0x15041f383af0efe 0x9ac5c6858f00c2)) (q (w 0x11e43cf81ed0886 0x16a411285008b53 0x1d041068ba90612 0xedc21284790072) (w 0xc2628e87a10776 0x2efa1dbc5d50f41 0xc8c15586bf18ca 0x10945fb83b71636))) (q (q (w 0x16cc3d081c70f46 0x11e43cf890f03e2 0xe418484e9044a 0xaac2a685aa8557) (w 0x13a448781f1044a 0x11e43cf80390612 0x15342d98b2c8073 0x7c6274890f038e)) (q (w 0x265a155c2e91741 0x2de426342e985ca 0xe663380390e4e 0x2d14470854d1251) (w 0x83401c430985c2 0xb0e17182c28073 0x20a1dbc63f0b0d 0x9ac5f08a3b028e)))))) (q (q (q (q (q (w 0xcd41988b068777 0x1cfc64b874c884b 0x325c37344798e86 0x1cea263c6db0dbe) (w 0x1d42280c34505fe 0x144228ec74b0b66 0x14cc3a8458789d2 0x1d0c01c86990b66)) (q (w 0x17561c18c328b53 0x16a601c85a90e96 0x16e448884790071 0x32f413789030a1e) (w 0x6140c38127009a 0x29322fbc80910ba 0x202442e85f71452 0x2a0c4018a7c8bef))) (q (q (w 0x140439f820d033e 0x2d9c13880eb0d32 0x17de35c85f70042 0x61a309c49b155d) (w 0x14041f945f78bee 0x16cc60b88f68c43 0x1374270874b1106 0x18840f98a870aea)) (q (w 0x1d0c39d86b90e7e 0x1fc42e8147197a 0x27da310c5f70102 0x137426f897d06fe) (w 0x103423c88b7091e 0x834310437f8e86 0x4bc2f5837e88f3 0xdfc589875286ff)))) (q (q (q (w 0xdfe3a1820d0ea2 0xdfc39d8a8b14f9 0x1f435c873f041a 0x3e401c8ac10a02) (w 0x1fc42e84790306 0xf8a1bfc5f70102 0x10fc22384e107ce 0x16cc3a585750706)) (q (w 0x33c07c803906fe 0x2174030873f0306 0x11e42fb808100fe 0x11e6432875086ff) (w 0x1d3a2fbc74912c2 0xcac2fb872b158a 0x12a42478749034a 0x31d433b84ab0ea6))) (q (q (w 0x21bc0c18bb30d32 0xf340b145f786fe 0x17dc310caad09be 0x60c040885d015e) (w 0xdfc0c2886f18ea 0xe0c28e45f78e76 0x147620684410a66 0x1a6406780fd0072)) (q (w 0x2045878743030e 0xdfc39f85f714fe 0x3e42d487428bef 0x20442e80cf1766) (w 0x504554886f0306 0xdfe39f837f0bee 0x147639f851d0d31 0x1ae22d4ca7f0305))))) (q (q (q (q (w 0x17de2068a7f135e 0x21bc313cbb30305 0xdfc3a28b0f0bee 0x2042fb462b8e86) (w 0x147406781870306 0xdfc3a287430c56 0x33c28e874286ff 0x1cec51481830a3b)) (q (w 0x14740c345f786fe 0x1bca28ec5f70102 0xdfc39d851d161e 0x60c07c883a86ff) (w 0x169c39d451d830a 0x834126851d1452 0xe42dc874b0aea 0x2b2a28ec73f06fe))) (q (q (w 0xe428e85f78102 0x26c5e1437f86fe 0x295c58d409b805a 0x1f6c273859b0b42) (w 0x243c0278a270a82 0x26a418d8659052a 0x78c06d81e50faa 0x313c4c683f2809f)) (q (w 0x89428ec553041a 0x78c06d87ed009e 0xcdc651404f83ca 0x13e0ed804f0666) (w 0x196427388cf0179 0xc8454582230fb6 0x29443ed40bd8faa 0x313c05e83150aca)))) (q (q (q (w 0x1f8460a8d1b1a7e 0xaec10685b71262 0x1f246078ca3056a 0x1f5402781e303b6) (w 0x18465340bd83ca 0xcd4365818f127a 0x78c3f686e9189e 0x154c3fd462b817a)) (q (w 0x2d243d746338fc6 0x6243cf80610f1a 0x1f6c3198c4f0b7a 0x8ec315890f0a76) (w 0x7943ea80bd048e 0x78c06d40bd809e 0x51432c462b817a 0xb5c18d46338286))) (q (q (w 0xc6a31fc0bd0432 0x154c6384641809a 0x2c7c2db8225083e 0x303c32086590f5e) (w 0x76c0f287c90c7e 0x78c31580bd009e 0x78c31587ed189e 0x309443d851c809f)) (q (w 0x2f602785bb121e 0x99c5a3823f1945 0x16dc18141db856a 0x348c3ea4303856a) (w 0xbd43f085bb08b2 0x1ab42de879f0606 0x20462743038ab6 0xa94188865904de))))))) (q (q (q (q (q (q (w 0x2f4027830305b6 0x1f5460987da8607 0x196404088931006 0x184405e8295054a) (w 0x16f43cf87af081a 0x2cbc16d441f809e 0xc0c027841f0a3b 0xc5c5ab8658883f)) (q (w 0x1f8a315c0bd054a 0x20414f88c306ae 0xc743f087ed08b2 0xb742ad85b70d5a) (w 0x107c112862b05b6 0x1f2462785bd0f3e 0x26da181c303009e 0x21dc13383111286))) (q (q (w 0x27fc4db4357852a 0x1e343f38c4a883f 0x18404083af0dd2 0x107c40182250a82) (w 0xd821d7c90f0faa 0x204374862b8332 0xebc191831104de 0xd5c13882850d16)) (q (w 0x107a1abc295038a 0x99c11f82430a76 0x1e7c1ab8ca30432 0x16ec48785b70b7a) (w 0xa8414a8303009e 0x83405e82a50cb2 0xb6c0ed851c817b 0x292a027c04f017a)))) (q (q (q (w 0x1f6c18180bd841a 0x16ec02782250aa6 0x19643f68380809f 0x76e02780f701f6) (w 0x9bc5ad80470cb1 0x63c0ba4303809e 0x18cc36586e9189e 0xc84093830303c6)) (q (w 0x13c61680cf03b6 0x1ba40cc882883b7 0x9c403f868b041a 0x9bc133836f00ee) (w 0x13c19181db05aa 0x9bc023836e83b7 0xc6c18f830385aa 0xfca0edc04f03b6))) (q (q (w 0x83411285bb0aa6 0x76c1118af1189e 0x8943ed85e1009e 0xb943b4404f83b6) (w 0xd5e0c786cc83b7 0xdbe54982290c85 0xe060e285590fe1 0x241a1c7c38f0a21)) (q (w 0x14c43bb43af850e 0x134220fc36906da 0x271442744d188a2 0xd561aa82068a3b) (w 0x14c618581ff104d 0x32ea2f0c5e31615 0x181411946339576 0x52119c60d0c22))))) (q (q (q (q (w 0x7d4401406380c6 0x33120fac22504d6 0x18141b0463f8672 0x1cc0a546418c22) (w 0x191e2db89d28c87 0xf1618589770789 0x1782326c4470bad 0x153414382830b56)) (q (w 0x32d4224822511c6 0x1b7c31f86c08cff 0x31d2350c1990342 0x1e92369cbb910ea) (w 0x1b4c30786f18ba2 0x1ea447186a10d02 0x32d422482250bc6 0x181424783f68da7))) (q (q (w 0x1bce0238b4287ef 0x17fc1498ab703ea 0x1ea41fb86fd932a 0xc6c4ee88e30da6) (w 0x19fc3d782251352 0x178c65a84491836 0x1bf460d43f7811a 0x8944d4831b13ba)) (q (w 0x268c6158ab68dfb 0x1c4e11289a90636 0x7f44e983030241 0x155414981c7168e) (w 0x267445587130bfa 0x1bf425584a70946 0x1ea404683f70f4a 0x89418d89dd11c6)))) (q (q (q (w 0x178c2248c1b0cfe 0xb4092408d996a 0x2e4a181c84f133a 0xb431f811b0976) (w 0x32d447186111336 0xfde2f187a5024e 0xfdc1be84290249 0x27745a282b10606)) (q (w 0xacc53a87a90da6 0x1a0414282810bc2 0x238c2f18c1b011a 0x32d422482250636) (w 0x33c0ba8b928977 0x12ec012811f10ea 0xc0c1fb837d0852 0xacc5a282b114ea))) (q (q (w 0x1a0414282810bc2 0x277418d8127011a 0x8943d486111836 0x238c22485e30da6) (w 0x243c5c2408d996a 0x8941428077120e 0x2a543d7430383ea 0x181413381f91642)) (q (w 0xc8c36982250c22 0xcdc2f083030d02 0x1124471808d0666 0xc8c47f85e3196a) (w 0x1b4c3088605011a 0xccc19b85e0811b 0x1eba1fbc8e3196a 0xc0c590868104fe)))))) (q (q (q (q (q (w 0x306c13383f703f2 0x8942f188e304e2 0x1ec20fcccb50892 0xd8c19182ef0c8e) (w 0xc0c34081a506c2 0x178c3088605038e 0x32ec65a8449044a 0x1d0a0fcc1f9011a)) (q (w 0x2e145d1890f0b76 0x20442a8b9319d2 0x18413080470e06 0x178c60d808d1976) (w 0x7e41fb89a913ba 0xc0e65a8449044a 0x303c0f2890f16a9 0x12ec16187428977))) (q (q (w 0xa54181880303a6 0x18440fc83f70636 0x8942f187a911c6 0x23465d8cb50892) (w 0x7e605c8ad8811b 0x2e40c1808d0115 0x2e60028009016e 0xab616782ad054e)) (q (w 0x1bca167c8050f5d 0x27043d743038f52 0x181449889210977 0xc7c19183390c3a) (w 0x178c22488e30606 0x32d4308808d0026 0x153456187ae8607 0x82418885b7165a)))) (q (q (q (w 0xc0c2aac2a100c2 0x178c308808d0026 0xc0e65a88e30892 0x1a0419186a115d5) (w 0x1c0c43a8075063e 0x178c4718cb50c0a 0x1786308808d0026 0xc0c2f080031685)) (q (w 0x238c65a82a50aaa 0x4c2f187a90892 0x1eba181c611011a 0x1a842aac11b0c66) (w 0x23a40be854d002e 0xc7c15885ab10ea 0x238c65a85ad054e 0x184404680130892))) (q (q (w 0x178c1818743055a 0x24045417d993a 0x17860be808d000a 0x183c08d8ba31975) (w 0x1c0c3d2801b002e 0xacc02381f90956 0x16b4153831f0562 0x32d40be8b930bc2)) (q (w 0x1d0c156806111c6 0x32ea0bec5e30606 0x2562156c1950236 0x178608d811f0752) (w 0x15340f884070a61 0x10d456e87ae8c67 0x82418880b9156e 0x32d4306830302fa))))) (q (q (q (q (w 0x4c2f1844911c6 0x2e60308611011a 0x32ec0bec6f10d01 0x238c0ca81990c1e) (w 0xc0e5c985e30f52 0x18fe30686111501 0x181413c83030029 0x1c043b887a70c1a)) (q (w 0x184404680130bc6 0x2f5a00acb9300c2 0x9c465043038096 0x14e4104890f178a) (w 0xfdc29883030a7e 0x184404680130c1a 0x238c224854d00c2 0x21e10280868a63))) (q (q (w 0x21c18582710c7d 0x14c43008435085e 0x23400987a9196a 0x153405c80610c22) (w 0x11242f180150f5e 0x50c0b0401591c6 0x2a2423b8ad2810f 0x46c09187b107ee)) (q (w 0x238c16e82e5004e 0x2b944398703002e 0x112405c8a930bc6 0x10be65a80150282) (w 0xb7421782db0e85 0x9dc584801d06c6 0x21cc38180790d02 0x4c2248a9315ca)))) (q (q (q (w 0x18140308611011a 0x32d400a860d0172 0x129c2ff401d8bc6 0x48c1fb8a89133a) (w 0x178c3d480270236 0x9e4718cb50282 0x10be23a847b14a9 0x2c2400e81ef004d)) (q (w 0x9dc00b860d0c0a 0x21cc38180790d02 0x2e4549806115ca 0x178c00a8cb50892) (w 0x76308808d0026 0x60c0d081410d81 0x1c0c03c8681003a 0x2a4c2f18ae510e6))) (q (q (w 0x32d422480150172 0x67c55e86c0803b 0x7be19c8a18804f 0xc7418d88f511d1) (w 0x11de030860d0c22 0x11dc19185310975 0x5400e8cbb004e 0x238c65a86050172)) (q (w 0x184404680130bc6 0x1ebc6088920802b 0xd8200ec27104f2 0xc8c3028cbb004e) (w 0x32d418a801d803a 0x1844046801307ee 0x2b9c47184490bc6 0x62205cc5e3002a)))))))) (q (q (q (q (q (q (q (w 0x181454c447795ca 0x14842df44bb8c22 0x2bc41388ca11642 0x1ebc0c486411592) (w 0x11dc65d80270976 0x112454980b90642 0x184404680130bc6 0x32d41fb8323002a)) (q (w 0xc4400e40b991c6 0x4c1fb8cb50172 0x11242f18611011a 0x3b41b7401d91c6) (w 0x7423b8b350312 0x178c22480b90626 0x275200eccb5002a 0xbc458540b98452))) (q (q (w 0x178c573447785e6 0x112400e80b9002a 0x2f5c51144bb996a 0x34bc3d7854d0a72) (w 0x1b043d8819f05de 0x238c60781ef0b6e 0x32ec308808d0026 0x2e42dd890f0976)) (q (w 0x32d42248221003a 0x21d2290c5e30f52 0x33ec18e82db03c2 0x542f18af10a42) (w 0x32d4224801d0172 0x3ec00a818683c3 0x178c0f089a90e06 0x32d4224801d0172)))) (q (q (q (w 0x18044c7853883c3 0x1eba290c0b90a9a 0x23400985319576 0x1d0c25d8cbb0c22) (w 0x209a320c5e303c2 0x7bc4cd850916ea 0x10d42908ab7121e 0x238c320854d0c02)) (q (w 0x742f181e10f52 0x273a0f7ccb50892 0x1484550890f0a12 0x238c0f785310a9a) (w 0x184404680130f52 0x7843a184bb1976 0x178c65a8449003a 0x238c0138cb483c3))) (q (q (w 0x9e25d8cbb0bc6 0x51c0f7cb2b0311 0x32d400a802703c2 0x2f5c0f54015803a) (w 0x7c44fd8b951616 0x148417085d3121e 0x9c16780b90a9a 0x23400985e311c6)) (q (w 0x32d4224801d0c22 0xa4200ac01505ba 0x274c55b801d886a 0xa9a013c31b1352) (w 0x155200ecab7003a 0x178c22488e3086a 0xab4308808d0026 0x52a0f0c0151726))))) (q (q (q (q (w 0x24cc2da85c515ee 0x1ebc55d8cbb0242 0x1d0c308808d0026 0x545c982ad0bc6) (w 0x5c40fe81e10c66 0x7459582a30166 0x9c2f187430f52 0x32d44718449011a)) (q (w 0x486321863e803b 0x187430784ab0f49 0x1844090801282e3 0x7413880151726) (w 0x214200eccb5011a 0x7462c88cd0612 0x23401382210bc6 0x762248cb511c6))) (q (q (w 0xc8c19c861d06c1 0x32d43028271003a 0x178c00a861111c6 0x165c3f7814a803b) (w 0x16d43c985c50592 0x4c0ec80151726 0x178c3a18611011a 0x18440468908804f)) (q (w 0x4862f1874305ca 0x1ea40cc860f02f9 0x78630284b882fb 0x153418583fd11b9) (w 0xb940f08681059e 0x4840688cbb02fa 0x13fc48780270f62 0x234009844911c6)))) (q (q (q (w 0x1d0c00a8b930c22 0x1ec2013c01d0bc6 0x4c40282e50b66 0x543078611011a) (w 0x9c2f187ab0bc6 0x1a02090c5e30e86 0x183430285d100c6 0x1dc43d387a911c6)) (q (w 0x9e400a8b930e02 0x1e94308808d0026 0x2e8a0bec5e30242 0x2e4c0be8cbb0c86) (w 0x2340098743002a 0x1a020bec5e30c22 0x6640b88cbb061e 0x2e4c3d488e3032a))) (q (q (w 0x178c09087a5002a 0xfdc5ba412182fa 0x153418589771942 0x9c3d581210f5e) (w 0x178c3d4844911c6 0x9e2db801d803a 0x72090c9310039 0x43c505417d8b76)) (q (w 0xfdc1888c1e83c3 0x18020f5ccb5003a 0x4407881eb131e 0x11dc3d886050f4a) (w 0x178c00e802715ae 0x2484114854d0a72 0x112465a88e30242 0x238c09081e102fa)))))) (q (q (q (q (q (w 0x18a013c0270892 0x18142e886810332 0x1dc43d387a90c1a 0x238c00a8b930e02) (w 0x178c01387af04f2 0x18e308808d0026 0x183c0a582790465 0x1dc43d380630f4a)) (q (w 0x1ebc00a8b930e02 0x23400985e3004e 0x18440bc40278c22 0x2e4c0138cbb032a) (w 0x190c0094063802a 0x545c98611011a 0x762de801c811b 0x743c980d300c5))) (q (q (w 0x178c0138cbb011a 0x75200ac0151726 0xa0c387401d8c8a 0xa842788267004f) (w 0x23600a83f280c7 0x1b82069cc4f10a5 0x48665b86a5032a 0x10720a5c5d90d61)) (q (w 0x2320beca9b1326 0xf0c5ef41d5841a 0x2d2c5db878083c3 0x7c61dc853e83d7) (w 0x2ec2119c63d0dc1 0xa464b68819028a 0x19ba038c0710f6d 0x89429d42ad865e)))) (q (q (q (w 0xc2647d875c859f 0x1bb2185c40d19a9 0x1e1c1be43618c3e 0xd540bd43b98802) (w 0xb0417f43c382da 0x1076067818287ef 0x81a23bc3490e49 0x12ee23b834706fe)) (q (w 0x13c60a482230941 0x1d5a284c187040d 0x81c25d83451a66 0x81c28480810df6) (w 0x11dc103887b08ee 0x1bea284c3450eae 0x142407d80f709e2 0x81c23b84bb0eae))) (q (q (w 0x5b46274477868a 0x31c43c0447788ee 0x38e07186da8977 0x2e82278c1cb169d) (w 0x3c41cc450988a2 0xe660a483f481e3 0x2cf21dcc3fb0771 0x86c5e943f58dde)) (q (w 0x14862bc8bfc8437 0x42298c56b1875 0x2f6c00e40118c4a 0x155622f895c803b) (w 0x11da2cbcba7189d 0x15dc48645d3938e 0xdc61b8886c8bc7 0x1fea10ac1af0429))))) (q (q (q (q (w 0xe941de434b8696 0x10be23e842e877b 0x11da069ca4101a5 0xdcc0174605940e) (w 0x12fe10384be805f 0xe4230fc0ef17d1 0x241b74391850e 0x2b631680ac86df)) (q (w 0x12da245c6070915 0x170400844b78ae2 0x17062ec88f88023 0x178a303c6230ff9) (w 0xde41b845e386a6 0xbe201802e86e3 0x18963ee85db0fc9 0x51c43a85e70cd5))) (q (q (w 0x18f651081848c67 0x18fe19b83331819 0x1b9a320c2e50da9 0x9c4547440b8816) (w 0x1bac20685c08c87 0x29bc31845c18dbe 0x300c3ae46478dce 0xace159870e8cdf)) (q (w 0x101c2c681730b11 0x5920b9c3c70a9e 0x4dc3ab43c7995a 0x17ea33fc6db0f02) (w 0x11c0a746a1946e 0x140048082829f 0xd861b086e08da7 0x2a636f82330151)))) (q (q (q (w 0x25b221cc6290871 0x1904375416782ce 0x76e0ed873a8c53 0x27320b9c1731415) (w 0x1b8436d823306c2 0xd8607489488467 0x1e42377c7f512e9 0xcbc3b546f1892a)) (q (w 0x1e02379c8990d76 0xa1c01346f18de2 0x1e3c2ba87d6804f 0x155423384da8dfb) (w 0x117e22f85028aab 0x1d82380ca970ea5 0x1a0a2f5c7a90bd6 0x1c4e63086c30342))) (q (q (w 0x3ac392c017030d 0x1d06012811c8e5f 0x32e40d38c530cdd 0x1a4c17786ea8f2b) (w 0xa041428b268f33 0x1e8e19c86388f3f 0x59418e84330195 0x32c0a189868197)) (q (w 0x48431c84ab146a 0x46a065c79f0f46 0x2dc0598311168e 0x1f4637185d08867) (w 0x12fe19c8c1b097d 0x1f443cf820d12da 0x2b5437340cb8196 0x99a3e8c6e9040e))))))) (q (q (q (q (w 0x80c4a787d11016 0xc140e2824d03ee 0x10cc54547d58dda 0x249403d898702de) (w 0x1f42219c79f0056 0x113c5b986e50a2e 0x49406786dd088e 0x1b8c3ea894906c2)) (q (w 0x2fc0a1802b0dda 0x1baa28bc6db12da 0x11fc37286e90c0e 0x2bd41e681df076e) (w 0x494052809f04da 0x81c4c380bf0a2e 0x10cc4b6802b0dc6 0x5406586e10faa))) (q (q (w 0x145c32843b78f3e 0x1de60d807b00ee 0x2fc0fb8bcd02c9 0x1b8c4c3826d0286) (w 0x1dc3cf802b014a 0x1e7c065896d076e 0xede218812480ef 0x1bac23e82fb16ee)) (q (w 0x1b8c187848f10ca 0x1acc197802b0dda 0x1dc37686e31922 0x225c1f940778196) (w 0xf3610680cb840e 0x74c17189471515 0x1ec13386d513a2 0x934492880b19f2)))) (q (q (w 0xfca219c305040e 0x10cc0654517840e 0xcc463e879f1706 0x1a4c3d1820d0c72) (w 0xa64200817c8197 0xa6622483cc82fb 0x2244106820717fd 0x1b540e982c2879b)) (q (w 0x194414a82a110aa 0x19d43cf81430636 0xa644058c1b13ba 0x1a4c1828207049a) (w 0x65c6390196 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1035928528602734689),(9,11677450286),(10,123),(14,132505983983792),(19,8892357563211104788655),(23,72845750544066088493457553),(28,14362787926),(34,792727552393306248),(39,1080966727188471920),(40,76473450479738993033724076),(47,62871669594184056575180936),(49,596756014607177867081553363110),(52,123155504037921),(54,3394610785512998576159),(56,125909115060257),(59,3793256307193745425466903392165918),(67,6936818031166705787020),(68,409860003831472142),(70,8590835774),(72,14362001441),(73,644048833722179610),(77,5132014187207831127102937038463113),(78,66498631664601462463430801),(84,9298212978618324467738),(85,1139543210836074669),(86,36876406899304394714972192),(92,1058449279075737739),(94,7382851646),(101,56523739139062025999884318),(102,995394484165582994),(105,1080950781651574826),(109,6936818045462168944774),(113,86871619780641),(120,824242854582894622),(130,7932924206644854997131),(135,1139547061341659341),(144,123155906756641),(148,86871888060443),(149,4612235521360111566877),(150,65289816507438526236926088),(153,5132063720829625326874743373750480),(165,138548666654744),(167,837756402512576655),(173,66800826086393288456257672),(174,8154303151577884762267),(179,67707963312575267686416417),(183,6899793937529641377825),(184,1139532212363542561),(185,9335137998015148343476),(186,279240771163602966),(187,279240771163602958),(188,279240771163570190),(189,279240221072211982),(190,1121521666641600657),(191,716157013416091783),(197,9297870667660967288857),(200,126456320352314),(213,5132046385739734056614862401945740),(217,6899798441129268748321),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,67128488540723426890301970797761462306),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,194620672491619),(234,901182),(237,1116994974383554617),(238,792729753027223687),(240,129206643695786),(244,819750800968704134),(245,126449743486998),(246,8486322025807343861928),(247,6936818032266620067982),(248,1062978718434410635),(249,119309226336310),(250,1058448728514699406),(252,806231205188165775),(258,1085492868750647441),(259,10603716638),(262,129),(263,544965794837422121),(265,139103322177693),(266,262473513392659557448776220682),(267,1103501218134016168),(269,1085463729074856075),(270,1058442681200779430),(277,96217938968721),(278,1053937981860438154),(279,549472143847866410),(281,9298167906337227538462),(282,7674638264415126954119),(283,132506990485680),(288,5387097863744825597977),(290,936852637952909448),(292,9298240007368015487118),(300,67077793103919),(302,563016479713722393),(306,623978908149531051570102501518),(313,132506252443793),(314,7969682571958972121223),(317,117570471175457090184601610),(318,1121528813669064924),(328,67707963308071667656384545),(331,14362820694),(332,15704768542),(334,32439284244506),(335,68915671633582329186009230),(339,100067639189650),(341,4464634536726706446361),(342,702640715096104976),(343,1135011021960085660),(345,9335079442970366541992),(350,136355885252797),(359,1062978719843836079),(361,7932942212247070113825),(364,1058448729051619487),(367,85772108693537),(368,139104060121269),(371,1010196553258824402043478114354),(372,544969643799273504),(379,8188182590),(380,9187577554574280925337),(383,12550848575),(384,32989308706842),(385,14027415695),(387,1139543212178546904),(388,8634085135077652299868),(389,481941791085092914),(390,626470506366937860168507170961),(391,1026944424863801489),(396,15435948122),(402,1085494517279613073),(403,9150427321111833264248),(406,563016479982182429),(421,8389509151),(422,9335174030106943537182),(423,65289816381322892860866696),(424,50033685356614),(426,10603716663),(427,1116978477548183583),(428,15705358447),(429,13691871375),(431,34088887451680),(432,7932928700348475007112),(439,8670811987840037240971),(440,1117025214175879373),(442,837755302798901281),(445,67706708789828976325885984),(447,100067303481398),(448,9335169526511208628397),(451,53332488618016),(452,1139536064882999453),(455,8560329705973458714759),(456,8892371099301103132841),(458,819754099772031030),(460,842260551895662620),(462,138553498763357),(469,139102986313901),(471,1085494515534741673),(472,16617195862012337906097615703833329682),(475,8154433775209471484040),(476,1013426478417846350),(477,56523776109121263360934022),(478,63173790476715710720688274),(479,544997684500291654),(481,247715023680618510),(482,9335137998015148032176),(483,76170444040882567483965588),(486,131957100101662),(490,1085463728873414798),(493,2474679303029815929396326717145110),(495,495439944778072134),(496,495439944778072078),(497,495439944778039310),(498,495439394686681102),(500,4722803382066581446688),(501,544988886527975456),(502,86871888371745),(503,8744526873552199966818),(505,70376932360254),(506,9334903783343110029358),(507,12549873719),(511,12215238702),(515,129758144512209),(517,128653464657950),(521,139104932995150),(525,71031291808897980798419078),(526,10671570967),(527,1053909390396850243),(529,131957099716687),(530,68915745429563624255717533),(533,1139547610225057937),(534,4868323061665927315697924033347724),(535,9335110972568892022937),(538,1139544862318485692),(540,9298240005718076555326),(541,48384350765126),(542,48384350765078),(543,48384350666774),(544,47834259308566),(545,8597218666330316988586),(548,1917051),(551,564566249851293671611146838159),(554,122408203798455938494070850),(559,1085491219214344345),(561,1139536065151565969),(566,481935743771140175),(569,1085470876840091821),(571,639039),(572,9150404784417770274870),(575,1121521666105114777),(576,1117015867454570701),(579,549489738181656650),(580,549489738181656602),(581,302090920856209824533436432410),(582,549489187821797402),(590,126456051916854),(591,1049465718582927530),(592,842273747041992855),(600,85767141728287),(602,86871888756769),(603,38690238395621754188316703),(604,576491541783379985),(605,70376126791742),(606,74960116142588953004081182),(607,626454183654511533765382111262),(608,481939042305957930),(609,463918595744325646),(610,391843406298734606),(611,8633787862313242705946),(613,9187564041576979865757),(614,121510196142230),(615,544988887400505424),(616,4722911471757045719072),(617,576514084523606048),(618,17594266599438),(619,129207784169611),(620,8670992134574984798343),(628,1917155),(629,1859799),(630,68723436617776),(632,1139513522277163178),(633,76473450479738993235148974),(640,12214329398),(641,1085492869622636697),(642,279240221072171022),(644,544999333096513592),(650,123155906150433),(651,711639118056898590),(652,1117024664621359272),(654,9335137998015148335325),(656,355825057190502431),(657,1053965465220816927),(658,9150296698026713382942),(659,1117024664621293736),(662,7969817698090674757768),(664,508950193299922958),(665,544985588529569814),(666,123708548259985),(674,4612235521361185693788),(676,8892253978219175354504),(677,8117274542246364078220),(681,131957100691567),(682,614091105974079552172769075408),(683,70125667467947568205463687),(685,12416393279),(686,100615985438855),(687,563016480384843805),(688,68727060938814),(689,1135037413930401964),(690,9298240006267967209642),(702,37783396483990786719580248),(703,91813180801079),(704,123154966626337),(705,441402797100326967),(707,1053969871657287846),(713,98416962257043),(715,842264949942173759),(722,79171347496993),(723,8590835771),(724,6715331001492758904886),(725,1139540460647653546),(726,103916064104594),(727,1117027413601517748),(728,136355885252788),(736,9150296698026377756702),(738,963870381855465495),(739,7969961829224621981831),(742,97314899681312),(743,16913350779),(744,1139536065151049873),(745,463919145969770518),(746,463920795237343254),(752,68916926097749931902288020),(753,463901001343385614),(756,1117021362931589240),(757,15369453691),(763,118209245339783),(764,1135043453593067613),(770,481935193411149850),(771,549505682576826430),(772,1053965467771551777),(775,86867928891425),(777,4612167953620597448730),(779,1053965468711075873),(780,85772108251169),(782,86871888314401),(783,65289927305007554123473030),(784,68010194627865137105731722),(786,1135043461243691128),(787,716157013416034358),(788,1116992773749678110),(789,4722645739035112497169),(791,14351864145614343323654),(792,563012083009683516),(793,70729060245896936257798267),(794,14942159955973048975366),(795,15089733908562725388294),(796,86871888822305),(798,8633859947400709529754),(799,1139535512979595432),(800,819742001720664094),(801,96218407903247),(802,125359158403281),(803,70727990181595178793680925),(804,118208171483271),(805,684613669787197518),(806,1121530463204606041),(807,138548934721597),(808,711649014735487006),(809,1080947483117223969),(810,842273197286178962),(811,1035908187906162790),(812,1080944184179867760),(814,6715177846115918069792),(815,1139543212648243401),(816,8412526041763293757582),(817,846779546028187787),(818,83019235524695),(819,702641815480746012),(820,1116972981198831736),(821,1053922586415644778),(823,1008908581313396769),(825,391843406298734618),(826,1058449279075721355),(831,102265185222683),(842,684627416971264024),(848,139104597278893),(858,123709823836313),(872,9298240006262598221958),(873,86871284777103),(887,68916704736806203980669064),(888,138544975421518),(889,138550948626493),(891,837749804301860922),(892,9335151509361906786461),(893,80273610948686),(894,136354877866095),(895,963869287847886934),(896,1135009372893569078),(897,80273610948698),(899,1008886590141939808),(900,1035914782559707169),(901,125903880405126),(902,1053965468308422689),(903,1026919683100868776),(905,123155772473377),(906,576519582283063358),(908,4612167953620799184925),(910,1135006073687965820),(912,12483674175),(914,87421241860231),(917,8892357587952935305373),(918,576529479162880059),(919,87421443186823),(928,7969682573058819367047),(931,70727990181595180941410334),(940,9150593984536695742522),(964,4722803382616336891921),(965,16108044399),(970,1008908581313929249),(972,1116979579207491614),(975,6641625099887354978334),(993,1035926881885814886),(997,8264798946442770391065),(1001,8892393607397661696032),(1004,9335151512112028033195),(1011,16108011631),(1012,60480119693379),(1015,3800470679781707800623),(1017,1058442130840871051),(1018,1026940026482163865),(1019,1085492869623152852),(1020,12215238719),(1021,8389509182),(1023,9298001285247925452954),(1024,1026940026280878283),(1025,1058448728514674830),(1027,1080949679992578107),(1029,8670739917045080899614),(1030,1062978719844114637),(1031,15704998011),(1032,12483739711),(1033,1080980472493310064),(1034,391845606932799513),(1035,481917598943272974),(1036,123155906691105),(1037,544983387627511833),(1038,7896026202252887867535),(1039,8375664084311025746090),(1040,15704383578),(1041,1062978716488294539),(1042,4612235524108488204338),(1043,1139543212648366288),(1045,123709018415257),(1046,118208171548814),(1047,118208171557017),(1048,1139513522210095258),(1049,963850593868234838),(1050,14361845782),(1051,8302003194510626160776),(1052,76168193357941247314985006),(1054,123155906248737),(1055,132506252411081),(1056,16912957563),(1058,972861642219094079),(1060,707150362641645626),(1061,1134987379708313724),(1062,6862904954082770862138),(1063,1139536065151606984),(1066,8670811983992216232071),(1067,16980418780),(1068,1139547061006074068),(1069,7896026205551691227270),(1070,819735405792378934),(1071,792729753295634571),(1073,1117015865104793657),(1074,68727597662268),(1075,14315123807345938333762),(1076,16980418748),(1077,131951999442974),(1079,96217939001483),(1080,87421510426771),(1081,102815008759955),(1082,842260551895662682),(1083,1058448728581857446),(1084,788217356300238987),(1085,842269348257251467),(1086,138553566240924),(1087,1062978718233223343),(1088,563017031751532573),(1090,9150548933144977547322),(1091,783709904019308590),(1092,549489738181697562),(1094,83568655515672),(1096,1080992564033478686),(1097,1040432130981970062),(1098,126454441304094),(1099,128653464559646),(1101,53332488683552),(1102,1135002774078464046),(1103,1135035759427665981),(1104,70727473524130233870139408),(1105,783706608773414975),(1106,68010047157495888950247560),(1108,968361341193633816),(1110,842269899086766219),(1111,1139547061341356205),(1112,1121528813870096557),(1113,8486340030308973068315),(1114,132505715417264),(1116,74959009283906837427200087),(1117,1053965469784858720),(1118,8855491084563197567006),(1119,129206173802669),(1120,1135039063399211180),(1122,562984042040131613),(1124,136351858475181),(1125,70376932360251),(1129,70728027219216661935603818),(1131,87421711728787),(1132,65289669010057027776749704),(1133,3800385093794521276433),(1134,129758144512204),(1135,86871082909729),(1136,102816753819802),(1141,1135043456143368222),(1142,9335151511563211866284),(1143,8053899350),(1144,1117015867252736089),(1145,1117021357562339383),(1147,4722929496600848326685),(1150,8633913992245169840270),(1152,15435948079),(1154,136349642858551),(1155,1040428282691272873),(1157,76171182131347189529133243),(1159,1884387),(1160,129207784136843),(1161,716158662683549838),(1162,8744333220418295660604),(1163,1008924522420543584),(1164,8892393616199057277072),(1165,129207784038539),(1166,463901001410535438),(1167,66524144861216),(1168,1139543212648317098),(1171,32439351566374),(1174,549493036112371767),(1176,1859767),(1177,136355885293748),(1178,544965794837291033),(1179,32439351566358),(1180,5866704160675343032358),(1181,139104060407989),(1184,6457076578413041164321),(1186,6862837357200896417807),(1188,6789108968389319221384),(1189,118210050646163),(1190,1085492869623152855),(1192,138555109056590),(1193,96218408665137),(1194,810742502202212376),(1195,131951059410991),(1197,1080963428250878096),(1199,1026944424662982860),(1201,563017031751581778),(1202,1026944424528707788),(1203,131953610055734),(1204,522467590392995895),(1205,563010433071145022),(1206,123155906789409),(1207,128657893744736),(1208,1085492869623087313),(1209,87421510361227),(1210,7969961800084342595720),(1212,15101264077),(1213,1117016417008984216),(1214,15101296841),(1215,139104060383445),(1216,549502932791025751),(1217,1026919682631073959),(1218,68727597809726),(1219,463043982848657011876903919646),(1220,819738704729284624),(1221,576493191654801437),(1223,14832722058),(1224,4612235507613666000927),(1225,123708816728209),(1227,544969643799281696),(1229,123160135016604),(1230,1026944424662892697),(1231,4612167953620597465117),(1235,79170877267997),(1236,103366643761299),(1237,900821639964467334),(1238,433326771706860244160326934561),(1240,842269349196734606),(1241,131955691233424),(1242,716158662482206859),(1244,9335079445721964552407),(1246,1134992876326101023),(1247,1049399193229869126),(1249,8486322008206566809616),(1252,1040428282691068039),(1253,9298244509318174343337),(1256,6899875013319594303622),(1257,846779546498138282),(1259,544997684231815238),(1261,1053941280395296874),(1262,1058449279075868826),(1263,576529479162880062),(1264,8633918497494601515146),(1265,562999985160208413),(1267,963853889651286094),(1268,4722911482202070376473),(1269,136351656902713),(1270,463920795304517711),(1271,563003283695075360),(1272,968376734893449369),(1273,128653061906456),(1274,544999334170386520),(1276,15101239504),(1277,1121528814205984976),(1278,85222285762590),(1279,76473708756678421285077169),(1280,123709488234649),(1282,95667712679960),(1284,810743601982406719),(1285,1139543212648317132),(1287,1022419930287661190),(1288,7969817691493336531089),(1289,941344690761965702),(1290,132506252288153),(1291,48060594291948071934803992),(1293,16617114724944771795730637837180223498),(1294,1022417731398590602),(1295,66498742214450520209424524),(1297,72846488431799445792161824),(1298,9150670557827942441133),(1300,6899902026121131114550),(1301,1026919682631098536),(1302,842259452384034894),(1303,8892393620597372199057),(1304,68727597654045),(1305,6752292044734167334958),(1308,6494033123002691993736),(1309,792729753094414482),(1310,16617195862012337906097615151594356742),(1311,2028466291749552967052931537059858),(1312,16107036719),(1313,6899911046515867771027),(1315,842269349062525062),(1316,1085481872895901865),(1318,842273197621723275),(1321,1139543212648267957),(1322,76473708734157127096631496),(1323,9335151511563211866289),(1324,4612185971318447603792),(1325,64383048328715367900954771),(1326,56523739193092021818949664),(1327,1026942225639629000),(1328,9335137998015148269772),(1329,98414478770258),(1330,1085463729074946190),(1331,846779546028318867),(1332,247725470450499606),(1333,1035923577713123374),(1334,100615985512595),(1335,711637466842644509),(1336,9298240006267967250602),(1337,100615985504398),(1338,1058467422225785007),(1340,138550679920694),(1341,128655075172406),(1343,6715331001493094449206),(1346,68725987016733),(1349,1058448728716075162),(1350,94018647244934),(1352,8892344072202022518817),(1353,1058448728715944075),(1357,1026944424931295389),(1358,102816485294234),(1359,129207784259722),(1361,8486322025257252274310),(1362,123155771932705),(1363,1085463728604979342),(1364,102815008792718),(1365,1085497266528559277),(1368,138550679928895),(1369,3357586662186302021646),(1370,8744306190573187645482),(1374,139100771573917),(1376,98416425255046),(1379,788210208669253766),(1382,1080987066341130273),(1384,69518621698681120282239015),(1386,68727060914238),(1387,1139547060938694829),(1389,1117015863494377505),(1391,824246153117778006),(1392,963870386017198219),(1393,8670811988390866796691),(1396,87421241958547),(1398,138546586230874),(1399,87421711663243),(1400,824252750724522122),(1401,1008906382692761633),(1404,102815008792726),(1405,837756402579128347),(1406,450653698544249363225538453530),(1407,67707520536664406315245599),(1409,136355146301551),(1410,102266863288378),(1411,8412526042313250930856),(1413,98967590600794),(1414,96217938968711),(1415,96217938993287),(1416,138554169589871),(1418,98967590600782),(1419,544988887132012576),(1420,1139514620849135674),(1421,846779546095444138),(1424,1139543212648366256),(1426,14832787611),(1427,810742502202261534),(1428,6457072074813548388382),(1429,103366643605651),(1430,1139547061005811892),(1432,69519950030899164897984651),(1433,9298244509318241452204),(1434,842260551761551502),(1435,815247750492995727),(1436,8892118868581690892434),(1437,1035927975088218151),(1438,12483674158),(1440,118208171581587),(1442,102816753819818),(1445,1035876298645954582),(1446,1026944424327389329),(1448,7969898747490334834823),(1449,1139539913509134509),(1452,842269349196808334),(1455,8264857502583775559738),(1456,788217355763310608),(1457,396364601467789337),(1458,14429921343),(1459,96768768532615),(1461,12214550591),(1467,1135030815652741276),(1469,5829828728713110102049),(1470,549472143847800858),(1471,100065759191064),(1472,1085496717980590253),(1474,1058470169796796554),(1475,819754099772031039),(1476,8302030238648714092574),(1477,8633913992795529773222),(1479,8892141388778314014750),(1480,7969898747490334834833),(1482,1121528814205984944),(1483,56523849896095909200216214),(1484,96768768688143),(1488,544999333096521784),(1490,9335174030110702182621),(1493,1139543211641249949),(1494,7969822201690302128264),(1495,102265185591326),(1497,716156463526002742),(1498,68723436552224),(1499,50033685356566),(1500,87421443252359),(1501,118208171499662),(1502,1085491220087177392),(1503,563017031415988284),(1504,549489188157341722),(1506,495422350444281870),(1507,481935193277063182),(1508,128658296397871),(1509,576527827814826031),(1511,4624906904185382819165433150668936),(1512,4624936612328326437093035213947016),(1514,100615985537171),(1515,14027415690),(1516,1925349),(1517,16175112368),(1521,576527830096666686),(1522,96217939026059),(1523,100615985512601),(1524,7969961829224554872966),(1525,123152483745867),(1526,9335043388333347782801),(1528,1116991675178483832),(1529,824246153319178382),(1530,1008923970718334998),(1532,711654513434615946),(1533,711653962940539014),(1535,128651451285566),(1536,563016479982190621),(1538,100616991588398),(1539,8412728729038313152669),(1540,100616991866926),(1541,86871888846983),(1542,124806650757288),(1543,8412557571359201657000),(1546,1135039055613829232),(1548,7490224873471770607772),(1549,1058449279075877039),(1552,644075225155715142),(1553,810742502202146832),(1555,52896334436872588398510110),(1556,941312800562167878),(1559,53199193135121246081597470),(1560,963853886832238615),(1562,8264843986837359870045),(1563,1008905284121591904),(1564,83018967040070),(1566,1103507265045233832),(1567,6789217056979600720008),(1568,842274847426166938),(1569,549472143847866394),(1570,9335043392731394293913),(1571,4722875423716425531439),(1572,98414411309094),(1574,8264983604474263158880),(1575,1294399),(1577,123153557487675),(1578,114910240563337),(1579,15704383535),(1580,1080965627274182828),(1582,1085463728873529489),(1584,85771571437601),(1585,544985588529815577),(1591,846779546430816403),(1592,70376126898238),(1593,87421711753363),(1594,96217939001489),(1595,995412625906122888),(1596,1058442681200525451),(1597,87421711687819),(1598,6973711525362110013470),(1600,4612235507615544877082),(1601,68723436617760),(1602,1085497267669303441),(1606,8412728726288996737169),(1607,1026944424595398801),(1608,1026944420635943057),(1610,136351656296505),(1611,4501487489178877419546),(1612,9150404814659709632569),(1613,563016477834666016),(1615,810742502202245148),(1616,9335137998015349260457),(1617,1080962878159519856),(1620,9298244509318241558704),(1621,1135035756072149085),(1623,3948067150369521066031),(1624,1135035759562022942),(1625,1080947480969617441),(1627,86871619936289),(1630,102266796204086),(1631,8486186877131357364311),(1632,9150422813660022513722),(1633,9298275991627162722397),(1636,1135006073687965819),(1638,1139540460714778804),(1640,87421711728779),(1645,123157584068704),(1646,102264246067216),(1647,131953677680751),(1648,67705712670180088998838368),(1649,9150598488137800417432),(1650,74962256266689966742110352),(1651,837755300987248698),(1653,1026944424058912921),(1657,76171182140359338062487722),(1658,8634040080387332194393),(1659,1035913683047768091),(1662,842273747645841542),(1665,1134990677102207000),(1668,126458870489184),(1669,138553901154415),(1670,8486150853280932290575),(1671,557138306461838821665126088838),(1674,1053968769125048378),(1678,1035896640617848925),(1682,74961665921321318558793817),(1689,102816619421843),(1698,131953073193023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c43738a75061d 0x1b7c08f849b133a 0x1bb437180b50162 0x1baa161c6e9130e) (w 0x2cc432811f08fa 0xb0c5378321016e 0x2c9c4c386ed0432 0x263c45f87468167)) (q (w 0x91408c84e314de 0x2dc19041198646 0x47407880e910b6 0x2d3404b84750186) (w 0x321437480b30232 0x22b44c389b1000a 0x91c10c83230dc6 0x1acc59383370dda))) (q (q (w 0x149204bc0cb12da 0x21fc45e40b3891e 0x2e242fa8543190a 0xc3c29a848f131e) (w 0x1bb419188ad0dc6 0x25b404b8333041a 0x245464240978196 0xcbc24d86310dd2)) (q (w 0x306c20586df0dce 0x30c2e886ec8187 0x1acc04b820d0dc6 0x1da04bc0cb12da) (w 0x1ba203bc0cb038e 0x30e376832f0c8e 0x17642cd85b311d5 0xc6c2728295121e)))) (q (q (q (w 0x1bb4061880b0aca 0xa242e88305049a 0x9ba061c6e30502 0x277c36f40f183ce) (w 0x466376820d040e 0x1e7c43580c30666 0x1acc4b680970512 0x29c204bc0770196)) (q (w 0x26a4144865109b2 0x9344058c1b0cea 0x83428b40c3860a 0x31f406188911962) (w 0x2a2161c09700ee 0x49c4e88235080a 0x30bc2f040a98512 0x23840b2805b0546))) (q (q (w 0xa240548161063a 0x32c37180c50586 0x25c63e86630186 0x309c12440a980ee) (w 0x1641258a6708e6 0x2a43cf8b270432 0x1dc63e80c30cc6 0x2fc04340a9812e)) (q (w 0x46c0108854810f 0x202c4d48b450ca2 0x26c1e68305049a 0x31f433186e30512) (w 0x83425f409b818a 0x9451c409b8136 0x2c9c533865100f6 0x2a4331809b0f3e))))) (q (q (q (q (w 0x32c03b809718fa 0x25944af8c8c80ef 0x16cc05940979326 0x26e371884f0dda) (w 0x26a054c5b90071 0x1acc42786ed065e 0xfca04dc6e31536 0x26c5c48207112a)) (q (w 0x15d434f409b841a 0xd645ec851c8167 0x16cc1f980c38fce 0x59611c84f08197) (w 0x8341d580150195 0x32e2db81651022 0x4720b2c383077d 0xc6a103c123056e))) (q (q (w 0x213a0fcc31f03f2 0x1af211ac4ab0d8a 0x2bf439f42498652 0x1a8a125c17501be) (w 0x66433b42b785c6 0xca60cc86808587 0x1b2a1d5c2871941 0x2b5a1dfc6e9031e)) (q (w 0x72c66644338b6e 0x27b439444bf866e 0x12ee23b84ba89b3 0x1ccc39381650e6d) (w 0x16f40ea83490e62 0x1cd41a48c7082cb 0x99c25d81650f5e 0x1e2c10685b705ae)))) (q (q (q (w 0x12fc121823d0636 0x5962dd83370866 0xcdc0b285b7115d 0x146429384e082cb) (w 0x1a342e887be847b 0x67c0d081a30d5e 0x6a434642438f9a 0x68c35242d78f7e)) (q (w 0x67c36144338d22 0x2a3225dc433034e 0x31d462e8b0f01ca 0xfc45e344bf8456) (w 0x14662bc89848a2f 0xf942f1852f0fdd 0x141a28ec3830ae6 0x282a283c1d90aee))) (q (q (w 0x195a292c54d101a 0x61c0a385278102 0x1cc4627887b0306 0x14be1a287630692) (w 0x159634581990dd1 0x140a161c2c30da9 0x6540cc866d0d0a 0x1086210811c8beb)) (q (w 0x2bb2159c8570565 0x18c62cf859b081a 0x13bc3d389810f2d 0x1bb2323c01509ea) (w 0xca436f45c18b82 0x1abc0ca86ea8653 0x1ba40ce87bc8cc7 0x9141a0467584b2)))))) (q (q (q (q (q (w 0x1a161788c3e848b 0x1d72210c4270841 0x63c362468b98a6 0x63c33346918dc6) (w 0xc3c1e8899c8d87 0x8345e543d189c2 0x2a2c15789dc8dbb 0x1cd60e3895a8dc7)) (q (w 0x199a3a3c8650d9d 0x14ea333c0f701f6 0x15ac35e479799e6 0x4f433445618ac2) (w 0x9fc344479f827e 0x1e9e23484e08f47 0x1fe23e8ccbf0f71 0x313c2dd87d586fe))) (q (q (w 0x2040dc47eb868e 0x2a2c57187f31006 0x1fbe57c87208fdb 0x61443780810ded) (w 0x1bdc07d8b0c8fe3 0x313c09e8345027e 0x1ff607d81888ff3 0xd146278bf30dee)) (q (w 0x2f5437b48058ff2 0xd1462788050102 0x20443fc886f1022 0x1fc55447f9989e) (w 0x313c57c87f8900b 0x33c2ea8ade9013 0x1fe440284771012 0xbfc3fc4809989e)))) (q (q (q (w 0x2aa45ea85269017 0x1fe440588051012 0x622293c7eb189e 0x30e23fcc6151842) (w 0x1c6423b48058706 0xecc1c187f88e33 0x1c623fccc4f08ee 0x2b7c5c2866b081a)) (q (w 0x313c07d80f7143a 0xc8416a82648e33 0x1fc111814901b6 0x199a06dcc4f01f6) (w 0x17b462780db0e32 0xc2c33540db8a4e 0xa5415286571066 0xb6c131818884cb))) (q (q (w 0x99419087ff11c2 0x313c2de890f170a 0x30042db866884cb 0x149c3f58265028e) (w 0xcbc06d85ed189e 0x9945868c4e84cb 0x1fe4364426581b6 0x1afc43d890f170a)) (q (w 0xb563638c4f0b7a 0x99416a8b0d0731 0x1fac62780db10f6 0xd1c627837f0a4e) (w 0x20442d18b0481b7 0x17742f9834501b6 0x1bcc1a28ce70c16 0x36e29385ed01b6))))) (q (q (q (q (w 0x3022132ca6d0fe1 0x17b444e86b71802 0xb5606d834907fe 0xc2e1a48c0507fd) (w 0x11dc1a488050e61 0x1fac06d830b081a 0x313c06d82d50fde 0xb562da803881b7)) (q (w 0x17a41068b031195 0x294c2fc430b8ed2 0x29c460d4527891e 0xc1a2f4c2250f2e) (w 0x2ef426f45ed94c2 0x8400d88028be7 0x199e2878b808c17 0xf6e20780d907b5))) (q (q (w 0x17b2207c1e710a9 0xd6c29e45ed821e 0x162c2c6850b07f2 0x17b62d985ec86b7) (w 0x110a00ec01d0e55 0x15ac35644438b0a 0x340c4fa46bf8d3e 0x111c35786a714aa)) (q (w 0x11a4354846108ce 0xdc42a785548e33 0x11a438c86ad12e2 0x16e423086a712be) (w 0x10dc1a3888c86e3 0x15562b883f3086f 0x1abc35686230d3e 0xdc4355844908d2)))) (q (q (q (w 0x11a42dc81328c47 0x1a9c230862312e2 0x1aac2ed85548267 0x1a7c35786b10c36) (w 0x4ce234813306e2 0x1ac430d814b07e5 0x16f434c83470d5e 0x16e42da86a90166)) (q (w 0xdc609986a7060e 0x16e4354856903a9 0xdc621b83710d5a 0x120a21bc12f0601) (w 0x120e2a6865f12fe 0x219418084850b39 0x12162ef85a30536 0x155634b85790d3d))) (q (q (w 0x1a545b382890d7d 0x31d403e8187016a 0x6da2aac55517ca 0x1a522edc13f027a) (w 0x18b41f945df827a 0x124424988668c37 0x15745ea8a168923 0x1e5455e814a8927)) (q (w 0x52e21986a5196e 0x32dc2498b7f0c35 0x32dc219814b0aaa 0x8ba0a5c0690d4a) (w 0x93e14d8927049e 0x1e3a059c0b30d51 0xef2032c68d00ca 0x3543a7443381d6))))))) (q (q (q (q (q (q (w 0x2edc3d844938d5a 0x1a8c22c87b08aab 0x10fe21f8441081a 0x186e18389b91299) (w 0xdc2311c40d0071 0x13f461e40d181a2 0x13d4277859a8c5b 0x3460688c3089df)) (q (w 0x99a27ac56f05ed 0x2043fe46a584e2 0x78c4018bfe8e33 0x1a323cac20d189e) (w 0x313c3ca807b0c56 0x78c35287190dd6 0x1437e83230b5a 0xfca315c31f041a))) (q (q (w 0xbfc00a820d0dfa 0xa963158669054a 0x33c0768383087d 0x313c082887b0f42) (w 0xa943eb878f149a 0xc8410686fd011a 0xc7c19b8bf0854b 0x36c4ef42ff953a)) (q (w 0x164221fc20d0f62 0x208c1678bd70a16 0x15ac58187e1117e 0x8fc1238267087e) (w 0xfca21fc78f063e 0x189610685290c4a 0xa04142862d14ad 0x14a4312831b1636)))) (q (q (q (w 0x1e3c2b5857b189e 0x35c31b82e68c4b 0x54559817500de 0x103c33480370f62) (w 0x30642a0890f09fe 0x303c15487510696 0xa04142829517e2 0x1f7460d831b1352)) (q (w 0x1f3438b877b0c4a 0xd5c62781270d9a 0xde3c7856b0dd6 0x1be3f285dd0f61) (w 0x1bc31f809303e9 0x1e3c2b5803707e6 0xd5c6278127044a 0xf5201bc20d0dd6))) (q (q (w 0xd5c01b87e10126 0x49c3758225189e 0x7d45ac8bf0806f 0x1f92037c225153a) (w 0xa9417f8bf1087e 0x16b2049c225153a 0x23206bc6d30b76 0x35c3f68751068e)) (q (w 0x77c037831f0642 0xa141d787e10ad6 0x1e3c04982a5120e 0x1baa037c20d044a) (w 0x1bc09380610a0a 0x204193408d8d1a 0x50c01b8b848127 0x11c046807b0cd2))))) (q (q (q (q (w 0x24c627806f0126 0x29b43a8403780de 0x1fc0498669068e 0x1ec2046cc4f0102) (w 0x1e3c04687dd0e2a 0x1c52046c20d006e 0x2b543474093841a 0x277a06bc27f0f46)) (q (w 0x49213fc20d0ad6 0x26c18742a58406 0x12d434882a9942a 0xbfe10689de85cf) (w 0x52a193ca8b0025 0x834623434b81aa 0xfce1068be287ab 0x10fe33881950cd9))) (q (q (w 0x10fc0d281990d25 0x14161958300887f 0x6b60d881ad14d1 0x17ba0d8c40d12c5) (w 0x126610684990a8e 0xed609a83b50919 0xf821edc13107b5 0xa0c10e43e1947e)) (q (w 0x150610688ca843b 0xbda2a3c0eb0381 0x19c59d45ad86a6 0x8342d340679386) (w 0x17be4a88ba08b4f 0xd921b1c20d06c5 0x8341ae4365841a 0x134e10684d286bb)))) (q (q (q (w 0x172a2e4c20d0b91 0x8342f845cb841a 0x189610688f68be3 0x12f2315c20d13d1) (w 0x83425c44bd841a 0x18b610687888973 0x1cb231bc20d14b9 0x8341f4466d841a)) (q (w 0x19c61068c7087d3 0x12da348c20d1315 0x83426844b7841a 0x134652082f6841b) (w 0x96c33582110ded 0x60c0c38061008e 0x2dac06d8ab08423 0x1e9406d87c084b7))) (q (q (w 0x1c561ac82f68d4b 0xbda38bc34705ed 0x36c3a9472d8fce 0x18cc17b47898e86) (w 0x2e1433586fb0ae2 0x16f451483470376 0x18ce2fb81470292 0x1bec1a3857105ed)) (q (w 0x89432a47958bee 0x18cc2fb87950cd6 0xd7a2fbc94b0582 0x16f41bf479585c6) (w 0x29322fbc0150bee 0x41631985f7020a 0xa0614282810015 0xc03f82271545)))))) (q (q (q (q (q (w 0x17de09f8878844f 0x18ce3ab85710ec9 0x5a23cbc0930e7d 0x315c17b40c98192) (w 0x18542b980128f43 0x4c06d87288f47 0x1e5c3a647398e72 0x17162dd85c48f2f)) (q (w 0x1f5e3a685670e9d 0x1c1a3f5c1a70295 0x192467047ed8c92 0x16a65d985a88fdf) (w 0x1d0a3f8cb250889 0x1fe60f985010ce2 0x1d2a240c4a70901 0x150c2f8474b93da))) (q (q (w 0x1ffe2d3873a8ffb 0xbda402c5d10ced 0x202e0f988098a02 0x2f02406c4eb0a71) (w 0x18bc09a8177007a 0x2c5c44d83970922 0xf65db80d901ba 0x12ac06cc19f0d71)) (q (w 0x37634c81a70e8a 0x68c0d088050e89 0x18be06e83978e92 0x1ae425581a90e89) (w 0x2fc42e48058c5e 0x2eca408c9b51722 0xe24408882398f6 0x55c5c848118e92)))) (q (q (q (w 0xe24408817f01d6 0x1e40ad41578e92 0x14c5d9415b82fe 0x189a408c1810142) (w 0x56c53f881100ea 0xe2401681570c8a 0x201433b8af30e92 0x37431786b90956)) (q (w 0x1d242e88af281bb 0x29fc2a5885c82af 0x61404a807500f2 0x56e5dc8a7e812b) (w 0x7ec10b4095812a 0x2ecc3a0811b0bfe 0x14c53f815302b2 0x25405280a11022))) (q (q (w 0x1d403c85a8812b 0x31141ca4095812a 0x940158a7f17da 0x25606e8157012a) (w 0x25604a83970d71 0x36604a80d90d31 0x69c3a287f90425 0x25606c80950d32)) (q (w 0x32f41f940d98586 0x1cfc2818abd0e9e 0x6a40d287450d32 0x19dc280874901b2) (w 0x68435c40d9812a 0x25604a867701b2 0x1d4c28082ff0e85 0x3760f9809501b3))))) (q (q (q (q (w 0x55e3a9866d0e75 0xb74280827106b9 0x1ae404a8753065e 0x27c021897282b3) (w 0xc3c63b8bb300ea 0x1d0c2ee880b16ee 0x1d4c0cf86990e92 0x19dc0c786d5012a)) (q (w 0x1ae40d187450342 0xf5438f415982b2 0x1d3c0ac81110456 0xb7440584e1080a) (w 0x1d0c2ee832f0a02 0x1b540cf86990ea6 0x68433b8095031e 0x44635c81a30e8a))) (q (q (w 0x5661bb84310bc1 0x10143a7856b0ce1 0x1cfc3a1850113f2 0x68433b81a30e8a) (w 0x28a40ab42c38d72 0x2ddc0f981130306 0x1d143a180250586 0x1a640d086770346)) (q (w 0x1ae40c786d5033e 0x2ba408d4113812a 0x1d403c8bb310ba 0x68433b819f0d32) (w 0x44435c818f0daa 0xedc5a641578226 0xf4405042c38c8a 0x44408981570586)))) (q (q (q (w 0x1d1434c8677061e 0x1ae40d1819f0342 0x56c0c241118e92 0x4443a48c9115e6) (w 0x1d403c885c8227 0x56e00d885c82af 0x2bca161c7f90249 0x4443a483979922)) (q (w 0x44c16180bf02ae 0x81462c41138222 0x912161c09f0142 0x6040b0844f056a) (w 0x45c08a8af9027a 0x44404a8749072e 0xad41ca41818226 0x29c0b5824583f6))) (q (q (w 0x5f45a684a91192 0xede1bb81110e92 0xb0c322823f0139 0x8ac0ab809f0142) (w 0xddc0c083b715e6 0x45c08a81110e92 0x1c0417b409d8226 0x45e4ce8af315f2)) (q (w 0x2542808749013a 0x44c08a81f30222 0x27402d8116813b 0x44404a85010e92) (w 0x276089811503e6 0x2fc0a9817f10b9 0x14c04e8bb3023a 0x4443a483970222)))))))) (q (q (q (q (q (q (q (w 0x5140ad809e822b 0xad41ca834103f6 0x23240b1816b016a 0x2543a4817d094a) (w 0x208c57941178222 0x43408a8111022e 0x91405341178226 0x5f45a681611192)) (q (w 0x2ecc42e8af3016a 0x45c08681110e92 0x11e20a9c113022a 0x58c0be8323091e) (w 0x1d40238af302c2 0x1d4c3a4801b02a6 0x4540868111012a 0x8fc16141538226))) (q (q (w 0x3ac53f8be502c2 0x2845a68af31766 0x43408b8153013e 0x45408981110e92) (w 0x1cec195835c821b 0x9c45a68af315f2 0x14043a4809f0142 0x44c16e80950ea6)) (q (w 0x43408e80c7022a 0x29a08bc111013a 0x5f45a682fd03f6 0x1d2408b815715e6) (w 0x31c10381150226 0x274086811d017e 0x29fc438409d8222 0x940888af302ae)))) (q (q (q (w 0x4443a48c91013a 0x44e15a82fc821b 0x4563a48c910221 0x4445798a7f0309) (w 0x454086809d004a 0x1cfc53c83f2813b 0x6a43a285030e9e 0x44404a85010e92)) (q (w 0x1cfa04ec09d0cee 0x1d4c280874304fe 0x1cac26e410d812a 0x1d3a088c1110e92) (w 0x37606e8111021a 0x1a6406e81a70e89 0x1774404409d813a 0x84c3a987430ad6))) (q (q (w 0x1cfc25289710e9e 0x1fe4270874909ba 0xa0c46d83fe81bb 0x28ba086c2c104e2) (w 0x25a431941118806 0x5401c82f71042 0x266a08ac2c1068e 0x15644578859067a)) (q (w 0x90c366411786e6 0x31743d083fe82a7 0xd1c00a82c10fb2 0x123c267830882af) (w 0xa2c2c683e702ae 0x1be4389896d02a6 0xc1c16080390ab2 0x45c08a85a1039a))))) (q (q (q (q (w 0x22ba08ac1cd060e 0x8fc4574117867a 0x12041be83a70b22 0x15640e686450852) (w 0x72c08a89330d42 0x72c19b8b2c822b 0x56e36e8aa482af 0x2984134830707fe)) (q (w 0x14ec0f083030a16 0x22fc0558b210702 0x22bc19e823f0476 0x540e682c1022a) (w 0x4562ac8157068e 0x5fe34581a919b9 0x187a0c0c4a706f9 0x47c09184270e5e))) (q (q (w 0x12ec10280ef0fea 0x25b455583fd0806 0xcf42ac81cd0e26 0x186c0e281cb05fa) (w 0x45445781cd0582 0x1aec0d1875c822b 0xffc1a3815a83e7 0xcf4160871318ba)) (q (w 0x9f20adc0150476 0x56c4b64243974a 0x4540e6833d0486 0x91600a871682b7) (w 0xa2c1e28b9506b2 0x4540ad81cd0e26 0x147c08842698ab2 0x4441c48baa8223)))) (q (q (q (w 0xb52088c559039a 0x17f42d0859d081a 0xb040d486790536 0x206455e8559002a) (w 0x9a40ad81110b4a 0x16e4311427f822a 0x246408687b90b3a 0x12bc20985fd0b42)) (q (w 0x1e943ae829b1756 0x206455e827f0d06 0x5416082690222 0x90c08a855902b6) (w 0x1c52086c1cd022a 0x16cc00a890f0a4a 0x44608b8bab068e 0x456346862d0f1d))) (q (q (w 0x1d9208bc6910d79 0x172a0adc6c90d22 0x1e8c17b42438a26 0x71410c81ec84d3) (w 0x2f2423983fe83db 0x9fe3b18b53066e 0xa0c5c081ed1a29 0x91413f857707fe)) (q (w 0x28920f6c90f0582 0x15d42bb83ff0826 0xa7436342458ab2 0x444160824519ee) (w 0x169c0f6424583da 0x16cc45741ed848a 0xe1c431837a848b 0xdf42fd84a3091e)))))) (q (q (q (q (q (w 0x13a42cd81e10b42 0xba20f0c3e709ca 0x2484185827f868e 0x8ec055823703c2) (w 0x91419188b1047e 0x73416083050536 0x7b4088810d0ab2 0xd7a055c347002a)) (q (w 0x4bc3d8411183b6 0xc8c0558110825f 0x7b42d98157115e 0xb042ac810d068e) (w 0x43609483008157 0x31da088c12f0d99 0x4a6218811f1356 0x252404884470cc9))) (q (q (w 0xb41708361175a 0xa640498522825f 0x313c097854d0a2a 0x2064038838902e2) (w 0x164053412f8242 0xa3452441578516 0xb40978157001a 0x1c40908389040a)) (q (w 0x4be4b684ad1032 0xb1c1c581d90e11 0x16141d680230206 0x1c1a0f0c2e1019e) (w 0x57c029811d01e6 0x3cc626814e83db 0xcec062820702c2 0x2bfc0d5828d186e)))) (q (q (q (w 0x484016815703da 0xdf440c8205033a 0x25b425684af025e 0x40c2c28556829f) (w 0x14b41038bad05c2 0x55c097828d186e 0x1c1a081c96d005a 0x57c029811d0036)) (q (w 0x53c0818aff014a 0x8140ce8121005a 0x12bc097837d1032 0x242081c96d095a) (w 0x40c223846f00da 0x123c090817106fa 0x1b64b684af095a 0x2064627828904d1))) (q (q (w 0x22d432f86e70816 0x25b425684af06fa 0x9d4045410380da 0x2940af80531652) (w 0x18a40f0408b814e 0x14b41038bad012a 0x22c1448b8f0026 0xb40ab834d0206)) (q (w 0x313c40c8121040a 0x1b41be86e1025e 0x1c44b684ad095e 0xadc0848bb680db) (w 0x69c5fa408b926e 0x2441a5808a814b 0x4e41d887828117 0x1c142208489090e))))) (q (q (q (q (w 0x11343d2840d0f6a 0x52c00a845308ae 0x294255848f0122 0x336a052c4ab0296) (w 0x69c3d2878313da 0x22c04e80a5020e 0x12ac048814b0cde 0x29636e83fe8117)) (q (w 0x12ac0458abd0241 0xb045f280a48117 0x2945a087ec814b 0x2961a281a7002a) (w 0x1e0c05285bd0139 0x1a40d38abd0cde 0x12ac04581210296 0x1a9c0cf86c48117))) (q (q (w 0x15e41a48670814b 0x40e03e86bd0d6e 0x17c05080430309 0x1a5c2bc86708087) (w 0x40c0cf869f140a 0xea45a6804300fa 0x12ec31c80a508c6 0x294427861905be)) (q (w 0x22c25d84a3094e 0x17e4878a9e8087 0x2934549863d0ca9 0x10cc0df408b8292) (w 0x128c0e481811056 0x308c0d08c9e8207 0x2f9c153808a820f 0x10c43981030292)))) (q (q (q (w 0xffa045c1070e26 0x42647687f309a2 0x22940c1412f867e 0x4bc081813981ca) (w 0x7dc17d855b0b62 0xc4096808b05e6 0x7240c0847b142a 0x542518043020e)) (q (w 0x2cdc63c40318e26 0x23b4084808b83d2 0x70c0e382930226 0x71c0454103868e) (w 0xaec47681090386 0xa4c00a81031a1e 0x22e1a381c3038e 0x71c15c82bf1a1d))) (q (q (w 0x39450a808a8207 0x3ac08180ed012a 0x11ec41583a5040e 0xc425181cf0302) (w 0x40c17c80430e26 0xe8c1d2820701d6 0x73c0c0847b1056 0x10c38980310946)) (q (w 0xef410f85468063 0x72c0b2887309e2 0x4e40e0408b9056 0x1421940958396) (w 0x42600a84d08207 0x42459e807f10bd 0xef407688c90196 0x22c08180950012))))))) (q (q (q (q (q (q (w 0x28541d2812d0ab6 0x7340c0847b1056 0x128c02180310396 0x26a018c4b50e26) (w 0x10c29a8235031e 0x1b32045c96d0062 0x197204ac68d0342 0x32e3a98745013a)) (q (w 0x1fc04089410e0d 0x4262b587668207 0x752089c6a50871 0xd4c3c4412d8f16) (w 0x4e62d1862a825f 0x2edc3d989850f61 0x1464357414f81aa 0x18aa0abc69f0d62))) (q (q (w 0x53c2bc878f12a2 0x1d72065c1570196 0x29620a7c745102a 0x55e206848707ae) (w 0x29320b2c5a312d1 0x79c59c41718292 0x1c1a0c0c005000e 0x2c0a0d5c00f0352)) (q (w 0x3c20f0c96f08a2 0x279c3c140f18102 0x7b60dd8b8483d3 0x17e43df4235881e) (w 0x8ee2dd83fe846f 0x51c4d4826303dd 0x2cd4052835e848b 0x312419040a584c6)))) (q (q (q (w 0x32644c18bf1014a 0x91419183331632 0x5c418281b5028e 0x77c0f381d3068e) (w 0x2962dd837f0b66 0xd1c134c2e506b9 0x89413889a90646 0x200c07881ed006e)) (q (w 0x16cc0b88877044a 0xde05285bb06fe 0x2f0433583b30df5 0x1124093814710ea) (w 0x1bec049870283db 0xccc18e82a30cd6 0xa2e0408a4684eb 0x2c2c096c3910259))) (q (q (w 0x4b44ed429389d2 0x4b458a429989d2 0x9d414982990126 0xd1c04081ed09d2) (w 0x9d62dd803902e2 0x21a44ff82870cc1 0x9d42e6826c8527 0x16ec052837f006e)) (q (w 0x1444144823c8533 0x8c0e382df0976 0xc540f6829301d6 0x5c40c281870282) (w 0x9b413784e90b76 0xa6458182f68047 0x9d422483470046 0x2942d9837f006e))))) (q (q (q (q (w 0x8e11d85bb0072 0x4b201bc56705ed 0x1ea2052c4e9068e 0x276c5ed87c90a2e) (w 0x4b65158b151846 0x112441c88250e05 0xa8c052812c82e3 0x7b418e829502e2)) (q (w 0xe42d9837f011a 0x8c13382250b76 0x1f403f808100c2 0xe645188838814b) (w 0x26a4046812d90ea 0x97c04085b3063e 0x1952052c023014a 0x4b20b8c3210b26))) (q (q (w 0x16cc0468171028e 0x4b604080230b76 0x1a45ed801d0c41 0x21cc05782df0ca6) (w 0x9a406b835f0306 0x2341a3828b05ca 0xc542dd85b306fe 0xc8c096822504be)) (q (w 0x1f403f8023014a 0x2f6c21286e2803b 0x1c72052c5e90776 0x2a7465189db15aa) (w 0x29605281ed1666 0x29418f8b8503d9 0xdfc287850d068e 0x77c03e807f0102)))) (q (q (q (w 0xe4130826303ca 0x76011801d03ca 0x52418a80f1158d 0xbda052c185028e) (w 0x2082057c44904b6 0x14ac2248599081a 0x17c45818b110b46 0x2c0c58885a30892)) (q (w 0x111c26e81e081af 0x123c58185a30b92 0x35c3a688f310ca 0x35e0578b031622) (w 0x2e412280f10369 0xe2078c2251006 0x35e05280f101ae 0x193a057c0f1015d))) (q (q (w 0x2bc554889f0ae2 0x7405280d701e2 0x16ec2d980a58046 0x1e1a057c0230e72) (w 0x7240e687c30aea 0x332417b80d7839e 0x4b633887a881e3 0x7240e78cc905ed)) (q (w 0xd1c3a44171839a 0x16cc06b812c83c3 0x1e1a0f2c5b703c2 0x3c20b8c1710ad6) (w 0x7340e481cf0b76 0x7340e48cc881e3 0x13b43b0423b839e 0xa3c3e38c99059e)))))) (q (q (q (q (q (w 0x13dc07882f70ae2 0x7340e4871d03ca 0x13e42c48405039e 0x1e1c5ed827109f6) (w 0x3c611d81710f92 0x1c7407880db0f51 0x3c60e681c9039e 0x237437f846d0f8d)) (q (w 0x73c23b81e10b7a 0xde40e681c909ee 0x1ea442b848f09f6 0x24c3d440f181e2) (w 0x23743c387c701e2 0x24e27d837909ee 0x1e1a078cd251135 0x2f643e382f70ae2))) (q (q (w 0xb7432641718bd6 0xc8c27c835f1136 0x1b140d18857091e 0x13ec27e85fd0672) (w 0x7860b880930f6e 0x68c1918c9906bd 0x13f42fe83390d8a 0x5c404987b709f6)) (q (w 0x7840e681cf0392 0x7942de80f083cb 0x68c42b848f03c2 0x13f42fe83390d8a) (w 0x5c404987b709f6 0x3c60e681cf0392 0x9c416789ef0ec1 0x15dc3e38bdb0026)))) (q (q (q (w 0x13ec27b856f0fce 0x3c438e80930f6e 0x73c0e481cd0f86 0x7862d98171825a) (w 0x34942be84950f51 0x1edc3e487e70b72 0x7340e4871d0126 0x2c5a0f2c7cd039e)) (q (w 0x7240e681cf1a4a 0x13e40f2858907ce 0x24c3db87cd09f6 0x78409681710b72) (w 0x244c385412d81e2 0x308c04c8bb918f6 0x69c0d486c50d4e 0x16245ed8071150a))) (q (q (w 0x13ec27c81e51a4a 0x3c438e80930f6e 0x4b40e781cd0392 0x1c606b85b30b72) (w 0x1c407882ff0e39 0x1ea40e781c9039a 0x1ea469289ec80e3 0x16dc2de87c30dfe)) (q (w 0x1c423b8b870b76 0x7340e481cf0126 0x24e2b482f680e3 0x26617284510159) (w 0x48206bcb7b0e0d 0x9643b340f189c2 0x25e0388096825b 0x240412a806704ad))))) (q (q (q (q (w 0x32e09780ca80cf 0x2002097c07106f9 0x1c4427417180e2 0x73603887f48393) (w 0x25c20e7c07112bd 0x1c400641e180e2 0x2e038800a801b 0x2982003c071000d)) (q (w 0x1c44a641e580e2 0x91603887f68477 0x11fa12bc0710c89 0x1c41c4425980e2) (w 0x98e038870e84c3 0x297a134c0711699 0x1c4583427580e2 0xa4e038830c8517))) (q (q (w 0x324214cc071061d 0x1c4515429d80e2 0xa7e038829e856b 0x2a6a15cc071180d) (w 0x1c410242bb80e2 0xafe0388bd0840b 0x2f3a161c0710cc1 0x1c423142d580e2)) (q (w 0xbe6038830685e7 0x259217fc0710a05 0x1c42e8430380e2 0x18e0388062860f) (w 0x5f2184c071085d 0x1c4013417d80e2 0x5ce0388172804f 0x186a13ec07104f9)))) (q (q (q (w 0x1c4215430b80e2 0xaa603882a8861b 0xf12187c0710bd9 0x1c4265431580e2) (w 0xcfe0388cea867b 0x562140c0710501 0x1c4647415980e2 0xd2e03886ee8683)) (q (w 0xf8a038c0710301 0x179c3b8418187c2 0x1dbc06f8834869b 0xdac1b6896286a7) (w 0x8245cc83e486bb 0xdb41b483670a6e 0x27ec3bd43738ae2 0xf9c0478543123e))) (q (q (w 0xd9c1f283df083e 0x19ec2b8852906d2 0xd341b982710512 0x1dec1728938811f) (w 0x94c1f3854313f6 0xf7c20f86d900c2 0xd9c29b852107ca 0xd1c294836d06d2)) (q (w 0x23c16083ff0ae2 0x1b62047c34d0eda 0xa242f9425386a6 0xd762ec835c86e7) (w 0xba413883230629 0x24b2174c2e506c6 0xdde1b5836d002a 0x10ec228830f0ee5))))))))) (q (q (q (q (q (q (q (q (w 0x16cc3bd836b06ce 0x23c3bb85b90ede 0x23c1ae877c811f 0x61a047c5b30ef6) (w 0xd9c2ba83691842 0xd4c36c8835019e 0x18da187c7750eda 0x89c5c243538332)) (q (w 0xa2433d83530db2 0x243c16784430b1e 0xddc3aa8225011e 0xddc3aa42cf8582) (w 0x1db42ba83de86a7 0xf9c3ba836906ce 0x1c8a167c08f059e 0xdb41b382cf0a0e))) (q (q (w 0x1662167c08f0eea 0x9642eb85a10bb2 0xb94171877b0d3a 0x209c2c4877d0a9e) (w 0xb3c16e836b06da 0xdb41b389be859f 0xdde04787750aea 0xd9c1bb8c29059d)) (q (w 0x23c3ba857506d2 0x13d2167c3470eda 0x23c3ba8347069a 0x16b2047c2cf0eee) (w 0x5404787790ada 0x15a42a042cf8e46 0x5404787790eea 0x24c3ba434d8eaa)))) (q (q (q (w 0xd5400a808f0ef2 0xc3c1a682cf020a 0x93401182528127 0xb3c16084f10126) (w 0x17643be80930b72 0x17943aa8449044a 0xfdc3aa4023859e 0x12343b84093868a)) (q (w 0xdac1b48a8b024e 0x94c01b877684a7 0x8c049808f0ef2 0xdac1b68a63059e) (w 0x10ea011c3530046 0x9b2047c36b06ce 0x16dc3bd4093850e 0x8c39e808f08a2))) (q (q (w 0x23c2de876e811f 0x23e3b980230e7a 0x5e61b1864302f1 0x1de421d830b0edd) (w 0x1df43f489d70b86 0xdb41b3859906ba 0x1db2047c08f06d6 0x1dd404787750aea)) (q (w 0x8c39e85bb0ef6 0x54011873d0b6e 0x1ac09a81768047 0x94e1988c6e811f) (w 0x1d9a049c1df0125 0x3e4425404f809e 0x2a7416141df81fa 0x9b611281f516b2))))) (q (q (q (q (w 0xb0e31c8097087d 0x105452d42cf8242 0xd363f381d4861f 0x15f42dc84510071) (w 0x1eb44b5857b0aa6 0x168c12d85cf0a8a 0xd4c56a8caa86a7 0xdc3ee435384b6)) (q (w 0xd4e12d85cf06a6 0xd4c2e780370fbd 0x25c347403784b6 0x62c0cb81930f82) (w 0x37c054418b8dda 0xd140278d448153 0xd142db873a809f 0x10343024193868e))) (q (q (w 0x224c2e98762832f 0x3dc07d86f7009a 0x29cc0c38885019e 0x1cec13285bd052e) (w 0x313c1a28721068e 0x111c4228884809b 0x2c40b689fd0b7a 0x134040807f0dee)) (q (w 0x1c841a3873b04ca 0x1d8c4f68c4f068a 0x16f414b84770b76 0xd143ad83470e76) (w 0x96e2928a52809b 0x1c9a026c1930099 0x221c23b834909b2 0xd1c627814917ce)))) (q (q (q (w 0x16ec39885bd009a 0x1c9409141938692 0x1ca44f68447110e 0x11dc0c98a331146) (w 0x16f43938347189e 0x34cc2dd83490e62 0x27fa0c9c04d189e 0xc5c189826700c6)) (q (w 0x36c16d884b0542 0x60c43a859705b2 0x313c43d8a430102 0x61c2db804d0326) (w 0x22e45a54063989e 0x11dc250822315be 0x1340c98a430b76 0x313c07680fb019e))) (q (q (w 0x27b2132c0630b6e 0x2b7c16cc6571172 0x16dc132814910ea 0x290c03180fb01da) (w 0x313c23b85bb0326 0x5240f64063809a 0x1f720c9cc4f009a 0x156c5b28cf50b6e)) (q (w 0x49c0cb835100c6 0x13fc4878b850706 0x11dc0268c4f0292 0x313c0408952832f) (w 0xfbc17041ed83c6 0xcbc3d9829f04de 0x185430881ed06ca 0x78c040806305ba)))))) (q (q (q (q (q (w 0x1eb42738c4f009a 0x64c0cb86c10c32 0x18c2ad890f170a 0x313c02681410292) (w 0x1164604419389fe 0x18c2ad8a050692 0x11dc0c9872913da 0x16ec29741938692)) (q (w 0x195a0cbcc4f01f6 0x1340a381490b76 0x64e0c98197189e 0x1c9c4198adf1619) (w 0xd240a481470326 0x18c6278b65009a 0x64c38c8c4e8327 0x313c0c98188832f))) (q (q (w 0xb34523832083c7 0x64c02681e301ee 0x2d941a48727032e 0x1e4a0f1cc4f00c6) (w 0x8243ce84770982 0x64c0268b651882 0x106c3ce84e700c6 0x65c0c981e300fe)) (q (w 0x2d9402683490e4e 0x16ec3cd8c4f00c6 0x1c0a0f1c06316ca 0x19ac32b84e70982) (w 0x11da0f6c20908ee 0x163c02742658982 0x1a2426183e707e2 0x992166c1e308ee)))) (q (q (q (w 0x11da166c2cd09ce 0x2ad42c542db8a62 0x1a0427382db009e 0xe0c30a86110f5a) (w 0x184166847703c6 0x2384006820300fa 0x18c0c9804d189e 0x740f680f70a5e)) (q (w 0x18c5b2834904be 0x8640cb8209189e 0x7602682250446 0x3dc42580db0e05) (w 0x313c15081891062 0x7414f8193009a 0x18c02681970446 0xd2453581e2803b))) (q (q (w 0x139c1328728809f 0x741a482090e66 0x116417a873681b7 0x36c110804f1412) (w 0x28140f1804d0e62 0x741a480630ab6 0x18c02685bb11c2 0x18c0268c410326)) (q (w 0x2e5c627401d8326 0x18c00e82d10596 0xc72027c193009a 0x64c026834907ea) (w 0x18c00e82cb03ee 0xd240278739009e 0x7662783470faa 0x13e1ac804d85ee))))) (q (q (q (q (w 0x5ca031c7d10f35 0x8c50d40db84b6 0x64e00e82c482e7 0x11ac4ba8201023d) (w 0x8844e94197817e 0x15dc02641e3866a 0x108c2bc832683db 0x30543f041f7803a)) (q (w 0x96e00e87948403 0x111212fc01d0e59 0x11ac41b861f073e 0xc0c25384de84cb) (w 0x5d600e8174853f 0xd8a12ac01d04a9 0x740bb42a1803a 0x5ee00e817a82ef))) (q (q (w 0xd7a162c01d058d 0x7416442c7803a 0xb2e00e87fa8593 0x25aa166c01d132d) (w 0x7446242d1803a 0xb7600e898485b7 0x1152170c01d1445 0x8c00042f58046)) (q (w 0xbde01186348003 0x4a189c02310cd 0x7456a4013803a 0x2f600e80bc862f) (w 0x181a13dc02304f5 0x740564327803a 0xcbe00e8670815b 0x92a1a2c01d096d)))) (q (q (q (w 0x7433a424b803a 0xd2600e8560868f 0x12421a9c01d07e5 0x741ed43558046) (w 0x19e00e806686bb 0x75204cc01d0131 0x743cb41d5803a 0x8c00e803c86bf)) (q (w 0xf600e82108047 0xba2096c01d0259 0x740bc4211803a 0x23e00e808e82f3) (w 0x1ba200ec01d0699 0x2b34659819d13e2 0x13243f542e98f7a 0x5be0d9816e869b))) (q (q (w 0x78a0d9c33d04f9 0x199c10e41e38396 0x29608280a484fb 0x12d219ec5710099) (w 0x1321b1c8190bea 0x90c2c743658892 0xd9e23589788487 0x1ac21b4c5790099)) (q (w 0x1f021b3c18b06ce 0xd9e3768367033a 0x26f40ce83410f81 0x62c35881cd0dda) (w 0x105c222436b86ce 0x12941d2839b12ea 0x1f0426e833f0576 0x1a3c0c6819b0d9e))))))) (q (q (q (q (q (q (w 0x62c35881cd06d6 0xb1a0c5c6ed06ce 0x16540c9418d8646 0x1320cdc2e50b92) (w 0x9c4150433f9a16 0xdae480804c86cf 0x2bea1b6c07b154d 0x310a1bbc8b30aea)) (q (w 0x1ab201fc22f007e 0x6740ca87bd053a 0xa7637483bf0aca 0x19cc1bcc5b9052d) (w 0x1bec2b5865886f7 0x3a1c0cc7306fb 0x20645f28b0f18e6 0x13942c143838e26))) (q (q (w 0x4c2bc867c8713 0x13240d3814b0706 0x39411543838352 0x15e446b86bc872b) (w 0xe5e07283950026 0x15e4009807d158d 0x31ec35e43998df6 0xe6425f80130af2)) (q (w 0x68c5dc814b072e 0xe0c26481a70296 0x2b342b58aa4872f 0x2c3c5f2837c8733) (w 0x290400983950732 0x69c0a58383072e 0x1ec4d6437d8992 0xe560ce86d68707)))) (q (q (q (w 0x55e306849502ad 0x4921cbc19d0dd9 0x2dea12cc2fb04b2 0x55c30742fb80a6) (w 0xe5c22882dd0a2a 0x2b6c2dc8ca10122 0xac2a480c704b2 0x32dc40c828707da)) (q (w 0xb741cb41578992 0x31c12c8adb1642 0xa1c1f6802b0a92 0x206428a8575196e) (w 0x55e0ab87090992 0x216c05b8a8b078d 0x252421481e501ce 0x55a05bc0c7024a))) (q (q (w 0x1ec1c180b70406 0x32dc0158549038e 0x132440c828707da 0x39e2ba82dc816f) (w 0x4960f282a51641 0x96456d80e70a29 0x15240638125072e 0x132440c802b07da)) (q (w 0x24c3848287196e 0xbec04f4093816e 0xd2c08e838301e6 0x1524063809308ca) (w 0xa1c1f68cb70056 0x4ba049c4c91032 0x152404982051492 0x206465b83ed0056))))) (q (q (q (q (w 0x802049c4c9050e 0x1eba04fc9510ad6 0x1e4205bc7810ad6 0x3472073c7e30ad6) (w 0x4963788d0b0aea 0x24d20abcc950541 0xcac16642018536 0xfac13d83548407)) (q (w 0x125438d87cf011e 0x3304155869a811f 0x9ec26a42a58ed2 0xfa41c3831307b2) (w 0x81a155c45d08b6 0x2b6a17dc0f3004a 0x2d043f7431390ca 0x2d7c4b987068707))) (q (q (w 0xe1e32483051296 0x287a1ccca410099 0xb721cfc4610572 0x1321d1c5b91202) (w 0x541a943a78f16 0x1b3c1a486ca8753 0x11bc0798b508693 0xec623588a4875b)) (q (w 0xe8c34781a90f81 0x2c3c00985b505ae 0xda42c043a380f2 0x1c4c4f8817f0026) (w 0x5c03c8b0f0762 0x180a0bfc0fd0306 0x46c10b816b07a6 0x314342833b04c2)))) (q (q (q (w 0x73423587130746 0x5fc0e3820708de 0x5ae00b807901fa 0x5fe34381a90f71) (w 0x5ae07e816b030d 0x3f422284cd09b9 0x9d41e7880c842f 0x2a7a130c1cf08ce)) (q (w 0x255c5e282090006 0x1a403082610476 0x4c480821706ca 0x1e4040801f00d2) (w 0x61c2dc890f02d6 0xe3446c408181fa 0x16c02c812f000e 0x7ec2de82fc800f))) (q (q (w 0xbec09180a70b6a 0x206207ec0f3004a 0x3c404080fd09c2 0x20407840fd8102) (w 0xaec0af83ac81e3 0x31c003415f89c6 0x9417d8123023a 0x3c4079815f1032)) (q (w 0x25b2003c08101fa 0x1e040800709c2 0x1d72078c7090f71 0x247404e40fd872a) (w 0x4c2dc85bd01e2 0x29c030807b04e2 0x2064012805b0142 0x20423581cd12da)))))) (q (q (q (q (q (w 0x1e04082cf000e 0x12d423582bb09b9 0xe94040843f1032 0x25c31c415f800e) (w 0x57c012812102d7 0x541d340258102 0x85e04082c282bf 0x137415d84170b8d)) (q (w 0x3cc08e8005018e 0x986012821708d6 0x47413080cd09b9 0x85c079846b040e) (w 0xd1a066c025000a 0x7ec0ee8013002a 0xbec2de85b505fa 0x47406382050246))) (q (q (w 0x25b4090802501e6 0x1c04080cd1032 0xdc48b89f4804b 0x17ec07885390316) (w 0x3cc2de85b909d6 0x11c456d8257088e 0xa740e683cb02e2 0x4840128465040a)) (q (w 0x20400380cd1032 0x942328471057a 0xde04080cd0242 0xc9c08ec5b901e1) (w 0x18040c5883d0bba 0xf2c2388adb01e6 0x20642328205053a 0x1c0e68257006e)))) (q (q (q (w 0x2040668121004a 0x961cb87c0800f 0x7cc00985790a81 0x1c4c55280ef0456) (w 0x3bc1a640378976 0x28c0fe80348103 0x2b4401e40358142 0x6dc0dd85b9153e)) (q (w 0x4c00386fb0af2 0x16f404e8b410456 0xe0c01b8081136a 0x2d040d5403d806e) (w 0x1a40778cd1000e 0x19e201bc037007a 0xcac432403d834a 0x123c0d2868d0d1e))) (q (q (w 0x15c1cf403d807a 0x4cc120846b027e 0x12a45a084e308d6 0x11ac16f4057800e) (w 0x15c181408189c2 0x315445240578102 0x22a4235882f105a 0x70c0df81a506e2)) (q (w 0x2065a08007001e 0x28e417823b0859 0x84c05185b50079 0x20bc0208371073e) (w 0x15c040813f15de 0x2ec0588264807b 0x20b40c18047029a 0x1c01e82df01de))))) (q (q (q (q (w 0x70c17e403d806e 0x105408f802b0b7a 0x9a430f84270842 0x11ac2da80070802) (w 0x10623584e101de 0x1b32023cc5d0025 0xae4379819f0e8e 0x11a414f84df091e)) (q (w 0x15e020837109c2 0x230429e83170cd5 0x6dc0e0884b0cb2 0xbcc20280070376) (w 0x10545f440819776 0x14f44ed40a381f2 0x196413c88c1102e 0x1bdc0e181c1037e))) (q (q (w 0x4c05181bb036e 0xbcc040806100fa 0x1004202800704d2 0xee41a988128103) (w 0x10045eb808108c2 0xdc02b840507f6 0x16e45984057807a 0x16f403a822b18ea)) (q (w 0x2041cc80128103 0xdc01e840500ae 0x73c02a80348103 0x1c50084e108ce) (w 0xf402b808100ea 0xde0b58035806e 0x1b5a01ec9bd0dd9 0x12c202ac6bb031e)))) (q (q (q (w 0x15202bc86b0ad6 0x1bcc2de809d021a 0xd401b8307012e 0x25d40cb8a12806f) (w 0x156235800701d2 0x2063288199001d 0x12d417f83a90ac9 0xd401b88df087e)) (q (w 0x14542ba811c806f 0xd60ea8035006e 0xa04030891d0025 0x42c05380a104e2) (w 0x4a01bc053018a 0x7ec09140a38512 0xd2053c02b014e 0xcc40b04035802a))) (q (q (w 0x87c18f40bb818a 0xcd404380d7028a 0x48401a800700b2 0xd202cc81912da) (w 0xa342a44087863e 0x14540fb82dc818b 0x2b6c2de82a7018a 0x5140048471039a)) (q (w 0x48402c800b0056 0xd419c80251032 0x1ff40f840cd92da 0x3ce2d183170c2e) (w 0xba407985b515b5 0x2c090802b018a 0xd44b6881900b2 0x3ce07a8a10818b)))))))) (q (q (q (q (q (q (w 0x31600a80c50049 0xa4412c848f0625 0x3d640c81210056 0xe2c053803701e1) (w 0x31c097809d0736 0x31401280f301ea 0x21c1918339019a 0x2ec40c80590016)) (q (w 0xd4090896d028a 0xbc0fb804c806f 0x31c0978515006e 0x3cc15380c501ea) (w 0xce40128015019a 0x2440c80870646 0x25b40a280bb0016 0xbe02c80350242))) (q (q (w 0x27412a81d90239 0x206409083a101e6 0xc5c01240378ae6 0x4bc1e481670672) (w 0xb5417480c7006e 0x284138828d03f6 0x12402280130c2e 0xbc10482230452)) (q (w 0x51405d800b0056 0x20644b68121006a 0x7ec15f400b80b2 0x58c006802b06c2) (w 0x50c07480bf0176 0xd4003800b01ae 0x16440c896d0242 0x34151830e8017)))) (q (q (q (w 0x2fc5c8802b025e 0x7341a5814301d2 0x2c029805b01ae 0x4844b6881900b2) (w 0x1fc2005c035000e 0x16e447084dd0726 0x47c0168035000e 0x70c07480c1040e)) (q (w 0x96005846b000e 0xa9c32a815d0d85 0x564134402d836e 0xbf404d802d01d2) (w 0x16d429a84dd09c2 0x11ac01a80070b7a 0x9a2017c0250016 0x26c01680e918ee))) (q (q (w 0x1c29a84dd09c2 0x3cc0158025006a 0x96005846b005e 0x12d4040805509c1) (w 0x2c003846b004a 0x4a012c00b0586 0x15c026402b81a6 0x11ac00a8a91077e)) (q (w 0xaa016c00b059e 0x16f432a8a4d0412 0xb40a282ff012e 0x240058035059e) (w 0x29040ea400b804a 0x2c0828013004b 0x20b44aa402b806a 0x70c0df81c1034a))))) (q (q (q (q (w 0x252c082800f010a 0x3e00380350016 0x77a016c0410015 0x12ac3348af905ba) (w 0xb413987a705a6 0x1bec0078579080a 0x414009894b000e 0x3e01580350016)) (q (w 0x60c02480ff0ca9 0x252c0078149030a 0x60a007c0350016 0x1c4c077838702de) (w 0xd400580070976 0x69c1c14007801e 0x1c4f8814b00d2 0x1e01a800b001e))) (q (q (w 0x234a005cc5703a9 0x19aa007c18301ca 0x2ee4007813f027a 0x1c3430481a30d92) (w 0x2e82007c4c90c2e 0x9c4121402b8b46 0x1f6c26983e70542 0xb6224800f015a)) (q (w 0x4a017c2830025 0x7d400940358432 0x1064a284d4806f 0x1d0a022c32b04b5) (w 0x132029c73f0e96 0x9b40094055901e 0x1663cc825c80af 0x1bac3f283450f1d)))) (q (q (q (w 0x10f202dc7b10fba 0x8c1a840818336 0x21e0e982c48047 0x14e02980d503d5) (w 0x4a050c99f0d71 0x2042aa40a794ca 0x2b65298b268103 0x1d0a05dc14304a5)) (q (w 0x1ae205fc74d068a 0xcac196830101ba 0x31613580128183 0x192063c6f3058d) (w 0xa3a032c061154e 0x10d414985af038e 0x3362a688af062a 0x34e5d5893b1819))) (q (q (w 0x35e3a885050fc9 0x1a8a074c2ff01a1 0x5b430e819505fe 0x1efc11b848a81df) (w 0x8443b240f18c1a 0x4d415540f38ae2 0x168c24a848b1742 0x1cec0ed80f30ed6)) (q (w 0x1d743af86f50ed2 0x149c5f840f38c1a 0x1d4424583ab0156 0x4c30687bf1606) (w 0x2ac35c40f58af2 0x125c52980d3193e 0x1534306848b091e 0x1d141c4837881a7)))))) (q (q (q (q (q (w 0x4c06d83ab01a6 0x222069c1370af2 0x11741aa827b00d6 0xa6c1728193005a) (w 0x1c443e28a7b0916 0x15c430680d312de 0x3cc09b80f5026e 0x64a016c1d50b76)) (q (w 0x1d4c14d82e5011e 0x4dc306848b092a 0x1f04282874480d7 0xb4078813700d6) (w 0x7542dd80f3026e 0x12341ee817a805b 0x4dc2dd809d01be 0x1c04880fd081a))) (q (q (w 0x754306816d005a 0x43c0f282f8805b 0xa5c04b804080d7 0xbfc34d80d10c56) (w 0x1aec67388808083 0x1ac3b585a30082 0x18343b487650e76 0x16ec01681d50ae2)) (q (w 0x2260358b028083 0x8040ad82ff0d55 0x2240358a7b11e6 0x35a044c1d50ae2) (w 0x3043a9408f826e 0x64a04bc13705ca 0x31c06e829b01d2 0x104044808f012e)))) (q (q (q (w 0xdca020c02d0b76 0xb40208363080a 0x7542bc801302da 0x1061088742805b) (w 0x1d0c0208c9b0f65 0x1063d8875b0b76 0x2260b680ef1079 0x75401688210082)) (q (w 0x1e3c108873e805b 0x1cfc64d87908083 0x1cfa047c7570f1e 0xb40b6867f06f6) (w 0x1ff43e940978b76 0x12c2060c5a30656 0x5b4071851505fe 0xb604b802d018f))) (q (q (w 0x25e3ab83530ecd 0x34609b837b0e9d 0x34e00a8353005a 0x1e3c39f809906f1) (w 0x16ec04b80d30f1a 0x1ef204cc02d002a 0xb404c878306a6 0x2dc0264099802a)) (q (w 0x54016809901a7 0x16ec06880968133 0x541a9802d002a 0xa5c25586b481a3) (w 0x19cc124869f0f22 0x1cfc18082010a0a 0x25c09b80d10f1e 0x26400a802d0b76))))) (q (q (q (q (w 0x25e00a802d01a6 0xa7204cc5b90eb1 0x34604b802d02da 0x145441e856b065d) (w 0x34e068809702da 0xbd417b838506a1 0xd741da81d10cb6 0x168c1a281b10932)) (q (w 0x19e434d83070ed6 0x1d7c37a87570ed2 0x25444b440d7881a 0x15ac07188df060e) (w 0x6640b680d7009a 0x35e0038091032a 0x27406b80b703a9 0x13fc06880d30b76))) (q (q (w 0xb604b8015005a 0x13204bc5e506d1 0x1bcc13f40d19082 0x1d343eb80bc81a7) (w 0x1e945f58bc0817b 0x5402740d7802a 0x3a648780db01c7 0x3a206bc0d70f75)) (q (w 0x243c06d40e9805a 0x3a4016801c81df 0x1bf2078c0d101d3 0x644685832b10ca) (w 0x3c4684812501e7 0x1aa2074c0e9005a 0x136a07ac6c705fe 0x79402680c3080e)))) (q (q (w 0xb4487854d021e 0x30e016833f01d2 0x97c061802d009d 0x1bf2027c015005a) (w 0x642061c0f1005a 0x2ca07cc0f1005a 0x302059c20305de 0x1e1410a40c18bb2)) (q (w 0x2df4686803b0462 0x5b4480837702ee 0x17645da80c1080a 0x3c407c832b0a52) (w 0xbac01680e9009e 0xbfc10180c305da 0x3c406180f90166 0xee02780e9005a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,1761313),(5,1916975),(6,98967590600851),(7,128649974784033),(8,1035928528602734689),(9,1425454),(10,123),(14,1966310),(17,20273181354899336579809851037377101855),(18,1966127),(19,1085466478256726191),(21,563016480385073208),(22,136354945515551),(23,132503030833198),(24,1139532212229767201),(26,102815948431406),(27,1058448728111824942),(28,14362787926),(29,9150670557275232665631),(30,1134993977985957921),(31,549472143847866379),(32,76473708761182570264772640),(33,139103053217825),(34,562982392705581081),(35,1085460979356147758),(38,999534),(40,76473450479738993033724076),(41,1035927975759634457),(42,15704997998),(43,1058448727105191982),(44,614066017663796609089783709721),(45,1135043461243977848),(47,129208052695178),(49,8486511197880870289497),(50,74962292934971739143921679),(51,8486322008206633984042),(52,123155504037921),(53,1139547061341741281),(54,9335137991967364071457),(55,9150643509288452178040),(56,72846303838287613058605191),(59,6899870500373311791134),(64,1116941091938426902),(67,91812979466262),(68,132497191215135),(69,1139532212364083233),(70,1116995523670302840),(71,9298276008123997732896),(72,14362001441),(73,72846451389718905391685665),(74,1116978479159509025),(75,5302083631),(76,9150625515231645474874),(77,1013431425616298014),(78,12214255649),(79,1135043461646295151),(80,450657327019011344221692411935),(81,132503030603822),(82,614088081851533396103170089006),(83,1085462629361762350),(84,1040431573171953687),(85,139104395567159),(86,626470506329994801637519245342),(87,8523359635189951356974),(89,69518843001056066573656096),(91,16107036762),(92,1058449279075737739),(93,102816485187731),(94,131957100298294),(95,8633895950353030365215),(98,96768432914478),(99,132496385908767),(100,66498779238556251163148428),(101,623996741465608849280840949807),(102,626472622171607642554435485853),(104,16912957550),(105,9297996768450332516384),(107,1053965464550170650),(108,138550679814198),(109,139104396075234),(110,123707273224246),(113,1917158),(115,138554572243055),(116,136354475753503),(119,139104396075238),(120,136351924994079),(121,9298276032313522249820),(122,8892366595144202551320),(126,1008908581716049953),(129,8264929562377642434593),(130,118210050777247),(131,6641602578040793202721),(132,1080966172600033338),(136,1116978477548396571),(137,1135039063198007392),(138,9150233644883486933024),(139,702604426783162400),(140,138549069201438),(148,547234787217611050929297162374),(149,4612235521360111566877),(150,1080966173338058799),(156,563016479713714201),(165,123155503128600),(167,67706708906922568315240473),(169,1139547055636545569),(171,1116992768380895264),(175,1966314),(178,4612231004015917752375),(185,2028456387322359838346022978994186),(186,17594266632214),(187,17594266632206),(188,6457108054124959883286),(190,136904298438801),(191,1035951069262037025),(192,18278913408334342805398905806559264782),(198,12684034080),(200,126456320352314),(214,30239724167190),(216,4612235524108957999191),(217,136905372737693),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,67128488540723426890301970797761462306),(224,95117554827398),(225,99515601338502),(228,139103322218696),(234,110),(237,1116994974383554617),(240,132506252378321),(241,1058448728984494237),(244,1008923974476439630),(245,126449743486998),(246,8188125231),(247,6936818032266620067982),(249,1008908581581832225),(252,6936818038314202529935),(257,563016477834674208),(258,132505379938449),(262,544988887400505376),(263,544965794837422121),(264,9335137998007966294048),(265,139103322177693),(269,1085463729074856075),(270,1085496714558021798),(275,8671005642625087955083),(277,96217938968721),(278,1053937981860438154),(279,549472143847866410),(281,9298167906337227538462),(282,71032915140390865211629706),(285,132506252443863),(286,1117024664621424808),(290,132506252443860),(293,6715263409007521685530),(295,36874451373278203006558255),(305,98968060395688),(313,132506252443793),(318,1085496718316134573),(319,66524480462880),(325,810744701695393960),(331,14362820694),(332,123709823328401),(338,74960263689513350329745463),(339,100067639189650),(340,8892344040315849678878),(342,702640715096104976),(343,1135011021960085660),(345,1139531664017686696),(346,98967590625448),(347,83568923975735),(348,1013431426757615773),(349,123709890822301),(355,4026990624),(356,30239925518358),(357,1024110),(358,66524480471072),(360,68726859505755),(363,1117015862554853409),(364,5030607080068253756261225707790415),(365,68723235094557),(367,85772108693537),(368,8892393607397393236000),(371,72846082378269090373705758),(377,139103322177681),(379,1823976541990764550),(380,139104395993304),(383,132506251927705),(387,139103321661585),(388,1139539913442271385),(389,139104395993303),(390,139104932864145),(394,1139543212648005808),(396,15435948122),(402,1085494517279613073),(404,86871083008033),(406,563016479982182429),(407,901211),(414,8188158031),(416,123709554925713),(418,563008783400951839),(419,8855446048566722027553),(420,138554572505116),(423,65289816381322892860866696),(427,1116978477548183583),(428,15705358447),(429,4888645093211510583189242364878991),(431,128655075008566),(433,1085454381278830623),(434,1917038),(435,11878727712),(436,8187928623),(437,15436038191),(438,1085463728604979335),(439,8670811987840037240971),(442,837755302798901281),(446,87418624286753),(447,100067303481398),(448,72541415948642453518598255),(452,1022367149031120951),(455,8560329705973458714759),(456,8892371099301103132841),(460,16107126831),(462,138553498763357),(469,9335137998015349252265),(471,1085494515534741673),(481,247715023680618510),(486,131957100101662),(519,8671010148973494280327),(526,10671570967),(538,1139544862318485692),(539,409860555399421981),(543,86871620321313),(544,47834259308566),(548,1917051),(559,1085491219214344345),(577,76473708761182572614697112),(578,4612231004014105813047),(579,549489738181656650),(585,8855256894083166822423),(590,126456051916854),(591,1049465718582927530),(592,842273747041992855),(602,86871888756769),(604,30789479956497),(605,123155772538913),(606,9150404802557564420126),(607,1085463728135282833),(610,391843406298734606),(611,8633787862313242705946),(618,17594266599438),(619,129207784169611),(628,1917155),(630,68723436617776),(631,8188108850),(632,1139513522277163178),(633,76473450479738993235148974),(642,68723436609562),(644,544999333096513592),(654,32342566095827116572925966),(665,544985588529569814),(666,123708548259985),(672,8188182587),(686,100615985438855),(687,563016480384843805),(689,1135037413930401964),(703,91813180801079),(704,123154966626337),(707,1053969871657287846),(723,901179),(725,1139540460647653546),(736,9298275992724459372574),(738,1040449167706808343),(740,66528238829624),(746,463920795237343254),(749,770202957992124550),(751,48060594305462168882036760),(753,463901001343385614),(756,9298240006267967332527),(759,76171476765771085076086840),(761,132506252345520),(763,788217356501565579),(773,1058448728514551943),(777,4612167953620597448730),(782,86871888314401),(786,563013731203112989),(788,1116992773749678110),(789,544999332425162777),(792,9297708518831184076850),(793,128655343607866),(796,86871888822305),(799,1139535512979595432),(800,819742001720664094),(803,1753189),(804,118208171483271),(805,684613669787197518),(807,138548934721597),(810,842273197286178962),(811,1035908187906162790),(817,1116979579208007713),(820,1116972981198831736),(821,1053922586415644778),(823,1008908581313396769),(825,391843406298734618),(840,32439351377949),(842,684627416971264024),(863,131951596789784),(872,9298240006262598221958),(873,86871284777103),(889,138550948626493),(893,80273610948686),(894,136354877866095),(897,80273610948698),(899,1008886590141939808),(905,123155772473377),(922,131953543487632),(965,16108044399),(975,9150301219222755262584),(977,11677851755),(997,8264798946442770391065),(1000,8486511163792654278743),(1011,16108011631),(1020,14564114486),(1023,102266796097590),(1025,1058448728514674830),(1027,1080949679992578107),(1031,15704998011),(1034,391845606932799513),(1036,123155906691105),(1037,544983387627511833),(1038,7896026202252887867535),(1039,8375664084311025746090),(1040,15704383578),(1047,118208171557017),(1048,1139513522210095258),(1055,132506252411081),(1056,16912957563),(1060,707150362641645626),(1061,1134987379708313724),(1062,6862904954082770862138),(1077,131951999442974),(1080,87421510426771),(1081,102815008759955),(1082,842260551895662682),(1086,138553566240924),(1092,549489738181697562),(1098,126454441304094),(1099,128653464559646),(1103,1135035759427665981),(1104,70727473524130233870139408),(1117,1053965469784858720),(1135,86871082909729),(1141,1135043456143368222),(1143,8053899350),(1144,1117015867252736089),(1150,8633913992245169840270),(1152,15435948079),(1154,136349642858551),(1155,1040428282691272873),(1157,76171182131347189529133243),(1159,1884387),(1160,129207784136843),(1165,129207784038539),(1167,66524144861216),(1168,1139543212648317098),(1176,1859767),(1179,32439351566358),(1189,118210050646163),(1195,131951059410991),(1203,131953610055734),(1206,123155906789409),(1209,87421510361227),(1212,15101264077),(1213,1117016417008984216),(1214,15101296841),(1220,819738704729284624),(1224,4612235507613666000927),(1235,79170877267997),(1241,131955691233424),(1252,1040428282691068039),(1253,9298244509318174343337),(1257,846779546498138282),(1262,1058449279075868826),(1264,8633918497494601515146),(1265,562999985160208413),(1269,136351656902713),(1273,128653061906456),(1276,15101239504),(1285,1139543212648317132),(1287,1022419930287661190),(1290,132506252288153),(1302,842259452384034894),(1304,68727597654045),(1309,792729753094414482),(1310,16617195862012337906097615151594356742),(1312,16107036719),(1315,842269349062525062),(1318,842273197621723275),(1321,1139543212648267957),(1331,846779546028318867),(1334,100615985512595),(1337,100615985504398),(1341,128655075172406),(1349,1058448728716075162),(1353,1058448728715944075),(1358,102816485294234),(1359,129207784259722),(1364,102815008792718),(1374,139100771573917),(1376,98416425255046),(1379,788210208669253766),(1389,1117015863494377505),(1392,963870386017198219),(1400,824252750724522122),(1404,102815008792726),(1409,136355146301551),(1414,96217938968711),(1415,96217938993287),(1416,138554169589871),(1421,846779546095444138),(1429,103366643605651),(1456,788217355763310608),(1457,396364601467789337),(1467,1135030815652741276),(1474,1058470169796796554),(1477,8633913992795529773222),(1495,102265185591326),(1499,50033685356566),(1500,87421443252359),(1503,563017031415988284),(1514,100615985537171),(1515,14027415690),(1522,96217939026059),(1523,100615985512601),(1528,1116991675178483832),(1532,711654513434615946),(1533,711653962940539014),(1541,86871888846983),(1542,124806650757288),(1562,8264843986837359870045),(1569,549472143847866394),(1579,15704383535),(1584,85771571437601),(1585,544985588529815577),(1593,87421711753363),(1594,96217939001489),(1595,995412625906122888),(1597,87421711687819),(1600,4612235507615544877082),(1601,68723436617760),(1610,136351656296505),(1611,4501487489178877419546),(1613,563016477834666016),(1620,9298244509318241558704),(1623,3948067150369521066031),(1630,102266796204086),(1633,9298275991627162722397),(1647,131953677680751),(1649,9150598488137800417432),(1650,74962256266689966742110352),(1662,842273747645841542),(1669,138553901154415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb401d835901e1 0xec3f380f08077 0x1ec009403b805a 0x1ee2ba86bc809f) (w 0x1f9c063857501e9 0x3a40ea8195031e 0x1ac201dc03b005a 0x8e418a40c185fe)) (q (w 0x146279892100a2 0x30e3c1856b0f79 0x1d5a074c64b0f1d 0x15ac3c740f18212) (w 0x3c40ea40f98fc2 0x1e8c00788ba81e3 0x3e00787ba81ff 0x1eac3b189e30d8d))) (q (q (w 0x42e63986568213 0x132086c2d10ed5 0x259c026410f975e 0x47e1bf8012823b) (w 0x1f9203dc07b0d8d 0xaea090c6b11036 0x48e11d82b9107e 0xa60758029069d)) (q (w 0x4a092c2250025 0x934042412f83ce 0x4ce1338012810b 0x8b209bc2870025) (w 0x9bc009413d849a 0x5661118012827f 0x4a03fc07f0025 0xa14009407d80fa)))) (q (q (q (w 0x57647e801282b7 0x4a0b0c49f0025 0x29340094163958e 0x5ae483801282cf) (w 0x4a0b6cb0f0025 0x28ec009416f9636 0x5ee5c2801282e3 0x4a0c5c8030025)) (q (w 0x2d8400941938516 0x65e1158012832b 0x4a0cdca670025 0x93402841a3903e) (w 0x6ae12689e080a3 0x4a0dfc9c90025 0x31d400941c7864a 0x73e4ee8012839b))) (q (q (w 0x4a0e8ca8b0025 0xe4400941d38436 0x7761d7801283b3 0x4a03bc0770025) (w 0x9f40094027804e 0x79625f801283bf 0x4a0f3cbe50025 0x182c00941f18bd2)) (q (w 0x7de207801283eb 0x4a037c06f0025 0x874009408d811a 0x7f6523801283f7) (w 0x4a100c2350025 0x1c40094207844e 0x416082801280e3 0x4a052c0a50025))))) (q (q (q (q (w 0x40c00942158bee 0x85e5c580128207 0x337a0bcc1790025 0xdb40094219849a) (w 0x87658680128437 0x4a049c0930025 0x93407f421f8756 0x33612680cc81ff)) (q (w 0x242009c0650025 0x20740c24065800e 0x1d0a048c0070306 0x2254087422386be) (w 0x121436f410f8076 0x58a112c6ed0656 0x318463982278206 0x69c0a581e502da))) (q (q (w 0x8ae6398712834f 0x8b60b681e50e0e 0x132118cc830fc9 0x326c37642358dfa) (w 0x84c04584dc846f 0x48c17f84828117 0x3bc3f342398426 0x326c68540ef809a)) (q (w 0x54077804d0322 0x1c16085be81df 0x68433e40ef81de 0x3bc11a423b8d7a) (w 0xb8c40a40ef802a 0x19e442681cc846b 0x19bc0f981a902da 0x49c20e41a98eba)))) (q (q (q (w 0x9060c881d483e7 0x225418c89911a15 0x54120829b0a82 0x90600e890f01b6) (w 0x1d743ad81910219 0x43600e890f01b6 0x1af40b68c730df5 0x11434f424393c6)) (q (w 0x42a121c29b0486 0x114354410b82da 0x90c2ba81090216 0xa6c02683191a16) (w 0x243c00a80db021a 0xb041208207003a 0x52c171814e808b 0x19416081a7045a))) (q (q (w 0xb041208207008a 0x541b54045803a 0x1a7a022c0450213 0x3d42ba86bd05fe) (w 0xe411a831913c6 0xa6c06d8d0b0b6a 0x3bc16081d50322 0x1164878045003a)) (q (w 0x112077c5a701e1 0x21ac02640f58b72 0x1140168baf0217 0x45e1728116821b) (w 0x53e0f3816d0701 0x3a60748b630d3d 0x15ac35684930a65 0x2dc206814f01d2)))))) (q (q (q (q (q (w 0x3a62d382c101f2 0x15ac40384370d95 0x3a407c80b7022e 0xe408680f10b4e) (w 0x1baa074c2c101ea 0xdf406140f5844a 0x3a408681a90b4e 0x2edc06781968187)) (q (w 0x12ac4be844719ca 0x18ac35f41178426 0x53c05b8117013e 0xc426e40f981f2) (w 0x53208bc309060e 0x65c0e68ae1016a 0xd220a7c00705be 0x45c04f80e70c4a))) (q (q (w 0x3bc07c80b7029e 0xb0408680c301e2 0x27e0748065000e 0x190410182110dd9) (w 0x1aca05bc2c10dd6 0x1b405640c38d22 0x23ac2e4406d8156 0x24c228806d01cf)) (q (w 0x190437080b700ca 0x2b2036c2c10dd6 0x8dc05584ab043e 0x338a049c0c30dd6) (w 0x1c21f8405038e 0x2b417f82e6815b 0x190436b806d0126 0x11401682c10dd6)))) (q (q (q (w 0x5b4426406d813e 0x24e3ae82a5105e 0x1d7404985090071 0x24e16081db0ed2) (w 0x2104379812b0d75 0x8443b585a30126 0x24e04f875d0ed2 0x79c0b68c731095)) (q (w 0xe417282030242 0x2b616082110b72 0x114056821101a5 0x2b60368093013e) (w 0x12bc3d883891415 0x87c5f888ef14a6 0x19a205bc4ff0156 0x79c0b6879f10e2))) (q (q (w 0x2de05b8231120a 0x123c3d881111111 0x87c5f888ef14a6 0x30e2f284ff0156) (w 0x320c48281e50229 0x2dc06187e51986 0x11404980ad0f7e 0x176a049c06d013e)) (q (w 0x28c02381cd037e 0x79c0d3822d00d2 0x1c4c0f284ba808f 0x1140498047015b) (w 0xe2023c06d013e 0x48c3b5869b0272 0x27c160823905fe 0x27a049c769008e))))) (q (q (q (q (w 0xb3205bc7690422 0x76c04980b70de6 0x1eca05bc2c10ed2 0x24da060c0c118c6) (w 0x306060850503e6 0xe406082350d5d 0x8e417f812313d6 0x1ac06940c18582)) (q (w 0x1b402380b70182 0x278c3d840c3813e 0x30c366806b0fca 0x27c05b829b0182) (w 0x19e205bc04700da 0xdd435d81e50342 0x2dc036809f0126 0x60c10e85de8127))) (q (q (w 0x3060f380cf01aa 0xb0417f89eb126e 0x1b3c0d0868e8187 0x5944d386c081a7) (w 0x53c0f2809501a6 0x194049806b0186 0xb040368047016e 0x1b60968047813e)) (q (w 0x24e195824f09d9 0x540368a410b4d 0x844068406d808e 0x25603685a70ed2) (w 0x23e2bc82c1011d 0x23a04fc5790ead 0x25403680470422 0x11c04a85790f1e)))) (q (q (q (w 0x1d741be81d4811f 0x75c164409581fa 0x83c0de40b781c2 0x18ec09d815102a6) (w 0x82c05b800105ee 0x310c117803f035e 0x10442d084350646 0x13bc2cf83890b36)) (q (w 0xa6c03284ff0a52 0x11c02884e50bca 0xb4036808f012a 0x24c3e04001808a) (w 0x179417280f506fa 0x11c04a80010b4e 0x6022802d011e 0x4375837d0f7d))) (q (q (w 0x11401680950b4e 0x27c0ea4001811e 0xfe2d3802d808e 0x179417280930f21) (w 0x15e43c7806b0af2 0x1b4000802d007e 0x602285b3008e 0x43c5802d80aa)) (q (w 0x40c1158068807f 0x21c0ae404580fa 0x1140c38185019e 0x68436440478002) (w 0x18cc016406d8d12 0x225c016407d8002 0xd62043c0010076 0x85a047c02d0002))))))) (q (q (q (q (q (q (w 0x401f80ab0afe 0xb941b382e500fa 0x24e01680011606 0x4040f381e50e25) (w 0x2d40ae8021036a 0x1c0228187030a 0x416080870126 0x3045db4021807e)) (q (w 0xc2c22388210072 0x11616082ff0426 0xc1c23a80310489 0x13417c8045029e) (w 0x203c01080870126 0x8601f80010582 0x40108c570059 0xb5a010c08f0b66))) (q (q (w 0x11c172890503ca 0x101405185f28063 0x11e17f84b4808b 0xaa018c031007d) (w 0x1da40ed875d0132 0x23c01082c10ed6 0x320c1728b028057 0x4010c0211622)) (q (w 0x225a015c02b005a 0x401580ff0062 0x1f2015c03b005a 0x8601680010042) (w 0xc603685710475 0x1b634481a50d55 0x15c433e81a50d3d 0x11401882ff00da)))) (q (q (q (w 0x4016802b007e 0xb40008c570042 0x47c000c08f0b66 0x42dd86d48043) (w 0x16ec010402b8076 0xc60f686e4805b 0xee0008cbd0239 0xfe38185d50df5)) (q (w 0x1b629a809b0531 0xea03ec0fb0439 0x43a00ec01d0b76 0x424e402b8056) (w 0x21e0ea85b70077 0xae01585b30056 0xee000803b0ffd 0x72047c35900a9))) (q (q (w 0x44383409381b6 0x5b45ea879f0023 0x256076821517ce 0x2541ce80f301a1) (w 0x2cc685403b8076 0x210402681910dfa 0xac48780930076 0x144068403b811e)) (q (w 0xec480890f003a 0x144480805480a3 0xb4015403b8076 0x25c39f402d8076) (w 0x16ec01680010e76 0xb6437d402d8076 0x1f40f382970e06 0x7417f812317aa))))) (q (q (q (q (w 0x137201dc02d0056 0x17cc0f084750252 0xea028c0ed142a 0xb400080dd0b76) (w 0x36c1968d0a805b 0xd640c8831900f6 0x842dd801d121e 0x8601681d50056)) (q (w 0x843a885bb0df9 0x1cfa010c1d50002 0x8448085790b76 0x1a52010c00103aa) (w 0x89c0ca82ff034a 0x745ea81e702c6 0xac000809d00fa 0xac056801c805b))) (q (q (w 0xbc408d403b805a 0x53408380330162 0x14403f802f026e 0x3b45f38a1514e6) (w 0xb401d804505be 0x274015801d00fa 0x1f2a00ec0010042 0x1a40a5855d18f6)) (q (w 0x16ec084801c8057 0x60008021013a 0x21a00ec87d19c5 0xdaa000c0010b66) (w 0xc1400040218b76 0xbe1518000805b 0x2019c3330001 0x884000403b8662)))) (q (q (q (w 0x156114800080a3 0x203dc1250001 0x514000407d8292 0x21e0a0800080ff) (w 0x2047c1470001 0xc6c00040938286 0x25e18f8000812b 0x204cc31d0001)) (q (w 0xc84000409b8672 0xd601a8000813f 0x2055c1590001 0xcdc00040ad8622) (w 0x2ce19a80008163 0x212205ac8730001 0x21d4000402d805a 0x3065548000816f))) (q (q (w 0x2061c90b0001 0x5bc00040d182ce 0x3560bd800081a7 0x206ec18b0001) (w 0x2cac00040e19296 0x3b6418800081d3 0x2077c19b0001 0x28b400040f18346)) (q (w 0x3d6507800081e7 0x207cc1ab0001 0x73c00040fb93a6 0x406549800081fb) (w 0x2081c1d10001 0x16ac00041078942 0xde01b80008213 0x2086c36f0001)))))) (q (q (q (q (q (w 0x18fc00040b98172 0x4460f78000821f 0x208ac6550001 0x1dc000411789e2) (w 0x4760fc800080ef 0x208fc1f10001 0x7dc000412183ea 0x1be03780008247)) (q (w 0x2092ca9d0001 0x2af4000408d811a 0x4ae0fe80008253 0x2096c2010001) (w 0x2940004105820a 0x2be0578000814b 0x209ccaf90001 0x2ec000413b99fa))) (q (q (w 0x15e02b80008177 0x19a2000c1e30001 0x1ec08940118022 0x50648880d48227) (w 0x3d20a1c91f0da9 0x15a07acbf90242 0x243c06a81411236 0x8e228802281ab)) (q (w 0x3ba06ac0d501c5 0x12ea058c00d0162 0xfc32b402b8056 0x2dc61a8888807f) (w 0x23c03e8087024e 0x38e0a186ea816f 0x6600b801901b9 0x303408d815b087d)))) (q (q (q (w 0xec0aa80b301e2 0x114023843e8167 0x1b0415b82da808b 0x4fa023c32f0f66) (w 0x5e2077c17700c2 0x1ec0af40f185ca 0x111c04087f88237 0x5ac0ad86d28243)) (q (w 0x49402b80d50162 0x4ca058c11b022a 0x50e11f81338a1e 0x45409280fd001a) (w 0x35408d80b1023e 0x2c40ad816a8163 0x34408a80050106 0x2c608d80d500ae))) (q (q (w 0x34608b812504c5 0x1d12058c0b102bd 0x1d443a986b90abe 0x4de09b89ca8237) (w 0x3b42dc81d90569 0x2fc39f40ed806a 0xd143d840bf8ea6 0x9fc3f287dd0f1e)) (q (w 0x26419184bd017e 0x2c403d84e901da 0x2843a1409981aa 0x1b543a687530e7e) (w 0x1ecc01187c08143 0x112438d87cf0dda 0x78402e80c88047 0x27ac13982e107f2))))) (q (q (q (q (w 0xe3a02ec2ff0576 0x37c07840c98a36 0x3b410686e081db 0x1bac00984c481e3) (w 0x3240e4822301e2 0xbc247812b025e 0xe40ec82b50566 0xd405880d50b72)) (q (w 0x4e04c807b09d2 0x3b611980ed017d 0x1740b483d30ac5 0x2b405580ed0576) (w 0x4bc064821b0562 0x4ac2dc803900b6 0x13a409b82b5005e 0x26401a80d50162))) (q (q (w 0x193a017c07b0026 0x28413f889f067a 0x1124009805b005e 0x2ec15a401380f6) (w 0x28c0df81d90256 0x1c022896d1032 0x1ec01a84e90026 0x27a009c0b101aa)) (q (w 0x9fc08d402f81a2 0x7ec2a8835b12da 0xc8c13180270002 0x15c08180fd024a) (w 0x2c40ee802f00de 0x2efa000c01301aa 0x1bb447586b30936 0x4c04f40578dbe)))) (q (q (q (w 0x9c0b08ca880bb 0x7740178097024a 0xbe2dc80d4804f 0x17406a8013004d) (w 0x2f2000c0b10002 0x16e401c83cd0ce6 0x4e000812701aa 0x22c06b402780f6)) (q (w 0x37c0ce8081088e 0x1760328127098e 0x123c46f88a10651 0x44c1a484dd0682) (w 0x6740cc818f088e 0x17426380df0102 0x49c0138065013a 0x9e03d80010892))) (q (q (w 0x1be0ba832f0b89 0xe4037867314f5 0x1ec06a85b9024e 0x16e401c84c70002) (w 0x4224812701aa 0x19cc05f406f80f6 0x18a428486e080f7 0x16c01185a300f6)) (q (w 0x28c0df812a8047 0x1144b688190126 0x406a802700de 0x1b4404d80fa804f) (w 0x16e049807f0386 0x5ac0ad8bfb006d 0x1be28780dc806f 0x504087807b823a)))))))) (q (q (q (q (q (q (q (w 0x4013803700b6 0x143c077403781aa 0x54093832300ae 0x4013805b0282) (w 0x16c03d803701aa 0x40a0802701aa 0x26c39a80fa806f 0x13413f896680af)) (q (w 0x5dc2e0407b8646 0x15c03d8095052a 0x18404685b90072 0x4bc6058171027e) (w 0x5401b80050246 0x9c000812701aa 0x42460640138026 0x58a01bc9210a9a))) (q (q (w 0x45c01b40578106 0x9c0998140806f 0x1ba03dc0d50002 0x50403d80a317f6) (w 0x1be00980d50002 0x25414a80150c61 0x16e460680390076 0x302c09f81fb011a)) (q (w 0x139401b806f025e 0x4c0ee80010282 0x64a01bc0d5004e 0x38a019c0d30066) (w 0x9c405180390496 0x49c08b80330b72 0x9c00981dd0002 0x225c023403381aa)))) (q (q (q (w 0xe401184c50552 0x24c36980a1005e 0x49c062817100c2 0xdc00980270002) (w 0x184c36640238066 0x1f943ee87b10f1e 0x3ba017c0a1123e 0x24c03f8057025e)) (q (w 0x9c405180e3005e 0x4c01b80330046 0x9c000812701aa 0x1cd405980fa8027) (w 0x5c409680f50032 0x24c03f805b0282 0x6c430e401981aa 0xf41ab84e50bb2))) (q (q (w 0x12d41838077023e 0x400c896d0c72 0x660098065004e 0xb40798c970cd5) (w 0x1124093809300fe 0xf4640861c8047 0x19409380230692 0x8f2011c44900ba)) (q (w 0x13c2c3881903fe 0x4bc0b8813f003e 0x35400c8023000a 0x4c04e80270002) (w 0x660228818800b 0x25b4051809302e1 0x4c00280450032 0x3542dd80270002))))) (q (q (q (q (w 0x162d980d48003 0x606a85b30001 0x406a80350149 0x47c0a180fa8027) (w 0x4c08280af022e 0x4e0af80d50002 0x35400981cb0149 0x4e06a85b30002)) (q (w 0x6608281df015d 0x168c31580b513e5 0x641b28a7b1622 0x29c04681170072) (w 0x70408280af006a 0x7140e9800500e2 0x41406a80af0396 0x3542dd80130002))) (q (q (w 0x1600a836b0003 0x1352009c00b0001 0xda402040198152 0x16cc00980150002) (w 0xe64000401f800a 0x7e00f8023802a 0x12013c5b30009 0x7c08c40198032)) (q (w 0x400c86db0af2 0x7c16587908033 0xb600c800100e6 0x9c016825102ad) (w 0x66000801900e6 0x1bb436d85d906d1 0x6600f80010032 0x439f857901b1)))) (q (q (q (w 0x142dd801f0032 0x6041e084868033 0x7e1c28173147a 0x2b6c331845f06ad) (w 0x7c20c844b040a 0x4d422086470b66 0xf0c2068bb70262 0x1cc0d680150112)) (q (w 0x8c1b180c70af2 0x27406f80070002 0x16ec002801900ca 0x8c1978088800b) (w 0x6400080051202 0x641a38000800b 0x26c066401f802a 0x18a402680ff01ce))) (q (q (w 0x542d986eb08a2 0x19400f896d0002 0x16ec00286e10032 0x5400280010062) (w 0x18e403684b4803f 0x1bac02c8692804f 0x54002810a805b 0x10c01686ec805f)) (q (w 0x6cc17f843f04e6 0x19400f802f004e 0x452002c0050032 0x6c0424019836e) (w 0x4f200fc1850306 0x3e408a82a70396 0x25cc05a8018804f 0x6c09487130976)))))) (q (q (q (q (q (w 0xb60028183030a 0x1c4c25d8bb9016d 0xbe0328087002a 0x62008c5bb0021) (w 0x32a018c005021a 0x36a019c03911e2 0x27ac0c640359262 0x17ba01bc0e501d2)) (q (w 0x1e3c39f8c950422 0x1dfc22885bb0b66 0x315c2d9878f0b72 0x15e43c189010046) (w 0xc2011c00103aa 0xca01dc00501c2 0x40168031016a 0x60c0c2801b000e))) (q (q (w 0xf600285b30046 0xf2020c07500d1 0x178c3e8403d8b76 0x27405a814b00a6) (w 0x27c1048af1036e 0xf448784d71582 0x6c03080650002 0x140118183030a)) (q (w 0x10e0248114807b 0x16cc01980e50032 0x6140c1801b005a 0x40028023000e) (w 0x16cc02080108033 0x6c00c8a6d17ce 0x140118183030a 0x160428e817e8023)))) (q (q (q (w 0x32bc0f4401980ca 0x25cc01f80b500c6 0x194003809d0032 0x61400d8061019e) (w 0x2f9c01540198306 0x440f5801914da 0x60c067803d001e 0x8c03280050002)) (q (w 0x3e0118005005e 0x9a008c0790309 0x16f401d40198086 0xc3409082f28047) (w 0x3c0c180cf0072 0x16cc00e4027800a 0x7545208901080a 0x8c0078001004e))) (q (q (w 0x19c06d89568047 0xb343c7402b921e 0x15e448085b3192a 0x214088832303aa) (w 0x4018810d0046 0x2bc404f4023800a 0x144b981830276 0xd410c804c805b)) (q (w 0x27a017c0150002 0x622019c13b036e 0x91c29f804b020e 0x15408080b9055e) (w 0xbe002802f0066 0x2407b80850311 0x4011802d005e 0x5f401b4009800a))))) (q (q (q (q (w 0x4018810d010a 0x3c00281390182 0x15408340238012 0x8c5ea8033005f) (w 0x4c00280090272 0xb1c156868e8013 0x9dc4c440238972 0x2019c0670046)) (q (w 0x240088003003e 0xc400c4003800a 0x61405a818301d6 0x26000800517ce) (w 0x67c36340038006 0x5f42d985e30d52 0x27400480610002 0x2b0404f8209005a))) (q (q (w 0x61400d800f12e6 0x4600280030306 0x6c0168007004d 0x140018183030a) (w 0x3405d801c8033 0xe6420285f3051a 0x1440088019002a 0x4016809f0122)) (q (w 0x25cc5608009000e 0x60c0c2801b001e 0x2b0407c80050006 0x61400d800112e6) (w 0x432001c0050306 0x6c0008085005e 0x140018183030a 0xd0c04a40038026)))) (q (q (q (w 0x6e40e081b70386 0xc047808700fa 0x2f5c0614007800a 0x111c2708979080a) (w 0x61c01c80cf03d6 0x1c2ae80790c92 0x1f42d9830d121e 0x26002800f0006)) (q (w 0x1f40dd81b7153d 0x360028003011e 0x3c000806b0049 0x25ec4fc84b28023) (w 0x441cc8273080a 0x21c000800d0c92 0x140078003002a 0x16cc02f40138012))) (q (q (w 0x66002800300fa 0x6410485b70055 0xca00cc5b30002 0x243c03e8a9f0412) (w 0xb7c00c80010b66 0x4c0028003010e 0x46008801b8b6e 0x1e3c3c88a310f01)) (q (w 0x27ac011401d8d7a 0x44010808705be 0x5400080130036 0x400580050006) (w 0x2600480188023 0x3ac0c3801718ed 0x1374004800716ee 0x44001808708fa))))))) (q (q (w 0x1022003c00f000a 0x138400689b30052 0xc1c18482f912f2 0x44001808f010e) (w 0x72004c00f000a 0x1c00481d50af2 0x1400180870002 0x10016)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h32 h57 h80 h95 h96 h97 h103 h109 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have good : Claims4 f s2520130 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1010 82),Z2055,(R (R Z3227 u125 125) u128 128)⟩,⟨Z343,Z1211,Z2270,(R Z3908 u109 109)⟩,⟨Z562,(R Z1445 u96 96),Z2607,(R Z3997 u109 109)⟩,⟨(R (R Z772 u80 80) u111 111),Z1754,Z2869,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1058,(R u98 Z2145 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R Z401 u80 80),Z1262,Z2345,Z3929⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),Z2691,Z4018⟩,⟨(R u32 Z791 32),(R u98 Z1836 98),Z2965,Z4122⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1114 82),(R (R Z2196 u59 59) u171 171),Z3495⟩,⟨Z488,Z1341,(R u63 Z2398 63),(R Z3951 u109 109)⟩,⟨Z647,(R Z1548 u96 96),(R (R Z2752 u119 119) u125 125),Z4039⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z3071,Z4140⟩⟩,⟨⟨Z300,Z1161,Z2250,Z3810⟩,⟨Z532,(R u32 Z1399 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3972⟩,⟨(R Z718 u80 80),(R (R u32 Z1630 32) u160 160),Z2802,Z4058⟩,⟨Z951,(R Z1982 u167 167),(R u63 (R u57 Z3135 57) 63),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1023,(R Z2060 u103 103),(R u63 Z3235 63)⟩,⟨(R Z351 u103 103),Z1218,(R Z2299 u173 173),Z3913⟩,⟨Z584,(R Z1469 u157 157),(R u123 Z2622 123),Z4003⟩,⟨(R (R Z776 u95 95) u111 111),Z1770,(R (R Z2906 u119 119) u128 128),(R Z4108 u103 103)⟩⟩,⟨⟨Z176,Z1069,(R u98 Z2154 98),(R u63 Z3272 63)⟩,⟨Z406,Z1288,Z2370,Z3934⟩,⟨Z621,(R u32 Z1503 32),Z2700,(R Z4024 u109 109)⟩,⟨(R u32 Z797 32),(R u98 Z1840 98),Z3003,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1121 82),Z2224,Z3613⟩,⟨Z504,(R (R Z1367 u59 59) u155 155),Z2435,Z3956⟩,⟨Z658,(R u63 (R u32 Z1562 32) 63),Z2776,Z4043⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R (R Z3094 u59 59) u188 188),Z4146⟩⟩,⟨⟨Z314,(R Z1178 u119 119),Z2255,Z3866⟩,⟨Z542,Z1404,Z2511,Z3977⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R u63 Z2811 63),Z4063⟩,⟨Z964,Z2013,(R u63 Z3139 63),Z964⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1038,(R u57 Z2080 57),(R u63 Z3240 63)⟩,⟨(R Z377 u136 136),(R Z1230 u96 96),Z2330,Z3918⟩,⟨Z599,Z1478,(R Z2643 u119 119),Z4007⟩,⟨Z781,(R (R Z1794 u97 97) u103 103),(R Z2911 u128 128),(R Z4113 u103 103)⟩⟩,⟨⟨Z187,(R u18 Z1077 18),(R u98 Z2161 98),Z3318⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),(R Z2377 u109 109),Z3939⟩,⟨Z631,Z1532,(R Z2721 u181 181),Z4028⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,(R Z3015 u121 121),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1139,Z2229,Z3639⟩,⟨Z518,Z1375,(R Z2458 u176 176),Z3962⟩,⟨Z671,(R u63 Z1569 63),Z2783,Z4048⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),(R u123 Z3105 123),Z4152⟩⟩,⟨⟨Z319,Z1182,Z2259,Z3897⟩,⟨Z546,Z1423,(R u34 (R u18 Z2557 18) 34),Z3982⟩,⟨Z729,(R u98 Z1735 98),(R u63 Z2820 63),(R Z4083 u109 109)⟩,⟨(R u18 Z984 18),Z2021,(R Z3199 u190 190),(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1051,Z2117,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z389,Z1247,Z2337,Z3923⟩,⟨Z611,(R Z1494 u95 95),Z2678,Z4014⟩,⟨(R u32 Z785 32),(R u34 Z1810 34),(R (R (R u57 Z2933 57) u59 59) u185 185),Z4117⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1103 82),Z2174,Z3422⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),(R u63 Z2390 63),Z3944⟩,⟨Z637,Z1536,(R (R Z2747 u119 119) u125 125),Z4033⟩,⟨(R u82 (R u65 Z864 65) 82),Z1888,(R u127 (R u123 Z3061 123) 127),Z4135⟩⟩,⟨⟨Z287,(R Z1154 u151 151),Z2233,Z3765⟩,⟨Z525,(R u123 Z1383 123),Z2472,Z3967⟩,⟨Z705,(R u32 Z1607 32),Z2794,Z4054⟩,⟨Z935,Z1968,(R u63 (R u57 Z3125 57) 63),Z4157⟩⟩,⟨⟨Z331,(R u32 Z1191 32),Z2266,Z3902⟩,⟨Z551,Z1436,(R u98 (R u82 Z2583 82) 98),Z3991⟩,⟨(R Z749 u143 143),(R u98 Z1740 98),(R u63 Z2826 63),Z4095⟩,⟨(R u82 Z1000 82),Z2051,Z3223,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1011 82),Z2056,(R Z3229 u128 128)⟩,⟨(R Z348 u103 103),Z1212,Z2273,Z3909⟩,⟨Z564,(R Z1446 u96 96),(R (R Z2615 u59 59) u179 179),(R Z3998 u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1763,Z2897,(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),Z1063,(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨(R Z403 u80 80),Z1267,Z2367,(R Z3930 u109 109)⟩,⟨(R Z616 u80 80),Z1500,Z2692,Z4020⟩,⟨(R u32 Z793 32),(R u98 Z1837 98),(R u57 Z2966 57),Z4123⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1115 82),(R u123 Z2206 123),Z3517⟩,⟨Z489,(R (R Z1363 u59 59) u155 155),(R u63 Z2399 63),Z3952⟩,⟨Z650,(R Z1552 u96 96),Z2753,(R Z4040 u109 109)⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3085,Z4142⟩⟩,⟨⟨Z308,Z1167,Z2252,Z3813⟩,⟨Z536,(R u32 Z1400 32),(R (R Z2487 u80 80) u128 128),Z3974⟩,⟨(R Z719 u80 80),(R (R u32 Z1631 32) u160 160),Z2804,Z4059⟩,⟨Z960,(R Z1983 u167 167),(R u63 (R u57 Z3136 57) 63),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1025,Z2064,(R u63 Z3236 63)⟩,⟨(R Z352 u103 103),Z1224,(R Z2300 u173 173),Z3914⟩,⟨Z593,(R Z1470 u157 157),Z2624,Z4004⟩,⟨Z778,Z1780,(R (R Z2907 u119 119) u128 128),(R Z4109 u103 103)⟩⟩,⟨⟨Z184,Z1070,(R u98 Z2157 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),Z2371,Z3935⟩,⟨Z622,(R u32 Z1504 32),Z2701,Z4025⟩,⟨Z830,(R u98 Z1841 98),Z3004,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1126,Z2226,Z3632⟩,⟨(R Z509 u66 66),Z1369,Z2446,Z3957⟩,⟨(R Z666 u109 109),(R u63 (R u32 Z1563 32) 63),Z2779,Z4044⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),(R (R Z3096 u59 59) u188 188),Z4149⟩⟩,⟨⟨Z315,(R (R Z1179 u95 95) u119 119),Z2256,Z3868⟩,⟨Z543,(R u32 Z1407 32),(R (R Z2538 u97 97) u121 121),Z3979⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1668 1) 34),(R u63 Z2814 63),Z4064⟩,⟨Z965,Z2016,(R u63 Z3140 63),Z965⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1043,(R u57 Z2083 57),(R u63 Z3244 63)⟩,⟨(R Z378 u136 136),(R Z1234 u96 96),Z2331,Z3919⟩,⟨Z600,Z1479,Z2647,Z4008⟩,⟨Z782,(R (R Z1795 u97 97) u103 103),(R u57 Z2920 57),(R Z4114 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1081 18),(R u98 Z2163 98),Z3321⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R Z2380 u109 109),Z3940⟩,⟨Z632,Z1533,(R Z2722 u181 181),Z4029⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,(R u127 (R u123 Z3049 123) 127),(R Z4132 u109 109)⟩⟩,⟨⟨Z275,Z1141,Z2230,Z3641⟩,⟨Z519,(R u123 Z1376 123),(R Z2459 u176 176),Z3963⟩,⟨Z702,(R u63 Z1571 63),Z2787,Z4049⟩,⟨Z917,(R u98 Z1950 98),Z3111,Z4153⟩⟩,⟨⟨Z320,(R u32 Z1184 32),Z2261,Z3899⟩,⟨Z547,Z1428,(R u34 (R u18 Z2560 18) 34),Z3984⟩,⟨Z735,(R u98 Z1736 98),(R u63 Z2821 63),Z4085⟩,⟨(R u18 Z985 18),Z2025,(R Z3200 u190 190),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1052,(R u34 Z2119 34),(R u63 Z3265 63)⟩,⟨Z391,(R u57 Z1248 57),Z2339,Z3924⟩,⟨(R Z612 u80 80),(R (R Z1495 u95 95) u125 125),Z2679,Z4015⟩,⟨Z786,(R u98 Z1826 98),(R (R (R u57 Z2934 57) u59 59) u185 185),Z4118⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1107 82),(R (R Z2191 u59 59) u171 171),Z3445⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),(R u63 Z2392 63),Z3945⟩,⟨Z640,Z1545,(R (R Z2748 u119 119) u125 125),Z4034⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u127 (R u123 Z3062 123) 127),Z4136⟩⟩,⟨⟨Z288,(R Z1155 u151 151),Z2235,Z3773⟩,⟨Z529,(R Z1388 u95 95),(R (R Z2482 u111 111) u128 128),(R Z3969 u103 103)⟩,⟨Z706,(R (R u32 Z1627 32) u160 160),Z2799,(R Z4055 u109 109)⟩,⟨Z948,Z1971,(R u63 Z3126 63),Z4158⟩⟩,⟨⟨Z332,(R u32 Z1199 32),Z2267,Z3904⟩,⟨Z555,Z1440,(R u98 (R u82 Z2586 82) 98),(R Z3994 u103 103)⟩,⟨(R Z750 u143 143),(R u98 Z1742 98),Z2859,Z4099⟩,⟨(R u82 Z1007 82),Z2052,(R (R Z3224 u125 125) u128 128),(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1012 82),Z2057,(R u63 Z3232 63)⟩,⟨(R Z349 u103 103),Z1214,Z2283,Z3911⟩,⟨Z565,Z1447,(R (R Z2616 u59 59) u179 179),Z3999⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1764,Z2898,(R Z4106 u103 103)⟩⟩,⟨⟨Z172,Z1064,(R u98 Z2151 98),(R u63 Z3270 63)⟩,⟨(R Z404 u80 80),Z1273,Z2368,Z3931⟩,⟨(R Z617 u80 80),(R u32 Z1501 32),Z2697,(R Z4022 u103 103)⟩,⟨(R u32 Z794 32),(R u98 Z1838 98),(R u57 Z2969 57),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1119 82),(R Z2218 u111 111),Z3521⟩,⟨Z497,(R (R Z1364 u59 59) u155 155),(R u63 Z2401 63),Z3954⟩,⟨Z652,(R u63 (R u32 Z1557 32) 63),Z2755,Z4041⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R (R Z3092 u59 59) u188 188),Z4143⟩⟩,⟨⟨Z309,(R Z1176 u95 95),Z2253,Z3849⟩,⟨Z539,(R u32 Z1401 32),Z2488,Z3975⟩,⟨(R Z720 u80 80),(R (R u32 Z1632 32) u160 160),Z2805,Z4060⟩,⟨Z961,(R Z1984 u167 167),(R u63 (R u57 Z3137 57) 63),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1032,(R u57 Z2076 57),(R u63 Z3238 63)⟩,⟨Z353,Z1227,(R Z2302 u173 173),Z3916⟩,⟨Z594,(R Z1471 u157 157),(R u123 Z2629 123),Z4005⟩,⟨Z779,Z1781,(R (R Z2909 u119 119) u128 128),(R Z4110 u103 103)⟩⟩,⟨⟨Z185,Z1072,(R u98 Z2158 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u1 Z421 1),(R u82 Z1316 82),Z2374,Z3936⟩,⟨Z625,Z1510,Z2713,Z4026⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z3010,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1129,Z2227,Z3633⟩,⟨(R Z510 u66 66),Z1370,Z2448,Z3959⟩,⟨(R Z669 u109 109),(R u63 Z1566 63),Z2781,Z4045⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),(R u123 Z3099 123),Z4150⟩⟩,⟨⟨Z317,(R (R Z1180 u95 95) u119 119),Z2257,Z3895⟩,⟨Z544,(R u32 Z1412 32),(R (R Z2539 u97 97) u121 121),Z3980⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R u63 Z2815 63),(R Z4079 u103 103)⟩,⟨Z967,Z2019,Z3177,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1046,Z2094,(R u63 Z3245 63)⟩,⟨Z383,Z1235,Z2332,Z3921⟩,⟨Z601,Z1481,Z2652,Z4010⟩,⟨(R u32 Z783 32),Z1799,(R u57 Z2922 57),Z4115⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1093 18),Z2166,Z3325⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R u63 Z2385 63),Z3942⟩,⟨Z633,Z1534,(R Z2724 u181 181),Z4030⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,(R u127 (R u123 Z3050 123) 127),Z4133⟩⟩,⟨⟨Z277,(R Z1151 u151 151),Z2231,Z3644⟩,⟨Z522,Z1381,(R Z2460 u176 176),Z3964⟩,⟨Z703,(R u63 Z1572 63),Z2788,Z4051⟩,⟨Z922,Z1959,Z3113,Z4154⟩⟩,⟨⟨Z328,(R u32 Z1187 32),Z2262,Z3900⟩,⟨Z548,Z1429,(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨(R Z747 u143 143),(R u98 Z1737 98),(R u63 Z2823 63),Z4091⟩,⟨(R u82 Z997 82),Z2028,(R Z3201 u190 190),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1053,(R u34 Z2125 34),(R u63 Z3266 63)⟩,⟨Z395,(R u57 Z1254 57),Z2341,Z3926⟩,⟨(R Z613 u80 80),(R (R Z1496 u95 95) u125 125),Z2680,Z4016⟩,⟨(R u32 Z787 32),(R u98 Z1827 98),(R (R (R u57 Z2935 57) u59 59) u185 185),Z4119⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1109 82),(R (R Z2193 u59 59) u171 171),Z3488⟩,⟨Z455,(R u82 Z1332 82),(R u63 Z2394 63),(R Z3949 u103 103)⟩,⟨Z645,Z1546,(R Z2749 u119 119),Z4036⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R u127 (R u123 Z3063 123) 127),Z4137⟩⟩,⟨⟨(R Z296 u66 66),Z1156,Z2240,Z3774⟩,⟨Z530,Z1394,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3970⟩,⟨Z707,(R (R u32 Z1628 32) u160 160),Z2800,Z4056⟩,⟨Z949,Z1974,(R u63 Z3127 63),Z4160⟩⟩,⟨⟨Z334,(R u32 Z1200 32),Z2268,(R Z3906 u103 103)⟩,⟨Z556,(R Z1442 u96 96),(R u98 (R u82 Z2587 82) 98),Z3995⟩,⟨Z761,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2862,Z4101⟩,⟨(R u82 Z1008 82),Z2053,(R (R Z3225 u125 125) u128 128),(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1021,(R Z2059 u103 103),(R u63 Z3234 63)⟩,⟨(R Z350 u103 103),Z1215,(R Z2297 u173 173),Z3912⟩,⟨Z572,Z1452,(R (R Z2620 u59 59) u179 179),Z4000⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1765,Z2901,(R Z4107 u103 103)⟩⟩,⟨⟨Z175,Z1065,(R u98 Z2152 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R Z405 u80 80),(R Z1285 u121 121),Z2369,Z3933⟩,⟨Z618,(R u32 Z1502 32),Z2699,Z4023⟩,⟨(R u32 Z796 32),(R u98 Z1839 98),Z2991,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1120 82),Z2223,Z3561⟩,⟨Z498,(R (R Z1366 u59 59) u155 155),(R u63 Z2402 63),Z3955⟩,⟨Z656,(R u63 (R u32 Z1560 32) 63),Z2767,Z4042⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R (R Z3093 u59 59) u188 188),Z4144⟩⟩,⟨⟨Z310,(R (R Z1177 u95 95) u119 119),Z2254,Z3854⟩,⟨Z541,Z1403,(R u57 Z2499 57),Z3976⟩,⟨(R Z721 u80 80),(R u34 (R u1 Z1663 1) 34),(R u63 Z2808 63),Z4061⟩,⟨Z962,Z2011,(R u63 Z3138 63),Z962⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1037,Z2077,(R u63 Z3239 63)⟩,⟨Z362,(R Z1229 u96 96),Z2329,Z3917⟩,⟨Z595,(R Z1473 u157 157),(R u123 Z2635 123),Z4006⟩,⟨(R u32 Z780 32),Z1782,(R (R Z2910 u119 119) u128 128),(R Z4112 u103 103)⟩⟩,⟨⟨Z186,Z1074,(R u98 Z2160 98),Z3317⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),Z2375,Z3938⟩,⟨Z628,(R u32 Z1516 32),Z2719,Z4027⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R Z3013 u121 121),(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1130,Z2228,Z3635⟩,⟨Z512,(R u123 Z1371 123),(R Z2456 u176 176),Z3960⟩,⟨(R Z670 u109 109),(R u63 Z1568 63),Z2782,Z4046⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),(R u123 Z3100 123),Z4151⟩⟩,⟨⟨Z318,(R (R Z1181 u95 95) u119 119),Z2258,Z3896⟩,⟨Z545,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3981⟩,⟨Z725,(R u34 (R Z1729 u2 2) 34),(R u63 Z2817 63),Z4081⟩,⟨(R u18 Z972 18),Z2020,(R Z3198 u190 190),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1048,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3246 63)⟩,⟨Z386,Z1236,Z2333,Z3922⟩,⟨Z607,Z1490,Z2670,Z4013⟩,⟨Z784,(R u34 Z1800 34),(R u57 Z2930 57),Z4116⟩⟩,⟨⟨Z194,(R u18 Z1094 18),Z2170,Z3327⟩,⟨(R u65 Z446 65),(R u82 Z1328 82),(R u63 Z2388 63),Z3943⟩,⟨Z634,Z1535,(R Z2726 u181 181),Z4032⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,(R u127 (R u123 Z3051 123) 127),Z4134⟩⟩,⟨⟨Z282,(R Z1153 u151 151),Z2232,Z3756⟩,⟨Z524,(R u123 Z1382 123),(R Z2461 u176 176),Z3965⟩,⟨Z704,(R u63 Z1573 63),Z2793,(R Z4053 u103 103)⟩,⟨Z934,Z1961,(R Z3123 u128 128),Z4156⟩⟩,⟨⟨Z329,(R u32 Z1190 32),Z2265,Z3901⟩,⟨Z550,Z1430,(R u98 (R u82 Z2577 82) 98),Z3986⟩,⟨(R Z748 u143 143),(R u98 Z1739 98),(R u63 Z2824 63),Z4093⟩,⟨(R u82 Z998 82),Z2031,Z3220,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1057,(R u34 Z2134 34),(R u63 Z3267 63)⟩,⟨(R Z400 u80 80),Z1256,Z2343,(R Z3928 u103 103)⟩,⟨(R Z614 u80 80),(R (R Z1497 u95 95) u125 125),Z2690,Z4017⟩,⟨(R u32 Z789 32),(R u98 Z1829 98),(R (R (R u57 Z2938 57) u59 59) u185 185),Z4120⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),(R (R Z2195 u59 59) u171 171),Z3491⟩,⟨Z486,(R u82 Z1334 82),(R u63 Z2396 63),Z3950⟩,⟨Z646,(R Z1547 u96 96),(R (R Z2750 u119 119) u125 125),(R Z4038 u103 103)⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),(R u123 (R Z3068 u121 121) 123),Z4139⟩⟩,⟨⟨(R Z298 u66 66),Z1158,Z2242,Z3794⟩,⟨Z531,(R u32 Z1395 32),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3971 u109 109)⟩,⟨Z715,(R (R u32 Z1629 32) u160 160),Z2801,Z4057⟩,⟨Z950,(R Z1979 u167 167),(R u63 Z3128 63),Z4161⟩⟩,⟨⟨Z340,(R u32 Z1202 32),Z2269,Z3907⟩,⟨Z557,(R Z1443 u96 96),Z2594,Z3996⟩,⟨(R (R Z771 u80 80) u95 95),Z1751,Z2866,(R Z4103 u103 103)⟩,⟨(R u82 Z1009 82),Z2054,(R (R Z3226 u125 125) u128 128),(R u82 Z1009 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
