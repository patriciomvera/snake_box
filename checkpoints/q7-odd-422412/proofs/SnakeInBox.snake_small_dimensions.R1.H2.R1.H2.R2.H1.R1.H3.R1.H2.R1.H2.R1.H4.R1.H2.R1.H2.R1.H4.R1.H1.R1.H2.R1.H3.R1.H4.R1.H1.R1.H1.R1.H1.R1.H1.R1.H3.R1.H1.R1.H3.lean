import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2569224 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1417357) (lf 16174948557) (lf 3129472)) (node (lf 1319049) (lf 12685058197) (lf 66526426882073) (lf 3391803)) (node (lf 6107144219) (lf 1414163272302936090) (lf 1612345848116068390) (lf 3539315)) (node (lf 30239724199943) (lf 118210990497927) (lf 17248952557) (lf 136355146301546))) (node (node (lf 11208417415) (lf 16174669997) (lf 133605361361107) (lf 3162371)) (node (lf 14161436819) (lf 101167352135846) (lf 51133398278171) (lf 3244363)) (node (lf 981870491076804746) (lf 35738222026781) (lf 66528037642281) (lf 3506559)) (node (lf 1035923583082487942) (lf 15638077641) (lf 1126034063570518194) (lf 1035923583082487942))) (node (node (lf 10403029131) (lf 32439284441139) (lf 14832836821) (lf 3277077)) (node (lf 5838659603) (lf 66524279119897) (lf 9224371956933029675162) (lf 3342681)) (node (lf 8117288054694580748428) (lf 864795044787683500) (lf 59930564976683) (lf 117659958689846)) (node (lf 58827026571307) (lf 119860459298954) (lf 136355885252788) (lf 58827026571307))) (node (node (lf 13758603405) (lf 133603213598867) (lf 119311441748119) (lf 3309863)) (node (lf 31338296188951) (lf 136902151184565) (lf 121510263619740) (lf 3178857)) (node (lf 4362346521) (lf 1153027620096901280) (lf 7315742765) (lf 131954281152576)) (node (lf 129204361715851) (lf 14027432077) (lf 1153058410180837560) (lf 129204361715851)))) (node (node (node (lf 9799024774) (lf 15906218125) (lf 50033618231379) (lf 17181917406)) (node (lf 1812127763) (lf 1499191) (lf 136903762043093) (lf 3350935)) (node (lf 3959644171) (lf 102816351084699) (lf 127008828350631) (lf 3424633)) (node (lf 10847144912192706764806) (lf 126457260597382) (lf 64329148424243) (lf 10847144912192706764806))) (node (node (lf 1188989886728839174) (lf 1581231) (lf 133605361344659) (lf 3260675)) (node (lf 99516071190675) (lf 100617260679318) (lf 1558296054712582170) (lf 3408207)) (node (lf 1286173) (lf 4094124061) (lf 132506789404873) (lf 105563317338136)) (node (lf 7046897705) (lf 1663051) (lf 2007157) (lf 7046897705))) (node (node (lf 11476787339) (lf 63225878470707) (lf 16443416725) (lf 3359007)) (node (lf 84023517546404981246148614) (lf 66524279021593) (lf 1810525) (lf 3490139)) (node (lf 8117414157133615890572) (lf 35738222010401) (lf 1630362445917274154) (lf 131953610063926)) (node (lf 58827026554891) (lf 5436448843) (lf 13872528070710125199448) (lf 58827026554891))) (node (node (lf 122891) (lf 1089973376620322962) (lf 122609976631495) (lf 3408175)) (node (lf 119307280507017) (lf 136902151184537) (lf 63229100089443) (lf 3391851)) (node (lf 12953329821) (lf 1745097) (lf 132507057873101) (lf 1785946)) (node (lf 1053937981860438154) (lf 8707854109071898132620) (lf 16846315739) (lf 1053937981860438154)))) (node (node (node (lf 2617434119) (lf 166029410254862) (lf 50033618214931) (lf 1056833)) (node (lf 5570453523) (lf 30239992635415) (lf 136903762043033) (lf 3506497)) (node (lf 102814874558611) (lf 1126003273486450858) (lf 127558852591782) (lf 3375485)) (node (lf 127005875314855) (lf 5973352521) (lf 1666395641519685682) (lf 127005875314855))) (node (node (lf 13490266249) (lf 16174817453) (lf 1089990970819895442) (lf 3350935)) (node (lf 954862087250813074) (lf 35737953558569) (lf 138003542139091) (lf 3244369)) (node (lf 121506840682651) (lf 4094074909) (lf 136905372803273) (lf 102265050841116)) (node (lf 15637749927) (lf 7181262859) (lf 8121131061) (lf 15637749927))) (node (node (lf 13624500363) (lf 102816619602099) (lf 48934106587159) (lf 3522847)) (node (lf 118207768879239) (lf 136901614297269) (lf 6241820701) (lf 3514795)) (node (lf 1812127759) (lf 1441222253865271328) (lf 1126029664987136170) (lf 1523770)) (node (lf 102816082665643) (lf 7315529805) (lf 141303956283609) (lf 102816082665643))) (node (node (lf 3154239495) (lf 7852204085) (lf 999917878962176198) (lf 3522863)) (node (lf 7969822190145161576596) (lf 9150418326558640242840) (lf 133606435250403) (lf 3285391)) (node (lf 1417385) (lf 5839069255) (lf 130307833036972) (lf 136354072559706)) (node (lf 7315234859) (lf 183623811153990) (lf 16846119099) (lf 7315234859)))) (node (node (node (lf 13355786375) (lf 96218744414351) (lf 12470512453668838203410) (lf 17249018097)) (node (lf 12013723795) (lf 1396146124410372118) (lf 977398781112287384) (lf 3227973)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 62129454243913) (lf 3383707)) (node (lf 127005338427527) (lf 14564270279) (lf 134706483585203) (lf 127005338427527))) (node (node (lf 5033287691) (lf 1974441) (lf 7852499029) (lf 3547567)) (node (lf 3691192343) (lf 66524279136297) (lf 120410684874907) (lf 3342675)) (node (lf 121508719763613) (lf 103916399665309) (lf 1080992019110232232) (lf 131951865233436)) (node (lf 15637881001) (lf 120410282221707) (lf 134706483601589) (lf 15637881001))) (node (node (lf 11610988683) (lf 133603213615283) (lf 1540279456911376406) (lf 3260709)) (node (lf 819738705199775878) (lf 101717107875993) (lf 121510733389981) (lf 3342691)) (node (lf 157231907782670) (lf 141300197728417) (lf 1126029114627145898) (lf 136351925076026)) (node (lf 129205167038635) (lf 15906480331) (lf 141303956185305) (lf 129205167038635))) (node (node (lf 95667109314694) (lf 16443154611) (lf 999917328870719638) (lf 3424567)) (node (lf 1269787) (lf 33539064422427) (lf 1892455) (lf 3539313)) (node (lf 1368103) (lf 5839052807) (lf 1657395039200706664) (lf 1982578)) (node (lf 12684992683) (lf 1712209) (lf 1711438234930479196) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 1941677) (lf 16174948553) (lf 2105595)) (node (lf 1712265) (lf 16443220149) (lf 66526426865689) (lf 3473723)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3309941)) (node (lf 56628540203047) (lf 127007083520135) (lf 1153054011597586640) (lf 136355548954736))) (node (node (lf 13355901063) (lf 12953444521) (lf 133605361377491) (lf 3187075)) (node (lf 7748434236364146507923) (lf 101167352135830) (lf 50033349713947) (lf 3293515)) (node (lf 981886983818403986) (lf 4362575931) (lf 13282160193960348811304) (lf 3539327)) (node (lf 1035927981128999046) (lf 15638143177) (lf 1126034063570387122) (lf 1035927981128999046))) (node (node (lf 11476770955) (lf 63225610018867) (lf 16443449557) (lf 3211543)) (node (lf 3691175943) (lf 35737953443865) (lf 9224371956933029609626) (lf 3359067)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 58830516477995) (lf 119858981978166)) (node (lf 58827831877675) (lf 128656552321162) (lf 2039929) (lf 58827831877675))) (node (node (lf 112711552966797) (lf 837769598330101906) (lf 122610110881991) (lf 3162411)) (node (lf 84628054144109948558278664) (lf 136901614280857) (lf 14967070935) (lf 3309929)) (node (lf 1297071879269613592) (lf 630857) (lf 7584194637) (lf 136352327729216)) (node (lf 129205167022219) (lf 15906611405) (lf 1121530463204868280) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 1433647) (lf 63227757764691) (lf 2105473)) (node (lf 5570224147) (lf 31339772796967) (lf 119311441764505) (lf 3375425)) (node (lf 6107127819) (lf 138001260109995) (lf 127558852821190) (lf 3449251)) (node (lf 100617059377319) (lf 1646665) (lf 63228563054643) (lf 100617059377319))) (node (node (lf 10268778631) (lf 16174817455) (lf 1089990970954121427) (lf 3285391)) (node (lf 117108257235091) (lf 1515577) (lf 1558295504352788506) (lf 3440975)) (node (lf 33537319477275) (lf 4362575925) (lf 132506789404841) (lf 117657945423896)) (node (lf 1384615) (lf 6107537483) (lf 8121131123) (lf 1384615))) (node (node (lf 13624270987) (lf 63225610002451) (lf 9003002018649834406036) (lf 3408159)) (node (lf 100615582834835) (lf 94298575369917379513745432) (lf 6241869909) (lf 3539291)) (node (lf 2214813719) (lf 1441222253865304120) (lf 1630361895557480490) (lf 136351656640566)) (node (lf 10994520702001000833034) (lf 6241755211) (lf 13872528070710125199416) (lf 10994520702001000833034))) (node (node (lf 3154239499) (lf 1482805) (lf 122609976631447) (lf 3440943)) (node (lf 119307280490633) (lf 136901614182553) (lf 194620672491619) (lf 3457387)) (node (lf 12953329817) (lf 1745101) (lf 132507057873069) (lf 126458467762266)) (node (lf 1053944578930204810) (lf 5436432399) (lf 16846315707) (lf 1053944578930204810)))) (node (node (node (lf 4765048839) (lf 166029410222094) (lf 63227757748243) (lf 8658034801)) (node (lf 10403094675) (lf 1396146674501828646) (lf 136903762026649) (lf 3522881)) (node (lf 120407060603027) (lf 1126003273486450842) (lf 127008761233574) (lf 3391869)) (node (lf 127004935774343) (lf 7047094345) (lf 1666395090623021106) (lf 127004935774343))) (node (node (lf 900812294652502150) (lf 1974445) (lf 5973385299) (lf 3449251)) (node (lf 954862087519248530) (lf 35737953558553) (lf 122610245066955) (lf 3342673)) (node (lf 103914386186389) (lf 106115557187765) (lf 136905372803241) (lf 105563585773596)) (node (lf 1515689) (lf 58829979607051) (lf 13724918087124272185396) (lf 1515689))) (node (node (lf 7453250302387237781643) (lf 100617462112403) (lf 47834326425623) (lf 3277089)) (node (lf 118209782161559) (lf 106115288719529) (lf 6241755165) (lf 3162467)) (node (lf 157232310468630) (lf 12953559225) (lf 1062978719843958954) (lf 126456320278586)) (node (lf 96218878664843) (lf 7315628109) (lf 136905641238745) (lf 96218878664843))) (node (node (lf 385039) (lf 12416622771) (lf 999917878962176150) (lf 3277107)) (node (lf 7969822186296669536392) (lf 1531963) (lf 15705358563) (lf 3375473)) (node (lf 1482921) (lf 6912811079) (lf 131957301805228) (lf 1884262)) (node (lf 7315365933) (lf 183623811153934) (lf 7852630109) (lf 7315365933)))) (node (node (node (lf 10134610055) (lf 96218677297294) (lf 120410953392339) (lf 17249018049)) (node (lf 14161207443) (lf 101717107957927) (lf 1117012018828214424) (lf 3293509)) (node (lf 120409073868947) (lf 1548349) (lf 66527500755017) (lf 3408255)) (node (lf 127005875298439) (lf 15638012103) (lf 138005018599603) (lf 127005875298439))) (node (node (lf 2885902347) (lf 1974465) (lf 14564368595) (lf 3383707)) (node (lf 5838675991) (lf 66524279136281) (lf 138003407855771) (lf 3424599)) (node (lf 121508719730837) (lf 103916399599773) (lf 1117020816129196200) (lf 1425454)) (node (lf 15637749897) (lf 129206375243915) (lf 136905641074869) (lf 15637749897))) (node (node (lf 95118293049483) (lf 102816619585683) (lf 1540278906820018198) (lf 3309861)) (node (lf 963853893275631750) (lf 136901614297257) (lf 121510666338508) (lf 3424615)) (node (lf 1318945) (lf 12953526433) (lf 1941613) (lf 119859653066816)) (node (lf 129204227498123) (lf 13758980237) (lf 141303956185273) (lf 129204227498123))) (node (node (lf 1171597) (lf 12685090997) (lf 1777753) (lf 3522871)) (node (lf 1946378259) (lf 32439015923739) (lf 57731273482279) (lf 3391859)) (node (lf 30239724216359) (lf 6912794631) (lf 1657395039200706640) (lf 2031736)) (node (lf 11611234445) (lf 7583965261) (lf 1711438234930479164) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 131955422757064) (lf 2105567)) (node (lf 936836692953890952) (lf 16443154581) (lf 66526426767385) (lf 3506491)) (node (lf 3959644179) (lf 103916399648939) (lf 128108608643271) (lf 3252619)) (node (lf 56628540137479) (lf 127008023044231) (lf 1990771) (lf 56628540137479))) (node (node (lf 13356032135) (lf 1433769) (lf 120410953375891) (lf 3195139)) (node (lf 10182981059645553156114) (lf 828762948696850582) (lf 1558296054712647754) (lf 3342667)) (node (lf 981886983818403978) (lf 4094124085) (lf 13282196222757367775272) (lf 85772107743256)) (node (lf 3825541159) (lf 15638012041) (lf 1099011914909499570) (lf 3825541159))) (node (node (lf 13624254603) (lf 63225878454323) (lf 16443482325) (lf 3490073)) (node (lf 5838659591) (lf 66524816023593) (lf 9224362949183415074970) (lf 3391835)) (node (lf 8117414157133615939724) (lf 864795044384964764) (lf 1630362445917470794) (lf 1490998)) (node (lf 32438747488267) (lf 128657491845258) (lf 66528306077753) (lf 32438747488267))) (node (node (lf 1171471) (lf 1089971177462849682) (lf 122610110881943) (lf 3309867)) (node (lf 84122774184073) (lf 106115288604825) (lf 14967062742) (lf 3342697)) (node (lf 10805813401) (lf 178126521466952) (lf 7584194605) (lf 119861129461846)) (node (lf 837765199746654346) (lf 14832738445) (lf 1153058409375531192) (lf 837765199746654346)))) (node (node (node (lf 2617368583) (lf 25841409253391) (lf 63228026200147) (lf 1056889)) (node (lf 3422773267) (lf 31339772796951) (lf 136903762043081) (lf 3408193)) (node (lf 6107389979) (lf 138001260044443) (lf 127558852821158) (lf 3187075)) (node (lf 127005338443943) (lf 5436416071) (lf 1666395641519816786) (lf 127005338443943))) (node (node (lf 11342651529) (lf 1974447) (lf 981902380739747986) (lf 3293443)) (node (lf 99516339658901) (lf 35737953558581) (lf 122610379350219) (lf 3457359)) (node (lf 51129505521691) (lf 4362575917) (lf 136904835915977) (lf 1245208)) (node (lf 12416524455) (lf 7181393995) (lf 7852679253) (lf 12416524455))) (node (node (lf 11476885643) (lf 63225878437907) (lf 1761367) (lf 3473695)) (node (lf 118207768879251) (lf 106115288719541) (lf 6241869901) (lf 3244381)) (node (lf 2214813711) (lf 11806492703664571351072) (lf 129207851638955) (lf 105565599039546)) (node (lf 10994736874783114616842) (lf 5167996941) (lf 13872528070710125068344) (lf 10994736874783114616842))) (node (node (lf 3154239495) (lf 3825639475) (lf 118211661586583) (lf 3457327)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 194621209362531) (lf 3539307)) (node (lf 105563922071704) (lf 14228750536) (lf 130307900154029) (lf 128657491050586)) (node (lf 1417261) (lf 5436399631) (lf 16846250203) (lf 1417261)))) (node (node (node (lf 10134560903) (lf 1360112928808026126) (lf 12470404365078758055954) (lf 8658034753)) (node (lf 12013707411) (lf 1396146674501828630) (lf 136903761928345) (lf 3547567)) (node (lf 102814874558603) (lf 1126003273486385306) (lf 1908841) (lf 3416479)) (node (lf 100617059360903) (lf 7047159881) (lf 134706483716307) (lf 100617059360903))) (node (node (lf 1138699) (lf 1581225) (lf 6241820755) (lf 3482023)) (node (lf 1237015) (lf 66524816023607) (lf 122610245066907) (lf 3162451)) (node (lf 121506572230805) (lf 106115557187757) (lf 132506789159081) (lf 119857237147676)) (node (lf 1384585) (lf 12175328519691929477130) (lf 136905641320661) (lf 1384585))) (node (node (lf 1207006483456303114) (lf 133602945179827) (lf 1540279456911474758) (lf 3178789)) (node (lf 118209782145171) (lf 106115288719513) (lf 12839352759550854397980) (lf 3228003)) (node (lf 157232310468622) (lf 141300197728441) (lf 1126029664986939562) (lf 128655343566906)) (node (lf 129204361732267) (lf 14027432139) (lf 136905641238713) (lf 129204361732267))) (node (node (lf 11745222795) (lf 12685058227) (lf 972895731106496662) (lf 3309875)) (node (lf 7969822190145161576584) (lf 33539064487979) (lf 16242229475) (lf 3457393)) (node (lf 1482925) (lf 56630687899719) (lf 1974385) (lf 1917034)) (node (lf 11068532865973856059404) (lf 183623811121166) (lf 7852499005) (lf 11068532865973856059404)))) (node (node (node (lf 11208351879) (lf 12953444525) (lf 133605092925651) (lf 17248952513)) (node (lf 12013756563) (lf 101717107957911) (lf 1794139) (lf 3342661)) (node (lf 120409073868939) (lf 35738222026805) (lf 66527500754985) (lf 3441023)) (node (lf 819750800968704134) (lf 13490512009) (lf 133605898215603) (lf 819750800968704134))) (node (node (lf 5033385995) (lf 1080969475363537064) (lf 14832804051) (lf 3211529)) (node (lf 47832447000599) (lf 35737953542169) (lf 9224371956933029675210) (lf 3490135)) (node (lf 121508719730829) (lf 106115557138589) (lf 1117024664621220008) (lf 102266795671606)) (node (lf 1400875) (lf 129207314768011) (lf 136355885498580) (lf 1400875))) (node (node (lf 112710479093899) (lf 133603213631667) (lf 122610110882003) (lf 3326245)) (node (lf 963870385950048390) (lf 136901614297241) (lf 121510666338460) (lf 3457383)) (node (lf 2214830105) (lf 17248559289) (lf 7584194667) (lf 1572928)) (node (lf 102816082649227) (lf 14832771277) (lf 1153058410180968664) (lf 102816082649227))) (node (node (lf 1171593) (lf 12416622741) (lf 66526426882133) (lf 3211577)) (node (lf 1946378251) (lf 1414163272303001642) (lf 1612345848116297798) (lf 3424627)) (node (lf 56628003282983) (lf 12027736550504451858438) (lf 1657395039200673872) (lf 128658296356966)) (node (lf 15906218155) (lf 7583965257) (lf 1711438234930348092) (lf 15906218155))))) (node (node (node (node (lf 1204363) (lf 15906349229) (lf 1728595) (lf 2056415)) (node (lf 1204243) (lf 9002857885867424759956) (lf 12691900403601361141784) (lf 3522875)) (node (lf 6107127827) (lf 138001394393267) (lf 128108608413863) (lf 3375481)) (node (lf 10847144907794660253702) (lf 117661167575174) (lf 64329148555315) (lf 10847144907794660253702))) (node (node (lf 7305658333200028598407) (lf 16174669993) (lf 133605092909203) (lf 3227907)) (node (lf 86321931657363) (lf 101167352037526) (lf 1558296054712647706) (lf 3359055)) (node (lf 981886983751221386) (lf 4094124077) (lf 136905372803303) (lf 100065759117336)) (node (lf 7046766631) (lf 8560262142083443769480) (lf 1126033512673722546) (lf 7046766631))) (node (node (lf 10403045515) (lf 32439284424723) (lf 14832803989) (lf 3244315)) (node (lf 5838921751) (lf 66524816023577) (lf 9224371956382669815962) (lf 3473755)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1630362445917470762) (lf 128655075131446)) (node (lf 58827831894059) (lf 1679437) (lf 66528305946681) (lf 58827831894059))) (node (node (lf 3154239499) (lf 1089973376486105234) (lf 119311441649815) (lf 3391789)) (node (lf 119307280507029) (lf 136902151184553) (lf 1859683) (lf 3359083)) (node (lf 106113677893785) (lf 1679561) (lf 13429734148749316948012) (lf 1753174)) (node (lf 1053944579064430763) (lf 15906480269) (lf 16846315755) (lf 1053944579064430763)))) (node (node (node (lf 4764852231) (lf 166029410254886) (lf 63228026216531) (lf 1056881)) (node (lf 5570256915) (lf 31339772698647) (lf 119311441666201) (lf 3473729)) (node (lf 85232590957988797898440714) (lf 846779546229620890) (lf 1044962122311188646) (lf 3219847)) (node (lf 100616656707719) (lf 5973286983) (lf 1666395641519816754) (lf 100616656707719))) (node (node (lf 13490135177) (lf 1581229) (lf 1089988771796639890) (lf 3326211)) (node (lf 117108525703317) (lf 66524279136309) (lf 121510733439179) (lf 3490127)) (node (lf 51131384569883) (lf 4362575901) (lf 136904835915945) (lf 131951596797976)) (node (lf 11342766217) (lf 6107521035) (lf 8121131093) (lf 11342766217))) (node (node (lf 13624369291) (lf 11289920815357093109778) (lf 48934106587207) (lf 3490079)) (node (lf 100615582834823) (lf 101717107974297) (lf 6241869853) (lf 3318163)) (node (lf 2214780943) (lf 1441222253865304096) (lf 1126029664987136202) (lf 119859250413626)) (node (lf 10994736881380184383498) (lf 6241787981) (lf 13872528070709319761976) (lf 10994736881380184383498))) (node (node (lf 122887) (lf 4094107701) (lf 122609976533143) (lf 3506479)) (node (lf 7969714099905612644488) (lf 9150449853405433594024) (lf 194621209395299) (lf 3244397)) (node (lf 160532187676712) (lf 1630279) (lf 131957302050988) (lf 131956025983066)) (node (lf 4094009387) (lf 5033746447) (lf 16846250171) (lf 4094009387)))) (node (node (node (lf 11208302727) (lf 11745452199) (lf 12470512451469814947858) (lf 8657969217)) (node (lf 10403111059) (lf 1396146674501730326) (lf 1117012018962530504) (lf 3178821)) (node (lf 120407060603019) (lf 9224218816401005428890) (lf 66528037642343) (lf 3359103)) (node (lf 127005875364007) (lf 14027399367) (lf 134706483716275) (lf 127005875364007))) (node (node (lf 1812062219) (lf 16174817449) (lf 6241853525) (lf 3514795)) (node (lf 1677910023) (lf 31339772715033) (lf 122610245001371) (lf 3293523)) (node (lf 121508719730843) (lf 106115557187741) (lf 136904835670185) (lf 1277980)) (node (lf 1908905) (lf 129207314784459) (lf 136905641320629) (lf 1908905))) (node (node (lf 10537246859) (lf 102816485367955) (lf 1540279456911474710) (lf 3195173)) (node (lf 118209782145159) (lf 136902151184567) (lf 121510733455517) (lf 3309923)) (node (lf 157232310435854) (lf 17248559293) (lf 9224435015574619766954) (lf 131953878499386)) (node (lf 102815948431499) (lf 14832738507) (lf 136905641107641) (lf 102815948431499))) (node (node (lf 11745222791) (lf 12148170901) (lf 999917878962077846) (lf 3359031)) (node (lf 7969822190145161560200) (lf 33539064487963) (lf 16242262243) (lf 3482023)) (node (lf 12081004712) (lf 6912925767) (lf 13577380161132188991568) (lf 1966192)) (node (lf 1417387) (lf 183623408467982) (lf 7315628093) (lf 1417387)))) (node (node (node (lf 13355835527) (lf 1433773) (lf 118211795902611) (lf 141303889133760)) (node (lf 14161240211) (lf 100617327796375) (lf 51133398278219) (lf 3342663)) (node (lf 837755303000948874) (lf 35738222026797) (lf 66528037642313) (lf 3473791)) (node (lf 1035927981531660455) (lf 14564335817) (lf 1126034063570518226) (lf 1035927981531660455))) (node (node (lf 5033517067) (lf 1466419) (lf 16443416787) (lf 3293453)) (node (lf 3691175955) (lf 66524816023605) (lf 8191345281055680184474) (lf 3178841)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 1925227) (lf 105565330604086)) (node (lf 32438747504683) (lf 128657491853515) (lf 134706416484532) (lf 32438747504683))) (node (node (lf 11611119757) (lf 133602945163411) (lf 119311441748167) (lf 3211559)) (node (lf 1253401) (lf 106115288703129) (lf 121510666272924) (lf 3539303)) (node (lf 4362346525) (lf 141300197695649) (lf 7315742797) (lf 128655746220096)) (node (lf 129205167055019) (lf 15906513101) (lf 1153058410180968632) (lf 129205167055019))) (node (node (lf 1155209) (lf 16443187381) (lf 66526426882121) (lf 3359035)) (node (lf 3959660571) (lf 1414163272303001626) (lf 1612345848116297766) (lf 3506547)) (node (lf 56628540153895) (lf 127008023060679) (lf 16175177961) (lf 131957099724906)) (node (lf 1548461) (lf 1513271052884082760) (lf 1711438234393477180) (lf 1548461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19223c2c39f06d9 0x1e1e34586498e32 0x1c2c335478982a6 0x1dcc28b877a8f17) (w 0x1e3e38c868a8f1b 0x1a4a3c8c10d02a5 0x18dc34846938c72 0xc4a348c64f06a2)) (q (w 0x1c2c384479381f2 0x1e5608687508e13 0xdb23cbc4f10a15 0x145c2e44799891e) (w 0x1dac08687528f37 0x18ec38b86008f3b 0x1e8638c87068f3f 0x19fa3d1c7190e2d))) (q (q (w 0x18d436e467f8e32 0xa8a3d3c5030f4b 0x1c1a3d4c2a9035a 0x1eae30087a38f46) (w 0xc4233bc7a10ced 0x6c429e47a183be 0x1ebe1ea87848f5b 0xdb23d8c7190de5)) (q (w 0x97c15147b387d2 0x18e432847b58196 0x1ee60ef821a8f6f 0xc523ddc183041d) (w 0x97415147bd837a 0x33c0ca82a68f7f 0x1f0e39086008f83 0x194430086390e45)))) (q (q (q (w 0x19b437b864c8ca3 0x1f1e05a82a28f8b 0x5523e4c0d108ed 0x71c10847cb821a) (w 0x1f3e0cc85108f9b 0xd2a3e8c2610011 0x9fc2e047d38646 0x16c419285fa8fab)) (q (w 0x14842bc47d78c1a 0xe5c1cf84768fb3 0x1f7613982628fb7 0x1a623efc67f0d15) (w 0x13541b286cd0e0a 0x1b360cb850c89ab 0x5da3f0c4910bc9 0x1bdc35647e385be))) (q (q (w 0x1f9617d82988d5b 0x19bc357c6d10d5d 0x18ce31986788fcf 0x1fa608981170011) (w 0x1a123f5c7190d85 0x1c5434046858c6e 0x1b223f7c64b0fdb 0x45400446858d0a)) (q (w 0x1fac38847f18222 0xd840ff83428fd7 0xd94318869c8687 0x1c7430047f38cba) (w 0x1fd617287e28e3b 0x11c23ccc48b0f31 0x18d433647f78846 0x1a3e34782130ff3))))) (q (q (q (q (w 0x48e09280070245 0x1c7a092c70b0d75 0x180433686bb8dee 0x19c23fec2130ff7) (w 0x65c15446718c72 0x200638a87128fff 0x1782401c6370c9d 0x6c40bb48058922)) (q (w 0x202615a877a900f 0x5da405c7450eba 0x18dc337480d843a 0x19ca31bc64f0426) (w 0x18ae32c824f0c56 0x18c60b786310cb9 0x203232ec0470435 0x7dc18846738446))) (q (q (w 0x201a407c335101b 0x201e2f085e50b6e 0x2046189804d0621 0x204e39d81dd0011) (w 0x20562f781df0aa9 0x154240bc09d0011 0x1a3c1a7481989e2 0x206e38a86c48d1f)) (q (w 0x1dea40ec6ad0c99 0x184c3bd481f8c1a 0x1d7430a877a9043 0x1e2e3c586789047) (w 0xa04223813b0165 0x18d432681568503 0x9d4150466d8cda 0x86a412c1970ce6)))) (q (q (q (w 0x1e3c38b4827832e 0xcbc38bc601069e 0x140628b85009053 0xc52348c69102ad) (w 0x197630381dd0cba 0x2ca415c4e90ee9 0x13640a0482d84ee 0x1cdc0808768905f)) (q (w 0x20ce33682129063 0x122c41ac41f08e5 0x1c863688720906f 0x19440ab464f8c9e) (w 0x208641087769073 0x20ee19982510621 0x20f6065825b0545 0x13da31ac6350de9))) (q (q (w 0x1da241fc04f0aaa 0xe9a420c737099e 0xf7c2b948438a52 0x1c6638c86e6908b) (w 0x211e19481c70601 0xbc60b8817505e1 0x1b9a37ec70b0df9 0x5d417746e78f1e)) (q (w 0x60c3b5478f82e2 0x1c6438848498e86 0x212e0dc83a68e33 0x2136139827b0625) (w 0x8523efc7df05fd 0x1c34310484f8f16 0x5bc000865510a3 0x21560e081c910a7)))))) (q (q (q (q (q (w 0x85237dc7150df5 0x5e42814857838e 0x1e0415a875e90b3 0x188c310800090b7) (w 0x188e2d585908c43 0x19de14b86770b9d 0x19a20f5c1f703d5 0x1a06340885d8e2a)) (q (w 0x1a1a3dec31b0f79 0x60c28146398c72 0x19fe33f87108d0f 0x217e026804f0ab1) (w 0x2186024804b0ab1 0x1baa353c7b10d4d 0x1a0e34187b18dee 0xc02431c1c70a91))) (q (q (w 0x1ba2341c5490d06 0x18e417e48658e2a 0x1ba642e86e890cf 0x17fa35ac70d0d69) (w 0x108c263485d8aba 0x15742bd48698bd2 0x1b6e38586da90d7 0xdb2436c3290e65)) (q (w 0x6dc29d486f8882 0x9fc2df453b8b06 0xbb2438c5dd0bca 0x6e429c487384e6) (w 0x179243ac5dd0bc2 0x1ec42a44877836e 0x21ee3fc821090f3 0x68243ec5ef0a9d)))) (q (q (q (w 0xaa443fc2a3035a 0x18ec38885fe9103 0x442886968c77 0x91c429485186ca) (w 0x22160c088838482 0x4fa443c2830b81 0xaa2444c05b067e 0x97418c488b84ba)) (q (w 0x223e19a8314911b 0xdb23f9c7f302dd 0xe641c340318062 0x13741b584de9123) (w 0x137e3cc87c889bb 0x13043e4c4450b3d 0x1f7c1a748938842 0x17740dc85e08fbf))) (q (q (w 0x11e41cc8472912b 0x18ae315816e912f 0x2244cc6031021 0x130244dc0d501ae) (w 0x54a44ec4c707ae 0x9742d3489f8176 0x142427a48a18bd6 0x229612982a29147)) (q (w 0x1732453c7150c95 0x16ac454c6010f46 0x22b640d871a9157 0x2142457c601094a) (w 0xc02458c3ab075e 0x13c1e148b38fde 0xd3245ac4c1097a 0x15c245bc611065e))))) (q (q (q (q (w 0x18ec36148b987c6 0x119c225463b894a 0x15742a2444b88da 0x641ce80328d87) (w 0x22f60b383609177 0x1e44362c8a70d89 0x2142453c10d0952 0x12a245fc4110812)) (q (w 0x22e2460c3ad0202 0x1b1a45cc5830406 0x152c25286eb0dee 0x74c0bb46eb875a) (w 0x230e0cc818d0012 0x231613c82830621 0x1822463c0ff02a5 0x193c0aa48c98bd6))) (q (q (w 0x1682327c0730c02 0x9e42e048cb84ba 0x1c72466c59f0b4e 0x19e614a86790e16) (w 0x1c2e13f82730b45 0x14a467c65102a5 0x78c44648d180ae 0x6ac0d048d38bce)) (q (w 0x235e38d860091ab 0x17ec46cc7130e2a 0x180439086bc91b7 0xddc46ec4590e43) (w 0x23860fe81e491bf 0xa9a471c38908e9 0x22f2472c18f05b2 0x1c5438d48e7866e)))) (q (q (q (w 0x23642fc47138e26 0x1a7634e83648e37 0x2372474c02b01d9 0xdac1e048eb818e) (w 0x180435d86dc91db 0x1b7630d86088d77 0x1af2477c6190c11 0x1c4c2ff46bd8da2)) (q (w 0x78c3e847138c02 0x23ce31c872291e3 0x11c247ac6010606 0x1a5433d48f78712) (w 0x11c401184728cf7 0x23e619482fe8d2b 0x23da47dc67b0531 0x8c15348f78d2a))) (q (q (w 0x1c7c30048fd804a 0x1bd637a86f70e3f 0xa8c37bc0210341 0x5cc37b48ff8542) (w 0x54a37bc2a10546 0x1c3434b4901818e 0x13f234bc3650da6 0x6cc15349038a2e)) (q (w 0x241e16982a0920b 0x14bc28681ad0bc9 0x242e0c8850c9213 0x9542d0490d8a5e) (w 0x1a641b2490f8b6e 0x143401283868d33 0x144a489c50b1223 0x17723d6c50b0f5a))))))) (q (q (q (q (q (q (w 0xa8a48ac5270c32 0x43418145d78bae 0x201e2328806922f 0x168a48cc1b10a71) (w 0x12a248dc5b704aa 0x1a6c1b2491d821a 0x1a6e1db84bc86cb 0x173e30087a30b9d)) (q (w 0x23ba3d1c4e70b3d 0x1b44364491f8bce 0x248608e84c68d93 0xf02479c8f30c01) (w 0x31c14a49238006 0x153c02883c0924b 0x23cc17f49278aa2 0xdbc05a847491e7))) (q (q (w 0x180445684a69253 0x24ae19b8312915b 0x160a496c37707e1 0x84150492f8a4e) (w 0x13c1e049318546 0x24d616b85e09267 0x21a2416c0951059 0x179c40c486989c6)) (q (w 0x1e6e309879a9033 0x239241bc0cd106d 0x184c3ec48e5819e 0x224e2f488928fb3) (w 0x20a21a9c3531049 0x18b400048258c22 0x18be31780008c5b 0x2312c6250001)))) (q (q (q (w 0x18a400046278c4e 0x18a632a816e8003 0x5ba32ac65702dd 0x196c0b746578cb2) (w 0x7d633381f482df 0x7d2300c7230c01 0x1b4432241f58e2a 0x196638686d28c8b)) (q (w 0x189232dc70d0cc5 0x1c3c32a46258e1e 0x198e38286d48cab 0x1a62313c7050c4d) (w 0x1bc400046678e0a 0x195e37886568003 0x1a8a31fc6cf0c7d 0x1b3c35b46998d9e))) (q (q (w 0x18b6367862c8d47 0x18ba1b2c6cf06c9 0x18443e9462f8d12 0x1ade026883e8d13) (w 0x12ac22d815107ed 0x1c7c40d81250d5a 0x24b2367c8d70e3a 0x40c47c46d1875a)) (q (w 0x1b5614e87dc8da7 0x1fca378c0170341 0x7a228dc51b0a3a 0x7e40f44705809a) (w 0x27c386c3190626 0x1e7c345470f800e 0x1c8e37a857a8e2b 0x19d23e9c6c502a9))))) (q (q (q (q (w 0x10f43e446758c5a 0x168421f85a68f93 0x207640e8154907f 0x15c62c182030ae1) (w 0x12a247cc32d0c61 0x133c08185ff0fd6 0x16d448a492d8652 0xde41b88850926f)) (q (w 0x24ee26788c09273 0x10b23d1c4070f45 0x284216493d8136 0x250638a8350927f) (w 0x168a4a1c62f0d71 0x70c3f94945880e 0x251e29388b88387 0x11e2391c55d0e45))) (q (q (w 0x20042fe4949870a 0x253605c88ce9297 0x17f24a7c6930699 0x252c32549518e22) (w 0x15741d6863a9297 0x1b4c2c484a68c77 0x7f42b946d38bfa 0x1f1a4aac55912a7)) (q (w 0xdc445847c7847e 0x1fca4acc37912af 0x1b4a3f9c5650ac6 0x129a369c4cf0206) (w 0x11e24adc101099e 0xeb4457495d803e 0x257e2ae85f8915f 0x11dc238809b0861)))) (q (q (q (w 0xdfc294850a92c3 0x259613c831292c7 0x142a4b3c4e70b1d 0xe5c2c1496986fe) (w 0x1a8c36b496b8736 0x233220bc4ed082e 0x153a351c5e709e2 0x34c23b496d89e2)) (q (w 0xf3c1e583f092df 0x15a41db854e92e3 0x25d619e817692e7 0xed24bbc0d108f1) (w 0xe61fa83f10072 0x25224bcc3db0109 0x18c4372497b81ae 0x25fe2d5895e92fb))) (q (q (w 0x260608e83bd0989 0x1682416c82d01e5 0xe6c28649838b52 0x1f5437b49858a26) (w 0xf5c49346f78b82 0x11da4c3c4f112da 0x9d41324989870a 0xc524c5c319062a)) (q (w 0x263e0f1898d822a 0x1c5a4c8c2c50d11 0x31445849938646 0x11561bb8454932b) (w 0xd2a387c0a10e1d 0x16c42d787f3058a 0x15ca4cbc5ff0bfa 0x21f62ac887d03b2)))))) (q (q (q (q (q (w 0x266619a81d90629 0x266e1fd85630aed 0x26761b4837f12c1 0x15c61b385290ae1) (w 0x130a4cfc4070b21 0xf0c26149a18752 0x10bc003809f1347 0x97415049a5916a)) (q (w 0x260e2738982934f 0x26a626c84d706d9 0x153c2ac83e312a5 0x142c012819c92a7) (w 0x9cc13349ab8a1a 0x251a4d6c2a9054e 0xaac1a849478c32 0x104c060845a935f))) (q (q (w 0x25ce2f689729363 0x26ce246848906d9 0x244a4b4c52d12d1 0x26ba4dac50b0732) (w 0x124c1b649af8d26 0x111443849b7892a 0x149c30c89151373 0x11041ee87849377)) (q (w 0xda429888708f0b 0x17b447749bd8c32 0x186c17485e4937f 0x270e191834c9383) (w 0xd3a4e2c1130981 0x27413249c78646 0x72a4e4c311062a 0x16324e5c6290cb6)))) (q (q (q (w 0x17822c6c71d0dfa 0x94418949cd85a2 0xa0c2df49cf8672 0x274e16d85e493a3) (w 0x18224eac02d01e9 0x8c44849d78bde 0x276e231850a93b3 0x1c86390840f08a9)) (q (w 0x27322ebc5d70b41 0x24244d549cd8b6e 0x277e21485a693bb 0x12f24f0c0b902a5) (w 0x13b24f1c3e307b2 0x13242ff46978d2e 0x279e12e831293cb 0x27a62db82590b45))) (q (q (w 0x24fe2cf893f0b41 0x25a24f5c25d11fd 0xca436949ed89e2 0x179416e89dc8da7) (w 0x9e4141831293bb 0x27c64d484c293df 0x17f2055c0ab0145 0x5fc27f49f38b56)) (q (w 0x31c0ab451d8a3a 0x177c28a857893eb 0x27e616b836093ef 0x16ce1b287030b65) (w 0x12a2381c3d710dd 0x27ee08687c30d92 0x167a4fec2b102dd 0x280620e89ff8b6a))))) (q (q (q (q (w 0x125e1b3836b092d 0x2772501c27504c5 0x27124eec6050a4e 0x10c24e2c5e90852) (w 0xe8c3d64a058876 0x1af437f4a078a16 0x14bc17585e48dff 0x282e20784569413)) (q (w 0xc02506c7d10625 0x8fc15046858d0a 0x229e05c88a6941f 0xa5a508c6390601) (w 0xf8c2c14a138cf6 0xb9c2f24a1586da 0x286622289d0942f 0x177c50dc4430b7d))) (q (q (w 0x287e14185de943b 0x14f2510c5e70c11 0x1eb2511c3a3036e 0x202c2e54a2589e2) (w 0x8404d8008944f 0x28ae2c085549453 0xc62516c1bd0421 0x13c42ac4a2f83be)) (q (w 0x1c5638a86889463 0x1fca519c3290bfd 0x18ba51ac51f0a42 0x18b251bc1050212) (w 0xd3251cc1070216 0xc6251dc31d057a 0x167a51ec31504ea 0x14a51fc4430876)))) (q (q (q (w 0x77c18a4a4183c2 0x29162788a3e9487 0x86a451c5851145 0x186449741eb83d6) (w 0x291e0c6850c925f 0xc4249ec43b1279 0xf641e04a4984b2 0x29362ac8a4b8aa2)) (q (w 0xc4a527c2df06c1 0xcf41b04a5184c2 0x2140da88ba94a7 0x295619f89749177) (w 0x24e0a280930291 0x25564b684f112a9 0x26d452bc3a306d9 0x168252cc4f1148a))) (q (q (w 0x1b0a52dc2590b6e 0xccc0bb47a38f46 0x2741884a5d866a 0x40c4234a5f862a) (w 0x298e080815494c3 0xacc40584910e59 0x211c33f885c94cb 0x5e4109467f8652)) (q (w 0x29a62f485a694cf 0x299a4dcc9b90bb9 0x28a423b4a678ce2 0x17c44904a6b88e2) (w 0x7fc13a83449243 0x29be502847694db 0x98a538c0990011 0x29ce2d3859f04f2)))))))) (q (q (q (q (q (q (q (w 0x11e423983990711 0x29de21185a694eb 0x108c2cf82790b4d 0x29ee0f7885294f3) (w 0x108c53c82630b4d 0x29fe0ee898a94fb 0x672540c197054d 0x2a0e28585130362)) (q (w 0x992532ca650e89 0x17c418a83190666 0x1564470854e950b 0x1ba6374854891c3) (w 0xdb2281c36f0a05 0x17a453e4a8786fe 0x6b413382a294fb 0x2a264d681a102e6))) (q (q (w 0x1552545ca6f08f1 0x1642546c3a90ab6 0x19c41074a8f8df6 0x2a4e12482929523) (w 0x144a54ac2070ae5 0x11da54bc01d003e 0x8c2894a9986fe 0x10bc21e84c29537)) (q (w 0x5e45074a9d9242 0x19c431c820f05fa 0x2a7e21e842e941f 0x168a550c1830ee5) (w 0xc9417e4aa38136 0x15742fd4aa58482 0x1f7452b85de954f 0x2aae25986089553)))) (q (q (q (w 0x2ab62a883d90ab1 0x2abe304845d127d 0x20e2336c66d0429 0xddc1fa4ab18172) (w 0x1fee3fd82149567 0x2ad61d181b70a71 0x1d1255bc0731071 0x2ab41b64aa19542)) (q (w 0x2aee06384569573 0x155a55ec32f0e6d 0xbac0bb856d03b2 0x9cc1b383b70932) (w 0x155c555887c8aaf 0x177c3ee8a3f0846 0x16842cf80a1156a 0x2ad617381768aaf))) (q (q (w 0x28fc2cf8557155d 0xc4488a828aaf 0x183c4754aaf83ca 0xdbc3a287770ece) (w 0x78400481990a26 0x14bc0bb8259155e 0x25542ac89b50ada 0x117449f84b312da)) (q (w 0x16842cf80a11442 0x1a424aaca3f08f6 0x25542ab4aaf8172 0x14dc0d985de8aaf) (w 0x296c0ec817706da 0x25cc2598aa90ab2 0x155c477845d127e 0x16842cf80a1147e))))) (q (q (q (q (w 0x25562b585508aaf 0x1564499c9330629 0xdb42108551040e 0x9cc0bb81d9155a) (w 0x2842f087dd112a 0x2aa62cf85570b42 0x24fe2cf8aab127d 0xda449f84231265)) (q (w 0x15642a882071552 0x5dc3ee81d9155a 0x155c44a85e104e6 0x155e2d0859f0142) (w 0xc52499c60f0aed 0x24fe5568551152a 0xc8c433c8670c01 0x72c3168664952b))) (q (q (w 0xc3c2f582648397 0x7440bb4aa9862a 0x65406782a89557 0x168441f87d4957f) (w 0xc640fc83129583 0x2b1605084c69587 0x144a563c985070d 0x13c42864ac989e2)) (q (w 0x2b3613d83109597 0x10b2567c36f0a25 0x7fc18a4ad1887a 0x9cc5664ad383a2) (w 0x18c436c84ec959b 0xfc61d683f095ab 0xf0a56bc42714e9 0xaa21e1c4c7113a)))) (q (q (q (w 0xb8455a4ad9832a 0x2b6e2f78a4c956b 0x2a2a528c5eb14a1 0x17bc0f44a8b8bd6) (w 0xc3c04c8aa895bb 0x2b86199836095bf 0x22fa3d0c2590f41 0x2b6a571c3af0756)) (q (w 0x77c2ac4adb83be 0x25162d4894495cb 0x362573c1b302ed 0x1432574c4730d2a) (w 0x2bae2f785eb09ee 0x15542a985e709e9 0x25560ea895495db 0x177c2f083a31231))) (q (q (w 0xda448c85e495df 0x2bc657785bf0886 0x130a579c60f0af1 0x153a57ac3bd022e) (w 0x2bde301855100a2 0x231457cc04d0625 0x2bee30382790506 0x13d257ec5170af1)) (q (w 0xbc0774aff8b2e 0x47e027811e9603 0x12a2581c465054d 0x100c1b64b05875a) (w 0x25840028388960f 0xe8c29e4b098862 0x2c360e385469617 0x2c3e1d183990f2d)))))) (q (q (q (q (q (w 0xa9a588c52f0a19 0x13c0934b138bb6 0x2c5e308875c962b 0x1e9e27487a70e3d) (w 0x1cb258cc2d70bc9 0x99a58dc77b0902 0x2c7613c85990142 0xa8258fcb1b0ecd)) (q (w 0xe6c47b4b2184f2 0x2641334b2388e2 0x155a592c2a70542 0x1bfc2c94b278bce) (w 0x278237fc40f1416 0x179458f49e182ba 0x7745384b2988f6 0xd82595c313062a))) (q (q (w 0x2cb617483370c36 0x5da597c7ab0f35 0x2cce1178b31846a 0x18ba59ac0ad01ed) (w 0x2cd259bc69d00ce 0x126259cc9b705c6 0x24f224cc36706d6 0x179c4b6493d88c2)) (q (w 0x1fde27187f692db 0x29124ccc5ef1331 0x186c58c4a458bce 0x29de2f48a769633) (w 0x2602596c1671659 0x187430449818bde 0x263e2f7898e9677 0x21aa4e3c611138d)))) (q (q (q (w 0x17ac52d486b8c1e 0x27ce30689f294b7 0x2b6242ec60f10b9 0xd1c5324ad981ae) (w 0x2a2e3038a8a94cb 0x21f233fc60f0cfd 0x184c597487d8bde 0x22ae30688aa965f)) (q (w 0x29e24c3c5e7130d 0x186c49a4a798bd2 0x266e307899a926b 0x25fa545c5f11515) (w 0x1c53f497f8c26 0x264e308899294ff 0x296254ac6111529 0x17042d04a598bce))) (q (q (w 0x6c4ae4b3d907e 0x2cfe0ca89ac92bb 0x24463cb84f11221 0x24b25a0c4e909fd) (w 0x1b64277492d875a 0x2d1613a82a29687 0x2d1e13380050341 0x151a5a4c38908ed)) (q (w 0x261429e4b4b8aba 0x1dc0044b4d8a1a 0x195433e82ca969f 0x19562ce84f48597) (w 0x15442a7805103c9 0x14964be85248cfb 0x15ca4bec25509ed 0x1e025a8c551155a))))) (q (q (q (q (w 0x5da5a9c77d0a2e 0x2b1c2894b55859a 0x1da45058766958f 0x12aa5acc77916af) (w 0xeb42a54b5b875a 0x2d7e04b812096bb 0xc4a019c3a50065 0x1c04b830f15ba)) (q (w 0x20ec382831295bb 0xa8a5b0c33302ea 0x17ac1884b6381a6 0x2d9e12e8ac096cb) (w 0x2da659e819109e5 0x269a5b5c25d134e 0x5da5b6c9eb0356 0x10fc2df4b6f84a2))) (q (q (w 0x7be0f789ca96e3 0x297c18a804f0241 0x297e28b85ca9397 0x2b1608d8ac50625) (w 0x1a525b9c4230b3d 0x3ec3174b758846 0x46426140fb81fa 0x5ac1b040fd8be2)) (q (w 0xc5419d8b6e96ef 0x1dc10d4b798632 0x8bc11a8b6e96f7 0x2d9612e8b6496fb) (w 0x9744d380210545 0x63c5b782a296ff 0x17bc2a84b818042 0x11e41cc886e9707)))) (q (q (q (w 0xe14288486f88e6 0x1d410d4b8589e6 0x97412885be970f 0x2e2e0ca821a9713) (w 0x15425c6c1ff0621 0xa8a5c7cb510406 0x65c1504b9181aa 0xa9c0c88b6e9727)) (q (w 0x6445634b958546 0x183446c89f2972f 0x129c4a285fc9733 0x1e7c3648711128b) (w 0x287458c4b9b8f86 0x2e7e2718608973b 0x17924a8c79f12a1 0x14bc5d0c5df1436))) (q (q (w 0x11fc2e44ba385ce 0x2e9630687f3146a 0xaec24080bd0ced 0x2e9e12482948cef) (w 0x5da573cacd15cd 0xfda5d4c2d105b6 0x21a25d5c7c30d5e 0xa9a5d6c04d00a2)) (q (w 0x5da5d7c2d90316 0x94c1504bb185a6 0x2ed607f87349767 0x1f325dbc1550f96) (w 0x26aa374c1c70dd2 0x71c3414bb98a4e 0x2eee1d687688d07 0x1caa5dac10d1769))))))) (q (q (q (q (q (q (w 0x1cc2395c0c70172 0x2ec3a04bbd8202 0xfca393c72b0e4e 0x1802395c2110fce) (w 0x21bc26047419522 0x1f9e2718423113a 0xe7e1cb839f0fed 0xfda548c60f0e3d)) (q (w 0x2f061bb8bbf80e6 0x11ca5e1c0c7052d 0x195418c4bc594e2 0x47430181e30ab2) (w 0x2d9232ac6051242 0xb345d88bc783b2 0x1cc0aa435586aa 0x2f2e03982129793))) (q (q (w 0x2f3615981610699 0x180c2a88581171d 0x180c5388aa28b03 0x2f3e1f385729547) (w 0x2f460d2827102dd 0x225e9c2d70541 0x285a5eac0cd01a2 0x36250bc61b0a5e)) (q (w 0x1c00182e305a2 0x2f6658b87c297af 0x2bec5edcadd0011 0xa8c010828302ea) (w 0x2f7613c827f0542 0x20ca5efc5b70ef1 0x183c3bb483380e6 0xd840ad883297c3)))) (q (q (q (w 0x1cec141860517b2 0xa8c05a82a102f2 0x25425f1c27f04f2 0x1d7458b84c90646) (w 0x56c39b83610286 0x5640ab80f901fe 0xa0c2d4860500e6 0x200c4a8c27f050a)) (q (w 0x2d45ee875117c6 0x1cec13f82790546 0x2c5c405867897c7 0x139c5dc4be58e8a) (w 0x9240c1858f0ee6 0x16dc3bb87791066 0x16a40b9881f0c1e 0x192c37d8be30e8a))) (q (q (w 0xd82419c73b12a2 0x1f0c58b883302b6 0xa0c30289511006 0x20ce39d80b504fe) (w 0x1cc0ac887b0c99 0x231418981bd01f2 0x9e430388330ea2 0x20ce05a873b0506)) (q (w 0x136a221c4430b79 0x2f9e0a1813f00c2 0x254445e80b90e59 0xc4c3a880ff0e6e) (w 0x1f0c401864f01f2 0x1d1439d82790c0e 0x9fc1b0815b17c6 0x2f7a4a8c6050506))))) (q (q (q (q (w 0x8ec5f04be98492 0x1cea4a8c95117d7 0x2c5c30086710422 0x2fa44054bed92a2) (w 0x2fa63a282970532 0x13ac5f2858f17bd 0x18c431686d9048e 0x7140e381bf02de)) (q (w 0x1c7437e85a904d6 0x2fa40c1818102f6 0x1d1458b86010cf6 0x1de41248a9497cb) (w 0x202c3444be98b6e 0x18043498be517d2 0x1d745f187450e76 0x1cb25f2c951162e))) (q (q (w 0x56c0788be982c2 0x22a4349847b06a2 0x16a43bd880b0c02 0x20cc5f1827f050a) (w 0x20ce4a88b170eba 0x5bc033c0670c59 0x5ec0c0834b065a 0x1a4c33c82970496)) (q (w 0x15e25f7c6010cf6 0x1ddc28a86310aca 0x13ac5dc850d0db2 0xa2c3b9858f09ce) (w 0x5cc10781790306 0x19c43a2873b04d6 0x1bf438f86350c02 0x2fb45f782b10e3a)))) (q (q (q (w 0x14fc41985b70ef2 0x2bec46281bd03d2 0x5d43038be50ea2 0x1d1439d85a904d6) (w 0x254458b875d17c6 0x2bee35e8b589067 0x2f9627180c70ecd 0x84a45bc8b70e6d)) (q (w 0x6fc4298bef82f6 0x6f41888751038a 0x1cc3008bed0ce2 0x9ac30380bf0186) (w 0x2c5c39d828304f2 0x2f8c3a2883312a2 0x1d1c0c1877c9067 0x1c524a8c2130f9a))) (q (q (w 0x15745864be38c22 0x2140da823c97db 0x2fc615a8940836b 0x2fce19a81d716c9) (w 0x12a25fac25d0b45 0x5e45a646858d0a 0x2fe6264814497ef 0x23e23d5c7ab0b95)) (q (w 0x6f42a448f98656 0x180c13089de97f7 0x2ff6112817693bf 0xef42ac4bff843e) (w 0x28a40f188c49803 0x22843df89a7167a 0x180c5b388cb04ba 0x66c06782a69807)))))) (q (q (q (q (q (w 0x301e2c28b24980b 0xc4a604c6d709d9 0x180c0888c0b84ae 0x303e0db8b4c981b) (w 0x7745c64c118a1a 0x1b340cb8c0e9827 0x303e08880088d9b 0x17162bc85c50bf5)) (q (w 0xc4a60ac057027d 0x1aec27f4c178222 0x1d402b8a408d77 0x306608b8a41877a) (w 0x151a60dc603121d 0x5e45e54c1d8f62 0x308629e8912983f 0x188232ac3bd0ca9))) (q (q (w 0x149c2ef4c238212 0x2c460c68b10984b 0x309e2ae8c1d1521 0x5da508ca110c01) (w 0x30ae1138c298442 0x30b62d3883f0859 0x2512617c1ab0345 0x22f24a2c8011036)) (q (w 0x178245ec33d05be 0x1882618c5b705c2 0x1b144604c338186 0x30d64db85e49183) (w 0x267a61bc6d909d5 0x2c7c454499f8b52 0x297e3098a5e9873 0x19c45f1828b041d)))) (q (q (q (w 0x30ee54a86110c02 0xa4a518c5e71461 0xa6261ec2b902f6 0x17ea61fc21502a2) (w 0x308a4c1cb0d1306 0x31063148c23820a 0x30fc193818102f6 0x19c447a82fd154a)) (q (w 0x30fe30086390cf6 0x13fa619c0bf1865 0x5ec44144ef89de 0x310e0df81c50302) (w 0x219a622c2e106c1 0x19642754867838e 0x1b403346598c52 0x1b60df820e80cf))) (q (q (w 0x2b1a107c0a104c5 0xeb448e4c4789e2 0x312e0ea85549893 0x31360fb82030aa9) (w 0xbf2200c401160d 0x8cc0bb4b07838e 0x2bc2628c239189f 0x22629caef04f2)) (q (w 0x6e44854c558196 0x315e01780f29217 0x1792152c1790549 0x316616e852d092a) (w 0x316e13a827b0541 0x218a3e5c0730f95 0x62c5924863875a 0x1f34340830098bb))))) (q (q (q (q (w 0xb3c59a4681838e 0x149c11588fe98bf 0x19d41274c6185ae 0xce419d8176849f) (w 0x1ef63de82108ceb 0x43a4c6c1dd1319 0x19b2087c6270c8e 0xc640bc80b5037a)) (q (w 0x1cc30382a10546 0x19b6345834e8c8f 0x1cdc1978b170e2d 0x20a439b4c638eba) (w 0x56c0b28c629053 0x93e046824e98c7 0x2ab2632c043028d 0x15b42aa4c6789e2))) (q (q (w 0x1a1e1bb868698d3 0x2dea635c2ad0c51 0x7646344b7b83be 0x31b642085fc98d3) (w 0x31be30381f7111d 0x2042638c52f02ed 0x5ac63148118c0e 0x31ce297851098c7)) (q (w 0x181c09c81310625 0x31de2228b8898eb 0x2ec63cc07302ad 0x31f60c5890498f7) (w 0x15f263fc89502ed 0x60c3fe4c818dea 0x320e0c989848ffb 0x5da642c23902ed)))) (q (q (q (w 0x321e15182d9059e 0x32260c183770f4d 0x181c188881103d1 0x323623d8a089917) (w 0x323e30383bd0aa9 0xddc3d38c010ee9 0x2e540bc877309ea 0x32463bc8607054e)) (q (w 0x1ce639c81010edd 0x2596303833912c9 0xa9a460c8c114c5 0x2d455b4a6794ce) (w 0x298e3db8a629927 0x233a643cb6f190d 0x2d45334c95821a 0x23ca533c8390c02))) (q (q (w 0x6445924c97847e 0x326e4018bd89933 0x1d0a64ec5270bc9 0x21423b2c765018e) (w 0x25942f04c9f820e 0x17841f289b69943 0x18144b28143027e 0x259605682e30672)) (q (w 0x273a651c1d70629 0x1409049cf8c0e 0x7dc5bc4ca58006 0x32a60d58176994f) (w 0x9744d383130676 0x5da655c9cf0c0e 0x273c30388e5194e 0xc540fd813e994f))))))))) (q (q (q (q (q (q (q (q (w 0x328a0fdc6070676 0x2dba651c6070676 0x32b63038b7903ee 0x5dc0db8a1d13a5) (w 0x287630282dd03ae 0x32be0018005024d 0x1792658c0610281 0x24c58a4cb38a66)) (q (w 0x2bc0a04b1587d2 0x2b40764cb589ae 0xdf61c6837c996f 0x3221c6c2d913a9) (w 0x9545b140c98c86 0x26bc5334643859e 0x2ada4d7c0730c02 0x1d1406389d5962e))) (q (q (w 0x324265cc7670e76 0x5c40048a1d1926 0x191c6568ca704ba 0x20f43b3811912ca) (w 0x2c5c414873b05ba 0x1dec6318cb909ca 0x16ce1c985b28c8f 0x23c0bb8c8d1575)) (q (w 0xec18a810f0676 0x8443b98181037a 0x181c30287fd0426 0x19c435e873705e6) (w 0x1f0c40181590c02 0x4644b28073018e 0x1dec39d84e5093a 0x2c5c3b3815f0e6e)))) (q (q (q (w 0x20a63238c630e8a 0x20bc58b80e71921 0x28742df85e1136e 0x328c02b8cab196a) (w 0x4644b28ca70012 0x20a416e883d09ca 0x1dec323815f0e6e 0x191e3b38c630c0a)) (q (w 0x22414c61517e1 0x1d12408c8111262 0x139455b8be5135e 0x259632386150e76) (w 0x8fc189831b0695 0x46430086790d26 0x1d1440580c709ca 0x191c30a85c30c0e))) (q (q (w 0x25940af87370ece 0x2aee16c8176943b 0x1ef2516ca2d0629 0x181c51647bd8c0e) (w 0x28b630a86010ce2 0x13dc5e08b970ee5 0x132426289810752 0x32d43bc842f1732)) (q (w 0x20f400480571956 0xcec0bb82d911ca 0x1abc33887bd145a 0x1cc4e787c30c02) (w 0x1cdc50e84e50232 0x191c30a896502be 0x1d9c39d8c630c0e 0x191e42782988c2b))))) (q (q (q (q (w 0x56403389fd052d 0x6fc12382411886 0x284447988030cf6 0xc8c30887c30c02) (w 0x259602b8084909f 0xab40df81811881 0x2f8c61d82130562 0x2c5c300884f0ce2)) (q (w 0x213e0398745018e 0x1d444278b17135d 0x260639d87670c2a 0x323c0a2855b13c9) (w 0x33c53887e900ae 0x1dd40bc82a1054e 0x283c3e68213037a 0x1f1c0ac49af8ce2))) (q (q (w 0x1f1e3e1880311e6 0x199e33386b107fd 0x29c41a08207191d 0xa841538c5b019e) (w 0x26bc0de877502f2 0x1f3410882130556 0x19c43a8832317c6 0x2c5c3cf87110c02)) (q (w 0x26be07c81588d63 0x139442780730d61 0x1cec3b386150ea2 0x26040af873718c6) (w 0x1ac62788b968c2b 0xebc1f9837d07ed 0x3e434f81591866 0xcb43de88f90c52)))) (q (q (q (w 0x5ba196c0730656 0x1ddc51c85fb0aca 0x178429381590b52 0x2994156828f0fc2) (w 0xcb41a582ab1016 0x1c44109818102f6 0x200c35786930ce2 0x18143e186010f3e)) (q (w 0x1dcc2718769089a 0x1d1458b80730ffa 0x2b3a196c73b0c2a 0xcb43a8437d89ce) (w 0x1a7e5c485e0865b 0x139c27d850d0ee5 0x16ac2e5858f0a2a 0x8fc15582dd0ef6))) (q (q (w 0x222c15482a70ef2 0x1c1c37e821302f2 0x18043cf871d0ce2 0x34c39d8073162e) (w 0xcb619687510c2a 0x51227dc1ad0a19 0x261c1ea87bd962a 0xdb42b6806312da)) (q (w 0x2824500883302ee 0x181424889ed0aae 0x213e27884e30c0e 0x23ca4c0c80b17c5) (w 0x57c4c949e58492 0x27943bc884f0e6e 0x1d143fe87731302 0x1dd458b82f318c6)))))) (q (q (q (q (q (w 0x43403983230d02 0x18542718769065a 0xaac3e3484f8e76 0x434039832317c6) (w 0x1f1e39d84e30ed2 0xdb41a081f91559 0x13c42ab8a011066 0x27943b9877913da)) (q (w 0x1d144c0884f0ffa 0x181434087750f8e 0xbcc39d80730c0e 0x18542718769021a) (w 0xcb61968323162e 0x29322abc9b513b9 0xf9404246158c0e 0x1f1e30389c88d03))) (q (q (w 0x213e30282eb1965 0xb8c4f6c5b70bc1 0x287619c817693fb 0x28b624980af01e1) (w 0x1bc2526caff15dd 0x8140a041af835e 0x2843ee42058682 0x1682378c59f0b42)) (q (w 0x83e303859f041e 0x155a567c6051009 0x81c2a845578a4e 0xcb6196875c95ff) (w 0x13161d484c90989 0x2ab258ac5b70bbd 0x12444ee48f191e2 0x102c42845578aae)))) (q (q (q (w 0x245e0e3891693bb 0x12aa5cbc2fb0429 0x17e21d9c10b0766 0x7dc0bb45f98fd6) (w 0x245a5f8c1b717c7 0x1cc3234c3b8c72 0x1bb2323c76917ca 0x164a61dc54b1876)) (q (w 0x92447a854b0946 0x219438e86fd038e 0x9e46454c6391ae 0x124c50d89d102ea) (w 0x270630289c10bbe 0x1f1a4e8c60511cd 0x1cdc0de8337117a 0x318c49d854b0ea2))) (q (q (w 0x206c43287691776 0x13a43b388d709c6 0x1d143bc87731912 0x1cec19686050eea) (w 0x13a41d68c3a9437 0x9243238249038e 0x2f2a323c183038e 0x13fc36f8c3b8ce2)) (q (w 0x191c3a889c10a2a 0x1de43b9818309d2 0x207c17487750e8a 0x13fe39d832d1436) (w 0x924433831b16ed 0xaac5d346478c0a 0x2f8c3e346478c8e 0x18141b082e505be))))) (q (q (q (q (w 0x1b7e19b816705cb 0x245a365ca630d95 0x191a3e3c7790492 0x1d443e3876917ca) (w 0x1fb438e8633065a 0x1d1439d877511ae 0x24ec3ba46478ef2 0x2e8c3bd47c78e6e)) (q (w 0xccc19a8b9902ee 0x564172812d0256 0x2f9455b807302b6 0x1b7c39b87c70ed2) (w 0x180440d87b70c8e 0x18143a2877911ae 0xb9627f873b065a 0x207c30785570eed))) (q (q (w 0xb9617284ff09ee 0x6dc27fc1ab0a19 0x191e0ce8b4c8aaf 0x181c13a82830b41) (w 0x18141998a4e8dbf 0x1b7c2738c268f8f 0xcb430282df06c2 0x286e11781769383)) (q (w 0x8ec3bb89c11665 0xcb43a881c702d6 0xb963ba82e50e76 0x1f1c50d82350659) (w 0x24ea172c2e5065a 0x5ac17246cb8d96 0x20b45b142e5865a 0x8ec196482d81a6)))) (q (q (q (w 0x283c30786009383 0x18140b583610636 0x1dd43a881c705aa 0xb944e08777065a) (w 0x1f1c0bb42e58e76 0xb940b58235045e 0x163c3bc42e5865a 0x2d445e884e709e2)) (q (w 0x6fc0c0862d0cf2 0x42408282fb037a 0x1bf40ac82110426 0x180438e88030ce2) (w 0x181c2728be50f86 0x183c03987fd0ee6 0x1f1e3a887450eee 0x13c436f855702ed))) (q (q (w 0x1da408689e50ef2 0x1ff43b987c709c6 0x1d443bb860f00e6 0xc6c0ff89c10e8a) (w 0x1cec172860506c2 0x155e196816b065a 0xcb42ab82df1665 0x181452e8b768aaf)) (q (w 0x1f8a2abc557065a 0x155e1968557045e 0x1b7e0ec89cb1899 0x155a3e3c4b71899) (w 0x5622abc32d046a 0x1cc07f82130f8a 0x2d43a887370fc7 0x316c13a81790546))))))) (q (q (q (q (q (q (w 0xb543028177117a 0x7fc39d832d0aae 0x155c16a860516ee 0x1b7c0bb49c1865a) (w 0x181c2728b6304a2 0x2dbc3e389988dbf 0x274452e86df1022 0xb9430389c1107a)) (q (w 0x8d4196855705aa 0x276c48442e5865a 0x7f44b6432d8c0a 0x1cc53345579462) (w 0x6dc4d38b9c8dbf 0x1f1e16981730356 0x2c92014c02901c5 0x1b1458240e398b6))) (q (q (w 0x111c05846c582aa 0x36a223c13f028a 0x23fc15082a30336 0x15f451a857a9213) (w 0x270630d89f89333 0x300a4edc61d1191 0x2f1a4fcca2109e2 0x6c4454a4f866a)) (q (w 0x131c2ce895294c7 0x13d2533c5e90986 0x23325bbc1731932 0x123429c4bc7947e) (w 0x300e1eb805297a3 0xd825d8c2cd1761 0x8bc0b48c6392ea 0x32361ee84da9913)))) (q (q (q (w 0x241e0b98b69120d 0x66c23c84270011 0x2fcc44d888b0a12 0x5cc64c450982ee) (w 0x2d861288b6096d3 0x20ec1998af90011 0x78c2ac4af984a2 0x323e28b85ce97e7)) (q (w 0x324615081ab11fd 0x182264cc27904cd 0x119c4484ca78bda 0x190c61044678046) (w 0x13c42b9817706ce 0x13c40048af70406 0x1ed660287b50c3a 0x309c3a084e717ed))) (q (q (w 0x8fc4c14891838e 0x235c433871110ca 0x4043a749838f3e 0x6a41654bf78e62) (w 0xb2e06588a48353 0x64435880d3054d 0x288430d8c050f6a 0x22965788b248d63)) (q (w 0x23fc610c25502ed 0x32b628b8c809957 0x2d1e47f8b471649 0x794021804d027d) (w 0xcf4056860316a2 0x8d45a34cb3917a 0x5ac11d822f1966 0x82c6554cb389ea))))) (q (q (q (q (w 0x2a9e2d58aa69973 0x32ee46387910e69 0x2f6a65ec55d0e35 0x2e5415088990042) (w 0xcdc1b0822f16fa 0x32fe4c7800897b7 0x33060c881b70a19 0x33041058b611435)) (q (w 0x20f419b8cbf09ee 0x78c0044cbf85aa 0x180c6028cbe9987 0x1dba473c2d511ce) (w 0x80c2b74cbf90ba 0x331e2d58b2e998b 0x2f3a019c1bb0065 0x138c5ba42098412))) (q (q (w 0x2dce2f48b7296eb 0x30325e7c5eb17e9 0x18646124bf58672 0x309608a8ca2981b) (w 0x27a2465c5eb1195 0x17a45cf49e98bd6 0x31a62f78c68973f 0x2b72196c52f0659)) (q (w 0x17c45624add8132 0x2e8e0b98ba2958b 0x2a8a651c61706a1 0x14cc6304aa3800a) (w 0x2bf63098afc98c3 0x2d125b3c5eb16cd 0x17bc49f4b4584f6 0x2e7616b8b9c927f)))) (q (q (q (w 0x2daa3e3c61b0f8d 0x18344cc4b6b82e6 0x265e30b89969333 0x332627885e70b3d) (w 0x1f9a5d1c61b1745 0x183c39147e78bd2 0x2e7630d8b9c8e47 0x2a725b5c5eb16d5)) (q (w 0xdac4d14ccb8096 0x268e1e1842f087a 0x29be4ae801f14dd 0x7a20fec1fd02ed) (w 0x15743ba4ccd83ee 0x172451a85fa999f 0xb04384880109a2 0x22ac38e88d71732))) (q (q (w 0x1da2668c5ab0652 0x157453089830bd2 0x260e30086390652 0x18043db8c7b0e59) (w 0x25fc09785fa94c3 0x3fc3a84cd38aba 0x200c151815504ba 0x335641c87c3016a)) (q (w 0x130425e825f023d 0x5ac530411f8b4e 0x2bf266bc76702b6 0x1da237ac55d0dea) (w 0x2bec3e14cd98da6 0x1d9c58f872d0176 0x8fc4738c9095f7 0x1bf44ad85910e6e)))))) (q (q (q (q (q (w 0x16ac3e1871d0d92 0x1dec3bc8769081e 0x239e16a820b0ece 0x1dec3bc88411731) (w 0x239e4738afa92b7 0x56423f800f166d 0xa8c05a8b5908b6 0x8fc12683cb0996)) (q (w 0x103c2c884ab094e 0x1da43a885ab021a 0x200c3b3877b0ef2 0x1f0c09286fd1036) (w 0xb54473871d11ae 0x2f6c39b424d95f6 0x1724155815d0f1a 0x2c7c3968c3914c2))) (q (q (w 0x1c1c3b3877b0416 0x46418a43cb8f3e 0x66c57c48e7866e 0x2df40bb82a111fe) (w 0xb5441e822f046a 0x1de43bb85ab0796 0x17c466b820b0ef6 0x2da44ba43cb849a)) (q (w 0xaac3b9822f06c2 0x33444558b2f0e6e 0x1d4458f872d0b56 0x335c1e5877b0eee) (w 0x6945e54a618ef2 0x13445d28a350b96 0x5dc135833d0e6e 0x16ac4f985fb046a)))) (q (q (q (w 0x1c4438387670eee 0xc6c38f87f90f3e 0x298416a836103fe 0x13463bc877b19ae) (w 0x1c6c26a83cf1331 0x147c22b840b174a 0x172405d82c10592 0x2c7c3968c3919a2)) (q (w 0x4943cf87070de6 0x1dec2d587510e3a 0x301400449998ef2 0x8fc2aa88ff077a) (w 0x23cc2ad81bd0eea 0x3fc2fd8a0f108e 0x211e301820b0652 0x1fc00480cf01d9))) (q (q (w 0x28d60a18149022e 0xe64511829f0a21 0xa1c62f80ed1966 0x25fc2de802f0eea) (w 0x28d426484d71352 0xb2c4238737015a 0x82c117823502ee 0x1dec2d587510eee)) (q (w 0x19f21ccc2d50ef2 0x3152423c17116ee 0x23fc15183bd180a 0x23cc0de823f0aaa) (w 0x295439b80ff1422 0x156c2ae8775108e 0xb541cc831b0bf6 0x1ddc3a885ab1332))))) (q (q (q (q (w 0x180c3b3877b0ef2 0x180438887ed09a2 0x335c105879f11ae 0x8ec1e5824d093a) (w 0xccc3e38176849b 0x329c3b4439983fe 0xf2e3a887370da6 0xcf45ce8c711149)) (q (w 0x283c0e387750796 0x180438887ed1036 0xe643a8879f11ae 0xb5c0ff831b0ef2) (w 0x335c12689c10c36 0x5cc0db8b9c8797 0xa0c63085de89a3 0x1b4e30d82d704ea))) (q (q (w 0x1b4c5ce8527168d 0x27041cc84d10796 0x335c105824d05ae 0x1f643eb8ad4849b) (w 0x2cca1e5c55d17da 0x335c1b086d3859a 0x2db44fc81e88f8f 0x2d9444c835d03ee)) (q (w 0x1dca3ebc20b04ba 0x1574448884795fa 0x1ddc54886350ef6 0x242404d85a69123) (w 0x9543da84f10546 0xd7430181771956 0x82c4488775045e 0x1dd23dac24d0ea2)))) (q (q (q (w 0x1f5c3da43cb8796 0x8ec11a824d0f8e 0x260c19e87368f6b 0x1ddc3ba875102ee) (w 0x1ed40ff88c9046a 0x9361268a21049a 0x2d421e5c3cb0ef5 0xd5c1264207840e)) (q (w 0x1cea126c23b0f6a 0x96c00443578446 0x1f1e114873a8f6b 0x65c5a647d7849a) (w 0x1ddc66387729123 0xb341b049098ef2 0x874111817706a6 0x260e2f6855086a7))) (q (q (w 0xd84111821d12e9 0x1dec37a87749333 0x1dd237ac7770ee6 0x283e3bc8777154e) (w 0x1b7a51ac79f0e22 0x57439b46df82b6 0x16ac3c687aa94c3 0x1eae3bc87770ef6)) (q (w 0x2d8459e4aa78556 0x2b562f5825d09e6 0x1bd257cc18b02ed 0x6ac5a34afb93ae) (w 0x2bec3a84b25964a 0x1de466c8736966f 0x18e437a86090bda 0x206c3cf87110c02)))))))) (q (q (q (q (q (q (q (w 0x335259bcb3711ae 0x2cda5acc73700e6 0x13ba59bc6f51442 0xd9431886d702fa) (w 0x266c2e585b10d3a 0x120c31a87a50e0e 0x7b4548879f090a 0x5dc396878d191e)) (q (w 0x31720bec53f0ee6 0x1fcc57944ef82e6 0xb2416084850906 0xcf41148b248583) (w 0x2bec59b816906c2 0xb2637a8a21154e 0x18c236fc6df0e75 0x1a743ec8a0f0662))) (q (q (w 0x120c26986f30e22 0x7b465e879f090a 0x5dc2ae85ab1156 0x1dd439b87790e5a) (w 0xb4c16a82cd0556 0x1b343bb89d70dbe 0xcc616489d709ee 0x1cdc3a883291469)) (q (w 0x1d44194895a8907 0x120c30485ed0e6e 0xb4c5b443318662 0x108c2f484bc8907) (w 0x132442083a9090b 0x3fc2ae867f0d06 0x1cdc3a887750652 0xca407f82fe89a7)))) (q (q (q (w 0x2324269873a8cff 0x1ddc3eb83311442 0x166c1118b4c8dbf 0x18241ad81970542) (w 0xcc616483310dbe 0xd840ff83331661 0x30ec30046df8662 0x1b7c07181790e76)) (q (w 0x1b4e369833106c2 0x2884269c4d30eed 0x1f5c36988c90e76 0xb26164833106a6) (w 0x19c43e6433182d2 0x8bc5aa8c6286a7 0x1dec1648331046a 0xcc61668a528593))) (q (q (w 0x2332164c23b0591 0x108c2f4811f0f92 0xca45dd8684823f 0x1da44208831038e) (w 0x1b4e3a887370eea 0x1b2458246df8e76 0x1dd43ebc7c30deb 0x1da411f89168fb3)) (q (w 0x172c2d48b730b42 0x180438e86390e12 0x1ddc3bd87750f1a 0x1402507c4f30ea2) (w 0x11dc153836f02f2 0x1cea51ac0d305aa 0xb043964a53849a 0x1c7c31a816b0583))))) (q (q (q (q (w 0x1dec3d5878d1212 0x2e42553c61d0eee 0x2a9c1644afb84b6 0x1dd46698bc8954f) (w 0x20043e188030b56 0x1de43bb877b11ae 0xc445c88cc2964b 0x163c203823f12f6)) (q (w 0x25ee46b86fb0b1a 0x2adc0aa80b701f5 0x25ec27586d900e6 0x1cdc3968b250a7e) (w 0x1f0c0b4816b1006 0x180c3bc877b0b56 0xd7c1ac815b0c3a 0x294c55384f90592))) (q (q (w 0x25c00440b78e76 0x1efc5bf83131132 0xd641af80b704ba 0xb0205bc2c90c06) (w 0x11ec36d8635146a 0x1eac484871d0e3e 0x1ddc3b9877b0f1a 0x3ee52982c90c3a)) (q (w 0x34c396815d156d 0x1cdc1178b95016a 0x2dc164835d17b6 0x2de39d80fb14a6) (w 0xb2456a835516d9 0x142459e416b816e 0x5ac4fc890716c2 0x180c05b825d14a6)))) (q (q (q (w 0x259c5a640b78592 0x564108817905f6 0x1de405a80730426 0x5ac60f82a682d7) (w 0x200c54887f90b56 0x1de446b86fb0f86 0x120c3a887770ef6 0x1cec30e80fb06ba)) (q (w 0x2d6207dc2c9016e 0x3ec0ad835f02d2 0x32e20b5c2c90e76 0xb0639d822f046a) (w 0xb54169817d141d 0x180c16082ab059a 0x18743bb877b049a 0x161416480b70e76))) (q (q (w 0x156c519417d81f6 0x243258af71002 0x2d406b80d51976 0x19fc3f787ca8583) (w 0x57416082a3047e 0x47c39687691082 0x134c39b84f10d62 0x18740be80fb0ea2)) (q (w 0x2dc39d82c9049a 0xf3431f8054823f 0x13b419381f50dae 0x18d45f685490796) (w 0x192c32688651002 0x1563ba81c70aba 0x1ba20fac07302b1 0x4343b488690752)))))) (q (q (q (q (q (w 0x31e40fa80f9029a 0x354004803500aa 0x1d4439d80b501ae 0x157409484f90b0a) (w 0x286a02ac7770eea 0xa9c151819104aa 0x289202ac0550583 0x15cc42283671176)) (q (w 0x218457b8209045e 0x180c06b80d50012 0x1ac416084f10c3a 0x3ec0b5811f00aa) (w 0xb24126861d02fa 0xb241ae80b70e76 0x36c04b8b2a80ab 0x85c18840b78546))) (q (q (w 0x15207dcb6f0542 0x1cc10a411f8452 0x97443f888a82d7 0x96c06a888082fb) (w 0xaa405089ac849b 0xb4e3da83128583 0xb56053816501d9 0x4fa1aac1e11801)) (q (w 0x96c18c435982ca 0x17ac446435f83be 0xf3613b81468797 0x10a612f842914d1) (w 0x10c41b4843b1691 0x93612680088877 0xd7e2f7835f0011 0x160221dc43b14e9)))) (q (q (q (w 0x1c54e448383c2 0x17c4169831500a2 0xd562f6835489a7 0xc629a8031074d) (w 0x142604e809f0b4d 0x18fe027804d1455 0x2d72358c44111ed 0x1f2426d47ab89d2)) (q (w 0x21fe20989dc8f7f 0x220610d81b31555 0x1cc2446c02508ed 0x29ba45dc323065e) (w 0x77418c4907800a 0x259e21385a69213 0x47454e497b84be 0xee425e49dd800e))) (q (q (w 0x20b616e882c897b 0x22d24fcc39b0711 0x242c5b444bd897a 0x225443985a09217) (w 0x149c27f48738bc2 0x32fc3b64a0f9772 0x200440d84a71457 0x7c00d84769467)) (q (w 0x1574307892c946b 0x1d84399875b0ebe 0x294e08684a6925b 0x1c563ae880b0e29) (w 0x1dd43968bbb114d 0x1cc3fe48a78e8a 0x1df63a3877d14d3 0x5da38acb170e29))))) (q (q (q (q (w 0x4343eb4a6f85c6 0x2a765f4875c8faf 0xc8c48e87eb10b9 0x1ddc3b487751776) (w 0xcf46224aa78eba 0x1ec443187c695ab 0x2eec2ae891d0d8e 0x2bde3bb87690eea)) (q (w 0x1ca239ac15f0e69 0x1cea592c73302ba 0x434342822d038e 0x1dd43ae8bbb0646) (w 0x1c92595c4c90ed2 0x2cac553472582c2 0x1a12553c5e70992 0x2172342c1030652))) (q (q (w 0x1c442a48b0505f2 0x1f0c3cf87b10d92 0x2cae2ae860f1522 0x1324553823b15ed) (w 0xc8c5154aa78bce 0x31243b74a2b8eb6 0x17ac553875095ef 0x2cde64b8b9a954f)) (q (w 0x1e265e680b90f11 0x2d261b3836909b5 0x2cda5aac5b71229 0x2c5c2648b59821a) (w 0x1fea5b4caa70646 0x1f5c3af47fb8306 0x13c41f187be96ef 0x2da43ae47bf930e)))) (q (q (q (w 0x1cc39d4b918ed2 0x13245b48b76972b 0x251c49b8c8c96d3 0xf741f1853a926f) (w 0x2e6e11d8b9096ef 0x8c41ad89ed02ed 0x5da1adc61d046e 0x264471461d95aa)) (q (w 0x14cc4e949ed800a 0x17844f687dc93a7 0x10f422285a3126a 0x2c14191875e8fbb) (w 0x24d646b881b166e 0x170256ac3ad1655 0x43449a4b2b84d6 0x24d655384c91042))) (q (q (w 0x132449a88d91455 0x2cda46ccb9b1042 0x2bda49ac3290206 0x235c40d877515aa) (w 0x1da45cd84c91042 0x2b56191875c9457 0x2a9c264882116b2 0x5fc14b4af79736)) (q (w 0x101c529417f8572 0x2d2426488f7173b 0x28ac3df88d71036 0x2ee65cd8821154e) (w 0x31340d9870b02ed 0x101c1d4816906c2 0x2cdc25384a90636 0x235c40d84dd0992))))))) (q (q (q (q (q (q (w 0x2ee4302810d1042 0x2e6c5538a2b15ee 0x1a641b980388e17 0x16c44c3816f0ed6) (w 0xd8c1fe855b0aca 0x26444cb85ff0bfa 0x1f0c34988010d5e 0x14fc264860111ae)) (q (w 0x1dc43b788210646 0xd8e38587688073 0xdce55387bf16d1 0x17f22d8c4c91739) (w 0x181443a85a915aa 0x20045a485b111ee 0x13241b988d71036 0x1b521b9c3631736))) (q (q (w 0x17e458245b18132 0xb745b145f98aba 0x21743f58b048d33 0x183c30887608dab) (w 0xdce5cd83730e17 0x1dae2ee85050b3d 0x186c2f082e11435 0x16dc50d47eb942e)) (q (w 0xd8c1b98a170fd6 0x186c17388768fd7 0x1cec3eb877c85cf 0x14e458c8177043a) (w 0x31340bb477d85ce 0x16dc1eb877d05ce 0x2d2443a87dd06da 0xbcc55384c90fd6)))) (q (q (q (w 0xd8c1b9861b1736 0xd8e3b48b9b17c2 0x1dda1b9c15f0e49 0x2c5c5ac4725999e) (w 0x13244fd477d95aa 0x1da45f58775075a 0x1f762ae88628faf 0x32523ebc7d71721)) (q (w 0x18a43298c3302c6 0x2334273851d0cae 0xc9419383af080e 0x1b6c5ac891d14a6) (w 0x1d1446b871d1036 0xd1c3b487730ef6 0x126c40f811f01be 0x1cc3e341638252))) (q (q (w 0x2e43e1880302b2 0x288228ec10d0e8a 0x1f5c3df81630c36 0xd8c22084dd1692) (w 0x58e5c884c9154e 0x1d6a329c8bd0ce5 0x1efc5bb877d0072 0x126c172865311b2)) (q (w 0x2a9c26e86050992 0x11040b184db1692 0xeb4361403986c6 0x195e54a875c8ca7) (w 0xa8a3bec7cb0ed1 0x1fae16b82a7149a 0x1cb43bb860f0a39 0x2e4411d87eb0ed2))))) (q (q (q (q (w 0x12443eb87bf0a9e 0x136c38183e30072 0x58c30284651692 0xe61b18441154e) (w 0x1dd20b1c38109bd 0x57c39b4363915e 0x3ba28ec75d09bf 0x11d23ebc0a7019a)) (q (w 0xdcc59247eb8ed6 0x21942d487a290c7 0xeb446b8cbd115e 0x222c446817c8f47) (w 0x236608089e0911b 0x2d2422089470935 0x251e12c8aaa923b 0xd8a4c3c98d1419))) (q (q (w 0xe43a84991880e 0xc544a3831293c3 0x27ee3e8870c928f 0x1dec506c8290e89) (w 0x7a2515c75d142f 0x222a526c05700be 0x303a529c19b01ae 0x2bde5b289e7009a)) (q (w 0x2bdc19c833b1909 0x13745538a2b14a6 0xf7448e4b1993c2 0x24dc220849109b6) (w 0x2caa49bcb19123b 0x11c42d1824f0882 0xdbc172823f0302 0xfdc3968679052e)))) (q (q (q (w 0x1cc0b0814b0216 0x18cc3568407160a 0x1c7438f88af1036 0x1d1440583ad11ae) (w 0x161426487750eba 0x24dc01c873b162e 0x2daa49bcaa7045a 0xce419d81770366)) (q (w 0x1d4449b8a5315ee 0x1da401c84dd154e 0x2644466491d923a 0x208c2798aa70f92) (w 0x1d1249bc4c9123a 0x2c5c4c8c77314d2 0x29a6116873b123a 0x274a2ebc93d0bad))) (q (q (w 0x175445c49d38c32 0x232c2eb89d313d6 0xf74534825d1142 0x186411689e109b6) (w 0x247427987c9126e 0x5da45cc769154e 0x22e248ecc8b04b2 0x303c4c348b98476)) (q (w 0x1e8c3bb4937931a 0x208c2648775130f 0x222a4e9caa71172 0x1c6442e49eb88d6) (w 0x1c663ba87770ca6 0xbac534c02d01ed 0x1c6618d87189633 0x139c2648695126e)))))) (q (q (q (q (q (w 0x14bc1438176964b 0x1f3c09a81d10bb6 0x24dc1898311070a 0x2209ac5950b3a) (w 0x774461852f170a 0xce419d831902ee 0x109c2ce8135026e 0x1d443048b25026b)) (q (w 0x1f3e1c287ce8bb7 0x1f3c49b833b17f9 0x4d44f485db0bb2 0x86a09ac7510c12) (w 0x144400d852f1556 0x176e1c2819908ea 0x14bc3e7c1b30bc9 0x176c49b833b02ee))) (q (q (w 0x1dd22edc60513d2 0xc44375c1bd0dd6 0x165444a867509ce 0x13242ed84070b3a) (w 0x87c0bb45db8c0a 0x6645c2852f1187 0x6346394aab926e 0x5dc19d8aaa964b)) (q (w 0x117423189e9164a 0x4d63a881350bb6 0x176e1c281990a25 0x24dc19d8b1102ed) (w 0x1d4409a8a5b0bb6 0x13744e988b90072 0x4543e84135954e 0x2aae57b831115be)))) (q (q (q (w 0x165c2f182eb15d1 0x5dc56e81e91132 0x2256fc47313d2 0x2b7c0eb87d1182e) (w 0x11cc4f486091556 0x11c4282869515ee 0x2a9c26e81350ea2 0x328a555c9d30072)) (q (w 0x1ddc53286530dce 0x56c373c7750eba 0x2408a8447888e 0x333418b4adf89ce) (w 0x1fc4223800704c2 0x12444f484e715ee 0x212595c9b307ca 0x542238b378262))) (q (q (w 0xe14529895d08f2 0x1e141f28b2b000a 0x27a455584911366 0x274c09a84e70ea2) (w 0xe445c8aa709ba 0xc5e3758316888f 0x22542f0817505d9 0xeb439285448dd7)) (q (w 0x129c36387b10eea 0x101c2ce831701f2 0x2a9c2738751088e 0xc5e26480391172) (w 0x165c0218adf0fd5 0x2406c82590b3a 0x1fc45288313062a 0xf74340444795ee))))) (q (q (q (q (w 0x11142cb84db18ea 0x144429782ed0bc2 0x11d400a801b0042 0x1d44529838513d2) (w 0x5630282e50072 0x16742ca86eb1915 0x294c1728605002a 0x1b9a00ac0390ea2)) (q (w 0x543ae872d02c2 0x1814172844714a6 0x4d42738751062e 0x22e455384dd13a6) (w 0x1240da40158072 0x139c38c8014862f 0x178a00ac4c91172 0x14bc574859909f6))) (q (q (w 0x5dc29784fe888f 0xc4c18a87d103ae 0x13ee3a88a5b0fe2 0xc1c28a6b0a25) (w 0x2c6422344fb89f6 0x5dc18b80070632 0xc5e19d8a5b13f6 0x296c18b890d02ed)) (q (w 0x14bc28743178676 0xc1c2817714d6 0x4ec19d8139062e 0xf941ee84fb026e) (w 0x5da09dc75114b6 0x1fc44fd4317984a 0x166459b870c888f 0x21cc010801708ea)))) (q (q (q (w 0xe145298a970a26 0xcb418b84470ea2 0xf7409d860505ca 0x5e3a88a5b07ca) (w 0x29943968073155d 0x1cb40b0875d0e8a 0x124458b873b0eba 0x9742eb88a08277)) (q (w 0x136c3a880170276 0x274c09a80150f92 0x22e426e8039154e 0x1e8c3ab40158ed2) (w 0x14f200bc8210eaa 0xe140cc85110446 0x4d63a88337126e 0x111c18a81d71661))) (q (q (w 0xcdc3f8831304b2 0x22e45a48135002e 0x542648aa70072 0x34424d413b89ba) (w 0x111e34a84790882 0x132441080f91159 0x2d241c28447080e 0xc4c2ce87ac89f7)) (q (w 0xe400b833709f6 0xe1422384c9154e 0x22e400a84dd1692 0xbc448e44478276) (w 0xbc630283610366 0x4c418a8c6f03d1 0x294c22382e505e2 0x5c19b813b0006)))))))))) (q (q (q (q (w 0x2a9c2648b49026a 0x5445c84dd0072 0x8bc55a40178ed2 0xcdc30d816906c2) (w 0x5400b87510263 0xd8a00ac4dd0072 0x233420388210992 0x5427987c91172)) (q (w 0x1e8a00ac769154e 0x1d5c30787550992 0x1dd43858986802f 0x4c426488b9154e) (w 0x22e426e8039002e 0x563b48015154e 0x5e1f183d71029 0xa52098c22702ed))) (q (q (w 0x1d1440589031252 0x1c7436d86330ee6 0x19cc3bb877b1046 0x139c11f82591856) (w 0x1f242208bcf0b46 0x5c26d843d088a 0x278400a8aa70f7e 0x4ee21e86b0826b)) (q (w 0x4d439d881f1321 0xbc655380150f7e 0x5da1b1c61f0c11 0x222c24d818f0c86) (w 0x78c126889b111a 0xf8c1eb8c690aaa 0x1efc5a4813b09b6 0x2f3a126caa7002a)))) (q (q (q (w 0x6d2223c43d088a 0x11ac0be888b003a 0x181463a8b7718d2 0xf745a484dd049a) (w 0x2f3c26d83d707ca 0x543df84470dee 0x2042126c25d154e 0xcdc02a8a4f1762)) (q (w 0x1bdc5e78427049a 0x207c178825d088e 0x2a9c4f081350f7e 0x1cea02ac01509ba) (w 0x278409ac0171322 0x1efc09d84db162e 0x1b745a48aa7002a 0x30a2126caa700aa))) (q (w 0x10f422289e9112a 0x181400b84db1366 0xf960b08ab085e3 0x1d143ae872d00e6) (w 0x13ee12c87928937 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,1094503367144325335),(11,1058467422225785007),(20,46528334626506628647488815721754034182),(24,596752388752168830615831494825),(25,128103306305670),(28,1094496220117393467),(42,1117026313083502807),(51,222654258888719),(54,1360119526213394470),(73,8117414157133615882380),(85,64383048328715367900954771),(91,41542715769455781328310738346728161414),(100,118477903405421912725274630),(113,8929075414271926919334),(125,619026846056123071536641179816),(126,8191345281055143190685),(135,27202970889757340920266758),(143,1117014766332076160),(145,119859250954395),(146,3449175),(152,132503232176300),(154,71032878400041600549306496),(157,8486502194534135013576),(177,8191322754810601742471),(181,166029410254886),(183,222104838832168),(190,73450729886136376067539078),(191,11437526317883373985814),(212,31736664204860319722733592),(215,126455515504777),(218,594274090083935937877033205900),(225,264944558653512676857186967592),(229,17531121683048928624328710),(245,8633913992245169733770),(247,18438258805648117498970122),(250,157233317101590),(253,67404514305009850864844948),(254,130304208887976),(258,4462605538907061055616509398958228),(259,75566719230552023475134634),(260,16108069005),(263,73753441132048326315131060),(294,8966117540450784698550),(295,34456525915544701768908806),(320,121508719665298),(338,828762948696719399),(352,8929174493463661822102),(356,9445849980505622503552),(357,828762948898070675),(361,75564800543959784178663558),(362,6789108968389319221384),(370,14966702233),(371,136903694753961),(376,41377150591097325455742938151986356399),(395,8228090128972100378763),(406,9187519004481060266153),(408,9445602261084834889885),(417,77378373736319416909693084),(425,1950117466483318798),(426,1058470171944280203),(427,12953395246),(428,6936682921528952782988),(429,9187573055922455978145),(431,71031291808897980798419078),(433,1126036262392414400),(434,222656742391880),(441,85772108046369),(446,127004733890631),(454,7969817691493806317718),(460,1121502422772441271),(463,1094495120404390089),(473,1558304301049856011),(481,75566497802060347382907018),(485,1094477526070542490),(486,66497856869826268782346380),(498,576496490122518542),(504,1504261105521393734),(512,16174973137),(523,34458149440711615975153682),(532,1094498968963309715),(541,599232500440088165882096926854),(545,136355885498585),(547,1094496219781619895),(549,73752592532275843088703636),(554,1540287703315832914),(563,14564253847),(577,1157554312018518155),(578,8966117539901095993546),(587,136354006221005),(588,119311374590104),(589,864791194214858799),(606,75566497802060897743159435),(610,9224358440632226390091),(616,1121529361075724457),(617,4908892835657731628581331590660230),(618,3431499767861029175324),(622,14832844956),(623,10469515297),(631,8929061902373466005673),(637,9224466514930870689819),(640,13208413754460270542886),(641,1612398074918617126),(644,1126033512673271955),(653,36573880323514957748928556),(654,12886179873),(658,36271648864101102147436584),(669,77380403125894095123906760),(683,1094503917571096749),(696,9445818461907851018441),(704,141303016603818),(710,576524531696156754),(728,102266997989527),(729,297140974715045566830726447156),(738,940945655755205035361619640377),(743,576527279736946744),(749,1040455773166362759),(764,38689906381258822146285594),(768,3539072),(778,8670987650769452613770),(782,77380439803174271895994525),(784,213856219643910),(785,1666398390298755122),(786,216055242899462),(787,218254266155014),(788,213308745809960),(789,34456525915544702910005266),(790,222652312666118),(791,224851335921670),(792,224853617901608),(793,3449143),(794,3481969),(795,157783073013774),(796,3547451),(797,38689795673764535720362044),(799,9482752486300475154571),(801,1094492919233421465),(802,3514649),(803,614090803558139169737283010694),(804,3383583),(807,70371898556442),(808,2351232),(809,1630365194696540251),(810,9482684926257677164683),(811,105557076099114),(812,3911169165217732329512),(813,3186987),(814,8228094636420488282251),(817,3252579),(819,504449343190302792),(822,1855553419583389728),(824,3547439),(825,12953485487),(826,103916399558813),(827,38690090808156164995727385),(828,576491542320398358),(829,3547447),(830,75566571647587284057178284),(831,172627285393437),(833,32644945066126123295170586),(834,3394610777814538207261),(835,13208332681419566800943),(836,175926223003704),(839,38688024574639534548189198),(840,4722659247633897537550),(841,3547457),(842,999917878962176135),(843,4206317070399232901192),(844,1121514516997619865),(845,75566534695549045162262733),(846,224306009833544),(847,633900563716334017194692632755),(849,9150679564477508780242),(851,3023183),(854,3481935),(855,3514703),(858,3187027),(859,9224462037722206527627),(861,576517933821083686),(862,3514711),(865,1630365194696540234),(866,3948017612969488891918),(868,3514715),(869,481935190055428110),(870,9150666051479267631279),(871,4722776358269995270214),(872,12322906983029065572432),(873,1053962172055650351),(874,4169446096402129584154),(877,3449191),(878,137455665397953),(879,1053962172055797916),(884,3984978645767281827854),(888,75566866831521260429058230),(890,1932103070188789786),(891,74962440756647601322213550),(893,3416435),(894,3449203),(895,34760233285634986286137366),(897,121510599155912),(898,1053937981860438171),(900,3449209),(903,9224425995178608017555),(905,70375992688700),(906,136352328237115),(907,70373106745376),(909,70376529690716),(910,3440768),(911,3473536),(912,4722884453457749278807),(913,7584178256),(914,16108044397),(915,117659959230487),(917,360328655274328078),(922,981870486714064929),(924,1080983767806246939),(928,70371898638374),(946,981902378725490711),(949,5192915903819105695288299819253959),(958,1288149344155197472),(962,14832836817),(963,2629919),(964,38688024574643932191997977),(965,2548015),(966,136354877808745),(967,1116998273120780461),(968,1288079525166710806),(970,12482994203),(971,1094503917638443206),(972,119311441690777),(973,13872496542763753201752),(974,1035947773545725979),(975,3383424),(976,75566829901983425337139375),(978,3481959),(979,4722884455657577693222),(980,100617260703894),(981,13355960682153648021546),(983,119311240405195),(984,3481963),(985,71334740879533037279838348),(986,842273747645841542),(987,3547423),(988,1058448728514674830),(989,1360143716006092842),(990,39216688545572550453213186462837874828),(991,9224466540772347060442),(992,828762948495417479),(993,3506304),(994,2482463),(995,1581102),(996,1126033512673812693),(997,1288079525166833696),(998,1360145915297783822),(999,1153058409375531177),(1000,1094477525801844870),(1001,190767415115790),(1002,136355885252793),(1003,65289927079803932852248712),(1004,1053912687723634714),(1005,999917328803635350),(1006,13355951674953587712047),(1007,38688024574646132423262234),(1008,9445854489604284416153),(1009,265738219088486422),(1010,93693927983656080322551830),(1011,1094495120403939478),(1012,120407060603014),(1014,3416379),(1015,2580767),(1016,102814874558598),(1017,4169455099202062680104),(1018,106115288629401),(1019,1094495120471548102),(1020,3481903),(1021,4722830383870988599310),(1022,576517380843626510),(1023,1040432131183337622),(1024,3416445),(1025,3514655),(1026,9445854496201354182809),(1027,5192913426124863505728079415009431),(1028,136343804387383),(1029,136352328237113),(1030,1126003273486450861),(1031,1126006022265520301),(1033,842267148361449518),(1035,98416693690502),(1036,1094504467595583658),(1037,3416411),(1038,184170345349134),(1039,2031745),(1040,16644964481),(1042,4362338333),(1043,1040432130981970062),(1044,66524816007200),(1045,128650578813027),(1046,616559429491433382307091914888),(1047,66196252509633430609363084),(1048,14631010331),(1049,134705141162158),(1050,8191327264458348347539),(1051,999917329071677587),(1052,70370891841550),(1053,9224241334399477915818),(1054,842274297670213779),(1055,1126033512673747122),(1056,14631010397),(1057,72846304000435343800713352),(1058,131957301846188),(1059,1657451114830635116),(1060,8486484158686758821927),(1061,65289669010057027776749704),(1062,1126002723596443802),(1063,9187564038827596390553),(1064,3099395317538511470598),(1065,1918659564040838266886),(1066,32340684347767820887670790),(1067,11142315338119445266446),(1068,1612380482732572742),(1069,9150639008432972570679),(1070,1711429987989159996),(1071,1126029114626760843),(1072,1126029114626662539),(1073,105563586494497),(1074,3416427),(1075,4722848401019082522671),(1076,1094495120404332698),(1077,202317723689040),(1078,864776894657568827),(1079,8191349782456284315798),(1080,9445854495102983667924),(1082,77380440032895240448442568),(1083,1153058408301527209),(1084,1914089222441615402),(1085,233649375363086),(1086,8855495625551522644155),(1087,34759827421229969580310534),(1088,6899915548466227757198),(1089,17833685210871661313736710),(1090,146093549247474162482050031626),(1091,136355885252797),(1092,58337054090517623562469515),(1093,1094477526070509718),(1095,9224241334398806737050),(1096,74962256293718160435437736),(1097,8966135555399117086874),(1098,1153058410180837545),(1099,999917328870744214),(1100,1157528470878044299),(1101,118209782145162),(1102,9224371956382669840538),(1103,1288077324331466777),(1104,1094498968359362743),(1105,124807925784691),(1106,5192913425823259307678022973710516),(1107,579421831558026406500090994720),(1108,576527280542253112),(1109,66528171720760),(1110,576511335945879578),(1111,576519582350270546),(1112,3357685765020355543046),(1113,1292566082363932698),(1114,75566497802060897743159500),(1115,1441237647028060192),(1117,102265050898493),(1118,1153027619626918041),(1119,27506272503542194532073478),(1120,3948017612969488916494),(1121,12081029288),(1122,1126034609567867050),(1123,1288061931168702486),(1124,140753797628091),(1125,1099011914909311159),(1126,9224489063168194805970),(1127,70370891874326),(1128,7453250304037310546059),(1129,8966176068551893532811),(1130,126455515504774),(1131,3408000),(1132,1288079524898250777),(1133,70376529690684),(1134,576509136654090262),(1135,576517383058546710),(1136,75566534713553545852207242),(1137,69521204589670402100478086),(1138,100616656593031),(1139,9224358431288592777373),(1140,6789122479188201341063),(1141,576509136654090295),(1142,119861063278730),(1143,137455665553630),(1144,619043470557219367043693174918),(1145,576493741612089370),(1146,576493191252230170),(1147,8486502191785355919560),(1148,224854490456104),(1149,1950088878576943126),(1150,109413756493959),(1151,8486331036855090659496),(1152,1288077325875019802),(1153,13208413754460270772294),(1154,100616656699542),(1155,73148203422956718444896391),(1156,9224214307853374275723),(1157,8929264587446643253417),(1158,1121523315976364201),(1159,9224493566767821938869),(1160,8966176093294126874824),(1161,1044962122311319752),(1162,1121530463808970968),(1163,11585037213481465954351),(1164,1080992019110232231),(1165,9224493566766748197045),(1167,1121529914053189854),(1168,8191340772507713495179),(1169,119860459298951),(1170,1396163716999209010),(1171,9224435015574619898060),(1173,9224241334399142174874),(1174,72544183234994528905068603),(1175,1121528814205984976),(1176,101167352135815),(1177,1657386792527921232),(1178,75566829420045482206912541),(1179,75566829690313692289409158),(1180,3210111812980367835146),(1181,190222692999197),(1182,119861331779735),(1183,8855495625550381531290),(1184,70373106712608),(1185,186368428949510),(1186,8458383848191200415913752257855514),(1187,75566829690313692289499290),(1188,8523395679382683172999),(1189,1292603469584891964),(1190,576490991020883993),(1191,15975456864322930016288),(1192,91282533493058972573622286),(1193,9224453029973129404618),(1194,9224457533572756398253),(1195,27506272508045244336586758),(1196,3357699280767241740306),(1197,1117025763125854268),(1198,999917328870269063),(1199,14020102020550821240924),(1200,73148203422957272563351750),(1201,1085494518957662409),(1202,7674566196924746129544),(1203,9224466535823470641299),(1204,1121523315976626377),(1205,1153054011597332679),(1206,1094504467595583690),(1207,8191327264457341984921),(1208,183624683593798),(1209,1085496717980950733),(1210,869298643475431581),(1211,8191322758108935299207),(1212,7674768884197953224840),(1213,9224466535823470682259),(1214,1053967119656853683),(1215,14020070494803673833564),(1216,1116998272918495291),(1217,1062978719844098218),(1218,127008761258150),(1220,8523395679932774531207),(1221,75566792792319196128297106),(1222,9224218816400803995787),(1223,1058449279075721355),(1225,4362559520),(1226,27506272508045244403736594),(1227,940931148387079202435282509884),(1228,9445602261634188050589),(1229,202317723664461),(1230,73148535482366097423524041),(1231,1666466566462398514),(1232,9224371956933029216331),(1233,5071201634622283518270374233129098),(1234,5071201634622283522776726666641612),(1235,1094477526137757862),(1236,121510733349021),(1237,8560329705972183711912),(1238,8929061901822569136274),(1239,157240564826126),(1240,1540294300318351379),(1241,136903762043084),(1242,1044962122311344342),(1243,136903761952921),(1244,9445854495102983708888),(1245,9187568552323835470040),(1246,1121529364297220297),(1247,1121528814138802395),(1248,1121502422705299616),(1249,11806492703664504242208),(1250,8966117539901095518355),(1251,175926223003680),(1252,75566792796825545340256426),(1253,75565907420664551783612572),(1254,9445854495651665469621),(1255,8228090130622240235674),(1256,8228117154419229040793),(1258,105556270645270),(1259,140753260757179),(1260,119311374540951),(1261,1094507215501926587),(1262,619043167846117597221368586379),(1263,9482720952855672873107),(1264,1094496220117393594),(1265,9224439512026951860429),(1266,4722884429816101527578),(1267,9224466514930870706330),(1268,1121529911972421813),(1269,73450471757835527735664806),(1270,69521204589670402100715667),(1271,1126034609567867034),(1272,75566055066682432951656602),(1273,1711434386572542012),(1274,1288077325875019790),(1275,911201249354072746773032345708),(1276,128108541304966),(1278,9445854495651665453209),(1279,9224493566767822184658),(1280,9224493566767822201045),(1281,851282596369686674),(1282,1089990971155439762),(1283,9150666051479267909830),(1284,9445854489054595588249),(1285,12618090910408166268950),(1286,100063678832672),(1287,9187564043226314096814),(1288,576493741612023834),(1289,1950089428668301334),(1290,77380144830936418998681800),(1291,136351656189984),(1292,134706416558269),(1293,12953485480),(1294,851283145454321821),(1295,9445854489602539585717),(1296,140753797734622),(1297,136355549880537),(1298,74962367014719950362837190),(1299,931005870027791523546487750760),(1300,116009685147786),(1301,136352328237088),(1302,75263491412736369298186390),(1303,9224430485583491883162),(1304,1094503917571096746),(1305,1032514536947242088814227193882),(1306,999917878961627271),(1307,224854087524358),(1308,222657211752454),(1309,96718788228419618550841369),(1310,1126002723327918234),(1311,1126033512673779925),(1312,8670956099179688181899),(1313,9224430486133851676826),(1314,1094503917571219669),(1315,1044962122311000233),(1316,9224466514930870689962),(1317,75566534713562343086047370),(1318,1053937981793214605),(1320,1094478076094660755),(1321,8966158069546815512711),(1322,106115557032093),(1323,128107668996300),(1324,8966176092743431536844),(1325,1121529913046163637),(1326,106115557187752),(1327,13872496542763753201720),(1328,10469253145),(1329,8965959893569615552647),(1330,977399328853729337),(1331,601711403312841325522302951578),(1332,7969822195093433688212),(1333,8191327264457341853834),(1334,105565801308316),(1335,1121498023584923801),(1336,98416425255046),(1337,75566829861463123251609746),(1338,8486502191235264069766),(1339,1094498968963571890),(1340,1094498968963571893),(1341,18438037404183536125165574),(1342,73450582456316567458594962),(1343,75566792792319196463841419),(1344,1040432681274695830),(1345,8523413684433464967302),(1346,599229174824033439647664390290),(1347,1040449725651321031),(1348,599232499111764944048062873734),(1349,9261233907786281304210),(1350,1126029110868287563),(1351,1878064824006098994),(1352,3473521),(1353,11437499272096421175334),(1354,35738087735338),(1356,8523395679932774949014),(1357,1040455769877831815),(1358,12886147105),(1359,1089992620221554834),(1360,126456051392551),(1361,9482725465796585349258),(1362,1414162722278776874),(1363,138005018550490),(1364,56826413423925238221193362),(1366,1126029114627170474),(1369,1504258906229702670),(1371,70371898556438),(1372,9224430507026250530986),(1373,833266548458487961),(1374,10469515325),(1375,824256600088977543),(1376,9224489063168194584754),(1377,1126002723126616218),(1378,8191340768108727459987),(1379,1040455773099180166),(1380,1094503917571063974),(1381,1094503917638443174),(1382,1126002723596443818),(1383,9187577549626411516057),(1384,995415378779332754),(1385,1126002722925289626),(1386,12885401659),(1387,73450730043779953600913542),(1388,968374537145409671),(1389,8670987648018593210506),(1390,6936818040514165268627),(1392,9445602263284059644064),(1393,3357699280217485934598),(1394,9224430507025579335855),(1395,1126002723596370090),(1397,1130531065322496166),(1398,1062978720112394410),(1399,77380440032895240448180391),(1400,633900564675690833456655663271),(1401,202317723697256),(1402,75566534695549045161828491),(1403,75566829690313692826280070),(1404,824257699600760999),(1405,968376736571383955),(1406,1657391190910009447),(1407,9224430507024706805930),(1408,7969898751338826875028),(1409,8228225256203448934566),(1410,1558304301117038618),(1411,11585037196439035723823),(1412,4908912643605202259445476209877192),(1413,1117024664621359272),(1414,13355929156955920621615),(1415,1094503917571219657),(1416,1121523315976298665),(1417,9482747978299311702166),(1418,9445854495652739219637),(1419,1572993),(1421,136349643120727),(1422,134704335896755),(1423,136353804386393),(1424,1103483076057931942),(1425,8597218688323234226386),(1426,1121523314097250473),(1427,77380440032896890051510454),(1428,9445777918512933830745),(1430,1121502422637977753),(1431,544999334170386520),(1432,12953485484),(1433,1581236),(1434,65288783476248604570755208),(1436,75263159357832243644145800),(1437,137455128527041),(1438,9224489063168194543794),(1439,73146875099735434166681735),(1440,13208386729564038815782),(1441,224308023345251),(1442,103916131229846),(1443,599232499111769452597506064552),(1444,14832845001),(1445,1630365194696540202),(1446,9150666051479267508390),(1447,96217066496138),(1448,9224453029973129003178),(1449,9150639029324163661929),(1450,9187573055923462799541),(1451,12618554848791562485782),(1453,1558304301049856026),(1454,1630361895557619754),(1455,981870491076845706),(1456,75566497671438364191400110),(1457,968375087236792473),(1458,1094478076094898346),(1459,9150679559526753444023),(1462,8966153550553824026798),(1463,842273747646120104),(1464,134706416476340),(1465,1099011914909573335),(1466,1094495120471548039),(1468,75564763632450092364177562),(1469,1058448728514674823),(1470,106115422937267),(1471,1094477526137757831),(1472,6899911046515666509959),(1473,1062978719843836074),(1475,96218677297291),(1476,1103498469489172659),(1477,824254950485901447),(1478,1126002723126616234),(1479,1126031864010391722),(1481,1040432681274720431),(1482,1425423),(1483,91276076326414622486913038),(1484,66528171753532),(1487,140753797603543),(1488,9445854495102983405748),(1489,1121529363625943209),(1490,7626485627525553365355790273511464),(1491,11437499272096421175318),(1492,136901614297260),(1493,70373710807054),(1494,1094495120404078731),(1495,824254950418882710),(1496,106115288719532),(1497,828762948898177171),(1498,119857236893723),(1499,10552519480646496944142),(1501,14630608971),(1502,837755298705260571),(1503,183623408468015),(1504,1504258906229653551),(1505,1396163716999208998),(1506,67103352950441142341681286),(1507,9224489063168194846930),(1509,20267261990),(1510,11806492703664571342873),(1511,1099011913835569335),(1512,75264487757631218289139880),(1513,1121502422369714342),(1514,118207768879242),(1515,1121498024188764299),(1516,3506368),(1518,9039909001651203514542),(1519,136905640812658),(1520,1966209),(1521,12080996520),(1522,122610243788823),(1523,65894279435249244284600468),(1525,1581185),(1526,13355951674954057474095),(1527,1360117327190106126),(1528,15637840043),(1529,9224430507025579335819),(1530,1157527920719405203),(1531,981886983817609243),(1532,6936696433977169379421),(1533,1630397080600928330),(1534,12081029292),(1535,1474735),(1537,66800715464475091397607563),(1538,1040432681274515591),(1539,6863017558368784269427),(1540,222109000056931),(1541,9224218816401206624403),(1542,1121530463808970936),(1544,1117024664487215270),(1545,9224214307853374431371),(1546,6936696433977169445003),(1548,1058466320700645515),(1549,9482747983799755661493),(1550,1914089222441812010),(1551,20268245039),(1552,1094475326778867880),(1553,213858971246598),(1555,62129588420650),(1557,16174710959),(1558,75566829861467523177136274),(1559,126456052375686),(1560,9445854495651665551541),(1561,213858702778378),(1562,9445854489603546218649),(1563,224307486441571),(1565,29058523174),(1566,11437526291494759424041),(1567,4722632225487585665066),(1568,2176950012070290743302),(1569,2176963526717933445159),(1570,9445854468161995710624),(1571,8966176092743229816966),(1573,9224435015573008933037),(1575,16174710952),(1576,1974452),(1577,633900564675690833456655655079),(1578,824242854582894726),(1579,7969898764532966408340),(1580,9445854489053589069977),(1581,103916131229862),(1583,65288746582760457151651976),(1586,66497856824778177679360139),(1587,9224466540772346929322),(1588,1058458625931436205),(1589,14314966166514163875880),(1590,14020507366508523847740),(1591,1004408832326475930),(1595,1103503417291497651),(1596,157233317150742),(1597,1288077325338148889),(1598,100617059377302),(1599,9445854496201421258924),(1600,70376328331344),(1601,1040455772226789511),(1603,6899906536868456636566),(1604,1153027619828334749),(1607,4722911480553876947000),(1608,1035929081647349934),(1609,83021718216736),(1610,576510784042172438),(1611,806214706070511642),(1612,1103514962096447634),(1613,2351296),(1614,9445854494553160745144),(1615,27506161791550352840015878),(1616,5192913420079976027137112645279898),(1618,119857237680263),(1620,12081004711),(1622,576527280341049424),(1623,119859250946183),(1624,8117490718327281238164),(1626,66196547657538609962229900),(1627,55617266144289887205113992),(1629,10552519480646496944150),(1632,127008761110697),(1633,1058448728246075526),(1634,16108069098),(1636,1099011915513651410),(1637,41543283761114278759868030221299081355),(1638,128654538793098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569224,get4 s2569224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9439d8b170935 0x9343a882f10937 0xbc601c801500aa 0x136c4d9844510e9) (w 0x5c24d44ff9692 0xe43a882f109fe 0x2a9c00a87bf00aa 0x5da00bc24d0c0a)) (q (w 0x31a41ad8237188a 0x27a463f403987ae 0xe426d843d088a 0x27a411b81768073) (w 0x1814118803908ba 0x4d427f4039866e 0x5c4f0803917c2 0x15426e824d0c0a))) (q (q (w 0x5e55380150f7e 0x2ea45bf8afb1985 0xf8c1eb8aed18d2 0x1544f0844709b6) (w 0x5c55380150f7e 0x5e33186ee802b 0x2d9201cc7b70dd9 0xa8a02ac9e7009a)) (q (w 0x4ec5844135927a 0x22126c01511ee 0xbc61548ad901aa 0x16921adc01b1715) (w 0x133c3424135826a 0xf8e1d686e887af 0x1cc2223c06f049d 0x13763a787551182)))) (q (q (q (w 0x13fe0a987911779 0x5dc199822b15b9 0xa8c5e98b8101b6 0xb5c118823716de) (w 0x77c4e585588457 0x6e00d89068a1f 0x2dc22cac6191939 0x175e48a859504fe)) (q (w 0xbb2331c0570281 0x2c842f0468184fe 0x35441a468585a2 0x1b9e03983f48d63) (w 0xa8c239827916e1 0x1bae07f81548dd3 0x13ba377c11916f1 0x1c06d470b8366))) (q (q (w 0x69453d470d8006 0x844044803b0022 0x19c40ab81550426 0x1822008c26f0f6e) (w 0x80c497426f8be2 0xd44008834e8e33 0x1ba42f140118d26 0xab418e834a8dd3)) (q (w 0x6fc0e2862d02de 0x84c108817b0302 0x5620b7c6930ce2 0xf7c2aa47918ca2) (w 0x1a4c38889968f27 0x184419186010f3e 0x1eb60b9853c8f47 0x28ba3dfc81b0955))))) (q (q (q (q (w 0x17c44ee47eb8bde 0x1a9e35383f29023 0x144a40ac2db0545 0x103c4564823832e) (w 0x21ce16782a2906b 0x213a43ac11b09c9 0x17bc5f9484f936e 0x22e61758a6e911b)) (q (w 0x2042460cacd1391 0xc02483c1e900a2 0xf02180c1f303e2 0x2c2421543c1800e) (w 0x247601b86208857 0x79a40ec81d07e5 0x3e40aa41e7920e 0x1d4c3fe873c920f))) (q (q (w 0x103c253475392a2 0x24be207845a9253 0x13fe65d84ff0e9d 0x1d1439688310f11) (w 0x249a49ecb170eba 0x24924a8c54f07aa 0x5843c44987847e 0x244c1cb850a8f13)) (q (w 0x24d626789349323 0x319a4cbc4cf1289 0x58444f49cb8c0e 0x274e35e845a913f) (w 0xfda4eec6071585 0x114e357815908a6 0x14b44c2829b0bc9 0x2a3c46b49e18c0a)))) (q (q (q (w 0x12ac1d98c9e93f7 0xdc440d84cd0996 0x1b3c46b88af06f2 0x9d42d143b3875a) (w 0x2bfa517c6070506 0x3ea527c60703aa 0xccc10e86070446 0x88e20783b281f7)) (q (w 0x12ac0ac83ef08b5 0xa9c4ec85e48767 0x27662f589e687df 0x1c7a4a7c94f0c01) (w 0x13240a1487990f2 0x29c0a049e78636 0x287e13d8a1e94df 0x29ee4f4809f0011))) (q (q (w 0x8f60b981750479 0x194a547c2e11629 0x1a042f240398072 0x1ec438f46818bba) (w 0x157430788da952f 0x2a9e050826491b7 0x2bac27b81ad1355 0x1abc3e14aab8bde)) (q (w 0x2ac615d88a8955f 0xc4243cc3ad10f1 0x2d6a382c3130e0a 0x2ad63a18747081e) (w 0x1a72368caaf0da1 0x2f8a34ec3fd07f6 0x2b361b08ac38366 0x1c6a389c3230e25)))))) (q (q (q (q (q (w 0x17ac5554adf8b56 0x2ba627886149557 0x2e1a575c1ff02ed 0x2c5c46b4aff83ba) (w 0x2c560af88249613 0x152a39ac7350eb5 0xad43a6454b952e 0x186c08f4a978eb2)) (q (w 0xa5208fc60b0c0a 0x180258cc7451016 0x92447a4b2191f6 0xe661cc89c091eb) (w 0x3ea595c7ef0cfd 0x1fbc0ac40fb859a 0x1062166c67f01fe 0x1fbe22c845b0866))) (q (q (w 0xac418f8c4102a9 0x1c5c3db80c3055a 0x2c5c30088391282 0xc743144b37868e) (w 0xc760a88c3305fe 0x233c33c8c2318d5 0x180431c8883063a 0x1a40378347162e)) (q (w 0xd4459b831f0562 0x2c5c3cf868b069e 0x1a9c2bd431d868e 0x220e1ea89788d4f) (w 0x1c08d870f0785 0x25e605c8c948e1f 0x1ee2580c1651601 0x33c62a4b378356)))) (q (q (q (w 0x2da6088813e96b3 0x2dae16782510545 0x14e41b483a30d3d 0xe8e128825d1742) (w 0xd6c5b8c22517c5 0x25421adc7b504a2 0x1d72422c607108a 0x2df454e416182c2)) (q (w 0x2c5c1158be096ef 0x33c5bb80b5156e 0x1ed41ad873b01ae 0x8ae415877281af) (w 0x1de43b386ff0ed1 0x1bfe5f08ab686b7 0x24ba3dacb171925 0xf543c9482b86ee))) (q (q (w 0x24be28e8ab68f27 0x1cea5c2c11516f1 0x14cc62747b58f6a 0xa7412e86191742) (w 0x8ac1ad4b8b84a2 0x1c942bc435b8ef2 0xe8a5c8cb170eee 0x77414e8827044a)) (q (w 0x35c03a8b8b01ae 0x10fe21f84309737 0x1a7a5cdcb9b0e75 0x15c09f80af01ce) (w 0xd845bb851d022a 0x1a7e14e80d702b6 0x2e760a382e50161 0x1cc3ba86c50ed1))))) (q (q (q (q (w 0x134c23089208d8b 0x1bfa230c003023a 0x1a7c5cd84d3816a 0x11bc289469f9716) (w 0x2e2c2694bb9958e 0x281421f85e089a7 0x1a7c1838608887f 0x1a7e1dd8554860f)) (q (w 0xc1c1728b770dfd 0x2e2c05a8b9b0416 0x147408a8662860f 0xa7c57f46ff82b6) (w 0x186c3da4aff81ae 0x178a3dac30715fe 0xa7405780e71712 0x112424485e296ef))) (q (q (w 0x96c5bb80db0162 0x35c001829d04a2 0x1e7c3798b9096ef 0x2de429784f5127e) (w 0x97437f8b770a2a 0x11c5c5860b0c06 0x186c3da851d01ae 0x93406d4b77860e)) (q (w 0x14bc0dd89f101ee 0x18142ec8b790a6e 0x6ee30183150502 0x2e6e0238ccb06b5) (w 0x24fc5cd80d31539 0x11ec233851109ea 0x2ddc50c81bb0bc6 0xc543da815b0a3a)))) (q (q (q (w 0x97411f804b008e 0xa7c14e80b504b6 0x18145c580d70006 0x6ee183861b0c06) (w 0x1bfc09e870300a5 0x1ed618a8ab70a3a 0x24ba55ecabd0eb9 0x122405887b5022a)) (q (w 0x180c05a80d3091a 0xd6a3dac61b0c16 0x24be27a811d10be 0xd6c26087031241) (w 0x1254217892f127e 0x13d43da80db0926 0x2d423d84670a22 0x1cec30186050006))) (q (q (w 0x134c22486fe81b7 0x1cec06b8c771712 0x10be183861b15fe 0x147408a81b716f1) (w 0x124c4ea873a8927 0x2bfc05a86030c36 0x178a249c0d7060e 0x8fc0dd849301b6)) (q (w 0xa74128825b04ba 0x2bfc5c580d7053e 0x147206dc42f060e 0x2c455b815b17ce) (w 0x11841ad80d30912 0x2d42f1850d08f6 0x5da0ddc4f70e76 0x1440dd835b836e))))))) (q (q (q (q (q (q (w 0xc1418481d703c6 0x186c57f842f01b6 0x8fc18386050c16 0xa74128825b04ba) (w 0x210206bc0d7053e 0x24fa06dc11d022a 0x6ee30381e310be 0x2be2183c1df1705)) (q (w 0x2b7400440fb81f6 0x20ec1998b6103c6 0x6ac07d860702ee 0x181c40782a31262) (w 0x203207dcb7d0542 0x2df45d883350c0e 0x2e7c00a40fb81f6 0x954439442f8c0a))) (q (q (w 0x1dd41d6881c88c3 0x6f41d483d68913 0xf5e30385510a9e 0x124e05a8c970545) (w 0x2d7a269c6510f95 0x1cea305c7ff1826 0x21340bb47b5843e 0x16dc60647cb835a)) (q (w 0x4d44e6480d85a2 0xb4412a8c1b0b6e 0x203e11a8aea826b 0x270407181ff1841) (w 0x20765e982d7046a 0x50241dcb2b118d 0x207c16448c781f2 0x124c46742c9823e)))) (q (q (q (w 0x47c0b483308927 0x2db426883a28663 0xe8e16b811f1922 0xa9a268c5071231) (w 0xb5c5e9891981ae 0x94011888a9243 0x24c600e8a62925f 0x17ac1e581f90f95)) (q (w 0x97415182a913b2 0x246648c82a08f97 0x2c5a531c18f05b6 0x1c5514add97d6) (w 0x121627184849547 0x290a02ac5eb00a9 0x186c6184a438bde 0x2b962f78ae495f3))) (q (q (w 0x270a165c2cf0595 0x185c1a749c38c22 0x2bd62f68af48c2f 0x18fa547c61b151d) (w 0x17ac49b463f8c06 0x2bde2f58af6926f 0x58a4a3c5eb128d 0x17c4377416386ce)) (q (w 0xc1e10183068ddf 0x20b240ec3991039 0x183c31d482d8922 0x4ee1b4813a8c77) (w 0x1c3a050c0a113d9 0x184c656470f8be2 0xc61b4803093db 0x27da453c8a70ed1))))) (q (q (q (q (w 0x2c5c1a749f78c36 0x1924345834f868e 0x184c6474aff82ae 0x18363068ade8c27) (w 0xc2308c6110e25 0x183c2fc40318806 0x143e2f7850e8807 0x24222fcc49116e9)) (q (w 0x26841f9460f823a 0x1843cc80ee8e27 0x22f40b38acc9213 0x57405d88ce9343) (w 0x1cb43b3875101fe 0x8a419882e50e6e 0xb2427180fb1666 0x192c5db4adf903e))) (q (q (w 0x1cc0ae8255128a 0x1da4081832912b6 0x210439b872d0ea2 0x8a439d833105ca) (w 0x207c16480fb1666 0x181c164410395be 0x3e45fc41038206 0x1342164c4ab094a)) (q (w 0x308462943318736 0x40c16b811f11fe 0x20721cdc22f0356 0xa9c05a8ab702b6) (w 0x1cec08182d70736 0x5a440e439b97c2 0x2d403982cd0e6e 0x2484153823f0ea2)))) (q (q (q (w 0x1cec08182d717a6 0x94e1298a1a859b 0x1cdc268c33d101d 0x40c0ad815d1382) (w 0x2d4065872d156e 0x66c00482530546 0x1cec1cd82cd0322 0x8a45f0810305ae)) (q (w 0x8a41d1810282bb 0xb36141867284a7 0xe6e0b4883b0e6d 0xa9c40e823f016a) (w 0x1d4408182d717a6 0x94c11488d50747 0x2352129c15d0006 0x20740018aef059a))) (q (q (w 0xb5c129815b1382 0x5760ae811f0206 0x248440e815b0745 0x18dc37542538206) (w 0x1f8a166c15b00e6 0xb344e08b45016a 0xb5c0c88c890e6e 0x5740cb873b0ea2)) (q (w 0x40c1298179023e 0x1d440bc82cd0686 0xb5c0c88c890e6e 0x94c0cb873b0206) (w 0x1da2166c11f02ba 0x56c03986cb04de 0x3ec4eb87750732 0x94c08f81970e76)))))) (q (q (q (q (q (w 0x3ee166810302ba 0x64407d8c890e6d 0x40c16b815d04a6 0xefa07dc23b023e) (w 0x8ac35d410387aa 0x168a08fc7730ef2 0x16d43b5415d8b62 0x137464d8bb684a7)) (q (w 0x3ec271851d1082 0x2edc324866c84df 0xdcc58b84dd0646 0x3ec45342cd868e) (w 0x1cb216bc8410eba 0xb5c26e434394c2 0x210416682d78686 0x2b6c4308b36859b))) (q (q (w 0xe663e984a686e7 0x249a1d1c1bb15b5 0x2fc42c143bf8ae6 0xf56556856912a2) (w 0x5dc29581ab1595 0x138c30389270ad6 0x80c2b944dd86d6 0x181c49384dd0a57)) (q (w 0x249a26ec36b09c6 0x181c1b584e30a56 0xe2464984748a57 0x207c30a85838006) (w 0x160c0f245b189c6 0x2a74105881f0b62 0x160e07d820b05ca 0x9742c182270e75)))) (q (q (q (w 0x20fc26e841d1402 0x15ac0bb8a3f06d2 0xdac30389270a56 0x50c431458389c6) (w 0x2a8410a45b182b6 0x6f403986010ce2 0x2aa235dc81f0cdb 0x1aec303861510be)) (q (w 0x15ac0bb83730e76 0x11d235dc607124e 0x1854001838901b2 0xdcc17286bb060a) (w 0x15ac0bb858314e6 0x249c26e80a10a56 0x28fc1b5836909c6 0x181c20e8a01107e))) (q (q (w 0xaec05c8678860b 0x1d141b9c72d0ef6 0x9444080f289bb 0x34423a8019003e) (w 0x96617865c8033 0x180433d83371631 0x2d418d8c6d103e 0xe240048475004a)) (q (w 0x28411f82e50032 0x207c271879f0e22 0x9640f84dc8033 0x8fc539801909b9) (w 0x11242d48a01103e 0x20fc050841d0b3e 0x663038a3f06d2 0x1d74191810d11e5))))) (q (q (q (q (w 0x28640f87690ea2 0x280400c80fb04ba 0x138c303883f047e 0x48c02081488033) (w 0x1cc1374123824e 0x8140a1452b8e76 0xd1c27182d6840b 0xc6c0b3814285af)) (q (w 0xdcc49a88f30e6e 0x3ec53987450a12 0x23ca2c1c751021a 0x4342c1875d0646) (w 0x8fc21787690ea2 0x1124500881f107e 0x138c303841d0b3e 0x89c46d87768893))) (q (q (w 0x1cdc49b83170636 0x1b242ed893b0012 0x1d141b987c305ca 0x207c11f87750ed2) (w 0x10742cf85a91402 0x98400c84e3060a 0x181c41f844904ba 0x89e30388f08033)) (q (w 0xc162cf85d308e9 0x5dc1b9c21f05c9 0x11d60db8a468893 0xd422c1c2e50892) (w 0x87458b875d0566 0x2eec11387748cbb 0xdbc1bf83f706da 0x197439d8a8300e6)))) (q (q (q (w 0x193432486ad0d16 0xc5c418834302a6 0x2400c84e302ee 0x160c39680b904c2) (w 0x2332113c25d0e8a 0x643038a8308d2 0x974113832d08ea 0xc5e1178160844f)) (q (w 0x160e39680b918f2 0x19763a280730c6e 0x1aee02f833b028d 0x5e40c9865d02ed) (w 0xe14172873b0a26 0x89e12e82270bb6 0x181c42f81d915d1 0x1ec45fd83108cbb))) (q (q (w 0x12ac42086c70676 0x1c943ba83ad0806 0x149c32e87690eee 0x5dc4ee80f90b82) (w 0x16a428585130362 0x169c2d0840708d2 0x642718607044e 0x32bc10f8a82844f)) (q (w 0x7e45ce87368cbb 0x15b41eb83db03aa 0x1a5a0fcc5571396 0x1ec42bb865307fa) (w 0x12ac26586c70c6a 0x1c943ba8bbb0806 0x1d443bb810d03f2 0xa8c1e3865d0ed2)))))))) (q (q (q (q (q (q (q (w 0x149c2ea836d17c2 0x10bc271858512d2 0x101c11384f90032 0x16842d4842708d6) (w 0x142c0d881770a2a 0x181c2d384690a26 0x7e60868b5a8363 0x6c630381b11679)) (q (w 0xf5e0ed82031031 0x5522b6c4e30dbd 0x3e40ad80730c6e 0x1cec21781470292) (w 0x5e40ff856d00b6 0x2400c80b107ae 0xb940c881770336 0x109c1318513032e))) (q (q (w 0x16e11381b108d2 0x144c2ea846f054d 0x141c2f243d78a1a 0x142a283c60508c6) (w 0xa7c14d8507060a 0x1704303859f07ae 0x16c2cf81b10032 0x22cc5db43058c0e)) (q (w 0x40420143d7976a 0x1d3c3aa87570e62 0x100e27186d28203 0x100c03181ff028d) (w 0x18e217821f0e76 0xdb403181f715d1 0x2334196896902ee 0x29cc0038509012a)))) (q (q (q (w 0x89c0d8805b060a 0x16e00c84e30c0e 0x18e0308209124d 0x1d1439689790ea1) (w 0x2dc45c741b18ed2 0xf9c1ed854e844f 0x181c11343058c0e 0x2f8402d866c844f)) (q (w 0x56c0d8432d8e76 0x89c1968b8e8363 0x19b439d42278c0e 0xf6e5318176865b) (w 0x185400486f703b2 0x6ee0dd825d1196 0x21840a3816d0369 0x7941a0830510be))) (q (q (w 0x3ec2178845077e 0x25ec0dd82e50162 0x6402d82270c0e 0x181c5c781f709c6) (w 0x2edc5fb8154836b 0x7965f086508377 0xc160bb81d5171d 0x79427f80b518fa)) (q (w 0x6d41d182270c0e 0x217c09341e589c6 0x100e527834087cf 0x792031c063028d) (w 0x10bc05880630b62 0x181c4bd83e70032 0x6d427183a30806 0xc12031c22701f6))))) (q (q (q (q (w 0x6d403180d3175e 0x169a031c607044e 0xc20dac42704c2 0x641b6845d08d2) (w 0xf54493856b02ee 0x181c03184e30c0a 0x23344d987ce83cb 0x641b6853503ca)) (q (w 0xf54493856b02ee 0x138c03186070c0a 0x7960d5890480c7 0x2d9c59e823f0141) (w 0x89e07d860705b6 0x3e40a380570011 0x84c337880302aa 0x56c09185b0860b))) (q (q (w 0x1cc182826e8747 0x10bc27183410746 0xc1607d873b05ca 0xc14450846b02f9) (w 0x63c0c582e50162 0x181c4bd805b02f2 0x5f600c806302e2 0x21da0c7c9eb1141)) (q (w 0x11ac2d388cd053a 0x64303860508ca 0xc1411382a6860b 0x1eca0bec4e302fa) (w 0x241c0a34227874e 0x1cc345826f0c92 0x10bc39d875d06a2 0xe8c10f80fb15ba)))) (q (q (q (w 0x3ec21784e30162 0x49a100c1ff0402 0xdcc100426f808e 0x6415382ab02ee) (w 0x5f4303897b00c6 0x17dc2bc4201831e 0x193457f86c50c6a 0x1d74039877718f2)) (q (w 0x9bc10d82330e76 0x51c07c8127009a 0x7fc07d83a315ba 0x138c031842f00be) (w 0x25ec05880b5031e 0x179428a817d02ee 0x233423285a7053a 0x1814303801908d6))) (q (q (w 0xb3214ec20101a6 0x74c10d42cd89c6 0xb3403281d383d6 0x34c0bb829d0a56) (w 0x5f4031818f0402 0xa7c23585a6831f 0x28cc34642018c0e 0x24b45da83510646)) (q (w 0x14ac07d82210202 0x5dc20385a90556 0x2b742d385a10546 0x63c100817d0c0e) (w 0x3ec28e84e31082 0x1784050429d80c6 0x138c302845d163a 0x28614d823f01f6)))))) (q (q (q (q (q (w 0x24b45da83230fbd 0x2e5407d82210202 0x2842cf81770b52 0x18c166829d047e) (w 0x63c0be860715ba 0x3ec28e84e31082 0xe942cc88e28143 0x20b434c84910fc2)) (q (w 0x6430285c105ba 0xb940ca820100b6 0x204079429d831e 0x167c14d845d01e2) (w 0x2cc050829d0b42 0x804303897b0032 0x5f44614081831e 0x1cc34740a185ca))) (q (q (w 0x51c102831b02b6 0x1cec0d0875d195e 0x138c0bb805f043e 0x3ec56e805b085e) (w 0x2040c7817902fa 0x25ec00c80a10162 0x7dc5b240818c0e 0x682050c1770676)) (q (w 0x2840908ca51826 0x20412e87cb02ee 0x25ec0be818f0402 0x20602d84e30c0e) (w 0x16c040821f033d 0x74c39d40a182e2 0x3ce284826e8167 0x6ec03280730165)))) (q (q (q (w 0x40449683231296 0x8cc28e8b171082 0x16a4050806309c6 0xb92050c081041e) (w 0x19cc5ca40b3843a 0x210405080b305ae 0x259a031c06309c6 0x212050c0b1012a)) (q (w 0xcc29c83a10362 0x3cc539845d0d02 0x16c3028caf0a12 0x8bc58b817109c6) (w 0x1704119821f05ca 0x181c0408019041e 0x812019c06300be 0xb9405080330362))) (q (q (w 0x18c1178b17043e 0x6421784e30c0e 0x1aec0b640338102 0x284019842f18de) (w 0x2b32031c6070032 0x181c302888f066a 0x251c1968aa88163 0xc6c49e40b382e2)) (q (w 0xd0c0588b170166 0x138c02d806303f6 0x28401981b50102 0x233a00cc6070032) (w 0x1d1439680b9062e 0x6600c80f90102 0x6458b823117c1 0xce4a6872c8033))))) (q (q (q (q (w 0x6202dc0730f69 0x1c9443c401986e6 0x18e5f087690eea 0x28600c8bfd05c9) (w 0x2f82058c26d049d 0x1cea059cb17046e 0x40655b80f397fa 0x2cc080823502c1)) (q (w 0x5dc3a2872d0172 0x6600c80810142 0x20617280d3175d 0x2860ad81450a39) (w 0x1ddc3bd878d144d 0x2a5c39e40b39042 0x1cec05a8c7c8203 0x1cb40b084d3192a))) (q (q (w 0x5b607d87690ea2 0x13720bec4890ed1 0x207c12e823f05ca 0x14e20c7c177043e) (w 0x17842ef848d0466 0x13c4117860505da 0xb940c7825d02ee 0x67e00c85971186)) (q (w 0x1dd43bb80390b05 0xe627187690e8a 0xe4606823105d9 0xb9439d819f09e6) (w 0x5dc273818f1186 0xe600c859704ba 0xe430381d91719 0x2b34188418f82ee)))) (q (q (q (w 0x67e3038605066a 0x68630381d11719 0x207c0d082e50065 0xce3a289dd01f2) (w 0xfe432987190eed 0x1cc325817d10ca 0x1da4172873b0b06 0x210436a417d8eea)) (q (w 0xc443bb831b0676 0xcc0be81d10442 0x277407c84e70c0e 0x138c3b4801909e6) (w 0xb92019c7750e8a 0xcec396831103a2 0x56c0cf851d02c2 0xe40bb86070066))) (q (q (w 0x1b1439d4033831e 0x1fc4420851d0c16 0x181c01980fb14a6 0xe427189dd01f2) (w 0x640c784f302ee 0xe615a89c28067 0x1e220bec3e50e59 0x1df43da418f8646)) (q (w 0x1d744e3868b0c92 0xdcc2718a9d0ea2 0xce0bb80331436 0x1f5a0cfc0cd05a9) (w 0x89401941a18f32 0x7ee11c80328363 0x2c5c3ae817d0e89 0x8060d8849a82fb))))))) (q (q (q (q (q (q (w 0x181444a8aef1605 0x205440382a0841f 0x18145d4820f0b2e 0x83e01981710032) (w 0x2bb2110cb1702d9 0x88446981e3009e 0x168c2e0836b0ae6 0x138c303846b1136)) (q (w 0xcc0d882e502e2 0x13c40fd8201041e 0x80401987a90032 0x7ec12e816c83f7) (w 0x138c0d882e50402 0xca0b6cb170066 0x6dc28841fb83ca 0xcc0c881fb08de))) (q (q (w 0x6600c816d09e6 0x640d882e502f9 0x660d8873b00e6 0x6600c82350065) (w 0x9f403989af0285 0x5a411483610e76 0x2a744144033867a 0x236439b80330eba)) (q (w 0x1f0c401872d0172 0x1d440ef80628067 0x86c344822d037a 0x1d420b6c17900ca) (w 0x3e408681430672 0x1da40b2816d02b2 0x14740ab417d815a 0x1d7414b816d02fa)))) (q (q (q (w 0x1d7428e88b682db 0x1d4418d84fa82fb 0x6c64e1834d02aa 0x24dc0a4802b1211) (w 0x2b4172842f0672 0x1d420fdc1650032 0x2d43ae81fb0d12 0x181401982e502da)) (q (w 0x1f0c401871d0c66 0x5f421780190e8a 0x138c3b4879f0d16 0x5b640f877b1016) (w 0x101c3a88a2f0f41 0x2c1425389350eea 0x22f442087371062 0x1b2401982e502da))) (q (q (w 0x181c30287450f86 0x207c3bd8019085e 0xbc2019c4e30ed2 0x15457b873b032a) (w 0x6c418d875100e6 0x200c1a6817d1386 0x181c3cf87c30d16 0x3ec54e875d04aa)) (q (w 0x1cb416380190c86 0xcc07d86430eba 0xce3bd8019103e 0x19e441c810b088d) (w 0x2a7405c8979119e 0xaac17187450e5a 0x2be42f089cd162e 0x18142c285a308ba))))) (q (q (q (q (w 0x642db826b0c0e 0x5b627187690066 0x5f658b818f0eb9 0x5f41b0815b0735) (w 0x2b3c086872d0172 0x9cc13a87510e8a 0x5b411f825904aa 0x18143b480330b6e)) (q (w 0x28a00cc01909c6 0x48c0a14033819a 0x130c54f84c68147 0x153c0fe85588247) (w 0x164c11f87fe82db 0x5f62c284e709ea 0xb3c16587c10011 0x11043c28a14831f))) (q (q (w 0x7ee03283f68363 0x7f62db890f164d 0x1352100c1e1170d 0x29c5b4420f87a6) (w 0x149c0d889ba8443 0x93e1d683f28363 0xa6e1bb84e91205 0xa7607a827d01dd)) (q (w 0x114a166cbb517ed 0x1bc45f42d79006 0x24bc1c342ed80d2 0x269c0dc8510860b) (w 0xb5c3df41b98322 0x1cc1d68b0917b2 0xcb616e8c04862f 0x2b5a19ac8690029)))) (q (q (q (w 0x321a1a6c0050032 0x16144de439b975e 0xac403686288743 0xf442a2406d855a) (w 0x25c3ff43a38792 0x179c28443a584be 0x29ac4c243a789e2 0x13c400c837f161e)) (q (w 0x20fc51f8bc487a3 0xf521f2c41d0032 0xa2c34443d592e6 0x1e7c43387410d16) (w 0x1782201c323038e 0x108c4ae442f8de2 0x1f443f5444189c6 0x6c630c81b0888f))) (q (q (w 0x2842229c3331491 0xdb222ec8f31886 0x1b0a234ca45161e 0x11ae3bb87750456) (w 0x115a237c9930ea1 0x1459f44898d7a 0x126e1678cb6891b 0x30b404f809b0f95)) (q (w 0x309a253c25d1142 0x2f1c34a44d389d2 0x13ee0108a9a89bb 0x123227fc1991821) (w 0x81c2a8448d819e 0x1eec0338c08840f 0x19e5f681c70f9a 0x141e51085d11991)))))) (q (q (q (q (q (w 0x142e30c85330f9d 0xf361318a030799 0x16320aec15d0bc5 0x22c436b85ad09d6) (w 0x14ae1d783ad0c5a 0x1d1439686770ef5 0x23cc0a582948a67 0x1a4c15682411386)) (q (w 0x14d619186010cf6 0x2a542c385b30af1 0x1ec431a8aa50a8e 0x10e430086391522) (w 0x18441e7832311b6 0xe4c0e145478aba 0x15e415883cf0a8e 0x2a4431a86890e46))) (q (q (w 0x236c21c86010d26 0x70e2ae86110646 0x1d643c085751042 0x1d642ba88210a6a) (w 0x132c20488ae8a6b 0x17bc0ef8b8e8a8f 0xcdc4d0830e8a9f 0x17c408c892a8aa3)) (q (w 0x233c04584aa8adb 0x22e3e186c9020e 0x30d22bbca710fd5 0x27222bcc60505c6) (w 0xb8c14345838bde 0x77c2f788c48b0f 0x161e05685868b33 0xeca2cfc2dd0545)))) (q (q (q (w 0x1ffa1d9c4110182 0x7fc57345ad84e6 0x253c17b86788b63 0x16ce1a38b17119e) (w 0xc422dbc6b90fdd 0x1d722d8cb930b62 0x4340ac45d181f6 0x4b409589f28bab)) (q (w 0x4b62d588da8257 0x29622fbcaaf07e1 0x27ea305c4f112e6 0x9245cc89e50942) (w 0x2b243bc44a18b56 0x18d62ad86108c2b 0x19a31bc1c7187d 0x19c43d88249048e))) (q (q (w 0x19e300871f0c6e 0x14ca123ca770ef1 0x2a843b987770a2e 0x1de2299c8210ef6) (w 0x169c3bc46438bd6 0x101c273858b0b4f 0x192e33882128b17 0x19f2326c4070911)) (q (w 0x19462f389db09e2 0x1b0a2eac0730ba9 0x1632262c85d098a 0x1ec42a288af0be6) (w 0x194e56e83ad0e3e 0x28f459b8ad302ed 0x19b60ef85ef0cbb 0x29421a6c34d0ef1))))) (q (q (q (q (w 0x14242d0883f110e 0x1d82130c2610bd6 0x5da2f5c75f025a 0x15f2337c71916aa) (w 0x1e7c379851f07fa 0x1fcc2e2467795ba 0x2b741a582bf058a 0xb161758876857f)) (q (w 0xd2a2e2cadd0c9d 0x2b74640434b95ba 0x1a065a9877e8c9f 0x2b7420785ab0b19) (w 0x43419182fe8d1f 0x13342b1871a8d2f 0xebc255469995ba 0x41c1d946bb8216))) (q (q (w 0x1b0e4ac83f28767 0x16e635185b91991 0x2c82362c07511a1 0x2b7447a8249041a) (w 0x179c27881fc841b 0xb8430d8ae083fb 0x108e21187788d8f 0x1de2133c58504cd)) (q (w 0x9543bc45e98bd2 0x96612c877884ab 0x1de22d0c5a10ef1 0x16943bc45a38b46) (w 0x179e2f387788b4b 0x16f2278c4f10ef1 0x16142df45bd8b0a 0x1b2e3e887788b7f)))) (q (q (q (w 0x1de227bc58509ed 0x16743bc45978b2e 0x166e2cd87788b3b 0x9921a8cadd06a1) (w 0x161421842658b0a 0x173656e85cc8863 0x172a2e4cadd0b91 0x10743bc45cb95ba)) (q (w 0x10862108778883b 0x15ea213c4270ef1 0x2b742ff457b95ba 0x17ee56e85fa8bff) (w 0x9a22fecadd0bf9 0x9743bc42698b0a 0x16d62da877884bb 0x15f212fc25f0ef1))) (q (q (w 0x2b7441c457d95ba 0x1a4656e86908da7 0x1de235bc5850d6d 0x161427a46d590d2) (w 0x1b7e2c2887089eb 0x1de2375c8a10ef1 0x23243bc46f19126 0x1c6646987788def)) (q (w 0x1de233ccadd0cf1 0x246c3bc471b9116 0x1cf656e88ea8e63 0x2582351c6a30ef1) (w 0x1e5c3bc47558b0a 0x1b3e56e86ce8eaf 0x22a23b5cadd0f3d 0x2b74300477f95ba))))))))) (q (q (q (q (q (q (q (q (w 0x1c7656e871c8c03 0x1f0a3c4cadd11ad 0x2b7438f479795ba 0x1e7e3e487788e3f) (w 0x233a3d0c83f0ef1 0x247c3bc47a995ba 0x1efe4b687788f67 0x1de23e1c5851339)) (q (w 0x16144d247c98fee 0x1f464e687788f9f 0x1de2390cadd0e41 0x28843bc47d3944a) (w 0x1f7e56e8a3a8faf 0x1de23f1c9c50ef1 0x161454447f394fa 0x201e53c87788fef))) (q (q (w 0x1de2407c5851359 0x296c3bc4815964e 0x20762c28a849033 0x26e240fc58514fd) (w 0x161450c48218b0a 0x20e652c8778905b 0x2bc23d3cadd0f4d 0x2b742c6483b8b0a)) (q (w 0x20fe56087788b1b 0x1de2422cb3d0ef1 0x2dd43bc485d9222 0x21a65b9877890cf) (w 0x1de2438cb7f0ef1 0x2d943bc48779196 0x22064d3877890f3 0x1de2445c5851745)))) (q (q (q (w 0x27a43bc488f979e 0x226e53987789127 0x23ca450cbad0ef1 0x2b745e648a795ba) (w 0xe7e1cf87789153 0x2eaa3f3c7e70ef1 0x277c3bc48af95ba 0x22de55187789167)) (q (w 0x1de238bcadd0e2d 0x243c3bc48c59836 0x232e61687789193 0x30fa466c58518a5) (w 0x28c43bc48cf95ba 0x1d0656e874091a3 0x2ada3fecadd0ff9 0x2b7450848d395ba))) (q (q (w 0x155e2ab877891ab 0x229246bcadd13c9 0x16145a348a58b0a 0x38e2c280e291b3) (w 0x173a471ca670ef1 0x161427745cf95ba 0x10a6214877889df 0xb0200dc5850035)) (q (w 0x161421d42c18b0a 0x23ae2c2890a8877 0x1de2408c5851021 0x543bc45098a12) (w 0x23c649b8778802b 0x1de23fdcadd0ff5 0x1543bc4485890a 0x23ce4a3877880ab))))) (q (q (q (q (w 0x175a456cadd1159 0x2b7400845d78b0a 0x20d656e88348023 0x1c2a1e5c3cb0ef1) (w 0x16140f3470b8b0a 0x23fe2c289a283cf 0x2302374c5850dd1 0x2b744a048c18b0a)) (q (w 0x5be56e816e920b 0x10aa3a9cadd0ea5 0x2be43bc442b8b0a 0x242653d8778920f) (w 0x1de247acadd11e9 0x2b7446f490b9596 0x1a9e56e86a691bf 0x1de2111cadd0445))) (q (q (w 0x2b742a5490f951e 0x24464ec87788a97 0x1b4248dcadd13ed 0x2b743c846d195ba) (w 0x237656e88dc8f23 0x110a406c80d0ef1 0x16145d044438b0a 0x10fe2c2843e923f)) (q (w 0x265a249cadd0925 0x1de2490c77915ba 0x16144c547cb8f96 0x24b62c28a049257) (w 0x47e56e8585023d 0x27ea2fcc5f90ef1 0x24c43bc493595ba 0x4d609a87789263)))) (q (q (q (w 0x1de2497c92f0ef1 0x27fc3bc425384a6 0x48e2c28122926f 0x1de20dcc1b90ef1) (w 0x2b744a74335866a 0x24f656e895e9277 0x1de24a0cadd1561 0x6d43bc40198032)) (q (w 0xc161828778836b 0x6c21e8c3d10ef1 0x114c3bc41b18b0a 0x117656e845c88a7) (w 0x1de21d3c3a70ef1 0x2b743ec446988d2 0x160e2c285828fb3 0x1de20e1cadd0385))) (q (q (w 0x1614246415d82ba 0x111e2238778891b 0x1de21f2c3e50ef1 0x2b7429543a5874a) (w 0x25162c28c988a57 0x1de22c2c585154d 0x13743bc442f885e 0x100e56e840289bb)) (q (w 0x151a253c4a70ef1 0x141c3bc454795ba 0x110622087788a0f 0x1de2045cadd0115) (w 0x2b742fb4947988e 0x182e30587788bef 0x18da250cadd0941 0x2b74033463795ba)))))) (q (q (q (q (q (w 0x1946328877880cf 0x1de2130c2610ef1 0x27f43bc466f8cde 0x118623087789297) (w 0x1de22dcc5b90ef1 0x125462b41fd83fa 0x2536237875c8ef3 0x1d7a417c165105d)) (q (w 0x245e3ad874d122e 0x1e5a235cbbb08d5 0xf0a37ac4cf0dea 0x16ac2e5494f8846) (w 0x256e159893a92b3 0x31924afc47b0bc5 0x13a460e4961809a 0x1c442fd49678e3e))) (q (q (w 0x13cc09a49698ed6 0x24c093814492db 0x25ee28b8b4092f3 0x5624c5c2490cf1) (w 0x83c2fd499780de 0x1c72107c5ab13e6 0x2124ceca0b024a 0x7fc1a049a381d6)) (q (w 0xbbe13d82ee8683 0x1e424d2c7b70c01 0xeb435349a780e6 0x8fc2d146a78aba) (w 0x26be1db80fc935b 0x2bca4dcc4f10a9d 0x25ac3aa49bb8de6 0x6cc13e817692d7)))) (q (q (q (w 0x8343c8427d86c2 0x30cc5f78628841b 0x2643f349bd829e 0x17a43f982470a12) (w 0x1fce2d489ac8133 0x10e620584390b19 0xdd61c9837509f9 0x50c13b809504c9)) (q (w 0x78427b40958626 0x164a132c009158e 0x20cc2f049ad86fa 0xd2a419c60508f6) (w 0x1d8a4e0c6010d26 0x5c2b345eb8bd6 0x22ec436401789d6 0x133e26789288acf))) (q (q (w 0x235c41a85f51269 0x73a2fac249081e 0xaac24941cf83e2 0x11402781408927) (w 0xa7e14f88ca808b 0x198a436c9d30f2d 0x22ec3a6466382ca 0x11428e45678ace)) (q (w 0x924311474d82b6 0x8bc45e81769177 0x179c27985a4917b 0x8d44ba80a28b4b) (w 0x174117808507ba 0x59c08a8117008e 0x134409f49c38f32 0x3a43cc805d1386))))) (q (q (q (q (w 0x3640b380dd01ce 0x3624e1c0fb0006 0x271607d8003005a 0x30524e3c4310029) (w 0x3640b389c514aa 0x1fd24e2c0fb0006 0x59c4e280f71112 0x270c07d800301b2)) (q (w 0x17460181449113 0x22240568b32938b 0x222607d800301b2 0x295409987f514d1) (w 0x16f2099c167067e 0x541348287088a 0xd7407281770146 0x11c0b38085045e))) (q (q (w 0x45409982350082 0x3644e18889022e 0x186c07d800301ba 0x20c59a81768083) (w 0x1041ae8167045e 0xc06c89c3046a 0x36411a88bd01f6 0x271a020c0fb0006)) (q (w 0x4fa099c36b09b2 0x179c1ea4167815a 0x1da442087d8867f 0x23c4a1841886bb) (w 0xddc46f886d0866 0x1b4c3d4803700de 0xd244c38312811f 0x202c49243d58636)))) (q (q (q (w 0x111636183f48833 0x5d41688b811231 0x16962d285a28b7b 0x2492361c28f1209) (w 0xacc454889f05ee 0x26a4089814285ef 0x22264c2836c8feb 0x4c6098856b1895)) (q (w 0xd42169c98f05a5 0x46c004489f8d26 0xd7e0ca835506be 0x21f21edc5bd07b5) (w 0x21f627887bf07be 0x26aa454c42d0d45 0x22f6278817304aa 0x22f40b6819104c5))) (q (q (w 0x22f627885e71216 0x552270c4e11169 0x302a45ac0690216 0x17bc27b49438672) (w 0x287447949878c86 0x1cb405c87a89387 0x272e00c84e49393 0x1fc40bb81b310e1)) (q (w 0x21c643c83390676 0x1e1e0aa878706a1 0x19724e6c5bb06d9 0x109c004465d83be) (w 0x2ae20f80aa93a7 0x107e26d843d10dd 0xa645e180370161 0x1edc33d890113ea))))))) (q (q (q (q (q (q (w 0x2766297890a8163 0x23c618d88f11579 0xb6c0c883ef0a21 0x21121f7c52f0c0a) (w 0x11a454c49db89e2 0x274a4efc01906da 0x274e00c84731312 0x279640585cf0ef5)) (q (w 0x27942b482310ca1 0x8c63ab85150fa6 0x8c42e985d91029 0x11a43ab86150336) (w 0xe142ed83d108f6 0x13c400c80031312 0x109c1f286a28463 0xf4627885e7000e))) (q (q (w 0x98e13187ad1179 0x98c42281730c8d 0xd9c55683d903c2 0x13c444d841d13be) (w 0x179c11883d10012 0x277c20e847284c7 0x98a1f2c01908d2 0x15a400483d9111a)) (q (w 0x8c41e883e509e2 0x13c4660817684c7 0x8543e281ba87b3 0xa14050896100e6) (w 0x2d342d08179110e 0x3ec1ec817304aa 0xcd439d856904c6 0x76c0f187bf0086)))) (q (q (q (w 0x24026805103c2 0x6f41b5823107a2 0x179c27883e5155a 0x243446481768377) (w 0x2762131c4f10bce 0x1d3a0d5c1770356 0xb3403983d70732 0xf34420851d0ace)) (q (w 0x6ac4838bdf0b42 0x2a0c44d845f080e 0x78c19a873b04c6 0x10c1dd81e103b6) (w 0x6f4118800710be 0x179c27883e5155a 0x109c28340438376 0x6ec021800913a6))) (q (q (w 0x91a021c2310032 0x10c45087e7102e 0x13c411883e5155a 0x1cc00840438bce) (w 0x1ac31041ab8c02 0x17bc169406b80e2 0xdc4b8885080e3 0x22c445784a50956)) (q (w 0x6ee207847f08fa 0xfdc255891d0d7d 0xb92131c8b1090e 0x124c49d42cd8e16) (w 0xc86190871685a7 0x1cc1cccbff0e75 0xf465d98c06879b 0x240403280f90cb9))))) (q (q (q (q (w 0xe1430a43d793ea 0x2302118c2310042 0x181c00c89d11342 0x6619b80fb0c0a) (w 0xcde37386af17b1 0xf6619d81d90b05 0x2344278804f127d 0x171439d404f83c6)) (q (w 0x124e271894e87cb 0x842283c6e50a45 0x31c369456780e6 0x1686066886e8b07) (w 0x167a1ebc5ef07ad 0xca12fc0cb04be 0x284c3004427884e 0x176643883ca8ba7))) (q (q (w 0x19e2310c23f0cf1 0x6d2328c77f0fe6 0x190c22941b58c86 0x106003804088a7) (w 0x2b42253c643094d 0x3ec40e465d938e 0xf660ba83d88d7f 0xbe61a782f90421)) (q (w 0x1302372c40710d9 0x262373c5e90846 0xac4414099836a 0x15140f881ca836b) (w 0x27c20e5c3ad16ba 0x162424441f1822e 0x2f44a086790f2e 0x162414a44898576)))) (q (q (q (w 0x86a14ac2b50b9a 0x78424184e710b2 0xbf401d82fe8907 0x1626278883e85ff) (w 0x1d122e6c4f11135 0x26dc07b470b91ae 0x16ec0bb474f85d6 0xbf22ddc9150472)) (q (w 0x18cc31c8ba70692 0x1eb6124871d0c02 0x22ba3e2c0b51055 0x2a0439d47d386ee) (w 0x205e116873a8fe7 0x2ee42d6c5ad1501 0x3e44ee481d832e 0x1194342483f8f52))) (q (q (w 0xb1c4554465980e 0x2a0448c84648d0b 0x138c4e58605032e 0x1bc1bd83f688cb) (w 0x3c40b28840908b 0x1f84402835b050a 0x322142c4e30c0a 0x8a43ae40c98c4a)) (q (w 0x4344e482e5063a 0x43419182d286b7 0xd6c3a280fb0eba 0xb4e3a884e30ed2) (w 0x463ae80110c01 0xb1c482435b81f6 0x2e446948598ef6 0x21c41ad874490e3)))))) (q (q (q (q (q (w 0x1cec17280730e5a 0x143c3d5877486b7 0x2e143d8831b03de 0x85c004871f0e2e) (w 0x13d43b9818b032a 0xaf457d84651232 0x272c30382ab0586 0xd6c10582d305e6)) (q (w 0x269445a80fb0eba 0x1d7448284e30ed2 0x3ec3ae885901f6 0x34c10f839a857b) (w 0xd6c16982bd0e5a 0x20142cc87d8857b 0x1dec1558a65050a 0x2ffc3ae8829120a))) (q (q (w 0x54c05a8229043e 0xd6c16987690c0a 0xaf43a287971006 0x9e45f1428589c6) (w 0xc541898805036e 0x1dec18d82ab0fc2 0x1d744148717120a 0xa1407c88310032)) (q (w 0x1d1416986070c0a 0x241200cc4e3057a 0x1cb4114875d0566 0xd6c15e87450032) (w 0x43442687508033 0xcf43c8836101f2 0x8d439d817700e6 0x8bc3a280b90452)))) (q (q (q (w 0x2a741a1872d01f6 0xa160ad86070c0a 0x43411f8323114d 0x321c0bb875110e6) (w 0x34c040875d043e 0x1da414282e501f6 0x2b52040c4e30032 0x235c14282e50452)) (q (w 0x43400c80810e8a 0xaf627189cb0ed2 0x23042318217004d 0x1dc01580ed053a) (w 0x2f54056808102b6 0x1d4419c8607131a 0x5dc114851d057a 0xa14172821f044a))) (q (q (w 0x138c4e580190ed2 0x1fc44a18008804f 0x1d4419c898d004e 0x5dc114851d057a) (w 0xa14172821f044a 0x6427186070ed2 0x344015829c8033 0x2065cc877a804f)) (q (w 0x92454980e10531 0x7144de40e18cf6 0x235c47a8671064a 0x3ec3a2820d0c02) (w 0x83419388d6841b 0x168a106c0fb0e8a 0x214a142c27f04e6 0x180215ec1bf038a))))) (q (q (q (q (w 0x174a169caa111f6 0x9dc44c43279542 0xcf402b813f04fa 0x17bc666830e84fb) (w 0x9f4004894304ae 0x8d40bb833d0fe2 0x1f0c29e433d845e 0x2a841c285111616)) (q (w 0x180433d829702f2 0x8fc012435b8032 0x2e407d835b0ada 0xd6e396877b0576) (w 0x2a843dd878b052d 0x6f40f482310ee6 0xcf4001835b08a6 0x3ec363877b0576))) (q (q (w 0x1cec11d81770172 0x7a611782350e5a 0xc9e39d80fb064d 0x8c4033c0670ee9) (w 0x1ddc3a8898b064e 0x1dda19ec23b0e76 0x6fc314406780ce 0x92410688cf1846)) (q (w 0x2f42106c0fb0e8a 0x834483890f0462 0xaec15b877b00ce 0x9ac05c800b067a) (w 0x8bc0f4875102ee 0x8a439d823b046a 0x56c07d87450e5a 0x243c0fe8bd08017)))) (q (q (q (w 0x382118c61b120e 0x8c410686010302 0xaec15b877b00ce 0x1cec39680fb0e8a) (w 0x3863a8826b0452 0x71c37c86710acd 0x14543ba872515e6 0x1cec3bb890f0462)) (q (w 0x19c3a8420d8ea2 0x10c236861480cf 0x83419380670b72 0x2c0ce80e11316) (w 0x5dc05c81e90ea2 0x56c11d8235045e 0x1cec39680fb0e8a 0x1e42005c3430452))) (q (q (w 0x34447440679866 0x2408a827c81c3 0x2ccc16f80ad01c2 0x676005822f02b6) (w 0x5dc12b8bf50aa1 0x8d4005819d0222 0x110c00a419d845e 0x24c09f809d050e)) (q (w 0xbc03f84910fea 0x2b4066819f01e2 0x9a4221828680ff 0x5242488117002a) (w 0x10402b80f1027e 0x2b4070807f0012 0x6740bb80fb05be 0x8bc11a815b0016)))))))) (q (q (q (q (q (q (q (w 0x10611a822f12ea 0x30ea03fc2491269 0x3fc194860108ba 0x3ec3a287370ea2) (w 0x106114873b0082 0x67661e86590b1d 0xc440f4c1bd0acd 0x139c323420d8c06)) (q (w 0x8fc13b858f01c2 0x19c439d8173041a 0x83638e86fd0c02 0x1eec08f81bd0b01) (w 0x13d43b9878d1542 0x16ac3008671041a 0x1d0208fc77b0e76 0x6f45ea80431542))) (q (q (w 0x96422988990e0a 0x8a4301873b023e 0xccc11d83610eee 0x5d416f80410d8e) (w 0x3ec3a2815b1666 0x308c033400b8016 0x6fc0bd81810c52 0x19c41088213038a)) (q (w 0x179c4ed40418c02 0x1d441a9860080cf 0x6d43cc411f8eea 0x2c0ad8485153a) (w 0x2a720dac44110ce 0x219c0da89a9091e 0x26a20dac00b0a3a 0x6454e851d02c6)))) (q (q (q (w 0x156c423420d8016 0x257428884b907d2 0x8c600f801d0032 0x8e43a9849b02ed) (w 0x8c427a877711c2 0x7406880030a22 0x12ec3b586f3003e 0x257425c83e90406)) (q (w 0x12443bd86010ce2 0x1dc39d8119036a 0x834042801900ca 0x56c28e879900c2) (w 0x760058a9d0056 0xfa400e857f1445 0x83400c895d0972 0x1e6403080850922))) (q (q (w 0x2a74015815b0a3a 0x4b43ba401d8016 0x147400c89af0eee 0x8e41a0831b0016) (w 0x51405681ff02ee 0x1dec030801d105e 0x6d40ad84910f32 0x2c54e851d041a)) (q (w 0x5dc1c0884a803b 0x6d6030805f06da 0x6d4106ca350109 0x9c07780f5015e) (w 0x1474068802b003a 0x2c0ad8019153a 0x64015820c803b 0x8360058a9d02b6))))) (q (q (q (q (w 0x6d2118c00b1539 0x9c07a80ef015e 0x83411880d10056 0x6d6005851d02b6) (w 0x126c07082ef0291 0x8cc11c8177015a 0x56c015849101a2 0x6d428e879900c2)) (q (w 0xd044bc40e18016 0x1dc11e80031262 0x1474030815b010a 0x9a603287fc841b) (w 0x10c1e28cc507d1 0x8343a282690ee6 0x257400d813301c2 0x7400280030032))) (q (q (w 0x21403b873b01a2 0x1e64030815b0056 0x2a740da800b0a3a 0xac54e401b8016) (w 0x2b0c10d401d8016 0x10c4321897881c3 0x1e4c3ba41b58976 0xc05081b50e46)) (q (w 0xf8434a83f9000a 0x6cc0bb81ff17c6 0x58c1b6802701ea 0x3bc05784010eee) (w 0x147454e801d01a2 0x56c00580190036 0x58c34a836d0266 0x3bc05780050032)))) (q (q (q (w 0x2a7400e815b01a2 0x187a00ec00b0a3a 0x7424584010922 0x9e00d800b153a) (w 0xfe41c289ed0ee5 0x10043bb84910ef6 0x6c54e801d0916 0x25dc54e40ef8016)) (q (w 0x27b2099c0190016 0x1ddc248877b07f2 0x2a7400e848b0802 0xd020b1c00b0036) (w 0x49c0a081b5815a 0xc1f0851d02b6 0x1e64002801b0f0a 0x49e0058a9d003a))) (q (q (w 0x16ac2c684e7140d 0x58c3b98127090a 0x1e140778133080e 0x10043d784910ef6) (w 0x6c54e801d0916 0x9c37b40ef8016 0x2522013c0ef0032 0x27b40138773125a)) (q (w 0xfe400280ef01fa 0x1dec3c280d10a3a 0x10043bb87af0922 0x6c54e801d0916) (w 0xb22013c0190016 0x1dd41d687970d92 0x11e4203843110fa 0x1da44f68773070a)))))) (q (q (q (q (q (w 0x3441fc800501fa 0x1ddc3d784910ef6 0x9c24580190802 0x1e641f0815b0f0a) (w 0x2a7400e851d0036 0x1fc08040d18016 0x4cc0cd84070e8a 0x1dcc28a83850a22)) (q (w 0x22ac2d589ed0b92 0x25e4242876b0e0e 0xf843bb802701a2 0x1e643bd84010f5e) (w 0x11ec3c284910916 0xfe454e851d003a 0x2c0ad80030036 0x51418d812c8037))) (q (q (w 0x15c57a81170eea 0x12fa00ec51d02b6 0x9e00c84250226 0x1fe33181b50289) (w 0x9c0048057022e 0x147454e801b02b6 0x10439d40278016 0x17f44c586c504e2)) (q (w 0x1c440a6814b037a 0x9243b588a7152a 0x1d4428e875d0646 0x34600d80090016) (w 0x1d42aa811f0e75 0x2140fb820300ca 0x21bc3ed81770962 0x1d14069849b071a)))) (q (q (q (w 0x13240ad801901a2 0xbc02b84d90f32 0x9c19a8a9d1352 0x147400d8009022e) (w 0x1e6458040d18016 0x34406680a71352 0x147454e802709b2 0x15c03f40278016)) (q (w 0x346391877680ff 0xbc04283f90802 0xee465a877506da 0x56c02b83bd0096) (w 0x3be005851d153a 0x13644d4802f0341 0x50c13a820481fb 0x29c212803301fa))) (q (q (w 0x6c0ad80ef0012 0x1fa4005851d153a 0x6c005851d004e 0xce1918b98804f) (w 0x3be46b83491315 0xfc4354881b03f1 0xf84537843081fb 0x22080c36b07ba)) (q (w 0x107c35880af0cc6 0x56c00c810106da 0x2a74069851d0036 0xcdc39d41138016) (w 0x24137804d104e 0x1dd40218113013e 0x1da43a883f901fa 0x6c1c4836f004e))))) (q (q (q (q (w 0x2c54e80d3072e 0x17da07ec45f080e 0xdbc013876907f2 0x1c4426582be8227) (w 0x1dac5cc86930de6 0xc8c3bb86770c02 0x1dec08987750086 0x11cc24584910802)) (q (w 0x2a7400c80d301fa 0x2c01387690ea2 0x3f61cb801b0712 0x17dc3ba84a10085) (w 0xfe424884670ef6 0x6c1c4836f153a 0x1a5a089c00b072e 0x16ac2c887010c72))) (q (q (w 0x11cc02184070492 0xc8c25041278032 0x58e2f385cc8267 0x49c066846d0266) (w 0x9c3b48751153a 0x16ea093c00b0e8a 0xf7c1b684050ad6 0x6c405786628267)) (q (w 0xf7403f41f78802 0x254435b81f7080a 0x7de28e8a9d02b6 0x9fc106c3410145) (w 0x1f8441085dd015e 0x2a74013815b0dbe 0x1dda134c00b0a3a 0x9a428a85270c9e)))) (q (q (q (w 0x240b181f70c06 0x4cc1fc80cd08da 0xc8c08981270ef6 0x9c3b480fd0e8a) (w 0xe5c00d83890ea2 0x10c2099c00b153a 0xdac080c101013e 0x11cc02185d7080a)) (q (w 0x64093877b0266 0xe2428e8a9d02b6 0xc8c08983970036 0x9c3b480fd0e8a) (w 0x1dd207ec00b0ea2 0x1da41fc80fd0bee 0x11e207ec36f004e 0x1c4415f41138032))) (q (q (w 0x19dc2d7868b0de6 0x11ec15a877f0ed6 0x2c54e84910ef6 0x16b45ff41278646) (w 0x43434181338e76 0x10c3ba83ad0aba 0x1dcc09387450ed2 0x1dec191877713da)) (q (w 0x4040058a9d0922 0x14741fc815b0226 0x2a743cc848b0802 0xc6c4e041018016) (w 0x1d1405182b503ef 0x40406980cd01ce 0x1d4428e802702b6 0x1e14248877b01fa))))))) (q (q (q (q (q (w 0x11c2080c00b153a 0x25ba134c019083a 0x231c077426b8032 0x11dc23880b5087a) (w 0x2bc134815b0032 0x9ac3a2840104eb 0x2c28e8057153a 0x7de0fb80a284fb)) (q (w 0x1cec0d3831f1109 0xd45ff864f0696 0x56c3bb81f7015a 0x1a2c28e8751153a) (w 0xad414b86790ed6 0x19ec3a280b50ef6 0x2cd201ac3f90c02 0x56c5ff808317ae))) (q (q (w 0x1cea041c51d153a 0x200c01a80830baa 0x2a7413587690f2e 0x1d4400d800904fa) (w 0x11c432e8477016a 0x3f400c800b0202 0x2402b8275004e 0x1d143a8851d0036)) (q (w 0x2a7407e810104d6 0x33423b40358016 0x6407e8101006a 0x2c3ae800b153a) (w 0xaac5b1880a806b 0x16ac56a85fa8107 0xdac1c4875481fb 0x6c00c892706ce)))) (q (q (q (w 0x1c4407e855b09ea 0x1d44013877b0ed6 0xda44b541018016 0x69e30180190a76) (w 0x68459a82670105 0x14740ad8367005e 0x1d120fbc2ab0016 0x23dc13584071176)) (q (w 0x1ddc52f81f70712 0xd400d8019034e 0x2c2437d87070462 0x1c4407e855b0b56) (w 0x9c3bd87730ed6 0x172a0d3c00b0ea2 0x8fc122851b0106 0x1584329858f081a))) (q (q (w 0x1bec3ba84e90abe 0x2c3bd85ab1612 0x8b4119867c8107 0x40423d8b2f0eee) (w 0x20c2ad85ab09ea 0x1c1c3bd871101fa 0x9c3b487730ed6 0x20e118800b0ea2)) (q (w 0x123c597853b0eed 0x20c30181a708f6 0xd42d580fd0ab6 0x1c443bd87510462) (w 0x20e00587730ed6 0x1dda080c0cd0699 0xfa42ad856915fa 0x1dec3b586f30776))))) (q (q (q (w 0x69c0fc8774834f 0x1dcc3cb86c90f32 0x9bc03f41a780ae 0xe241ce81f7810a) (w 0x101c0d3824588ee 0xd40ad801914ea 0x9c3b48751002a 0x8c4080800900ae)) (q (w 0x2c041851d0036 0x1943fe873a834f 0x2b4072808517fe 0xfac499426780ae) (w 0x156c2b487770f1a 0x1dd41b683e90f22 0x101c20e84ab075a 0x1bcc3cb86c90ed2))) (q (w 0x3a447b42758ed6 0x9bc042802f04ea 0x99c0a0804501f2 0x69c05a80d30e8a) (w 0x643b9800900ae 0x147401a801b02b6 0x40401380150016 0x22c2310106)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,14429986849),(8,105556270645262),(10,121510666362994),(11,33853944816855327812714540),(12,1827031),(13,14429511713),(14,4503239691823729201129373559562273),(18,136351656902706),(19,120410953170977),(20,46528334626506628647488815721754034182),(24,8892303533211192443049),(25,544998783004975163),(26,118211527262241),(28,11806461178467112640544),(32,265742618074669070),(33,1058472920454709362),(34,1117019165855006753),(39,8855495628299160346738),(42,846779546564911218),(45,1417231),(49,131957100593194),(51,9150643533478043730034),(53,213858165866511),(54,960732746783178471124440047654),(56,71031328720404924974973062),(63,544751652587818280838331834507),(64,136347160117308),(69,50032745381907),(71,4206321569051258912790),(73,8117414157133615882380),(74,5071147151356616597222010668662899),(76,8338914727844826472562),(80,8117432186925086769185),(81,544759510679549847462585991314),(85,64987621918987124745617555),(88,8782565635006407006921444038983686),(89,113648177709826069652488308),(91,41542715769455781328310738346728161414),(100,25993897478173524536410118),(104,16107003984),(107,1121499123834839191),(109,102814740209757),(112,833264898855452814),(113,6973707030560253460595),(119,34759015656392787813941270),(121,12081004590),(125,1581239),(126,14020390253675886247995),(128,1035946122064060530),(129,128657491894475),(135,27202970889757340920266758),(137,118211594469526),(143,128655343083534),(145,619037123106316535034809565299),(146,3449175),(147,65592158322987823815647265),(149,14020070494798304485403),(150,544998784414605372),(152,9224457533571145826479),(153,127005875159086),(154,9187496482082192269426),(157,1035949974918717653),(174,5071218968805516983999274190823538),(176,12885172249),(177,71032915243979706371031154),(179,56826191963904516446953612),(181,166029410254886),(182,9224430507025579278504),(183,130868618315755808142540814),(190,111834013960417611940257874),(191,11437526317883373985814),(199,824258249356419210),(206,4126059831970073725397927969633190445918314540),(207,7932928700348475007112),(208,64987289796530653948436616),(212,31736664204860319722733592),(213,4362461216),(215,126455515504777),(216,9187564043225978699891),(218,7084401006899159572629),(220,8523287577596651708530),(221,57495885442121480643095490468843241478),(225,36271944034520431816269876),(229,7342497225312351914061631659786246),(231,10994750418568285085706),(233,8633913992245639692430),(242,12282306710),(243,579423041849184350846082965619),(244,20268277807),(245,8633913992245169733770),(247,18438258805648117498970122),(248,75566055066682432951656587),(250,157233317101590),(251,2453378732626146177522840328782199298068668552),(252,1558304301049856059),(253,183628039012422),(254,9445854491254625575026),(256,129204361674891),(258,544751652587908354480348020884),(259,9224453029973129142442),(260,16108069005),(262,4462669912695798260101776034398354),(263,940871004106088858559850184732),(272,56826413324833400894414988),(273,63229099991127),(275,39216931939441972540383522010923368584),(277,128658296430691),(286,131954281717934),(290,94627661527410616830351538997392838012097313914527494375528816774),(291,1017933926738837618),(294,69521425977625283500105928),(295,1504261105521393678),(297,5192915903818625958335297424515186),(298,100617462112370),(300,102816485367922),(302,102816619585650),(303,1121496922798055538),(304,1117016964952383602),(305,3858483556528270033699254185809302377705127942),(306,571992982138325702268129689715),(307,4219137385828102573555212895445047),(308,972895731307823218),(309,972895730301067417),(311,981886983751221391),(320,121508719665298),(322,1126015367980163186),(330,7626953570371634206016490975977494),(333,108203325485551235583762519),(334,7969808679346279465096),(335,5071162015705027797582456099586162),(338,828762948696719399),(350,17833574512392270791196678),(352,7785363769252576936051),(354,1153058408301404313),(357,100617461899411),(358,8228085627021807526003),(361,8486321959278500765718),(362,6789108968389319221384),(363,15827698274045075341326),(370,14966702233),(371,136903694753961),(374,3357699280217553043471),(376,7932924208295196278922),(379,792375327445592968764011765785),(380,792372901440366748239057346574),(383,1414163272303001611),(384,1414190210337841178),(386,7896107292887120011378),(387,1058470169796796589),(395,7084031659498214383642),(398,35738087776288),(400,35738087587869),(406,1121523313090437255),(408,131957033328807),(411,105558485549103),(415,77380144844449966189871218),(416,105565801365684),(417,10470228001),(421,175926223011896),(422,1035946121862733938),(423,175926223011872),(424,175926222979104),(426,1058470171944280203),(427,12953395246),(428,6936682921528952782988),(430,128657491460122),(431,71032730817071915745009831),(433,1126036262392414400),(434,222656742391880),(441,14966694041),(442,13208332681419567013961),(446,127004733890631),(454,7969817691493806317718),(460,1474606),(461,6899906538517992513686),(463,986406529921523826),(464,1121528812863561843),(465,1630361895557537869),(466,8523220017003292156018),(467,1058472916428152946),(473,12766687287315840819219),(479,75566719221539875881320620),(480,119860459298963),(481,75566497802060347382907018),(485,842273747041992818),(486,1474575),(488,6863017558367844589683),(490,6288166003674624577568619723415585),(491,86446866914429972905386016),(492,8670811987840976789619),(493,1121499123834781831),(497,3984978655113130663950),(498,11677204506),(499,75566534713562341945073810),(503,9187519002831188582569),(512,16174973137),(513,481920898216419375),(523,34458149440711615975153682),(524,93700901469985510829514802),(528,120410819158130),(529,120410953375858),(531,64986330538815023928729714),(532,1017933924591100018),(533,569519521498016848592064020595),(535,5192915903819105618718857803251826),(536,981901281160478835),(540,517967839459205205),(541,569519521498012310903213572211),(543,77380439915785704130625651),(546,100948663637102303664816142),(547,71031291772857637833588850),(548,122607627468953),(549,73752592532275843088703636),(553,869297544567799922),(554,1540287703315832914),(560,824258247879999602),(564,1058472920589369458),(565,109416642166248092168249451),(567,12482781216),(570,127008761045161),(577,886442750283000439405181460550),(580,4464630028179209642009),(582,6863013050369298194547),(585,75566497788547345719312498),(587,136354006221005),(588,119311374590104),(589,55315034689386229911437448),(595,8338910223695779127410),(606,75566497802060897743159435),(610,63145672651096241947264470095374336060),(615,12765664862997775097882),(616,12953559197),(617,517976086736068650),(618,3431499767861029175324),(622,619044981382434483103981428850),(623,10469515297),(624,619040749994478366864044556444),(631,6863017558368448749683),(632,129208120270962),(634,15436898419),(635,15705333875),(637,127008760848519),(639,9150666051479267565703),(640,13208413754460270542886),(641,1612398074918617126),(643,15053047625036465766440),(644,1126024162059640946),(645,136905372663977),(654,12886179873),(658,36271648864101102147436584),(661,284757040001714394091854381062),(665,74962256289190369471160367),(666,74962034730069013874352183),(675,58829979705429),(677,58830449360938),(679,1080993118353318063),(683,1058472919582482546),(694,986394433817034909),(696,9445818461907851018441),(699,71031291772857638706036870),(700,9187523506430144848025),(701,202317723697232),(702,202317723664464),(705,47832447057934),(706,950359589014364275),(707,75264635128894884081279129),(708,75567014369447801798410354),(709,1125997770021953587),(714,1121528813870317752),(715,134705409581170),(717,138003944464498),(718,124808731189362),(719,1121496924475826326),(720,67103537417881881115041939),(722,1099004767009914994),(723,1126024165750882418),(726,1040432131384664214),(728,75566386963950124811018410),(729,2398342472750273396758),(730,136905641074802),(731,1010262439420710375717817466898),(734,1121499123834855559),(735,134704402956403),(738,3154378778),(740,1693419988130267224),(741,1693419988130267192),(743,66527433523256),(744,1499200),(746,1288079525166833686),(747,9187564043225643245683),(748,842273747042017394),(749,1040455773166362759),(755,16846250098),(756,16846119026),(757,74962256307210263055564860),(762,4243161012352003268634),(764,9187464955233519591538),(765,208914994790460),(766,208914994659388),(767,208914457788476),(768,432),(773,72846451641947976275509362),(774,66528171884636),(775,9224358427989453955211),(776,59379802447931),(777,544997684231733304),(778,1058472919313989746),(779,1441214007528095776),(782,77380439803174271895994525),(784,98410049232918),(785,1666398390298755122),(786,216055242899462),(787,218254266155014),(788,213308745809960),(789,34456525915544702910005266),(790,222652312666118),(791,224851335921670),(792,224853617901608),(793,3449143),(794,130298302439483),(795,481917599413059631),(796,3547451),(797,4169446096402129764412),(799,1157557611157217419),(801,16845856882),(802,3514649),(804,3383583),(805,238047421841422),(806,1932160244524965910),(808,619033492712845430058736082966),(810,9482684926257677164683),(811,105557076099114),(813,3186987),(817,8117274542246364086411),(819,504449343190302792),(822,1058448728514576526),(823,75264524642104469267742834),(824,3547439),(825,12953485487),(826,103916399558813),(827,8121098313),(828,30790016974870),(829,3547447),(831,172627285393437),(832,9150666053128802877545),(833,32644945066126123295170586),(834,544998782736539673),(835,13208332681419566800943),(836,175926223003704),(839,544998783407841367),(840,292764764252323854),(841,3547457),(843,1414180315135959090),(844,63779258458189),(845,75566534695549045162262733),(846,224307956056145),(847,9224435015573210218635),(849,9150643533480191475826),(851,508965587872514062),(854,3481935),(855,3514703),(858,3187027),(861,190221619183627),(862,3514711),(863,66195809909379998344691827),(865,292764214966353943),(866,7453272829182474403979),(867,1121502422638174368),(868,3514715),(869,842271545871089778),(870,9150666051479267631279),(871,409875400350056518),(872,481941791085092944),(873,2147663886),(874,986406529451376754),(877,3449191),(878,137455665397953),(882,116004315774998),(883,8191345281056015335538),(884,5050894462590847302437267722911859),(885,1017928977057505394),(887,8080516178031825715357),(888,8338928240844812271730),(890,58829979230234),(891,140752388055154),(893,3416435),(894,3449203),(895,8117432186374928293921),(897,121510599155912),(898,75566497648920365718945964),(900,3449209),(901,819718358127042586),(902,117657945956491),(903,8634076146022420430995),(905,827019512297705219007955206158),(906,136352328237115),(907,4362567712),(908,8670811988389457387634),(909,842273746773524594),(910,420),(911,424),(912,517970588104065111),(914,16108044397),(915,117659959230487),(917,360328655274328078),(920,9224493548622994382962),(922,981890282352754721),(924,1080983767806246939),(926,48384350666807),(934,8117481728719608438817),(935,75263159303789047847223432),(938,67103426741923787801411699),(939,1058473471284658290),(946,981902378725490711),(949,413),(956,9187383873397796814996),(958,1288149344155197472),(959,66528238829624),(963,292764764252356622),(964,416),(966,136354877808745),(967,1116998273120780461),(968,1745010702),(970,12482994203),(971,428),(972,119311441690777),(973,13872496542763753201752),(974,1035947773545725979),(975,1126024166489366642),(976,1126024165952209010),(977,4464621023177971605563),(978,3481959),(979,517972787932479526),(980,2147696662),(982,34759015656392788417978390),(984,3481963),(985,1121528814138802290),(986,1417262),(987,3547423),(988,1058448728514674830),(989,1360143716006092842),(990,39216688545572550453213186462837874828),(991,1062978720179503218),(992,828762948495417479),(993,69823657419017042332819571),(994,12618253053189897805911),(995,1581102),(996,986407080079966322),(997,842273745968218226),(998,1360145915297783822),(999,5071181823954803706365797377605747),(1000,9445854480806043885682),(1001,56630687907854),(1002,136355885252793),(1003,140753260757106),(1004,128649035210778),(1005,999917328803635350),(1006,13355951674953587712047),(1007,11806208973589042167833),(1008,9445854489604284416153),(1009,8191345281052122964082),(1010,93693927983656080322551830),(1011,986406526230118514),(1012,120407060603014),(1013,1058448728716075162),(1014,3416379),(1015,846853145309220564801958363154),(1016,102814874558598),(1017,1040432681274490926),(1019,569508639874179046496250413171),(1020,3481903),(1021,463901001343385614),(1022,56628540203022),(1023,1040432131183337622),(1024,3416445),(1025,3514655),(1026,9445854496201354182809),(1027,1017933926738862194),(1028,136343804387383),(1029,136352328237113),(1030,9187564043223428407410),(1031,6863013045421294633075),(1032,67103463626397587461988467),(1033,842267148361449518),(1034,77380440032892491400659058),(1035,1974318),(1036,1121520564580032626),(1037,3416411),(1038,69823805015469485922312326),(1039,75564763627949240576204915),(1041,1040455772025577647),(1042,4362338333),(1043,1040432130981970062),(1045,12618090917005437362198),(1046,134705007009907),(1047,66196252496120982392701068),(1048,14631010331),(1049,9187482952591478210649),(1050,517964540790104090),(1051,999917329071677587),(1052,8671010165468786425970),(1053,633900564601858795876507770995),(1054,842274297670213779),(1055,8228090127872923271190),(1056,14631010397),(1057,72846304000435343800713352),(1058,183625354657799),(1060,8486484158686758821927),(1062,1126002723596443802),(1063,9187564038826791084185),(1064,3099395317538511470598),(1066,32340684347767820887670790),(1067,11142315338119445266446),(1068,136343804182553),(1069,9150639008432972570679),(1070,8671014676764995158130),(1071,1126029114626760843),(1072,1126029114626662539),(1073,105563586494497),(1074,3416427),(1076,1099002568590942322),(1077,202317723689040),(1078,47834259308566),(1080,30239724142617),(1082,1004420377198420115),(1083,1099002566443196530),(1084,846779546565165170),(1085,233649375363086),(1087,34759827421229969580310534),(1088,842274297670320242),(1091,136355885252797),(1092,1040455772965273766),(1093,1121523313761656947),(1094,1058470170803527819),(1095,1098993770350174322),(1096,74962256293718160435437736),(1097,1121511768487010418),(1098,1153058410180837545),(1099,999917328870744214),(1100,1157528470878044299),(1101,75566202600093828680663154),(1102,9224371956382669840538),(1103,238048629948448),(1105,124807925784691),(1106,5192913425218427264829751012262003),(1107,32989308665882),(1108,614089292400828640248531665010),(1109,66528171720760),(1110,50583642456090),(1111,4966629390),(1113,9482644387811569066098),(1114,157236269940747),(1115,1157559254787448946),(1116,136901614207129),(1119,27506272503542194532073478),(1121,12081029288),(1122,9482747974451021127794),(1124,9224493557419087405170),(1125,75566202636138018593980530),(1126,633900564601858795876440662131),(1128,1058472919582457970),(1129,3154378774),(1130,32989308600346),(1131,517946946456313882),(1132,569508639911113083534869594227),(1133,63779258589244),(1134,48384350666774),(1135,56630755123222),(1136,75566534713553545852207242),(1137,594282251440225659523716825202),(1138,100616656593031),(1139,9224358431288592777373),(1141,8523413677836462268531),(1142,119861063278730),(1143,137455665553630),(1144,7084391993651047055421),(1145,6936818041063652671602),(1146,517946396431958042),(1148,224854490456104),(1150,109413756493959),(1151,5071181823954766790326662043091059),(1152,1288077325875019802),(1153,13208413754460270772294),(1154,4362534944),(1155,1121515067424546930),(1156,75262532168530987465097330),(1157,1058473471284396146),(1158,1121523315976364201),(1160,846779546565034098),(1161,1044962122311319752),(1163,777497074875311477968066723887),(1164,1121499123901980838),(1165,111230362982079015729111148),(1167,9445854489602204008563),(1168,1032517557195287414219215183898),(1169,119860459298951),(1170,1396163716999209010),(1172,12765664863547799822362),(1173,75564763627946491797192819),(1174,981904029939548275),(1175,896319142465953906),(1176,842273745229897842),(1177,1657386792527921232),(1178,63779392602162),(1179,9224493557421100908658),(1180,3210111812980367835146),(1181,35738154893344),(1182,1711431637659377756),(1183,8855495625550381531290),(1185,9224214309501433757843),(1186,1103484175300837491),(1187,8671010163816297185394),(1189,9445854480805909438578),(1190,12886425632),(1193,9224453029973129404618),(1194,9224457533572756398253),(1195,27506272508045244336586758),(1196,1693419988063158328),(1197,292766964819165209),(1199,1121530463204606041),(1201,1085494518957662409),(1202,7674566196924746129544),(1203,517973337956999210),(1204,7785513020),(1206,75264266383184935540662386),(1208,183624683593798),(1209,1085496717980950733),(1213,108203325485551235583762470),(1214,1053967119656853683),(1215,14020070494803673833564),(1216,1116998272918495291),(1217,1062978719844098218),(1218,127008761258150),(1219,16846184635),(1220,8523395679932774531207),(1221,517946396499173398),(1223,1058449279075721355),(1224,1044962122311319761),(1225,4362559520),(1226,27506272508045244403736594),(1227,157231907782663),(1228,9445602261634188050589),(1229,202317723664461),(1230,517963990832963606),(1231,1666466566462398514),(1233,65591900280288358920470668),(1235,3154329622),(1236,121510733349021),(1237,8560329705972183711912),(1238,111834161457776018038775858),(1239,71032583247640519358505117),(1240,1540294300318351379),(1241,136903762043084),(1242,1044962122311344342),(1243,136903761952921),(1244,8855495628299160641650),(1245,226506979508328),(1247,1121528814138802395),(1248,4362567736),(1249,56523739202121217682391154),(1250,507612241893141447603477659787),(1252,83566574960666),(1253,14967062642),(1254,1121531011081502901),(1255,8228090130622240235674),(1258,105556270645270),(1259,140753260757179),(1264,616563963369134864528970277043),(1265,9224439512026951860429),(1267,5903665253400881897533),(1271,1126034609567867034),(1272,75566055066682432951656602),(1273,1711434386572542012),(1274,1288077325875019790),(1276,128108541304966),(1284,9445854489054595588249),(1285,12618090910408166268950),(1286,100063678832672),(1287,9187564043226314096814),(1291,136351656189984),(1293,12953485480),(1295,1153058409375310005),(1300,116009685147786),(1301,136352328237088),(1302,75263491412736369298186390),(1305,1032514536947242088814227193882),(1307,224854087524358),(1308,222657211752454),(1310,1126002723327918234),(1312,8670956099179688181899),(1313,1058449279075868826),(1317,75566534713562343086047370),(1318,1053937981793214605),(1319,8670987650767506497709),(1323,128107668996300),(1326,106115557187752),(1330,977399328853729337),(1334,105565801308316),(1338,8486502191235264069766),(1344,1040432681274695830),(1347,1040449725651321031),(1349,9261233907786281304210),(1350,1126029110868287563),(1354,35738087735338),(1358,12886147105),(1360,126456051392551),(1364,56826413423925238221193362),(1365,75868655510502512621174958),(1366,1126029114627170474),(1369,1504258906229702670),(1370,856725237389530740534217719834),(1372,9224430507026250530986),(1373,833266548458487961),(1374,12886179901),(1375,824256600088977543),(1378,8191340768108727459987),(1379,1040455773099180166),(1385,1126002722925289626),(1386,12885401659),(1388,968374537145409671),(1389,8670987648018593210506),(1393,3357699280217485934598),(1394,1058470170803527855),(1397,12685050024),(1399,77380440032895240448180391),(1401,202317723697256),(1402,8670969634721742692491),(1406,1657391190910009447),(1408,7969898749689559433364),(1410,1558304301117038618),(1411,11585037196439035723823),(1412,3408064),(1414,13355929156955920621615),(1416,1121523315976298665),(1417,9482747978299311702166),(1418,532509),(1421,136349643120727),(1423,136353804386393),(1425,8597218688323234226386),(1426,1121523314097250473),(1428,9445777918512933830745),(1430,1121502422637977753),(1432,12953485484),(1435,1058448728514699406),(1436,75263159357832243644145800),(1437,137455128527041),(1441,224308023345251),(1444,14832845001),(1445,1630365194696540202),(1446,9150666051479267508390),(1447,96217066496138),(1448,9224453029973129003178),(1451,12618554848791562485782),(1452,100615582834826),(1455,981870491076845706),(1461,842273747780182166),(1463,842273747646120104),(1469,1058448728514674823),(1474,75564763632450092364177547),(1480,1657456619972722792),(1481,1040432681274720431),(1483,91276076326414622486913038),(1484,66528171753532),(1490,7626485627525553365355790273511464),(1491,11437499272096421175318),(1495,824254950418882710),(1497,828762948898177171),(1501,14630608971),(1503,183623408468015),(1504,1504258906229653551),(1505,1396163716999208998),(1509,20267261990),(1516,3506368),(1518,9039909001651203514542),(1519,136905640812658),(1522,122610243788823),(1526,13355951674954057474095),(1534,12081029292),(1535,1474735),(1538,1040432681274515591),(1539,6863017558368784269427),(1542,1121530463808970936),(1548,1058466320700645515),(1551,20268245039),(1557,16174710959),(1563,224307486441571),(1576,1974452),(1580,9445854489053589069977),(1581,103916131229862),(1583,65288746582760457151651976),(1589,14314966166514163875880),(1596,157233317150742),(1597,1288077325338148889),(1601,1040455772226789511),(1616,5192913420079976027137112645279898),(1618,119857237680263),(1620,12081004711),(1624,8117490718327281238164),(1632,127008761110697),(1634,16108069098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c155898b0e89 0x27e421d85e5016a 0xd9c01787550342 0x6400a824d0276) (w 0x2a74248851d0036 0x1f82041c00b02b6 0x262c155843f1646 0x10ec05a80d30e8a)) (q (w 0x4ee248801b0032 0x20dc53a8b010855 0x6409d80cd014e 0x2a74248851d0036) (w 0x27c658413b8016 0x29c41b847306da 0x1d420d3c019019a 0x4ee01380450276))) (q (q (w 0x56c06982670e89 0x15c10682450463 0x4ec4a581010012 0x9c00d80190106) (w 0x12443b987510a3a 0x2c0ad8035153a 0x15c0fb4083808a 0x50411884768203)) (q (w 0x1dcc00c826f0712 0x40401780570922 0x9c28e801b0012 0x56c01a8045153a) (w 0x8f4106413b8016 0x11dc0d180e50436 0x1fc026838904d6 0x404016802f0276)))) (q (q (q (w 0x2a7424880270032 0x6c00480830c32 0x56c01a80450a3a 0x2d2412640838016) (w 0x124401380190106 0x20e022800b153a 0x29c23b8b010711 0x14742488083019a)) (q (w 0x2c00c8045153a 0x9ec1a040458036 0x11cc078809f027e 0x29c066815b0032) (w 0xaac3bf40838016 0x1d7209dc77b08f6 0x1dda093c00b024e 0x1d1409381a3845a))) (q (q (w 0x1040d441279502 0xc8c38380730b92 0x2e643b581f3064a 0x49c39d88ab0c1a) (w 0x12443bd85ab0276 0x18400a808308f6 0x37c013836d0ea2 0x640228837019a)) (q (w 0x123c58040418992 0x151421a84168107 0x1b2443284a90956 0xfa42ad87971612) (w 0xe9c3ba83c5075a 0x3e4043800709f2 0x200407e41278ed2 0x4ee005855b1612))))) (q (q (q (q (w 0x1c2a0d4c073115d 0xea40d4873b0ffe 0xdbc093813b07d2 0xc6c3a8877b08f2) (w 0x124407c809f013a 0x1840d381410292 0x1134041836d0082 0xd4013800b02b6)) (q (w 0x640228837019a 0x106005851d014e 0xb743748331101d 0x235c3a280d304d6) (w 0x1043a880810362 0x9c00a87c30992 0x1da408680450032 0x1d7401387510646))) (q (q (w 0x39423940838016 0x27605784310202 0x3c4051827b0419 0x34c2398431015e) (w 0x1474013815b0032 0x396041800b0082 0x28c07c831b11ad 0x56c00c809d0282)) (q (w 0x15c3a88035004e 0x147400d80410012 0x3943a280830016 0x3962258268813b) (w 0x3314080c683102d 0x3941b683e90ab6 0xeb4141827b01e2 0xbc0ff877502ee)))) (q (q (q (w 0xc6c04288d1005a 0x28c07c826f009a 0xd40ad81410e9a 0x11401387690ea2) (w 0x6c020800900ae 0x274041800b0a3a 0xb40d980f4813b 0x14740da809c8147)) (q (w 0x80c3de40e58016 0xb4017817706da 0x394050826f010a 0x20c04e80ad015e) (w 0x56c28e800900ae 0xd4013801b0016 0x9bc4d140838082 0x14740ad80a10292))) (q (q (w 0x5456a8b98813b 0x1d4401a809d0992 0x15c248877b004e 0x147400d80410012) (w 0x27ca04ec00b0106 0x2c24400807f0992 0xf8a03fc51d02b6 0x23441f487750ab6)) (q (w 0x9bc39d807f002a 0x194025804900ea 0x1da43a88045006a 0x122c247836d004e) (w 0x2402b84910ef6 0x20c28e801b0082 0x39604e831b0016 0xeb42ad81010add)))))) (q (q (q (q (q (w 0x1d343ba80f907d2 0x1da400a80430cc6 0x406005851d00ae 0x147402b874d07d1) (w 0x49c09b807e824f 0x3ac0ff81010276 0xc6c072808501d2 0xdb43bd8057013a)) (q (w 0x124428e87510012 0x104041848b091e 0x9c00d800b02b6 0x2c54e8045006a) (w 0xe7c0258964804f 0x16844d48009005e 0x108c37386d5113a 0x6c0ad80190232))) (q (q (w 0x190c005851d153a 0x540a24035804e 0x56c08a80570083 0x29c2134045804e) (w 0x6c00486cb0222 0x2c28e8a9d004e 0x78c321831880ff 0x9c28e807f022a)) (q (w 0x1ff43b940838016 0x14c468873b00ca 0x27628e80570d8a 0x100405a804f05a5) (w 0x2cdc042873b0fb6 0x2741dd804b06da 0x5dc0168083047e 0x64022833b0672)))) (q (q (q (w 0x15c01a8a9d02b6 0x45438c874503c6 0x9c005851d00fe 0x2bc00a86fe808b) (w 0x9c01a8a9d008a 0x116005851d00fe 0x1ff4113837f0ee5 0xfa40db879906da)) (q (w 0x1b1439d85d90e8a 0xb437f80af00ca 0x28419d833902ee 0x45401a8053002a) (w 0x9c28e807f00ae 0x1a9a041c00b153a 0x1ddc2b7808307f2 0x19402287750ed2))) (q (q (w 0x14c00a80a10676 0x1fc02b8115006a 0x8e4005851d004e 0x28419d833902ee) (w 0x9c08a8035002a 0x2c28e807f00ae 0x2b419c813e802b 0xeb4039872a80a7)) (q (w 0x5dc016808507f2 0x75c0ee80490e76 0x1dd401a8769037a 0x45402b8053008a) (w 0x2c54e851d00fe 0x212041c15b004e 0x10204ec02d0206 0x12c04e81770676))))) (q (q (q (q (w 0x1140298083002a 0xd403f811500ae 0x147454e802702b6 0xeb445740158016) (w 0x1dd44e2836f00ca 0x1c43b484db1516 0x2aa45c286ef01a6 0x75c0a2813f015e)) (q (w 0xcec1108009022a 0x56c0ba817100be 0x147454e80270036 0x34c0f240358016) (w 0x9c0298aa90083 0x10454e404582b6 0x29943ae40418016 0x1dec020847b1156))) (q (q (w 0xd40bb80150922 0x25a2020c00b153a 0x1dd42f7869f0ab6 0x24aa025c5ab025a) (w 0x12c3bd88950c06 0x1ddc08a8007002a 0x147401a81770472 0xe32025c0270016)) (q (w 0x16fc025407181a6 0x5dc038801506d6 0x56c0058a9d006a 0x16fc05786fe8097) (w 0x1fe28e8a9d105a 0x1bfc3a784c90101 0x20654e802d02b6 0xdfc05182670ee5)))) (q (q (q (w 0x2bc1b68745072e 0x10402580710102 0xd40bb80450636 0x4540298015000e) (w 0x56c0138a9d0a3a 0x1f0c05940838016 0x642e185ab003a 0x760058777002a)) (q (w 0x1dec17585370bc5 0xc43b58707003a 0x2bc140836d0106 0x1c4025807f0102) (w 0x54022831b0082 0x4540298177000e 0x9c0058a9d0a3a 0x342003c03502b6))) (q (q (w 0x1dd4042823907f2 0xb400381e30092 0x56c08a805302ee 0x2c28e8a9d004e) (w 0x6cc0cf4007806a 0x4440298177005a 0x6c0ad80070012 0x2c28e8a9d004e)) (q (w 0x95c0554007806a 0x2c04016836d02ee 0x68408880cd014e 0x15c03080090f32) (w 0x2a7428e8035000e 0x9c00d800b02b6 0x6fc14582fc800f 0x5bc035862900da))))))) (q (q (q (q (q (q (w 0x19c415882ad0692 0x189c35083b48017 0x6e2f48608802b 0x7601d803d0a95) (w 0xa62013c0c70531 0x16cc3a8402d8492 0x382018c75d0e8a 0x1cec0328b29035a)) (q (w 0x181446986d3036e 0x6427240358032 0xb4405b8bdc8083 0x11600c86070506) (w 0x181c302884d1941 0x12e10e873a8093 0x16f412880450bc1 0x1cea022c60505a2))) (q (q (w 0x21342f0406b83a2 0x18144498bdf096a 0x3ec4a6406d8c0e 0x5dc02d86d280e3) (w 0x11ec05d8071008a 0x643b3872d163e 0xaac0b48998808b 0xc7433c87370eba)) (q (w 0x21c412480ff0e76 0x2f430287511392 0x256a02dc0190ece 0x5dc3ae8049157a) (w 0x1cec07c8ad30452 0x2f402d88d31392 0x11ec30380450e8a 0x643b3872d163e)))) (q (q (q (w 0x5cc05d8034808b 0x1cb400c8767008a 0x8a41708832808b 0x2a7411782e702ee) (w 0x6458f847b008a 0x74a024c9cb008b 0x241c339405b832e 0x1a2c33d82f70eba)) (q (w 0x1dac300873b1006 0x1d9c05d88d30f2e 0x1d1203fc7510032 0x2c7c23d807f00e2) (w 0x1c600c872d008a 0x3e403fcad30e75 0x20630387a911a6 0x1d9c39680bb02ee))) (q (q (w 0x124022807100da 0xd423d8019163e 0x12405d807100da 0x1143968b1f08f6) (w 0x286a01ac0190ece 0xd454e890705ce 0x6458f847b008a 0x21344f785e0806b)) (q (w 0x1cea022c6070c0a 0x8fc2c54049964a 0x60c343829900db 0x20e505877080e3) (w 0xd43bd86850ba1 0x1dec2448744813b 0x6401a809d0ece 0x28e27f873a813b))))) (q (q (q (q (w 0x2a7407d88590eb9 0xf5c39d40ab81f6 0x1e5c3268650815f 0x1cea059c2bb0c0e) (w 0xcec47940b78cda 0x2cc3bd40bd9386 0x27401a87270e8a 0x27600c80ab0ece)) (q (w 0x2b8c3178b4306e9 0x49414a84568157 0x1cea059c7090c66 0x27439640cd9372) (w 0x34600c8766813b 0x18f416180a50051 0xdc419087df0c82 0x1d44000862506a2))) (q (q (w 0x115c209840b0eba 0x1af4345800f006e 0x23743d486d30c8a 0x34405d87970ed6) (w 0x13dc40e4001806a 0xf34336877307b6 0x1cc39d88df0102 0x1ea436980f900ca)) (q (w 0x2ec04e80350002 0xacc1a8400181a2 0x1dac345875d0e8a 0x108452b40018002) (w 0x1cc416884990bbe 0x18140bb87d117be 0xa604e80190c0e 0x169c49b89e106d9)))) (q (q (q (w 0x155c1db84b308d2 0x2d3a052c60709e2 0x16c39d40d380ea 0x19240ab8c7b00ca) (w 0x8cc3bb86170d16 0x2743a880a50646 0x16e06880bb0002 0x1dca052c421126d)) (q (w 0xa41f780e591be 0x10404e80350032 0xa600080d10176 0xd4072805b0ba1) (w 0xa406880bb0082 0x16c12e883e80b7 0x34405d80010052 0x1d1415980308053))) (q (q (w 0x5da018c0bb0eba 0x1af422b84071126 0x27401a805b8f2e 0x1d140bc80b081d3) (w 0x11641b7800f0a22 0x1b4c07286bd0a5e 0x27401a87970c02 0xbcc05d800101d2)) (q (w 0x606880290062 0xc400080bb0101 0x654e80d10052 0x1c9c007c8d30f8d) (w 0xa600080fb0032 0xd0c11782350c39 0x56c000809d0c0a 0x992000c72d0052)))))) (q (q (q (q (q (w 0x209c6028a810196 0x55c44f80650556 0xa60cb80010032 0x1924345880b06a1) (w 0xaac482403187ae 0x174401480b51502 0x200c300800105ca 0xd651580298f2e)) (q (w 0x2760c3862d0cc1 0x87c022c04502ed 0xc7407c87510163 0xb943ae87451202) (w 0xa43b387971006 0x181423d8a090032 0x1da205dc001006a 0x26dc05840d18f2a))) (q (q (w 0x2c9443f8751078e 0xdbc1bc8371063a 0x3e401b875d0e8a 0x1ea436988dd08ae) (w 0x1af401a800105ca 0x6401487670f2e 0x31c3a240358176 0xa43b38035006f)) (q (w 0x4243c840298032 0x61c32f862500d2 0x9245d382990572 0x13da01ac6010cf6) (w 0x5dc563818f1832 0x87c27282cd091a 0x6400082e5032e 0x4644e78bfe8177)))) (q (q (q (w 0x139400082e50176 0xf5410740bb8032 0x1d4423f847d0232 0x202c0638ba70166) (w 0x181c3ae80bb0e8a 0x1c4438e851d0252 0x1d9c300867b0ed6 0x1dec00c84e5093a)) (q (w 0x2b441740e58052 0x1f403d81771672 0x86c10f822501f2 0xd240de817911ae) (w 0x9245d387ad0532 0x19ec0ad800105ca 0x643b380c70c02 0x1814504804480f7))) (q (q (w 0x2c940bb40458002 0x1cf4030836f00a6 0x87c022847b136e 0x1d7403d87510232) (w 0x417280bb0e8a 0xa428e876702b6 0xa6072801909ca 0x11609280b30105)) (q (w 0x250a029c8eb1121 0x31c016407d8222 0x12dc5bd8576805b 0xc1c572835f0736) (w 0x1d44041c3550002 0x139427a800105ca 0xc43a240bb8032 0x2ec3b3875d0ea2))))) (q (q (q (q (w 0xa400082e50032 0x80c0ea89828063 0x63c0658baf02ee 0x13941aa848d0012) (w 0x6400082e509ea 0xa401882f31456 0x178429889cc8063 0x26dc0bb88b90af2)) (q (w 0x25cc0008605109e 0xb94018860712aa 0x13d400c84e50002 0x63c45240bb8052) (w 0x396000860505ba 0x1d743a8831d0e89 0xd5401880e501d3 0x64272800105ca))) (q (q (w 0x153c01480bb09ea 0x13d400082e50176 0xb6427740318052 0x8b417240bb8002) (w 0x3e405840e58002 0x2c63cb880302a6 0xa842ef8279180d 0x1dec0bc851505ba)) (q (w 0xddc14d87a709fa 0x643b380010c0a 0x3fe38e86db01d7 0x1dec0bc82dd1231) (w 0x4061bb829b0f4e 0x1dcc3bb822b01fe 0x1b6c00087670eea 0x6401480e50e3a)))) (q (q (q (w 0x3a607480ff8062 0x181406382c50161 0x1cf423d80b18002 0xa6c1bb877b0207) (w 0x1c7436d800105ca 0x1dd407480190ece 0x1ddc01487730062 0xc607f874501ca)) (q (w 0x12b4527805f0125 0x2ec0b681770012 0xd54041818f091a 0x13d400082e50c0e) (w 0xc428e815b0052 0x68a02fc01909ca 0x1dd400082e501d6 0x20c08081a28107))) (q (q (w 0x643b3800105ca 0x17c11587730eea 0x17e014871d0db6 0x1d7403d880b174d) (w 0x31c28e86010cf6 0x17c3a280190ece 0x3942a7407b8062 0xa427a800105ca)) (q (w 0x8b426287768107 0x20c1ea87750456 0x101c03d87510232 0x181c272837710da) (w 0x1dcc3ae800105ca 0x1e24432876b0e22 0x147401486010cf6 0x1d1400c8767018e)))))))) (q (q (q (q (q (q (q (w 0x1d0a014c03100be 0xa2018c7470446 0x240455a40298452 0x401482e480bf) (w 0x411482e48053 0xb3c12a82a080f7 0x20e0148001032e 0x41718bdf1819)) (q (w 0x38454040938052 0x3964c9875c8177 0x3a601481730179 0x2075c4490001) (w 0x89417240ff86e6 0x147407241018002 0x1a4c34440e58ea2 0x45638a87508223))) (q (q (w 0x20e00082e50106 0x1c943b585151375 0x24c17185df0eee 0x181404181fd17be) (w 0x40407580010052 0x1f043f48a408107 0x417282cf031e 0xb9407288c30082)) (q (w 0x1d42049c1010002 0x24c08a40e59302 0x177c11685388127 0x252c5ef82e3092a) (w 0xa4000860502e6 0x4172809317fe 0x118446140938106 0x1dcc04780b5175e)))) (q (q (q (w 0x1d9c24e800105ca 0x10401480830032 0x169c12a8bfe81d7 0x13cc00082e50c0e) (w 0xf2442841018052 0x11fc3e98ab30762 0x53c06080c508fa 0x404203886d08aa)) (q (w 0xddc3cb86af0d7a 0x3ac3bd87730eea 0x20c00c80930ece 0x8fc20385a681d7) (w 0x202c5f2867910da 0x3ac3a2877306ee 0x643b380290c0e 0x20c020809309e6))) (q (q (w 0x181c4648bfe81d7 0x40600082e50052 0x3ac041809309e6 0x1d145f2808e824f) (w 0xa409381378ee6 0x10400c8767093a 0x132410241278106 0x16a428480a70bfa)) (q (w 0x101c4a5842f1136 0xc8c39e886d08f6 0x4043a2875d17ca 0x1dcc1bb876b0e22) (w 0x49c0ad851d0ea2 0x20c04984f301d6 0x6430386050ece 0x20e02080290002))))) (q (q (q (q (w 0x2406588750f95 0x181c12e860f157e 0x417280290032 0x20c51580938082) (w 0x405882e481d7 0x16a058c0190ece 0x20423d836f164a 0x1d145f280b10206)) (q (w 0x4172802901d6 0x20c04987670082 0x127401481370032 0x20c04987670082) (w 0x3fc5fe40198032 0x6428e811901d2 0x417280830082 0x18bc34e400180f6))) (q (q (w 0x65c2d680ba8033 0x55405a80650053 0x1063cb88030f52 0xe43a2405b81a2) (w 0x1d743a8877b0073 0x16e02d86010d26 0x3f43478301002d 0x4340fc84ab0756)) (q (w 0x1da43a8877b081e 0x13e402d80070ece 0x200440d87ed0aea 0x3442e240179612) (w 0x20600b807b8e76 0x18bc36c84eb0d1d 0x17540fc86bb018a 0x1d443bd840f0766)))) (q (q (q (w 0x13e404080070ece 0x1af44018b091036 0x1da400b873b0f2e 0x16e02d807a802f) (w 0x232c4688aad0781 0x1a5c46a823f037a 0x179c3ae832300f7 0x1cec18b877509e2)) (q (w 0x43458487ed045a 0x16c00387670ea2 0x1d9a00bc769002e 0x10e05a80c70086) (w 0x3c4015809b01b9 0x434020408181ee 0x24e08685c48107 0x1da404980830e75))) (q (q (w 0xa92041ca170ea2 0x1cc0fa8213016a 0x229c11f8b930e76 0x1edc33882ab0692) (w 0x24e443640938c02 0x139c0be8439016a 0x26e003876700a6 0xbd43178c370b25)) (q (w 0x7d41a58211018a 0x24c04d873b00e6 0x19c4349876709f2 0x26e00386010f6e) (w 0x26c3a280c701dd 0x12ac0fc86bb0756 0x1af436486fb0766 0x1e5c58488350f6e)))))) (q (q (q (q (q (w 0x1da4068840f0c02 0x1c3b380170ea2 0x1b32041c75d0106 0x2ab4491409b89e2) (w 0x5e40de894711a2 0x180433882130422 0x179c04d873b00e6 0x198a04dc00709e2)) (q (w 0x209c5ff804d015a 0xb5c0cb806503d6 0xc5c0fc84c90e76 0x2a743ba87d9075a) (w 0x1b2408680070ece 0x316c0b340b18f2e 0x2ffc02680570e1a 0x65c0f588270052))) (q (q (w 0x1d4404d80b08053 0x16c041851d002e 0xbe200bc1150ed2 0x1804338869300e6) (w 0x41b1404d8b8a 0x20e30f87d680b7 0x1cea04dc80b1275 0x31c05940b18356)) (q (w 0x10841d381628167 0x2ee00084f10de2 0x376264832313e5 0x21b422b847d1271) (w 0x42408284c1080e 0x1af440181f501f2 0xd2a074c0010f2e 0xf4c074814b0126)))) (q (q (q (w 0xc8c2d58b990bf6 0x1dac345871101ba 0x5c2f6822d0e76 0x1c3bd87510ece) (w 0xe2c3d140dd929a 0x3ae28e84c91352 0x87c1e882cb1575 0x3be0cb848d0012)) (q (w 0x3a407c83fb0e25 0x1e5c357880303ea 0x11442e740e98002 0x13ac0c485930a42) (w 0xd2c36b866105ea 0x30406280930c5a 0x84c0e280e90296 0x3bc39d80730422))) (q (q (w 0x1bf433880eb15ea 0x1dac38e86010d16 0x13e414480dd0eee 0x1d9c00b85ed0a7e) (w 0x14743bd8751153a 0x24e000894d000e 0x1d1440580c71315 0x1d443b3809301bb)) (q (w 0x1efa049c94d000e 0x135c35184af0c6a 0x3142074c51d0992 0x210a077c02b18be) (w 0x2ec1b684010706 0x13c4305897301de 0x1f8c00480830056 0x56c00b80e915ea))))) (q (q (q (q (w 0x1c28e8751153a 0x1d740008093129a 0x1d44019877a8107 0x11b416040338992) (w 0x209c02881ea8127 0x24c25f83a903f6 0x208c0cb80f906de 0x13dc026873b0082)) (q (w 0x1e5c35780170066 0xe1a020c0010106 0x1cec155882311fa 0x14543bd804d12b2) (w 0x1dac38380411226 0x106041875109ee 0x1f3c4c886030ae1 0xd9c1b489630a52))) (q (q (w 0x20c27b80170082 0x1d2a019c0010066 0x1060198759063a 0x1a2c02080390ea1) (w 0x2c2019c0330ed6 0xcc04184f700a6 0x1d2c29a87828073 0x20c0198039141a)) (q (w 0x1cec039811e8067 0x1d9a020c22d0073 0x136003875101ba 0x13402080530071) (w 0x1d7404184f70066 0x13631b873a8067 0x1f8c01c80d30051 0x1474020877701d6)))) (q (q (q (w 0x11bc0ad80070ea2 0x1dec00b80330106 0x30c0ab40178002 0xce3f387668053) (w 0x5e3ae801701c9 0x235201cc7d90ed1 0xfb42be404181f2 0x23a028c76b0de6)) (q (w 0xca029c7d302a2 0x1d12019c0b5018e 0x11ec30940939202 0x1de03b873a8163) (w 0x314087832f069d 0x14c047803d0112 0x14e3b5868b093a 0xfdc1e4803d0029))) (q (q (w 0x31c04740159566 0x20ac06281ba807b 0x200c39083770766 0x1e5c36486bd0d5e) (w 0x1dec00b8773011f 0x1da44a680070ece 0x12a454685fe81a7 0x237c23f88be81bb)) (q (w 0x1f4c0a7806f00d2 0x39600387670956 0x1154436847f1329 0x133426580e5093e) (w 0x1b2440186bd0766 0x1c3b383770f2e 0xe42f380dc81d3 0xc8c46a81bd01d2))))))) (q (q (q (q (q (q (w 0x1b243b587110ed2 0x25c407240dd8f2e 0x1d9c1bb8b05075a 0x3428040e5800e) (w 0x11fc2278159117e 0x17cc57e400d88a2 0x34c06e40eb8f36 0x1dec3a880170ee6)) (q (w 0x2aca069c94d01a2 0xebc0a780c50156 0x1b2435780e511be 0x104438e86db0f2e) (w 0xebc00680070ece 0x1bcc00387671336 0x1b6c28b88030ed6 0x1b2425488ad0e3a))) (q (q (w 0x10dc075400d8f2e 0x19dc4cd87a309aa 0x145c3b587070de6 0x11f41e486668157) (w 0x237c55987d308fe 0x1abc00387670156 0x57c0a5814d0f2e 0x3763bd8773093a)) (q (w 0x116c034847f10fd 0xddc0ac88df132e 0x15042a9877481cb 0x3940a787d30752) (w 0x2e642fd83d30ab6 0x1c3b384f50b56 0x1af4401876b0e22 0x3960de87730f2e)))) (q (q (q (w 0x1a4048862f0b6d 0x200c0ac899708b6 0x150c1ba40918d7a 0x1a9435983b507fe) (w 0x1f4c1e4803f0c5e 0x53c06280c11566 0xddc05580e50122 0x1abc0af80070ece)) (q (w 0x1dcc38e86db0f2e 0x37419188d5114e 0x34c24e87510ef6 0x1fba00bc017129a) (w 0x5435c86ab024a 0x52c0a68105146e 0x56003876706ee 0x19ba00bc0170eb9))) (q (q (w 0xb8c2ef403f8a16 0xac41a8409197be 0xa603780288157 0xd32060c0010f65) (w 0x44df40d381aa 0x3764a984c281ab 0xdb4589842104a5 0x242c30a89850046)) (q (w 0xef423480090336 0x10a4464816d076e 0x8e2f484f1121a 0x23ba072c2db09dd) (w 0x69404e40eb8002 0x200c3be87c6813b 0x1a6a077c7510f2e 0x1dd2078c0010bda))))) (q (q (q (q (w 0x1e640788229009a 0x1cdc23988971352 0x924311867f080e 0x2d406387670002) (w 0x41401a404d8ea2 0xa402687a918f2 0x9440186fd0c72 0x9243cb871d0c02)) (q (w 0x13e407d877b0ea2 0x106c543402581de 0xa6000847308ee 0x1f9c07c822907c9) (w 0x31c3b3802501de 0x11ca012c00f016a 0xba42488805133e 0x186c3a8872d0492))) (q (q (w 0x31c05c87670002 0x9438e86fd016a 0x41404e8298806b 0x3a026c249174e) (w 0x1c94586400f806a 0x6c07740358ea2 0x400780250c36 0xdb2007c0fb0e8a)) (q (w 0x1e64014401b8716 0x27624b8468804b 0x180433882bd0421 0x13ac138858e81df) (w 0x28dc36c87cd01de 0x19c4016818102f6 0x53408286330dfa 0x269c38e86010cf2)))) (q (q (q (w 0x1d1406384f90492 0x3c003876701f6 0xd2077c7c70ea2 0x60451b86d909da) (w 0x19c43ba814d10ae 0x269c3c488650c02 0x13e40038767018e 0x3c3a2873b01de)) (q (w 0x406e403581f6 0x5e45cb829881bb 0x3741db836d130a 0x18cc06380f9029a) (w 0x1d9c30086710e3a 0x28a407a40f7800e 0xa5c11f82ab0b4e 0x261401781790532))) (q (q (w 0xef41db883906da 0x7d207ec5e709e2 0x13c439d80c701ee 0x1d9c3cb88030bce) (w 0x3c05d8745000e 0xd607d80ef006a 0x1e5c40180d103e9 0x1d9c07d8745018e)) (q (w 0xd439d800f000e 0x3e3a8823b0452 0x1eea01ac1510ff9 0xcc46940ef85f6) (w 0xd43ce403381f2 0x3bc14c40f7801e 0x4343ce884901ee 0x19c438e863301f6)))))) (q (q (q (q (q (w 0x1dca077c00f0c02 0x1cec12482d3006a 0x1cec2e2800f01f6 0xcc07740358452) (w 0x8a439d80350b8a 0x1fea019c0fb0e8a 0x31c0a681830fca 0x1cec4d380070ece)) (q (w 0x1dcc38e86330452 0x1c3b380c7001e 0x3e07d80330e8a 0x1d42019c0730ff9) (w 0x13ac2c9400f801e 0x3be0008476806b 0x182207bc00108e1 0x426140ff8002))) (q (q (w 0x40e00084c68203 0x2272082c00108e5 0x437841098002 0x49e00086f6822b) (w 0x275a09bc0011311 0x44f1413b8002 0x52e00087d68283 0x2b120a7c0010785)) (q (w 0x44f841518002 0x58e00088e282b3 0x20420b3c0010979 0x459d41698002) (w 0x5c600081e682df 0x1c3a0bac00111fd 0x436e417d8002 0x48e0008122830f)))) (q (q (q (w 0x26ba0c4c00109b9 0x4270418f8002 0x67e00081f08337 0x61a000c0010dcd) (w 0x120424441a18bce 0x62e0c5873a8347 0x1cea0d3c1e10e75 0x77c39d41a983aa)) (q (w 0x6560ca873a8367 0x1cea0ccc1990e75 0x77439d41b58436 0x65e0cb873a836f) (w 0x1e20ddc2190e75 0x1d439d40798416 0x6360c6873a80eb 0x1cea0dfc2250e75))) (q (q (w 0x82c4d541c5842e 0x74e10588e083a3 0x1cea0eac20b0fed 0x2b6c39d41dd903e) (w 0x78655f873a83bf 0x1cea0f2c7b90e75 0x224439d41e795b2 0x7c610588d883d7)) (q (w 0x6ba0f9c3550e75 0x82c50741af8416 0x7e6479873a83ef 0x1cea0fdcb110e75) (w 0x82c52642038bb6 0x836178873a840b 0x1cea0b8c20b02e1 0x1fac39d42119486))))) (q (q (q (q (w 0x5f6105817c842f 0x1cea10cc20b1555 0x2e4c39d421b8c1e 0x806100873a843b) (w 0x1cea10fcc2b0e75 0x123439d422188ea 0x89e223873a844b 0x1cea114c3a50e75)) (q (w 0x16c439d422d8a9e 0x8f6362873a8463 0x1cea105c20b0e09 0x2f439d41318262) (w 0x916478873a817b 0x1cea070c0e10e75 0x39439d424d8906 0x946003876681cb))) (q (q (w 0x5a129c9290ecd 0x3c3ae4017801e 0x99e3a8899304cb 0x9443b4810d0be9) (w 0x184426480a084d3 0x260c103855b0412 0x2a5446b81bd01f2 0x9a42f6875d0646)) (q (w 0x13d400787510492 0x104c01a420984ce 0x3c400d40358db2 0x17f42b184c909aa) (w 0x12742d485b50bf6 0xa640c280148037 0x6c2d2823f114e 0x1cf443684070866)))) (q (q (q (w 0x1d741918777018e 0x1dac388853f093a 0x147409486010cf6 0x56128877306ee) (w 0x13f43608519090d 0x1b420480690c5e 0x1cf44368791132e 0x31c06886970766)) (q (w 0x543b4875d0eee 0x1d4454e80df06ee 0x179c2e1800f0ee6 0x1edc13382510412) (w 0x1b2435e86010c72 0x5c38e86db0f2e 0xea40a687d2802b 0x2a5446b81bd0ab2))) (q (q (w 0x1d44124875d0646 0x17b413382510ee6 0x1d4200dc4f5001e 0x30400d826704d2) (w 0x234200ac017002a 0x6b40bb401b9496 0x3d414e878f00d3 0x54007808280db)) (q (w 0x1d4412486568107 0x3545a881bd001e 0x40a06fc0830bda 0x23d42c980f9080e) (w 0x3c638e86fd0492 0x101c2f1850501ed 0x163c2c982ab0b52 0x19ec2738249174e))))))))) (q (q (q (q (q (q (q (q (w 0x1d4438e86fd0c02 0x26cc01480b501be 0x3c2014c0150106 0x139c2f681bd0a9a) (w 0x13400983f681e3 0x31c46b82ff029a 0xea43ae8323005a 0x92413380f10aaa)) (q (w 0x5427c800f0ea2 0x180431c867b0bda 0x442026c7970d5e 0x104c133875d0016) (w 0x3c3a882490b26 0x1bf4300863909ce 0x1d9c06f804d0e3a 0x20c06a85730052))) (q (q (w 0x155407887508053 0xa41db80df0bda 0x164c1248750809b 0x504203871d0dfa) (w 0x37c27385ed009a 0x99c3a882690052 0x1362eb81048053 0xb449281a518d5)) (q (w 0x94429f81cd0cb6 0x18c401a402d8492 0xd2c15682b10016 0x19ec31c86fd005a) (w 0x1c74453803b0d16 0xc8c54a876b0c02 0x14fc13287510492 0x94401481ed09f2)))) (q (q (q (w 0x1d42005c01504ce 0xa6007875d063a 0x234406e81bd0081 0x179c27880bb01fa) (w 0x54005800702b6 0xa4300867b0512 0x1da4068807a805b 0xc8c3008639005a)) (q (w 0x3c54e804304ca 0x2c00384f10bce 0xa60148751002a 0x11a41b68397007d) (w 0x20543ab833f0b6a 0xa430c852703fa 0x54041800b09e2 0xcac0f7400b8512))) (q (q (w 0xab41208924802b 0x180433d87770386 0x5c2e182510eea 0x99c132800b0ea2) (w 0xb60e087ba8053 0xa201ac5e90149 0x23e42834029902e 0x1dd42018750807f)) (q (w 0x2e132800b0052 0x13c4011829f128d 0x17b407f40298bce 0x1da43e2859e8083) (w 0x9340f981b5119a 0x2a7416e8075034e 0x13d4128877306ee 0x6a43018ab88087))))) (q (q (q (q (w 0x5dc41d8a2d0ef2 0xf4406580a70596 0x14740ad80430012 0x1af438f87a505ba) (w 0x89407284f50f2e 0x2a740058745002e 0x237a021c267001e 0x145405a894512be)) (q (w 0x13f415382a107a2 0x1dd43d384e902f2 0xddc54e82dd0086 0x3c3b9871f0f4a) (w 0x99c3a2801704a2 0x1d412640438016 0x33c0ca82a680f7 0x97c03d80088107))) (q (q (w 0x2a7416e80830296 0xa8412a839880f7 0x2bbc4628398814b 0xc8c46d85a9014a) (w 0x1dd454e82dd0ea2 0x1c7c3d2807b09e6 0x1d143b9825106ee 0x10c00782670016)) (q (w 0x40a021c01704ca 0x101c1de85ed022e 0x2d4415886d0ed2 0x2c3a281d50012) (w 0x1e5c35e83770a3a 0x1ee128800f0ee6 0xac472849b03e1 0x2c3a2815b019e)))) (q (q (q (w 0x1dd40e384d2814b 0x1ee3b9875100f6 0xf4406581af05a9 0xb7428e80a500f6) (w 0x2c3a2800f153a 0x1ee021801704ce 0x128c2f381030ed1 0x2c1c453877501f2)) (q (w 0x8fc43684070646 0xb7415382a1016a 0x1e243f68377153a 0x2f2c0bc83a904a2) (w 0x10c03d82651782 0x1dcc38f87f90d5a 0x1d14128800f0ea2 0x10e00b800b04ce))) (q (q (w 0x240bb820112f9 0x2b1c3da81bf0196 0x65c3f9821d0106 0xb743bb8043000e) (w 0x99c3a2800f153a 0x1da203dc0170016 0x15c09f840f022e 0x24056823f0b26)) (q (w 0x301c15083d109ce 0x1c0ad8ac701c6 0xcb412882dd0a3a 0x2c3a2800f153a) (w 0x10c38e86fd183e 0x5c3bb871f0ff2 0x282052c26700f6 0xeec516820709b6)))))) (q (q (q (q (q (w 0x241f3805903b6 0x97c0bb816d0052 0x179c2788191026a 0x1c0ad89470046) (w 0xcb428e80a505ba 0x3c3bb8043153a 0x5c00582670e8a 0x26a4296815c8047)) (q (w 0xd64050891701ce 0x2c1c07c831b0646 0x2c3437686390606 0x139c2ce85970b36) (w 0x1dd40e38a9d0a3a 0x2b1c11f800f0ea2 0xa84065800900ae 0x1ec16e8007054e))) (q (q (w 0x8c3ba855d065a 0x1ddc021851d014a 0x5c0058745153a 0x24f2014c267001e) (w 0x125426485e30b52 0x45c0cf81010a5a 0xea42f484290012 0x1f742a484e70ed2)) (q (w 0x19a4432880117da 0x1574014817902d6 0xcb40118775038e 0x29403d82dd0ea2) (w 0x2a743bb80430a3a 0x3c00b800b0e8a 0xa640b802384ce 0x74c4db83a1033d)))) (q (q (q (w 0x8c00b85ed12e6 0x10dc1c882628087 0x20ac3908835018a 0x10c3b4810d081e) (w 0x2acc1d489b1023e 0x5843b98bc106ee 0x170c54e851d0ea2 0x1b2435e86af09ea)) (q (w 0x1cc00b825117b2 0xa6014800f04ce 0x287c05680610291 0x165448f81b1136e) (w 0x2a7428e82dd18b2 0x1d140ad8619001e 0xa4293800b04ce 0x87a007c0170046))) (q (q (w 0x3ac0a585e912da 0x30408f40298c32 0x2c3a2802900e6 0xa600b8023001e) (w 0x3c014880d18a1 0x8c00580170e8a 0x8b2007c2f30017 0x5da00bc00b09ea)) (q (w 0x12c229802386ae 0x5c3ae800b0366 0xd1c2f8805a8053 0x89a014c00b0052) (w 0x1954021c0b700ee 0x209439b40578016 0x1043ae80570232 0x2c00b80290342))))) (q (q (q (q (w 0x147408c804280af 0x684020865500ae 0x5e0058029002e 0x1e04340885b12b1) (w 0xa63b587070e8e 0x1063b9872512cd 0x10e00585f111cd 0xc640ee8585029d)) (q (w 0x15e00585f1147a 0x2a020c0410ee9 0x964005405984ae 0x1ee19c800a80c3) (w 0x2a050c5ef0015 0x78c00540a583b2 0x3160d9800a8177 0x2a065c6cb0015))) (q (q (w 0x46c00540cf823a 0x35608c800a81a3 0x2a06fc3090015 0xc4400540e3861a) (w 0x39e18a800a81cb 0x2a078c3130015 0xc3c00540f78632 0x40e2f8800a81fb)) (q (w 0x2a086c6430015 0x1ac005411184ba 0x45e0db800a80d7 0x2a08cc30b0015) (w 0x75c005411b84b6 0x47e19d800a823b 0x2a09ac83d0015 0x2264005413f8dd6)))) (q (q (q (w 0x49e093800a8283 0x2a0a4c71b0015 0x4ec005414d931e 0x57649f800a8277) (w 0x2a0b0c8190015 0x2aa4005416b8d7e 0x6160ef800a82db 0x2a0cac1e50015)) (q (w 0x2134005407f80fe 0x6965b7800a833f 0x2a0d3c8770015 0x21e400541a9965a) (w 0x6c6440800a835b 0x2a0d9ca5d0015 0x223c005415182a2 0x70e449800a836f))) (q (q (w 0x43a0e3c8b30015 0x1fc4005410f801e 0x5a60b4800a839b 0x2a02ac0550015) (w 0x223400541d383f2 0x75e1e5800a83ab 0x2a0ecc2110015 0x1bbc00541db842e)) (q (w 0x77e484800a83bb 0x2a0f1c6750015 0x5f400541e59222 0x7b610c800a82fb) (w 0x2a0f7c21b0015 0x35c00541f19232 0x7ce495800a81af 0x2a0fcc00f0c55))))))) (q (q (q (q (q (q (w 0x2dac00540db81b6 0x806498800a83fb 0x2a103c92f0015 0xc1400541b98372) (w 0x846229800a8413 0x2a10bc22d0015 0x129c00542198ada 0x876363800a8437)) (q (w 0x2a10fc2610015 0x28f400542258462 0x82e105800a844f 0x2a116c8130015) (w 0x3c0e74095812a 0x63e0c7800a839f 0x2a118c3d50015 0xf6c00540cd819a))) (q (q (w 0x1f603e800a8483 0x2a124c9870015 0x176400540bd817a 0x2de05b800a849b) (w 0x2a122c2450015 0xf6400540af815e 0x2e027800a84ab 0x14a027c00f0395)) (q (w 0x3c00a4053801e 0x6f400b8040801f 0x1d7458a8736802b 0x1f1c00a805701aa) (w 0x37c2494015802e 0x2402020c103048e 0x1f1c3b9875d00a6 0x1d9c30087450f6e)))) (q (q (q (w 0x5427981170082 0x6240044041802e 0x14e08184230132 0x14c2e0879f02cd) (w 0x201c43484230206 0x5dc1ce874e80a7 0xdb408f81390f92 0x364140819b1366)) (q (w 0x1f9c00081090006 0x108c08180e70926 0x32c2fc89c88003 0xd400080f9019e) (w 0x264123880700a6 0x5400b84f30e8a 0xf43b940018082 0x43b3849d0e8a))) (q (q (w 0x31c3724001802a 0x1dcc06a8377029e 0x40c08b87c70a3a 0x400b874504a2) (w 0x1d7415a8678806b 0x35407b80c7047e 0xd43e3877b0a3a 0x43a282510206)) (q (w 0xf603580f2806b 0x47c079404182c2 0x1f1c28e80d501ce 0x401a81610082) (w 0x5c2798103002a 0x3bc16380b08003 0x22400e80b50192 0xdbc02881550da6))))) (q (q (q (q (w 0xa6c48180130ece 0x1e343ae822b12f6 0x1e943bd87730eea 0xa24300871f0f6e) (w 0x2c6a009c77701f6 0x243b3845503c2 0x101c3cb86bd0ee6 0x10a409f81ef048e)) (q (w 0x13cc08180130222 0x7c2009c0170002 0x2eca00ac2db0316 0x8b40bb82d1038a) (w 0x4c00a806b0482 0x1ed412040358002 0x3dc0f780d10012 0x1ed40d240418206))) (q (q (w 0xd400a804100a3 0x49a009c0010026 0x3c430f831b025a 0x147406a87770206) (w 0x44201ac0fb0ef6 0x1ddc3bd80350536 0x94438f87a50eea 0x5c00080130ee6)) (q (w 0x4d4041822c802f 0x5c00a82dd03ba 0x3ec0098a9d0a3a 0x24ec3ae40018002) (w 0x24a009c7c71016 0x1cfa00bc6010f6e 0x1a4c3db834f1202 0x201ac601157a)))) (q (q (q (w 0x11ac0144001902e 0x85c38f87b10f8e 0x18a014c00109ea 0x4a020c1bd018a) (w 0x17ea009c0e70636 0xabc2e3847d174a 0x31c492817f11be 0xc6c11f801304a2)) (q (w 0x1c4402080e701ee 0x18043b5867b0e0e 0x1d143bb877b0ee6 0x4e0008029021a) (w 0xa6050885f0309 0x32029c7c71455 0x14c12880e9011e 0x1ddc3bd87730ed2))) (q (q (w 0x36000801301f2 0x55c07c8065016d 0x140c077401382a6 0x1d9c05a8a65051e) (w 0x1d74057801306a2 0x68434987b70f4a 0x139c27a86010e3e 0x1dcc3a2800d042e)) (q (w 0x18c00787168027 0x1a4c3db80ab116a 0x4c3e386010eba 0x3e00087690e8a) (w 0x21b420381c301e5 0x1ed41bb821709ea 0x9440638773001a 0xbb2006c745001e)))))) (q (q (q (q (q (w 0x1f4c367839107f6 0x2eec1bb86d111be 0x944063800d0eea 0x1ddc3b98769001e) (w 0x3640b80010e8a 0x2da007c619024d 0x13d40c2802910c2 0x4c2009c0a10002)) (q (w 0x6dc13d87d511da 0x245af809f0546 0x934652861f0c7e 0x4440eb8127035a) (w 0x405080c50026 0x44a009c00d01f6 0x22ba014c0ef125a 0x22d4027806f06f6))) (q (q (w 0x2eec04782510116 0x1da43ba877b0456 0x1c7c3db87b10ee6 0x14e00080130c02) (w 0x34c004888700a9 0x86c0d387a103ce 0x13cc029810d0222 0x4e00680010026)) (q (w 0x14e05080eb042d 0x6ec0bb82d103e1 0x13a02ac01500d6 0x13e1d684e9108a) (w 0xddc20783ad0d9d 0x9443ba87730ed2 0x1ec445a804e80df 0x22c38f88030d5e)))) (q (q (q (w 0x1da43ba8bbb0f2e 0x13d4029806f0ee6 0xd3a027c0130002 0x3e418d89210d1a) (w 0x76c0d6824d0e6e 0x14e088810d018a 0x9140eb80db0c75 0x79c203806b0012)) (q (w 0x86c09f817701a6 0x14c279877502c2 0x3ec00087690eba 0x3c3bb8111002a) (w 0x60068013009e 0x14740f081cd0179 0x13c0888001153a 0x3407d8013002a))) (q (q (w 0x3608f81768003 0x3141168425029d 0x32a40da400f8206 0x1d22009c22700fe) (w 0x13e3a58747025a 0x8e035821d0045 0x1d7c3ad86f50e65 0x1460df805080a7)) (q (w 0x1d1420780c710d9 0x1d7a037c7670ed2 0x28c116407f9696 0x20e00081db09ee) (w 0x76c18d809b0bd5 0x40c020408b8f8e 0x22e04580f10127 0x1ddc09689e712fd))))) (q (q (q (q (w 0x2a7428e877b014e 0x22c0ad81db0eea 0x1dac38880830f8e 0x22e30f81268107) (w 0x20e04180998f8e 0x137a04dc8091275 0x6cc2f5809b03c6 0x43418d8221009e)) (q (w 0x20c07b80fd0492 0x1d12027c00103b6 0x46402d40838832 0x5da04dc7c7009e) (w 0x28402d404b8096 0x202c149405b8f8e 0x180433d823f0e8a 0x13dc0008b4d02f2))) (q (q (w 0x6fc02d87c7009e 0x4340ff80e68147 0x18407980a30136 0x5d2027c0a3009e) (w 0x45c000822d0406 0x1d6a04dc0c509ee 0x13a051c75f0446 0x88c3b4404f902e)) (q (w 0x80c00b87668157 0x3e400080d1045a 0x104062804f09ee 0x2be3e3851c802f) (w 0x5c02080b181aa 0x205c04c8817009e 0x33c0688008802f 0x25c04f81128133)))) (q (q (q (w 0x66403b81b4812f 0x344067800900ef 0x2de00b804f0002 0x73439b8b1500a5) (w 0x17c3b382030f8e 0x13dc02780f90002 0x1e5c3648803016e 0x1cd2029c81700b6)) (q (w 0x73439b84cf0132 0x1e5c364825101f2 0x13c00087c700ee 0x12a027c053002e) (w 0x5c04583570422 0x2ba00bc817009e 0x33040f5404b839a 0x3140288224809f))) (q (q (w 0x5c027824909ee 0x221c45b40538002 0x804104800906d2 0x67c0bb80e10372) (w 0x6c40a480ff03ca 0x65c088820d00d6 0x2c4482405b822e 0xa1429e8369085a)) (q (w 0x81c07081b90a22 0x16c11480090402 0x8941558117041a 0x92402981110362) (w 0x5c0cb85d1009e 0x3fa00bc8170002 0x27d43a2404f8126 0x1c941f6893280a7)))))))) (q (q (q (q (q (w 0x200c029803710da 0x14543b586f30f2e 0xdc4da85e2806f 0x1ddc00784070ece) (w 0xa0c0cf8117029e 0x164027860301e2 0x13dc0fd8177045a 0x3140358001002e)) (q (w 0x40c04d400f8082 0x1dbc2ae8af2806f 0x31c436840f0eda 0xdbc3b586f30062) (w 0x144c01b87670a2a 0x140cc82030a1a 0xde06284f70002 0x5dc081807d0a39))) (q (q (w 0x406284f703f6 0x5c0ad802300d6 0xdc116800f0082 0x8e01a8766801f) (w 0x354068822d0406 0x186c07c80c509ee 0x400780e301fe 0x3b201ac041002e)) (q (w 0x22e401580ad09f6 0x56c28e8a9d039a 0x38c07f861b006a 0x13dc0fd8177001e) (w 0x5c00080c500d6 0xae3da8176801f 0x3c08182270731 0xde12a80f2806b)))) (q (q (q (w 0xaa013c0270061 0x401b84f70442 0x76c53681d88057 0xac00b80a1030e) (w 0x210441880388063 0xd4018802b006f 0xc611f80268057 0x1740a387030479)) (q (w 0x177c29680091366 0x400b86030bc2 0x2b1c0bc80268073 0x180433d80390ece) (w 0x16413b827904e6 0x403d80fd047e 0x89c0508249006a 0xda013c00f0056))) (q (q (w 0xac01382270142 0xa2013c00f006a 0x1940ca88a3012e 0x1ea440180b502aa) (w 0x1d92014c0f90f2e 0x1ea4014881b04a6 0x210410b80f91612 0xd72014c0a1030e)) (q (w 0x2640e6802901f2 0x3f2013c017004e 0x73428e40298062 0x1dc01380a1030e) (w 0xc60008017001e 0x1dc013804b0055 0x89a015c001001e 0xac00780a10062))))) (q (q (q (q (w 0x94403d80288063 0x1c563817900ae 0x19ec057800109ee 0x1dc013802b0c02) (w 0x12c0188001001e 0x40078077004e 0x3dc03a80ca801f 0x3c086803d0026)) (q (w 0x7c0248aea804f 0xf40738013004e 0x3c0868001002e 0x11c0c681b48027) (w 0xd1407280cb02ee 0x7343da810d0002 0x4c00b810d030e 0xf403b800f007a))) (q (q (w 0x1fc3b040138002 0x33438f87170f62 0x89c0de81d30636 0x40b9810d030e) (w 0x5c009816109ce 0xd3c3ae401f801e 0x36c18d8a330d1a 0x49c0ef80990282)) (q (w 0x101c030810d030e 0x18a013c1c301f2 0x1ec06a80e5037a 0x4c066801f00c2) (w 0xa60078001021a 0xa409084230045 0x3e404f80270006 0x70c0868187003e)))) (q (q (q (w 0x3c06680170026 0x1ec2c340038002 0x2f7c00180af153a 0x4340c3801300c2) (w 0xe40b8017001e 0x2007c0510551 0x3f2009c0030266 0x5400980d7001a)) (q (w 0x7c416880e100aa 0xc0008017032e 0x1a4405a800e801b 0x174407d800d10c6) (w 0x38403282dd0556 0x65c00b81f105a2 0x1e1a006c0030002 0x174407d8a9d00ca))) (w 0x3407c82dd0556 0x5c0f882d101c2 0x60008003032e 0xe3a288710e59))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,100065759060000),(3,1761313),(5,1080993118688469106),(8,105556270645262),(12,4169342507558486753286),(13,619041052558006192341351743602),(14,58830448975883),(18,8523382168583398432918),(22,11142315362309238022189),(25,6912663599),(31,33853797224871844670578728),(33,120409476645021),(34,8539508527287539113596986302324758),(38,75264524642104469737357427),(48,12148170866),(49,131957100593194),(51,9150643533478043730034),(52,101716906573991),(54,5030572429837740257951814373261448),(55,981902378725695558),(56,7261870236493319094595862009339926),(60,78624343506991),(64,534854782287988422920432197780),(65,11438098323972840677426),(71,544998783743385687),(72,9445854489602002460786),(74,619036517499564456872611364979),(78,9150643533480527052914),(80,2056427),(81,8634058116775671423040),(82,15772000427),(85,119854485823575),(89,127243907144467899847548983),(93,15771984011),(96,136905372819570),(106,14698127515),(110,75566719221539875948413082),(115,137451571331226),(117,16779256049),(119,118761685827734),(120,137451571396762),(125,1581239),(128,1126020867820175514),(129,2056411),(130,118761685926038),(132,1126020317460406426),(134,2056306),(135,3320540048901900681222),(136,12282388594),(138,1017933926604423282),(141,12282388627),(142,11611234443),(145,75565944363699989470396531),(146,3449175),(149,14020070494798304485403),(150,544998784414605372),(155,1040450275608019079),(157,2097387),(164,100616455241842),(165,17181794418),(166,129205234016395),(168,120410080772243),(172,9224358436237267411098),(174,1080993118353178778),(176,136904365744242),(177,72544220132991775053922418),(180,986405979695439987),(181,8080543192481690435699),(182,6936795525814429106322),(183,16779190465),(184,70730241085224981237751855),(186,619040749883775352533517680755),(190,128657558495279),(195,16779256001),(199,1058466873409642653),(206,4126059831970073725397927969633190445918314540),(209,544998782669348889),(210,100617327837352),(212,136902150955161),(213,4362461216),(215,126455045496879),(227,1157549363746201714),(231,1342132619454013450),(232,8560329705972183662639),(234,129207784521867),(238,986388935117963421),(241,12684951709),(244,20268277807),(246,9261310487121754505263),(248,136901547188390),(249,9224191785455781560435),(250,157233317101590),(251,9187564043226314096687),(252,4206091864026900660242),(254,100617461899414),(258,1053936331586117679),(261,9224425982533620301871),(263,940871004106088858559850184732),(264,106115020177522),(268,120409476710557),(270,136902151151776),(271,136354609651826),(273,63229099991127),(280,767598387902650708369221279777),(294,100616723734642),(295,1504261105521393678),(296,704545),(361,8486321959278500765718),(395,7084031659498214383642),(411,105558485549103),(417,10470228001),(434,222656742391880),(446,127004733890631),(465,1630361895557537869),(473,12766687287315840819219),(479,75566719221539875881320620),(546,100948663637102303664816142),(560,824258247879999602),(616,12953559197),(632,129208120270962),(635,15705333875),(654,12886179873),(658,36271648864101102147436584),(661,284757040001714394091854381062),(665,74962256289190369471160367),(675,58829979705429),(701,202317723697232),(705,47832447057934),(708,75567014369447801798410354),(714,1121528813870317752),(723,1126024165750882418),(738,3154378778),(741,1693419988130267192),(757,74962256307210263055564860),(768,432),(774,66528171884636),(784,98410049232918),(785,1666398390298755122),(790,222652312666118),(793,3449143),(805,238047421841422),(824,3547439),(828,30790016974870),(829,3547447),(844,63779258458189),(854,3481935),(855,3514703),(858,3187027),(861,190221619183627),(862,3514711),(865,292764214966353943),(868,3514715),(873,2147663886),(877,3449191),(894,3449203),(910,420),(911,424),(912,517970588104065111),(924,1080983767806246939),(949,413),(968,1745010702),(971,428),(987,3547423),(1001,56630687907854),(1020,3481903),(1025,3514655),(1029,136352328237113),(1037,3416411),(1045,12618090917005437362198),(1056,14631010397),(1066,32340684347767820887670790),(1070,8671014676764995158130),(1074,3416427),(1077,202317723689040),(1078,47834259308566),(1080,30239724142617),(1085,233649375363086),(1092,1040455772965273766),(1093,1121523313761656947),(1108,614089292400828640248531665010),(1109,66528171720760),(1125,75566202636138018593980530),(1165,111230362982079015729111148),(1178,63779392602162),(1180,3210111812980367835146),(1182,1711431637659377756),(1195,27506272508045244336586758),(1196,1693419988063158328),(1215,14020070494803673833564),(1218,127008761258150),(1230,517963990832963606),(1235,3154329622),(1236,121510733349021),(1238,111834161457776018038775858),(1240,1540294300318351379),(1248,4362567736),(1258,105556270645270),(1274,1288077325875019790),(1293,12953485480),(1308,222657211752454),(1358,12886147105),(1360,126456051392551),(1401,202317723697256),(1412,3408064),(1432,12953485484),(1451,12618554848791562485782),(1452,100615582834826),(1480,1657456619972722792),(1501,14630608971),(1503,183623408468015),(1505,1396163716999208998),(1516,3506368),(1576,1974452),(1601,1040455772226789511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x157449e85a91235 0x3617487751082 0x3e12182af0525 0x1b8c35a8a390829) (w 0x10cc1ca85230dc2 0xa4445585cb126a 0x1dac383817b051e 0x84c009c0c30b56)) (q (w 0x40198744802b 0xf3c1b240178ee6 0x183436b851f086a 0x1594275857b15e6) (w 0x16ac311819d0b1e 0x1bf4319876b0de6 0x40c080401f8e3a 0x9e43d871e8047))) (q (q (w 0x84a014c07108b5 0x160c3b3402b8d86 0x2840c3875c8063 0x1b4c338802a8067) (w 0xcc01ac0010c02 0x5ac05d80088067 0xde09b8105084a 0x22ac157828d003d)) (q (w 0x11ec3bd8777003f 0x55407c875d006e 0x180436987b7016a 0xc4000853f09f2) (w 0x1da2018c0170066 0xfd45df83fd0a56 0xdbc20387970d5e 0x1dea01bc0ef020a)))) (q (q (q (w 0x14fc01b847b003e 0x1b4c06180bf016a 0x1b4c06387670eee 0xcc00084f90062) (w 0x7e00081ab002e 0x132018c0a1030d 0x2d406387670922 0xd443886d30e52)) (q (w 0x192a019c0010062 0x180404480c70026 0x5bc3b185c513aa 0x15d405084f90002) (w 0xd400b801f0066 0x9a00fc00100e6 0xce0be816b037a 0x1bcc39681a90019))) (q (q (w 0x1cba006c76b0e22 0xcc00687390352 0x55407c802b0eba 0x1b4c05c87971006) (w 0x400f86010ce2 0x5b2006c00100e6 0x51405680a7040a 0x4bc39b81650286)) (q (w 0x17ac4bf831b0992 0x1d8c3af87610e52 0x188c3bd402b81f2 0x6f420382150522) (w 0x5f4012816b0212 0x1bf430086710206 0x1cb405a80010e3a 0x132c00c40258172))))) (q (q (q (q (w 0x1da44bf81c907e6 0x1dd43bd80631776 0x1dac38886af004a 0x3e436980c3017e) (w 0x43cb880302aa 0x6400a87828033 0x6ac3b587110056 0x2fc300867109f2)) (q (w 0x27d43b386d30172 0x43cb880302aa 0x7c00b800d00e6 0x543b1400d8002) (w 0x5605f86010ce2 0x85400782b910a9 0x1dec2d580130b96 0x8dc0e885150eea))) (q (q (w 0x19ec27c8035002a 0x7dc2ba876b0e0e 0x1804338800102aa 0x27d436980c3017e) (w 0x1cc27b87971006 0x7c0008017001a 0x1cc008400d8e8a 0x4607d800f8002)) (q (w 0x6440f8400d801a 0x26b44d8401385b6 0x604087824b0826 0x9c109803b02f2) (w 0x200c063807303ea 0x180433887970d7a 0x1274128871d0dfa 0x34018875d02be)))) (q (q (q (w 0x73c57940158002 0x18b428886650a2a 0x21b40bc818106de 0xecc01382130216) (w 0x1da403981f5081e 0x1b2435e8803018e 0x1bcc30086710f2e 0x1ddc00a82510ed6)) (q (w 0x14fc000800d0e8a 0x15340a88122802b 0xa644d48179130a 0x10c268823f012a) (w 0x1c0ad80d50432 0x7d200cc0a10e8a 0x7e39b877b0256 0x1d14063875d0032))) (q (q (w 0x19ec3cb8803002a 0x9443b587110c02 0x24e200cc001001a 0xecc085847d0d32) (w 0x2d5c012c5ab134e 0x1bc3bb877b0ed2 0x1af44018745018e 0x1c12887970d92)) (q (w 0x400680190063 0x8c44e04019802a 0x19ec1a387451016 0x1cdc06a82510c02) (w 0x640af80150142 0x943b44033801a 0x1c3bd806f0eee 0x1e5c36486bd1006)))))) (q (q (q (q (q (w 0x1d14063871d008a 0x5400c803304a2 0x286a00ac001001a 0x56c3ae821d1116) (w 0x68c0154019801a 0x1d14063876303ea 0x1dac38887971006 0x96000800d04a2)) (q (w 0x10c0ba811d02e1 0x7c0be810301aa 0x31c0038019004a 0x1c443cb88030e8a) (w 0x3412880150ed6 0x28c12840198002 0x56c10e8a1a803f 0x5400f888b004b))) (q (q (w 0x640188019001a 0x7ca00cc001001a 0x35401381bd02fa 0xd1c081851d00e6) (w 0x400680150032 0x94405587748033 0x5600a8019001a 0x6600a823b0eb9)) (q (w 0x11fc0bd803f041d 0x2cc4ac8bc308fa 0x13e4075877b1016 0x9443a2815f0aea) (w 0x19ec3838711068e 0x40c300876b0e3a 0x540068019093a 0x7b42ca40198002)))) (q (q (q (w 0x7e000852701d6 0x255c22283cf0949 0x1dea015c3791272 0x11ec00f802b08fa) (w 0x1b24083810b10da 0x1e44207899d0d5e 0x1cc00c87690f2e 0x1d140638001002a)) (q (w 0x5600b800d04a2 0x1dd200bc0d50a39 0x1dec09680198276 0x39c009831b0c3e) (w 0x1cc01381bd03ba 0x40c07d851d0eee 0x5407d800d002e 0xb740f840138002))) (q (q (w 0x187c1118018802f 0x1cc1098179002e 0x19c407d8a9d0ed2 0x5400982510c02) (w 0x1292009c001001a 0xde4015852b086e 0x1abc4ce886d071e 0x6620787970d92)) (q (w 0x694052811d02e9 0x78c0ee80f10236 0x40c28e80d50472 0x5da00fc0fb000e) (w 0x6405a823303fa 0x1aec27c8a9d0472 0x1da440183b3081e 0x9443cb86bd0d92))))) (q (q (q (q (w 0x4c03980fb003e 0x4e00a800d0002 0xb7400b81af01e9 0x1c843bd80b508f6) (w 0x2a743b4808f1056 0x1af407d815b0ee6 0x21200bc2510f2e 0x5440178079027a)) (q (w 0x48c0b48159000a 0x1f4c1fc83a90046 0x147454e80d5066e 0x9441bb800702b6) (w 0x1dcc000810300e6 0x5407d800d0026 0x400a8013002e 0x8d40124005801a))) (q (q (w 0x4e1bb8028801b 0x2a74001c0030001 0x24e427683a2802b 0x4400a40178dae) (w 0x320c0bb4011953a 0xedc052800906da 0x5740b081c7022a 0x52c278800b01ba)) (q (w 0x217200ac005021a 0xefc0bb83670a5e 0x13c40b0810d014a 0x434278800b0036) (w 0x43400980008017 0x3ec0014013800a 0x64c44440038022 0x58c0bb8115076e)))) (q (q (q (w 0x4410c80d500c2 0x22a200cc00509e2 0x2400c83bf06d6 0x1408684f1043e) (w 0x13440a68003000e 0x94400085330022 0x34117823b01f6 0x3600880030686)) (q (w 0x3410580611661 0x1344002810d0002 0x440018343045e 0x3626c818e8007) (w 0x52008c3bd03a9 0x84036401581aa 0xdb40048985005e 0x340088115043e))) (q (q (w 0x14740ad800301aa 0x3c003809d09e2 0x1b6c0144009800a 0x14005400d824a) (w 0x3c28e8007002a 0x202005c0050182 0x16242d388cb0152 0x13c4001810d00ce)) (q (w 0x202c0048621000a 0x1c0ad800b013a 0x1d1412880c7000a 0x18cc0064009801e) (w 0x1cc1bb82130cd6 0x41288005021a 0x2a843a28251018e 0x400780090ee6))))))) (q (q (q (q (w 0x2e5ac80028013 0x524151846100d1 0x93405d80a50016 0x2400180050222) (w 0x3142004c00f0a3a 0x1430c85270122 0x4c3b940038006 0xab404686788017)) (q (w 0x6040bd8525021e 0x9c10981c10392 0x1fe4063807303ea 0x9445ec88030e3e) (w 0x1ddc5c8886b0726 0x170c09484f90006 0x14743ae876b0de6 0x3c3a280090eea))) (q (q (w 0x31c005849d0002 0x1c7436d81250c66 0x2e00782510e8a 0xfec5df81c91271) (w 0x2eec03185470766 0x494584881b0eea 0x200c38f86ad0e3a 0x1ddc3b4825117b2)) (q (w 0x1bcc001877710d6 0x2400087750ed6 0x7e2001c00f0016 0x9b415888cb010e) (w 0xb4c0168bc3047e 0xc27987731542 0x1c7c31987f90016 0x434063875d0e3a)))) (q (q (q (w 0x240008775000e 0x1400782510e8a 0x741be8bbe8007 0x7d4046810f0762) (w 0x604550871f0d5a 0xad40418bc302f2 0x4a43ba849d0eba 0x31c001877b0a3a)) (q (w 0x2f64401871d0c66 0x9443a280090002 0x28e400b4007801e 0xecc1278bbf0216) (w 0x1cc5dd83170a8e 0x206c3ba8251000a 0x1c740928b0910ca 0x2f64401871f0d5a))) (q (q (w 0x3c3b480090002 0xad45e181810306 0x1c7431980070eba 0x1dec12887450002) (w 0x2001c00f0006 0x93403981bd004e 0x4007851d0006 0x1e1178003800a)) (w 0x842004cb310005 0x1804004867103d2 0xc0008005000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h72 h79 h88 h95 h97 h103 h112 h119 h123 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2569224 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u88 (R u82 Z1114 82) 88),(R u72 Z2053 72),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u88 (R u72 Z396 72) 88),(R u82 Z1331 82),Z2233,Z3591⟩,⟨(R u15 Z622 15),(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨Z934,Z1781,(R u88 Z2900 88),Z4160⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1212 88),Z2096,Z3317⟩,⟨(R u65 Z452 65),(R (R Z1389 u95 95) u123 123),Z2283,Z3665⟩,⟨(R Z666 u79 79),Z1503,Z2665,Z3885⟩,⟨(R Z966 u81 81),(R u98 Z1837 98),(R Z2960 u123 123),(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),Z1236,(R u98 Z2154 98),Z3417⟩,⟨(R u15 Z525 15),Z1410,Z2325,Z3732⟩,⟨Z719,(R Z1548 u126 126),Z2710,Z4039⟩,⟨Z1027,(R (R Z1900 u97 97) u103 103),(R (R Z3017 u114 114) u126 126),Z1027⟩⟩,⟨⟨(R u72 Z288 72),Z1280,Z2200,Z3505⟩,⟨Z571,Z1433,(R (R Z2381 u112 112) u126 126),Z3793⟩,⟨(R u15 Z783 15),(R Z1655 u95 95),(R u62 Z2762 62),Z4075⟩,⟨Z1065,(R u98 Z1944 98),(R Z3120 u123 123),Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1121 82),Z2065,(R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127)⟩,⟨(R u1 Z417 1),Z1341,Z2252,Z3613⟩,⟨(R u15 Z632 15),Z1490,Z2636,Z3860⟩,⟨(R Z941 u17 17),(R (R Z1795 u97 97) u103 103),Z2922,(R Z941 u17 17)⟩⟩,⟨⟨(R (R Z164 u2 2) u8 8),(R u88 (R u72 Z1216 72) 88),Z2109,Z3323⟩,⟨Z488,(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3682⟩,⟨Z671,(R u62 Z1510 62),Z2679,Z3925⟩,⟨(R u18 Z985 18),Z1852,Z2965,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1248,(R u98 Z2163 98),Z3460⟩,⟨Z536,Z1414,Z2329,Z3739⟩,⟨Z723,Z1618,(R (R Z2724 u55 55) u61 61),Z4046⟩,⟨Z1039,(R u34 Z1906 34),(R Z3092 u59 59),Z1039⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z1287 u81 81),Z2207,Z3538⟩,⟨Z600,Z1439,Z2499,Z3803⟩,⟨(R u72 Z817 72),(R u98 Z1736 98),Z2782,(R (R Z4124 u48 48) u112 112)⟩,⟨(R Z1072 u81 81),Z1955,(R u127 Z3162 127),(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1153 u24 24) u31 31) u55 55),Z2077,(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u1 Z426 1),Z1355,Z2259,Z3618⟩,⟨Z650,(R Z1495 u95 95),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨Z952,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z952⟩⟩,⟨⟨(R u72 Z186 72),(R u88 Z1223 88),(R Z2115 u97 97),Z3328⟩,⟨(R Z509 u66 66),Z1399,Z2308,Z3691⟩,⟨Z701,(R u62 Z1519 62),Z2690,Z3945⟩,⟨(R u82 Z1000 82),(R u39 Z1868 39),(R u62 Z2978 62),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1262,Z2174,Z3467⟩,⟨Z547,Z1424,(R u62 Z2348 62),Z3763⟩,⟨(R u15 Z735 15),(R (R Z1631 u24 24) u31 31),(R Z2748 u119 119),(R (R Z4056 u48 48) u112 112)⟩,⟨Z1051,(R u34 Z1917 34),Z3109,Z1051⟩⟩,⟨⟨(R u39 Z319 39),(R u18 Z1303 18),(R Z2217 u123 123),Z3543⟩,⟨Z614,Z1444,Z2525,Z3823⟩,⟨(R u82 Z906 82),(R u39 Z1751 39),(R (R Z2804 u114 114) u126 126),Z4131⟩,⟨(R u18 Z1083 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3166 127),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1167,(R Z2089 u33 33),(R u127 Z3295 127)⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),(R Z2271 u112 112),Z3635⟩,⟨Z654,(R Z1499 u95 95),Z2653,Z3881⟩,⟨Z962,(R u98 Z1827 98),Z2948,Z962⟩⟩,⟨⟨(R u1 Z207 1),(R u88 (R u72 Z1227 72) 88),(R u34 Z2134 34),Z3339⟩,⟨(R u15 Z518 15),Z1403,Z2320,Z3706⟩,⟨Z713,Z1532,(R Z2696 u114 114),Z3957⟩,⟨(R u82 Z1011 82),Z1887,Z3001,(R u82 Z1011 82)⟩⟩,⟨⟨(R u72 Z276 72),Z1268,(R (R Z2195 u47 47) u59 59),Z3493⟩,⟨(R Z559 u79 79),Z1428,Z2364,Z3774⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1648,(R Z2752 u119 119),Z4063⟩,⟨Z1058,(R u98 Z1937 98),Z3114,Z1058⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u82 Z1323 82),(R Z2222 u123 123),Z3575⟩,⟨Z618,Z1455,Z2594,Z3832⟩,⟨Z917,(R u39 Z1764 39),(R (R Z2881 u24 24) u55 55),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u82 Z1107 82),Z2011,(R u62 (R Z3198 u61 61) 62),(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u88 (R u82 Z1115 82) 88),(R u72 Z2056 72),(R u127 Z3248 127)⟩,⟨(R u88 (R u72 Z398 72) 88),(R u82 Z1332 82),Z2239,Z3594⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z935,Z1782,(R Z2906 u119 119),Z4163⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1213 88),Z2102,Z3318⟩,⟨Z455,(R (R Z1390 u95 95) u123 123),Z2294,Z3668⟩,⟨(R Z667 u79 79),(R u62 Z1504 62),(R Z2670 u50 50),Z3886⟩,⟨(R Z967 u81 81),(R u98 Z1839 98),(R Z2961 u123 123),(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1239,(R u98 Z2157 98),Z3424⟩,⟨(R u15 Z529 15),Z1411,Z2326,Z3733⟩,⟨Z720,(R Z1551 u126 126),Z2719,Z4040⟩,⟨Z1032,(R (R Z1901 u97 97) u103 103),Z3071,Z1032⟩⟩,⟨⟨Z293,(R Z1282 u81 81),Z2201,Z3517⟩,⟨Z587,Z1436,(R u127 Z2420 127),Z3799⟩,⟨(R (R Z803 u8 8) u48 48),(R u34 Z1719 34),(R u62 Z2767 62),Z4077⟩,⟨Z1069,(R u98 Z1948 98),(R Z3121 u123 123),Z1069⟩⟩⟩,⟨⟨⟨Z88,Z1129,Z2067,Z3264⟩,⟨(R u1 Z421 1),Z1343,Z2253,Z3614⟩,⟨(R u15 Z633 15),Z1491,(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z948,Z1799,Z2932,Z948⟩⟩,⟨⟨(R u72 Z172 72),(R u88 Z1217 88),(R Z2111 u97 97),Z3324⟩,⟨Z489,Z1394,(R (R Z2302 u47 47) u61 61),Z3683⟩,⟨Z674,(R u62 Z1513 62),Z2680,Z3929⟩,⟨(R u88 (R u82 Z997 82) 88),(R u39 Z1854 39),(R u62 Z2966 62),(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1251,Z2166,Z3462⟩,⟨Z541,Z1415,(R u62 Z2335 62),Z3741⟩,⟨(R u15 Z725 15),(R (R Z1628 u24 24) u31 31),(R (R Z2726 u55 55) u61 61),Z4048⟩,⟨(R Z1044 u17 17),(R u34 Z1910 34),(R Z3093 u59 59),(R Z1044 u17 17)⟩⟩,⟨⟨(R u39 Z316 39),Z1288,Z2209,Z3539⟩,⟨Z606,Z1440,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨(R u72 Z820 72),(R u98 Z1739 98),Z2783,Z4127⟩,⟨(R Z1074 u81 81),(R u39 Z1962 39),(R u127 Z3163 127),(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1154 u24 24) u31 31) u55 55),Z2080,(R u63 Z3269 63)⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),Z2265,Z3619⟩,⟨Z651,(R Z1496 u95 95),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨Z953,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z953⟩⟩,⟨⟨(R Z191 u66 66),(R u88 (R u72 Z1224 72) 88),(R u34 Z2119 34),Z3333⟩,⟨(R Z510 u66 66),Z1400,Z2313,Z3696⟩,⟨Z703,Z1527,Z2691,Z3946⟩,⟨(R u88 (R u82 Z1007 82) 88),Z1872,(R Z2989 u50 50),(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨Z244,Z1264,Z2185,Z3472⟩,⟨Z548,Z1425,(R u62 Z2349 62),Z3765⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u88 Z1643 88),(R Z2749 u119 119),Z4059⟩,⟨Z1052,(R u34 Z1922 34),Z3111,Z1052⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u82 Z1316 82),(R Z2219 u123 123),Z3559⟩,⟨Z615,Z1447,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨(R u82 Z907 82),(R u39 Z1752 39),(R (R Z2805 u114 114) u126 126),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u18 Z1094 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u62 Z3194 62),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1181 u95 95) u119 119),Z2091,(R u127 Z3297 127)⟩,⟨(R u65 Z447 65),Z1369,(R Z2275 u112 112),Z3639⟩,⟨Z663,Z1500,Z2655,Z3882⟩,⟨Z963,(R u98 Z1828 98),Z2956,Z963⟩⟩,⟨⟨(R u1 Z211 1),(R u88 (R u72 Z1228 72) 88),(R u98 Z2145 98),Z3341⟩,⟨(R u15 Z519 15),Z1404,Z2321,Z3719⟩,⟨Z716,Z1534,(R Z2697 u114 114),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u82 Z1012 82),Z1888,Z3007,(R u82 Z1012 82)⟩⟩,⟨⟨Z281,Z1273,(R (R Z2196 u47 47) u59 59),Z3495⟩,⟨(R Z560 u79 79),Z1429,(R (R Z2376 u112 112) u126 126),Z3787⟩,⟨Z777,(R u88 Z1649 88),Z2753,Z4069⟩,⟨Z1059,(R u98 Z1938 98),Z3115,Z1059⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R u82 Z1325 82),Z2223,Z3579⟩,⟨(R u15 Z619 15),Z1464,Z2598,Z3835⟩,⟨Z922,(R u39 Z1765 39),(R (R Z2883 u24 24) u55 55),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u82 Z1108 82),(R u39 Z2014 39),(R u62 (R Z3199 u61 61) 62),(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R (R Z2058 u103 103) u112 112),(R u127 Z3251 127)⟩,⟨(R u72 Z401 72),(R u82 Z1334 82),Z2243,Z3595⟩,⟨(R u15 Z630 15),Z1478,Z2623,Z3854⟩,⟨Z937,Z1792,Z2912,Z937⟩⟩,⟨⟨(R u65 Z130 65),(R u88 (R u72 Z1214 72) 88),Z2103,Z3319⟩,⟨(R Z484 u2 2),(R Z1391 u123 123),(R (R Z2297 u47 47) u61 61),Z3670⟩,⟨(R Z668 u79 79),(R u62 Z1507 62),(R Z2671 u50 50),Z3918⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),(R Z2962 u123 123),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1242,(R u98 Z2160 98),Z3437⟩,⟨(R u15 Z530 15),Z1412,Z2327,Z3735⟩,⟨Z721,(R Z1552 u126 126),(R (R Z2721 u55 55) u61 61),(R (R Z4041 u48 48) u112 112)⟩,⟨Z1037,(R (R Z1904 u97 97) u103 103),Z3086,Z1037⟩⟩,⟨⟨Z300,(R Z1285 u81 81),Z2203,Z3524⟩,⟨Z593,Z1437,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3800⟩,⟨(R u72 Z814 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 Z2768 62),Z4114⟩,⟨(R Z1070 u81 81),(R u98 Z1949 98),(R Z3122 u123 123),(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1141,Z2070,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u1 Z423 1),Z1344,Z2257,Z3615⟩,⟨(R u15 Z634 15),Z1493,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z950,(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z950⟩⟩,⟨⟨(R u72 Z184 72),(R u88 (R u72 Z1218 72) 88),(R Z2112 u97 97),Z3325⟩,⟨Z497,Z1395,Z2304,Z3684⟩,⟨Z675,(R u62 Z1515 62),Z2681,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u82 Z998 82),(R u39 Z1866 39),(R u62 Z2971 62),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1254,Z2170,Z3464⟩,⟨Z542,Z1421,(R u62 Z2337 62),Z3745⟩,⟨(R u15 Z726 15),(R Z1629 u31 31),Z2745,Z4050⟩,⟨(R Z1046 u17 17),(R u34 Z1912 34),(R Z3094 u59 59),(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1290 18),Z2211,Z3540⟩,⟨Z612,Z1441,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3809⟩,⟨(R (R Z826 u79 79) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2789,Z4128⟩,⟨Z1076,(R u39 Z1965 39),(R u127 Z3164 127),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),(R Z2086 u33 33),(R u63 Z3271 63)⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),Z2269,Z3620⟩,⟨Z652,(R Z1497 u95 95),Z2647,Z3875⟩,⟨Z960,(R u34 Z1813 34),Z2946,Z960⟩⟩,⟨⟨Z194,(R u88 (R u72 Z1225 72) 88),(R u34 Z2122 34),Z3335⟩,⟨Z512,Z1401,Z2315,Z3697⟩,⟨Z704,Z1528,Z2692,Z3951⟩,⟨(R u88 (R u82 Z1008 82) 88),(R Z1877 u33 33),Z2994,(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨(R (R Z269 u2 2) u8 8),Z1265,(R (R Z2191 u47 47) u59 59),Z3488⟩,⟨Z554,Z1426,(R Z2351 u48 48),Z3769⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1645,(R Z2750 u119 119),Z4060⟩,⟨Z1053,(R u98 Z1932 98),Z3112,Z1053⟩⟩,⟨⟨(R u72 Z329 72),(R u82 Z1319 82),(R Z2220 u123 123),Z3560⟩,⟨Z616,Z1452,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨(R u82 Z910 82),Z1754,Z2859,(R (R Z4136 u48 48) u112 112)⟩,⟨(R Z1100 u24 24),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u62 Z3196 62),(R Z1100 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u88 Z1210 88),Z2093,(R u127 Z3299 127)⟩,⟨(R u65 Z449 65),Z1370,Z2276,Z3641⟩,⟨Z664,Z1501,Z2656,Z3883⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),Z2958,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R u88 Z1230 88),(R u98 Z2148 98),Z3352⟩,⟨Z522,Z1406,Z2323,Z3722⟩,⟨Z717,Z1538,(R Z2699 u114 114),Z4034⟩,⟨Z1023,Z1898,(R (R Z3012 u114 114) u126 126),Z1023⟩⟩,⟨⟨Z282,Z1274,Z2197,Z3496⟩,⟨(R Z564 u79 79),Z1430,(R (R Z2378 u112 112) u126 126),Z3789⟩,⟨(R u15 Z778 15),(R u88 Z1650 88),(R u62 Z2755 62),(R (R Z4070 u48 48) u112 112)⟩,⟨Z1063,(R u98 Z1942 98),(R Z3118 u123 123),Z1063⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R u82 Z1328 82),Z2226,Z3582⟩,⟨(R u15 Z620 15),(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z924,(R Z1770 u33 33),(R (R Z2884 u24 24) u55 55),Z4153⟩,⟨(R u82 Z1109 82),(R u39 Z2017 39),(R u62 (R Z3200 u61 61) 62),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),Z2064,(R u127 Z3255 127)⟩,⟨Z406,Z1337,(R Z2249 u48 48),Z3596⟩,⟨(R u15 Z631 15),Z1480,Z2630,Z3858⟩,⟨(R Z940 u17 17),(R (R Z1794 u97 97) u103 103),Z2921,(R Z940 u17 17)⟩⟩,⟨⟨Z139,(R u88 Z1215 88),Z2106,Z3321⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3680⟩,⟨(R Z670 u79 79),(R u62 Z1509 62),Z2678,Z3923⟩,⟨(R u18 Z974 18),Z1850,(R Z2964 u123 123),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1247,(R u98 Z2161 98),Z3445⟩,⟨(R u15 Z531 15),Z1413,Z2328,Z3738⟩,⟨Z722,Z1606,(R (R Z2722 u55 55) u61 61),Z4045⟩,⟨Z1038,Z1905,Z3087,Z1038⟩⟩,⟨⟨(R u15 Z314 15),(R Z1286 u81 81),Z2205,Z3528⟩,⟨Z595,Z1438,Z2488,Z3801⟩,⟨Z815,(R u98 Z1735 98),(R Z2776 u50 50),(R (R Z4115 u48 48) u112 112)⟩,⟨(R Z1071 u81 81),(R u98 Z1950 98),(R u127 Z3161 127),(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1151 u24 24) u31 31) u55 55),Z2076,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u1 Z424 1),Z1349,Z2258,Z3617⟩,⟨Z643,(R Z1494 u95 95),(R Z2644 u123 123),Z3868⟩,⟨Z951,(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z951⟩⟩,⟨⟨(R u72 Z185 72),(R u88 (R u72 Z1222 72) 88),(R Z2114 u97 97),Z3327⟩,⟨Z498,Z1398,Z2307,Z3686⟩,⟨Z681,(R u62 Z1516 62),Z2682,Z3936⟩,⟨(R u82 Z999 82),(R u39 Z1867 39),(R u62 Z2977 62),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1260 u17 17),Z2172,Z3465⟩,⟨Z546,Z1423,(R u62 Z2339 62),Z3756⟩,⟨(R u15 Z729 15),(R (R Z1630 u24 24) u31 31),(R Z2747 u119 119),Z4055⟩,⟨(R Z1048 u17 17),(R u34 Z1916 34),(R Z3096 u59 59),(R Z1048 u17 17)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1299 18),Z2214,Z3542⟩,⟨Z613,Z1442,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3813⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,(R (R Z2801 u114 114) u126 126),Z4129⟩,⟨(R u18 Z1081 18),(R u39 Z1971 39),(R u127 Z3165 127),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u88 Z1156 88),(R Z2088 u33 33),(R u63 Z3273 63)⟩,⟨(R u65 Z443 65),(R (R Z1366 u31 31) u59 59),(R Z2270 u112 112),Z3632⟩,⟨Z653,Z1498,Z2652,Z3880⟩,⟨Z961,(R u98 Z1826 98),Z2947,Z961⟩⟩,⟨⟨(R u1 Z205 1),(R u88 Z1226 88),(R u34 Z2128 34),Z3337⟩,⟨(R u15 Z517 15),Z1402,Z2317,Z3704⟩,⟨Z707,Z1529,Z2693,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z1886,Z2995,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u72 Z275 72),Z1267,(R (R Z2193 u47 47) u59 59),Z3489⟩,⟨Z558,Z1427,Z2362,Z3773⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u88 Z1647 88),Z2751,Z4061⟩,⟨Z1057,(R u98 Z1936 98),Z3113,Z1057⟩⟩,⟨⟨(R u72 Z332 72),(R u82 Z1322 82),(R Z2221 u123 123),Z3572⟩,⟨Z617,Z1453,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1763 39),(R Z2880 u55 55),(R (R Z4137 u48 48) u112 112)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u62 Z3197 62),(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u88 (R u72 Z1211 72) 88),Z2094,(R (R Z3316 u112 112) u126 126)⟩,⟨(R u65 Z450 65),Z1381,Z2281,Z3651⟩,⟨(R Z665 u79 79),Z1502,Z2664,Z3884⟩,⟨(R Z965 u81 81),(R u98 Z1836 98),(R Z2959 u123 123),(R Z965 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),Z1235,(R u98 Z2151 98),Z3378⟩,⟨(R u15 Z524 15),Z1407,Z2324,Z3725⟩,⟨Z718,Z1540,Z2700,Z4035⟩,⟨Z1025,(R (R Z1899 u97 97) u103 103),(R (R Z3016 u114 114) u126 126),Z1025⟩⟩,⟨⟨(R u72 Z287 72),Z1277,Z2198,Z3500⟩,⟨Z565,Z1432,(R (R Z2379 u112 112) u126 126),Z3792⟩,⟨(R u15 Z780 15),Z1651,(R u62 Z2761 62),Z4074⟩,⟨Z1064,(R u98 Z1943 98),(R Z3119 u123 123),Z1064⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R u82 Z1329 82),Z2231,Z3589⟩,⟨(R u15 Z621 15),(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨Z926,Z1780,(R u88 Z2898 88),Z4158⟩,⟨(R u88 (R u82 Z1113 82) 88),(R (R Z2037 u8 8) u48 48),(R u62 (R Z3201 u61 61) 62),(R u88 (R u82 Z1113 82) 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
