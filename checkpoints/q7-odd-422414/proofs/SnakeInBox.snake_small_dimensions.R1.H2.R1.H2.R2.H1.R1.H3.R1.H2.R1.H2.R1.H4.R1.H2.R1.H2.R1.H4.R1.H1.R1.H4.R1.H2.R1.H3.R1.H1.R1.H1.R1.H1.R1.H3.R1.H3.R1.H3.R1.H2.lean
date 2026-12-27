import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10469531676) (lf 155655) (lf 155655)) (lf 15906218125) (lf 114912858284177) (lf 1666395641519685682)) (node (node (lf 13892722831) (lf 138550679928886) (lf 13892722831) (lf 13892722831)) (lf 66524279136309) (lf 66526426882073) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 16912449637) (lf 50031738724379) (lf 50031738724379)) (lf 139100905906333) (lf 121510733389981) (lf 3244363)) (node (lf 1368103) (lf 14564335817) (lf 15504007335) (lf 3309941))) (node (node (node (lf 11208302727) (lf 12482723875) (lf 11208302727) (lf 11208302727)) (lf 32439284424723) (lf 120410953392339) (lf 68727597867093)) (node (node (lf 3422773267) (lf 827459) (lf 3422773267) (lf 3422773267)) (lf 136901614280857) (lf 136904298930389) (lf 3375385)) (node (lf 14698373275) (lf 1441185969645944864) (lf 6510338135) (lf 3359067)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 59930564976683) (lf 3539325))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 3825639475) (lf 6241853525) (lf 9298276040562678857908)) (node (node (lf 954848893111279762) (lf 119861129461846) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916399648939) (lf 12765570287405265141786) (lf 3309867)) (node (lf 1269903) (lf 125358554317000) (lf 15101296856) (lf 3228003)) (node (lf 32438613270539) (lf 14027432139) (lf 7315742765) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 15704899690) (lf 86321394720907) (lf 86321394720907)) (lf 1499191) (lf 1540282755513507922) (lf 136904768684216)) (node (node (lf 1761463) (lf 138553095848026) (lf 1761463) (lf 1761463)) (lf 68723570860077) (lf 68725718605909) (lf 3473729)) (node (lf 811043) (lf 127008023109831) (lf 958565) (lf 3244397)) (node (lf 1417261) (lf 14027448523) (lf 1695919) (lf 113259898847256)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 941365585509941392) (lf 134156727894226)) (node (node (lf 13892706439) (lf 119859250413626) (lf 13892706439) (lf 13892706439)) (lf 66524279136297) (lf 53332287234073) (lf 3187075)) (node (node (lf 10537361547) (lf 136354877866086) (lf 10537361547) (lf 10537361547)) (lf 1135011022429847708) (lf 139103322218701) (lf 3440975)) (node (lf 100617059377319) (lf 14564270217) (lf 7047274569) (lf 3408249))) (node (node (node (lf 1630343) (lf 14362001443) (lf 1630343) (lf 1630343)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 112434676557187076642734132)) (node (node (lf 1220755) (lf 16241279043) (lf 1220755) (lf 1220755)) (lf 1116994424628740248) (lf 123709622395033) (lf 3293473)) (node (lf 1286173) (lf 614467) (lf 6376054863) (lf 3490139)) (node (lf 7046897705) (lf 129207314800843) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 2885902347) (lf 16912449571) (lf 2885902347) (lf 2885902347)) (lf 4094107701) (lf 14832804051) (lf 66527500640313)) (node (node (lf 12282175635) (lf 126458199326806) (lf 12282175635) (lf 12282175635)) (lf 103366643826858) (lf 120410684874907) (lf 3408183)) (node (lf 53328528777241) (lf 56630687899719) (lf 63229100089443) (lf 3408231)) (node (lf 10994736873683535806474) (lf 14832771277) (lf 8389500973) (lf 15369109520))) (node (node (node (lf 918828891648401546) (lf 102266795671606) (lf 918828891648401546) (lf 918828891648401546)) (lf 11437260579666835947558) (lf 14564384979) (lf 68727329235005)) (node (node (lf 10330428900450345582600) (lf 128657893703776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4094009373) (lf 68725987057741) (lf 3178821)) (node (lf 1859747) (lf 1646665) (lf 2007269) (lf 3408241)) (node (lf 7315234859) (lf 1712209) (lf 7315529777) (lf 10201374744)))) (node (node (node (node (lf 1335443) (lf 128653330300956) (lf 1335443) (lf 1335443)) (lf 97318524526737) (lf 63228026200147) (lf 1099011914909499570)) (node (node (lf 114908697059469) (lf 126456320278586) (lf 114908697059469) (lf 114908697059469)) (lf 66524279119897) (lf 136903762043093) (lf 3350935)) (node (node (lf 120407060603027) (lf 138554169589866) (lf 120407060603027) (lf 120407060603027)) (lf 4228341815) (lf 139103053652125) (lf 3277139)) (node (lf 100617059360903) (lf 50033081294923) (lf 8121032777) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 15033172003) (lf 40133852274697) (lf 40133852274697)) (lf 102816619585683) (lf 981902380739747986) (lf 139104664576213)) (node (node (lf 1728659) (lf 123159127523406) (lf 1728659) (lf 1728659)) (lf 33539064487979) (lf 9150562459341049888920) (lf 3260709)) (node (lf 85837127663781805736280076) (lf 696393) (lf 53332555735073) (lf 3375457)) (node (lf 12416589993) (lf 1053955576194228362) (lf 15906726059) (lf 83572547584016))) (node (node (node (lf 10403029131) (lf 1425475) (lf 10403029131) (lf 10403029131)) (lf 12685058227) (lf 14564368533) (lf 1693419987324829752)) (node (node (lf 12282175623) (lf 138552827412566) (lf 12282175623) (lf 12282175623)) (lf 1548349) (lf 120960977551514) (lf 3391803)) (node (lf 2214797329) (lf 56630151012359) (lf 133606435250403) (lf 3309929)) (node (lf 129205167038635) (lf 14832738445) (lf 130307900154029) (lf 136349106503696))) (node (node (node (lf 43431850270727) (lf 119858981978166) (lf 43431850270727) (lf 43431850270727)) (lf 101717107957927) (lf 53332287348821) (lf 1711436585662906428)) (node (node (lf 14563877013) (lf 15435874405) (lf 14563877013) (lf 14563877013)) (lf 68723570745373) (lf 68725718491165) (lf 3293509)) (node (lf 1482915) (lf 5973352521) (lf 56631493189671) (lf 3506545)) (node (lf 11879686315) (lf 5436465225) (lf 202317387923504) (lf 133051108442136)))) (node (node (node (node (lf 4764852231) (lf 1425443) (lf 4764852231) (lf 4764852231)) (lf 1466419) (lf 63227757748243) (lf 66528306159701)) (node (node (lf 936828446616682632) (lf 138550948364346) (lf 936828446616682632) (lf 936828446616682632)) (lf 136901614297269) (lf 123709622509721) (lf 3547567)) (node (lf 12550627475) (lf 4094042145) (lf 9298167940976811278492) (lf 3424599)) (node (lf 8486285992611741450374) (lf 50033081278475) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 15435874339) (lf 92919001391241) (lf 92919001391241)) (lf 6863008549520194945170) (lf 1744981) (lf 9298276040563618513108)) (node (node (lf 15944596496403) (lf 128656685744206) (lf 15944596496403) (lf 15944596496403)) (lf 11584834534455804051498) (lf 51133398212635) (lf 3211559)) (node (lf 990878240020267148) (lf 1876169) (lf 12986944728738600452128) (lf 3490145)) (node (lf 15637881001) (lf 6241787981) (lf 1062978719843958954) (lf 11678122000))) (node (node (node (lf 11476885643) (lf 15033811040) (lf 11476885643) (lf 11476885643)) (lf 12685058197) (lf 52232775721043) (lf 136905574121688)) (node (node (lf 1761427) (lf 126458467762266) (lf 1761427) (lf 1761427)) (lf 8389107771) (lf 53332555817045) (lf 3350935)) (node (lf 10625756950164750401552) (lf 118211393167559) (lf 1876069) (lf 3457387)) (node (lf 129205167022219) (lf 12322848423588720623686) (lf 1925327) (lf 10939990040))) (node (node (node (lf 9731956871) (lf 126456051843126) (lf 9731956871) (lf 9731956871)) (lf 101167352135846) (lf 66526963769431) (lf 139104597410012)) (node (node (lf 1269787) (lf 16241279077) (lf 1269787) (lf 1269787)) (lf 103916399599773) (lf 139103322218715) (lf 3293511)) (node (lf 1482925) (lf 14027399367) (lf 1612345298024710182) (lf 3473779)) (node (lf 11879686285) (lf 6510223433) (lf 64329148555315) (lf 10940022812))))) (node (node (node (node (node (lf 548875) (lf 113260167282716) (lf 548875) (lf 548875)) (lf 11745452199) (lf 123709085573265) (lf 1666395090623021106)) (node (node (lf 11745222795) (lf 12482797626) (lf 11745222795) (lf 11745222795)) (lf 3825655849) (lf 66526963769429) (lf 778303)) (node (node (lf 50031738707987) (lf 16913309820) (lf 50031738707987) (lf 50031738707987)) (lf 851282596235411612) (lf 139103053766813) (lf 3391821)) (node (lf 56628540153895) (lf 15638077641) (lf 1044962122311188646) (lf 3342709))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (lf 63225878470707) (lf 133605092925651) (lf 68727597867061)) (node (node (lf 5570256915) (lf 1876035) (lf 5570256915) (lf 5570256915)) (lf 136901614182553) (lf 123709622493337) (lf 3424537)) (node (lf 120409073868947) (lf 1441185969377509408) (lf 6510338127) (lf 3391835)) (node (lf 7046766631) (lf 120410416455883) (lf 58830516477995) (lf 3359103))) (node (node (node (lf 1812062219) (lf 16241680498) (lf 1812062219) (lf 1812062219)) (lf 4094074931) (lf 7852466261) (lf 2039929)) (node (node (lf 954862087250813074) (lf 123159664394326) (lf 954862087250813074) (lf 954862087250813074)) (lf 103916399648923) (lf 121510733439179) (lf 3162419)) (node (lf 1261710) (lf 1630279) (lf 15101296848) (lf 3309923)) (node (lf 58827831877675) (lf 14832738507) (lf 68726792478797) (lf 119856431841296))) (node (node (node (lf 112709673787531) (lf 16241770610) (lf 112709673787531) (lf 112709673787531)) (lf 34638441930803) (lf 1540282755513507910) (lf 1121530463204868280)) (node (node (lf 14429905031) (lf 15033213024) (lf 14429905031) (lf 14429905031)) (lf 68723570860061) (lf 68725718605853) (lf 3506497)) (node (lf 1368227) (lf 963883583378350214) (lf 1876195) (lf 3342701)) (node (lf 3288703019) (lf 14027448519) (lf 128658297176238) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 10469810204) (lf 1335431) (lf 1335431)) (lf 401453) (lf 1728595) (lf 134156727894194)) (node (node (lf 13892968591) (lf 123157785346106) (lf 13892968591) (lf 13892968591)) (lf 66524279136281) (lf 66526963769369) (lf 3285391)) (node (node (lf 12550643867) (lf 138553901154406) (lf 12550643867) (lf 12550643867)) (lf 1135011022027194524) (lf 123709890863261) (lf 3457359)) (node (lf 96218610196615) (lf 15638012041) (lf 7047274537) (lf 3424633))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 102816619602099) (lf 120410953375891) (lf 139104933028083)) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (lf 1116994424628641944) (lf 136904298930329) (lf 3178789)) (node (lf 33537319477275) (lf 680003) (lf 1843297) (lf 3539291)) (node (lf 12416524455) (lf 120410416439435) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 5033385995) (lf 16912769148) (lf 5033385995) (lf 5033385995)) (lf 7852204085) (lf 16443416787) (lf 1693419988130267224)) (node (node (lf 1253511) (lf 128657222615126) (lf 1253511) (lf 1253511)) (lf 103366643826842) (lf 120960977617098) (lf 3424567)) (node (lf 2214830097) (lf 56629748359175) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 102816082665643) (lf 15906513101) (lf 110016824868412175078228012) (lf 126453501706256))) (node (node (node (lf 918828892453707914) (lf 12214362166) (lf 918828892453707914) (lf 918828892453707914)) (lf 1396149973103861810) (lf 14564384967) (lf 68726792364093)) (node (node (lf 10330573028833030774804) (lf 133055940280416) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 8389107757) (lf 53332555702301) (lf 3195205)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 1892455) (lf 3441009)) (node (lf 4094042157) (lf 53331750412365) (lf 7047094321) (lf 15369175064)))) (node (node (node (node (lf 89070240874630) (lf 133051376877596) (lf 89070240874630) (lf 89070240874630)) (lf 97318524493969) (lf 63227623530515) (lf 133605831098546)) (node (node (lf 114908697059465) (lf 128655343566906) (lf 114908697059465) (lf 114908697059465)) (lf 3825541145) (lf 119311441764505) (lf 3416479)) (node (node (lf 102814874558603) (lf 136355683172466) (lf 102814874558603) (lf 102814874558603)) (lf 4228325425) (lf 9298167940976811344076) (lf 3342675)) (node (lf 127005875364007) (lf 58829174317131) (lf 8121032745) (lf 3187075))) (node (node (node (lf 9740205152083120300038) (lf 15033720928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 133603213631667) (lf 1089988771796639890) (lf 139104664576181)) (node (node (lf 12013756563) (lf 13825253454) (lf 12013756563) (lf 12013756563)) (lf 33539064487963) (lf 9150593986187708924056) (lf 3309861)) (node (lf 121508719730843) (lf 11953940565911115726914) (lf 53332287299617) (lf 3408225)) (node (lf 11879653513) (lf 1679437) (lf 15772442827) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 13825851470) (lf 13624254603) (lf 13624254603)) (lf 16443154611) (lf 16443482325) (lf 136905641238745)) (node (node (lf 14429659271) (lf 123159932829786) (lf 14429659271) (lf 14429659271)) (lf 4094124085) (lf 990912328639266970) (lf 3440955)) (node (lf 53328528744465) (lf 56630687883271) (lf 1053968771944571042) (lf 3342697)) (node (lf 129204227498123) (lf 15906480269) (lf 139104127393965) (lf 138548129792016))) (node (node (node (lf 9731956875) (lf 123157516910646) (lf 9731956875) (lf 9731956875)) (lf 12416639155) (lf 66526426882133) (lf 1711436585126035516)) (node (node (lf 12416393353) (lf 15436914790) (lf 12416393353) (lf 12416393353)) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 1417385) (lf 7047094345) (lf 1612345848116297798) (lf 3359091)) (node (lf 12684992683) (lf 6510223439) (lf 202317119488048) (lf 136349643374616)))) (node (node (node (node (lf 4765048839) (lf 1425571) (lf 4765048839) (lf 4765048839)) (lf 32439284441139) (lf 63228026183699) (lf 66528306159669)) (node (node (lf 936845489248256140) (lf 13825065027) (lf 936845489248256140) (lf 936845489248256140)) (lf 101717107875993) (lf 136903762043081) (lf 3383707)) (node (lf 14698111123) (lf 3825606689) (lf 9298154428528259072156) (lf 3473751)) (node (lf 8486322021408760414342) (lf 58829174300683) (lf 136904835670185) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 15436374118) (lf 110512261243017) (lf 110512261243017)) (lf 8929043885775664726162) (lf 5973385299) (lf 9298276040563618513076)) (node (node (lf 29139004497941) (lf 133054732320846) (lf 29139004497941) (lf 29139004497941)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3227943)) (node (lf 990895282651873428) (lf 1745101) (lf 12986944728738332016672) (lf 3514795)) (node (lf 15637749897) (lf 7315529805) (lf 1941613) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 1425509) (lf 13624369291) (lf 13624369291)) (lf 16443220149) (lf 48934106587207) (lf 136905574121656)) (node (node (lf 14429905043) (lf 128657491050586) (lf 14429905043) (lf 14429905043)) (lf 33539064504349) (lf 53332555817037) (lf 3375425)) (node (lf 319523) (lf 113812943986823) (lf 827491) (lf 3506539)) (node (lf 6862972516324592599178) (lf 12322848423588720623630) (lf 1925295) (lf 11678187544))) (node (node (node (lf 96216999387271) (lf 128655075131446) (lf 96216999387271) (lf 96216999387271)) (lf 1515577) (lf 53332287348761) (lf 139104597409980)) (node (node (lf 32437539397651) (lf 16242221170) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 123709890977949) (lf 3342663)) (node (lf 1876141) (lf 14564270279) (lf 128108608643271) (lf 3506547)) (node (lf 15906250925) (lf 6510223377) (lf 64329148424243) (lf 11678220316))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117658213859356) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745452175) (lf 123709085556881) (lf 134706483716307)) (node (node (lf 13892706443) (lf 113262180548666) (lf 13892706443) (lf 13892706443)) (lf 3825655833) (lf 53332287332377) (lf 25636356158)) (node (node (lf 50031738707979) (lf 128658296356966) (lf 50031738707979) (lf 50031738707979)) (lf 1135011022429913260) (lf 139103322218709) (lf 3359055)) (node (lf 56628540137479) (lf 14027399305) (lf 1908841) (lf 3252619))) (node (node (node (lf 1171591) (lf 13825064995) (lf 1171591) (lf 1171591)) (lf 92484965266054652776169490) (lf 133605361361107) (lf 112434528969722038816768052)) (node (node (lf 5570453523) (lf 15435874371) (lf 5570453523) (lf 5570453523)) (lf 833265998702641304) (lf 136903762026649) (lf 3522841)) (node (lf 120409073868939) (lf 1441184869865881632) (lf 6376087639) (lf 3440987)) (node (lf 3825606697) (lf 129207314784459) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 3557187605) (lf 7852499029) (lf 66528306077753)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 103916399583387) (lf 121510733439131) (lf 3277107)) (node (lf 18143888220177) (lf 47834058006599) (lf 15101264080) (lf 3342691)) (node (lf 58827831861259) (lf 15906480331) (lf 68726792478765) (lf 123154966773776))) (node (node (node (lf 95118293049483) (lf 16644423800) (lf 95118293049483) (lf 95118293049483)) (lf 31339772796967) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 963870386017157254) (lf 15369764960) (lf 963870386017157254) (lf 963870386017157254)) (lf 4094074909) (lf 68725987057749) (lf 3522881)) (node (lf 1400995) (lf 1035941177416278150) (lf 1908965) (lf 3285391)) (node (lf 4094009387) (lf 13893198023) (lf 7315726417) (lf 119856968712216)))) (node (node (node (node (lf 1204363) (lf 15369207836) (lf 1204363) (lf 1204363)) (lf 401449) (lf 50033618231379) (lf 134156727763122)) (node (node (lf 7600842263877932630150) (lf 12483076154) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825639449) (lf 103972048106303450790821912) (lf 3293443)) (node (node (lf 14698127515) (lf 133056611369066) (lf 14698127515) (lf 14698127515)) (lf 516155) (lf 139103322218653) (lf 3490127)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 66527500755017) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 14630469667) (lf 13745036271623) (lf 13745036271623)) (lf 133602945179827) (lf 133605092909203) (lf 136905641320661)) (node (node (lf 1269907) (lf 117661569302606) (lf 1269907) (lf 1269907)) (lf 1116994424494424216) (lf 136903761928345) (lf 3195173)) (node (lf 51129505521691) (lf 811075) (lf 53332555800657) (lf 3244381)) (node (lf 11342766217) (lf 129207314768011) (lf 15906726115) (lf 3506559))) (node (node (node (lf 5033517067) (lf 12215238710) (lf 5033517067) (lf 5033517067)) (lf 7852236853) (lf 14832836821) (lf 1693419988130267192)) (node (node (lf 1499289) (lf 133055269191766) (lf 1499289) (lf 1499289)) (lf 103366643761306) (lf 990912328639266970) (lf 3522871)) (node (lf 53328528777233) (lf 56630687948871) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 96218878664843) (lf 14027432077) (lf 139104127639757) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 113261912113206) (lf 1171471) (lf 1171471)) (lf 1396149973103861798) (lf 118761685926086) (lf 1711436585663037532)) (node (node (lf 10330573028833030774792) (lf 136354475212896) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 8389107741) (lf 68725987057693) (lf 3227973)) (node (lf 1384611) (lf 5973286983) (lf 57731273482311) (lf 3457393)) (node (lf 7315267629) (lf 5436465229) (lf 202317388120144) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 97318457409680) (lf 63228026216531) (lf 2007157)) (node (node (lf 114910844559497) (lf 133053390143546) (lf 114910844559497) (lf 114910844559497)) (lf 8120639529) (lf 123709622509769) (lf 3449251)) (node (node (lf 120407060603019) (lf 138554706460786) (lf 120407060603019) (lf 120407060603019)) (lf 4094107697) (lf 8265136760400524181660) (lf 3359063)) (node (lf 127005875298439) (lf 58829979623499) (lf 108807751456828358694338600) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 1876003) (lf 84122371432583) (lf 84122371432583)) (lf 133602945163411) (lf 1089990970819895442) (lf 139104933028053)) (node (node (lf 14161240211) (lf 15369617486) (lf 14161240211) (lf 14161240211)) (lf 33539064422427) (lf 1794139) (lf 3326245)) (node (lf 121508719730837) (lf 1679561) (lf 12986944728738600517712) (lf 3440993)) (node (lf 15637815465) (lf 5436448843) (lf 15772442795) (lf 9663963152))) (node (node (node (lf 11476787339) (lf 14362722390) (lf 11476787339) (lf 11476787339)) (lf 12685090997) (lf 14832803989) (lf 136905641238713)) (node (node (lf 14429905049) (lf 14630559834) (lf 14429905049) (lf 14429905049)) (lf 4094124077) (lf 120410617757850) (lf 3522875)) (node (lf 6509830169) (lf 98530627489893313900199942) (lf 1089997568963535010) (lf 3359083)) (node (lf 102816082649227) (lf 1695823) (lf 1067481769849749676) (lf 85772107743256))) (node (node (node (lf 96216999387275) (lf 12214640694) (lf 96216999387275) (lf 96216999387275)) (lf 12416639143) (lf 48934106603545) (lf 139104664395965)) (node (node (lf 14563877001) (lf 15704342629) (lf 14563877001) (lf 14563877001)) (lf 103916399665309) (lf 123709890978005) (lf 3162439)) (node (lf 1482921) (lf 7047159881) (lf 1612345848116297766) (lf 3391859)) (node (lf 15906218155) (lf 5436465169) (lf 1990771) (lf 138548666662936)))) (node (node (node (node (lf 9597689991) (lf 12214255651) (lf 9597689991) (lf 9597689991)) (lf 63225610018867) (lf 102157552558725185994768402) (lf 68727329415253)) (node (node (lf 936845489248256136) (lf 14362001475) (lf 936845489248256136) (lf 936845489248256136)) (lf 136901614297257) (lf 119311441666201) (lf 3293449)) (node (lf 12550627467) (lf 1441185969646010416) (lf 9298167940976408625308) (lf 3490135)) (node (lf 1384489) (lf 58829979607051) (lf 1049465172316979368) (lf 3441021))) (node (node (node (lf 900812294115631238) (lf 15704342563) (lf 900812294115631238) (lf 900812294115631238)) (lf 8929061900174174208146) (lf 6241820755) (lf 9150688575524852891828)) (node (node (lf 46731190542357) (lf 136353267253326) (lf 46731190542357) (lf 46731190542357)) (lf 11584834534455803985946) (lf 12765570287955625000986) (lf 3162411)) (node (lf 990895282651873420) (lf 1876173) (lf 123709890961617) (lf 3539297)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 8389501035) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 1876142) (lf 13624500363) (lf 13624500363)) (lf 16443154581) (lf 52232775721031) (lf 136905573990584)) (node (node (lf 1499271) (lf 133055537627226) (lf 1499271) (lf 1499271)) (lf 68723570860085) (lf 68725987057755) (lf 3408193)) (node (lf 352291) (lf 127008023060679) (lf 860261) (lf 3539307)) (node (lf 8633913991695816810658) (lf 12322848423588720590862) (lf 1892559) (lf 100065759117336))) (node (node (node (lf 113809185431687) (lf 133053121708086) (lf 113809185431687) (lf 113809185431687)) (lf 3825655861) (lf 66526426882121) (lf 139104597278908)) (node (node (lf 50029725442067) (lf 16643981413) (lf 50029725442067) (lf 50029725442067)) (lf 139100906021021) (lf 139103053766869) (lf 3375433)) (node (lf 1876149) (lf 15638012103) (lf 15638257863) (lf 3539315)) (node (lf 12684992653) (lf 123709085573325) (lf 1666395641519816786) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 119857237147676) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 123709085524113) (lf 134706483585203)) (node (node (lf 11745222791) (lf 117660227125306) (lf 11745222791) (lf 11745222791)) (lf 8120639543) (lf 66526963769417) (lf 3162371)) (node (node (lf 10537361555) (lf 133056342933606) (lf 10537361555) (lf 10537361555)) (lf 1135011022429913244) (lf 123709890928797) (lf 3408207)) (node (lf 10846928731713944436742) (lf 15638143177) (lf 8121032807) (lf 3375481))) (node (node (node (lf 1368199) (lf 13825761358) (lf 1368199) (lf 1368199)) (lf 92487031301390908245950482) (lf 120410819158163) (lf 112434676543674628493180980)) (node (node (lf 10109185075051814354963) (lf 15704342595) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1116994424628740264) (lf 136904298930377) (lf 3522845)) (node (lf 8043618171440365453450) (lf 581699) (lf 6376087631) (lf 3473755)) (node (lf 7046832169) (lf 120410282221707) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 5033287691) (lf 16644333688) (lf 5033287691) (lf 5033287691)) (lf 7852171315) (lf 14564368595) (lf 66528305946681)) (node (node (lf 1253523) (lf 15369683030) (lf 1253523) (lf 1253523)) (lf 102816351084699) (lf 121510733373595) (lf 3359031)) (node (lf 2214830105) (lf 56630151028807) (lf 1859683) (lf 3359079)) (node (lf 10994520700901422022666) (lf 13758980237) (lf 8389501005) (lf 9664503824))) (node (node (node (lf 95118293082253) (lf 16912859260) (lf 95118293082253) (lf 95118293082253)) (lf 34638441930791) (lf 119311441748167) (lf 68727329366109)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 8389107765) (lf 53332555767837) (lf 3547567)) (node (lf 1466531) (lf 1035945575462789254) (lf 1941733) (lf 3375473)) (node (lf 3020251149) (lf 936862535504150670) (lf 7315726385) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 126454307012636) (lf 1335435) (lf 1335435)) (lf 401425) (lf 63227757764691) (lf 1099011914909499570)) (node (node (lf 26940249612303) (lf 15369453626) (lf 26940249612303) (lf 26940249612303)) (lf 8120639541) (lf 123709622509781) (lf 3326211)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 516151) (lf 139103053717661) (lf 3162451)) (node (lf 127005875314855) (lf 1663051) (lf 66527500754985) (lf 3473785))) (node (node (node (lf 22541666230281) (lf 14631067738) (lf 22541666230281) (lf 22541666230281)) (lf 133603213615283) (lf 133605361344659) (lf 136905641320629)) (node (node (lf 1466515) (lf 119860592590926) (lf 1466515) (lf 1466515)) (lf 1531963) (lf 8265118743802991411352) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 630857) (lf 53332555800609) (lf 3318163)) (node (lf 15637749927) (lf 981897982156300426) (lf 15906726091) (lf 3539327))) (node (node (node (lf 9597722763) (lf 12483674170) (lf 9597722763) (lf 9597722763)) (lf 12416622771) (lf 16443449557) (lf 1693419988130136120)) (node (node (lf 1761433) (lf 136353804124246) (lf 1761433) (lf 1761433)) (lf 102816283967642) (lf 120960977617050) (lf 3359035)) (node (lf 6509830173) (lf 47834057990151) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 102815948431499) (lf 15906611405) (lf 139104127639725) (lf 133050571571216))) (node (node (node (lf 43431850270731) (lf 117659958689846) (lf 43431850270731) (lf 43431850270731)) (lf 1396149973036711974) (lf 1777753) (lf 1711436585663037500)) (node (node (lf 12416393365) (lf 138553498501216) (lf 12416393365) (lf 12416393365)) (lf 68723570810909) (lf 68725718556701) (lf 3260741)) (node (lf 1417379) (lf 7047028807) (lf 57731273482279) (lf 3482023)) (node (lf 7315365933) (lf 53331750412361) (lf 202317388120112) (lf 128653061865496)))) (node (node (node (node (lf 2617368583) (lf 138548935098396) (lf 2617368583) (lf 2617368583)) (lf 97318457376912) (lf 50033618214931) (lf 68727597867123)) (node (node (lf 792713258540826760) (lf 136351925076026) (lf 792713258540826760) (lf 792713258540826760)) (lf 8120639513) (lf 136904298930391) (lf 3482023)) (node (node (lf 120409073885339) (lf 138555109113976) (lf 120409073885339) (lf 120409073885339)) (lf 4094107681) (lf 9298167940976811344028) (lf 3408215)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 1876131) (lf 110511187370119) (lf 110511187370119)) (lf 133603213598867) (lf 1089990970954113170) (lf 139104933028021)) (node (node (lf 14161436819) (lf 126457662455886) (lf 14161436819) (lf 14161436819)) (lf 32439015923739) (lf 51133398278219) (lf 3162407)) (node (lf 846763051944411276) (lf 1745097) (lf 12986944728738600517664) (lf 3473761)) (node (lf 12416524425) (lf 6241755211) (lf 15772246187) (lf 10939924496))) (node (node (node (lf 13624270987) (lf 14631157850) (lf 13624270987) (lf 13624270987)) (lf 16443187381) (lf 1761367) (lf 136905641107641)) (node (node (lf 1499283) (lf 15369715802) (lf 1499283) (lf 1499283)) (lf 4094124061) (lf 1810525) (lf 3277117)) (node (lf 6509830161) (lf 98531217821732469624815622) (lf 1089999767986790562) (lf 3391851)) (node (lf 129205167055019) (lf 44535523139655) (lf 1925351) (lf 10200834072))) (node (node (node (lf 113809185431691) (lf 15369420854) (lf 113809185431691) (lf 113809185431691)) (lf 12282388647) (lf 53332287348809) (lf 139104127525053)) (node (node (lf 972878684850651272) (lf 15705350250) (lf 972878684850651272) (lf 972878684850651272)) (lf 139100906021045) (lf 123709890977997) (lf 3211591)) (node (lf 1876137) (lf 99135754527527676485877768) (lf 1612345848116068390) (lf 3424627)) (node (lf 12685025453) (lf 6510223437) (lf 64329148555347) (lf 10469269532)))) (node (node (node (node (lf 1122439) (lf 12215148598) (lf 1122439) (lf 1122439)) (lf 63225878454323) (lf 102158438002440724053245970) (lf 68727329415221)) (node (node (lf 3422724115) (lf 14630469699) (lf 3422724115) (lf 3422724115)) (lf 136901614297241) (lf 136903762043033) (lf 3522835)) (node (lf 14698111115) (lf 1441185969646010400) (lf 6510338139) (lf 3211609)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 1925227) (lf 3473789))) (node (node (node (lf 900812294652502150) (lf 15704809578) (lf 900812294652502150) (lf 900812294652502150)) (lf 8929061901273685835922) (lf 7852433491) (lf 9298262528114529304756)) (node (node (lf 86321931657363) (lf 138552290541646) (lf 86321931657363) (lf 86321931657363)) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 3244331)) (node (lf 990895282651824268) (lf 1876181) (lf 123709823844560) (lf 3162467)) (node (lf 1400875) (lf 100344827939109294114947084) (lf 7315742797) (lf 113259361976336))) (node (node (node (lf 42333143965709) (lf 15436464230) (lf 42333143965709) (lf 42333143965709)) (lf 9002857885867424759956) (lf 12617996333166656897094) (lf 1121530463204868280)) (node (node (lf 1761415) (lf 136354072559706) (lf 1761415) (lf 1761415)) (lf 33539064438813) (lf 53332555816989) (lf 3440961)) (node (lf 417827) (lf 127007083520135) (lf 893029) (lf 3178861)) (node (lf 8633859947400709554314) (lf 12322848423038629232654) (lf 1892527) (lf 102264782405656))) (node (node (node (lf 11745239183) (lf 136351656640566) (lf 11745239183) (lf 11745239183)) (lf 31339772813337) (lf 48934106505241) (lf 139104060407996)) (node (node (lf 50029725442059) (lf 16644874360) (lf 50029725442059) (lf 50029725442059)) (lf 139100905971869) (lf 139103053766861) (lf 3162443)) (node (lf 1026919682631073954) (lf 13490512009) (lf 15504007367) (lf 3277173)) (node (lf 15906349229) (lf 123709085573321) (lf 1666395641519816754) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a48cc42908d9 0x83c3dc491b8abe 0xfcc29183d8923b 0xc9c1968572923f) (w 0x56c0b085749243 0x24961c083409247 0x1d1a493c91d0be5 0x161c47649298f4a)) (q (w 0x122c3f6492b91ce 0x24be3d286da925b 0x239a372c6990dc9 0xb2a496c909125a) (w 0x1e343c5493181f2 0x1daa49ac6df1267 0xc8a49bc78b0f1a 0x12741a04939841e))) (q (q (w 0x24ee187884c893b 0x24f63c5878d0e69 0x2506327893f8a76 0x1a124a1c5870c95) (w 0x1e1a4a2c69b0f46 0x1e9439849478f4a 0x252e3d287a29293 0x14ec4a6c6850e62)) (q (w 0x15cc4948786929f 0x1b3a4a8c5871286 0x1cbc35946cf8f4a 0x254e199816b0de2) (w 0x15e44aac6970e99 0x252e4a5878692af 0x1b1a4acc9430d0a 0xea4265495b928e)))) (q (q (q (w 0x257e1e0892492bb 0x1e8c4b0c7a50ecd 0x1bb43c2876092c7 0x1a123b0c3330b96) (w 0xb5c40a49658f5a 0xc34187886892cf 0x249e2c3892692d3 0x17ca4b5c30d109d)) (q (w 0xc8c29d896d8c92 0x25be36d87310ece 0x25c60b382370025 0x1aac361c7930d85) (w 0x9a24b9c16b044e 0xb6418e4975850e 0x25e612b864092ef 0x25ee31182dd0cdd))) (q (q (w 0x1d1a010c021007d 0x24c24b0c5ed12c2 0x93c11c493185a2 0x7cc0fa867a92fb) (w 0x260636786da92ff 0x15042a1844712bd 0x18324c1c4d1099e 0x12a42a249858c56)) (q (w 0x1e643cd8732930f 0x262e06788549313 0x263606680cf10dd 0x50c067808b1159) (w 0x26460458142931f 0x4a4c9c82b0025 0x213440f89958106 0x212c4ca8866932f))))) (q (q (q (q (w 0x266634d8796932b 0x1ce24cdc30d0641 0x1dbc385499d8e76 0x198a4d0c7ab133f) (w 0x1cec38649a38956 0x1a5634a86ca8e1b 0x1b2e3cc879b0db9 0x1e9439049a58642)) (q (w 0x1b424d4c731134f 0x20bc00946d18f36 0x26ae4d38796905f 0x4a4d6c84b0025) (w 0x208c00948339066 0x26be08381091047 0x14144d8c3ff0681 0x26ce2a085450a12))) (q (q (w 0x1a124d8c4f71361 0xff42a149b58f52 0x12a425183410a12 0x14141a049b79366) (w 0xe8c26849b98a12 0x124c24e49bb89fe 0x149c29488c08927 0x26de4db88ac893b)) (q (w 0x26f62928527118e 0x159c2b483030cf5 0x230a4dfc17b02fa 0xd024e0c5230a52) (w 0x149443849c387fa 0x149446b49c590de 0x20dc00949c7918e 0x4a4e4c341106f)))) (q (q (q (w 0x23044e5c11b023e 0x273629385291056 0x193a363c7a50d8d 0x1b1c36d49cf926a) (w 0x19e24e9c26d13a3 0x1c624eac5670ad2 0x1e9438a49d78f1a 0x4a4edc78713b3)) (q (w 0x1dbc3d5481f903e 0x118c4eb870893bb 0x21bc14388ce93bf 0x278e27f834093c3) (w 0x21cc437847910fd 0x279e4ec873093cb 0x5fa4f4c79b0f31 0xa1c47649eb835e))) (q (q (w 0x2140a149ed90e6 0x8a434586c493df 0x20ac0bf42298d62 0x1ba4199468b918e) (w 0x159c2b4867a9057 0x240c425817e93e3 0x27ce08e89709097 0x1a460b586910d69)) (q (w 0x197235ac0830285 0x18bc4f549f58c56 0x58c32e86610ad2 0x27de2b4860a93d7) (w 0x46441749f98ac6 0x207a4fdc121023a 0x27f608e8119061e 0x27fe08e81190025)))))) (q (q (q (q (q (w 0x1b22500c30f10e5 0x182a501c2bb0da2 0x26643824a058c56 0x28262908538940f) (w 0x1cc4505c7a50e09 0x1c8e3cd8722941b 0x18ac32c4a0f8e2e 0x284e13d865c9423)) (q (w 0x96422a81350189 0x28561d584ca826b 0x241c50bc41511b1 0xb6416b88169433) (w 0xc8449787a29437 0xb5c407492f8d0a 0xb5c44a4a1d9122 0xbb44334a1f9026))) (q (q (w 0x161c2bb4a218ff6 0x289640d80129447 0x23a2413c8270025 0x15a43044a278a92) (w 0x58c0cc4a298ac6 0x28ae39d87ac8333 0x28b62b285690cb5 0x2192517c6970ed9)) (q (w 0x234a518c85508f2 0x28ce40488ef09c6 0xaa23aac7a50ea9 0x1dda154c2ab02ea) (w 0x1e943b942ab8f1a 0xa9a51ac6db0eef 0xec251bc17302f2 0x28e626784d50786)))) (q (q (q (w 0x1e5a51dc6cb063d 0x1dca51ec5a50eaa 0x1e1c32847739332 0x37c06c80129333) (w 0x29064f48788947f 0xaea521c64d0cda 0x234a522c31f1302 0x1a1a523c8b10a4e)) (q (w 0x143558a498f26 0x18643274a4b82d6 0x293e3cd8774949b 0x1dd434986c904d5) (w 0x256c32746938d06 0x1a4c300845904d6 0x1e6c3a446938d06 0xa1c48747498eea))) (q (q (w 0x1a2434380048eeb 0x37406b80128d0f 0x256e4f487688d13 0x20ca528c6170c01) (w 0xa1c3f94a538236 0x260415e4a55850a 0x260634182d9063e 0x133a52bc2871099)) (q (w 0x148c4574a598242 0x1b52523ca470a3e 0x158c2aa46998d32 0x15bc134455582d2) (w 0x88c30b86928dab 0x22c429088ac8d27 0x2976143832294b7 0x1b8252fc5870ca1))))) (q (q (q (q (w 0x185433c46978d2e 0x1a0c16b8a4494c3 0x1a5e34b876c948b 0x1db630a82d10cf9) (w 0x278a522c2231489 0x298e26589e389fa 0x18f24e0c9c114b5 0x27441354a5b889e)) (q (w 0x16ec53049d1863e 0x13141664a618bfa 0x299e30a867c94cb 0x278a534c123099d) (w 0x1d62535c4cb06b2 0x96c31e4a6d8ede 0xaea537c67f0cf2 0x1e6c3ab4a718446))) (q (q (w 0x20cc29188268eaf 0x29d62dd867e94e7 0x19fa53bc6990571 0x1e4c3874a7988a6) (w 0x1bfa53dc6e90e1f 0xe7c37486ff8f26 0x185c45f4a7d8666 0x26c627a89b094ff)) (q (w 0x2892540c5410a8a 0x24e2541c0890116 0x16f433949398d06 0x2a1e4ec8766950b) (w 0x1352544c95f0a85 0x16f42f84a8b8852 0x2a3e3c6874a951b 0x132a548c4f70681)))) (q (q (q (w 0x11341a04a9389ee 0x1c164a38704952b 0xd024a3c44f0681 0xec254bc48f092a) (w 0x129c1a04a998bc2 0x2a760b982ac9537 0x18fa54fc3c3099d 0x2a8632c866104ae)) (q (w 0x2a42551c2510605 0x1e6c38b4aa589ea 0x2aa6240864e954f 0x85610b81730429) (w 0x169210bc11f13dd 0x16143304a6194c2 0xa92556c27b1557 0x6e42ce4aaf849e))) (q (q (w 0x19ca558c6590cba 0x29b42d44a3d947a 0x270e1ff89c29567 0x22c042811b1449) (w 0x2041f34ab58112 0x14944c94ab78806 0x1f640094ab9905e 0x2aee2f08a248fb3)) (q (w 0x235a1f1c3e308d9 0x17ca55ec8b50a4e 0x1e5c339476b8ed6 0x1d9c2f8469b8d36) (w 0x2b062938856957f 0xccc0028a490dd1 0x2e4018802d0dd3 0x51407580ed017a))))))) (q (q (q (q (q (q (w 0x29265608852805b 0x176c2a94ac18bbe 0x8845254ac38bbe 0x96c3204a4b8436) (w 0x149c46f4ac58cea 0x11242a04ac7917a 0x5b60b680129593 0x2b2e4178527104d)) (q (w 0x1502566c52710a5 0x15a45504acf88d2 0x1cc0a14ad18cb2 0x21c4293886c95a7) (w 0x1f8429387e495ab 0x2b662a3860a95af 0x2b6e2a283c90a81 0x2b7619a833b0962))) (q (q (w 0x127445785251159 0x113c2ea8678893b 0x178442a4adf8682 0x196a571c49d15c3) (w 0x2b40a14ae58b0a 0x231c29488b495cf 0x214c294885495d3 0x264a576c5db15d7)) (q (w 0xb3a577c8270a52 0xe042a04af18466 0x113c33c4af38a86 0x2bde22384ca95eb) (w 0x2be645c85291195 0x2bee3e085290f7d 0x2bf646081011009 0x2bfe42a852510ad)))) (q (q (q (w 0x2c063f185250fc9 0x2c0e42682850fb5 0x2c162de84e30ce5 0x21622a9c5630aa5) (w 0x392583c8530a46 0x13545458b098162 0xd8e1bd83629617 0x145e28b833b0a31)) (q (w 0x1dc228cc3fb0a75 0xe942684b0d8e76 0x2c462298608961f 0x19f2589c425099e) (w 0x6e432e4b1589f2 0x19f44334b178cb2 0x8a6114816a9633 0x184a54fca9f09a9))) (q (q (w 0x10142a14b1b8466 0x1a144a5864e963b 0x14da58fc6171297 0x1c8c3d34b21929a) (w 0x2c9634284bb1647 0x2c9e1c883990dd1 0x133c265805b0761 0x2cae176831e9653)) (q (w 0x2cb612986070c79 0x1a124e7c9cf063d 0xadc3014b2f9276 0x1a6c39042b78b56) (w 0x283429a469b8976 0x1692390c3f307b6 0xdfc01f4a0d8b7a 0x279c29d40238046))))) (q (q (q (q (w 0x1034374437f88c6 0x128c1a04b31882e 0x128454d4b338952 0x1d643b787269537) (w 0xb223acc5ab0976 0x194259ac25304b6 0x24fe2c3848b127e 0x2cde207821d12a5)) (q (w 0x14da59cc4dd097d 0x1ce259dc4bd1352 0x8cc3054b0d961a 0x14e418c8672967b) (w 0x16241fc85ec967f 0x2d0e08681429683 0x2d1630a82190c19 0x1fea5a3c3f30bd9))) (q (q (w 0x2bc25a4c1490212 0xfbc29d4b4b83b2 0x2d3e2458536969b 0x28ae3428a2b0e39) (w 0x2c825a8c7a70d09 0xbf43fd4b5389da 0x2d5626e84df10ce 0x2c8258cc4dd1632)) (q (w 0x135c58c4b5789ba 0x1e643cd87a69633 0x19b45adc68516b3 0x1bce379833296bb) (w 0x19b43cc8aa708c5 0x1854318886709ba 0x1e9438a8462954f 0x1d325b0c73116bf)))) (q (q (q (w 0x161c2b9868513ba 0x2d8e06a87da93bb 0x15ca5b2c3e90a7d 0x16b4304496192c2) (w 0x11b45b4c44f16cf 0x2cfe59f85f096d7 0x25263d189490a69 0x1c725b6c62d16cd)) (q (w 0x2d643394b6f8e76 0x2a9c5b34b598d0a 0x2a9e2dd8527069a 0x15025b8c8551462) (w 0x2dd62278b7388a6 0x2db45b8885916ce 0x1764429836516d6 0xf625b5c85f10ae))) (q (q (w 0x1a643d74b6d87d2 0xafe34282bf16e3 0x13545bbc81b1395 0x17b25b5c5af16d6) (w 0x217c2c38943126e 0x1b3637386cc926f 0x2de6342826b0f5e 0x2de25bdc0570285)) (q (w 0xb8c3fd4b7d8516 0x2e06014846c96ff 0x17644294b6996d2 0x2162553caa71707) (w 0x2a9e42f8aa716ea 0x2d9a5c2c1551641 0x2dac5b48855154e 0x21745584aa790ae)))))) (q (q (q (q (q (w 0x2dac5b48a310c5a 0x11bc5b94b6988de 0x2a9c5b4885916ce 0x2da617182ba954f) (w 0x2a9c265845316cd 0x24de1f98936954f 0x14d2553c5af154d 0x213a5b3c5ed161a)) (q (w 0xb441718b6b8592 0x2e1e237854096e7 0x11b2553c5d7154d 0x11bc1b2cb8106ca) (w 0x214c1f985351713 0x26c3dc4b8b8bb2 0x23e036808f0412 0xfcc1ee85390be2))) (q (q (w 0x21542ec8853069a 0x1ccc38387691716 0x185433687990f36 0x1da642f88670c12) (w 0x19825c5c0810f71 0x16b43b44b8d853a 0x147c1e983cb0b76 0xd042e6886709ba)) (q (w 0x2cba3b4c85d154e 0x14d439c873b0f5a 0x2e3e42e8ab108de 0x196c237858516cd) (w 0x2ac25c8cab1053a 0x125c29f4b93892e 0x1da42a18858972b 0x21741a083cf0796)))) (q (q (q (w 0x9c0cc4769954e 0x25825cbc27902ea 0x132c42b49618b0a 0xd041e783c50ed2) (w 0x2d9a3b4c85d154e 0x2a9e26e8a3107e6 0x2e3a3b4c5d70ed1 0x1e9c5974b8f8c0e)) (q (w 0x185433687990f36 0x16b45c7860a8f4f 0x176442983f30f4e 0x5fa3d3c7690b76) (w 0x2e3e303822d1722 0x27ac399846f0a69 0x1e6414e879b04f2 0x1854317866d02fe))) (q (q (w 0x214c1f98b8f0c16 0x217440d85ad0bb2 0x13743d387690b76 0x147c2e685d110ce) (w 0x1e662258ab08b5b 0x21742d68341088e 0x262c3ed45ad8ed2 0x2d9c3d3c4570916)) (q (w 0x176442983f3154e 0x219c26e88650a3e 0x21942c385bb0b9a 0x27ae42f88590b5a) (w 0xd342f68a8708bd 0x28c4553cb8307e6 0x27ac1a0842310aa 0x21742d688650b0e))))) (q (q (q (q (w 0x217c3b4840b0b76 0xf722d6c8590a3e 0x1c2429d85f1011e 0x1e943c687310ece) (w 0x148422f87150e32 0x153c4b0408f87e6 0x1cbc15187430cc2 0xccc31786f102fe)) (q (w 0x11ec2388ab10fb6 0xd34047846f08ee 0x21442ec885307e6 0x217442d881b1032) (w 0x102c2dd859f0bea 0x10a442a885f0ed2 0xf4c2e883cb0766 0x16b442b84250682))) (q (q (w 0x23e42c885d0ed2 0x21945188587154d 0x10a442a8521011e 0x16ec42c85ad10ae) (w 0x23e42f87690816 0x16b61e783cb0a7d 0x150a2e8c121109d 0x27ae1e789618796)) (q (w 0x1e661a08a9b0f31 0x23a4b1c9630d09 0x111c56449eb93d6 0x21744f58341154f) (w 0x15ca047c08f0ed2 0x1bb419947698b0e 0x17b44ad866c8ddb 0x2b2612d82ca93d7)))) (q (q (q (w 0x1ee2047c5d7011d 0x3845974b8f805a 0x1ce439d87ad1723 0x147c26e8b998a6a) (w 0x19e426b8b989737 0x23c5cd88670c56 0xfcc1b2846f0a3e 0x28fa5ccc5d910a6)) (q (w 0x18ac33c4a3f9036 0x14ac58386849737 0x174618885d0973b 0x174442680e31395) (w 0x1cec3d6881b173a 0xfcc23785350e72 0x17644298b0706ca 0x2a7c1d284cb09ae))) (q (q (w 0xd042958b9910ae 0x17641b24b9990ba 0x2e6442c8497173b 0x2d865b085349733) (w 0x15e40c28b3108c9 0x1bc439787430a9e 0x11dc23883990666 0x1d2c3858535123e)) (q (w 0x1e343b787310e32 0x1e8c3d487ab0f4a 0x2e7e1f9834d0a42 0xfcc1a6852116c1) (w 0x214c5cf8b2e96c3 0x206442885d9173f 0xd041d9859f10b6 0x1484426885f10ba)))))))) (q (q (q (q (q (q (q (w 0x2625d0c4dd10aa 0x1f6c3dc89cb006a 0xf7423d814d00da 0x1cc438585351412) (w 0x1e8c3d587a50ede 0xfcc34285211036 0x1fec2ec8853069a 0x135c28083d10792)) (q (w 0x2a7c1d285d10996 0xd042908ba110ae 0x213442f885510ba 0x1e3438c84628a03) (w 0x1e8e23785448e17 0x2b6a4e5c4d70a81 0xd342318a0988de 0x1a143d4878d0e32))) (q (q (w 0x21741a08ba190be 0x26400f89fe9747 0x16d43094ba58286 0x5040398971059e) (w 0x1ee41e88ba5004a 0x206c1f483f50a86 0x16240188376974f 0x1ee425e80151662)) (q (w 0x50c5d280f913fe 0xf741ec806d0732 0x1e3437e87090e4a 0x118c38a87190f4a) (w 0xf242a284ab0fb6 0x206442884d707a2 0xd341d9885b1036 0x2cc42c4857686ef)))) (q (q (q (w 0x138c01684bd04ce 0x50c07c810b0ff6 0xf74036806f00e2 0x1a843a787090e4a) (w 0x1c643d2873b0f1a 0x1f6c23187150e3a 0x150458e84ab0f72 0x216c40c885106ee)) (q (w 0xc44427834d0766 0xc444278ba71412 0x21541a0885f1746 0x17645758853109a) (w 0x21742fa850110b2 0xe9454942679732 0x99c350c85706ef 0xd042fa850110b2))) (q (q (w 0x2162133cb9910ba 0x176442b8aff173e 0x2e6c26b89e30a12 0x2144426826710ce) (w 0x167c2fa885b1032 0x215442e83410766 0x99e42f808f1732 0x1f6a0d7c1af0b39)) (q (w 0x214c5b0847b019a 0x137442a885f0bb2 0x206c08f86888a03 0x215c42e8341153e) (w 0x14061338b990a02 0x19c237ec46f08c5 0x27fe55887198c2a 0x117a549c3e90a85))))) (q (q (q (q (w 0x4743444b9f970e 0x2c6c11985b5059e 0xd045d0881b12d6 0x17644298aeb04ce) (w 0x215442e850110b2 0x2d8442942679732 0x142423785d910b2 0x18ac5cd8ab109ae)) (q (w 0xd0442f826710ce 0x23c5cc885510ba 0x14062a3857284cf 0xd1c344c6f10665) (w 0x151c35985730e5e 0x188c0d2860902d6 0x19442f986150c42 0x1e443a787711286))) (q (q (w 0x14d42e487390e76 0x1bc61f9858716ce 0x137442b83a50995 0xd9423786f109ae) (w 0x21642ec8853160e 0x217c42d881910a2 0x219442e83410766 0x151c304473984ce)) (q (w 0x19025d0c6151733 0x2e8e304861304a6 0x2cba5d2c0e11099 0x19443c5878d0f52) (w 0x149c070884d0516 0x1a8442f88650b0e 0xd9423784990fb6 0xd0439c85d910a6)))) (q (q (q (w 0x2e0a350c26710ba 0x214451884dd0de2 0x21941d9885b1032 0x1ce642a852510be) (w 0x1dbc38d86fd10a9 0x21942c385730e9a 0x214c1a68adb10be 0x149439c88590bb2)) (q (w 0x2e8c2a3885f0682 0x215442e82670cca 0x28c437846fd8d42 0x176442c885315d6) (w 0xe9426584d709ee 0x214435086fd10ae 0xecc42f885b1032 0x99c432885d0682))) (q (q (w 0x1e340f6876a8d43 0x24dc3af878b0b96 0x1cfc30a87930c96 0x21442a3854f0c12) (w 0x167c2fa885b1032 0x172e1f9885f0b0e 0x1cc429a84d70cf1 0x25443a386150f4a)) (q (w 0x147c42f85870ae6 0x33c25946fd87e6 0x99c2ec83650e73 0xa5c0a3831e8ed7) (w 0x1e343d48b90926f 0x149c237864b0f16 0x18542ec885306ca 0x23c3b589b90cf2)))))) (q (q (q (q (q (w 0x99c432858710ba 0x1dae350886710be 0x1bf23c5c3a514c5 0x1764429834d0b96) (w 0xecc42f808f1462 0x1e2c42a885710ca 0x1e1a2e5c85d10ce 0x21942c3864b16be)) (q (w 0xd3430a8b8710aa 0x17644dc88530cf2 0x215457f85cb10b2 0x219c3c588570ed6) (w 0xd0442f808f0d42 0x1d82133c26710ba 0x24f432545cb83da 0x1d8624b83648d43))) (q (q (w 0x1a123b5c1571715 0x29ec199478b9292 0x25262488b9c8f53 0x219c4a8c4dd16c1) (w 0x2ac4237844d1736 0x23c42e85d910a6 0x1972531c62d10be 0x1cec3944a7b894a)) (q (w 0x216453188548e53 0x298c54d8ab094c7 0x18b419d885d1292 0x1134265494984ce) (w 0x1352531c5b31562 0x2dc43424b2f824a 0x2524531885696bf 0x99c316860910ba)))) (q (q (q (w 0x17644a888529293 0x25245ce88551462 0x18c4433844f10be 0x277442f4a6384ce) (w 0x2d864ac885e93bb 0xd3448f87051285 0x214c1b288551462 0x215c265838f0752)) (q (w 0x217c4a4886514c6 0x99c229844f0c2a 0x1c142a088588e0b 0x1c161338453089e) (w 0x137437885c716cd 0x132c1f9858710ae 0x216c40c88510b66 0x123c42c85d910a6))) (q (q (w 0x182442f894910ca 0x113433c886708de 0x1bc6047870504ce 0x1d343b7871b08c5) (w 0xd34531c5870ae6 0x151c42f85d910a6 0x1bc442a846f0c12 0x1bc6382894910ca)) (q (w 0x254642a8a3112a1 0x213a531ca6310bd 0x3344f9884d0622 0xf7403681430196) (w 0x12043ed854507d2 0x1a144a8885914c6 0x1c243a6876f0f56 0x161c2b9874b0f1a))))) (q (q (q (q (w 0x219442f8855069a 0x216451886fc8e13 0x1c2443386790a0a 0x18242a3860d10ca) (w 0x17644298855069a 0xfcc29a46fd90be 0x135c27a88591462 0x1cc437e88570996)) (q (w 0xd342b987470f4a 0x214c1b288550b0e 0x217c04785d90b66 0x151c4a4886504ce) (w 0x1bc637887050c12 0x2c1c575848f06c9 0x99c37885d90dfb 0x25ac119893a84cf))) (q (q (w 0x1c165af82ba8de3 0x217a384c0e11275 0xa5c5b147478ed2 0x4844b5474b94ae) (w 0x254628286789293 0x13744f9c67910cd 0x2c8c25e4a5789ae 0x2c1e0808a638d0a)) (q (w 0x150c591c44d0a89 0x2d8e4dc867896bf 0x247a5b3c34d07b1 0xd842364b71869a) (w 0x99e2eb826686c3 0x2c42184b8b954e 0xf2423485449723 0x2e2c1a084f71722)))) (q (q (q (w 0x99a5cec26710ba 0x2e445ce854108d2 0x2e7a5c5c2671716 0x1d1c3a6876f0e36) (w 0x10a442a8aeb069a 0x217c2058b9d1716 0x99c2a385d910a6 0x13444a486848e8f)) (q (w 0x1cec3d68b9109ee 0x2bac1a6845f0e3a 0x1e64237844710aa 0x1d1c4328ab11726) (w 0x102c42e86050b66 0x1764429885f04ce 0x1c764d086848c0b 0x117a39dc4ab0fb5))) (q (q (w 0x2b6c1a0474793b6 0x1dbe2348ada8e9b 0xb1c42786f1057d 0x1e6607c81bf0432) (w 0x9e23d6c4f70a81 0x250c4328657004e 0x117c38a87a50f0e 0x174442687ad08de)) (q (w 0x117a38ac615069a 0x1eb423787a59456 0x4c3cc860b0e2a 0x13dc2dc84d100b2) (w 0x2bac1a0834d074a 0x10a4212842f10aa 0x23c42e881b1716 0x214c42f82670816))))))) (q (q (q (q (q (q (w 0x249a302c6050bb2 0x8238ac3e90806 0x5a42a94021835a 0x8f60b3823c835b) (w 0x18e20cbc163032d 0x15a431e45538ad2 0x18f62b4863e8c73 0x8ea2abc1690aad)) (q (w 0x5940ed423b82ce 0x7760b281dc83b7 0x66a0efc16503bd 0x59c11f419b82c6) (w 0x18ee2b4863a847f 0x25e211cc1670471 0x15a4320463f8ad2 0x17562b385d48c83))) (q (q (w 0x25f22cec5650b39 0x214541479982ce 0x206e2b48a5a8f5b 0x2cb24bcc1691585) (w 0x114c562497d8ad2 0x7260ae81c89343 0xd5a313c5610c4d 0xca41d04357864e)) (q (w 0xe7e194839e8743 0x18a22cac55d0b29 0x158431246298ac2 0x89e0af82268c4b) (w 0x61a112c15f0449 0xcac20e418782b6 0x107e195841e883b 0xd520e3c15d038d)))) (q (q (q (w 0x5842a64355864e 0x152e0b0854a8a9b 0x2ce22a7c1610a9d 0xc344bb49db8a3e) (w 0x25d6187897492ef 0x15024b9c15f12e5 0x14841bf4a5b8a0e 0x2a0e1948b2686ff)) (q (w 0x2cc2561c51f16ad 0x147c59d4ac58656 0x2cb61958b36964f 0x12346c68d0009) (w 0x1a7c05340058d1e 0x1a3e355816a814f 0x5aa34fc6ad02d5 0x1ac40b546ab8d5e))) (q (q (w 0x5ae359816a8d5b 0xcca357c6eb0665 0x1c0c1df43338dde 0x1ac63d78684877f) (w 0xefa342c7ab0d09 0x1e3435143bf8f36 0x1a9637386a48d47 0x29a353c6e70d4d)) (q (w 0x1e4c39f40a78dce 0x1b9e3c986f48d67 0x1af235bc7930d6d 0x1e5434f46bd8f26) (w 0x1abe3ca86ae8d3f 0x1aea375c7850e81 0x1e1435546bb8f0a 0x1bb63c286ec8d57))))) (q (q (q (q (w 0xcca356c7650d59 0x1cbc34e43338eca 0x1aa639786a88d3b 0x1a32377c72f0df1) (w 0x1cbc344468d8e5e 0x1636c80048d13 0x4a0b1c1630025 0x5a4009417182e2)) (q (w 0x5960b2801282d3 0x4a0b3c1670025 0x20ec009416f82de 0x1bd642180128db3) (w 0x4a37cc7f90025 0x20fc0094703908e 0x4e3db80128e5f 0x5fa005c00b02fd))) (q (q (w 0x440bf400f801e 0x5fe196854c8023 0x153a2a5c32d0a95 0x156c0bf454d865a) (w 0x152e2ad854a82ff 0x155a2a6c55b0a99 0x158c4bc454f8ac6 0x1cfe225897c8aaf)) (q (w 0x17523a0c5691341 0x148c39047658796 0x1e160af8b2c8e43 0x1e3623e84730d11) (w 0x18123a3c7471285 0xe5c5b346058bae 0x18223cac8530f27 0x1e6e30281ad16ea)))) (q (q (q (w 0x1e6a3d5c4470a81 0x1e6e42e8341154e 0x2da23d7c7230e0d 0x9cc3cc47b78202) (w 0x19bc18a864c8ff3 0x28bc4f487870bde 0x20ee3428b51128a 0x20fe30281ad0c11)) (q (w 0x10c2421c0b70c15 0xcec0d688430ede 0x1dbe302879b107e 0x20fe007800b02cd) (w 0x210e30488430861 0x211e4a2878714bd 0x1e524bcc2d7063d 0x142c2a183e907fa))) (q (q (w 0x267c36887b70ff6 0x2d423cac68516a2 0xe5c592497d8e46 0x2a9e56d879a9343) (w 0x178a592c37112a5 0x2cc62a18b2d87fa 0x2b361fe8acd16c1 0x21745d185091661)) (q (w 0x18143cd833b035a 0x2ce65208942966f 0x16362c6858f12a5 0x50c2c7c02501c9) (w 0xe742e285a49677 0xd243448ac502d6 0x68413f81850ae2 0x2de41378463081a)))))) (q (q (q (q (q (w 0x1b34119884d08c2 0x1ac4427875716de 0x1f6c3ca8b5112ca 0x125c255885515fe) (w 0x8643788aa708de 0x2064428885b0c26 0x1e6c1d9885f035a 0x219c302886110ae)) (q (w 0x9be3b78b370c56 0x142c13fcb7f0ce1 0x1640ef439d89ae 0xb2c16481790ae3) (w 0x1e564dc87410c82 0x2cde2a1885d12d6 0xb2c5abc1f303bd 0x3405a8b67859e))) (q (q (w 0x125c218896b16d3 0x18145968aa7166e 0x9bc303879b0676 0x251436d4b2d8ede) (w 0x1e5642e8794966f 0x12f25bac34307cd 0x1c8c498c6711262 0x2dfe4a28b510f2e)) (q (w 0x16a25c5c9630be1 0x19bc2608b9d856a 0x2d443cb87230eae 0x1a5c2f84b9f928a) (w 0x2ea616c899b174f 0x181c19d86050f29 0x2194566826f0a86 0x1854553846f165a)))) (q (q (q (w 0x1e563cd88570ede 0x1e5c4a2846915fd 0x21744dc8867073a 0x2b343ca884f0a86) (w 0x185442b879b10ca 0x11bc596876f04de 0x2dbc230439d954e 0x215457f876f92ca)) (q (w 0x2a9c237839d092e 0x9be137840b165a 0x13421cec3c10a85 0x2a9e0908795874e) (w 0x1e6c27b86051661 0xe9c5ab426f84de 0x25ac26882cf0596 0x2c423cdc9490de2))) (q (q (w 0x112c30949498892 0x3e40a14b118c16 0xf6c25f806d165b 0x1d6c3868b318e52) (w 0xfa44298397141a 0x2cc23adc5450bba 0xe5c3428965133e 0x2d5e2ee88529663)) (q (w 0x215c26b875b10c1 0x214a3adc54710ce 0x2eae2938aff06c2 0x11244a488570eb6) (w 0x1d6e22684f50a0a 0x18345d6c44f0a81 0x21741a0875b0de2 0x71a5d7c60504de))))) (q (q (q (q (w 0x28344334bb18206 0x29b42d285bb12a2 0x2eb41cb85470d0a 0xf545948857175e) (w 0x21741a0875b10c2 0x1a125d7c60504de 0x2ece4308a0d14da 0x2ebe1378baf16ad)) (q (w 0x2ebc304875b1759 0x181442e834104de 0x1b045d88686975f 0x7a41de86891056) (w 0x1304022834f068a 0xf642d285ab0976 0x267c536872907b6 0x214442d868512ca))) (q (q (w 0x2eba5d8c3971032 0x21741a0875b0f56 0x17523d5c60504de 0x2ed633e8baf83fe) (w 0x2ca442b495192a2 0x214c57585270846 0x18143ad87ab0bba 0x1d6e42e834104de)) (q (w 0xb44510810b0595 0x1e7c30686150cde 0x2ecc53686f112d6 0x218443385bd141a) (w 0x2ede17586908f57 0x2ee648e8a210641 0x40433989ab097d 0x5a25ddc2e309c6)))) (q (q (q (w 0x17b25dec0dd01ae 0x102c5cc4bbf92c6 0x2f0656d875a9733 0x2e8c3aa85470b49) (w 0x1a6c339840b0f2e 0x217426b850b1442 0x16f45e1c6650676 0x28345d0866c978b)) (q (w 0x2e862de875713d2 0xf7c1f8834f1589 0x1b45d0870707b6 0x102c07c80ff0286) (w 0x206442d84bb097e 0x2dc2184707872e 0x6fc30a8b730c12 0x16a4339866d0a8e))) (q (q (w 0x269c5368797141a 0x21543838b738e4e 0x16f425a83b30676 0x142c3fd84d7072e) (w 0x2b4c3528b8e9743 0x2134512875d0516 0x9407080d9141a 0x3fc5d181430a8e)) (q (w 0x12ec25f840b01f2 0x2064428885b10ba 0x219433283b30676 0x2e8424b8bc28d4b) (w 0xe5c2de8bc10eb6 0x218413785dd10a6 0x151c3d5475d8c0a 0x12c406384311746))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c19d860510ba 0x1c1c43047ab8cca 0xcec42a8b7309c6 0x138c3ad84b50766) (w 0x9bc2ee8853072e 0x1c1e30288610b7a 0x19ca5b9c4e30d49 0x2dcc4d3879705da)) (q (w 0x1c1c24b84990fb6 0x16f45e0846f09c6 0x9bc2ee8853072e 0x1c1e30288610eb6) (w 0x4f405482590185 0x3744264b738272 0x41c4278a250622 0x12ac5b9810b0212))) (q (q (w 0x2e8606f8a24971f 0x12645b98109020e 0xf345c787ab1787 0x1d7438387fb0a86) (w 0x21842ee8853072e 0x12d43ad833b04de 0xf6a383c6051782 0x142c58e471d8e3a)) (q (w 0x1eae02a81de8ebb 0x2c0c07c81bf15e1 0x1d5459584bf0b52 0x1e843cb86e5134e) (w 0x1f6c17681470ce6 0x213c2718bc50956 0x1d5643085bd1776 0x31c2a384311745)))) (q (q (q (w 0xcec42e84b11766 0x199430284b50eb6 0xc82581c7071782 0x24741768147174e) (w 0x16f42a183e9080a 0x1d54581873b10c2 0x18143838bc10eb6 0x1f6c4be86a48e77)) (q (w 0x138c39d84970932 0x1c1c430839708de 0x1a96302875b1782 0x213c48e81511751) (w 0x12ac3ed8b730216 0x2f0c58147078f72 0x1d742a183cd0e0e 0x1a943fd850b1526))) (q (q (w 0x16f45e0875b0676 0x1a963028861072e 0x2d5a383cb370645 0x25ca352c26f0d4a) (w 0x2c512473b834a 0x18323aac00f0022 0x2cde10c8b038816 0x2f025c7c0cd1275)) (q (w 0x1d6c5c7833b0962 0x2e3c4b08b9a971f 0x11825c7c75b0a12 0x640378345158a) (w 0x1c345b783db07b2 0x1ee44298965072e 0x216c1f4840507fa 0x11bc43083b31032))))) (q (q (q (q (w 0x181456d854300df 0x2e3c42a875b0a12 0x252a5c7c6a510ce 0x12643ed8ba50516) (w 0x2d8c30a8adb08de 0x1c24432885d0796 0x1d6c3528867171e 0x219c3ad85090a86)) (q (w 0xf2c5ca4ba58d4a 0x14245c78ba51736 0x1a963ad86a510ce 0x2b625c7c1c312a5) (w 0x16f45ac4ad98432 0x18143cd4b5990c2 0x28243b7460589ee 0x1d6c35288570c0a))) (q (q (w 0x1e6e2de8b8a8c0b 0x102c214860510a9 0x215c27b83c10996 0x273a302c75b0d4a) (w 0x150a504c61505a2 0x1d6c352885709ee 0x4343fd46058c0a 0x2e2e20584ce8d4b)) (q (w 0x2d5a5d2c3c10995 0x2baa5d3c8570a4e 0x46c5d04ba98bba 0x10a454f84cb074e) (w 0x18145d384f71752 0x2512137c26f0eb6 0x1c5432686fd0626 0x1e7451789330be6)))) (q (q (q (w 0x288433887970f3e 0x185c224850709ae 0x1414433826f10c6 0x161c1f4885d0682) (w 0x27a4338431390be 0x1c41a883dc8c0b 0x1bf61a183d880e3 0xd02189c31310c9)) (q (w 0xc7a38ac85d1646 0x26ac25e475b8dca 0x2c8e50784608f3f 0x12ea189c3130e29) (w 0x16f41cb866d1356 0x175c2ee886110a6 0x19b450383d88e2b 0x2182503c5bd072e))) (q (q (w 0xd0c5038ba78bae 0x21541b0846d10a6 0x219c26b8715082a 0x215c224844d07d2) (w 0x218c432861709ea 0xd04282886704de 0x19c21b0c31310ba 0xd842a24a078d96)) (q (w 0xd8642e8341089a 0xd845d4cbab10ad 0x13d4224844d0626 0x2ac2189c85d0682) (w 0x21741a08453089a 0x1ca43b843618626 0x16f41cb85ed0976 0x175c2ee886110a6)))))) (q (q (q (q (q (w 0x2eae20a83e909ae 0x1a6e2de83970d35 0x11b25d5cbab10cd 0x16145d588550afa) (w 0x11341b086590a8a 0x215c22984490a0a 0x218c42e834109ea 0x2e4a1b0c31304de)) (q (w 0x11341b08aff1752 0xd04229844909ea 0x19c2189c31310ba 0xd8617181010f3e) (w 0x15f63d086e50649 0x19c43db85fb0979 0x1ede2fd86708f3f 0x2dfc52782190c01))) (q (q (w 0x35c5124b7f96a2 0x11b25d5c0dd1753 0xc4c2a046fd8dfa 0x2f0e2ee885e9783) (w 0x2f1633c85bb0bd9 0x185c38d8867145e 0x161c1a6874708be 0x1e1c4ec8460978f)) (q (w 0x2f1c4294bc98c9e 0x2b7c2eb85d910be 0x219c33e867903fe 0xfa414b8bc90c2e) (w 0x113c23783130a86 0x215420a84a30fb6 0x218c42e8341091e 0xa5c58f4adf84de)))) (q (q (q (w 0x2f2e20a876e9793 0x2b7e5e08adf10c9 0x1d425e6c6150bf9 0x175c42f47518d12) (w 0x46c06e8a24979f 0x174442684cb00b6 0xd045e08447099e 0x2b7c42b831310ba)) (q (w 0x2f4609084d08ba3 0x2f4e5c080ad1449 0x2f5626584cf00b6 0x2f5e30b85d716c1) (w 0x374426822316f9 0x46c0908a25109e 0x1f6c26584cf00b6 0x17445e084470946))) (q (q (w 0x21741a08adf10ae 0x9bc43188650626 0x2bac1f085428ba3 0x123c2238aff0996) (w 0x21741a085d10a82 0x138c1b043138626 0x17242e3895286c3 0xa5c16c89ce8ba3)) (q (w 0x2df62de85ec95bf 0xd0418984a11781 0x2ed433c4bc190ba 0x132a5edc63517b3) (w 0x11941ec840b071e 0x26d44b289d70e1a 0x2f7e30a865c97bb 0x24ba5f0c61513d5))))) (q (q (q (q (w 0x4043cf4be385b2 0x1a5c2f9479f89c6 0x2c125f3c32317cb 0x269634182ed134a) (w 0x27ca582cbe50641 0x2f024f9c6150c2e 0x96c31c4be595b6 0x217c1a6874697d3)) (q (w 0x1c5630b84150e2a 0x1e244f48a210ce1 0x19942eb885f1286 0x219426b850b0c2e) (w 0xa5c327474790c6 0x16f4336879d1266 0x12643ed874710c2 0x11bc429871510aa))) (q (q (w 0x135c43288630c2e 0x2fae15587248e8f 0x3e4078c0f10271 0x21841cb8b230982) (w 0x138c42f87fb0bae 0x2b7420a8715178e 0xfa4237886510aa 0x1d1c3848543079a)) (q (w 0x154c431885710a6 0x9bc5e0833b0cca 0xf2c537471597ca 0x1c5443385090a86) (w 0x2f0419d826f10ba 0xd845bf884e8e2b 0x142c3fd84d70c2e 0x12645e487da86c3)))) (q (q (q (w 0xd8420a88550e8f 0x175c037436188de 0x2f042378acd10aa 0x185c23785430e8e) (w 0x9bc4318bc106c2 0x2fa433f406f90ca 0x14244b043618cf2 0xcec42e8a6f1782)) (q (w 0x219c5e0850904de 0x2f9442b871500de 0x19f40478bae80df 0xd0431884d714ae) (w 0xfcc431878b10ba 0xd3c0228ac48e2b 0x2ec42d5891f07b6 0xfcc40c885b072e))) (q (q (w 0x25943868b510eae 0x1d0c4b0c17f174e 0x14d42c884d90d12 0x2594499899d0c96) (w 0x214442d8855136a 0x15ac42983f310ca 0x1abc37b8356959b 0x247c1ed85910032)) (q (w 0x2594499870d0c96 0x216c26c83f3136a 0x2d842b583b310a2 0x215c1cb845710ca) (w 0xd5c198841e9647 0x28c00286fb0e26 0x12ec25f80190086 0x1cc450589a7123e))))))) (q (q (q (q (q (q (w 0xe5c59185350e42 0x1c541f9881910a2 0x21945b0856b10ae 0x2d845668ba708ae) (w 0x215c38a83b310ca 0x1b41ed433190a6 0x82448e83970136 0x17341e585f110c2)) (q (w 0x14d452b85bb07a6 0x2514386899d0ece 0x18541e9c3f312ca 0x215c42987150662) (w 0x1c5642e87548663 0x219a20fc7a9083d 0x2d5433f43318662 0xd345e7475589ae))) (q (q (w 0x2b365e588548f53 0x247c1abc01906ad 0xaf2591c3f307b6 0x5ac42782d103c6) (w 0x185430d8b190cfa 0x2d5626b881910b6 0x2d545bfc4b70bf9 0x2c8c1cb84b90a96)) (q (w 0x1abc34486f70e86 0x17c42c385930b22 0x136c428885b0bda 0x1ac434c83f309b2) (w 0x259438689b50556 0x252a5aac9450ece 0x2d542dd89f30e96 0x216426b845710ca)))) (q (q (q (w 0x1e2a5d8cacd10a6 0x21645d88bc787e6 0x2164198886710a6 0x1d2c18f433190ae) (w 0x135c432867f05a2 0x1d2c2dd8b548e97 0x14bc43286b10dca 0x1d2e43284791462)) (q (w 0x10c00c80050df5 0x247c1ed8b230836 0x1bee1f984bb097e 0xd025aac0cf0fb5) (w 0x28c25d8c50f0a22 0x2fa64328bc98f4e 0x2c8c48f856d0bd9 0x1d5c38687670b4a))) (q (q (w 0x2fb65a88965128a 0xcc642c8be90661 0x2fa642c846f178d 0x2bd25f7c397174d) (w 0x130257ac361089a 0x1bdc1ab42b7856e 0x14b435783db07b2 0x5543ed4bf1890e)) (q (w 0x2fd60aa831e97e7 0x164c2f981a50c99 0x19342c3854a97ef 0x5ac12182490bfe) (w 0x171c344874317ee 0x120c33686710b92 0x24cc4f48a2f090e 0x2d443428bc70556))))) (q (q (q (q (w 0x2fe61f98617136a 0x2fe45fdc5bd0cd9 0x2d444f484dd0c2e 0x105425b8bf097f3) (w 0x186c14785fd1296 0x1a243a1816b0a96 0x161c2c985910416 0x1c341f985ed0be2)) (q (w 0x28bc4da82ab12ca 0x2ff626c84db0d0a 0x12d429583d50661 0x214440c886517f2) (w 0x102c2364bff90b6 0x12ec601c3431803 0x2f245e34c05923e 0x1d2c4334c0790ca))) (q (q (w 0x216c428881917f2 0x2ff23a5cc0710ca 0xcdc2fa83610b76 0x219c60384d717fe) (w 0x214440c886517f2 0x67c0b54bf990b6 0x250c2ba85f30c36 0x2c8c2e085870a92)) (q (w 0x24cc54783f317da 0x2c8e3428a2f136a 0x2c8c5f6c41508c1 0x1bdc3a58bf9072e) (w 0x136c26c86af0d12 0x2dbc5ff8369180e 0x214442d89650e1a 0x10d23a5c8651032)))) (q (q (q (w 0x2d52591c46d0162 0xd5c1ec4b5582aa 0x1c2c4da435787b6 0xd3c231470b869a) (w 0x217c5f78bf097f3 0x1c3451785ed0b0e 0x14b423c89650d0a 0x136426d885110b6)) (q (w 0x40c1134bf18b76 0x5ac0f182bd0572 0xc7c190828f050e 0x67435886e50d32) (w 0xc0417f884f0e2a 0x2fc433f875505a2 0x137c3fd84d71032 0x1d2c29784dd10ce))) (q (q (w 0x121c19986c50d12 0x136c428885b10ca 0xd5a113cc0709b2 0xfcc22b885f17de) (w 0x214442d86af0dee 0x194412586268d8b 0x1b142c3894317df 0xcc41b483330efe)) (q (w 0x26d44b289330e1a 0x21941ea885110b6 0x136426d84b50a56 0x89c3a58c0709ba) (w 0x18c421186088663 0x2fbe5f7864a8d8b 0x2fc622f84b7123d 0x1a243a1896110bd)))))) (q (q (q (q (q (w 0xd141a6885110b6 0x25944eb870d17e2 0x215426c84db136a 0x89c3a58c070662) (w 0xcc6319860a844f 0x18ce1dc83b707b1 0x1bb43a5c34508c5 0x133a4b0c4f30e5a)) (q (w 0x2c45124bf1821a 0x133c268805700f2 0x7ac33740798286 0x9040b585c90be2) (w 0x1a243a1854b0bfe 0x2c7c5fb864b0b22 0x26d449982ab0c2e 0x1a145178b5113d2))) (q (q (w 0x17b4333864a97fb 0x301e18d8b1e97ff 0x78c0b5897b038d 0x5fc5d985a70736) (w 0x21842de85f1180e 0x1d5c40c885b179e 0x1a145178b5113d2 0x1a2435f85870e86)) (q (w 0x2ffc2c985910dda 0x214442d84e909ca 0x1a1451789b51266 0xfcc4b2899d0a76) (w 0x2f3e18d85f092f7 0x53c4b08bff877a 0x30261f9885110b6 0x214442d814f12c1)))) (q (q (q (w 0x302e17f871492c3 0xedc2d285f708c1 0x30244a58961077a 0x2d443ab89b513ae) (w 0x267429d8685145e 0x13ca4b0c3f312ca 0x2ffc279c6ed0e5a 0x214442d872d829e)) (q (w 0x216c0a784f297ff 0x102c3044c0990a2 0x16942a38c0d88c2 0x185460483bd076e) (w 0x218c3a58bff1296 0x217c2eb886112c2 0x2d443ab89b513ae 0x267429d8685145e))) (q (q (w 0x28c44bd83f312ca 0x2586113886510aa 0x25844bdc34d08c5 0x26d44eb8a3110aa) (w 0x258421e846092c3 0x215451889b513ae 0x17f4052841c92c3 0x11c1d04bff8bfe)) (q (w 0x2fc2023c3dd07b2 0x13b43fd84d70852 0x16f460385f08743 0xfcc29d894317fa) (w 0x13941d088630c2e 0x2064428885b09d2 0x2584113885710ca 0x25944ce89b51266))))) (q (q (q (q (w 0x1cb25f8c685145e 0x216c4a5864b0b22 0x28bc4da893310a2 0x25944ce853b0d0a) (w 0x161c37783568e5b 0x13cc1db820b02d6 0x17c42c98591029e 0x186c4f985bb0bda)) (q (w 0x2064428885b0e5a 0x1a14517870d09ae 0x25944ce83f30a76 0xd842dd8bce86af) (w 0x14ec1ab8439149a 0x135c43285f507e6 0x26d4499896108ae 0x1a145178965133a))) (q (q (w 0xd5e1138bf110ce 0x132c267805b147d 0x135c1ab88630852 0x1e9c113885712c2) (w 0x172a113c96110ca 0xd5e2f685f3077a 0xedc2d245cb8b0e 0x10a45ea43bd877a)) (q (w 0x1cb634887528ddf 0x1472113c227178d 0x11b208aca8b022a 0x262429b451d86ba) (w 0x4524b0c6710ea7 0x99c1d68335066e 0x7cc0ed41158852 0x21945e4822683b7)))) (q (q (q (w 0x27ce30b8bfa844f 0x293609283ad09a1 0xb2a5e4c0251449 0x2e5a5e7c60d0cea) (w 0x8ea5cbc6410c7e 0xb3c1668bd584a2 0x2ff610c826a97e3 0xb32603c971059d)) (q (w 0x303e0ec8c098226 0x10ca608c6db0645 0xddc609c4d1016a 0x305619d84f7074a) (w 0x19ba60bcbd710c9 0x1e3434885c705c2 0x152c10f87430e8a 0xd3422d85fd0c02))) (q (q (w 0x11bc5b283d917ee 0x185c40c885110b6 0x27a43868a2f182e 0x259434282ab1266) (w 0x132c1c789b516a2 0x21642cf886510aa 0x2d6c33842e1844e 0x13ec3fd82e3182f)) (q (w 0x2164432861709ae 0x21744c14c19844e 0x10cc05a822710b2 0xc4c19b8c1905c2) (w 0x218c1138859182a 0xf5403742e190ce 0x2164579822710b2 0xacc3384c19844e)))))))) (q (q (q (q (q (q (q (w 0x1c8c4f48601097a 0x135c4da8b510556 0xb8442b84151832 0x219c431861710aa) (w 0x103c23042b390ca 0xcec21984ca85c3 0x260c5e083c10222 0xb8c3fd8af30a86)) (q (w 0x185c42e85bd0cde 0x2d444f4886510c6 0x3066113885910c2 0x306426b84fb04fd) (w 0x218c30b822710b2 0x9fe5a889e910ca 0x10541cb85bd173d 0xacc430827f10ae))) (q (q (w 0x219c431861710aa 0x25da13fc84f10ca 0x9ba159c20d052a 0x89c42c8b9f95e6) (w 0x217c1a689dc9833 0x1d0c2a685d71837 0x19c42e386210d12 0x167c5a889e90ce6)) (q (w 0x13ec3fd82e316b2 0x214442d8c1909ae 0x213c42a886710ca 0x9fc13783690bea) (w 0x1e3260cc22710b2 0x102c22f84bb0722 0x151c2a687431746 0x175c42f8c1b069a)))) (q (q (q (w 0x214442d885d0b3e 0xcdc2fa885510ca 0x89c42c827f04de 0x26d44eb8c1910ae) (w 0x12fa60dcb510e46 0x2d641cb85bd173a 0x213c4338c1b10c2 0x1d5c3918c1910ae)) (q (w 0x135c5794b9d96a2 0x216413f826f173a 0xd3422f427f844e 0x13440918432973b) (w 0x13dc2a183c10996 0xf540378bc10676 0x1be13f822710b2 0x11bc4f98bd710c1))) (q (q (w 0x219c579854509ae 0x2da25ebcb5113d2 0x1e341704b69816e 0xbbc2e3816b0ba2) (w 0x19c433687fb03de 0x2fdc57984d709f6 0x214442d8bd707d2 0x24cc4eb88551032)) (q (w 0x28bc5a889e9136a 0x219c43186170d0a 0x135c49842e186d2 0x1054300821915e6) (w 0x216403782e110ae 0xaac13f8855044e 0x2d444f48723136a 0x219443388630c2e))))) (q (q (q (q (w 0x89c42c8b9f00df 0x1fec510893684ff 0x175c4bd885e85c3 0x12a417087da9263) (w 0x1ac437288650a8a 0x9fc27d806f04de 0x2ee2170c22710b2 0x101c3dc87fb0296)) (q (w 0x9bc35886e505c2 0x216413f84fb00de 0x1acc0bf42e1844e 0xbac1cb868f1766) (w 0x17442eb867310c2 0x164c311862110be 0xa5c328894b0b0e 0x216c23784a90fb6))) (q (q (w 0x219c432881910a2 0x2d444f489b51266 0x216413783690bea 0x16f4430417f844e) (w 0x217c2f885d705d7 0xfa42038927123a 0x21940bf8545126f 0x9bc3428a2f10ce)) (q (w 0x9fc26b822710b2 0x1be170885700de 0x5aa0bfc93704dd 0x83418e427f8416) (w 0x188c31085d1052a 0x17b2170c6730ce2 0x1d1a49bc3ed0b8e 0x1bc2a0874788de)))) (q (q (q (w 0x219c431822710b2 0x288460b4b9f90ca 0x21645cf84d709f6 0x219c4318617044e) (w 0xde45914bb990ca 0xd745914bd7866e 0x2f5c2a24bf7866e 0x28842858313182f)) (q (w 0x2d443a389e90ce2 0x185c5dc8b9f09ae 0x1bc433886510c6 0x5fa189c22710b2) (w 0x219c432854512c6 0x1bc189826f092a 0x1802037c22710b2 0xcec1b0417f8816))) (q (q (w 0x2bcc2a18bc10796 0xd3e1a78a828627 0x3f4230846508e6 0x275c39184bd0976) (w 0x216c20a89b516a2 0x1d1e1b488651032 0x1d1c42a8495182d 0x143427c87fb10ae)) (q (w 0x217418984d71372 0x218c113885900de 0xec61d884d08627 0x2ca4219800d016a) (w 0x18541688b148e8f 0x175c493885e92c7 0xfa42038b3110c2 0x215c26b88650a8a)))))) (q (q (q (q (q (w 0xc4c1378af309f2 0x28bc037822710b2 0x275c49849278d0a 0x3fc5624931936a) (w 0x2cc45fc84bf07da 0x24c443083971342 0x249c237849510aa 0x26d45a889d70e46)) (q (w 0x135c1b4881910b6 0x13e442b850d0ff6 0x2164189826f15e6 0x9e2037c06f044e) (w 0x2a406242278466 0xbec38a40c581ee 0x252c3b6831e8627 0x249e34887828edb))) (q (q (w 0x175c42f834d17b9 0x2dda541c85907e6 0xf7403681430196 0x1f6c2eb885f069a) (w 0x2f1c342847b133e 0x216454184d707e6 0x1aac35f81c89507 0x10ac1d68ba09663)) (q (w 0x2dda5cfc4cf09a2 0x14e25cfcb9f01be 0x2f761f98bb9929a 0x2a0c42a8b9f09ae) (w 0x54c3dc4bf990b2 0x50c51f87db00e6 0x2dda60cc8551316 0x11bc60c84c51702)))) (q (q (q (w 0x2e7c26b8bf9178e 0x2a0e42c8a8310aa 0x2e7e02386ff1055 0x2dc423b834d076e) (w 0x14e25fcc44107e6 0x25944ce83f3029e 0x307628187fb1837 0x1652541ca8310ad)) (q (w 0x139427487518ea2 0x14e429d81a706ea 0x28bc4ce85ed0be2 0xfcc2de868512ca) (w 0x190c428885b0ad6 0x307e433886100de 0x1e2610c6670b49 0x9ec5ef4079821a))) (q (q (w 0x30842fe4bdf8ce2 0x133c268840b071e 0x308627687fb021a 0x3084611c3f30a71) (w 0x25941558757133a 0x217c2a489b516a2 0x219c4308857183e 0x14e44c48672983f)) (q (w 0x218a4c4c4ed05c6 0x307e5418859183e 0x50c05880571791 0x2f2608684cf09a2) (w 0x2f24610c14f0ff5 0x309603683dc9793 0x307a613c06d0285 0x2f2642c88571792))))) (q (q (q (q (w 0x1344205838f14c1 0x309c1ed4a61899e 0x215c60fc4d1071e 0x69c1ba89529853) (w 0x19fc2dd85ed0be2 0xaec16882df05b6 0x13ac06e884d0446 0x2ddc086884f0ff6)) (q (w 0x110461480f90242 0x28bc4ce85390a76 0x1a144b286d1133e 0x2064428885b16a2) (w 0xb6e1f9885710c6 0xfcc60f810d1841 0x2f2416d8685133e 0x2cfa16dc85710b2))) (q (q (w 0x27a4517899d0b7a 0x21845a8868512ca 0xb7e43384d707e6 0x30640a1834d1849) (w 0x135c60e82de967f 0x215c42c8a8305b6 0xb7e20584ca85b7 0x124624d84910681)) (q (w 0x2a0e27284710a69 0xd025bbc223109d 0x2a825e4c4ad094a 0xf244924c1d88a6) (w 0x130c37e4925889a 0x304c26546fd871e 0x307e12a87149827 0x198431b82a30e29)))) (q (q (q (w 0x1f6c1ab85850cb2 0x14ec220847b08ee 0x1994428885b0a72 0x30a616c831e984b) (w 0x133a3a8c1a70ea1 0xb644cd41118222 0x6ac13a81969857 0x2f120cbc583004e)) (q (w 0x196a13ac5850ca6 0x1bca5e2c6370532 0xbec33f4c2d887a 0xbdc33e4c2f8b9e) (w 0xe3c6094c318c6e 0xb34059823a9867 0x16142f64c358592 0x30e62eb8554986f))) (q (q (w 0x30ee19b83831541 0x151261ec54105b5 0x13dc5e0885d1876 0x1bc16d8857187a) (w 0x30fe2f48672987b 0x310634786bd038d 0x30f4621c4f90a81 0x17f261ec2db10ae)) (q (w 0x304a622c9b50556 0x13dc2508a899512 0x125c42b885d1536 0xb6e16d806f187a) (w 0x217c61ec34d08c9 0x10544b28b6f0bae 0x1f6a623c86305b6 0x102c0678bd31692))))))) (q (q (q (q (q (w 0x14e459f80f9097a 0x1ca42eb885f07e6 0x25144b287310e1a 0x219c42c82db09ba) (w 0x1972624cc4710aa 0x96c31e4c4b8532 0x173c180867e989b 0x19f458b8c0a989f)) (q (w 0x2f1414e87149817 0x173c2f685850cc2 0x16645c64c518b76 0x30f620a8c3c971b) (w 0x5ac12186d50bfd 0x1f6c0aa820b063e 0x1614330827b0546 0x17c42f6884d0d12))) (q (q (w 0x216c2dd8c511682 0x1b560ce881910a2 0x12e435e81c90579 0x246c48f875f0732) (w 0x16141ab85ed068e 0xc8413d820b0cc2 0x136c428885b063e 0xb445aa83f309b2)) (q (w 0x1b543aa867f109e 0x185431b871507e6 0x313c61e88551816 0x136c26c84df0ff6) (w 0x199442c859f09ae 0x1d9c36d8c4900de 0x25945b7870d128a 0x1b444da82ab0d2a)))) (q (q (q (w 0x217c43182db16a2 0x2dbc61e43578bae 0x1b5643182db12ca 0x1d7e38a82a317e5) (w 0x1cc4605cb550a71 0xd5c36a885507e6 0x21642eb885f128a 0xcdc19d8bc086af)) (q (w 0x30f61f485448dab 0x31262ce81750c79 0xb6c25a8c1717c9 0xd5e1ab8c4710aa) (w 0xfcc2de85f713d5 0x13744d083971766 0x1614430886305b6 0x196430a8bfa97cb))) (q (q (w 0x1bc4a28797182f 0x2f9416d84dd10c2 0x2f961ab885910ce 0x311e17f83010e29) (w 0x135c26f87fb0cfe 0x10541b686fa98a3 0x16ec62889a1178e 0x16641f9891f0bda)) (q (w 0x1bc40c88510ad6 0x16145f28859072e 0x1ca438689450ece 0xb6c1ab886112ca) (w 0x106c00246fb90c6 0x1bcc42782b7038a 0x216c26d84d90eaa 0x16ec2d5881910a2))))) (q (q (w 0x30044d040058b4a 0xd441a38855000a 0x15242b98343069a 0xaac3ab86fb10be) (w 0x26d45a88729151e 0x21841cb886312ca 0x2f9442c82db06ae 0xdbc3a842b78b0a)) (q (w 0xfcc48f85f10bda 0x190c428885b0b76 0x6ac2c146fb8ad6 0x1bec48f834318a2) (w 0x1bee26c84db0cc2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2268364312648779157644852073799253228896760648434318901254),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,109962371203209),(17,109412682498185),(22,381132868086438622484051445136945460682762),(35,6775141880085588885621298107613254),(55,1116988371408379966),(56,100949106390483070995275783),(60,990912326222979217),(71,1094505017351143598),(83,15975249690491451768851),(98,65289816507438526236926088),(120,8117544759873340907660),(136,990912328638898323),(138,5111768930011970680768722793513099),(154,121508719665298),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,1666447868389384242),(195,1324087979945549830),(203,8560329705973257543854),(204,1035923583082487942),(205,1035927981128999046),(214,15705358563),(215,1049465172316979367),(227,1342104577746755594),(228,1342130966025822218),(237,851282595832750218),(238,1053944579064430763),(239,1053937981860438154),(266,11879694480),(267,14698537099),(274,11289668611578937106450),(275,1094477526137757862),(276,2312442300355490579888528234397714),(284,837769598330101906),(285,1089971177462849682),(286,1089973376486105234),(287,1089973376620322962),(307,1094503916161794222),(311,133605763907758),(314,111230510578571596191703120),(319,14905419600110645739554),(340,136351858475160),(341,3449203),(345,1441220608355950633),(347,599233407208230823405814407230),(351,3468267141473241481242),(365,8929007809693672398910),(367,120960977551443),(368,517282369375258673271751436169384034795554),(373,128654538416237),(393,9334903784443024359592),(408,1139544311555596466),(409,14794739153262386675778),(423,16617195862012337906097615703833329682),(426,12027664488512367419398),(427,73148683029272891891507262),(432,9335169527061367455956),(433,977398780709625990),(434,8486475169637500305608),(443,1058469622188753101),(447,3579064714900986708000),(462,123709823754443),(463,12175256455500821782538),(464,73450324183862592932683869),(472,70730278001249820706291850),(478,1630361895557636173),(479,126034501605920164077453324),(489,42041784782249263447417229186731466814),(497,972895731106586831),(526,12470404365078758055954),(527,2312442308819152052944432278290450),(584,1121521666105204940),(585,1026940026482163865),(590,119861130412127),(633,2515266406971510306941989988876316),(640,1612413468148555846),(651,1135030266232520860),(652,12986944728738331623441),(654,1040450275608510665),(677,194620672491619),(678,194621209395299),(679,16242262243),(681,1135043461982863572),(682,16242229475),(683,1859759),(696,1053937981860438171),(702,1715904447135481888),(710,20106703344301110340738612848971055138),(711,963870386017157263),(714,13282196222757367775272),(718,128108541313192),(726,130307229155533),(741,500916249595990120877827675837286534676546),(744,2535571101611267883558907536539682),(746,130307833036972),(770,1878069771875614780),(786,13724918087124272185396),(787,13724936101522781667380),(788,13724936103172250435636),(793,12322848430735546228806),(796,1117027414004367540),(797,1135043461982863540),(798,1135041812513849524),(799,1135043461982617785),(800,1135043461982617780),(834,28454928446),(835,14351864145614343323654),(836,14942313105852063088706),(837,963869287847886934),(838,14942159955973048975366),(839,14315123789751604543522),(840,15089887040847405711394),(841,309521584070567438007828676663),(842,3449143),(843,3023169),(844,3547451),(845,309517352055422027111600873532),(846,3318025),(847,14499591230488700059682),(848,1589837196700745816),(849,3449113),(850,120408201453596),(851,3547421),(852,3318049),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,28991799358),(857,3187043),(858,11745312907),(859,3186983),(861,3252519),(862,3186987),(865,3186995),(866,1139544311555875029),(867,3383607),(869,3121473),(870,3547447),(871,3383611),(872,3416379),(874,15101239470),(876,1035908187906162790),(882,3547457),(883,3187015),(884,2028448957264014187361744988487686),(885,3252579),(886,14647165200672710262850),(887,8966108532151884112046),(888,133602676686911),(889,15052993570294320398402),(890,1089951383434608754),(892,702641815480746012),(893,275400804167401914238557739471022037671796016446824522),(894,6774872043313680645406203807662159),(895,3187019),(897,1116972981198831736),(898,3468267142023601340442),(899,423372453591777312),(900,14429831231),(901,3800452665933491200062),(902,3514703),(903,3187027),(906,98967724851368),(908,1711502556964552764),(910,3468348217263261204494),(912,3579082729849184927758),(913,3416411),(916,3514715),(918,13318999609771288756258),(919,1053922586415644778),(924,9150593986187910349000),(925,2312442300053332916468614301057042),(927,136355885244595),(928,136355885326525),(931,599233709292125307270466224332),(932,3039591),(933,12617996333166656872521),(934,1026944424595849416),(936,2434149150677748508063339809095729),(937,14056855885013754511392),(938,76473265796096880548749403),(939,3416427),(940,264948790558054204299589271594),(941,1950092727538876448),(942,123708816728209),(943,75262458377061540641382433),(944,75264118786712700272099528),(946,130307833077932),(948,1612355193965133894),(949,932340789974671393),(950,6490997537323797552339409334370336),(951,423386749323591742),(953,3121523),(954,1117021357562339383),(955,3383667),(962,19109680895795185690677181221496520744),(965,3579091739248066953278),(966,122408203798455938494070850),(969,826976288808761382545797021775),(970,990912328303329419),(972,837771247731761298),(973,4612167955269932269616),(975,517286693199630297392364062807907637878813),(977,15101198425),(978,3468384250458863616062),(979,968369585517240409),(980,1058441575782801479),(981,1053937981860438159),(982,13892731023),(983,2842959),(987,114852565067372739238002739),(1004,684627416971264024),(1020,102266997989522),(1037,1117027414004408500),(1039,819735405792378934),(1041,837749804301860922),(1043,927821796849270862),(1045,14315123807345938333762),(1047,981864992377716826),(1049,1008886590141939808),(1051,125903880405126),(1053,37783396497499936804028478),(1055,8412526043962317013138),(1057,9003105606939157643476),(1059,4464575988282283245624),(1061,1135006073687965820),(1164,1094495120471548102),(1165,13429788191944845393964),(1166,11678122033),(1167,1504255607157899334),(1168,196819561537603),(1169,196819561537571),(1170,125359158403281),(1171,13761721467540317995042),(1172,3383655),(1173,1117019166458323040),(1174,9150621011629736509529),(1175,423372453860212768),(1176,71030811792683864261517374),(1177,3449209),(1178,3088705),(1179,1657393389329047629),(1180,1441204111319236625),(1181,12215238719),(1182,3088737),(1183,299612622926008835875686055961),(1184,299616551934922587820161171488),(1185,1693419988130259032),(1186,27716730942),(1187,1103507267595632840),(1188,133605831188693),(1189,4464634535077439062072),(1190,23690199102),(1191,3579091737048506679328),(1192,76473561155699288189870284),(1193,2028448957264014187371642338213922),(1194,3481959),(1195,1914086473058533414),(1196,4464634540025644253246),(1197,3121521),(1198,1058466873409683663),(1199,1026940026280878283),(1200,309520072249205632218914324512),(1201,1139534415480660029),(1202,28723363902),(1203,1116978477548412987),(1204,12483739711),(1205,12483674175),(1206,13577348622738778431536),(1207,1020099165956288421698665316384),(1208,1094477525801844870),(1209,282280554095039643588122443794),(1210,1396182408629731366),(1211,1441220604195176496),(1212,11806195462790361382941),(1213,12618036868861905264719),(1214,23287545918),(1215,139104596893867),(1216,37782437010074333683646490),(1217,1026944424864342170),(1218,1139547611231568050),(1219,123709018415257),(1220,309517654397566396361548759069),(1221,11678195798),(1222,10268360758),(1223,788214607453536334),(1224,13892968602),(1225,963850593868234838),(1226,1134987380043858044),(1227,819735406127923254),(1228,1855549573910167608),(1229,1441184870067208224),(1230,3514721),(1231,3481935),(1232,32342234076958386819817534),(1233,9187577554574884929689),(1234,37782879894080931154362397),(1235,3383643),(1236,2892123),(1237,3121499),(1238,1134987379708313724),(1239,837755852756664378),(1240,8412728729038447321295),(1241,1139536065151566031),(1242,28186492990),(1243,76472970819350481026596942),(1244,1139536065151606984),(1245,1139531116141191322),(1246,9335065928871204085851),(1247,139103590367388),(1248,123159665295455),(1249,1026944424327389391),(1250,981902378725531702),(1251,125908712865887),(1252,7822338331537795268742),(1253,15101263965),(1254,963855541401804879),(1255,36574286084318489246892064),(1256,2287666511907643605024),(1257,1445689569004937254),(1258,16980418780),(1259,3449175),(1260,3383639),(1261,12765709902292852490266),(1262,69519654639768265759965246),(1263,1508757558121914438),(1264,1117010367546572857),(1265,1139536064883155144),(1266,9150593984536427307062),(1267,2892119),(1268,3416445),(1269,4612208495364770857040),(1270,1117015865104793657),(1271,13892796555),(1272,16980418748),(1273,14020088512500852416604),(1274,1139547611231617208),(1275,133606032556210),(1276,16309330098),(1277,102814740168794),(1278,842273196279382079),(1279,7707932213048846196503123417858108),(1280,123157516910655),(1281,11474154070013546741786),(1282,1139547611231699122),(1283,1445724207648047164),(1284,74053679865639836745924640),(1285,3383631),(1286,1630371791766306890),(1287,2842967),(1288,1139547611231748312),(1289,136905573990457),(1290,990912328639307915),(1291,8486484121853924925523),(1292,8929260079443331440723),(1293,138548934582331),(1294,1035930179346415677),(1295,1089973374874959933),(1296,138550143320125),(1297,1612355193964904486),(1298,95667310641286),(1299,8634085096041432768608),(1300,16309330130),(1301,23019110462),(1302,16711983288),(1303,3481969),(1304,1117010367009792089),(1305,9298167939323382202461),(1306,3039553),(1307,136351858475181),(1308,8634062630277010899082),(1309,1715905546915610656),(1310,37782916841616125345742908),(1311,14429831306),(1312,3121529),(1313,37783396497499936804012088),(1314,284754923200821343185275166746),(1315,123159933730911),(1316,119860593279071),(1317,16616688732438838669006218255830958086),(1318,1058466873409495179),(1319,3416435),(1320,13651153631026661179442),(1321,8265127718561686536288),(1322,136349642858551),(1323,9003074053146342563931),(1324,120960977617083),(1325,123709555384477),(1326,11806461176817576706080),(1327,1693419987257720888),(1328,7505387898412236316570225952514146),(1329,3468402267056396288026),(1330,8154447284909110681770),(1331,139102986403957),(1332,990912328639144083),(1333,626466576730762746629197480135),(1334,3481963),(1335,76473708765686722736128212),(1336,94904919870141509616984090),(1337,8265069166818728394847),(1338,139102986403949),(1339,15975159623998677336106),(1340,1139545411738575036),(1341,1121530461929537689),(1342,2028463814962558657141726528421898),(1343,9298086821201158496334),(1344,1026944424797208783),(1345,106390084249006641502658640),(1346,1711436585058926652),(1347,3023191),(1348,599231896087867832412541731028),(1349,1094495120404332698),(1350,1657393389530382384),(1351,3449191),(1352,8412728729038447345864),(1353,15101296721),(1354,1026942225639637192),(1355,1026944424662982860),(1356,1053954476615262346),(1357,1121521666642092236),(1358,1116994424494465176),(1359,120410617782426),(1360,76171514204269013838266580),(1361,851282596168302748),(1362,1026944424931451080),(1363,990912328303599755),(1364,13872496542762007986201),(1365,136903694680169),(1366,136903694032953),(1367,833265998635532440),(1368,9187577553475574890696),(1369,1914089222441615402),(1370,120410416046223),(1371,1013423729169449105),(1372,8043744266731232739423),(1373,113809252499590),(1374,125908712800351),(1375,226506643734576),(1376,127008224428127),(1377,4612122917624927993888),(1378,2028466291749516060052333485178886),(1379,1117012568180719711),(1380,1103484725191131290),(1381,8043708237934213775455),(1382,64683951334285952072482878),(1383,123709823836371),(1384,9298280542513307254996),(1385,10335953035),(1386,981897980679020598),(1387,981897978665754648),(1388,134156726853683),(1389,15101264077),(1390,1117016417008984216),(1391,309521584107429387213960642585),(1392,14362992726),(1393,119861129502806),(1394,136905573728361),(1395,1204366),(1396,125908444364895),(1397,117661570023519),(1398,129206979248223),(1399,7896134285344537362527),(1400,1094477526070542490),(1401,15101296841),(1402,9335169527061367455961),(1403,990912329109119178),(1404,1053959974374162527),(1405,963883579619401744),(1406,8043744272225300602907),(1407,119861130149983),(1408,981902376712265752),(1409,134156727500883),(1410,3837283089390663761952),(1411,28413151371725998391779357),(1412,963886330949075078),(1413,73450324125320197769986182),(1414,3023201),(1415,1058466873409642650),(1416,133605831123122),(1417,1094498968963555482),(1418,1139544861244612796),(1419,136905573990569),(1420,9002853376764601409627),(1421,1094498968359362743),(1422,123709823754385),(1423,37783396492988639521259576),(1424,3579091739248066805792),(1425,8929206035155875692742),(1426,16617155289764583561958767352223170594),(1427,29319845736440270149648410),(1428,8634067138824709456076),(1429,11806479191216153165853),(1430,1163291),(1431,986403780672577675),(1432,262473513392650549699564290058),(1433,1026944424662892697),(1434,134702725243050),(1435,134156726722611),(1436,1715937986267111512),(1437,963870386151424146),(1438,1099011914909311159),(1439,6774755657300773755277300489379873),(1440,1657384043413250121),(1441,14698127502),(1442,133604756594739),(1443,1657384043480358991),(1444,6420165072015734349849),(1445,8966176068551893532811),(1446,106389051217824415813804064),(1447,106389936675054052161355801),(1448,27918057534),(1449,37782510954694209008042013),(1450,118209177722913),(1451,15503573070),(1452,70728580477395094286614588),(1453,25569247294),(1454,4612208495364099768382),(1455,15101239504),(1456,69519654639778161364762686),(1457,9335151509363786260680),(1458,123709823844433),(1459,8633918497494601515146),(1460,1053958323832209555),(1461,846774598158860346),(1462,12323366345242449625158),(1463,3514711),(1464,12322888965331752706122),(1465,8117522241875204046988),(1466,936862535503691847),(1467,837765195920498739),(1468,423372453591834674),(1469,13624361099),(1470,1657393389530579024),(1471,111829918476946138735534155),(1472,118761685926023),(1473,15772008526),(1474,3579091739248066805785),(1475,15101296729),(1476,8486470663288825380953),(1477,120960977158227),(1478,1121523315305275561),(1479,145657470096019569166547312004427082432546),(1480,119861130461395),(1481,75264635318071910108684488),(1482,1121520017039089872),(1483,623996742240588306150480822446),(1484,134156726853715),(1485,1139547611231781084),(1486,103366958029716727928602703),(1487,3724368744495445259213762556098501381221564482),(1488,118209178124426),(1489,76171477315282266889027794),(1490,990912328639324365),(1491,15503573098),(1492,100616992014470),(1493,12282347658),(1494,134705275699413),(1495,130307833036989),(1496,1139536064882999453),(1497,70728580477397293444186174),(1498,9335151509913944686796),(1499,123617277192007761833295906),(1500,3579091739247529934880),(1501,37782916783065480691146781),(1502,15235211402),(1503,486445940669546558),(1504,123708749971630),(1505,13892960358),(1506,1139547610493149365),(1507,3579091739248066945086),(1508,1121521666105114777),(1509,4243174525351855054910),(1510,1666466560019808338),(1511,76473524203656097062863002),(1512,120960977551547),(1513,7969961829222810083466),(1514,1089975025887764626),(1515,8929206035155875668169),(1516,1139544861848600780),(1517,9335174026261874516172),(1518,3579091739247462826016),(1519,114857140314784724117061689),(1520,9039467605451709579344),(1521,4612109390881181007904),(1522,623994928077032561819439980606),(1523,3837283089390395326496),(1524,67707852569025242112581694),(1525,3039579),(1526,12618090912057635045463),(1527,931043344219167655751412547668),(1528,8929066404872709161106),(1529,95667712958497),(1530,11806353090426855424025),(1531,8929264583050610270409),(1532,3724368744994027469424911262669225794040619074),(1533,1711436585663029340),(1534,1396214294936748087),(1535,916177787583101432530488442964),(1536,118761685827667),(1537,118761684885575),(1538,57495885677360311474191558061884825674),(1539,8965959886421984624774),(1540,846779545692643467),(1541,106393405009718730266738768),(1542,103372160682657725272490071),(1543,1058449279075721355),(1544,1855517135095595040),(1545,8929215044004330766538),(1546,8929282601297611768013),(1547,114857140386892348149031004),(1548,783711004068069409),(1549,3579091739247462826013),(1550,623997044472097264001439473880),(1551,851282046076944552),(1552,95667981393953),(1553,12986944728738600443936),(1554,33618462934172840435147521480523243261211007647776),(1555,1261583),(1556,11806479191216354689056),(1557,1441220604195110944),(1558,123314123368387317909225538),(1559,1139539913106481325),(1560,1139547609687875765),(1561,8929215044004330766411),(1562,8929070911221921120426),(1563,202325776760912),(1564,16242270435),(1565,76171514204266814009647305),(1566,15101263953),(1567,14020088496555651727409),(1568,247605539200120032794440384522),(1569,139103322202328),(1570,4280162592940142247998),(1571,1139514621251879069),(1572,76171366630316974051852488),(1573,1121530462130856117),(1574,1135041812513849533),(1575,1139539913106366621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213414f8bf50fb5 0x9ec2ff82b10446 0x213c32c86610c2a 0x16942d585bb0eaa) (w 0x1d5c37d885f0a92 0x1b6c3b3870d0556 0x25144b289b516a2 0x21841cb854f10c6)) (q (w 0x2f9442c82db06ae 0x2152158c2b700de 0x1c343948415180a 0xe5c43189651342) (w 0x216416d835710c2 0x135c5b242b18562 0x26842fb866c856f 0x1d9c3cb85ed056e))) (q (q (w 0xe5c43189451766 0x21842de82b105b6 0x2174550858506ae 0x219c15886d500de) (w 0xd345918854856f 0x26e42a045f78686 0xac442e82b70df7 0x26823aac06f0b2e)) (q (w 0xac443184151396 0x2d961ab886105b6 0x26e41a18b6d1729 0x2d9442a8bf7032e) (w 0x12d442e89650e1a 0xd5c43083970a9e 0x1d5433082b705b6 0x16920cbc06f0562)))) (q (q (q (w 0x1d5c1ec85730bca 0x26d45a8870d151e 0x217c2a485f712ca 0xe5c15886d5032e) (w 0xb6c25a835710c2 0x313c3fd419790c6 0x2152158c4d709be 0x65c23782b797da)) (q (w 0x218c16d896516de 0x17de0aa853a86af 0xd5c24f87db07e6 0x65c23789450e62) (w 0xa41b1435780de 0xd5e1ab88588eab 0x2e725b2c4dd178d 0x2b32515ca2b082a))) (q (q (w 0x65c2378357092e 0x65e037886305b6 0xb6e133837d08d9 0x19c21abc62f1895) (w 0x7441644b6d9476 0xb4416c884f0466 0x1c543ed815516da 0x2e5613d829d053e)) (q (w 0x184a16dc42905b5 0x278c5cd4b9d885e 0x19f462387fa97cb 0x19f25fbc4d709be) (w 0x16ec33d4c0583fe 0x30866238c209897 0x313e1e783c50995 0x1242628c4ff1735))))) (q (q (q (q (w 0x14ea629c429189e 0x1fec3b8814f133a 0x166462383f304ea 0x16f45f0427588de) (w 0xd941f9857b0c12 0x21841ea858506fa 0x1dc623684d710ce 0xa7c3ed847b0bed)) (q (w 0x2f8611982ca8bef 0x11bc5b2cb6510b1 0x24c6237893098ab 0x11bc42c83a1178d) (w 0x31560cb8c5510ae 0x215262bc3f316f9 0x316662a89319262 0x17c4274874b0ea1))) (q (q (w 0x315c3858bc71506 0x1d9c39883f30b7a 0x1d2e4b28b6f128a 0x315442a8c5910c2) (w 0x190c428885b10ce 0x1d46237885900de 0x14443fd81491641 0x17343ed8b9b09ae)) (q (w 0x216442e8491093e 0x65c3a8806f08de 0xf4c42c49319262 0x1d44037862b08de) (w 0x5cc2ea43d3832e 0xf4c5f48a5717ee 0x1d44037862b10b2 0x31421e9c931032e)))) (q (q (q (w 0xb3252bc49118a6 0x2cdc2304bf78242 0x1b6c36389d904d6 0x1f6c4268155063e) (w 0x95438a82a3053a 0x7fc13a865b04f6 0x135c5cd867d05a2 0x18ac237885917d2)) (q (w 0xf4c42b8a5710aa 0x217403781970ea2 0x182420587a484eb 0x9d442f81ad069a) (w 0xf4c42b8a5710aa 0x11bc3a8862b1262 0x9d6037819710ba 0x25143b38c57174d))) (q (q (w 0xf621e9c8590b0a 0x28c20f83ef06da 0x26842e189db0876 0x19b42eb8861072e) (w 0x1c3439486590c2a 0x216c4a289650f2e 0x1bc0cb85f510a2 0x2d9442c84dd04ea)) (q (w 0x2de442645c387a6 0x9ec306821904e6 0xa845f94751832e 0x3e459f47a58e2a) (w 0x1d44498c40b097a 0x216426e83f30a72 0x1ca438689450e62 0x219c2e1885f12ca)))))) (q (q (q (q (q (w 0x1d4603782750cba 0xfcc2f983190a71 0x1d4459bc6150ce2 0x1d9c398885909ba) (w 0x219c2c289450f2e 0x1ca438689308ea3 0x1cc41f9853912ca 0x24c642c84dd128a)) (q (w 0x10ec20f80a516f1 0x1d7c0328a3e883f 0x107c25e80f9027a 0x99c19a83690a26) (w 0x21845ca884d1262 0x16f42e385390ff6 0x216c1f98bc71836 0x1ca425a85f510a2))) (q (q (w 0x9ec317862d12ca 0x19c4168866d0cc2 0x9d43a886590c2a 0x1bc42a8731032e) (w 0x25143cb885909ba 0x19643385c310be 0x11dc23883910d11 0x1d0c205845f0976)) (q (w 0x17d42cf854d0c12 0x5c37442678a8e 0x105c1f783eb0086 0x1e4c4ed83df081a) (w 0x1c3426e83971342 0x10e1a689650e52 0x10c4308b3704cd 0x2a3c1a685730aee)))) (q (q (q (w 0x1d9c3cb8b6f0e52 0x25944da885f0e62 0x216c2c283d3128a 0x13740cb881910a2) (w 0x1964037404390b2 0x162c2e8426784ea 0x1d0c2a6857305ce 0x171c54184770d12)) (q (w 0x214442d83f3178e 0x2a3c39885f51032 0xd342cf8671136a 0x19b40cb85d710be) (w 0x1e5c02182670c2a 0xbac42c84dd128a 0x1e5c13386150cda 0x10c42c84dd128a))) (q (q (w 0x1dc2021c86700ca 0x19621486ef05b6 0x1bbc08a80d91449 0x10c42b84291702) (w 0x19b4175819704ea 0x1bc03286590c2a 0x215c433827510b2 0x25143cb81970086)) (q (w 0x1c043d4804680cb 0x24dc54184770dda 0x216c2cf83f3178e 0x10c433885910a2) (w 0x1c344a287670e62 0x1614032885512ca 0x45462b8860822b 0x1d9c43388590b0a))))) (q (q (q (q (w 0x171c5cf4115928a 0x11dc32c86150cda 0x216c1f98bc71506 0x9d442c806f10a2) (w 0x1e5c398804310ce 0x167c4b2870d128a 0x19442a81150f52 0x9d460b806e80cb)) (q (w 0x4544a2879710ce 0x1c2a032c06510c2 0x21842eb885f17f2 0x2164428885b18ae) (w 0x1c344a2876710ce 0x135c377885512ca 0x65c021885700ca 0x1bb208ac58504ea))) (q (q (w 0x11c231870108ee 0x214442d859f0f52 0x7ac173869084cf 0x69c32c86150cde) (w 0x1d2c1ba85f10de6 0x99c4308c570b7a 0x2064428885b07e6 0x25143cb87670c86)) (q (w 0x13944b28b6f0e1a 0x215442c886709d2 0x1bc03284d70dde 0x9d40cb804310ae) (w 0x45c0a14043822a 0x312a032c14f0ff6 0x1d9c29c85ed1842 0xbf428a41158e62)))) (q (q (q (w 0x69e3158b9b0cf6 0x21641f989450229 0x18ac32c8585162e 0x1bc021819704ea) (w 0xb6e12a831284cf 0x2e6c33e81ff183d 0x2c5c32e826709ae 0x65c13a80430c56)) (q (w 0xe0c2a2404380de 0x10c13784a704cf 0x213a13ac06f032e 0x12f407c82cb05b2) (w 0x129c236840b0c0e 0x1ca442b806f04de 0x1e5c33882d112ca 0x10c0cb8615128a))) (q (q (w 0xf4e1bc85448627 0x129c13a86590626 0x1bc021819704de 0x2b14232431390ce) (w 0x151420387b900e2 0x9bc1b4881910b6 0x21543d483d90732 0x21842eb885f0626)) (q (w 0x2dbc33685c70b7a 0x25144b287970e1a 0x196430a886710ae 0x10c13784a704ea) (w 0x213a189c06f032e 0x2f4c09287fb05c6 0x1bbc37e84d509f6 0x90c5bc440d8852))))))) (q (q (q (q (q (q (w 0x162c00b86ab030e 0x217c2a685730af2 0x1c042eb86eb0d76 0x21543d483dd008e) (w 0x17242de8861081a 0x2a3c33686710b8e 0x25944da87970e1a 0x216c18984b5128a)) (q (w 0x185443385f51032 0x9d4330827b0cb2 0x65c021826f094e 0x9bc2538c3d00de) (w 0x272c03781970086 0x10c0cb826f094e 0x99c32c404780de 0x9bc253862b04cf))) (q (q (w 0x11c021806f032e 0x11e171879e8087 0x3e4037c0810285 0x25742238c12832f) (w 0xc4e0218b8284eb 0x3062206c10b0ff5 0x196a20bc1490d4a 0x2d2451f441f8c2a)) (q (w 0x1f6c56185c39832 0x2b342378457093e 0x43403746a588de 0x5240a987fb0f72) (w 0x1aee0268a7c8d57 0x1bae33685a70c3a 0x16f41fc83f71766 0x14d42ee885f0a92)))) (q (q (q (w 0x2d4439887970eae 0x214442d86a5128a 0x218c237804310a6 0x2164433831310c2) (w 0x1bbe223895c8d4b 0x2c842e1c4570b85 0x11bc42c849f0fb6 0x1bf62378863159a)) (q (w 0x127c3ed84171641 0x304a20bc46f08ae 0x278c1a087018746 0x2c82252c4ad094a) (w 0x11bc02188530d56 0x215c20b84a50fb6 0x10c429885d0dfa 0x254a20bc6a510b2))) (q (q (w 0x187430f84a5833e 0x2d042f683b503ca 0x15d42d3866d0bde 0x2d642a485bd1766) (w 0x17642ee886110be 0x1d9c3cb8a8f0eae 0x216c4a289b516a2 0x10c429881910a2)) (q (w 0x12b6433858510c6 0x1e5c33685d905d5 0x219c0218853128a 0xbae25686590c2a) (w 0x12b619b86351561 0x2132352cb551641 0x17ac19146ab830a 0x170c385c5390dfb))))) (q (q (q (q (w 0x1abc38f86a5091a 0x19842fe827b0822 0x16142c483b30c2a 0xd642b983411562) (w 0x15242568b230686 0x17642ee886110be 0x1b6c3988a8f0556 0x216c42e8945136a)) (q (w 0x190c021885310a2 0xbac22b8863096a 0x2892175c859082e 0x15ca03bc07d00ee) (w 0x1964343858506a6 0x17f430186150142 0x91c314407d8a92 0x20aa050c5fd0c06))) (q (q (w 0x218442f839500fa 0x12f402585d90bba 0x1ca454782ab0976 0x25944da847708e2) (w 0x2064428885b1796 0x218c20a804310a6 0x10463b5814280fb 0x88c0a7840d109d)) (q (w 0x185432e85f7109a 0x10362fe86030822 0x2152208c27b0645 0x105c42c82eb00fa) (w 0xbae5ed834080fb 0x2d5a3a5c33b0e01 0xe0c32c47518086 0x1dc660588548ebf)))) (q (q (q (w 0x216c5d985bd0dd5 0x25143cb804310a2 0x1bae4308b510eae 0x1dc1f383ab147d) (w 0x15cc1a1846d0856 0x2a3c42a804310a6 0x29ac236479f936a 0x18541c785fd0816)) (q (w 0x16142f286590b4a 0x1ee437588670f3e 0xfa41fb83f907f6 0x1cc415587570ee2) (w 0x15244a289b516a2 0x217442a85d910c2 0x218c42b804310a6 0xb4461083208ee3))) (q (q (w 0x1b6c08a867b0bd2 0xed461b479f8b76 0x185437586590f53 0x2ecc2de866d1682) (w 0x25143cb87670a92 0x14e2498c86110be 0x2043dc83fb029a 0x304c1f385030ff6)) (q (w 0x1cc422b804310a6 0x1e7a4edc343128a 0x60c3c2479f928a 0x17fc10c8279109a) (w 0x1e7c30a86550bfa 0xd042df85c10b36 0x276c1c783a30b4a 0x15cc2ba83490302)))))) (q (q (q (q (q (w 0x214c42d885d0b0a 0xaac54785490086 0x218c5a88757136a 0x1cc436d870a8693) (w 0x1fec0a7827b128a 0x304c4ed85030ae6 0x19564da8a8f08ae 0x2c840e28c2116d5)) (q (w 0x21441a9845b0d0e 0x21321a9c1bf1032 0x162c2f287850bee 0x6dc41583530ae6) (w 0xe342df85c106d2 0xf942d285ab0682 0x86432a838f0746 0x17f42ff840f0832))) (q (q (w 0xd2432c86610c2a 0x21744988867095a 0x1cc42a4885110b6 0x26d41558a8f128a) (w 0x17644308b510eae 0x214c42b885f0ee2 0x2dda0dbc8630086 0x17fc426876b00ca)) (q (w 0x196433086150bee 0x103422d85730b0a 0x6dc1f485390a6a 0x26d43988a8f0556) (w 0x17644308549128a 0x215c3a8885f0ee2 0x2164021885300fa 0x197a032c41710c6)))) (q (q (q (w 0x1bba03ec61504f6 0x185c33841b7889a 0xd4e49e85368693 0x1abc00d86f706a9) (w 0xfe41fb86190aea 0x216c4ee8b610b0e 0x2a3c42f804310a2 0x1cc42a48535136a)) (q (w 0x115c432885f128a 0xf9643188650f4e 0x17042f781e30b4d 0x15d434481a102d6) (w 0xfdc30c861b0ca2 0x216c5b0858707f2 0x1d9c2a4881910a2 0x26d454789450f0e))) (q (q (w 0x103642f8b510eae 0x1cc41f28a310a6a 0x218c4308865128a 0x105e35786f687cb) (w 0x2164189875107c9 0xcdc28a406580ca 0x82c106869087cb 0x1a243c086248bef)) (q (w 0x19b430a8c0c8c33 0x25144b2879716de 0x2d5442a85dd035a 0x21842de894d0a6e) (w 0x10c42988670626 0x26232ac06510b2 0x10b433d80770402 0x18243d28c210716))))) (q (q (q (q (w 0x197432c8b171562 0x17743dc849f035a 0x170c1f483fb0fb6 0x21744a685370a6a) (w 0xc4c315804310a6 0x216403288650caa 0x197e1e18a948b87 0xe8c2618bb51735)) (q (w 0x102c3b746ef8c56 0x21543a881ad0c12 0x195431583130b86 0x210a2e1c06510ca) (w 0x2dbc60646558c2a 0x1bde5b089650c2a 0x1a9442a85d9035a 0x10c42985c30ea2))) (q (q (w 0x18922e1c06510b2 0x110c30c46a5924e 0x1764430470b849a 0x19cc385866c8ed7) (w 0x162c0f586ac8e17 0x18942f685f10efe 0x1c2c221824d07ee 0x1d9c3cb8b410cda)) (q (w 0x21842de894516b2 0x219c3a8885f0626 0x216440c885110b6 0x1dbe2e180650bea) (w 0xe3c37784bb10ad 0xfec3dc807707ce 0x25144b281150e52 0x102c315804310a6)))) (q (q (q (w 0xe0c304860b016e 0x1d4455881ad06fa 0x196458b85850626 0x2174432876f0c56) (w 0x170c237806510b2 0x1f6c23c898a80cb 0x19442c85c30916 0x15d400d835480cb)) (q (w 0x45602d814280ef 0xb3a2e1c2510471 0x1a243c046ef846e 0x17b4586853a8edf) (w 0x169c5a086ba8ee3 0x1a145d98757145e 0x214442d854916a2 0x1aee43085bd0086))) (q (q (w 0x2f0a3c2c3730ae5 0x10c42983130d76 0x19426e84e909ca 0x1aee433886310b2) (w 0x1aea213c427099d 0x219c26e88570742 0x4421d0c85900ca 0x1e43dc4111885e)) (q (w 0x135c27687fb0a32 0x137442b89450e62 0x1e642c886700ca 0x17c41c684011239) (w 0x25142de8767186e 0x28941a0835b006e 0xeac1d1842510c2 0x217426884cf0752)))))))) (q (q (q (q (q (q (q (w 0x434021885310ce 0x11bc296847b0fb6 0xe8442a811100f2 0x13b442b87fb0d76) (w 0x135c42c886709ba 0x6c2b9403780ca 0x169400285e50aea 0x152420680a1096e)) (q (w 0x2594394885f0cca 0x2a3c5a88a4f0eae 0xfe43448781136a 0x136c26c885110b6) (w 0x14ec3b5806510b2 0x216401b89450e62 0x218c3a8804310a6 0x121c2e5407990ae))) (q (q (w 0x38435541118a5a 0x18542fe84b7000a 0x21942c283750cb2 0x21644ee85730af2) (w 0x1524237803700ca 0x293c3ab89650e52 0x217c4da8a8f16a2 0x161c60080a0800b)) (q (w 0x1e041aa801b0aea 0xdb441586890dce 0x214442d80050686 0x136426d80370cca) (w 0x10c42a885900ca 0x2d44527854908de 0x177442f89b5151e 0x214c03c831310c2)))) (q (q (q (w 0x1642b88630086 0x266c26081971239 0x25144b286db0e52 0x192a0cbc04310a6) (w 0x1a8429d435b8f0e 0xe865b7877a871b 0x10062cc82a30cc1 0x251439887671849)) (q (w 0x216401b859f0562 0x293c05042b180ca 0xac4430854916a2 0x1a243c0875110be) (w 0x14b423c8a3108ee 0x115c20a807908de 0x215c26d84d9000a 0x19442c885110b6))) (q (q (w 0x1643180370cca 0x17a433f82d10641 0x132c1c785a50b76 0x1e62a484d70816) (w 0x17f4222876f0141 0xef420683f900f2 0x1cc43ab8a4f0a76 0x15244a28b510db6)) (q (w 0x214442d85d910c2 0xdc332806510b2 0x217c0218853000a 0x2f4a03cc8630ea2) (w 0x1dc2b942b1942a 0x2774558886480ef 0xf9c30a834306b2 0xac420584c90bfa))))) (q (q (q (q (w 0x1036021885310ba 0x16142f384110cc1 0x2842d2845b0ae6 0x1a246098781071e) (w 0x28c423c8477095a 0x214442d885d10aa 0x218c2a4846f0cca 0xf2c5d7441190be)) (q (w 0x185422dc67d0cf2 0xac4206840b0bfa 0xef45308ab50822 0x1b6c3ab8a4f151e) (w 0x15244a28b51136a 0x11bc22085d910c2 0x143a8885f00f2 0x2164021885310c6))) (q (q (w 0x1601b806509ae 0x18543158b6110c9 0x1d9c494807680f3 0x121c23c81110a9a) (w 0xa3c34840778b0e 0x18540ce864d0223 0x170433f8679188e 0x24cc3b385ed0b76)) (q (w 0x161c03b89b5128a 0x199426b80431032 0x1fec01b80050bea 0x217c379852d09be) (w 0x121c41586e70d66 0x136c26c885b10a2 0xaea03bc06510b2 0x2d440cb86d10972)))) (q (q (q (w 0xb44427840b0432 0x19f458c86090c16 0x19401b800509ae 0x21920cbc1ad10b2) (w 0xdc315807900ee 0xcec2ea4077800a 0x177403b81968563 0x215c02188530bb2)) (q (w 0x14ec37e865080ef 0x25144ce89330db6 0x2e820cbc965136a 0x17740d686130166) (w 0x10a450a84cf12ba 0x1dc002806509ae 0x17ca206c04310a6 0x7fc1814411961a))) (q (q (w 0x19f462382a105b6 0x2e6c58b865d0fb6 0x11bc518847b0c56 0x1c1442742db90aa) (w 0x17544dd80f90586 0x182c16881ff0432 0x10c42986790cfa 0xc4c25cc1ad00f2)) (q (w 0x1dc206875105b6 0x135c42c8037000a 0x55c3dc400580ca 0x19620a845e806f) (w 0x41c08480cb1449 0x1fec0aa87db00de 0x21640028037029e 0x2d82002c04310a6)))))) (q (q (q (q (q (w 0x185c4e740378c2e 0xb6e4b882ca80ef 0xc4e25d8a0f08c9 0xade2378497056d) (w 0x79430e836b0949 0x15cc2ba85ef049a 0x16145ac866d0bda 0xadc29f8ad109ae)) (q (w 0x27a451783950b4e 0x2ecc5b78a8f0eae 0x25944da8b510d0a 0x214442d88630a92) (w 0x1436a89c31032 0x16f42ee885f10ba 0x10c42985d910c2 0x129c2a242b790ce))) (q (q (w 0x1b544e182b704de 0x10c429885d000a 0x2dfc5d942b790ae 0x215c2a4861713e6) (w 0x2d444f489b50556 0x177442f82b710ca 0x10c42985d910c2 0x19545b0436b90ce)) (q (w 0x6b436a846f092a 0x10c42985d90bba 0x218c13782b710ca 0x270c2a2800506d6) (w 0x214c42e80050daa 0x13dc60942b78086 0x21921b5ca9b092e 0x2174237836b006e)))) (q (q (q (w 0xe3c15b80050daa 0x217c43185491766 0x219c2ec88610bba 0x1baa01bc04310a6) (w 0x21941b48ad10f52 0x135c27b89f31782 0x27a451780370a7e 0x15245a886851766)) (q (w 0x1436a89c310c6 0x16f42ee885f10ba 0x10c42985d910c2 0xde15b84b510ce) (w 0x125443286f710a9 0x17740d6846f094e 0x9bc02188530bb2 0x11b201bc005006e))) (q (q (w 0x151215bc42906b2 0x1436a89c3006e 0xde42e804310a6 0x129c1acc9b90a85) (w 0x214c36a89c3081b 0x1401b885d0086 0x270c1ac8036894b 0x10c429885d0daa)) (q (w 0x86413c452d800a 0x10541458603109a 0x125425488550fb6 0x19440c0827b0a5a) (w 0x24cc2a485870aea 0x218442f8a8f0556 0x21942ec85dd136a 0x140218853094a))))) (q (q (q (q (w 0x1514237885710c6 0x214c42e86d51386 0x210a252c0050086 0x17642ee81ad00f2) (w 0x10c429846f092a 0x129413780370daa 0x1b544e18545000a 0x1442e804310a6)) (q (w 0x7fc31c8b1480f3 0x2a6c1b085d502f2 0x2ad41f344a589f2 0x26ec60984cb08ce) (w 0x176429f84a50746 0x270c01b807909f2 0x214c002885d0daa 0x177425c44678086))) (q (q (w 0x14fc2ec846f08ce 0x270c01b807909f2 0x10c42980050daa 0x18dc32e400590ba) (w 0x10e2298340806f 0xaf203cc40d0a89 0x1b34136440d8d32 0x129627c854288cf)) (q (w 0x150225cc3fd1535 0x113c31e452d89ea 0x9e406b823c8c3b 0x1a8627689608cab) (w 0x89202fc05f077d 0x17f42ff841304c6 0x1a3c3a286c30a96 0x1742112c5d10d22)))) (q (q (q (w 0x892131c6230c42 0xbbc17185930b22 0x193c325894305e2 0x185c33889f30cda) (w 0x1ccc4f487310eee 0x12f2112c7351266 0x11ec42a42ef8202 0xefe4f6864c85e3)) (q (w 0xb32209c07f1099 0x104c0a146ab83aa 0x1ace083881e8827 0x1f7235dc29710fd) (w 0x75c16746c3819e 0x279424586c28dcf 0x19ca375c52b10fe 0x164c2e846f785c6))) (q (q (w 0x42435946fd8b22 0x1cce0ec82ce8d67 0xc7a3a8c6971519 0x19c23b5c28f05ce) (w 0x1dee173831f0496 0x1e7e28585070681 0x1e96169828d063d 0x1e9e1668251059d)) (q (w 0x21dc008800f103d 0x206626f8b268f53 0x18223d4c00b0f51 0x10c242dc44f088e) (w 0x2944b94927888e 0x9d61d482749263 0x132a1d4c44d1521 0x50a49ec4d1016a))))))) (q (q (q (q (q (q (w 0x111c5c8495d8216 0x262e4ec899892c3 0x12ea4ddcaf30961 0x117a4d4c5371352) (w 0x207a4edc4c1141e 0x2fba4eec11d0232 0x21dc3d4476f8ede 0x28fe11b82ca8f53)) (q (w 0x26404d81b30045 0x8bc317860a8047 0x29ae5cc8a0c94c3 0x29f616680b30591) (w 0x4e409d81fd00d1 0x27b424f87e680d3 0x307432c41fd850a 0x2a846248ab09507))) (q (q (w 0x1d263a485fc9523 0x17c254ac2530475 0x940b34ab58b76 0x28344774ac3815e) (w 0x1a0c14289d0959b 0x2c36128830a93a3 0xb5c4e84b1983ee 0x2cfe13b82ce966f)) (q (w 0xc8a4e8c21913a1 0x37c4194b4993a6 0x2d5e057816696ab 0x184c30482530471) (w 0x274e4e9831e96b3 0x50c06f811f14e5 0x291e4e08a4701b2 0x20c04380d914e5)))) (q (q (q (w 0x81a4e0c9c1148e 0x10a43094a478412 0x1824129861294e7 0x8e43094b618852) (w 0x27025b0c42916c2 0x7545f849c18bc2 0x83c3a88c2a96cb 0x1a0c52a89d296d7)) (q (w 0x2d261428b4893a7 0x2dde06f80d9105d 0x215a5bfc1550fc9 0x7f44394b839382) (w 0x2e460a8893883fb 0x27045c1851f10b1 0x294e08f8a529707 0x1f625cac9c110b1))) (q (q (w 0x21525ccc7e301b2 0x14865ca85211382 0xd025d3c11f0285 0x3643d6435d86ba) (w 0x148c4e088530a42 0x47c5d04b95972a 0x148406c8b950286 0x1452290c9c11706)) (q (w 0x270633e867b079e 0xd525c1ca2d11fd 0x19621aac327082e 0x293c300441788de) (w 0x9a61118268972b 0x31325d0c5dd11e5 0xf3c2dc4baf8cea 0x19325d9c3a509a2))))) (q (q (q (q (w 0x18ac3044bb58c2e 0x43428184d09787 0x37406b89929797 0x2f6e1f485f097a7) (w 0x2cbc219844909a1 0x1c00680e497d3 0x9e406e8b5697df 0x86c16e82b897e7)) (q (w 0x141c4e142dd8622 0x174c33f43118a8a 0x37406b8ab897f3 0x237430b88e09573) (w 0x150425c85429803 0x88c59b4c0b8a42 0x305e1be8366981b 0xd9a60cc5bd0cdd))) (q (q (w 0x24d452f436786f6 0x1a0c14b84810646 0x30762f08afe926b 0x15242ff4c1f893a) (w 0x30963158b3c9843 0x9442dc82c10471 0x173433c867b0786 0x130c16085b8986f)) (q (w 0x2992160c6790cf6 0xb0c26846778cee 0x16bc2d886770cfa 0x210c32d87990582) (w 0x30dc1a08491070e 0x18ac3058609016e 0x126415242c390b6 0x8e41608843034e)))) (q (q (q (w 0x5f40bb85671706 0x30dc321885b0586 0x18ac3058609016e 0x173c17d867a8583) (w 0x1e641278565107e 0xb0432e8b170cb2 0x18ac3058609016e 0xb0e1a683dc8583)) (q (w 0x17ca2d8c3f30f7d 0x9bc290467787ea 0x75c49d8387000a 0xe1c2ce81750472) (w 0x29963058609016e 0xc2a3b8c3f30ee1 0x16e41e183c70272 0x210c24f80c3011e))) (q (q (w 0x5cc1608bb3059a 0x2dc2ce81750472 0xe1c1a085db0c16 0x23e2b2860910b6) (w 0x125d9c2ed1011 0x311e2ed8c379276 0x148424b81211085 0x8e4532808f188e)) (q (w 0x2dc1c3859d02ea 0x23e42d860b0c12 0x4841d48b0f1535 0x129c24b884315d2) (w 0x299642d85210bb2 0x2c3e1d284f709a1 0x196c3cc8a65188d 0x182c30480b7011e)))))) (q (q (q (q (q (w 0x29962768536811f 0x12047c5d7011d 0x33c1524c498a42 0x2c5c32e824f1897) (w 0x3122626c08f0c16 0x3126261853f1276 0x31242dc81ff17ed 0xcdc1c18c4d1086)) (q (w 0x7442ed85d71562 0x1e641278565107e 0x23c32e8b170cb2 0x23e3058609016e) (w 0x93e16c8a770d61 0x1a360e3868d0d81 0x23ec007800b0de9 0x3c00588228d83))) (q (q (w 0x4841674a77911e 0x81c2ef819a9893 0x1ebe3d783da8337 0x2c9a626c5e11651) (w 0x4453b4b27882a 0x31460ea816494ef 0x4741664c53859a 0x138c2be8a8498ab)) (q (w 0x18fa2bec2ed0296 0x5c231fc60b1622 0x193262cc083010e 0xd4c3274c5b8b0e) (w 0x31762ef893a86a7 0x30d262fc9570e4d 0x11242184c6185f6 0x29e653c863898c7)))) (q (q (q (w 0x19f433d83cf0ba9 0x17524bfc97f18cb 0xcec229867f03ea 0x301433c497f92fe) (w 0x319e2ef8890980b 0x1b62634c5db1125 0x175c2a74c6b8bbe 0x8141674c6d8b06)) (q (w 0x31c4cb814298df 0x31c618780cd0196 0x81a639c5e110d9 0x27720d5c1b10356) (w 0xc3c18688690196 0x29e431d41b198e2 0x137426f88168c77 0x47408c883294f3))) (q (q (w 0x3340d84c719116 0x31d62ab860a8363 0x1f5263bc4d70a7d 0x1f9263cc8150916) (w 0x24fa63dc8df0916 0x217c42c815307f6 0x31f643287db0f72 0xf6a63fc39707b1)) (q (w 0x11bc3284c81872e 0xf3409f4c838a82 0x66a642c50b0a86 0x3844b441ab8356) (w 0x1fc0418012990f 0xc3c43d4c89810e 0x21c18789969917 0x50c06f89fc932f))))) (q (q (q (q (w 0xb3a4fec0d9132e 0x3844fe4c8d96ae 0x1ddc3004c87990e 0x321e64387088eef) (w 0x29e440384ed11c1 0x29fe53f88ba991f 0x32463e986170f9d 0x4740a180550599)) (q (w 0x150456d851a9927 0x50c56182ca992b 0x325e315867a9587 0x2b0a64cc54910f1) (w 0xe445624ac39926 0x46463743998732 0x31be08c8142958b 0x265e49d89970285))) (q (q (w 0xc3c43c4c938216 0x327618787a89937 0x280264fc30f0ff9 0x247c23183e90f46) (w 0x1c944cf89d707b2 0xd341cb84bf0e4e 0x177c2f08c9b10da 0x21c42ed8c8b0d06)) (q (w 0x3e44fe886f0242 0x277c3c94ca19276 0x177c4368c9b069a 0x150c23783e90bc2) (w 0x135c26f8a010a82 0x21c42ed8c8b1942 0x27f4090868310de 0x324c64f830f1276)))) (q (q (q (w 0x18545814997932e 0x27f6187887093bf 0x265a500cc6f132d 0x280649d8a01158a) (w 0x34562c0b11471 0xcd419b851a9607 0x265c0578a0098df 0x28066478a32932f)) (q (w 0x1832519cc6f15e5 0x2e1a645ca3f016a 0xfa43d14c9389ae 0x327e03d82069937) (w 0xd02650c2130316 0x1452651c405080e 0x2ec41e489b913c6 0xe1c0d749e388a6))) (q (q (w 0x2c920d7c65b0cba 0x7ac0d282490772 0x17bc337866d0bda 0x32962c385ee964b) (w 0x278e33d89e30cfd 0x1c7629383970e39 0x329e31b82f70cf5 0x14ac290830f1709)) (q (w 0x32ae1cb84be9953 0x133a1f1c44b07c5 0x1d242b94cad822e 0x2efe2de8bbe8e93) (w 0x19fa657c9b905d5 0x165c1a04cb189ae 0xc401789529967 0xc1c0bc8308805f))))))))) (q (q (q (q (q (q (q (q (w 0x55414287068063 0x15244ab8684860f 0x255e20a83128613 0x1f7a518ca3110b1) (w 0x1f7265ac8970902 0x1c0a65bc87f0902 0x2fca65cc7d90902 0x12043f34cbb82c6)) (q (w 0x11ec4764cbd88f2 0x1f8a65eccbd0fe6 0x10a65fc8c30916 0x151456d85410706) (w 0x181c05b823c8087 0xcec204423d84a6 0x2a8429f8cc1866e 0x47c0b14aa19506))) (q (q (w 0x32fc4674cc38236 0xe5c4884cbf997a 0x1f8423d88ac998b 0x1dce3b9866e998f) (w 0x332627b83a70999 0x332e236837d06c9 0x3336474847b0fdd 0x333e3f8847b11d5)) (q (w 0xcec28285d50d01 0x334e070885499a3 0x180a66ac3850079 0x335e20a8bed0742) (w 0x3366236837d0cc1 0x130266dc34d06fd 0x1a0c1cb854918be 0x1594257865898bf)))) (q (q (q (w 0x337619c8569067e 0xb2c16681d516ad 0x3386187886e99bf 0x260a671c3f310d9) (w 0x2a5c2a24ce589f6 0x33a624a83a899cf 0xf542948ad510de 0x207a675c52110ee)) (q (w 0x307a676c0c70196 0x7ec3b24cef88ae 0x11a623489608ecb 0x2f4a4b0c453175d) (w 0x3346764baf81c2 0x26f64de852097a7 0x2fb241fc011107d 0x149c3c94bed8a4a))) (q (q (w 0x2f5e1c08bd68f27 0x1dc23d2c30d0f49 0x126c66c47718a46 0x2e8e5148ba299b3) (w 0x1862256c33f0959 0x149c51546198ac2 0x1a360ae868c9457 0x2cda606c1471819)) (q (w 0x15940214b37828e 0x6be51681ae8087 0x3132581c11b1605 0x157c2e84c4d8bb6) (w 0x276e29289da8ba3 0x1bf2189c5250625 0x157c13146fd8aba 0x2f8e1868be284c7))))) (q (q (q (q (w 0x93a5a4c30f1691 0x15742c6424f861a 0x31f62908c7c8b1b 0xdaa183c30f060d) (w 0x1494032436b8942 0x308e2918c2280cb 0x2d92645c2371915 0x148c5e34b65801a)) (q (w 0x268629389a0978f 0x255a2bec20f0af9 0xb5c49749578a4a 0x21e44bd886c99db) (w 0x29da4bdc5df0bc2 0x19043054a77911e 0xbb45b646419622 0x21e2679c89919e3))) (q (q (w 0x105440c4cf58bbe 0x33d667a884c9033 0x213267bc4d7099d 0x6c0c34cf98bb6) (w 0x230c4c488d099f7 0xd344854cfd900a 0x1a0c3504cff917e 0x340602c82068d43)) (q (w 0xd342c3898b08c5 0xfcc66d4d038d06 0x2a4e26b8a9299b7 0x34164858587122d) (w 0x20c683c1090285 0x1124204853e9a13 0x61a685c3370676 0x1cb42ca46b98d72)))) (q (q (q (w 0x16062c0860a8b2b 0x1cb656980510131 0x58a686c0dd1975 0x35c687cbf30322) (w 0x1f141fa88b09a23 0x276e20a89da9a27 0x345648385871225 0x345e4828587121d)) (q (w 0x2c00780110e05 0x20c5d34d1991fe 0x34762f088bc9a37 0x347e4698bed1185) (w 0xfa690c3970b55 0x2b4165438b8716 0x18fe119863e9a47 0x2a5a692c4150bf9))) (q (q (w 0x185c4814d278a16 0x1b02694c8ff11f6 0x4438189ad0c2e 0x34ae694800b001e) (w 0x34b610382710591 0x2c007801102d1 0x8ac41f4d2f8ac6 0x58e00881629a63)) (q (w 0x34ce3e783f51175 0x1b5a0f2c1e51881 0x185c43f46d78d5a 0x34de2ef81ac9a6b) (w 0x2a4265bccb710dd 0x10a43044d3988a6 0x34f62148b809a77 0x2cba69fc11709a1)))))) (q (q (q (q (q (w 0x256c5464b2f875a 0xbe4698495b950a 0x16e26a0c2cf059a 0x89429b4c399872) (w 0x350e11982c8844b 0x1bca6a2c027044d 0x18ec33d4d478bee 0x35263418b4e8c77)) (q (w 0x18e26a5c48117d9 0xac6632863b0562 0x35361c183810cc1 0x18f6119822b0c79) (w 0x1ae26a7c0ad059d 0x64c13c469f8d3e 0x1ae62058cf68327 0xd226a8c9d917d9))) (q (q (w 0x277c3384d5396b6 0x25143948797097a 0x187433049df92ca 0x88c135461d8cb6) (w 0x88c3b985fe9aab 0xbdc165477385b2 0x2b265648b3c9aaf 0x356602c805d1515)) (q (w 0x2c126adc5e10fb5 0x1a0c0a582ed041e 0xbb452a8b6c960b 0x1f743f986170296) (w 0x1a0c26b80e11542 0x13e43fa84fb0faa 0x1fc465187b10706 0x13d41a083791232)))) (q (q (q (w 0x14843f584f7152e 0x1f8429487e315ae 0x20c3ed4d5d9ab6 0x35862a285209abf) (w 0x2b5c27b8a971aba 0x14a43f185210fd6 0x2e626adcd5b0fc2 0x1f625ccc45701be)) (q (w 0x1f626aec0d701ba 0x2c3f5800f0022 0x2c0b24d638fd6 0x2c4134d658022) (w 0x359e45a8011001e 0x107a6b4c96b0009 0x18ac32d441f8b0a 0x35b62a488d89ad7))) (q (q (w 0x35be458839711a5 0x222c3ef848b1641 0x137c4174d718a42 0x20ca6b9c6f91066) (w 0x35d600780110016 0x35de37c814d0025 0x35e60a681490f61 0x21b2134c30d04d1)) (q (w 0x4a640c87b1902 0x23946ba4d7b801e 0x4400586d89aeb 0x1b026bec8f3001e) (w 0xe1c48c46c18022 0xe0448c4d7f86fa 0xeac6654d8186f2 0x18342bd80af02ce))))) (q (q (q (q (w 0x114c4a48d3d1232 0x2a2c6bf83410cbe 0x15ee21484cf153e 0x1c126bfc30d0d09) (w 0x185456c4705861a 0x2a3c32689750aea 0x19824bac9330d2a 0x12ac32e8ad98086)) (q (w 0xe14049803c9b07 0x15a42b28658807b 0xd341cb89048127 0x24426c2c3dd07b6) (w 0xa1c3834d8792ee 0xc344cb88848e0f 0x362e119860c9b13 0x16d62ab85b503bd))) (q (q (w 0x2fd254ec1791539 0x13943444d8d8dca 0x2fd614b8bf49b1f 0x264a5dbc2e7176d) (w 0x364e0658d918212 0x2b0a6c8cd910285 0x121c3444d958216 0x17dc3c14d978906)) (q (w 0x120c12686271b33 0x93618f86510c9a 0x17b44a785bf1b2d 0x2ee26cbc685145e) (w 0x13943794c3f987e 0x36643124d9b89d2 0x121c5a64d998496 0x363e2748d8e969b)))) (q (q (q (w 0x25726cec5f50ca9 0x42c0374d9f80fe 0x368e0c4868a9b43 0x19162f786450cdd) (w 0x50a534c42f14d1 0x33ec2ba4da580fe 0x169a67dc5870ed2 0x4245694da794da)) (q (w 0x1a860a486a09b53 0x19726d5c42f0c19 0x176c4654dad8956 0x16f46d38d7e9b5f) (w 0x103620686b09b63 0x328a6d9c4030a89 0x36de2a08db58a0e 0x1d745998db98a8a))) (q (q (w 0x36f63638d549b77 0x1f8a33bc20f0ced 0x1f044c98151018e 0x36fe03f80870106) (w 0x31d44f486151831 0xb64186831f0dba 0x30662ed88cb110e 0x264c0a380cb0fc5)) (q (w 0x10c45a1811f100a 0x50c05686131622 0x176c0d68c191b7e 0x14842558ad89833) (w 0x16f43378797128a 0x176c63a88cb0c2a 0xf5e1eb85729b83 0x27841428dc10fc5))))))) (q (q (q (q (q (q (w 0x21bc1868c1904f6 0x10c260cc88705b2 0x30626e0c6131622 0x36f436d4c198bbe) (w 0xb646dec30d063e 0x264a6e1c86f119a 0x230a6e2c083018e 0x11bc25585850ee2)) (q (w 0x1dcc30a865d0cb6 0x22b446585bd0a92 0xa143f185e10bb6 0x23346e1827b13c2) (w 0x1dce464888710de 0x1a543f182851aa9 0xaec4e686d30196 0x22b40a180f90e0a))) (q (q (w 0xc343b985e11b7e 0x21bc466822305b2 0x280c6aa4773910e 0x30642ef87729407) (w 0x19cc2d084be8ee7 0x1f8c6c988049833 0x50c05681510296 0x13dc3804d939b7e)) (q (w 0x60410347018676 0xa141354dc380da 0x372665185449b8f 0x176c1fd8b6b1195) (w 0x50c0418b569b97 0x8244cd4dcd8196 0x316402c86db0336 0x8e44c986cf02ea)))) (q (q (q (w 0x32c07c80b30576 0x1dcc10c830d1b9a 0x39262cc88705b2 0x3e40a180af010e) (w 0xc7c36d86cf0576 0xc3462c87e3050a 0xb643b9821910de 0x12743824c59910e)) (q (w 0x32c5ab811f0bc2 0x373610c814301f2 0x1a546e68dc70fc5 0x50c07c82bb0da6) (w 0x21bc1868c591b7e 0x221c16c87730432 0xbfc180868a8da7 0x14e42dd8cb08ee7))) (q (q (w 0x1b8c517899d0be2 0xc343584c598dc2 0x371e2ef88c89963 0x22b26e6c3f71a8d) (w 0x32fc4a54dcf8bc2 0x374e18689449ba3 0xbba6eac3cb1665 0xc344974dd789be)) (q (w 0x18a621f86289bb3 0x371a6edc6b70d1d 0x94c33e4dc78a92 0x7fc5514ddd84a2) (w 0x5fe30a817e9547 0x264a6efc62b18e9 0x31c5a180cb00ae 0x32c44434bcb9796))))) (q (q (q (q (w 0x23445e588c1137a 0x377c4f04cb18da6 0xc3465886e5063e 0x233410c86d311a2) (w 0x32c6443886f0446 0x378618685211289 0x11bc4648a5f119d 0x37842a085df1bbe)) (q (w 0xc7c36d86df1266 0x233465887e3050a 0x221c18682190446 0x32c636988d110de) (w 0x546e2cdc50285 0x9f40f1868f0d0e 0x40c18f82b90506 0x1b9434c80f9020a))) (q (q (w 0x26f4358892f0e0a 0x231444e8bcb1182 0x21bc443830d1052 0x41665886d311a2) (w 0x21bc443830d04d5 0xa1418f86db0d8e 0xc3465881050fc6 0x3642082c86f110e)) (q (w 0x1fc363c0c70196 0x26f60828d930f82 0xd0431885db12a1 0x5544618af30eba) (w 0x1f0446389bd0fc6 0x1b4c46881051b26 0xa145968a02937b 0x233411186c70fc6)))) (q (q (q (w 0x364c3e0807f137a 0x21bc443830d020a 0x20c0838992820b 0x1b1e06586c71b8a) (w 0x15024dec5211ba1 0x18c446789bd1376 0xc3433e86150c56 0x26ee36988d1110e)) (q (w 0x264c08380a90275 0x2de2054c0870106 0x2a45a185e1093a 0xa144dd88cd0446) (w 0x21bc18686c70fc6 0x2a6443810505a2 0x29c2082c451027d 0x128c651413f861a))) (q (q (w 0x230c4ddc5410a86 0x133c0128b08937b 0x280e07c8afd0286 0xc34538c20f19d9) (w 0xc3429086b09613 0x377c5518b9a965b 0x24cc6418b2c9547 0x161c18f86df0dca)) (q (w 0x232455188cf13c2 0x1b4c468830d0bbe 0x221c054880505ae 0x14844e689b6965b) (w 0x32c6e280f90e0a 0x291438249b7918e 0x26dc3f18a03050a 0x21bc59688cd0446)))))) (q (q (q (q (q (w 0x201416b86d311a2 0x316a501c8870152 0x278418f86df1266 0x232430a862b119e) (w 0x234418685df0cfa 0x2a440282d70da6 0x1f8a501ca03110e 0x88c6de8285136e)) (q (w 0x23444378a03119a 0x2a440282d70da6 0x18ac33e49b7910e 0x1f044de87e29407) (w 0x26dc6c98147029e 0x2a60548805118e 0x2b44c38bef024d 0x26e427c84070286))) (q (q (w 0x2a436988d1118e 0x308c6e749b780fe 0x17845ee88ac937b 0x1484461814f165b) (w 0x5545964bcb861a 0x1b1c29088c30fc6 0x2344443830d0a1a 0x2cb605484d70da6)) (q (w 0x2f2a5eec49d1289 0x2cb440280a909ae 0x12745384bcb910e 0x26dc3e0814b0bc2) (w 0x2cb44028bcb09f2 0x1b4c4688887061a 0x1b3c09f40a98152 0x137c5dc46cf8db6)))) (q (q (q (w 0x2b942f946d3861a 0x29c656c8dac936f 0x15d256cc4f71535 0x121c29a454d8a9a) (w 0x2cb654d854495cb 0x2f2e283850b1386 0x150c2a2850b1535 0x2a605488549907)) (q (w 0x32c62c2827b1ad5 0x18a62ff86290c05 0x5ac2a5861b0bfd 0x25241754d918e86) (w 0x8e26dec3370676 0x18c433e4239816e 0x15046ea8af49b8b 0x20126e8c4f90a86))) (q (q (w 0xb4416b8a030a1a 0x377e32b85409bab 0x232c2c3876718ad 0x176c4648945115a) (w 0x148418685df0bc2 0x215446788871186 0x161420b4de191a2 0x19bc5a3853b0c2a)) (q (w 0x1b8c4f48a2f133a 0x105e1f986dd0dc2 0x1b8e14c829d0d15 0x1236357871f0919) (w 0x9ec0a181091a1d 0x105c67e831f01ae 0x1f041f985bd00fe 0x176c6e588ad1196))))) (q (q (q (q (w 0x230c290830d0bc2 0x378444388d105b2 0x1f8a20bc8550152 0x105c357c155019a) (w 0x180a20bc8c30152 0x368c32a471f8a92 0x368e168892e99fb 0x1b6c3c3824d0645)) (q (w 0x3260648992849b 0x82c1698ddb19f5 0xc8c18f8549041a 0x26d436d824d151e) (w 0x23144648587128a 0x2a4130830d1052 0x2ec2126c887119e 0x27d46b58a03070e))) (q (q (w 0x16741c3865c9b97 0x30b25e2cbc50c6e 0x1a444a78b2107ee 0x3114330821f08de) (w 0x16242c581e10bfe 0x15d434586150b0a 0x19540c08189035e 0x2a441488c5113a)) (q (w 0x2a3c5a88a4f119a 0x221c18688c9136a 0x87e1168330835f 0x193432884430c4d) (w 0x189e3c186288663 0x36f450185031085 0x1d5c2d54c2d8c56 0x21526f0c54916a2)))) (q (q (q (w 0x365c13f4de38bb6 0x161c4978295051e 0x2324456824d07e6 0x227442a85df0bc2) (w 0x221c1868829118a 0xc544b7427f919e 0x22b412683f3128a 0xc3442a85df0bc2)) (q (w 0x199413f88cf110e 0x14844618de31196 0x221c1868da2849b 0x6bc31b89b684ff) (w 0x23344a28dc70ece 0xb5c13d88051b96 0x9fc62c83210646 0xfcc443830d118e))) (q (q (w 0x1dc42dd8be484ff 0x210c2378585070e 0x18ac6de89f51ad6 0xbfc14e81890caa) (w 0x1dc605488c70ee6 0x6be6e38637035d 0x2a8c13d88cd0cba 0x1b6c26b846f063e)) (q (w 0xc344a28bb9129e 0xfcc2ef88871196 0x1784456877105a2 0x14846f1824d0aae) (w 0x23323b8c8c3082e 0x280c33e827b035e 0x2ee436d84d7063e 0x6be443830d128a)))))))) (q (q (q (q (q (q (q (w 0x1bca3b9c8c71859 0x19fc2fb85bb1682 0x135c22082d3077a 0x253c0d787670eae) (w 0x25146e38b511772 0x20a4462889d119a 0x6be4648887061a 0x28bc18f8cb1168d)) (q (w 0xb5c39e87370dca 0x16ec26b88051846 0x6bc64b8a030ee6 0x22b41f9827f0ee2) (w 0xc342ab85df0bc2 0x230c6f188cb110e 0x215420b824d0a42 0x6be05488c30d5e))) (q (q (w 0x936128825504f1 0xaec0e182411261 0x2eba13fc30d057a 0x8d45ce4417823e) (w 0x231c6de88428d5f 0x62432a47378c56 0x2a43718cfc8cab 0x1dc62258b288dc7)) (q (w 0x215234bc6971949 0x2a4c5df47738bbe 0x21542ed88cb150a 0x23242c389450f2e) (w 0xb640d7830d0ee6 0x30aa498c8cf110e 0x3744e646978d2e 0x1f0403f814312df)))) (q (q (q (w 0x232c2de8697041e 0x2a42ef85db1192 0x21544438ae1115a 0x1a5e46888cf1262) (w 0x1d746418a9b1b6d 0x2f8c10787c11263 0xe5c2de8bbb100a 0x17842ed88ad1196)) (q (w 0x2a6c2a049b7918e 0x2152551c405139b 0x23440d788c1136e 0x15124dbc697110e) (w 0x14b256cc54315b2 0x2b642028ca31536 0x23445f188868a5b 0x2eee2028a9a973b))) (q (q (w 0x1f02551caa30a85 0x2e74296c20f0a5a 0x1a5c0d788c7136e 0x2a341f48ad8936f) (w 0x215446385db1196 0x2b8c61586e1145e 0x1a5c4db8ae30a5a 0x6bc44388c711a2)) (q (w 0x16ec286867e8d2f 0x17bc1688805136f 0x161c497876719da 0x177c2f088c917ba) (w 0x6bc42a88cf061a 0x169256cc8870d2e 0x1d5c1688805136e 0x371c5a8892f19da))))) (q (q (q (q (w 0x22b446588cd072e 0x155c2f085db0e6e 0x26e24dbc8c1061a 0x2b8e03c8aa3080e) (w 0x221c56c89b710a9 0x13024dbc697035e 0x33ec57e854904fe 0x1f8c34786b71b76)) (q (w 0x231418f8297051e 0x2a41308829118e 0x1f04105820d035e 0x1ac434c89b7041e) (w 0x26d454789650e52 0x9fe443830d1182 0x2014326850d14cd 0x9fc16882d7062a))) (q (q (w 0x161c1cb86db0f0e 0x23244568bdd1196 0xc342ef85e10bb6 0x221c4608697035e) (w 0x9fe42a88cf136e 0x179c1ed8dc30ae9 0x2a3c0df85a50bd2 0x26d46f0870d0eae)) (q (w 0xe5c6e3896516a2 0x232445688cb119a 0x177c2f085db0e6e 0x215410488c10aae) (w 0x221c18689b704fe 0x29d4652427f8d2e 0x2514497876705a2 0x233c18685df1192)))) (q (q (q (w 0x9fc27c888710aa 0x193235bc697035e 0x1f8c14b831f12c6 0x1f0436d87871376) (w 0x23241078587128a 0x13e418688c70bbe 0x221c35b8855119e 0x1ade34b81af04fe)) (q (w 0x1b8a39bcdd9110d 0x18d431b87470ba6 0xb446ea8b150cfe 0x221c2f085db0e6e) (w 0x1a5c13f86b709f2 0x1adc2968855035e 0x9fe0d788c704fe 0x260a296c10d1305))) (q (q (w 0x22b424e84f912de 0x1a5c13f88550bc2 0x9fe0d780a9118e 0x1f8c08481471009) (w 0x1f040a189bb175e 0x21544638d931b7e 0x1ade6c988548d2f 0x1f8c3e08ca3130d)) (q (w 0x20141a081470296 0x231c27d84f509ee 0x1cde07a80988dc7 0x2a40d7869704fd) (w 0x25be06680a892c7 0x23345d1855710a9 0xb6464188cf1aa6 0x141c46884311946)))))) (q (q (q (q (q (w 0x1f04402850d01ae 0x25bc3f18151028e 0x231c4b184d70dc6 0x6bc0548887061a) (w 0x42455c496384fe 0x51c3e0880500de 0x1b8c3f1849d02a2 0x9fc4b18697019a)) (q (w 0x205a0d7c0a9035e 0x302213fc8130c2e 0x7cc185469783aa 0x1192371c2cb059e) (w 0xbca4b1c3270656 0xbb440142f38dae 0x2d4430a86048daf 0x16c61fd85b08c0b))) (q (q (w 0x12ba4b0c9610cb9 0x197432d844d070e 0x295435d87dc92df 0x26de0078d648d77) (w 0x23ea533c62b1085 0x23ec3604a759452 0x1f4414387ba8d83 0xfcc2088c229573)) (q (w 0x1f4c26e87c28823 0x13ac27386f295b3 0x227c4d088a695fb 0x9ec3304b9d8656) (w 0x2f9610c870497bb 0x30262b0855d0c95 0x44657e8111063d 0x2ee439183b5097d)))) (q (q (q (w 0x3702616c4db16a2 0x34c46ab4c5982d2 0x2edc6cd4cb1801e 0x2c0088d7a99f7) (w 0x18d631a865c99fb 0x1862698c2d70f65 0x92c337461986e6 0x18f631e865c9acb)) (q (w 0x2de26bdc2230e09 0x55c3d94d938432 0xfbc5724d97829e 0x368e1a6857895cb) (w 0x4e26dec5bd1171 0xa1c45e4dbf924a 0xa1c68c4dc390da 0x4437c47a98f52))) (q (q (w 0x29da6eac00f0016 0x200a17fc30105fe 0x53c6764301829e 0x20b444f89529bb3) (w 0x135c2694de191aa 0x379620786e889a7 0x225a4f5c5bd13d5 0x37026f3c89118b6)) (q (w 0x460088d2f107e 0x37a63f0848b1179 0xda6f5c48b112d 0x1f2467e4ded8532) (w 0x1f540a987b299fb 0x5246ea4d799af2 0x122c48b4def9ac6 0x37ac3ef4df18fea))))) (q (q (q (q (w 0x200c27688be9bd7 0x1fd423d88d09be7 0x14e41f98de89beb 0x11ec3f64df78a6e) (w 0x37ee6de88be9bf3 0x37f63f081491005 0x54c3f284dd0fe9 0x32fc2d8878b15b2)) (q (w 0x52440641538a56 0x19ca3c5cdef1ac6 0x30a6f7c8bf1b7a 0x37fe09b813d08aa) (w 0x12ba700c83f1409 0x35ac4fa885b0b36 0x1dbe222876e895f 0x12ca42dc3f3129d))) (q (q (w 0x12143794e038676 0x58a702c3f707f2 0x26620b1c00f0016 0x137c4014999928a) (w 0x11a43044e07915e 0x1dc2704c62b13ea 0x19f433f86390ba6 0xfdc1fc876e8ba7)) (q (w 0x253c59089590f0e 0x2a323b7c587128a 0x16f45ae477187f6 0x37564068dd49c17) (w 0x253a666cccd1195 0x221a0a9c5b102a6 0x3432706c7df08f6 0x1cc5d34e0f81ae)))) (q (q (q (w 0x32ec0ca8bf29c23 0x45603981149c27 0x37f270ac61712b1 0xfa6fecb21178e) (w 0x385e04b809b070a 0x208c2c3830d1331 0x2c7a70cc6d90e06 0x1c0c41189ad061a)) (q (w 0x6ec1c54e1b8dea 0x7600e803c8377 0x357201ec0cf1731 0x15942bd438b819a) (w 0xbfe17e82fe8af7 0xaf215dc30d0575 0xc3415c42bd861a 0xb0e29482c28573))) (q (q (w 0x375a5ccc52718fd 0x2bc691451f8a3e 0x2b261158ac898ff 0x25425a6c5231699) (w 0xce461d49518a0a 0x16562ae85949877 0x3102685c4471a15 0x5740f24c4182ba)) (q (w 0x348e186831c83cb 0x361215fc30d057d 0xc3c3834d5d8a4a 0x292e0af8a4a8e0f) (w 0x11a206c30d0819 0xc346764047861a 0x36162a8860899db 0x2b926aac30d1aa9))))))) (q (q (q (q (w 0x149c65545238a46 0x2546318895095cb 0x335a61dc3811875 0x15c5f445258a4a) (w 0x37406b816480af 0x112419d83b09957 0x1bd21d8ca390866 0x27ec6b98993164e)) (q (w 0x2c9e08e80f90a56 0x15a66bc5bd11d1 0x13e429f4dd7801a 0x387e6d488329c3b) (w 0x12c2292c5490a49 0x1024710c54516be 0x17641d74e2395ba 0x32d44434e259872))) (q (q (w 0x222427187fe9c4f 0x386665c8e189c53 0x38ae4cc8b1f1a09 0x41628381050a81) (w 0x1512716c4d71375 0xd3446c4e2f9666 0x38ce2318bed1c63 0xb0a71ac5bd1949)) (q (w 0x258c44e4e3787ea 0x203c08088d892c7 0x38ee11881669c73 0x194468286171a29) (w 0xfec39a89411266 0x11e444545198a32 0x38ac68a4887910e 0x12043f649419332)))) (q (w 0x17844424e2b9192 0x38fe2ed8d689c7b 0x1f6c3fd86170d41 0x218c002886710b2) (w 0xd43 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,11677712446),(5,1026919682631073927),(7,1026919682631073931),(8,73450656238788712510881960),(9,657604719695413264),(14,114910240563337),(16,109962371203209),(17,7674741834561635860620),(22,381132868086438622484051445136945460682762),(23,16617053857904990317674203731435069449),(24,138551150198940),(27,1139547609419415733),(30,14429536280),(33,134705812611288),(35,7708172398800109287982643586490397),(43,599229175598796675348692066443),(47,1032474637155697984122497769489),(50,12618090910408166268998),(52,66498447057536491931697290),(55,13892796561),(56,100949106390483070995275783),(59,309521584070535899066608844832),(60,1139547610225058000),(62,1121523865060548665),(71,9187577560622870315190),(73,16711983320),(80,921139219441970303187357958226),(83,15975249690491451768851),(84,117660227911766),(98,65289816507438526236926088),(100,7896030706401398538326),(120,8117544759873340907660),(130,1013427026764472460),(136,239463481981596754010443067477328622269839275205066781),(138,13624287371),(154,121508719665298),(159,11585073225236054728730),(169,343045836346270497761308086411737818660926),(177,1026919682631073959),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,1666466566462398514),(195,1324087979945549830),(201,1040432681274720431),(203,36573585135079579833532448),(204,1035923583082487942),(205,55012618834602977764950150),(211,5132066197314388150353245138157755),(213,55919534564749182701256838),(214,15705358563),(215,14362820694),(216,1253439),(219,1058466323519676623),(221,128103306305670),(227,1342104577746755594),(228,1342130966025822218),(237,851282595832750218),(238,1053944579064430763),(239,1053937981860438154),(242,30225396254380090508771338),(254,8265118744350733107257),(266,11879694480),(267,14698537099),(271,1139544311555612853),(274,11419330893278696252371847398253531304020580499485),(275,1094477526137757862),(276,2312442300355490579888528234397714),(284,950361788171845811),(285,1089971177462849682),(286,134704335896755),(287,1089973376620322962),(294,103916131229862),(295,563001634427650090),(305,309521584144417456451582492706),(307,1121530462735106249),(308,11437499272096421175334),(311,133605763907758),(314,73148683047312037668110543),(319,9298248970029465772060),(340,136351858475160),(341,3449203),(344,76473708765685620539818156),(345,1441220608355950633),(347,8966104026902922125513),(348,1414163272303001642),(349,1414163272303001626),(350,1414163272302936090),(351,423370803921633306),(352,9335174031210683580598),(353,12322888959833724805134),(365,8965964399367460831366),(366,11585118260682304167978),(367,120960977551443),(368,517282369375258673271751436169384034795554),(373,76473745623141674552754376),(375,104575551798932480008347677),(376,963865984279191577),(377,2515266397298923014271456770277404),(383,1139514620849135674),(384,927827291655487521),(387,436900844592824345),(388,34760565381074805980643366),(392,8412728729038245978269),(393,3394610784962907553862),(408,931043344219167655751412285492),(409,14794739153262386675778),(420,14020088512500852293692),(423,16617195862012337906097615703833329682),(425,299616551934922590019721297952),(426,247614002861602096447494873094),(427,1121529912375042229),(428,1139536065151500488),(429,1855549574715605080),(430,8523422700980582056135),(432,9335169527061367455956),(433,977398780709625990),(434,8486475169637500305608),(435,1035947225669755014),(437,75264561522086766345658570),(443,1058469622188753101),(447,3579064714900986708000),(453,12282052632),(454,299616552193190518950048956448),(460,2028466291749516073564784185065478),(462,123709823754443),(463,12175256455500821782538),(464,3039575),(468,8412728729038447386824),(472,599233709255209296722970951818),(478,1630361895557636173),(479,931005871208383140415272714336),(489,123709555286215),(491,108202698242201285848326219),(497,9039877491848988205263),(498,8265136760399987286172),(512,1121523315305160857),(518,423371354281426970),(520,3837359667078278545440),(521,100065894080566),(523,120408805433430),(526,12470404365078758055954),(527,136901546647657),(531,990912328840200339),(557,1139544861848600785),(563,1950092727270432806),(564,14631510227),(582,2434136767347830231678982132613144),(584,1121521666105204940),(585,1026940026482163865),(590,119861130412127),(594,139103322202320),(598,1139547610359202005),(599,5132066197314019215469570044534936),(604,9187505493132019638479),(617,986403780672307293),(633,2515266406971510306941989988876316),(640,1612413468148555846),(651,1135030266232520860),(652,343045836833087916638502274911358886871057),(654,1040450275608510665),(655,12765583798204147130397),(656,1835103),(657,12987052816778924777545),(658,34760565381073157921366066),(662,1026944424864342173),(677,194620672491619),(678,108211921663782136115421222),(679,16242262243),(681,1135043461982863572),(682,16242229475),(683,1859759),(696,1053937981860438171),(701,1094502817254269082),(702,4612167953619053944849),(704,1099011915244781735),(710,2454431560583041301546289728946210),(711,963870386017157263),(714,297137347494716228791800496162),(718,128108541313192),(726,130307229155533),(728,113259362132049),(730,124806113878154),(737,851282596369686674),(741,500916249595990120877827675837286534676546),(744,309517956149306867213540851746),(745,42041866003513379386973340070493716653),(746,130307833036972),(763,1842027226665984034),(770,9039467597754322632764),(780,2434178864865653283477311055216692),(782,9298280542513306992820),(786,13724918087124272185396),(787,1010270902270517682980094640178),(788,921139219441970303187357696050),(793,12322848430735546228806),(794,1139547609419653304),(796,1117027414004367540),(797,9335169527061367193780),(798,623997043402050974995499638963),(799,76171477315281164759933111),(800,9298276039463032750258),(802,940945655644524568167362011184),(810,73146875104243433854066857),(815,1026942225639629000),(827,202317119479825),(834,28454928446),(835,14351864145614343323654),(836,14942313105852063088706),(837,963869287847886934),(838,19949416044135956002979846),(839,14315123789751604543522),(840,15089887040847405711394),(841,309521584070567438007828676663),(842,3449143),(843,846779546028187787),(844,3547451),(845,309517352055422027111600873532),(846,3318025),(847,247604330274300416515931127814),(848,41875590764998665329784881825052295228),(849,3449113),(850,2434178864865468816020628893401122),(851,3547421),(852,3318049),(853,846779546028163211),(854,14794739135668052885538),(855,1094498968963309715),(856,28991799358),(857,819741454247182390),(858,11745312907),(859,117653515804689),(860,120406858768467),(861,136351656902713),(862,3186987),(864,1089970077414260850),(865,118209714241560),(866,1139544311555875029),(867,963866538062061654),(869,3121473),(870,3547447),(871,11843327642267988451354),(872,3416379),(873,29319919523412165397839901),(874,15101239470),(875,927827293534535741),(876,1035908187906162790),(881,9298001285247925452954),(882,3547457),(883,1058448728716075162),(884,2028448957264014187361744988487686),(885,1116992769656299574),(886,14647165200672710262850),(887,1094477525197996179),(888,133602676686911),(889,15052993570294320398402),(890,1089951383434608754),(891,14020088505352482938909),(892,702641815480746012),(893,1139536065151566024),(894,309521583849251543470790049826),(895,3187019),(896,8929237562002467578061),(897,1116972981198831736),(898,423371354281492506),(899,544987235649716256),(900,14429831231),(901,517249969341432039186687935647780430217282),(902,3514703),(903,3187027),(906,98967724851368),(908,1711502556964552764),(910,3948013103325701980174),(911,13651108587333000773682),(912,3579082729849184927758),(913,3416411),(916,3514715),(918,936828446616674440),(919,1053922586415644778),(921,1058448728715903115),(923,8006823760834809938060),(924,9150593986187910349000),(925,2312442300053332916468614301057042),(927,136355885244595),(928,136355885326525),(931,599233709292125307270466224332),(932,35063091988392191936053318),(933,8929215044004330725581),(934,1026944424595849416),(936,1445724207043969072),(937,14056855885013754511392),(938,119311374598343),(939,3416427),(940,264948790558054204299589271594),(941,1950092727538876448),(942,123708816728209),(943,1121530462131069129),(944,75264118786712700272099528),(946,130307833077937),(948,1612355193965133894),(949,11806479223652149010464),(950,6490997537323797552339409334370336),(951,168800160878671465421519274137336574099488),(952,13577366647034033340433),(953,15503900758),(954,1117021357562339383),(955,1860050425496617010),(957,114859759342597480827494432),(962,13208332681419164295238),(965,54408008319310178454085665),(966,122408203798455938494070850),(969,100949254004974105169363023),(970,990912328303329419),(972,837771247731761298),(973,4612167955269932269616),(975,1026944424931295389),(977,15101198425),(978,1441184319908610073),(979,102816485294234),(980,9150404814659709632569),(981,1053937981860438159),(982,13892731023),(983,12802463769505168965646),(987,114852565067372739238002739),(1004,684627416971264024),(1020,102266997989522),(1036,284755528844466903997535723546),(1037,1117027414004408500),(1039,819735405792378934),(1041,837749804301860922),(1043,927821796849270862),(1045,14315123807345938333762),(1047,981864992377716826),(1049,1008886590141939808),(1051,125903880405126),(1053,37783396497499936804028478),(1055,1026919683100868776),(1057,9003105606939157643476),(1059,4464575988282283245624),(1061,1135006073687965820),(1069,3579091737048439570464),(1091,8265105217604838694970),(1164,1094495120471548102),(1165,13429788191944845393964),(1166,11678122033),(1167,1504255607157899334),(1168,196819561537603),(1169,196819561537571),(1170,125359158403281),(1171,981904030141407378),(1172,3383655),(1173,1117019166458323040),(1174,9150621011629736509529),(1175,423372453860212768),(1176,1121521666641600657),(1177,3449209),(1178,36573806500511513279987737),(1179,1657393389329047629),(1180,1441204111319236625),(1181,12215238719),(1182,120960977551507),(1183,299612622926008835875686055961),(1184,5111781311528204629397266617581624),(1185,1693419988130259032),(1186,27716730942),(1187,1103507267595632840),(1188,133605831188693),(1189,4464634535077439062072),(1190,23690199102),(1191,3579091737048506679328),(1192,9335147004664445837516),(1193,2028448957264014187371642338213922),(1194,3481959),(1195,4243165518152533098566),(1196,4464634540025644253246),(1197,4612167954170420625456),(1198,12550643854),(1199,1026940026280878283),(1200,9187568541327712297144),(1201,188030850416707),(1202,28723363902),(1203,1116978477548412987),(1204,12483739711),(1205,12483674175),(1206,13577348622738778431536),(1207,75264635291046463315312792),(1208,1094477525801844870),(1209,282280554095039643588122443794),(1210,1042418959786412277014991396902),(1211,1441220604195176496),(1212,11806195462790361382941),(1213,103369872980075242456801334),(1214,23287545918),(1215,1139539362880913579),(1216,37782437010074333683646490),(1217,1026944424864342170),(1218,1139547611231568050),(1219,123709018415257),(1220,309517654397566396361548759069),(1221,1544801199621603384),(1222,10268360758),(1223,788214607453536334),(1224,13892968602),(1225,963850593868234838),(1226,1134987380043858044),(1227,12550848575),(1228,4464580491881910616120),(1229,1441184870067208224),(1230,3514721),(1231,3481935),(1232,3948017612972844769342),(1233,9187577554574884929689),(1234,37782879894080931154362397),(1235,3383643),(1236,240188780772735502628699062304),(1237,3121499),(1238,1134987379708313724),(1239,837755852756664378),(1240,8412728729038447321295),(1241,1139536065151566031),(1242,28186492990),(1243,1026919682631098536),(1244,1139536065151606984),(1245,1026944424863801489),(1246,106393368120734182340739104),(1247,139103590367388),(1248,76473561110659443088392348),(1249,1026944424327389391),(1250,981902378725531702),(1251,125908712865887),(1252,7822338331537795268742),(1253,15101263965),(1254,1121521666642116812),(1255,36574286084318489246892064),(1256,6604362253341659758617),(1257,74959009054180370175803424),(1258,16980418780),(1259,3449175),(1260,3383639),(1261,34759975017706604842237978),(1262,842273196279382070),(1263,4929066278123741773621262914387994),(1264,1117010367546572857),(1265,9335115476167445512380),(1266,9150593984536427307062),(1267,2892119),(1268,3416445),(1269,4612208494815015043152),(1270,1117015865104793657),(1271,13892796555),(1272,16980418748),(1273,14020088512500852416604),(1274,1139547611231617208),(1275,133606032556210),(1276,16309330098),(1277,102814740168794),(1278,119858981978175),(1279,7707932213048846196503123417858108),(1280,1135030266030686301),(1281,1139547611231649980),(1282,1139547611231699122),(1283,1445724207648047164),(1284,74053679865639836745924640),(1285,3383631),(1286,1630371791766306890),(1287,2842967),(1288,1139547611231748312),(1289,136905573990457),(1290,990912328639307915),(1291,8486484121853924925523),(1292,8929260079443331440723),(1293,138548934582331),(1294,1035930179346415677),(1295,1089973374874959933),(1296,138550143320125),(1297,1612355193964904486),(1298,95667310641286),(1299,8634085096041432768608),(1300,16309330130),(1301,34760417753075723381891134),(1302,16711983288),(1303,3481969),(1304,1117015867252916313),(1305,1135030815786868892),(1306,3039553),(1307,136351858475181),(1308,8634062630277010899082),(1309,1715905546915610656),(1310,37782916841616125345742908),(1311,1094478076094660755),(1312,3121529),(1313,37783396497499936804012088),(1314,284754923200821343185275166746),(1315,788223404419432497),(1316,119860593279071),(1317,2028404386284037923462673126735878),(1318,1058466873409495179),(1319,3416435),(1320,13651153631026661179442),(1321,1008926723457204320),(1322,136349642858551),(1323,76473745663674071132086487),(1324,120960977617083),(1325,123709555384477),(1326,11806461176817576706080),(1327,1693419987257720888),(1328,1121529913046163637),(1329,3468402267056396288026),(1330,106390084249006641569333277),(1331,76473745663672971553325268),(1332,1094495670428459155),(1333,109416789780675346681192522),(1334,3481963),(1335,76473708765686722736128212),(1336,1121520016770400409),(1337,1094498968963571890),(1338,15369650290),(1339,837768498281513018),(1340,1134992874514653275),(1341,1121530461929537689),(1342,103366643761299),(1343,9298248997517256466510),(1344,1026944424797208783),(1345,76171514204269013838307544),(1346,1711436585058926652),(1347,3023191),(1348,599231896087867832412541731028),(1349,1094495120404332698),(1350,1657393389530382384),(1351,3449191),(1352,623997044361362754163825082568),(1353,15100256337),(1354,1103514961828012178),(1355,1026944424662982860),(1356,1053954476615262346),(1357,1121521666642092236),(1358,136351858401432),(1359,120410617782426),(1360,5111783787408357469091297985413264),(1361,1121521666642116753),(1362,1026944424931451080),(1363,990912328303599755),(1364,13872496542762007986201),(1365,136903694680169),(1366,136903694032953),(1367,833265998635532440),(1368,9187577553475574890696),(1369,1914089222441615402),(1370,202326044966960),(1371,1013423729169449105),(1372,1116992772810154000),(1373,113809252499590),(1374,125908712800351),(1375,226506643734576),(1376,127008224428127),(1377,12617998490),(1378,8634062628074497925258),(1379,1117012568180719711),(1380,8966135536155247419546),(1381,8043708237934213775455),(1382,109417084843002236905455690),(1383,123709823836371),(1384,9298280542513307254996),(1385,10335953035),(1386,981897980679020598),(1387,981897978665754648),(1388,9298140877039728304144),(1389,15101264077),(1390,1117016417008984216),(1391,309521584107429387213960642585),(1392,14362992726),(1393,1139547610225057937),(1394,12765628834750780792858),(1395,1204366),(1396,125908444364895),(1397,117661570023519),(1398,129206979248223),(1399,7896134285344537362527),(1400,1094477526070542490),(1401,15101296841),(1402,9335169527061367455961),(1403,990912329109119178),(1404,1053959974374162527),(1405,963883579619401744),(1406,123314123386407213708361757),(1407,119861130149983),(1408,981902376712265752),(1409,128657558978707),(1410,4612154445020805701649),(1411,28413151371725998391779357),(1412,423370802713567249),(1413,73450324125320197769986182),(1414,1135011021960085660),(1415,1058469622188712090),(1416,133605831123122),(1417,1094498968963555482),(1418,1139544861244612796),(1419,136905573990569),(1420,1135011021960126620),(1421,1094498968359362743),(1422,123709823754385),(1423,37783396492988639521259576),(1424,3579091739248066805792),(1425,8929206035155875692742),(1426,4237642504136466479389822913818292476390613026),(1427,329429556983252263500059564916475475722272),(1428,8634067138824709456076),(1429,11806479191216153165853),(1430,1121521666642018508),(1431,1058466323049701515),(1432,262473513392650549699564290058),(1433,1026944424662892697),(1434,134702725243050),(1435,3505147116622755110937),(1436,1715937986267111512),(1437,963870386151424146),(1438,1099011914909311159),(1439,842273747042099354),(1440,1657384043413250121),(1441,14698127502),(1442,133604756594739),(1443,1657384043480358991),(1444,247724370334842905),(1445,8966176068551893532811),(1446,12987052816778052313120),(1447,106389936675054052161355801),(1448,27918057534),(1449,37782510954694209008042013),(1450,1008924523830001760),(1451,12013617286),(1452,8966135548799832473746),(1453,25569247294),(1454,4612208495364099768382),(1455,15101239504),(1456,73450582456316567458594962),(1457,9335151509363786260680),(1458,8929066404873044705419),(1459,8633918497494601515146),(1460,1053958323832209555),(1461,4612167947571941343249),(1462,37783211921947516931080224),(1463,3514711),(1464,12322888965331752706122),(1465,8117522241875204046988),(1466,936862535503691847),(1467,119861196963930),(1468,423372453591834674),(1469,13624361099),(1470,1657393389530579024),(1471,981868288160776225),(1472,118761685926023),(1473,15369437304),(1474,3579091739248066805785),(1475,15101296729),(1476,8486470663288825380953),(1477,120960977158227),(1478,1121523315305275561),(1479,145657470096019569166547312004427082432546),(1480,1441204111319179281),(1481,75264635318071910108684488),(1482,1878064824006098994),(1483,623996742240588306150480822446),(1484,12322906976431257542726),(1485,1139547611231781084),(1486,8634058061797673951294),(1487,3724368744495445259213762556098501381221564482),(1488,15369625702),(1489,9298276039463033012434),(1490,990912328639324365),(1491,14698004619),(1492,100616992014470),(1493,12282347658),(1494,134705275699413),(1495,12282052694),(1496,1139536064882999453),(1497,1008892086827352125),(1498,13872514559911175979064),(1499,15089999657227509891106),(1500,3579091739247529934880),(1501,9187505493132019638417),(1502,15235211402),(1503,4612167960768430080062),(1504,123708749971630),(1505,1139547611231699154),(1506,76473745605103084304244904),(1507,436899747296043070),(1508,1121521666105114777),(1509,9187505493132288057501),(1510,1666466560019808338),(1511,76473524203656097062863002),(1512,120960977551547),(1513,10268786742),(1514,1089975025887764626),(1515,1089990971021205705),(1516,1139544861848600780),(1517,202324166148144),(1518,136904768684089),(1519,114857140314784724117061689),(1520,1094478076094898330),(1521,563001634427633696),(1522,806196014372839450),(1523,3837283089390395326496),(1524,599229175598864247485581377675),(1525,3039579),(1526,1540294300586934359),(1527,117659959230603),(1528,8929066404872709161106),(1529,101167352037514),(1530,11806461196059500052505),(1531,120409141239978),(1532,1139531665762648237),(1533,1711436585663029340),(1534,1396214294936748087),(1535,916177787583101432530488442964),(1536,9298249004114326233178),(1537,118761684885575),(1538,139104597278893),(1539,8965959886421984624774),(1540,206716307021912),(1541,1121521666306465887),(1542,4243179011357081313305),(1543,1058449279075721355),(1544,1855517135095595040),(1545,8929215044004330766538),(1546,8929282601297611768013),(1547,1049465171377447046),(1548,63145347823023719496319548222385512474),(1549,3579091739247462826013),(1550,119861130420319),(1551,14631485535),(1552,13651113095330943262770),(1553,1585320401323024416),(1554,9335174031210079281335),(1555,1261583),(1556,11806479191216354689056),(1557,1441220604195110944),(1558,29319919523410516331724826),(1559,1139539913106481325),(1560,1139547609687875765),(1561,8929215044004330766411),(1562,8929070911221921120426),(1563,12215238750),(1564,1090000867967975594),(1565,1135044011537080521),(1566,15101263953),(1567,7707625163717375634074549757550624),(1568,30225285546889652440727562),(1569,139103322202328),(1570,4280162592940142247998),(1571,15772074078),(1572,120409074057386),(1573,968375636925513896),(1574,990912328639283375),(1575,130306826453197),(1576,842269349062525062),(1577,6936818041062713081990),(1578,103366643761291),(1579,13577366647034503503951),(1580,73450287285873046319087750),(1581,1693419988130259000),(1582,15503638591),(1583,19109822912278910582534009236425588762),(1584,76473487157030168680571050),(1585,995415378779332754),(1586,1139544861848338604),(1587,102266326270010),(1588,102266326302778),(1589,788210208400785510),(1590,1089998668676251814),(1591,1135028616763613340),(1592,1008891537675518010),(1593,100067302817846),(1594,134156727500975),(1595,123709555343453),(1596,9150287705671201398812),(1597,9150566928848098377817),(1598,74961887327282899469860920),(1599,12617998483),(1600,6774904225824438227951665614864398),(1601,1121521666642018461),(1602,1013422628717961364),(1603,1761343),(1604,96217066496016),(1605,1099011912359174291),(1606,842266599142539398),(1607,1135026963334570077),(1608,9298248963432396005392),(1609,15100256345),(1610,9298172442927037055132),(1611,1139547611231781052),(1612,8486321992267675230262),(1613,15100223569),(1614,819754099772031039),(1615,6494042137350181625991),(1616,788223404620783751),(1617,1026944424327389329),(1618,1657391190574424112),(1619,1139547610761617589),(1620,436899747295846425),(1621,12282323082),(1622,990912328639144093),(1623,76473745623141674888298696),(1624,626466575550026989830371754123),(1625,9187528014429429596364),(1626,9150422813659485626426),(1627,9150548930945954291766),(1628,74959009283906837427200087),(1629,828762946549137542),(1630,1117015863091470423),(1631,1117015867252736089),(1632,117112015798416),(1633,120407731691654),(1634,9298212923638247186507),(1635,7896134288640320413774),(1636,8302021236950171861131),(1637,8597218685024632193230),(1638,8634085150470546735193),(1639,8929233021562488823895),(1640,76473561155699287719903404),(1641,12282347606),(1642,941344690761965702),(1643,1053965466496508000),(1644,1121514518809747640),(1645,3800466176732373311520),(1646,1121522216330772632),(1647,846779546028163206),(1648,117659958689855),(1649,927841585306673206),(1650,1026944424796725402),(1651,1026944424528707788),(1652,8412728729038447386839),(1653,8154438261760695328822),(1654,423370803787333661),(1655,14630510679),(1656,37783211921947516662448157),(1657,5111627768877078357285844914798621),(1658,12214648886),(1659,120410617364573),(1660,15772074038),(1661,2535548817784198423396314847182882),(1662,810742502202146832),(1663,9298194954321929101383),(1664,6494042135150420148363),(1665,36573806468986317969023032),(1666,1135043460975263849),(1667,10537255051),(1668,11745337483),(1669,1013427028308377744),(1670,101167351873674),(1671,828762948495360138),(1672,101167352111242),(1673,1008919575893114961),(1674,1117025763930816617),(1675,1117021365884239977),(1676,1116991675178483832),(1677,14698274955),(1678,136351186878542),(1679,103371422700298190545748056),(1680,13355924648408021327914),(1681,1441184870067273776),(1682,13651113095330339184727),(1683,8412728729038313152669),(1684,1135043461781430389),(1685,76171477310752275358351477),(1686,465521978879489530049099808910),(1687,124806650757288),(1688,702640710801121296),(1689,1089984369185931345),(1690,9150404784419448447030),(1691,15705333935),(1692,5111783788315420777692592915284168),(1693,1099011914909573335),(1694,1094495120471548039),(1695,990912328102273181),(1696,68915671624569631903293594),(1697,1094478076094898346),(1698,1094477526137757831),(1699,247613398103517356856889974818),(1700,106389936675052950703570969),(1701,12618117945200271351833),(1702,136903225057464),(1703,102816283967635),(1704,1860049874130239575),(1705,37783396492988639789695036),(1706,1396179110363332663),(1707,1139513522210095258),(1708,1094495120404078731),(1709,121506236194840),(1710,827014676888993628745944915982),(1711,83572481417240),(1712,14497218655),(1713,810742502202212376),(1714,14020088505350335438901),(1715,927840490828922958),(1716,12483674206),(1717,1139547611231748280),(1718,8486484121854260568154),(1719,8265123242997524987979),(1720,554653358258817627955743113248),(1721,67707889381477186628796509),(1722,1008905284121591904),(1723,47153494062834282639663137),(1724,702645114417979425),(1725,4243174508307478405146),(1726,1035926881885814886),(1727,28454928443),(1728,1094495120404390089),(1729,136904298659993),(1730,1099011915513651410),(1731,96723363782084074471358512),(1732,113261912113215),(1733,1099011913835569335),(1734,15975317251085214089241),(1735,122408351372412926619615298),(1736,549957784193497929607120731413282958934050),(1737,806196014507032631),(1738,12617998493),(1739,85771571437601),(1740,297140974715023048830978760738),(1741,123315045737123898500644930),(1742,6863017558368784269427),(1743,102816082534545),(1744,113812004118673),(1745,13208332681419566997542),(1746,11745312913),(1747,1914089222441812010),(1748,10537279627),(1749,1099011914439475347),(1750,1121530462734844057),(1751,117659489091670),(1752,4612167957469895024682),(1753,123709555335313),(1754,8412728729037775806609),(1755,8412728726288996737169),(1756,1026944424595398801),(1757,1026944420635943057),(1758,1053955570891857998),(1759,68916778546300497022845068),(1760,8966135553199758000274),(1761,1117005969499996217),(1762,1139544311153205436),(1763,7895994656711577985110),(1764,1026944424595849361),(1765,76473745663674069051441309),(1766,2028481146123219314910669719347234),(1767,117659488927822),(1768,76473708765682324488282265),(1769,27716730939),(1770,810742502202245148),(1771,73148092724462484783751307),(1772,3579091722753446117405),(1773,10884029392041627942946),(1774,139102986346675),(1775,1121531012490952889),(1776,539769061058762446553242501160),(1777,15772336214),(1778,156546505898354161178027518096747805097990),(1779,113648177664765879021682744),(1780,9150512885652569923662),(1781,9150422813660022513722),(1782,1139547609419407541),(1783,114857251076358489888112700),(1784,9298275989428407902297),(1785,9298086840441269624910),(1786,9298122867041077305433),(1787,871584748658466979382133751840),(1788,8486186877131357364311),(1789,1135035762783133774),(1790,510078449900788743051032592446),(1791,56826155056903920744022156),(1792,626472924476817994559859818664),(1793,9150593986187239162008),(1794,123314123386405015289085977),(1795,8043708243429020115022),(1796,9335174031210079535288),(1797,4612208494814343954494),(1798,7896044216647773003834),(1799,12349530250),(1800,14698029195),(1801,1040432681274458250),(1802,37783396492993587726450750),(1803,53198934853679317580349574),(1804,41210733284100871126593184852953718840),(1805,41875712504025755062542034570303963192),(1806,1139534415481471184),(1807,8264848490437457002592),(1808,9150598488137800417432),(1809,74961702814823761507975312),(1810,73148720008353628869181578),(1811,9150548933144977547322),(1812,8043618171438351753274),(1813,8486466127797655748697),(1814,1026944420367442013),(1815,1026944424058912921),(1816,8486484108109022879815),(1817,846820508149126330986011484239),(1818,13577366654731286274096),(1819,12322888959833657188366),(1820,8486484144393913065499),(1821,842273747645841542),(1822,102266326073402),(1823,15772106846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33562a28cd501ed 0x3906477847911a1 0xd52721c07f1685 0x81a00dc5750036) (w 0x161c6be407580ea 0x254a1aacd2b0c9a 0x19bc1de84450c3e 0x20224a9c2e30dee)) (q (w 0x2a5c1b24c7998f2 0xe32722c42906ee 0x185c2c3848b07f6 0x22443ef888b0f7a) (w 0x5d432a438d912a 0x2c962e88b248cab 0x132a723c5df1ad1 0x14741a04e498852))) (q (q (w 0x346423c8d748a3b 0x221c44b4d198d16 0x24fc1f98e3c910f 0x392e26f88de9c7b) (w 0x2b92726c5e1116d 0x13b41124e4f8202 0x225c1c68898844b 0x1fc42c38bb4871b)) (q (w 0x122c4968df10f0e 0xb0a4a0c941128a 0xa5c3ec42c387e6 0x14ac14b8c7c976b) (w 0x28843504c7d8fb6 0x28942958c7d1b52 0x1a8606b852b197e 0x39461d5811f09a1)))) (q (q (q (w 0x1fd43f68e150fe1 0x42c5934e15852e 0x394e0ab8c88964f 0x50c08e81550fb1) (w 0x146272ac0d71ca6 0x32fc0418c89176a 0x1a8472a81430a56 0x14640908b268a33)) (q (w 0x1a8472a852b197e 0x35c70d451981ae 0x89414b87ff1b52 0x208444a87df071a) (w 0xc3444c888d1106 0x89628c852b197e 0x14ac65f8e151281 0x1f7a112c225071b))) (q (q (w 0xc341c646a182aa 0x89628c82250d42 0x73c0d68ac90615 0x36a45788b4b0596) (w 0x31f45d48233023a 0x80c59a438d844a 0x31d431f8641044e 0x1902101c2330aae)) (q (w 0x8cc5a581ad1592 0xe324a0c11d0a33 0x38f21c6c2250406 0x2b2644887df052e) (w 0x35a2593c30d12d6 0xb645fa4b35871a 0x178444288bf0fc2 0x2fd65da8e189753))))) (q (q (q (q (w 0x251436d885b1751 0x32fc59a838d164e 0x5541c5438d8a56 0x54a4a0c941164f) (w 0x14ac65f8073010a 0x118c1f48b7482a7 0x323c02d8dfd0a6a 0x2dbc0a98d070286)) (q (w 0x32fc4a289650e62 0x54e0418ba70a56 0x2cd40a980d717e9 0x25040d786a1061a) (w 0x54e0708225071a 0x23643f28297108d 0x54e0668152844b 0xe3641e88a70ba1))) (q (q (w 0x18fe0b4863f1975 0x215a4a0c0d5035d 0x352c230811d1716 0x135c07088551756) (w 0x1e444ec899d1a92 0x55414b86510f0e 0x217c2c388630fb6 0x3845184791819a)) (q (w 0x13423c8c52b0f22 0x17459e8dc10cea 0x2d2c16582cf035a 0x38406b8a25023a) (w 0x19d60a987910466 0x1e4616682fb1961 0x209a4ecc11d0d69 0x1b6449f83f30bc2)))) (q (q (q (w 0x276406b87d9176a 0x33472a4a31819a 0x19d633a8a31166b 0x25ac066830d1591) (w 0x3343504a318cea 0x19d618686751462 0x1e463c881cf1961 0x3652518c6750009)) (q (w 0x8c40b24ac985fa 0x37025bac2cd0596 0x3540644ba98466 0x46408586f88193) (w 0x2b406487d8976b 0x81c104892e98fb 0x337c16782d104ee 0x1dbc7264cb183aa))) (q (q (w 0x2dbc604896317da 0x25144b2885b0f0e 0x8945c584609a0f 0x2c846838b6f09ae) (w 0x32c40d7866512ca 0x20c07080cd197e 0x28c433a81530a56 0x216c7038b20844b)) (q (w 0x7bc6524b8b8bc2 0x1bcc2fb8691125e 0x256414a828f088a 0x161c4908923108e) (w 0x30244da8a8f0ece 0x6ba491c9450f0e 0x2e2c23c8c0981c2 0x2e2e08e8109023e)))))) (q (q (q (q (q (w 0x2c841fb83f91245 0x19d45c54923929e 0x1832112c2251462 0x3243f144238846) (w 0x9ec06d8cba8193 0x3245ba82d1063e 0x1b6c49184790916 0xfe408840c9928a)) (q (w 0x253c59086db0416 0x2322088c945125e 0x44423c892d01aa 0xbec4db880f033a) (w 0xb3c6ab82d105fa 0x23cc36c823116ea 0x32441c88a511e2 0x3543ec40c98a56))) (q (q (w 0x11e424581af01b6 0x216c72641119246 0x11e44a0892c9717 0x14ac06481111716) (w 0x894518867502a6 0x59c0b282ce8193 0x11e42458c7c8223 0x32405686d91246)) (q (w 0x133a064c675044a 0x1ad459341538a06 0x1f52112c0c91462 0x334084814f02aa) (w 0x2cd40668bf48ceb 0x89433a80ad1462 0x89433a8baf0192 0x1ad443280c98192)))) (q (q (q (w 0x89406b8702844b 0x9046a342258192 0x30b438283f90876 0x1b4c28f831f1642) (w 0xb5c26f8dd90202 0x259439489450db6 0x137461f451f861a 0x25143cb8be305b2)) (q (w 0x359418f4675861a 0x248e08e82248da7 0x237c28f81091029 0x225c47e88ab108a) (w 0x3241128923023e 0x248c08c87029247 0x2052496c2250192 0x22ac422851f020e))) (q (q (w 0x1c0c46f889711fa 0x32449682251246 0x32449187030236 0x4743814225844a) (w 0x36a438149238232 0x55c40a87d101ae 0x3260648225029e 0x1c7a112c34d1175)) (q (w 0x894483471f882a 0x1db2112cbed08c6 0x2dd23b6c9450db6 0xeb45f446ab8d56) (w 0x146431f492d801a 0x105e22b84168a33 0x2ce05980b50c25 0x18fe0ab81550f61))))) (q (q (q (q (w 0x28c608e814f1769 0x3792593c5491a41 0xc0c33e44198832 0x2a04290467d980a) (w 0x2cd61d18a9a9503 0x1d225bacd0b0865 0x1da22cc45908ba 0x1a0c43188671442)) (q (w 0x149c45b4b8b90ca 0x149c3e14bf591b2 0x29fc2938c00985b 0x28d651a8a509803) (w 0xdec1d5808507cd 0x195c15684b102da 0x33cc3ff4c3f84ae 0x30fc5404c7d8d06))) (q (q (w 0x270c06680d701ba 0x6b430585211622 0x32ec66189ee987f 0x35c06e8c3f04f2) (w 0x27bc10b816693df 0x20da4f7c0d701ba 0x35c4f78217842e 0x14a441349ef81ba)) (q (w 0xb3a61fc0dd175e 0x346c61f4cb183aa 0x27bc0d686af15d6 0x1402661c5d913df) (w 0x9cc016860b08ba 0x196432e858504f6 0x19c433986150b8e 0x2a6c49489e90d46)))) (q (q (q (w 0x22f436d86dd0dbe 0x200c49a8a1b1856 0x209445b8885117e 0x54429488b31136) (w 0x13ec6ad81af041e 0x2d2c57d84d709f2 0x47c5698b0f09a2 0x33461f8041075a)) (q (w 0x330c574852101ae 0x286c5b6445d93de 0x38422e450198fa 0x35c5d481ae88bb) (w 0x33bc24e85d9035a 0x108a22ec45d01c2 0x11a45d144238c62 0x2f9a318c497091e))) (q (q (w 0x27be3418587052e 0x8d611a842d0c25 0x1ef25d4c5e104dd 0x24e618f89391a62) (w 0x2fa6006812517d1 0x135426884f50865 0x7fc2e944d58a42 0x10841b085d502f2)) (q (w 0x174e29084f91652 0x24a61fc5e110b9 0xe9c2654c7d892e 0x1a0c14b85009987) (w 0x7fc40d8b148a03 0x2c5627c8af502f2 0x2bd458a82750ba9 0x9d6290870109f2))))))) (q (q (q (q (q (q (w 0x14fc4e185e10da9 0x13e44ea845d04ea 0x46c2134cf38a42 0x33ce0708cf2884f) (w 0x12b429f83e11825 0x3843808cf31536 0x148427c89d508ba 0xcec1e28c128e03)) (q (w 0x135408f8aee878b 0x24d43f04cf3927a 0xf142d785d4926b 0x1c046798af5162a) (w 0x37422e852109f2 0x16be29084f90a82 0x2c5646785291179 0x2bbc683c11b1589))) (q (q (w 0x275454d8c15074e 0x37429084f919e6 0x1c0407085af0a82 0xe9e22e852109f2) (w 0x16be08d80b1099d 0x5b465d80cd0559 0x3742d782ad82e2 0x116459c45af9ca2)) (q (w 0x16f433685870a92 0x1cbc36c86f50c2e 0x11664d689930e06 0xeae08f83ab09a9) (w 0x176406e80d708b2 0x16bc26b845d074e 0x2dd4290445981c2 0x22dc49a88bc8b5f)))) (q (q (q (w 0x2e9c57747018a52 0x24d622c80dd01ae 0x2bbc49a808315d5 0x38422c80dd01ae) (w 0x3741d58aba88b3 0xeae07080d708ba 0x15246de82ed1479 0x22dc45d88bf1006)) (q (w 0x201458288d0926b 0x2be449a852907ea 0x135c27d838f075a 0x47c29084cf09aa) (w 0x24d661d840889ab 0x2a6c550858509a9 0x2b4c57d85af1992 0x2ba42908aef023e))) (q (q (w 0xe9c22e80dd01ae 0xe9e07083ab08b2 0x112c54843ab983a 0xeae07083aa88b3) (w 0x127222ec6831271 0xe9e1d383ab01c2 0x22221d5c11f0f29 0x22fa26ac8850a4e)) (q (w 0xe9a2d7c8e10a4e 0x177c57547958bba 0x2ca21d3c795074e 0x3841d347959986) (w 0x24e62a18520874f 0x201a51ecc2d0f7d 0x2b7a548c8030a4e 0xf2c57a4aa18d06))))) (q (q (q (q (w 0x150455dc497152e 0x27242198a1495bf 0x2ce60c08582960b 0x28ee3418a3b0cdd) (w 0xddc3c3840b0eed 0x14842378a970c9e 0x1dde5d28b2886ef 0x14841b085ad0ba5)) (q (w 0x88c51a897686c3 0x2f9a2e9c20f050e 0xf8c5584a35841e 0x125447f834087c7) (w 0x29044f94b75892e 0x23ec47f88f706aa 0x5f40bb817b1206 0x23dc2c389ea86ab))) (q (q (w 0x240c47f8d2911e6 0x27ce69c8ab093d7 0xe32520cac117e9 0x484561438d8b7a) (w 0x286c1768899174b 0x52c3d84ba785a2 0x297c2eb8bf4985b 0x51c59586df1266)) (q (w 0x2b5c145846f0d06 0xe9c56a85210932 0x21b2661c5af158e 0x273a664c3a719d6) (w 0x34a440682ed028e 0xea4675c6831206 0x148427d84f908de 0x10a451483a899e7)))) (q (q (q (w 0x12646ad828b19e6 0x148424784f716ea 0x342e29388da99e7 0x226a690cdbd0b7a) (w 0x20f2698c683173a 0x188469886fd150a 0x27a433989cf0c46 0x194417684d70dba)) (q (w 0x51c59586df1266 0x2a5c2858a910d06 0x11bc55e89b90b5e 0x356c6798ac70516) (w 0x24e466485210932 0x142c54889b91986 0x33cc2908abd152e 0x22e2310c9391992))) (q (q (w 0xfd43a849399a16 0x1f54408820f1722 0x273e40b88030f66 0x20da310c6211ac1) (w 0x3874290483781b2 0x51c0678ad69987 0x2a143d086e51656 0x29223d0c68305da)) (q (w 0x10945944a498bb6 0x2a942a14b298676 0x1884574849d1993 0x32c57746218a42) (w 0x34c610787009a17 0x1f8269cc529117d 0x2ea43104d478902 0x5443d94d498a42)))))) (q (q (q (q (q (w 0x5c43204d4b828e 0x15f446e4d5782ce 0x9fc30b8c91121a 0x16f42c38a4284ff) (w 0x2db41768811101e 0x8a13fc68304fe 0x8e2908ab70102 0xf440118d4b04fd)) (q (w 0x219c6ad84d70a36 0x1e7c2f083a70d76 0x150c24c85dd0cbe 0x1884290854516be) (w 0x178443240239a92 0xd52011c6210046 0x126426b8d5b0516 0x21dc2ee85450a86))) (q (q (w 0xe9c290802311fe 0x1482011cd490c42 0x188461f802306b2 0x5a60b48d568047) (w 0x1eca1aacc2d0fa9 0x1a0c64887d319e2 0x18842ec802286b3 0x5a606c81688047)) (q (w 0x8c29083a90a85 0x33cc2a143a99ac2 0x14846b083a910ee 0x1882011c023074e) (w 0x14821d4c023183a 0x85a32fc3a91992 0xcfc25880c70196 0x18846b083a90cbe)))) (q (q (q (w 0x149c46e40238046 0x12542a242179176 0x8c290849d0753 0x8c1d485208a4f) (w 0x149c2f08aff0753 0x1886107895a8a4f 0x27ba1acc3590fa1 0x34e4468465f841e)) (q (w 0x201429488029487 0x2740fc806a956f 0x14a445d406b8132 0x1c0446441f9919a) (w 0x2a1452f8af90bae 0x24cc33986510bce 0x2cac36e86df13d2 0x2adc5218147174e))) (q (q (w 0x13e427d8d5b162a 0x2bcc237849509ae 0x1a0c4c386bb0a8a 0x149c01183a70a42) (w 0x2a12380c5dd0dbb 0x9d46614aff85da 0x50c0448b0a84eb 0x13e45d184c50986)) (q (w 0x17644c38af3035a 0x8c19b83a70a42 0x22638085270dba 0x149c0a184c707cd) (w 0x15141bd8af30dba 0x2e2a1bdc0230a42 0x1aec1bd80811a96 0x2bcc23784fb1ab6))))) (q (q (q (q (w 0xe9c29085e10a8a 0x22436e85270046 0x1b7413a852686f7 0xdea044c0890752) (w 0x14840118089130e 0x2261ae89188047 0xba13ac61516d9 0xbe07580ed0176)) (q (w 0xe9c437852910d9 0x1f8429487e28177 0x2c5c557860a81db 0xa94516435d8cba) (w 0x1eea1bdc17d02ee 0x22121d4c86d0cee 0xe9c0548529181a 0x2bfc46844c78176))) (q (q (w 0x307a293c8051196 0x8c2908545092e 0xe9c1bd8aa48dbb 0x151425584a70a86) (w 0x8e36e80230a42 0xd9236ec68319e1 0x12741a084491582 0xf24290853d157a)) (q (w 0x27bc52047018046 0x33c1078ad702a2 0xfa43808407147a 0x2b1c0118521093a) (w 0x8c1f4865e9483 0x19b43658b908cbf 0x18ac56b85af1a42 0x1964067827b0c2a)))) (q (q (q (w 0x101c1c18d4d147a 0x14f4520870117ae 0x1274011852109ae 0x83c3a88b908cdb) (w 0x82c2c88de08d97 0x28bc54685ed041a 0x138c27884ef0c46 0x2cac3d08a3b0dc2)) (q (w 0xfa4341814705da 0x2b54145849d0046 0xfa43654701874e 0x36a456546cb8046) (w 0x3643808a9101be 0xa2c3658a3d093a 0x348456383a715aa 0x12642a047019272))) (q (q (w 0x1c043d0cad70ea3 0x19b42d7849d0a42 0x24e62a085208e03 0x278c5b181511411) (w 0x2a5c65183cb147a 0x1a0c2a0846f091e 0x148455e849d0046 0x2b1c1d38ad50516)) (q (w 0x14843d087010cda 0x1482380c66d093a 0x37c56547518ea2 0x15023d0c49d01b2) (w 0x14843808a09892e 0x2bca380c66d093a 0x19b629087010cda 0x8c29089491385)))))))) (q (q (q (q (q (q (q (w 0x2e82380c5dd035a 0x54438088ff0cbe 0x183c17689d08e03 0x11242298d4b0f66) (w 0x1f243e989c30f3e 0xffc20183a70f76 0x24124e8c0230a42 0x1c044e84a3b8cbe)) (q (w 0x1c0633685dd035a 0x3414365827f121d 0x352c1ac820f17ce 0xfa41d386830d76) (w 0x8c290866d0806 0x17744f5879f01ce 0x135c1ff83e90e02 0x9fe33680230a42))) (q (q (w 0x9fe13f80cf1ab5 0x24746ad8d4b13dd 0x14341f485e1019e 0x14f420189b31742) (w 0x26cc47f80230a42 0x8c290853d04fe 0x28ec487427f8cda 0x83c5f38d050d96)) (q (w 0x1aec01183e90d06 0x1c060a883a701ce 0x1f243f581510cbd 0x123c54b8b751742) (w 0x8c20183fd0a82 0x9fc29087510cda 0x20145998a5a84ff 0x1484365857d1602)))) (q (q (q (w 0x15f667788c1138e 0x14145ec844f1365 0xff4143857d11a2 0x1f0446583a7138a) (w 0x19b44e389c30806 0x233c0118cef0a42 0x150213fccef04fe 0x1774336457d8f3e)) (q (w 0x24c4e183ff07c6 0x19b413f8521092e 0x1e7c60543e38046 0x26ce290802307fe) (w 0x2304107814b1349 0x148420187c11196 0x271c4d988050046 0xf8c677866d04fe))) (q (q (w 0x269465788d0934b 0xffc13f83e3138e 0x1484677866d07fa 0x2a943bb427f8046) (w 0x8c2908d810852 0xde423643e384fe 0x243436587f08cdb 0x83c3de49a58f9e)) (q (w 0x28bc3378a8d05b2 0x193c3c4878f13d2 0x16f401183e90c2e 0x1f4436587f28f13) (w 0x1e3e1d386bb0f12 0x1b743658617121d 0x352c4e789a506b2 0x328c0678d5b0d76))))) (q (q (q (q (w 0x148426b84f509f6 0xf8c13f8023074e 0xa1c3a889a49367 0x27161d3887d1226) (w 0x1e262908b870f11 0x21ec3e685d31125 0x1d4435d45d3874e 0x1e242e949c7874e)) (q (w 0x260c29045d3938e 0x52c5b5478984fe 0x243c3e88897102a 0x1e24090810d0ba6) (w 0x102c2108ca3138a 0xfa429089b30eee 0x174e1f1827f0046 0x356c4e98b390e01))) (q (q (w 0x1f4c0a58ba7019e 0x328c40b838306f2 0x148427a84fb154a 0xe9c440827f0046) (w 0x1c042ef88669367 0x1fd42478ca30fa6 0x8c29087510a82 0xf8c2e9854f1366)) (q (w 0x384406f883687c7 0xf8c19c833d0812 0xd821f1c27f0046 0x1ddc21484211576) (w 0x14841f184f913aa 0x2a021b0c27f0046 0x8c29083fd152e 0xd8461f836104fe)))) (q (q (q (w 0x2a946c08c3a86c3 0x125c049802309f2 0x125c2a083e38a42 0xd8613f852106c2) (w 0x2baa2e9c2ed0c41 0x174c57d46218d6a 0x2be45748a431946 0x135c1b083e9156e)) (q (w 0x13ec27a84f90046 0x26ce13f8521106f 0x1f2448185d31019 0xfa44d885d391ee) (w 0x100c27d84f909ae 0x8c290827f1366 0x271634988849367 0x12c408d811f1a15))) (q (q (w 0x2bcc2a08983088e 0x8c2908ae90eee 0x271e4d9836104fe 0x8c29083ff1751) (w 0x1a4c44949cf938e 0x271c20189a50f1e 0xd8405480230a42 0x1c024e8c287074e)) (q (w 0x295436547018bba 0x1a4c4d249d38fe6 0x100c4e886bb196a 0x2a40118521138e) (w 0x21ea349c3a706c2 0x1a4c4d28cb70f1e 0x100c1b083a70d76 0x273c0118521138e)))))) (q (q (q (q (q (w 0x32c2518b048d27 0xd8413f8939018e 0x271c1ff83fd1366 0x273c34985210046) (w 0xe9c4e9887e8d27 0x100c34987d1121e 0x32c0118521138e 0x23fc4e184270e06)) (q (w 0x394429080230d26 0x1a4e4d9827f138e 0x148420187010fa5 0x1fd434989c70046) (w 0x109c4d680cb0d26 0x8c34989031386 0x9fc4e38e510a42 0xf8426844279366))) (q (q (w 0x9fc213812107c3 0x109e01189c71366 0x27545ec8bad1385 0x26cc4e383fd084e) (w 0x1b2a213c0230a42 0x13d45944693850a 0x14843658afb1946 0x2ba457c827f0046)) (q (w 0x1b2e1b080bb050a 0x200c08684fb0f11 0x290c36581f9098e 0x9fc2908ae901da) (w 0xe9c1b080a90a52 0x159415286628d97 0x270c0be81770ad2 0x9fc1d3853d09ea)))) (q (q (q (w 0x1b2c0118521084e 0x240c34987ea854b 0x302c43b88f70f92 0xe9c3658403054a) (w 0xa9629084270046 0xe9c0a18b030b1d 0xd8613f812106c2 0x8c29e80931361)) (q (w 0xf8413f8521084e 0x8c152812106c2 0xf2c5cd42a584fe 0x15042648a9b06d6) (w 0x275401187771306 0x148415284f9084e 0xffc175436184fe 0x109c4ea802307fa))) (q (q (w 0xd8413f852109f2 0x20dc2a042a5854a 0x148415284270956 0x174c540436184fe) (w 0x13e427d83610806 0xa94255854109ae 0xfa4290827f084e 0x36141b2427f8046)) (q (w 0x28cc28d844908a6 0xf24290853d04fe 0x2fd2152c49d0046 0x28f42eb81510cbe) (w 0xa943cf840706c3 0x2af413f80230a42 0x2a446da8a3c87c3 0x30045b6814702a2))))) (q (q (q (q (w 0x148434182d907c2 0x2af42d784d70046 0xe9c56a828b09aa 0x175c69843e1958e) (w 0x360457d8d4b0152 0x8c1d38aa51946 0x13ec27a8d5b04fe 0x34ec57443fd8a42)) (q (w 0xff61fe85630ad2 0x6f40c08b491099 0x1ad40e989b7042a 0x8fc060816504be) (w 0x130c21580df1872 0x14f41d3846d098a 0xe141bc838304fe 0x13d46518d4b154a))) (q (q (w 0x356c29084fb0046 0x2adc26381f88183 0x28bc55a80c0837b 0x11741ac86e1041e) (w 0x8c1f48ca31a96 0xaa435d8d5b09ae 0x154c27d8031074e 0x1402018c52109ea)) (q (w 0x240c694880d028e 0xff40de803111fe 0x356c1f084fb09ae 0xa2c4e240318a42) (w 0x2a458a81f90a52 0x3061d380bb1486 0x28f432c815104e9 0x101c1c1828505b2)))) (q (q (q (w 0x135c34182a50f3e 0x16bc29080230a7a 0x74e1d38ad5157a 0x50c36880f90575) (w 0x102413580730d92 0x284c54882e30f42 0x2f5c11180430f3e 0x13540e982171506)) (q (w 0x16bc24e8abd15aa 0x148429e83a70d06 0x1b720e9c0230792 0x353432c827b0c2a) (w 0x2bec0a280230706 0x7e655b8aa51946 0x13ec1f18ae91486 0x356c01881d309ea))) (q (q (w 0x8c29084d70a7a 0x123c65183608063 0x2af413f80230a42 0x2b1c2908541093a) (w 0x1274504803115ae 0x5a20e9c0310a42 0xeb45148a971a7a 0x14847248429074a)) (q (w 0x16cc308416984fe 0x2bcc1a084250996 0x2ba413f852115ba 0x2cdc55082190c2a) (w 0x2c5424080bb028e 0x2ba42968520842f 0x8fc10b8ab6847f 0x2a429488851486))))))) (q (q (q (q (q (q (w 0xe9c01881d302d2 0x74c018816901da 0x22545d38076842f 0x1a0c4c088970ffe) (w 0x2264522891480ef 0x6fc03b8881102e 0x328c1e58c391a96 0x11bc2478a9712be)) (q (w 0x260c2a080f9021a 0x74c13f80230a42 0x1aec10b80c10062 0x2ac0614077874e) (w 0x33ac086813b099e 0x23fc182854108de 0x1dc0be817b067e 0x85c1d385210d76))) (q (q (w 0x150203bc03103a6 0x9fc29086bb06ee 0x88c3f986170fd6 0x1f7c3f883a70fba) (w 0x85c03b80ed0fea 0x148203bc03103a6 0x70401740c19412 0x260405e8afb005a)) (q (w 0x3e40758ca30766 0x260c23784a11536 0x2cac36f86a30a82 0x8c3418285028e) (w 0x226c45980bb0a42 0x8fc55b8529104a 0x14a444280ed0182 0xdec0608a430152)))) (q (q (q (w 0x1dc0e98031074e 0xbe60a89cc805b 0x15945748b750cb1 0x190c2b4833d067e) (w 0x292413f40318a42 0x2ee08e8ad280ef 0x8c6c0842906c9 0x3944b88daa817b)) (q (w 0x1d0401280bd17de 0x14f45d281430bae 0x48401183a70a42 0x257c49c40c184fe) (w 0x133c2688ae9084a 0x1dc09080c102d2 0x592060c02d0046 0xe9c5ea82cf03b2))) (q (q (w 0x75c046413b84fe 0x2bc57482cf1946 0x9409d800d01b2 0x148427a8ba50286) (w 0x23613f81210046 0x4842678acf0a41 0x5a4574898282d3 0x30403b8121011a)) (q (w 0x7e2060c02d0a42 0x8c26b84f509f6 0x23a0b4c0310a42 0x16dc2d982cf0c0e) (w 0x290c0b484cf09a2 0x2c3c54d80bd01da 0xc41d380770242 0xb429080c10bae))))) (q (q (q (q (w 0x11643b0408f84fe 0x127424b8c3b1562 0x14842eb80310046 0x2344c140bd84fe) (w 0xc404780bd0242 0xb6290802d0182 0xb601685d904fd 0xc601680cf0939)) (q (w 0x1882046c0cf0059 0x23e018808d023e 0x209a05ec0cb0059 0x2a429480bd011e) (w 0xb406383a7011a 0x2c3432c8a36811f 0xe0c1c280f70c0e 0x13ec5528135059e))) (q (q (w 0x2bbc5268b2f03b2 0x2c3c59980cb0276 0x23c0908ba5018e 0xe9c018808d15d2) (w 0x1484016827f0046 0x8a016c27f0bb2 0xc6016852115be 0x27540118d811c89)) (q (w 0xb413f807709f2 0x2bb413f40238a42 0x8e13f85d70046 0x1dc27c89d50061) (w 0xc60118521005a 0x260c090810d0379 0xb403b84f913aa 0x8c01880ed0a42)))) (q (q (q (w 0x1d440178dd08063 0x13e44ea80230062 0x9fc016852100ee 0xd52011c27f0bb2) (w 0x51c3ff402d9a96 0x2b94470402f8fbe 0x2b92018c911117e 0x2a1446d407792fa)) (q (w 0x23e35a8d68811b 0x1f3205ec40b1341 0xc3461440c182ae 0x23e084808e81db) (w 0x4d63f28147100d 0x16a457282b51509 0x251453687290f2e 0x16f41868d7f12ca))) (q (q (w 0x1fba09dc3970046 0xb64046416982aa 0x7060118b20837b 0x277a0e9c0df16ad) (w 0x7e6011830d17ca 0x85e19a83370a25 0x1f12060c0c111d1 0x8fe31f87e702a2)) (q (w 0x23a212fc02317c5 0x1de01188b100ee 0x7e213ac2d91bdd 0x4ec408427f85b2) (w 0x8c1578e468277 0xaa6514851c854b 0xb8215ac0230d35 0x243c16c879f06d2)))))) (q (q (q (q (q (w 0xe5c47b883d11ea 0x12ec13a813b0652 0x1b9439189e90202 0x135c3588b5104fe) (w 0x2e8c2058023061a 0x9fe15281ad1292 0x135c13f8b5b0379 0xb820dec023061a)) (q (w 0x23a441e890f0a46 0x19cc2de86730abe 0x267413a8b9d05b2 0x2d444b286e513d2) (w 0x9fe011830d0d62 0x9fa1aac3431731 0x7e20dec1bd09ae 0x1fba0fcc2e30202))) (q (q (w 0x101c2a2427f819e 0xd861578e3e86b3 0x9b20dec023037a 0xd82144c2890306) (w 0x32cc32c43778046 0xe9e283850b0126 0x23a433a815504fd 0x27a416c86730b7a)) (q (w 0xe9c011830d16a2 0x4ec16c86710c2a 0x2d440fc89e904ea 0x8c0de830d09ae) (w 0x1d7c641413b8bae 0xb6438c41f99726 0x135c6378ab1074f 0xe9c0fc43cb8126)))) (q (q (q (w 0x24c1868b5113d2 0x27a426b83cb0046 0x7e6011830d16a2 0xc345a889e913fd) (w 0x33c6ff43a78046 0xe9c1688ab10c5e 0x144c07c833d07a2 0xd942058449097a)) (q (w 0x2d4439184d701b2 0x7e410b8517061a 0x4ee01181bd0276 0x2ac20fccda90e5d) (w 0x26ac57243a78126 0x8c6e943cb950a 0x31bc30283a687c3 0xa9416c830d09ae))) (q (q (w 0x348a1f1c023037a 0x9ec1078615140e 0xe0c6a687c30cb2 0x141c3cf85451946) (w 0x235c0de84d707c6 0x2ee20dec13b05b2 0x2dfa1f1c023061a 0xfcc26b83e3019e)) (q (w 0x4ec45781bd11a6 0xd94224874c8277 0xf8e4818c6f037b 0x10b406f808f1359) (w 0x1e7c2a2837908da 0xabc1f180231206 0x2652047c2a50276 0x12f407c8143004a))))) (q (q (q (q (w 0xc3426b8b510e46 0xd94205842d0046 0x2384152808f042e 0x8c5dc408f8276) (w 0xddc0d686308277 0x1d4a1f1c2a5011e 0x22c43f0827502aa 0x2f1c66b42758046)) (q (w 0x8c5a889e90ce6 0x85c226873887fb 0xff210bc3e3011e 0x11bc18684d705b2) (w 0xf8c10b849f04ea 0xddc26b808f08de 0x9d60118e3e842f 0x2e8a1fec3971419))) (q (q (w 0x109648881ad017a 0x50c4d380f90061 0x1c8429a806d0e62 0x24441cb84d707e6) (w 0x11bc01188bf11c2 0x109c2ed8866884f 0x23c10b83e311de 0x26841778810811f)) (q (w 0x2d6210bc023061a 0x85a177c0d901c2 0x8c1868b510e46 0x200c58487be842f) (w 0x161c33b43e38046 0x1d9c46f88d90f86 0x8c1868945042e 0x1f840a383e2842f)))) (q (q (q (w 0x177c10b44279006 0x11b420584271ad2 0x26fc2a28ca306f2 0x135c0678023055e) (w 0x14344df89b90a0a 0x1fba10bc08f055e 0x2674474890f169e 0x109e01189651342)) (q (w 0x8c4698c7b1641 0x11665c287e08857 0x2e12213c4d7084d 0x8c46987e518f6) (w 0x5a60b488e888bb 0x135c22e84271342 0x12767278808884f 0x130e403814f11a5))) (q (q (w 0x35a2263c0231c8d 0x8c1578df7131e 0x55406787e08993 0x267425e80f90992) (w 0x22c45a889650e46 0x8c18684d708ae 0x132406784268993 0xbbc2058217061a)) (q (w 0xa9615782a5035a 0x1172177c0730131 0xc3426b82a5019e 0x2bc3094217842e) (w 0xd8410b42a596b2 0xcd41f242178046 0xc34583880887cb 0x52c3e1445d8046))))))))) (q (q (q (q (q (q (q (q (w 0x26e41c180788993 0x135631586590126 0x108c4e082551895 0x2c5c4fa80e10f32) (w 0x135415780d90c56 0x1fe2211c08f042e 0x6b4665860b085a 0xabc2118bb10b2e)) (q (w 0x18ac32c809313ea 0x85e1bb808f042e 0xa9615282a90359 0x1f82154c4951371) (w 0x23da1bbc86d1952 0x108e45a8a29017a 0x1c8c474849d1161 0x135c2118b510552))) (q (q (w 0xaa224ec023061a 0x127410b4501937e 0x2f1c180449d811e 0xc34180c0231642) (w 0x85c26b849d08de 0x25645a28704893b 0x239c08082d70816 0xc34476880908ba)) (q (w 0x12742eb83010046 0x1404237830d09ae 0xc0610b82af011e 0xc7c14380d510e1) (w 0xb5c29b873d0dca 0x237c4698807029e 0x14041f284b30602 0x23c157830d09ae)))) (q (q (q (w 0x8c10b844d08de 0x8645bc88728603 0x102c30a860d01c2 0xc3426b89a11296) (w 0xa5c01188e91162 0x239a22ec8ed0fce 0xa5c22e85d7108e 0x239447684930fce)) (q (w 0x143410b846f061a 0x8c04783010a22 0x11bc5e3845888bb 0x2f1c45a44598046) (w 0x117423784590926 0x144410b830d09ae 0x10aa22cc08f0602 0x235c469849316fe))) (q (q (w 0xc04286851108b2 0x85c047830d09ae 0x22bc5e388d28603 0x11bc18684d7093a) (w 0x10ae1808217092e 0xb4425d8d8d0e55 0x27c4205827b072e 0x28a451688f70fd6)) (q (w 0x2ec447288d7116a 0x23c18684d70856 0xc0424d849f092e 0x8c1b08023042e) (w 0x85e0118c36811f 0xc0659e8233172d 0x31bc28b85df04dd 0x80e101830086c3))))) (q (q (q (q (w 0xd840d686311929 0x1b5c45f43018a2e 0x8c5ad8dee86c3 0x1d5c30a8a6a8857) (w 0xe5c5a88e0b1342 0x11b42bf836488b3 0xc042248949091e 0x2f9a180c51718de)) (q (w 0x176c137445d87ea 0x9be63785170602 0x35a2180c02308b1 0x72c41f44598046) (w 0x1a5c16d422f845e 0x22c46f4837685b7 0xb3411782ca86ef 0x126e4b88b66845f))) (q (q (w 0x2f8402c810f02c9 0x80c61b449d9a86 0x33c21383768407 0x23a2213c40b09ae) (w 0x12642a244b39342 0x8c2ef8c368a03 0x25c228dc0e10a2f 0xb2228ec6131702)) (q (w 0xb6c4b8810f02ca 0x335c477410f8d2e 0x1486011800485b7 0x222c1f48d270a89) (w 0x1c9c5178c570bda 0xe5c2de85870976 0x224c44c88971122 0x8c26b888f110a)))) (q (q (q (w 0x20f4131890e8a47 0xda40ce86730ce2 0x1e7c41f89e91342 0x2d442158425173a) (w 0x190459e89970846 0xb4417a82f90e82 0x25245d1840b09ae 0x148c6ca8023035a)) (q (w 0x6b44a48ba30816 0x98e137808f0a36 0x4cc28c8997084d 0x148c21680df021e) (w 0x23c1378ba30816 0x146c0d6894904c6 0x2e8c20585230406 0x9bc28d81ad1292))) (q (q (w 0x2512101c023011e 0x23459e879713fa 0x8c26b82d10e82 0x222447081ad1b2a) (w 0x146c137808f0406 0x3844b48300811b 0x2264442889309ae 0x21c1028c068407)) (q (w 0x30dc085895d0d6a 0x8c137808f0406 0x4cc6288af084c7 0x38c11a849d0bc6) (w 0x80c13182f5835a 0x80e137851b011e 0x12740998c51059d 0x99a131c23301c6)))))) (q (q (q (q (q (w 0xbd44fe8e0b0c2a 0x236c26b84970f3e 0x222428d88d711c2 0x9bc046808f0406) (w 0x162438542678046 0x2d445e38bbf13d2 0x16f446a889f13fa 0x98a17ac02307e6)) (q (w 0x234c1d982f5046a 0x17d426b82670a26 0x22bc321894904de 0x222446c88db11c2) (w 0x6b4046808f0406 0x23610188570a36 0x1a846b842038bb6 0x80c6b442639116))) (q (q (w 0xa1c4ba42678046 0x8c1018c3685eb 0x2bc45a581648407 0x38c133849d0266) (w 0x234137820301b6 0x36e22983a6811b 0x222426b89691341 0x1414152840b1126)) (q (w 0x9d444782a90a12 0x38e047808d110a 0x135c44b80cf04c5 0x2f4304413392d2) (w 0x18ac2638893035a 0x23426b89690266 0x23c07188851112 0x177c002408f84ea)))) (q (q (q (w 0x38e011830f017b 0x3fc07e83950dd1 0x182420584bd0976 0x19340c286150886) (w 0x22dc423858705ea 0x24cc39180e3035a 0xc3c1b489b516a2 0x22e46e1886d1372)) (q (w 0x22d445788bd1006 0x135c459889b104a 0x235a071c023011a 0x1b345fe40fd8846) (w 0x268420586b10c26 0x337a07fc02309ae 0x2e0428e8741023a 0x51c51a41338c12))) (q (q (w 0x1fbc3e68587187a 0x1172101c811120a 0x1f0c2c3814b041e 0x80c4d0880711b2) (w 0x237c07f890e8407 0x4cc20583590406 0x6b40678a550bc6 0x135c07e82a91372)) (q (w 0x8c38340ff811a 0x38c07f808e8267 0xd641d440e38a2e 0x21e42c38685145e) (w 0x26e415480e310fe 0x145c04684d701fa 0x38e04789970046 0x2f207ec0cf06ed))))) (q (q (q (q (w 0x364c5e740bd8046 0x2d443918ae501f2 0x8c26b89a10816 0x2c842058b8881ff) (w 0x2952101c0231342 0x204207fc0ff019e 0x2e244234263829e 0x239c4f684b30816)) (q (w 0x9fa133c02311da 0x241414383f3127e 0x8c1338203121e 0x121c2418de08407) (w 0x24cc18f865105ca 0x1cd4105820d0dca 0xa1c61184110e7a 0x237c46c88d30b0e))) (q (q (w 0x99a101c203100e 0x130c26b80ff04c6 0x14541d983e50406 0x3f404681ad0d8a) (w 0x135c04780e3017a 0x1ff460d887281ff 0x38c26b80fd01fe 0x38e04789970046)) (q (w 0x38c07ec5db0009 0x38c2ed893b0046 0x3f601180fc81c7 0x23a07fc94d1bed) (w 0x38e04680e31592 0x298a07fc02301fd 0x125c26a42038046 0x182423483a684c7)))) (q (q (q (w 0xf9431585df035a 0x1404680e304c6 0x34bc70040058046 0x311c643800484c7) (w 0x44c09b40058046 0x8dc06980ef02ce 0x6b41008a0506ba 0x19642cb8dcb18ca)) (q (w 0x18ac17e89f10922 0xb042ab8c3681a7 0x27c45d8851101a6 0x14340d3802305fa) (w 0x38c00285110a1e 0x16070808d011e 0x8c1cb87af0975 0x2f8402c8d42811b))) (q (q (w 0x34e2ed81ac811f 0xd4a071ca7f1179 0x8c22f40ef8046 0x4de011853a8227) (w 0x12fa0d3c0230a6d 0x8c25e42018046 0x9be01184ba84cf 0x14d213ac0230a71)) (q (w 0x8c231427f8046 0xb060118464854b 0x130217ac02308c1 0x8c1ed42f98046) (w 0xd4e01183dc8603 0xf7a1aec02307b1 0x8c58f43778046 0xf660118b78872b))))))) (q (q (q (q (q (q (w 0x20ea1edc0231289 0x8c35843dd8046 0xf9601189b487bf 0x2592208c02316a1) (w 0x8c34244238046 0xafe01182be884b 0x1c2023c023008d 0x8c31940718046)) (q (w 0x10ae0118988884f 0x1d62229c023173d 0x8c4a7445d8046 0x93e011824e88bf) (w 0xc22230c023177d 0x8c62243098046 0x11960118b8488c7 0x25ea183c023060d))) (q (q (w 0x8c676449d8046 0x12ee01189588967 0x2d7225ec0231901 0x8c6a944bf8046) (w 0x130e01187048983 0x36c2263c0231afd 0x8c60c44d58046 0x144e011879a8a23)) (q (w 0x103228bc023125d 0x8c6bd440d8046 0x146e011876e8a33 0x382a28ec023108d) (w 0x8c71945238046 0x14b60118a648a53 0x2d4a29ac0231331 0x8c6fe45378046)))) (q (q (q (w 0x14ee01189628a73 0x892064c0230191 0x8c42d42258046 0x65e01181968aa7) (w 0x1db228fc0230a3d 0x8c4d445658046 0x15fe5b782a48047 0xb022c7c4690c1d)) (q (w 0x357446545a9869a 0x258429f45af872e 0x17c40f785948b67 0x9ec6d645b78be6) (w 0x17b627c8bd68ba7 0x121624284890de5 0x160a302c5db10c5 0xd8e2cc8b8d06c6))) (q (q (w 0x9d2303caab0bdd 0x204a1f5c3eb09b6 0x3502307c91505da 0x2edc3694117822e) (w 0x1652308cd9b0d22 0x36a437a46218352 0x1f3c318c0c70196 0x53c0ab87f11026)) (q (w 0x31c37a463382aa 0x265c44a463f8196 0x32c37a465f861a 0x1a0e08e87328ceb) (w 0x1f3a342c4a906b1 0x204c254814b06b2 0x23ac47d850d1372 0x1e5c17046938c66))))) (q (q (q (q (w 0xb641ef83db0dca 0x86434142e1861a 0xa1c28983d9121a 0x33431f887d0cbe) (w 0x22a447c82e1112a 0xda448a84d71082 0x204c3cf820f0d26 0x18cc47588fb0296)) (q (w 0x1a5c49a89128d2f 0x142c4c383e907fe 0x52c409879f0d26 0x1f3c31988eb11f6) (w 0x1bdc2dd8c388a17 0x197c48683db0f2e 0x237406683cb112a 0x45407c8059023a))) (q (q (w 0xbb426b8ad31c22 0x245428586311026 0x36ca08ac63f0d26 0x50c31f80510e6e) (w 0x45445d80810806 0x456285863311d6 0x26ea285c9e90821 0x45431988eb11f6)) (q (w 0x204c1e680f08c63 0x2ccc31887cf0296 0x23ac08a854111f6 0x18cc47585430c66) (w 0x41c33a40f1822a 0x52c40980f10212 0x218a078c6310f9e 0x45618688951b3e)))) (q (q (q (w 0x9c10381bf0819 0x2b444a80f90dea 0x1f3c03f8d9f1b4a 0x1fc40a3881302a2) (w 0x218c18c820901e2 0x16ec1ed8abe8633 0x15041f48a9b15ea 0x45447d850d0a86)) (q (w 0x1f3c31988eb0eba 0x1fc40a3881302a2 0x175c68a463181e2 0x2a6c28985f3121a) (w 0x23ec2a1854107d2 0x18cc475875d022a 0x51c40981510f9e 0x225232fc0f10fe2))) (q (q (w 0xc744bb82d11b2a 0x328c6418913052e 0x1b6c3b3865f0a0e 0x23ec318891507b6) (w 0x1f3c0a38813022a 0x23ac07887f102a2 0xbba08ac3190c66 0x14f41c4811500c2)) (q (w 0x51c4098db90f3e 0x3c43f881510f9e 0xbbe47d863311d6 0x45403081090271) (w 0xbbc2a18ca308a2 0x51c3e788131b72 0x23ac07887f102a2 0x218a030c8fb0c66)))))) (q (q (q (q (q (w 0x7ac34840f18bc2 0xc7c0cf8bb6822b 0x102c6c542ef8646 0x18c61188d4e8633) (w 0xc2a319c4e312b5 0x2c64103465f89f6 0x12c625885ac8ceb 0x16b638b872304dd)) (q (w 0x3102349c6171551 0x265a0f4c1e9048e 0x604523424781c2 0x1a6e20a82028d2f) (w 0x1a2a358c41505f1 0x1482362c1af1862 0xf0c1d746c98bc2 0x8562f08214875f))) (q (q (w 0x2b92150c2a10cc5 0x1745f443c38e52 0x13e43a341df83be 0x1b2e65185428cc7) (w 0x1bea369c50d0a81 0x9ec66c46d786b2 0x1b7e66586588dbb 0x3e43008beb04cd)) (q (w 0x77c0ee46e18432 0x77e1ed8c1083bb 0x99a374c11d0f21 0x105416046f7882a) (w 0x222c4bc88088df7 0x1c1651784248e03 0x25b2383c20f0be1 0x1c2e21281df145e)))) (q (q (q (w 0x19ba38ccb6f0581 0xbec5fc47218a16 0x16be2d783008e67 0x198239bcb950821) (w 0x1d6c1ef47398eaa 0x32c05d89928e7b 0x6bc0a387e3018e 0x6bc6cf88548177)) (q (w 0x109205dc0bb100a 0x1adc3e0474d9566 0x1b1c42a40bb8176 0x1b1e1ed86da8d6f) (w 0x2723a8c4dd034d 0x2446df47539946 0x2fe05f81388123 0x1c823aaca6d0849))) (q (q (w 0x381413a47218b7a 0x1d6e05b823a8eb3 0x1d7e4dd86851371 0x9ec233c46707bd) (w 0x4da3b0cce110de 0x12ac461876d87e6 0x230a3b7c0bb08de 0x315c29183e918ee)) (q (w 0x1854468858508c2 0x1dbc32e89f50cc2 0x232c1ed87310ece 0x1f8c2f085db115a) (w 0x1d8423389e1050a 0x338442a886f119a 0x1dde67083da8ec3 0x185433783150c0d))))) (q (q (q (q (w 0x378c46585bd0cba 0x1e5c3b389e104f6 0x34fa3c4c8d10eee 0x230440284d70746) (w 0x22b43a8852d034e 0x12ac5e4876f1186 0x2a4468878908de 0x1f8c4f088c70176)) (q (w 0x1ddc398886f050a 0x21543b78dce8a5b 0xc2420088c88ea3 0x1d8c17d891b0d8a) (w 0x16ec0f685f70cfe 0xdd41b68b470be6 0x22b41f98137091a 0x135c27384eb15c2))) (q (q (w 0x227441488c50152 0x9f41438ce10176 0x14b43a886650ece 0x1f8c3b087770e62) (w 0x26f44f0886f050a 0x1cc442a80bb1186 0x19da0f6c8050eee 0x178433088ad0b0a)) (q (w 0x7b43af87c10d8b 0x1d9c13d8855118e 0x1ddc398852d0ea2 0x278443782850fc6) (w 0x21bc14287e30d6e 0x7b64378ce108ce 0x231c3af8e2d0a4d 0x2344276852688cf)))) (q (q (q (w 0x1524314452d900a 0x27d420088cd1192 0xbec17b87510d16 0x119c461852d0cca) (w 0x1f8c3e087830d6e 0x9f4132820f0bee 0x9ec4f08285050e 0x2a4168831f0642)) (q (w 0x21bc05d8829118a 0x1cc436d859f03da 0x33841f282ab0f2e 0x232430a8c208ec3) (w 0x167c0b9840118ca 0x1d8e6e388cc8803 0x135c0ef85e904e9 0x16ec200867f04ca))) (q (q (w 0x6fc0e585a70d16 0x215443780bb186a 0xaac2128a6d03da 0x1d440548ce107ca) (w 0x18dc6324401919a 0x1d8c200463782f2 0x10062cf863710aa 0x322c21884c5045d)) (q (w 0x6b430484ad0546 0x1dcc4fa8a030c56 0x215446387510802 0x4ea117c0a90b3e) (w 0x1a443448afd07ee 0x120c24382e502d6 0x65c18f820d0416 0x231446789e10266)))))))) (q (q (q (q (q (q (w 0x21bc05d889d1052 0x1d64232440199c2 0xfe4244813688cb 0x1a442328afd0913) (w 0xc7c106820b05ca 0x8bc3f18285060e 0x227441488c50802 0x1b6c670886f0176)) (q (w 0xf62117c7610e62 0x83410582f30486 0x1f8c1428307063e 0x231411788050d6e) (w 0xabc43780bb1052 0x199436d8ce10152 0x10061078770845f 0x82c23284890c21))) (q (q (w 0xa1418382ef041a 0x14b42de86b70fc6 0x20a4462822f11a2 0x7b443780bb113a) (w 0x1cc436d859f19c2 0x367c402422f8f2e 0x2ec3f182851656 0x338442a80a910de)) (q (w 0x149c4638e2c8153 0x1b6c2cf80a90d6e 0x234411788c30f2e 0xfa464188048153) (w 0xc8454689e105da 0x2a43e0820f0646 0x338446380bb11a2 0x8bc46187670db6)))) (q (q (q (w 0x1f8c3a886c48153 0xc8c13d89e1050a 0x215443780bb041e 0x33843b387310db6) (w 0x1f8c35b846685df 0x1d7a232c86f050a 0x25fc3a94467918e 0x81c05680e5003e)) (q (w 0x2154463807f0286 0x119c10481ed0302 0xbbc3e0846503be 0x1d8411788c30152) (w 0x1e5c2cf8ce10176 0x21546d78ce107b6 0x2a63868422803f 0xb220f6c3970e99))) (q (q (w 0x10c2117c2cb0ae2 0x2d622484c5016a 0xbe2177c4dd0275 0x21b443d8415072e) (w 0x142c339444990e2 0x119e552854088cb 0x1226186899710d1 0x1bca1cfc3b5073d)) (q (w 0x21e2293c47108ee 0x1e4a296c87f14be 0xfb437945718152 0x279c5f643ed87e2) (w 0x4ea308c47b026e 0xb5c28b46b789da 0x15fc21146c58296 0x83c12f457f869a))))) (q (q (q (q (w 0x119616c84648e9b 0x1b7225fc617097d 0x177c06446dd8816 0x19420a85ac8ea3) (w 0x2444271881080cb 0x1d4e3aa85aa8b5b 0x14823aac287112d 0x169445346e78dce)) (q (w 0xbe23acc329065a 0x111431247618816 0x1e5c16c84650cde 0x2da451c476387b6) (w 0x2f6a091c00d0246 0x16c5f9476f841e 0x369202dc2cd186a 0x31523b8c0cb13f6))) (q (q (w 0xe1c31e477383b2 0x8cc30e859d066e 0xe1e2ef82730456 0x22b230ec3f30a25) (w 0x22ec45c88b70e3e 0x289c473463d915e 0x70435c82f48eef 0x1bea35cc3e513ae)) (q (w 0x142439946fb869a 0x1e2606e8e3a8e67 0x1e3e46e8c2111b5 0x218442f852510ad) (w 0x21623c8c86310aa 0x16a178c7db05e2 0x8643c8405b80ba 0x1e4611980e10bc2)))) (q (q (q (w 0x2141f385b300b5 0x1b5433089c3182e 0x1f6c42a847b10b2 0x8cc3c8846f10ba) (w 0x38400382730456 0x9dc3c485e1019a 0x554308405b8bba 0x215442b885907e6)) (q (w 0x38442987db10c6 0x1ad4119805b019a 0x19da042c789023a 0x1f2c5f685b3950e) (w 0x184648388d9116e 0x19dc2b985490f99 0xd3438d8a2f12aa 0x149445c47918a52))) (q (q (w 0x892292c791115e 0x22ec46e87cf0b66 0x1e3a292c6110a4a 0x22ba2d9c601082a) (w 0x1ad42f146118a52 0x1ce608e873918da 0x81c0da86e9070d 0x28b43c4827703aa)) (q (w 0x194c02141b584e6 0x38402d80850e72 0x8cc13982770f12 0x197423785248087) (w 0x38439c85850086 0x1e2408e8ad304ee 0x864119827300b6 0x1fec1fa86328087)))))) (q (q (q (q (q (w 0x1ee4430885710ce 0xb341688853123a 0x1ba441f81cf1a82 0x1c02183630bbe) (w 0x28b408e8ad30a9e 0x9dc3c480e100b6 0x10e119822b04e6 0xc0403681b510a9)) (q (w 0x19dc1fa87671416 0x22b446087c1072e 0x1ce42c280431196 0x9cc119805b15a6) (w 0x1e2408e80e104ee 0x17cc20f86008087 0x1c6c38b8a2f149e 0x175c42f834d0582))) (q (q (w 0x105448e87b907ea 0x215c2ec8ad310a6 0x176c08e886310aa 0x9cc11982190086) (w 0x50a021c78901c2 0x38408e804300ae 0x10e3c482310466 0x18d202bc4df0275)) (q (w 0x16c4689405b8942 0x28b414f8cdc810b 0x8ae1f98cc6836b 0x320a1b1c0931b91) (w 0xd5a1c3c86d1386 0x8b6116862f0b1e 0xd5e14f84ab0cc1 0x107e2f082611b11)))) (q (q (q (w 0x98420f8997109d 0x4745d5441f861a 0xc34427884d0a4b 0x35c3d681428a9f) (w 0x107c429854f109a 0x153c20f8c728a9f 0x163e2f0854e883f 0x209c18689d91109)) (q (w 0x153c20f80dd01ae 0x11ac1b3441f8b1e 0x11ae20f852086cf 0x7ce31881f318fd) (w 0x5922a7cd2f13ed 0x2c6a2c7cd4318fe 0x18c405881f30b6a 0x1540a141f3801a))) (q (q (w 0x2bc40b28af10b63 0x4740908c588b6b 0x8cc06e80e10b6a 0x5e463045b583e6) (w 0x18c623c89428c5f 0x1745ec873f059d 0x13e426784d1154e 0x11e40d3405d824a)) (q (w 0x18d602182788c67 0x2a220c6c18d053a 0x1504252844f1576 0x163e047858e8ca7) (w 0x1cba2a7c54f136d 0x4745da47399c22 0x1e2619d89508e7f 0x150a1d5c4f70755))))) (q (q (q (q (w 0xf3c1e2478f8a1a 0xf3e50a8794878b 0x25e23c8c1211259 0x27c44f14795861a) (w 0x1e6e681841e8f33 0x2cc23d0ccdb083d 0xc3436247ad82ba 0x119618684648d8b)) (q (w 0x10623d7cc5f083d 0x21dc1c344198656 0x1f0604989f2870f 0x36ca28fc14f0a3d) (w 0xf9c2ee802906ce 0x3221b3c4030102 0xa645e243e78c86 0x20160928dd68ff3))) (q (q (w 0x6b2414c53d1575 0x62c10345998b32 0x2f443c418b810e 0xd4c71888c0906f) (w 0x38dc46c45af8b5e 0x10aa41dc8c10f86 0x38da215c3f30b7a 0x16cc50c48478152)) (q (w 0x1f92427c737149e 0x9d423d8df509ba 0x222a429c457026e 0xa5c44b46a18d42) (w 0xbf4087485b8fbe 0xbf666288e0821f 0x22c447482db03d9 0x7fc41f486f91a6)))) (q (q (w 0x20fe5028a031736 0xefa385c20f0e15 0x21a21dfc8ed1256 0x7fc5cd47558eaa) (w 0x83c28b41ff9406 0x22b626e88be913f 0x286c3ff82ed1131 0x22b645688ae9237)) (w 0x89c34d0225 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1094496220117393614),(5,1026919682631073927),(7,1026919682631073931),(8,73450656238788712510881960),(9,657604719695413264),(13,487301631484064890391735115939970007236679),(14,114910240563337),(15,14362787926),(16,109962371203209),(17,29319845736440270149992480),(22,85772108693537),(23,837755302798901281),(24,856730678146176996341057290266),(27,1139547609419415733),(30,14429536280),(33,136901748514995),(35,940939013525403965817992208413),(43,3579078221850369851421),(45,1139547610023633080),(46,76473708729651877798961291),(47,1032474637155697984122497769489),(48,16241279009),(50,34760011924706101771714630),(52,66498447057536491931697290),(53,62871669594184056575180936),(55,13892796561),(56,12322888955985366491143),(58,6494042137350181625995),(59,579423645831947342402778808346),(60,1139547610225058000),(62,1121523865060548665),(66,123159127916625),(68,601708682971479263127449272524),(70,32342160285473544417697806),(71,1094478076094898315),(72,564566249851293671611146838159),(73,16711983320),(80,921139219441970303187357958226),(83,15975249690491451768851),(84,2744382),(89,133605830647955),(90,121510397894811),(93,14362001441),(94,1892414),(95,8117274542246364078220),(96,1053965467771551777),(98,65289816507438526236926088),(100,1117019163707097185),(105,15436898479),(109,9187514498132184047816),(113,9298276038911934242894),(118,1441220604195176480),(119,36574286124867380446691360),(120,16242040946),(126,1925182),(127,74961001559265853015834656),(130,1013427026764472460),(135,9335146978822566682758),(136,842257802512646278),(137,12618036865563303231567),(138,123616354679158742884614178),(139,68916852234211894783967389),(145,8634062628076712738963),(153,66524144861216),(154,981870490875019297),(155,1585320401054597152),(157,436899746759032864),(159,11585073225236054728730),(169,1139531116342124698),(177,1026919682631073959),(178,94018043199622),(179,98416089710726),(180,1053965468308422689),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,1666466566462398514),(195,1324087979945549830),(197,792729753094529159),(198,1121499123834757255),(201,1040432681274720431),(203,4464548963384239259680),(204,1035923583082487942),(205,55012618834602977764950150),(211,1585320401323098144),(213,55919534564749182701256838),(214,15705358563),(215,14362820694),(216,1253439),(218,1121522216330772663),(219,1058466323519676623),(221,128103306305670),(222,569521335145023207765188395208),(224,436899747295903776),(227,1342104577746755594),(228,1342130966025822218),(233,14429872266),(237,851282595832750218),(238,73148646149317538956542123),(239,34088618950688),(242,30225396254380090508771338),(244,289710916110973534532136140810),(246,3984978655114472964138),(249,133603213631635),(252,8633783371911648034922),(254,8265118744350733107257),(255,1139547611231649965),(256,1558296054712582170),(257,414381199000584218),(266,13892984976),(267,1491118),(271,1139544311555612853),(274,103372086837123639960862807),(275,1094477526137757862),(276,2312442300355490579888528234397714),(277,7896134288640320413777),(278,9187573047676252905653),(279,8633923006042299809964),(282,1094498968694874259),(284,950361788171845811),(285,1089971177462849682),(286,134704335896755),(287,123155504037921),(291,14429937727),(294,103916131229862),(295,68723436568618),(303,68723436552224),(305,76473745663674068514472104),(307,1558296054712647706),(308,11437499272096421175334),(311,1558296054712647754),(314,1585320401323032608),(319,1585320401323098192),(324,11437526317883843862569),(336,9187577554574280925337),(338,188022394642502),(340,9335079445721964552407),(341,3449203),(342,1116993322700849286),(344,76473708765685620539818156),(345,1441220608355950633),(346,37782879880570134554337340),(347,8966104026902922125513),(348,1414163272303001642),(349,1414163272303001626),(350,1414163272302936090),(351,32438948806682),(352,188022327492678),(353,12322888965331752706062),(365,1135035763991093344),(366,11585118260682304167978),(367,120960977551443),(368,309521583517151596751792594978),(373,76473745623141674552754376),(375,4612122917624391122976),(376,1008923975953350745),(377,2515266397298923014271456770277404),(378,188022394642514),(380,1558295504352788506),(382,9298212975317508284491),(383,1139514620849135674),(384,1504246261309063182),(387,53330005327897),(388,4243233078742872473638),(392,8412728729038245978269),(393,3394610784962907553862),(396,1099011912292032595),(408,931043344219167655751412285492),(409,14794739153262386675778),(420,14020088512500852293692),(423,16617195862012337906097615703833329682),(425,1504246261309030414),(426,12323321316393806856271),(427,1121523865665069209),(428,123709555286161),(429,1855549574715605080),(430,1504246261309063238),(432,1135020366264647741),(433,1121520016770629777),(434,8486475169637500305608),(435,123708951314577),(437,75264561522086766345658570),(443,1504245711217672206),(445,136904567079064),(447,3579064714900986708000),(451,75263934260707022521090102),(453,12282052632),(454,70726772624412777812230184),(458,4612231017210124419128),(460,2028466291749516073564784185065478),(462,123709823754443),(463,12175256457150223441930),(464,3039575),(467,1121530463070650568),(468,13577731479838690967606),(469,123709756645515),(471,995415378242396298),(472,599233709255209296722970951818),(478,1630361895557636173),(479,113648177664786774172270688),(481,15827788350986566361114),(482,1090001416650145997),(485,37782879880570134352855066),(487,1053963273782313099),(489,123709555286215),(491,108202698242201285848326219),(492,34088619008050),(493,3383358),(494,4612231017761222754366),(495,3539006),(496,3383355),(497,7600761199080277237792),(498,3440702),(499,1035928528602734689),(501,12986944727088460570656),(502,15052993570294656000066),(510,13356005718149586182223),(512,1657393389530521617),(518,32989308600346),(520,3407934),(521,100065894080566),(523,120410953146523),(524,2332724718724998253256490438705158),(526,12470404365078758055954),(527,639039),(529,3506238),(530,3473470),(531,1504253408134668358),(533,37782879903081534077534237),(548,7018293144695921571928420030791706),(553,454634856505781752285016908601761049657410),(556,1523886),(557,1139544861848600785),(558,32342381650910976496189482),(559,436897547735777312),(560,563008784273375294),(561,522480785270915134),(562,68726725247035),(563,1026944424797208776),(564,14631510227),(565,1425486),(578,123314123386405014953541657),(580,12214329398),(582,2434136767347830231678982132613144),(584,1121521666105204940),(585,1026940026482163865),(589,73450877460084016599351430),(590,12618392697762688458806),(594,139103322202320),(598,1139547610359202005),(599,5132066197314019215469570044534936),(600,614089896642359503180113969304),(601,32438814507037),(604,9187505493132019638479),(605,544999333499174974),(606,827014676003959742973000204302),(607,4612231017211466842174),(608,4612231017210392854588),(609,32989308665882),(611,3473467),(612,981863889644036125),(617,986403780672307293),(618,563008783870550058),(633,2515266406971510306941989988876316),(640,123709488234649),(645,3121214),(648,7708172341677700124820318760296474),(649,563008782662615088),(651,34088887386144),(652,517946946456313882),(653,20605488388509700368837798718706532384),(654,544992185666748472),(655,30226724568579882954801181),(656,1425470),(657,563013732277125182),(658,102816619544731),(659,123314123386405015691821122),(660,103371644061172647422779471),(662,113648177664763678119362614),(666,544992735422562360),(667,4612122915973915475997),(668,62265435778904875726471230),(669,22952984643),(677,194620672491619),(678,108211921663782136115421222),(679,8965928365623847772328),(681,436897547668668448),(682,16242229475),(683,1859759),(690,76472675203001665087537184),(696,32342566113845914806902846),(701,1094502817254269082),(702,1026944424595751069),(703,463919145969901630),(704,1099011915244781735),(710,2454431560583041301546289728946210),(711,1094478076094898310),(714,297137347494716228791800496162),(716,1121524965713928361),(718,128108541313192),(724,1540287703248683087),(726,9298212941231439978587),(727,827014676889565655717609332750),(728,11476877451),(729,7505090787060335931266263843266610),(730,16308986039),(731,61146921947822517541241761887934545954),(737,851282596369686674),(741,500916249595990120877827675837286534676546),(744,309517956149306867213540851746),(745,1121530462734590009),(746,130307833036972),(758,76473487328188397346496713),(763,1842027226665984034),(770,16242270322),(771,13577925153317049958448),(775,1135040157474242621),(776,846820508149536170097108516951),(780,2434178864865653283477311055216692),(782,4612167956919132602416),(784,297137347494716231541116469282),(786,13724918087124272185396),(787,1010270902270517682980094640178),(788,921139219441970303187357696050),(791,9335142475223409205418),(792,13872496542763082063959),(793,12987052816778924843040),(794,1121499123901980838),(795,1139547610627408053),(796,1117027414004367540),(797,9335169527061367193780),(798,7505090787060779112545627602010162),(799,133051175747698),(800,9298276039463032750258),(802,940945655644524568167362011184),(809,76473598085217882230980827),(810,8929061902373466005673),(815,76170628665970734161887404),(817,5132048863433349210006662137102540),(822,972895731106586825),(826,623978908149531051570102501518),(827,202317119479825),(830,9335151500564874297500),(833,129205167079563),(834,123708548259985),(835,14351864145614343323654),(836,14942313105852063088706),(837,963869287847886934),(838,19949416044135956002979846),(839,14315123789751604543522),(840,15089887040847405711394),(841,113643639274792352479641625),(842,3449143),(843,788223402808057895),(844,3547451),(845,4243165518152533000218),(846,3318025),(847,247604330274300416515931127814),(848,1008908581313396769),(849,3449113),(850,2434178864865468816020628893401122),(851,3547421),(852,3318049),(853,6936818045462168944774),(854,14794739135668052885538),(855,1094498968963309715),(856,12765664862997775466522),(857,819741454247182390),(858,11745312907),(859,4612122911575868964893),(860,66194370657973198062600224),(861,136351656902713),(862,3186987),(864,1089970077414260850),(865,118209714241560),(866,32438814482449),(867,2629694),(868,1695806),(869,1026944424864284817),(870,3547447),(871,11843327642267988451354),(872,3416379),(873,139103322177693),(874,15101239470),(875,1139536065151565969),(876,1035908187906162790),(878,1121514518204801081),(879,75264635318065312367788238),(880,54105149440898290397438034),(881,9298001285247925452954),(882,3547457),(883,1058448728715903038),(884,9335079424828693086347),(885,1116992769656299574),(886,14647165200672710262850),(887,1094477525197996179),(888,133602676686911),(889,15052993570294320398402),(890,1089951383434608754),(891,12765664863547799822362),(892,702641815480746012),(893,12618090917005437362255),(894,309521583849251543470790049826),(895,3187019),(896,792349331851433204911765389344),(897,1116972981198831736),(898,3022910),(899,202317387923473),(900,14429831231),(901,4464512930189173587985),(902,3514703),(903,3187027),(906,98967724851368),(908,235851083300934),(910,3948013103325701980174),(911,111829881547431942942285874),(912,563013732276879420),(913,3416411),(916,3514715),(918,936828446616674440),(919,1053922586415644778),(921,1139534414541709485),(923,522480784197009458),(924,8634062595088545005674),(925,2312442300053332916468614301057042),(926,34088887451680),(927,102814740168732),(928,136355885326525),(931,599233709292125307270466224332),(932,35063091988392191936053318),(933,8929215044004330725581),(934,68723436421137),(936,1116993324646973537),(937,481939041164967978),(938,1116994974383554617),(939,3416427),(940,199027308986435),(941,1089987120515678387),(942,123708816728209),(943,1139536065151049873),(944,1558361475654434842),(945,921065172587917929112259747892),(946,130307833077937),(948,1612355193965133894),(949,11806479223652149010464),(950,1585320401054588960),(951,202324166148113),(952,842269347854557274),(953,129205234262155),(954,1117021357562339383),(955,8634112177563386011744),(957,114859759342597480827494432),(962,13208332681419164295238),(964,1139544312092827861),(965,54408008319310178454085665),(966,122408203798455938494070850),(967,139103322112157),(968,8929282597998741119115),(969,100949254004974105169363023),(970,1441184320109936669),(972,1139540462124204220),(973,4464575984983681261624),(975,1026944424931295389),(976,3800466176732373180448),(977,15101198425),(978,1441184319908610073),(979,102816485294234),(980,9150404814659709632569),(981,1053937981860438159),(982,32040223802813787805122570),(983,2332742054721546701964535277076506),(987,114852565067372739238002739),(992,76171514204267913856876744),(1004,684627416971264024),(1020,9335174024060367970472),(1026,8929210537654111821963),(1036,284755528844466903997535723546),(1037,1117027414004408500),(1039,819735405792378934),(1041,837749804301860922),(1043,927821796849270862),(1044,76473487341701395386130641),(1045,14315123807345938333762),(1047,981864992377716826),(1049,1008886590141939808),(1051,100062403739702),(1053,827013467521006130438660022286),(1055,626472924476817994562544238760),(1057,9003105606939157643476),(1059,3800421135786619052046),(1061,1135006073687965820),(1063,69290918202838283242842245004156977202),(1065,871585958027008451779867836448),(1069,1116994972370288697),(1079,623992510225402357352665432106),(1091,9150593984536695742522),(1103,34088887255057),(1110,9298140911124588765262),(1164,1094495120471548102),(1165,138550948626493),(1166,11678122033),(1167,1504255607157899334),(1168,196819561537603),(1169,1116995522328051832),(1170,125359158403281),(1171,981904030141407378),(1172,3383655),(1173,1117019166458323040),(1176,1121521666641600657),(1177,3449209),(1178,76171514204256367978053776),(1179,1657393389329047629),(1182,120960977551507),(1184,102266863558742),(1185,1693419988130259032),(1187,1103507267595632840),(1188,133605831188693),(1193,2329664114094884505091516547099688827202001722914122252317),(1194,3481959),(1195,4243165518152533098566),(1198,12550643854),(1203,1116978477548412987),(1204,12483739711),(1205,12483674175),(1207,75264635291046463315312792),(1208,1094477525801844870),(1209,282280554095039643588122443794),(1211,1441220604195176496),(1218,1139547611231568050),(1219,123709018415257),(1221,1544801199621603384),(1222,10268360758),(1224,13892968602),(1225,963850593868234838),(1227,12550848575),(1229,1441184870067208224),(1230,3514721),(1231,3481935),(1232,3948017612972844769342),(1233,9187577554574884929689),(1238,1134987379708313724),(1239,837755852756664378),(1240,8412728729038447321295),(1243,1026919682631098536),(1244,1139536065151606984),(1245,1026944424863801489),(1252,7822338331537795268742),(1253,15101263965),(1254,1121521666642116812),(1258,16980418780),(1259,3449175),(1260,12550791307),(1261,34759975017706604842237978),(1262,842273196279382070),(1266,9150593984536427307062),(1268,3416445),(1270,1117015865104793657),(1272,16980418748),(1274,1139547611231617208),(1276,16309330098),(1277,102814740168794),(1280,1135030266030686301),(1281,1139547611231649980),(1282,1139547611231699122),(1285,3383631),(1286,1630371791766306890),(1287,2842967),(1288,1139547611231748312),(1291,8486484121853924925523),(1294,1035930179346415677),(1295,1089973374874959933),(1296,138550143320125),(1297,1612355193964904486),(1298,95667310641286),(1301,34760417753075723381891134),(1302,16711983288),(1303,3481969),(1304,842258351462817825),(1305,1135030815786868892),(1307,136351858475181),(1308,8634062630277010899082),(1311,1094478076094660755),(1315,788223404419432497),(1317,2028404386284037923462673126735878),(1319,3416435),(1320,13651153631026661179442),(1321,1008926723457204320),(1323,76473745663674071132086487),(1324,120960977617083),(1325,123709555384477),(1326,11806461176817576706080),(1328,1121529913046163637),(1331,76473745663672971553325268),(1332,1094495670428459155),(1334,3481963),(1335,76473708765686722736128212),(1336,1121520016770400409),(1337,1094498968963571890),(1338,15369650290),(1339,837768498281513018),(1340,1134992874514653275),(1341,1121530461929537689),(1342,103366643761299),(1346,1711436585058926652),(1349,1094495120404332698),(1350,1657393389530382384),(1351,3449191),(1353,15100256337),(1354,1103514961828012178),(1355,1026944424662982860),(1356,1053954476615262346),(1357,1121521666642092236),(1358,136351858401432),(1359,120410617782426),(1361,1121521666642116753),(1362,1026944424931451080),(1366,136903694032953),(1372,1116992772810154000),(1377,12617998490),(1378,8634062628074497925258),(1380,16980074653),(1382,109417084843002236905455690),(1384,9298280542513307254996),(1385,10335953035),(1388,9298140877039728304144),(1389,15101264077),(1390,1117016417008984216),(1393,1139547610225057937),(1394,12765628834750780792858),(1395,1204366),(1400,1094477526070542490),(1401,15101296841),(1402,9335169527061367455961),(1403,990912329109119178),(1406,123314123386407213708361757),(1407,1711436585058926621),(1409,128657558978707),(1414,1135011021960085660),(1416,133605831123122),(1417,1094498968963555482),(1419,136905573990569),(1421,1094498968359362743),(1422,123709823754385),(1425,8929206035155875692742),(1426,284383374490713565741235274140450503101979439223078946),(1427,109412029908202684592807978),(1429,11806479191216153165853),(1430,1121521666642018508),(1431,1058466323049701515),(1433,1026944424662892697),(1434,75264044999738604926918859),(1437,963870386151424146),(1438,1099011914909311159),(1439,842273747042099354),(1440,1657384043413250121),(1441,14698127502),(1443,1657384043480358991),(1446,12987052816778052313120),(1450,1008924523830001760),(1451,12013617286),(1452,8966135548799832473746),(1455,15101239504),(1456,73450582456316567458594962),(1458,8929066404873044705419),(1459,8633918497494601515146),(1461,4612167947571941343249),(1463,3514711),(1464,12322888965331752706122),(1465,8117522241875204046988),(1467,119861196963930),(1469,13624361099),(1470,1657393389530579024),(1473,15369437304),(1479,145657470096019569166547312004427082432546),(1484,12322906976431257542726),(1485,1139547611231781084),(1489,9298276039463033012434),(1490,14698381499),(1493,12282347658),(1495,12282052694),(1497,1008892086827352125),(1499,15089999657227509891106),(1501,9187505493132019638417),(1502,15235211402),(1504,123708749971630),(1505,1139547611231699154),(1507,436899747296043070),(1509,9187505493132288057501),(1510,1666466560019808338),(1512,120960977551547),(1513,10268786742),(1514,1089975025887764626),(1515,1089990971021205705),(1516,1139544861848600780),(1518,136904768684089),(1519,114857140314784724117061689),(1520,1094478076094898330),(1523,3837283089390395326496),(1524,8929210537655118815371),(1525,3039579),(1526,1540294300586934359),(1527,117659959230603),(1528,8929066404872709161106),(1531,120409141239978),(1533,1711436585663029340),(1535,916177787583101432530488442964),(1537,118761684885575),(1538,139104597278893),(1540,12483747926),(1543,1058449279075721355),(1545,8929215044004330766538),(1546,8929282601297611768013),(1553,1585320401323024416),(1554,9335174031210079281335),(1555,1261583),(1557,1441220604195110944),(1559,1139539913106481325),(1560,1139547609687875765),(1561,8929215044004330766411),(1564,1090000867967975594),(1565,1135044011537080521),(1568,30225285546889652440727562),(1569,139103322202328),(1572,120409074057386),(1574,990912328639283375),(1575,130306826453197),(1576,842269349062525062),(1577,6936818041062713081990),(1579,13577366647034503503951),(1581,1693419988130259000),(1582,15503638591),(1585,995415378779332754),(1586,1139544861848338604),(1587,102266326270010),(1588,102266326302778),(1589,788210208400785510),(1590,1089998668676251814),(1592,1008891537675518010),(1593,100067302817846),(1594,134156727500975),(1596,9150593952648576835612),(1598,136904567431383),(1599,12617998483),(1601,1121521666642018461),(1602,1013422628717961364),(1603,1761343),(1604,96217066496016),(1606,842266599142539398),(1607,1135026963334570077),(1609,15100256345),(1610,9298172442927037055132),(1611,1139547611231781052),(1612,8486321992267675230262),(1613,15100223569),(1614,819754099772031039),(1615,6494042137350181625991),(1616,788223404620783751),(1617,1026944424327389329),(1618,1657391190574424112),(1619,1139547610761617589),(1621,12282323082),(1622,990912328639144093),(1624,842270998598467723),(1625,9187528014429429596364),(1627,9150548930945954291766),(1628,74959009283906837427200087),(1629,828762946549137542),(1630,1117015863091470423),(1631,1117015867252736089),(1632,117112015798416),(1635,7896134288640320413774),(1637,8597218685024632193230),(1638,8634085150470546735193),(1639,8929233021562488823895),(1640,76473561155699287719903404),(1641,12282347606),(1642,557138306461838821665126088838),(1649,927841585306673206),(1650,1026944424796725402),(1651,1026944424528707788),(1652,8412728729038447386839),(1658,12214648886),(1659,120410617364573),(1660,15772074038),(1661,2535548817784198423396314847182882),(1662,810742502202146832),(1663,9298194954321929101383),(1664,6494042135150420148363),(1666,1135043460975263849),(1667,1053962723153567882),(1668,11745337483),(1670,101167351873674),(1671,828762948495360138),(1672,101167352111242),(1674,1117025763930816617),(1675,1117021365884239977),(1676,74961665921321318558793817),(1677,14698274955),(1678,136351186878542),(1679,103371422700298190545748056),(1682,13651113095330339184727),(1685,76171477310752275358351477),(1686,465521978879489530049099808910),(1689,1089984369185931345),(1690,9150404784419448447030),(1691,15705333935),(1693,1099011914909573335),(1694,1094495120471548039),(1697,1094478076094898346),(1698,1094477526137757831),(1699,7600743172038122463310),(1701,85771570913305),(1702,136903225057464),(1704,1860049874130239575),(1706,1396179110363332663),(1708,1094495120404078731),(1711,83572481417240),(1713,810742502202212376),(1715,927840490828922958),(1717,1139547611231748280),(1718,8486484121854260568154),(1719,8265123242997524987979),(1721,67707889381477186628796509),(1722,1008905284121591904),(1723,47153494062834282639663137),(1724,702645114417979425),(1726,1035926881885814886),(1728,1094495120404390089),(1729,136904298659993),(1730,1099011915513651410),(1731,96723363782084074471358512),(1733,1099011913835569335),(1735,122408351372412926619615298),(1736,549957784193497929607120731413282958934050),(1738,12617998493),(1739,85771571437601),(1740,297140974715023048830978760738),(1741,123315045737123898500644930),(1742,6863017558368784269427),(1744,113812004118673),(1745,13208332681419566997542),(1746,11745312913),(1747,1914089222441812010),(1748,10537279627),(1753,123709555335313),(1755,8412728726288996737169),(1756,1026944424595398801),(1757,1026944420635943057),(1758,1053955570891857998),(1760,8966135553199758000274),(1761,1117005969499996217),(1762,1139544311153205436),(1766,2028481146123219314910669719347234),(1768,76473708765682324488282265),(1770,810742502202245148),(1773,10884029392041627942946),(1774,139102986346675),(1775,1121531012490952889),(1776,539769061058762446553242501160),(1779,113648177664765879021682744),(1781,9150422813660022513722),(1782,1139547609419407541),(1783,114857251076358489888112700),(1784,9298275989428407902297),(1785,9298086840441269624910),(1786,9298122867041077305433),(1788,8486186877131357364311),(1789,1135035762783133774),(1793,9150593986187239162008),(1796,9335174031210079535288),(1798,7896044216647773003834),(1799,12349530250),(1800,14698029195),(1801,1040432681274458250),(1803,53198934853679317580349574),(1807,8264848490437457002592),(1808,9150598488137800417432),(1809,74961702814823761507975312),(1810,73148720008353628869181578),(1811,9150548933144977547322),(1812,8043618171438351753274),(1813,8486466127797655748697),(1815,1026944424058912921),(1818,13577366654731286274096),(1820,8486484144393913065499),(1821,842273747645841542),(1824,9298167937122211668057),(1825,120408268578961),(1829,9150566911255912357917),(1833,788210208736026657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304c61c85cd0921 0x132c268844700b2 0x76c61c43ad875a 0xeb41d285cd0cfe) (w 0x52c3e241db89fe 0xdda1d2cd971012 0x113406d437780da 0xeb66d2852081b7)) (q (w 0xd741db832908a5 0x32c08f8170876f 0x78c3d6444d8286 0x78e15d82b90092) (w 0x251a07bc45501ed 0x114e28686d315e6 0x1d746738a971b6d 0x24b665b852c88ab))) (q (q (w 0x1672497cddf0d01 0x2974487459d8706 0x7ec33f493990f6 0x5ec659493b83ee) (w 0x24fe49d85090a0a 0x5cc49f859d0a89 0x40416688928b3b 0x2c8c466493f81f2)) (q (w 0xe5c61c890c928b 0x8242594947871e 0x24ec286881300c2 0x252e0fb81fb192e) (w 0x267c1ac8d3306b9 0xb3407c82010e4e 0x1840ef472787aa 0x251c393494d861e)))) (q (q (q (w 0x51c0ef841f069a 0x253443e83570fe2 0x252c44a866104f6 0x135c0f88209120e) (w 0x26e440984f911ba 0x5ec0fb81fb192e 0x1c9e49d859d0a1a 0xd7c4a5c6e902dd)) (q (w 0x29f4164827118da 0x5cc104894d10fa 0x7ec64b81f102f6 0x1042138c27b03ee) (w 0xc3408082010e46 0x22ec4a38271112a 0x26e439385dd0cc2 0x7c40bd88dd1026))) (q (q (w 0x24ec27c850d09ae 0x7dc0fd8c970b3a 0xd7e363831c84e3 0x1674104866104f6) (w 0x1cda363c2d7061a 0x201c3fe84150446 0x24ec27c850d0d8e 0x7dc0fd867b0c2a)) (q (w 0x352c0ef46c7861a 0x5ec10487d50dae 0xd5c186893b0a1a 0x1674363866104f6) (w 0x135c080869a8e4f 0x51c0ef4947861a 0x9ec39389470fca 0xc3436383570cc2))))) (q (q (q (q (w 0x13e4138859d0412 0x68c34f46c79276 0xc9433b857905ca 0x1de43728a2f12aa) (w 0x16cc1a685490efa 0x215c46d85df11b2 0x1f0c45783af1872 0x27ec36b8015042a)) (q (w 0x51c16482190dd2 0x235444487e5059a 0x5ec0b98209105a 0x185427c81f103c2) (w 0x7ec64b893b0cf6 0x9ec1ab826103ee 0x224a10ac59d0cc2 0x177c2ed8a1d0a92))) (q (q (w 0x17f410c82c912d6 0x30e449f42e58c02 0x99c137838f072e 0xc94164802e875f) (w 0xaac30082e50432 0xebc39587250dca 0x1b2444242e5883e 0x1c8c07c83af059a)) (q (w 0x325c17284110406 0x7c41048215082a 0x19ec30a850d09ae 0xd5c0fb81fb1276) (w 0x8562ce866104f6 0xb3416484150dc1 0x7c410a87ff100e 0x185427c850d09ae)))) (q (q (q (w 0x7dc0fd893b0cf6 0xb9631787fe842b 0x7ec64b81f10c5d 0x52c0ef43af83ee) (w 0x5ec10486d70f7a 0x7ec64b82e5075e 0x7dc0f8893b0a1a 0xebc4b48bdd042a)) (q (w 0x9c4363859d042a 0x9c605d81de842b 0x15245728beb0bfd 0x177c2ed88c91196) (w 0x864138841f10aa 0x198416480f904f6 0x6bc46088cd059a 0x135c0f88209042a))) (q (q (w 0x19ec30a84f9192e 0x24ec0fd81f70b3a 0x2c8c1e989b883e3 0x7ec0bd8c9703e2) (w 0x24ec27c850503ee 0xd342a4876883e3 0x143440689b8842b 0xb962cb89b884e3)) (q (w 0x1f921d7c62b162d 0xebc13143d3850a 0x167633b87ce8b2f 0xcd419b863917b1) (w 0x18061fa87068b67 0x1a7e399817b1399 0x1784103807b1981 0x5cc4a58bc10322)))))) (q (q (q (q (q (w 0x29f40fd873302f6 0x19fc61785b303ea 0x206c29f863905f6 0x1ee0bc8c050d3e) (w 0xf540c8c41f0d91 0x7443b98e248b67 0x13e417d87330b9e 0x10c164407b80f6)) (q (w 0x5e431d85e30396 0x7462d9807b05f6 0x178c13b8141040d 0x23622e7c2cd0592) (w 0x237c46d88c1042a 0x7ec0fa85ce8bc7 0x16cc03d82fb03a2 0x7463748baa80f7))) (q (q (w 0x5ec03d85df02e6 0x35140688a9c80f7 0x7cc0fa8165192e 0xbec03d8d43011e) (w 0x6e00d857280f7 0x7ce45e855311d9 0x1fcc3e8875f11d9 0x23fc0a3814b029e)) (q (w 0x27c122873a83eb 0x4bc18f832103ce 0x4be35386e50262 0x4c608082d70819) (w 0x310a0f3c2970fa9 0xeec2d241fb9666 0x6842ba4245876a 0x95413141a18352)))) (q (q (q (w 0x280c4fa83af0126 0xebe2878dc484c7 0xed63ea814f0fcd 0xc0a1ddc1471011) (w 0x87c0ff8a03184a 0x224c2a488908a1f 0x173e64c887a8aeb 0x150a31dc47908bd)) (q (w 0x1a14552469f8f3e 0x98e0ff82628d4f 0x2d0a363c0870db1 0xa5c28e4025804a) (w 0x23a43bb8acc8d93 0x23e469288c48dc3 0x1c1e2b0855b11aa 0x2432393c84f0821))) (q (q (w 0x241c48989151c6a 0x1f2c38f87cc8e57 0x1cee6a886da8e67 0x3702362c20f0d89) (w 0x1dce1198b1b0162 0x15144dd83d11665 0x119e342846687a3 0x97c09d85e908c9)) (q (w 0x80639482008d0b 0x19ba3bec07f0ff5 0x2c9240dc31d0bce 0x192614782950c92) (w 0x213e06b80dd0df1 0x1cc413f85e5097d 0x2edc337427f87b6 0x6a43fb880b0bca))))) (q (q (q (q (w 0x17c412481149183 0x9046c841158cde 0x4542de85c90dfa 0x16446cd8d8f1182) (w 0x202c25d864b0352 0x139430b88010fee 0xf6c3cb87870ece 0x192208ac3e50556)) (q (w 0x1d9c3cb8115090e 0x20043fb880b07b6 0x205208ac4e50c2e 0x2edc3904241872a) (w 0xf941558bff0a96 0x1e1c3268c5b0b26 0x20ac3a1870f07b6 0x11e42438d9b1b1e))) (q (q (w 0x139427481150482 0x20043fb880b14f2 0x202440a86170cca 0x1bf41218d90822b) (w 0x185c3268c5b0b26 0x171c34486490b92 0x12fc3b387970556 0x202c1ed83e50982)) (q (w 0x185c29188010fee 0x120c24383db0f0e 0x90608a8809102a 0x9041ed827f06b5) (w 0x205430b8809022a 0x20442ed87fa822b 0x90640a86170a46 0x26ec2a1876f0f65)))) (q (q (q (w 0x1d9c26b866b101a 0x138437e427f87b6 0x192c60a828f100e 0x11bc5998499072a) (w 0x1c8433788110a82 0x20043fb880d04fe 0x1e5c3c384d70bea 0x185c08a824107b6)) (q (w 0x177c3fd4115902a 0x4540f38c5b101e 0x205430b83db0f0e 0xf7c3668288822b) (w 0x37c06c870283cf 0x34ec3a082cc8483 0x9fe21484cf16b2 0x1512144c20f0f99))) (q (q (w 0x19b41b2435b892e 0x1cc4505835c897f 0x182c21685c289c3 0x1f4a216c62b1786) (w 0x10b4501454b841e 0x164e6fc88e6885b 0x1b8a2e1c34910c9 0x2eac2c7811d049a)) (q (w 0x9364b5823301ba 0x6fc12d831908b9 0x23c08e8af10dc6 0x23e20f83970466) (w 0x23c51281190935 0x1544430824d032a 0x1fec4b5886309c6 0x317433285470bbe))))))) (q (q (q (q (q (q (w 0x218c0708772811f 0x23c2ef819592d6 0x2182047c4b518ba 0x215420a85d7056a) (w 0x1fec2718a21083e 0x1c24332808f0bbe 0x1544ae408f8bbe 0x42c3788af116ce)) (q (w 0xbc4011424d92d6 0x326c17a402390b2 0x2364ae806d011a 0x23442c81550045) (w 0x1054137872513ae 0xe5c3ed896b10aa 0x9344318247083e 0x25ac06685d710c2))) (q (q (w 0x8e62e808f0bbe 0x3345b9804f1755 0x216408586d512ba 0x21c411404f92d6) (w 0x13a046c1430d6a 0x8c26b84dd0bbe 0x208a011c08f18ba 0xc34084808f81ba)) (q (w 0x35c0474247820e 0x91c35a8969061a 0x20c4ae408f92d2 0x267c1bb895c848f) (w 0xe5c20a82c10e36 0x1dcc1a6872f0dea 0x3745de8baf0bb6 0x91c070841f01ae)))) (q (q (q (w 0x23a126c4b5011e 0x35c3634319932e 0xc64123824d12ba 0xad2047c023011e) (w 0x91e20f82ed09c6 0x91a126c34d12ad 0x1dcc39786f5082a 0x12d45de8baf0bb6)) (q (w 0x91e06e80d701c2 0x1aac16782770ce9 0x37404181d5023a 0xad4123884e856b) (w 0x91e4cb808f0cca 0x31a2046c0d70119 0x23407c841f0796 0x246c25a8e29061a))) (q (q (w 0x91c4b48665011e 0x16ec2dc408f861a 0x21844f481d90ce6 0xb041c783970e2e) (w 0x21541a684150626 0x85c20f87091756 0x1994510896b10be 0x155404787fb09c6)) (q (w 0x32aa123c0230bea 0x65457881ad03b2 0x6564b5821710c6 0x23c01184b5048e) (w 0x23c10b896b0a4a 0x91e669821683b3 0x85c26b84dd009d 0x170a027c1d9011e))))) (q (q (q (q (w 0x303c34182d10086 0x1c5c1cb89e910c2 0x85c5d582c1049a 0x105420f885f069a) (w 0x7640858195048e 0x12d4011808f12d6 0x1e6c6334023809e 0x1e0c3b1404f9c4e)) (q (w 0x93c2fb85f9011f 0x29b42de82dd0b4e 0x1c841ef8699098e 0x23a0cac30d05b2) (w 0x17ba047c30d0bee 0x93c0ca85f90c32 0x29b451782dd0b4e 0x11141ef8699098e))) (q (q (w 0xee418682d90e42 0x2e3a0ecc5bd08ca 0xa0c1dc81d906e6 0x28bc4bb85130bde) (w 0x11141ef86e5098e 0x119418682d90e42 0x177445e41d98b7a 0x91e38685a306ba)) (q (w 0x12dc05182a50839 0x24241238603141a 0x1bcc1b783750b12 0x108c5b788fd1156) (w 0x104452784c714da 0xc3416c8721088a 0x1c4c44b85bd08ca 0xef42a485948147)))) (q (q (q (w 0x29b42f580a3065e 0x23c2fb8465098e 0x211410588970b7a 0x3472051c8fd041a) (w 0x4fc051846107da 0x17dc04785210446 0x22ac42281d9032a 0x11141ef869911fa)) (q (w 0x119418682d90e42 0x28e44b890f0b7a 0x28c13e821b04d5 0x225c18683df0d9a) (w 0x168461383008147 0x267c51783f50c02 0x36943e8413f884a 0xc342f088bd027e))) (q (q (w 0x219444b80f9121e 0x4140338cd0827f 0x150c3ae8ca308a6 0x12043cd40678a1a) (w 0x7546554105852e 0xc3c431887d032b 0x91e1868895059e 0x241c48981050fe1)) (q (w 0x23342ef80cd0086 0xc3c431887d01c2 0x91e123830d112a 0x46443e80dd0de9) (w 0xc3444a830f023a 0xfbc3794247848e 0x12140e0845f09b2 0x93e211899d07d6)))))) (q (q (q (q (q (w 0x18fa15ac5df10c5 0x167216ec8631a12 0x145c3b3820900ea 0x9dc1688d1507b6) (w 0xb3c16688bb0086 0x91c2ef85e116ca 0x18408e886303aa 0x1bd40568c8c80eb)) (q (w 0x814573431980ea 0x1d437a88630632 0x241c2d488ba80eb 0x8a42ef85e1014a) (w 0x1cf40cf824303d6 0xa140ef826d04d6 0x2dbc43188f91082 0x91c1ef86cd0846))) (q (q (w 0x8a62f088ba833f 0x1fc443e819f1199 0xabc31f80dd01be 0x1d603a8061000e) (w 0xa920cfcd070de9 0x176c48643198902 0x93c49888ea865f 0x1f3c03f8b4311ba)) (q (w 0xa140ef820f0bee 0x23ec47c88a91082 0xabc50f8863048e 0xdbc16e87f086df) (w 0xabc07888bb143e 0x233423f803286df 0x27c07080eb01d2 0x5ac4b9869d0002)))) (q (q (q (w 0x210418a820f041a 0x643e824311f2 0x38405285a91199 0x40ef829312e6) (w 0x1a8c4eb82dd0fe2 0x21f41f282d5143e 0x91c47c824306de 0x241c07882af1176)) (q (w 0x19a000c2bf081a 0x1ec317403391f6 0x1d450f409f8396 0x77c10787cf0066) (w 0xce16882470c0a 0x2c8a02bc14f00ad 0x178425688bb06aa 0x244c25a88630bbe))) (q (q (w 0x1fc4667848b119a 0x204c302890d05ba 0x14ac26e84df122a 0x4ec2378425133e) (w 0x296030824708be 0x401581bf040d 0x2f4408f88950dea 0x134407c806110c6)) (q (w 0xd4c1c7806d127a 0x10944cf8343123e 0x184123813b09ae 0x2d1a000c0a511ba) (w 0x16fc21383bd0ada 0x2e411080a68057 0x67c020868701f6 0x13cc07080df10fa))))) (q (q (q (q (w 0xdb41a8848d1056 0x110447c88a91082 0x233445d88dd0cca 0x67a03ac075112a) (w 0xe3c26880df023e 0x11b42058075123e 0x11bc1ef88cd0002 0xac32184d708be)) (q (w 0x177c48385e11176 0x243443180a511ba 0x267c53680610276 0x91c1ed8767084a) (w 0x115c6198b708003 0x241c25688bb0002 0x267c43185df0bc2 0x135c22f846f084a))) (q (q (w 0x237403082470276 0x33c4664001814a 0x244c24587f108f2 0xae030824708be) (w 0x92c39e40018002 0x1d62fb8bb70e42 0x2b4419d844b1899 0x135c23788630cb2)) (q (w 0x117c2c280a511ba 0x448a84610276 0x2961238061121a 0x118405285df1a29) (w 0x218c4868001122a 0x17ca000c605048e 0x9ec10486610b0a 0x4104802b03be)))) (q (q (q (w 0x1d9c030845f08de 0x8a2000c24707b6 0x6000886307e6 0x198401b859b0d81) (w 0x26e43cf860e8057 0xde00088eb11f6 0xa143f884ab0a82 0x4cc489851703be)) (q (w 0x44758061048e 0x29e2bf88ba814b 0x171414382830d49 0x19c4339873d0872) (w 0x135c01b83410ef6 0x23e4420854115b6 0x4475806111f6 0xf6c3cb86db121a))) (q (q (w 0x2eec3e740b9848e 0x144c5be820f1a2a 0x4475824711f6 0x2e4074c3e9056a) (w 0x91c1ed8767121a 0x345435d85348173 0x91c25084a31226 0x11bc15a800111d6)) (q (w 0x1f3c10780a481d7 0x26e42a080eb1946 0x23ac47d80b9122a 0x23aa052c2610002) (w 0x2bfa05cc0010a8a 0x245440983db0f2e 0x23ec26b89b90f3e 0x243400088eb048e)))))))) (q (q (q (q (q (q (q (w 0x29400088eb0a86 0x3ae2868af2814b 0x91c14587a30a39 0xad4483800111d6) (w 0xcd471787f11226 0x23ec00088eb014a 0x23ac0528335165a 0x345207dc8fb0002)) (q (w 0x3ec1f484611876 0x29448682b5122a 0x1e4c4a240fb848e 0x67e15a890711ba) (w 0x24340cf84f915e5 0x91c211870d066e 0xde41c083e901f6 0x23ac05283ff1176))) (q (q (w 0x178405340fb8002 0x1514673846f119a 0xad44838863048e 0x23ec00088eb066a) (w 0x29630280a501f6 0x2ccc48986c90fe1 0x23ac12388fb1536 0x11bc15a89070002)) (q (w 0x4c409782ba814f 0x23e444a8a1f0202 0x2941ef869900c2 0x1e6207dc813048e) (w 0x9ec16885bb1a9a 0x1840ef85170be2 0x91c1ed876707d2 0x328c25084ac825f)))) (q (q (q (w 0x23ec097820f0f9e 0x4be15a800111d6 0xa5c019c0330e79 0x34542ce875f0fe2) (w 0x18447d812f1226 0x447583db0ece 0xad407888bb048e 0xa5c2408564825f)) (q (w 0x18412380328263 0x1fc2019c00111d6 0x161c14b859d0ebe 0x241c00088eb11f6) (w 0x88607888bb056a 0xd7446e838f06d5 0x125c466834d0f26 0x241c07888bb11f6))) (q (q (w 0x218c2ed890d056a 0x67a114c00111d6 0x19844dc84f906fa 0x176c48682290a7e) (w 0x9ec110891300b6 0x23ac43188fb0066 0xf6c3b3812f0002 0x3c445d84230e1a)) (q (w 0xac489405b848e 0x1ec019827b0442 0x143427c88dd01f6 0x23ec29f84d71372) (w 0x1d9c097800111d6 0x91c052887d07b6 0xcec28486ca8057 0x23ac47d8d33014e))))) (q (q (q (q (w 0xac02d80f10002 0x42a188ea8057 0xdc542832e8067 0x29c1ed83350f2e) (w 0x218c123803309ae 0xcba019c02b122a 0x91c1ed876701d2 0xcc015891510c6)) (q (w 0x1cac2de86068067 0x77c13d85db121a 0xac48a806110c6 0xad41ed87670066) (w 0xcc05c4037848e 0x1bcc2788afe80b7 0x10e452d85891026 0x16c1f48ca308c2))) (q (q (w 0x176c3e7890d00ea 0x1e5c01b820f041a 0xac48a803307b6 0x447582b5120e) (w 0x23ec123886300c2 0x642088a911f2 0xd22015c3ab1a1d 0x1f82019c12d0256)) (q (w 0x176c3ed40378322 0x1862ef87da80b7 0x1c82052c2e30981 0x1458e40a78c2e) (w 0xfd430a87b11a76 0x2a5c23784610976 0xdc3f783d50fd6 0x1fcc2c3805b035a)))) (q (q (q (w 0x2e603087ed092e 0x87c3d8875d0cf9 0x1aec30a8677167a 0xf6c29a84bb0ece) (w 0x11bc05c87f51372 0xdc3f58a97092a 0x1fcc2c3805b035a 0x16e03087ed092e)) (q (w 0x2e618780e10fb9 0x20a42a1405b80b6 0x12ec30b87f51372 0x1fac24a846f0172) (w 0x16c00084970fe6 0x2e6202dc0610fda 0x276401e40a98152 0xb9450840b98fb6))) (q (q (w 0x360455240e984c6 0x1784002854081e3 0x146400087db00b6 0x47c08487d505ae) (w 0x1f7c3ee814301f2 0xf46af80e10172 0xb645ef80ec80b7 0x3ee2a483fc8173)) (q (w 0xf2449a85ed0811 0x14cc1cc835c8257 0xd342bf82c108ee 0x542118b6f0e1a) (w 0x41c35087d9061a 0x1f5c6848da50216 0x8fc3f383b50fd2 0x342401e40158fb6)))))) (q (q (q (q (q (w 0x543f1812f8fb6 0x1843f64015876a 0x36943ed4015802a 0x5600a803680c3) (w 0x543f2810d00c1 0x201bc23f076a 0xcd4258406194e6 0x94c63241918baa)) (q (w 0x237a0cfc22f0562 0xb0420a87e50902 0x14f44974221854a 0x35ac2cc8bc28453) (w 0x90e27c84ce845f 0xae2123c6130001 0x261400042539496 0xa4e5f6801e8517))) (q (q (w 0x237a158c46f092e 0x50a15ac90f0e3a 0xb3c35a8971010e 0xafc06e8bd4857f) (w 0x2d5c16ec2cd0012 0x8841d0871e85cb 0x7dc185805d11be 0x23b41a6820712ba)) (q (w 0x1d444678277019a 0xb345b280e10106 0x24242f088bd0f4e 0x243c16e82190002) (w 0xafe15f82e50bb6 0x16944d0866708c5 0xe5c011842514da 0x1bb43c280a885bb)))) (q (q (q (w 0x71c34686bf06a2 0xf9454783970ea6 0xafe15f82ce838f 0x21fa172c0871245) (w 0x20c381830f01ae 0x2dc624430b810e 0xfd415a40b79472 0xc2c0368205016e)) (q (w 0x176c04588bd05ca 0x1f4404180870e06 0x20141d8408b80fe 0xad63778000816f) (w 0x1eda172c4ab08cd 0xf6c26182030f2e 0x17cc18d85348407 0xf6c3b3859107e2))) (q (q (w 0xa542e886448617 0x1bcc2fb831d051e 0xcbe0118898863b 0x78a1a8c7050be5) (w 0x6960d2822304fa 0x11320f1c0cb02dd 0x10a40004353818e 0xdae305800086ab)) (q (w 0x21b7c6090001 0x17d431c43738c1a 0xde64b8800086ef 0x10d211dc5f50475) (w 0x18ac000437d8bea 0xe662fa84328703 0x21d0c5f5086d 0x8cc00043b5885e))))) (q (q (q (q (w 0xee631680008467 0x211bc2370001 0x2c4c00043c99516 0xfbe5d180008797) (w 0x29ba1f8cb9b0001 0x1e2400043fd8bea 0x10a64a48000883b 0x2217cb110001)) (q (w 0x17d43a344339232 0x10de52b8000886b 0x30ea21cc5f51825 0x17d45eb444d8bea) (w 0x119e421800088bb 0x2bd2236c5f51829 0xadc00044858bea 0x122e5b08000856f))) (q (q (w 0x2d9224dca610001 0x28fc00044b18bea 0x131e5028000896f 0x2279cc750001) (w 0x34f400045258c82 0x14d669d80008a67 0x34aa29ecd450001 0x2cf400045518bea)) (q (w 0x89e11380008aab 0x22b6cd8b0001 0x2d6400045919ad6 0x166e6ac80008b2b) (w 0x22bdc57b0001 0x17d46e8459d9b02 0x87e10f80008b43 0x22d1cdc10001)))) (q (q (q (w 0x361400045a994d2 0x16062c080008b73 0x22e1ce090001 0x17d432a44af895e) (w 0x8962fa82248ba3 0x211ac2350001 0x17d41e245d58d5e 0x17b62fa8828878b)) (q (w 0x22f7c5f517d1 0x1400040b38166 0x2260448000800b 0x38a2f8c5f50f81) (w 0x17d43c840e38bea 0x18162fa8c6c8bf3 0x772303caf10001 0x17d41d841dd8bea))) (q (q (w 0x18262fa86628763 0x2008c0110001 0x2f0c000460b94ce 0x183e2fa8a948c1b) (w 0x1d2a309cbe10001 0x16d400046198bea 0x18ae2fa863c8b6b 0x22a7c54f0001)) (q (w 0x17d45f8458f8b1e 0x18e62fa86528c5b 0x231ec9f90001 0x17d4317422d845a) (w 0x7fe0ff80008c5f 0x2087c10f0001 0x20fc00045978b2e 0x76e2fa81da8c7f))))))) (q (q (q (q (q (q (w 0x2216c42d0001 0x17d439343af875e 0x19162fa87068c83 0x1d6a131c2630001) (w 0x143c00046498bea 0x194e3b980008a1f 0x27a13fc27f0001 0x3c4000409f8bea)) (q (w 0x3a6074800081e3 0x67a095c5f50255 0x8bc000419f8bea 0x2de2fa80b68003) (w 0x77a117c6a71375 0x8c47745f5841e 0x392c476465591a6 0x199e6f888ee8cc7))) (q (q (w 0x1b8225bc4b718a5 0xf0c211466b9ade 0x1cf21e1c02309c6 0x277464e8285028e) (w 0x5b439f80e1007a 0x4740b8816f05a2 0x59c16480df0232 0x47406f811918a2)) (q (w 0x44606f81110cdb 0x442339c2850e79 0x44633686b501b2 0x138c17185110579) (w 0x84400742bd8202 0x15246d3400f8426 0x22dc45c8213884a 0x35b42d34511883e)))) (q (q (q (w 0x7b62128a6d03da 0x19b6469847911bd 0x219c290802310ad 0xc3419788888ceb) (w 0x224c1848890865f 0x189e2fb86268cfb 0x3732343c1750ff1 0x55400a468d87f2)) (q (w 0x387a34ecd75002b 0x154c44246a381be 0x154c43646a59116 0x1abe11183d88d4f) (w 0x70235fcda917a5 0x1aec1ca46c18292 0x1f72363c87f1102 0x21cc0e08149131a))) (q (q (w 0x21fc05288810552 0x115c23784d710ee 0xaa643487fd0912 0x125c3ee86c110e5) (w 0x11bc26b82a9093e 0x14da154c7fd0912 0x444426449f8292 0x1b262a98c728d83)) (q (w 0x1bb62a985dd10d9 0xaa2377c1110a41 0xa4437e42a98d82 0xe54337864b09de) (w 0x20741718d35014a 0x12243fe846f10d6 0xf843cb878710fe 0x17b4440429190d2))))) (q (q (q (q (w 0x126402d85430522 0x21dc15486c1092e 0x13be2f0884c8553 0xf5a2f6c3351c05) (w 0x70c30d839f0b1a 0x84c5ff85a5038a 0x2a3c40e88790b9e 0x109453683e50556)) (q (w 0x20ac37f83330e22 0x1bb42cf886b10ea 0xda4237845f08ae 0x21ec2ec86a6838b) (w 0x1a9a0e2c46f038a 0x113c5ec846f036e 0x16ec2f681c50682 0x13ac2738871090a))) (q (q (w 0x70444084d709be 0x11bc43b887f093e 0x39c36088690912 0x1ff415488730292) (w 0x173c20580a0836f 0x1dfc2ee84cb03b6 0x21b419983a30bc2 0x139c438855307f2)) (q (w 0xaac44084d709be 0xf9424f81c108be 0x1224237886b10ea 0xaa443981490d82) (w 0x12441d986430ffa 0x2920dbc877036e 0x6dc36140a589da 0x71657b8438836f)))) (q (q (q (w 0x17a433f82d10a2d 0x173c1c785a50b76 0xbac19b85dd0872 0x29b443d861910ee) (w 0xba428b41db884a 0xa54147868d0d22 0x17640ed887f032e 0x1db41fc886d15fa)) (q (w 0x21ac40e8875026e 0x135c0db848908de 0x1ff426f887109ce 0x76c1ed873083b7) (w 0x384440f41db8912 0x1f743dd80cb018e 0x76c0a4814d829a 0x5263fe84df10e2))) (q (q (w 0x11bc0a4814f0381 0x1eea0a4c4890ffa 0x2dbc5f641db8ebe 0x11bc43882a98846) (w 0xba60db801f0912 0x4c41e28b330fb9 0x122443b887f090a 0x21cc27c81b7003e)) (q (w 0x1ff40a382e90292 0x12141e28b330fba 0x21cc17481b709f2 0x20da098c8770292) (w 0x4c459a886d0afe 0x21cc17484f9038a 0x122423788770292 0x712098c1b7003e)))))) (q (q (q (q (q (w 0x21dc54d84f7073a 0x108c5b78bed10e2 0x6dc00f846f0912 0x127c0a685368293) (w 0x2fb4438814910e6 0x108c5b787fd08de 0x6dc00f81311102 0x29c43d41498912)) (q (w 0xd24271887108da 0xb445d28870829b 0xcc260869b10d2 0x11bc29b84ed014a) (w 0x22041ed87970ffa 0x6dc00f84890262 0x21a2019c14910fe 0x29616882e3174a))) (q (q (w 0x1e5c43b814d1665 0x2fb443880a507b6 0x6dc00f842316de 0x21fc01988730ffa) (w 0x11bc24481311102 0xa443ee40338292 0xd2426b8a590066 0x21c43cb87fd014a)) (q (w 0x5241ed887f17da 0x108c5b782f50816 0x11bc24481311102 0xa4a019c1b7003e) (w 0x12242118b6f0932 0x2ac1cc40a588de 0x21c408684cd0272 0x1a7c1e083cd014a)))) (q (q (q (w 0x12a459984a30f3e 0x29601988770932 0x2ae1a083cd16e5 0x11445f7809100d1) (w 0x50c055833b091e 0x43427d8af30a86 0x246154801e80d3 0x21c4244846f091e)) (q (w 0xcc43b80a500d2 0x4e64eb83e48263 0x21c435980df0121 0x122443b80a500d2) (w 0x4c4055846f0066 0xcc43b8af30a86 0x320c3634091814a 0x29404889250a1a))) (q (q (w 0xcc244846f10ee 0x2460a387fc8067 0x1f740aa88730a1a 0x52c0ed8872814b) (w 0x294098c877029e 0x14340ab88728293 0x104a0a6c1490ffa 0x21e20dbc0cb0d66)) (q (w 0x6dc3dd41c58a3a 0x2940a487fd029a 0x1afc09887fc814b 0x4c404887dc8263) (w 0x10742dc81c48123 0xcc43f86bb088e 0x24c4365845308de 0x554439875d0da6))))) (q (q (q (q (w 0x1f74052848910ee 0x33d2048c0910262 0x21fc10783510b0e 0x150c36984ab07d2) (w 0x55c0a888730fba 0x2443dd80a50912 0x2940a587fc814b 0xd7a048c0910f76)) (q (w 0xbb413d84890412 0x2963fe80911102 0x1cc04b80510825 0x1eec0a387dd17a6) (w 0x3cc05287fd0296 0x2963fe81470fba 0x50c02c819b1099 0x2d7c04a801d17a6))) (q (q (w 0xd401c814f10e6 0x51c3ee814b0f76 0x3d464a401d8ffa 0x53c439822f003a) (w 0x1f7443b814b0f76 0x7604887fd028e 0x51c3ee807317a5 0xd63fe814b0f76)) (q (w 0xe649280f71945 0xd401c83d10131 0x1eec4dd80a5003a 0x51c0a588730fba) (w 0x7643b87fd029e 0x213201ac255054d 0x7401ccbd31a12 0x1aec28e88368123)))) (q (q (q (w 0x21fc23780910912 0x25600e88771262 0x254052c1510f75 0x15f204ac0910fba) (w 0x36e405240f3889a 0x2443ee801d10ee 0x554439401d812a 0x7604887dd003a)) (q (w 0x3392048c40b06dd 0x1aec2964095821a 0x12241ed8787014b 0x36ec65b8489017a) (w 0x3d643b84551262 0x3de43c84890afd 0x175c07b85d910d9 0x12f207bc01f196e))) (q (q (w 0x1224211870d07ea 0x3d43dd887119f2 0x21dc03484ef10da 0x7c5b7849c81eb) (w 0x122435980df0846 0x3d4036884d0286 0xb8443440f588de 0x207443a806d12ba)) (q (w 0xda426b887f10d6 0x15043cf86d31102 0x1174002413190ee 0x108c38684bd01ee) (w 0x13ec43883e90912 0x21dc2a0879f07fe 0x3de01c81310a8a 0x3dc01cc03901e9))))))))) (q (q (q (q (q (q (q (q (w 0x15c467c887a81eb 0x2f2c002801f19ea 0xe42a08507070e 0x320c1f4809510e2) (w 0xe6244887701ea 0xe401986d301e5 0xe643b80f51906 0x12079c3110a81)) (q (w 0x4fc15c40f589f6 0x4c60fa881481ef 0x1a0209fc5090681 0x53c445414984e2) (w 0x198c40a414d8ffe 0x1b3a0cdc13b0c76 0x224c080879505ae 0x19420dbc8db1022))) (q (q (w 0x14620e2c9330b0a 0x27b438041db85ae 0x95623c851c83eb 0x22c2138c1551a3d) (w 0x3e4081806f069e 0x1ca4160826704de 0x108c471883116de 0x11d44698415047e)) (q (w 0xdc186847b08fe 0x143426b85030176 0x1bc09c827080df 0x14342818037061a) (w 0x1be564850d0d42 0x40e1308d09042d 0x55408180d916a9 0x40c070801c8207)))) (q (q (q (w 0x1be286806f006e 0x40e01b81550775 0x4e63f581471019 0x1f6a035c72d00d5) (w 0x1ac03f877d028e 0x4e436b83891946 0x4e44dc802d0206 0x1bc08185050a12)) (q (w 0x18b43d5814280d7 0x1be08e84b10d06 0x3752133c0cb02d9 0x1ba137ccfd0296) (w 0x31c13380cd0476 0x85a11dc26f00d6 0xc0c133cc650bb6 0x8ec14d82a306ee))) (q (q (w 0x4fc254803b018a 0x1414035826f02ee 0xd4133403b874a 0x964133403582ea) (w 0xd60ba803519aa 0x5d412b825d19a9 0x5d4066803482eb 0x5f409f84a90196)) (q (w 0x1ac1d2803b0a0a 0xe0c06581750542 0x5f409f84a9130e 0x1ac1d2803b0a0a) (w 0x18bc0e781e2806b 0x5ba01dc07b018e 0x7340d54175818e 0x28dc0f884590106))))) (q (q (q (q (w 0xec0658175019a 0x12a44c38385018a 0xd40bc817b027e 0xd61d2850500d6) (w 0xee473814f101d 0x250c2a386150a69 0x2241a188790ed2 0x292062c8770866)) (q (w 0x13fc06285d70926 0x1cc4494887709fa 0x135c0d387351266 0x182052c87f003a) (w 0x3ba062c48b015e 0x2a5c43f88730d76 0x7423784930922 0x6b443b85350c2a))) (q (q (w 0xd5426784d7153e 0xfcc270827481df 0x2cb41f7413f803a 0x21b409f887309f2) (w 0x3bc21982b70686 0xd0426b838f0b3a 0xf2c26783c9153e 0x3be43b81ad06aa)) (q (w 0x4fe062835514b1 0x22440f8b2f01dd 0xd5454f84910a66 0x21dc0628061046e) (w 0x5d609080c48113 0x11bc2c180a501dd 0x15ec29980270052 0x2241f784f910e6)))) (q (q (q (w 0x9fa014c3550852 0x224014881f0b36 0x10a40628061046e 0x2132014c13f02ea) (w 0x118a014c0290aae 0x1b22030c40f088a 0xcc439846f003a 0x20ca019c489109a)) (q (w 0x22604180871ca6 0x21ca052c65510dd 0x3be00e886d0aa6 0x20ca09fc11d0961) (w 0x22c20bac01302ae 0xfcc1bf4179998e 0x1920d3c46b02aa 0x135c27c8857072e))) (q (q (w 0x175c430819107fa 0xd0c0d388590daa 0x6e443286050902 0x11ac42e829d031e) (w 0x6c43ed821710aa 0x85c42e81d10a42 0x1cd40e2860480cb 0x5540d3876d0686)) (q (w 0x64614b848108d6 0xb4442b873b0649 0x24740cf805d02a2 0x216456985d70f72) (w 0x219424082970322 0x1ba408e818f0c6a 0x1940668bab0fb6 0x17610b885d10aa)))))) (q (q (q (q (q (w 0x1ac43978397104d 0x19607c811913f6 0x1720c8c287063d 0x2574586405d8bbe) (w 0x48c5fb8c49016e 0x48423583d503ba 0x175c02e85df0cea 0x46c08f882280bb)) (q (w 0x1a6c3348736816f 0x46e11184150a32 0x235a091c50b1509 0x13e44ea419f8552) (w 0x6ae07e88f6834f 0x11cc23e82811649 0x20d42ac84bb18b6 0x27a449985871146))) (q (q (w 0x79c2128a2f0822 0x197c35541b987ca 0x84a0e2c0dd086a 0x6d447f41cd8b7a) (w 0x38447280dd07ce 0x4840e241b58bbe 0xf5419f833d034e 0x3842b48555083e)) (q (w 0xc3444785630bb6 0x5dc64e8715036a 0xc4a0dac17b02fa 0xe5c48189d509ae) (w 0x6d446b8023082a 0x35f434588f7069a 0x15542ef80e10bb6 0x107c64e8715111e)))) (q (q (q (w 0x5dc2b48563061a 0x22d2011c17b02fa 0x27542f084d71342 0x22d20dac5db11ee) (w 0x212c16e81c58bc2 0x35f42a48415036a 0x4442ef88f70d16 0x5ec0bb817d0bb6)) (q (w 0x158c2b4855511ae 0x67a0dac0230a42 0x5f40bd868b0046 0x67e049846f02ee) (w 0xb6416b81491205 0x159c2b4833905a2 0x158c0cf84668293 0x119a0cfc33f0ad2))) (q (q (w 0x74619f85690ac6 0x19ec4ea850d0605 0x159c0bd856902fa 0x78c053884a83c7) (w 0x5ec0e881490046 0x67c47f817d02ee 0x3f2053c1b5111e 0x38405388f70046)) (q (w 0x9ec51687a8814f 0x67e0bd817702fa 0x6d61bd84ab0125 0xf7c366819f1aa9) (w 0x78e01180a710ee 0x31c03780cb1391 0x1a4c52887eb0432 0xcfc19e817b0672))))) (q (q (q (q (w 0xd407c83ac80df 0xbfc26b873d0d36 0x240c4f889d505a2 0x24cc0cf82af00de) (w 0x6d447f83e50556 0x74420a8023014e 0x5dc0be817b0d16 0x3554447403591ae)) (q (w 0x1b340cf81d1006a 0x8c053887707be 0x1bbc0f1888e806b 0x18f2037c0350046) (w 0x1bc01a8da903a6 0x1fac0a885f480df 0x8c03787c9019e 0x1be01a80a7033e))) (q (q (w 0x2cac16889f11205 0xf7c372819f0e7a 0x1bc4068023014e 0x29c0678138814f) (w 0x1cf201ac03500de 0x1be011888f0292 0x1bbc63e88ff050e 0x38443b40a78046)) (q (w 0x67c03740a7814e 0x8c39e406f84c2 0xbb46ca880c8273 0x69c425813905a2) (w 0xd4130819f00de 0x1be0bb817d02f6 0x4e619f80b10731 0x10d20e8c4fb1959)))) (q (q (q (w 0xcfc19e85b301fa 0x74e2b185690aaa 0x14842ed812311ed 0xbb40e984d703c7) (w 0x212c09c81d1101a 0x15a42b18555034e 0x5ec05380350046 0x1bc43b817702fa)) (q (w 0x288c1a681c48273 0x2a3c6ce81811706 0x35f439e83e504f6 0x1bc43b80230bbe) (w 0x29c345888f0292 0x4e40bb817d02f6 0x145a037c0230a42 0x4e444781490046))) (q (q (w 0x71607c8da4814f 0x14841078cfd0986 0x1bc31e8219014e 0x5dc09c888f0292) (w 0x1be011817b02fa 0x203409e80531531 0xcf426b812d09a2 0x52423284c301f2)) (q (w 0x18f444783050432 0x1bc2b485630aaa 0x69c42588f70b7a 0xd40be817b02ee) (w 0x13ec57f880c80a7 0x23dc029843509ae 0xcfc19e85e10bb6 0x212c011841113d2))))))) (q (q (q (q (q (q (w 0x5f40bd8177034e 0x185c0dc4053806a 0x8641ec406f8046 0x23fc03788770c7a) (w 0x14c43b819f036a 0xd40d3884b0046 0x5dc0be817b0d16 0x1be2ef88f280a7)) (q (w 0x316c037405380a6 0x8c1f28933033e 0x158c2b485350aa2 0xd40d3817b02fa) (w 0x14c63e88ff02ee 0x8c290805301c2 0x14e0118520806b 0x29d2037c5030605))) (q (q (w 0x29e0be863d0472 0x4b61438479032d 0x5f44f8806f13a9 0x390c67e406f82f6) (w 0x5dc0a78157101a 0xd4472817b02fa 0x5dc067869c8273 0x231c01a817b02fa)) (q (w 0x35f41f9813b0ae2 0x17842ef88f7116a 0x135c46b80530bb6 0x5dc0be89d500de) (w 0xd4472802302f6 0x1d45a08d9a80a7 0x228c41a85590b7a 0x83401a88e50046)))) (q (q (q (w 0x1bc2ed88f680df 0x23943428c2b0a42 0x14c425888f006a 0x8c0be817b02ee) (w 0x13740e2820280df 0x8c03f8b4311ae 0x2034029884b05b2 0x1bc0ab8cfd029e)) (q (w 0x223c1f086db0ece 0x5dc01a88e51afa 0x8c290817d02f6 0x4f601185210bbe) (w 0x35f403780891685 0x29c2ea85210bbe 0x1b6c3b388d7101a 0x48c1ed84dd09da))) (q (q (w 0xd447280230ac6 0x5dc029884b05b2 0x4f4447817b02fa 0x444029c0230356) (w 0x117a037c0230a42 0x92c34685f70a4e 0x20d42ac873d0a2e 0x1bc34580231146)) (q (w 0x5dc42584e909ca 0xd4472817d02f6 0x1c8409c84d713aa 0x235c01185db11ee) (w 0x135c4ea884b09ba 0x23940be817b02ee 0x29e0118521006a 0x235c05382d11749))))) (q (q (q (q (w 0x135c4ea884b09ba 0x5ec029803511ca 0x3462053c17702fa 0x5f4049c46f0126) (w 0x1bc01a817b02ee 0xd447280230382 0x31c3f54139814e 0x946d489c902aa)) (q (w 0x53c0ab880d19fa 0xcfc19e83390272 0x23940bd817d02ee 0x24c5e34139806a) (w 0xd44728023116a 0x5dc0be817b00de 0xbb40f1406f814e 0x203428a89d51096))) (q (q (w 0x5f40bb833f067a 0x29c01a802302f6 0xfec09d40938272 0x24c6d087c902ae) (w 0x239402980a700de 0x1d7c011c023006a 0x14e38c8422806b 0xe9a037ce41122d)) (q (w 0x11a421883370896 0xdf400240938162 0x4e60118454814f 0x26e209ec0230681) (w 0x8c54b41498046 0x5ee0118a9a82ef 0x2a0bec0231665 0x8c248400b8046)))) (q (q (q (w 0x69e01182ea833f 0x1e20d5c023086d 0x8c25c40798046 0x6e60118ca2836b) (w 0x16820e2c0231361 0x8c4dd41d18046 0x78e0118c8283a7 0x2a920f3c023136d)) (q (w 0x8c00842038046 0x84e01186d68023 0x1b2a10bc0231b71 0x8c0de423b8046) (w 0x45e0118116837b 0x58a12bc0230dd1 0x8c31c41638046 0x7ee01181fa84b3))) (q (q (w 0x18fa12ec0230b2d 0x8c49842678046 0x9c6011869e84df 0x2a8a033c02300cd) (w 0x8c07442758046 0x9fe0118ae281d3 0xb92117c023045d 0x8c07842818046)) (q (w 0x3e011800e81e3 0x1a2055c0230155 0x8c04a40698046 0x3ce01180f2812b) (w 0x3662011c02319d1 0x48c39e8517088a 0x102c14542918e42 0xf645b7821905ea)))))) (q (q (q (q (q (w 0x135c131428b8846 0x9c31a429388de 0x177c428429b8532 0xa8e2f088508543) (w 0xd742f285db0eb1 0x2a3c4cf8a6d0ae6 0xca419383e5084a 0x226c153c851065a)) (q (w 0x220c452830d0546 0x226c15388a4856f 0x9844cb42a78546 0x21442ef82b7054e) (w 0xa9c2da886a854f 0x69e27e81a6856f 0xb7615380e110d5 0xc9c16e80531139))) (q (q (w 0xb76441830d0656 0x17943ac42b7856e 0x1de44cf8a6d06ba 0xca419387490bfa) (w 0xb8e15b832b065a 0x16ac30181a303d1 0x293c2bc89210eb2 0x1c6c38b895514da)) (q (w 0x22841968329064e 0x229c15b832b0006 0x22942ed82e30a76 0x21ac42882a101c2) (w 0x226c16e82af054e 0x6340f340038546 0x63400541a38536 0x7a61088c9e831b)))) (q (q (q (w 0x84606f80d91359 0xa8625785990b21 0x1e6a151c1470f29 0x2d430642a79c4e) (w 0x50468041ff83fe 0x60406b80dd1046 0x6b40ff85490af2 0x25ac04685db1126)) (q (w 0x3840d7834d0ad6 0x107c187830d10d2 0x222c35087a08283 0x8a40f842b7861a) (w 0x176c0a0876503ee 0x1c6c4aa82b700f2 0xd340d8896b054a 0xc3443480e1035e))) (q (q (w 0x9320a0c41f061e 0x6b43068889072e 0x135c05a84f91126 0x222c2a0808d0bb6) (w 0x107c0a0846f1c1a 0x21a407081af12d6 0x15ac0d8830f061a 0x5062ef896a816b)) (q (w 0x22240c084150f5d 0x343c0ff811f1b3a 0x35c07c8893035a 0xd3405a808d0bb6) (w 0x107c53b81411122 0x21a407081af12d6 0x276a05ac30f061a 0x22242e1834d072e))))) (q (q (q (q (w 0x47c44981ad1122 0x2342ed814101f2 0x3840d7896b083e 0x343c187830d10d2) (w 0x37b414c80d708de 0xc34434896b016a 0x37405b40b5861e 0xc3c1868869011a)) (q (w 0x216c027408d92d6 0x225c07081af019a 0xc344b5830f10d2 0x23419780b5009f) (w 0x6bc70687a0816b 0x2341974141861a 0xa742e885db0002 0x25ac1878869016a))) (q (q (w 0xa9c0d74001861a 0x21a406680e110b6 0x2361868897061e 0x13a000c001009d) (w 0x2d41878869053a 0xac0bd404f861a 0xae0708b170126 0xac44586a10281)) (q (w 0x9e405880e1047a 0x624448808d019a 0xc34434896b016a 0x177c000804f061e) (w 0x96c2c0400192d6 0x181c0c781cf0a9e 0x4743098233044e 0xae00080b11c26)))) (q (q (q (w 0xac1d08b7b0bdd 0x40588e13023a 0x24cc14b86928057 0x10c3ce87db10ca) (w 0x135c3fd8aff019a 0x17e41e7811710c2 0x73c12b867510ce 0x5cc01582311c26)) (q (w 0x13e42a800100ba 0x73c12b8c490ce9 0x1740b9804f1756 0x58a027c5df0002) (w 0x47412d8b3f039e 0x64c0c78a250b1e 0x8cc11380d70a7a 0x4015804f0ada))) (q (q (w 0x774624402b81c2 0x1d3c5b786fb10ae 0x1a0c43085490af2 0x1c0cc817304ee) (w 0x38442a834d0002 0x60420f802b10be 0x4143ed404f9756 0x13c31a8865019a)) (q (w 0x217c07088550002 0x16c4303404f8056 0x429e8a25023a 0x3444027c0d7009e) (w 0x13c0008cb1011b 0x47468740b584ee 0x402780d7016a 0xe2c08286d8816b)))))))) (q (q (q (q (q (q (w 0xac08e8923175e 0x431a80dd01ae 0x1ad4046402b816a 0x192015c04f0056) (w 0x176c32986fb141e 0xf5406e8bbd13f6 0x48408e8c87083e 0xa6c0c6404f8002)) (q (w 0xbc4240807b10ca 0x6c43ed8c870002 0x4740278baa80cb 0x206442c404f8002) (w 0x174032814700f6 0x289433a88570ff6 0x6c4643885f0fb6 0x464090811d01f2))) (q (q (w 0x17602780010216 0x408c811d18d5 0x13e027805d01ba 0x321c0278bbd0ca5) (w 0x2ebc0008121023a 0x2027c001023a 0x13c0a1405d832a 0x19402a8baa80cb)) (q (w 0x9cc167405580ba 0xac000804f00aa 0x418784888003 0x5846d188388003) (w 0x164c464402b82b6 0x1560008520809f 0xf7a02ec0010845 0x11ec09b40658002)))) (q (q (q (w 0x236000845e80f7 0x1b9a05ac00101f9 0x405e40fd8002 0x41600083da817b) (w 0x19ca08bc0010d6d 0x40e041378002 0x56e000869a8283 0xa8a0b1c0010759)) (q (w 0x41914173850a 0x63600083208313 0x9b20c7c00104d5 0x418f41938002) (w 0x6660008b2a832b 0xf620d8c0010729 0x41ee41c18002 0x77600083e4839f))) (q (q (w 0x10920f8c0010821 0x44d041f78002 0x89e001878c83ff 0xcca114c0030b95) (w 0xc34442318006 0x8f6001882a8467 0x28aa126c0030de5 0x43b542578002)) (q (w 0x9ae000846084b7 0x118a136c0010611 0x409d42798002 0xa6e00084ba8277) (w 0x1302151c0031b1d 0xc6cd42a58002 0xade0008512854f 0x146a16ec0010a2d))))) (q (q (q (q (w 0x1472171c0030002 0xc4a942e58002 0xbae000852285d3 0x2f9a176c0010a71) (w 0x42a942f18002 0x65e000819685ff 0x1592181c0030a3d 0x40ef43058002)) (q (w 0xb8600182e083bf 0x15fa184c0010e01 0xc246430d8002 0xc460008720861f) (w 0x1d4a189c00307d9 0x42b8431f8002 0xc8e00086b88643 0x7ca192c001108d))) (q (q (w 0x407f41f38002 0xc9e000889e81ff 0x1c2a194c0010e79 0xc346432b8002) (w 0xcbe0008938865b 0x1a1203bc00100ed 0xc0ec43338002 0xce6000864083b3)) (q (w 0x93e0018001049d 0x45219ec0011035 0x402b41158002 0xcfe000861c80af) (w 0x71a1a0c00106a1 0x1d20e3c0030002 0xc67d40758002 0x94e00182528687)))) (q (q (q (w 0xe00180010639 0x18ea054c0010151 0x4185431d8002 0x66e000819a8617) (w 0x642096c0010259 0x412a41918002 0x73600081cc84ab 0x1aba029c00100a5)) (q (w 0x4154434f8002 0xd4600086a48553 0x48a177c00105dd 0x40f641238002) (w 0xdbe000867c83db 0x3ba1afc00106bd 0x408d40ef8002 0x18600080608237))) (q (q (w 0xa2a148c0010521 0x40fa428b8002 0x44608880548003 0x1520facc5100a9) (w 0x43c02a4377896e 0x562958014821f 0x2ae2053c0a718c5 0x1b9416e8195041e)) (q (w 0x2dac3dd437b80ca 0xdf643d88691102 0x1521bfc1231101 0xb4419441d783ae) (w 0xe1e69b8054870b 0x1521c5c1d500a9 0xb4c2db4087810e 0x77c16e87670352)))))) (q (q (q (q (q (w 0x63a0d4c1050682 0xd06143864f0bf6 0x246a1cacb6f00b9 0x1d821ccc11d0212) (w 0x146402e85950e52 0x168a1cec8991102 0x6060c0827704da 0x33fc0c08a4705b9)) (q (w 0x3843fa88d1028e 0x242c17e839d019a 0x155c2ef88bf1222 0x3e400685e10bb6) (w 0x47c470839900b2 0x20c0848817023a 0x44c30a8090801b 0x12415d40919286))) (q (q (w 0xdd431041098572 0x6243b682490303 0x92636d8731031a 0x93213bc56f0bfd) (w 0x135c18242b98bee 0xe7627980548733 0x1521cfc07f00a9 0x36435143a19912)) (q (w 0xe9668480548747 0xeb63e98145102d 0x51640a81450fa1 0x15208ac115102d) (w 0x155c02a4207840e 0xa8e151816a8767 0x1502007c00f00a9 0x512034c4fb00d2)))) (q (q (q (w 0x6e409583ad054a 0x135c27a81c501e2 0x3c602d85410a8a 0x123c011823b0059) (w 0x384034824301e2 0x384034891b019e 0xf2011c243019e 0x434034c6f9028e)) (q (w 0x36406f8023023e 0x1be40ed801c8047 0x47c0868417016e 0xd5406c80df01f2) (w 0x37c03440f18046 0x3844016406981b2 0x9c2034c069019e 0x33c27d8af30156))) (q (q (w 0x8c21080f100d2 0x20cc0aa803c8047 0xe9401180d901be 0x3c6067810280d3) (w 0x1462011c02300d2 0xe8c07840699236 0x22604480548257 0x8c067801516ed)) (q (w 0x5607883a50256 0x26404d81b3007d 0xfe08380be8047 0xe9406f80d902e9) (w 0xf200ac0f1002a 0x36406f801302a2 0x33c016403d874a 0x3d42a1403d807a))))) (q (q (q (q (w 0x1be43c782110362 0x38412086bb028e 0x11bc02d80df01b2 0x26e0678545092e) (w 0x12540bb83c70045 0x2041b3854501be 0x3752040c0cf0136 0x5bc0b68147042e)) (q (w 0x16c06c80df02e2 0x33c040840502ee 0x150202dc03d002a 0x5dc20385df037a) (w 0x5401e8055080a 0x5dc03180228103 0x37c2808545092a 0x100c040406380e6))) (q (q (w 0x5401e805b00c6 0xf60518916802b 0x16e28c8317069d 0x1932031c72303e1) (w 0x12c402a4081867a 0x5608880148137 0xc1c36686970325 0x1fc0978065050a)) (q (w 0x207c0b28055019e 0x37c06c83a31b52 0x17341f8407f81c2 0x2fe01287388147) (w 0x204406580c703f1 0x14ac0b480c1029e 0x37e063872e8183 0x9b2078c6b500a9)))) (q (q (w 0xc7a00bc0170032 0x15200cc0490096 0xd3402740498396 0x3d613d83088097) (w 0x237a083c2d9026d 0xe640a0412b97da 0x51616a899a825f 0xbd20a3c5031011)) (w 0x24cc34a89d70682 0x5a6142828a82cb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,792356586808438597562869219360),(1,4237642536536581450518811686128313862854180898),(2,995415378846400626),(5,98967590600839),(6,1135003323767808124),(7,98967925956747),(8,8043744285425212391538),(9,657604719695413264),(10,1761313),(11,517972787932028935),(12,58830448975883),(13,59485062437019639940397353020015870024),(14,12214255649),(15,14362787926),(16,109962371203209),(17,62871522002217068389302406),(18,14698127495),(20,986406528108871734),(21,1612415116274950179),(22,85772108693537),(23,837755302798901281),(24,856730678146176996341057290266),(25,119309226369078),(26,139103321661585),(27,123155503128600),(28,123707273224246),(29,1035951070067343393),(30,9298276034512545579063),(31,990878239953150092),(33,136901748514995),(35,940939013525403965817992208413),(36,12550774955),(37,569520125813064405312535650375),(39,8486511197880870289497),(41,5839142982),(42,174),(43,53332421509149),(45,517946396431884314),(46,428),(47,1032474637155697984122497769489),(48,517967839459205205),(49,347),(50,432),(51,9335106467317513691281),(52,76169189527141825707958298),(53,1139532211961094177),(55,9298276029016866521177),(56,12322888955985366491143),(58,1012672735015357640706493792288),(59,70730425516595134570651674),(60,139104932864208),(61,12986944724889504055321),(62,1121523865060548665),(63,123159732002961),(64,940948080690412007721529737272),(66,123159127916625),(67,1171591),(68,123155101376545),(69,1116995523670302840),(70,53332220182560),(71,2535598340524258100388636762972194),(72,7627032830268672713271571842261071),(73,1121522765683933395),(74,15101288605),(77,842273196212314227),(79,9335065914029274144883),(80,921139219441970303187357958226),(81,9335174026811630264434),(82,76170960720874311200276522),(83,8154442781860782784658),(84,481935193277063238),(85,66498742439654141279289496),(89,124255217016946),(90,235),(91,986390583378493498),(92,940931153109909574209830871072),(93,14362001441),(94,231),(95,8634062601135926157418),(96,128649974784033),(98,8338914727845095194738),(100,1117019163707097185),(105,15436898479),(109,1121522765885251784),(111,1053926434706341994),(113,9298276019114752237646),(116,9335174024612942643314),(117,139103322054813),(118,1441220604195176480),(119,1008919578443186230),(120,1261707),(121,123709555335325),(122,96722330548286601841868832),(123,6369290704535133238451958136061979),(125,109412398879115155631464527),(126,129205167079578),(127,9150512885652569948192),(129,123155772538913),(130,413),(131,562982392705581081),(132,1414163272303001611),(135,1139513520599122034),(136,1761467),(137,12618036865563303231567),(138,1135043456009134108),(139,563003285104230429),(141,37783175023969513712836634),(145,68726658138172),(149,103372308143962051557654615),(150,544988887064698912),(151,9334597490184164933664),(152,1139547055636545569),(153,66524144861216),(154,981870490875019297),(155,32989040082969),(156,123709487816849),(157,53332488618016),(158,14228750536),(159,842273197621600371),(160,53332488683552),(162,1441184319573172256),(163,9335061429124296605724),(164,139103322218696),(166,1008908581581832225),(169,1139531116342124698),(173,517964540790104090),(177,1261713),(178,15532703508846179180599),(179,98416089710726),(180,76473745082632744527650841),(181,14905419600110310195234),(185,1441184320042803225),(188,8265105228602035347534),(189,136904298930380),(190,123709622419609),(191,1666466566462398514),(192,297137347494792792734781767714),(195,1324087979945549830),(196,175925618933792),(197,792729753094529159),(198,175925887369248),(199,170428060852274),(200,1441218405239021600),(202,175925887434784),(203,544988887131815968),(204,1441220603993653277),(205,614085967374930066595136536608),(207,136903762043084),(208,1612345298024603689),(209,9187320822454533054599),(210,6368961373795883989433495803322417),(211,76473745623136726280667336),(212,297136439988694782425258278944),(213,9335174018015335997554),(214,15705358563),(215,14362820694),(218,1121520016837714127),(219,4746623645332425819207001845456928),(220,123709286916241),(221,128103306305670),(224,3758546994),(227,1193230081073897613502191620003070664092303370),(228,1342130966025822218),(230,563013182521401386),(231,563016481660305512),(232,9335169517714377220211),(233,123709823328401),(235,15772115115),(236,2535598338408342583508072608956450),(238,420),(239,3758489632),(241,136904298856605),(242,30225396254380090508771338),(243,98967590625448),(244,6457139642003507781767),(246,69521277926230652866912298),(248,416),(249,9150593980134220038176),(250,102815814008966),(251,424),(253,1139534415481372825),(254,8265118744350733107257),(255,481935743771099215),(256,1932094823784333338),(257,123709890977992),(259,96768433111182),(265,139103322177681),(266,108203325485547936780312655),(267,123709554925713),(271,1139534962821079154),(272,103372308143979643743690822),(274,103371644007129452095668311),(275,14942407690241203429452),(276,61147003124510512802469198710606266440),(277,7896134288640320413777),(278,9187496482082192269426),(279,123709756219537),(280,1805998431794724936),(281,1824012830304206920),(282,1017931725567844466),(283,102816350888050),(284,950361788171845811),(285,123709823811729),(286,1747451636638908488),(287,123155504037921),(290,1630361895557537869),(291,124258908258418),(292,68457675932073845092351129108810580000),(294,1837523629186318408),(295,123314123386406114666217497),(297,52174227224088951577941800193437548550),(298,544992186270933048),(299,4243215057748501389391),(300,9335156006915562758259),(301,1441220608355901472),(302,9335174016363585175666),(303,68723436552224),(305,1139547609688113266),(307,76473745587108476802629746),(308,11437499272096421175334),(309,68726658236496),(311,136904298438801),(314,136904298954897),(315,111829918476949987696984103),(316,63779392733266),(319,139104932864145),(320,1121520016971473041),(324,128652524994609),(328,309521281802273096545536852000),(329,1139547602573566041),(333,66528238952536),(336,5132066194593862289307869608345714),(337,2535548817784198423388617124937762),(339,15053106169082507141192),(340,63228026224727),(341,3449203),(342,1116993322700849286),(344,103372345069028727178813531),(345,1441220608355950633),(346,842266599142613106),(347,68726658039856),(348,30226244885683270161145890),(349,1414163272303001626),(350,940939013525403961419945697309),(351,74961887160650264221007992),(352,188022327492678),(353,12322888965331752706062),(365,1135035763991093344),(366,4026925088),(367,120960977551443),(368,37783396425433544525307938),(369,307045703955139225257006268448),(370,66527366414392),(372,284382826427598206187929266003379983757773406944378909),(373,68727262240860),(374,7600761203479599087704),(375,563003285842821152),(376,468418345470132256),(377,2515266397298923014271456770277404),(378,188022394642514),(380,1558295504352788506),(382,9298212975317508284491),(383,53332220174368),(384,1504246261309063182),(385,3689785713937504026653),(386,9335043359741414146080),(387,53330005327897),(388,96722330548270654896406560),(389,544983938725650465),(390,56630755123279),(391,297135835857889432578000748568),(392,68727262240828),(393,1837523629186359375),(396,1540297598853234713),(398,544988887064903712),(400,3948067152569081397327),(401,8080367511959618904096),(402,463918595676708878),(403,4026794001),(404,4026990624),(405,544984488548237329),(406,30226724537062931430776866),(407,96723216208173269390852128),(408,931043344219167655751412285492),(409,563003285909757984),(412,70730646931578211273465906),(415,563008783803605040),(417,309515236545922659105659748386),(420,14020088512500852293692),(423,63225878478903),(424,8265069188805604884512),(425,120408671199374),(426,120410953375858),(427,1121523865665069209),(428,123709555286161),(429,136904298914000),(430,1504246261309063238),(431,4026990640),(432,1135020366264647741),(433,1121520016770629777),(434,8486475169637500305608),(437,134155586650226),(439,70730646787462470421659686),(441,134154512908402),(443,846779544618713202),(444,842271545871089778),(445,1116992772810178592),(446,623992508823287644078219903008),(447,9297978727111842037814),(448,139104933027954),(450,12684034080),(451,1917155),(453,12550758539),(454,70726772624412777812230184),(458,343),(462,16376021106),(463,1187983),(464,9799065616),(466,1286283),(467,1121530463070650568),(468,13577731479838690967606),(469,123709756645515),(471,1139527816330846322),(472,579422134970316159343226077299),(473,227),(474,120410684416114),(475,55497419007054343473973257905663180870),(476,136905641074802),(478,1630361895557636173),(479,113648177664786774172270688),(481,4612167953620597448730),(487,1053963273782313099),(489,981868287690743863),(496,3383355),(497,7600761199080277237792),(499,1035928528602734689),(501,12986944727088460570656),(512,1657393389530521617),(518,32989308600346),(524,2332724718724998253256490438705158),(526,1139539363686424690),(531,1504253408134668358),(533,37782879903081534077534237),(534,626472923849592661209804882034),(535,124259109585010),(540,8117553798412569755763),(548,7018293144695921571928420030791706),(550,1135044009322422387),(557,1139544861848600785),(562,68726725247035),(589,1121520564580032626),(594,139103322202320),(598,1139547610359202005),(601,32438814507037),(607,8486475169637500330190),(609,32989308665882),(611,1139547610090455154),(612,981863889644036125),(617,986403780672307293),(618,563008783870550058),(647,76473745587108477003858034),(648,70730646877534465519370282),(652,517946946456313882),(658,9298276030114096889970),(660,103371644061172647422779471),(677,138548129792049),(678,108211921663782136115421222),(698,8634112156672665083962),(713,8486511163792654278743),(714,8338874179505261527154),(721,8338910223695174844530),(724,990912327095312498),(726,9298212941231439978587),(727,827014676889565655717609332750),(729,207),(743,8634112154473641828406),(744,6863017558368448749683),(745,1121530462734590009),(746,1017933924591100018),(753,7261716727097430492021553269260367),(760,76171514150219770190430323),(763,1842027226665984034),(768,202317387915281),(772,5132029053672416166341365542256755),(773,76473745587107379573063794),(774,1139547610090717298),(775,1103481976277581939),(776,846820508149536170097108516951),(786,13724918087124272185396),(787,61479310120983581664529028657738817570),(788,921139219441970303187357696050),(789,7505070978810781986970028349177906),(790,6899902032168378056819),(792,13872496542763082063959),(793,12987052816778924843040),(794,1121499123901980838),(795,1139547610627408053),(802,1666451723256750181),(804,950359589014364275),(809,8338910223695779127410),(819,9298276029012705771609),(821,60152678555913023355153157013407359072),(822,9150593986729276547159),(827,202317119479825),(835,1139547610358931637),(839,14315123789751604543522),(840,15089887040847405711394),(842,3449143),(844,3547451),(848,1008908581313396769),(852,3318049),(853,6936818045462168944774),(854,14794739135668052885538),(856,12765664862997775466522),(861,136351656902713),(862,3186987),(866,3959660561),(870,3547447),(872,3416379),(873,139103322177693),(876,1035908187906162790),(878,1121514518204801081),(879,75264635318065312367788238),(880,896344759403363218228358414410),(881,9298001285247925452954),(882,3547457),(885,1116992769656299574),(891,12765664863547799822362),(892,702641815480746012),(893,12618090917005437362255),(897,1116972981198831736),(902,3514703),(903,3187027),(911,111829881547431942942285874),(916,3514715),(919,1053922586415644778),(921,7505070978808051422927532427984912),(927,102814740168732),(928,136355885326525),(934,68723436421137),(938,1116994974383554617),(939,3416427),(950,1585320401054588960),(952,842269347854557274),(954,1117021357562339383),(955,8634112177563386011744),(965,54408008319310178454085665),(967,139103322112157),(970,1441184320109936669),(978,1441184319908610073),(979,102816485294234),(982,32040223802813787805122570),(1004,684627416971264024),(1043,927821796849270862),(1047,981864992377716826),(1049,1008886590141939808),(1053,827013467521006130438660022286),(1065,871585958027008451779867836448),(1069,1116994972370288697),(1091,9150593984536695742522),(1110,9298140911124588765262),(1165,138550948626493),(1171,981904030141407378),(1173,1117019166458323040),(1174,931005871429888218025383362614),(1177,3449209),(1179,1657393389329047629),(1184,102266863558742),(1194,3481959),(1198,12550643854),(1203,1116978477548412987),(1207,75264635291046463315312792),(1211,1441220604195176496),(1219,123709018415257),(1221,1544801199621603384),(1224,13892968602),(1225,963850593868234838),(1229,1441184870067208224),(1230,3514721),(1231,3481935),(1233,9187577554574884929689),(1238,1134987379708313724),(1239,837755852756664378),(1253,15101263965),(1259,3449175),(1260,12550791307),(1266,9150593984536427307062),(1268,3416445),(1270,1117015865104793657),(1277,102814740168794),(1280,1135030266030686301),(1286,1630371791766306890),(1291,8486484121853924925523),(1294,1035930179346415677),(1303,3481969),(1304,842258351462817825),(1305,1135030815786868892),(1308,8634062630277010899082),(1321,1008926723457204320),(1334,3481963),(1336,1121520016770400409),(1341,1121530461929537689),(1342,103366643761299),(1350,1657393389530382384),(1351,3449191),(1353,15100256337),(1366,136903694032953),(1377,12617998490),(1378,8634062628074497925258),(1380,16980074653),(1385,10335953035),(1388,9298140877039728304144),(1390,1117016417008984216),(1394,12765628834750780792858),(1401,15101296841),(1409,128657558978707),(1427,109412029908202684592807978),(1437,963870386151424146),(1439,842273747042099354),(1440,1657384043413250121),(1441,14698127502),(1443,1657384043480358991),(1446,12987052816778052313120),(1451,12013617286),(1463,3514711),(1464,12322888965331752706122),(1484,12322906976431257542726),(1495,12282052694),(1497,1008892086827352125),(1499,15089999657227509891106),(1510,1666466560019808338),(1516,1139544861848600780),(1527,117659959230603),(1533,1711436585663029340),(1535,916177787583101432530488442964),(1537,118761684885575),(1540,12483747926),(1553,1585320401323024416),(1560,1139547609687875765),(1568,30225285546889652440727562),(1572,120409074057386),(1575,130306826453197),(1579,13577366647034503503951),(1581,1693419988130259000),(1585,995415378779332754),(1586,1139544861848338604),(1592,1008891537675518010),(1596,9150593952648576835612),(1599,12617998483),(1602,1013422628717961364),(1607,1135026963334570077),(1609,15100256345),(1616,788223404620783751),(1618,1657391190574424112),(1619,1139547610761617589),(1621,12282323082),(1628,74959009283906837427200087),(1629,828762946549137542),(1630,1117015863091470423),(1631,1117015867252736089),(1632,117112015798416),(1635,7896134288640320413774),(1637,8597218685024632193230),(1638,8634085150470546735193),(1649,927841585306673206),(1659,120410617364573),(1663,9298194954321929101383),(1666,1135043460975263849),(1670,101167351873674),(1675,1117021365884239977),(1677,14698274955),(1686,465521978879489530049099808910),(1699,7600743172038122463310),(1706,1396179110363332663),(1713,810742502202212376),(1715,927840490828922958),(1721,67707889381477186628796509),(1723,47153494062834282639663137),(1724,702645114417979425),(1729,136904298659993),(1731,96723363782084074471358512),(1748,10537279627),(1753,123709555335313),(1758,1053955570891857998),(1761,1117005969499996217),(1773,10884029392041627942946),(1774,139102986346675),(1776,539769061058762446553242501160),(1779,113648177664765879021682744),(1781,9150422813660022513722),(1783,114857251076358489888112700),(1785,9298086840441269624910),(1786,9298122867041077305433),(1789,1135035762783133774),(1798,7896044216647773003834),(1799,12349530250),(1800,14698029195),(1803,53198934853679317580349574),(1808,9150598488137800417432),(1809,74961702814823761507975312),(1811,9150548933144977547322),(1813,8486466127797655748697),(1820,8486484144393913065499),(1821,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7744eb82a90c21 0x5be18a81a482db 0x4ae4eb81650255 0x1c0c0ea8125057d) (w 0x59617f88b6824b 0x22f4487839716e1 0x2320b8c4790cda 0x5bc076417587f2)) (q (w 0x1b4408286db04be 0x1aa40ac416f83e2 0x5de4f280ee82b3 0xa420c9c41900a5) (w 0x23bc47481a585b2 0xc820d8c83111c6 0x237c484890f07e6 0x7fc45e41b3917a))) (q (q (w 0x1ff4215887a837b 0x21ea0e2c86d10d2 0x21d440e8869034a 0x75604781d88397) (w 0x76e61186331179 0x225c3aa81971115 0xfcc12485f2832f 0x8466018b9883f3)) (q (w 0x1b6c0a2876703f1 0xca40e986ba828b 0x74e3fe82d706f6 0x157c5a341f98072) (w 0x116c25242418aba 0xf2121c4f904b2 0x1dc4694249850e 0x7b60f6851080ef)))) (q (q (q (w 0x308c5a684830451 0x8a612083f305fe 0x21e41118287031d 0x169a12cc1dd0d2a) (w 0x199a0e1c1c30b8a 0x1fd2037c06f01aa 0x1bc328829701a2 0x1be682891707ce)) (q (w 0x34611182870381 0x1e1c48b806f1102 0xdb4126406f820a 0x5ac113894081ab) (w 0x216c14a85c70b92 0x19340e7825b0eaa 0x4142c386db0f0e 0x223441088910536))) (q (q (w 0x2bcc71042278c2e 0x143401a81390372 0x9b62d9888484b7 0xbc20a3c4f9028d) (w 0x1e0c1984271841e 0x11bc182428b8d22 0x91c1e78166852b 0x15842af866e82cf)) (q (w 0x242437d88de8537 0x2ec23e830a854b 0x188c04042bf802a 0xd444c4081851e) (w 0x17ca147c7bd0fbe 0x11bc1f482e50636 0x161c28686d30a86 0x6261068188860b))))) (q (q (q (q (w 0x622185c3f31109 0x161403e41898506 0xb64135831101da 0x28c0cf826280fb) (w 0x67e14e85d08147 0x1b7a069c0d30c19 0x6ae1aa83810356 0x244218acaad0ae5)) (q (w 0x2f320b7c8f502de 0xd941d383178816 0x2f646278678863f 0x17fc30186150816) (w 0x20f426a88488663 0x220219ec15d02c2 0xd6410143418786 0xee453d43558a82))) (q (q (w 0xd966a388bc86b3 0xd5413a84a70405 0x150c57984088407 0x30606088e884eb) (w 0x5d21aac40b09a5 0x262c18c4175890e 0x222437d888486cf 0x3fa1b6c3951122)) (q (w 0x9041db40ff819e 0x11c41f98c23069a 0x5d400d439588ee 0x15242c384db09b2) (w 0x22dc45988af117a 0x15200dc1dd151e 0x9ac05041759a36 0x1b7c32c840b0b0a)))) (q (q (q (w 0x8445ff43998c86 0x1dfc1cc861504f2 0xda411e82310e1e 0x11bc22083bd063e) (w 0x15d41a8830b1846 0x1744ce870d111a 0x7c43ab81dd0556 0x5c0c9421188ae)) (q (w 0x308c23b84270736 0xd441a68b710586 0x2674386888d1122 0x774547802b00ba) (w 0x26746478c22802f 0xa4c09d419380ba 0x1bac077423d85fe 0x1832149c87304f3))) (q (q (w 0x1f0a11cc4c70472 0xaf63e987b3057a 0x185c13482770c99 0xfd419042778446) (w 0xcc611183308587 0x22143de83f504d5 0x20c02a43519132 0x81610280548107)) (q (w 0x1521cccca100a9 0x1aac02a439b9a5a 0xe9e3b880548747 0x1521d6c99100a9) (w 0x27c02a418b8316 0x22e0458054813f 0x1521dbc9d900a9 0x7a402a413f827e)))))) (q (q (q (q (q (w 0x36006805483d3 0x152092c12500a9 0x34c02a419f833e 0x2ee00a80ba80ab) (w 0x34e06380cb0db1 0x32c6bb43bb9c22 0x5459d43c19af2 0xbb665f82ec878b)) (q (w 0x95644582551121 0x7c1e3c0cf1bd5 0x2244445825505ca 0x9561308755112e) (w 0x83410582d30515 0x41409983290f0e 0x9c43e2428b850e 0x32fc1b34271810a))) (q (q (w 0xb721b3c8c30fce 0xfd417843c985a2 0x1b4c286829485e3 0x161c10782f0852b) (w 0xbc644888850f7a 0x22121e5c46f0425 0x2ec00a8e27061a 0x226430b8de6879f)) (q (w 0xebc0dc87d087a3 0x2054168820f0f1e 0x1b6c3ca832903be 0x5fc66543af820a) (w 0x120bfc6610cba 0x17fa051c0a30356 0x5fa0d5c5610ab6 0x26bc0b143d5892e)))) (q (q (q (w 0x5340ab80cb0f7a 0x17c20a6c88b0d42 0x125c1ad8541089a 0x3cc0da81e282af) (w 0x52c6d987bc81e7 0x6d601787ff0956 0x9a416a81830d21 0x93c14281370f4a)) (q (w 0x19436681050db6 0x88c0ee82ab0356 0x97c18387f48307 0x9a648d8136849f) (w 0x58a1adc20f03bd 0x2b409343d781f2 0x54016816317de 0x32c06389ac87b3))) (q (q (w 0x52c3e943db874a 0x132440343dd902e 0x6d607981b487bf 0xa8a0d3c337034d) (w 0x84400f42a39682 0x224c1308885002e 0x9542d9888b016a 0x22e41148904802f)) (q (w 0x1d9c39888e9121e 0x76c00f4211820a 0xaac198422981fe 0x964484425583ba) (w 0x140c114800084b3 0x9642a4825509ae 0x1cc436d82610422 0x5c2d98665020a))))) (q (q (q (q (w 0x2fc4084001816a 0x9ec0ef87950512 0xe5400f80d902fe 0x22e4482876d08de) (w 0x1d9c39886db11d2 0xaac02e870d020a 0x355205fc4b503ba 0x8cc3c086290496)) (q (w 0x4ec0a0824506e2 0x17fc12a843f09ae 0x1d5c03286cd0c06 0xaac11181ab03e2) (w 0x366321866503ba 0x83c3f683bb0f95 0xd3c45b8145050a 0x41406c81610a92))) (q (q (w 0x9f431340d98c86 0x140c0a383090966 0x364418877704aa 0x9840008643017e) (w 0x88c0d581050db6 0x199405a81dd0556 0x2a2000c0170b66 0xa1446f830f068e)) (q (w 0x1db41f9834f0c8e 0x6ac08287310036 0xaac2ff8603087e 0x1d5c1de822303ba) (w 0x98412c854903e2 0x6c09681b28037 0x98408287310452 0x6c4f6834e8037)))) (q (q (q (w 0x37a00dc2610422 0x1fbc40883a50196 0x241446d81830606 0x6ac474883d1172) (w 0x2fe0ee82ab0446 0x200c046807f0109 0x22bc36f830308de 0xaac0d5862b104a)) (q (w 0x8cc3c040d983ba 0x9f400f862908ee 0x11bc1de834f0dbe 0x185406c876d1846) (w 0x180c2ff840b087e 0x41439882610a92 0x88c0d581f10eae 0x36632181dd0556))) (q (q (w 0xfac05484d901a9 0x9f41f98c230bee 0x59445b814511b2 0x1cc406c8839069e) (w 0xaac11181ab020a 0x35605f864303ba 0x18541a781fd0dbd 0x180c2ff801f0816)) (q (w 0x239c46987770e3e 0x400d80bf01aa 0xaac13086650b66 0x5c11180b503ba) (w 0x3e408680688003 0x180c1c783548037 0x96413b803c80d3 0x1e1c130824900de))))))) (q (q (q (q (q (q (w 0xaac03286cd020a 0x308a037c0b503ba 0x102c082873119ee 0x77415585490c06) (w 0x187c15140bf8446 0x22fc0e185bd0666 0x1d9c2a485ff017e 0x88c0d581f10eae)) (q (w 0x1b6c0c481dd0556 0x82c0c040bf820a 0x242c0a2827d18ae 0x2fc1a78165116e) (w 0x5bc0828767067a 0x6c2d9806f0c86 0x1be00b80b50002 0x1ddc370806908c9))) (q (q (w 0x6c03782db11de 0x7c43ab81dd0556 0x400b8223016a 0x60c1ed87f480d3) (w 0x242c45f88e10326 0x2b641eb851880df 0x1bc20082d90666 0x5bc0828767067a)) (q (w 0x2d400080690b66 0x16cc0b7866b002e 0x1d5c00b800100d2 0x16a000c0b503e2) (w 0x2c0c1d8801781f2 0x50a02dc01502ea 0x2142d74017802e 0x18ac00b806d073e)))) (q (q (q (w 0x774155805d0e1a 0x16cc02d8223002a 0x605a8001029a 0x16e00080b50485) (w 0x3102034c2e703c9 0xca416e827d0416 0x734506804d00d2 0x224c0c4805b1132)) (q (w 0x1b6c44688910aea 0x2d40f88757020a 0x1fbc0b98810809b 0x242c3a687ca80d3) (w 0x2fe124834e80df 0x5d451c40d5816a 0x1bc2a486030816 0x16cc00d816302de))) (q (q (w 0x16c0ee82ab0446 0x1a02026c04d016a 0xc0426b85e90792 0x71c00c804515ca) (w 0x17fc21f841b0c2a 0x174394870d0c06 0x16ec59381dd0556 0xe5c2d285bf0b82)) (q (w 0xc4a02dc1f10eae 0x2b9417c8301087a 0x31043488019008a 0x16942e0805b043a) (w 0x16cc4428b27072e 0x1d5c02e87290e1a 0x2244446882103e2 0x13444488930aea))))) (q (q (q (q (w 0x2d408286db0312 0x226407d826c8033 0x224444988890032 0x13405a81f10eae) (w 0x11624b86de8033 0x6dc14482d100cd 0x9843ba832f0652 0x16e05a81050db6)) (q (w 0x5fc369827b036d 0x7a033c0b5092e 0x236c02d80670df6 0x2dbc13088b9120a) (w 0x774155822300ba 0x344314405b816a 0x6240d586ad0efe 0xaac2a481050db6))) (q (q (w 0xb54169822303ba 0x20b4593882480cf 0x3dc28c40d182ba 0x1a6408286db0322) (w 0x19c11180b500ca 0x1d5c130825901a2 0x16144d1406783e2 0xd3c2b9827b07a6)) (q (w 0x7c315871f069a 0x17fc2058615008a 0x2a3c13085490c06 0x11611181dd0556) (w 0x150450b84d703fd 0xf543f6801f0956 0x22dc46c827b050a 0x16c0338045069e)))) (q (q (q (w 0x88c0ee82ab04c2 0x13400c85b30cca 0x46a02dc0b50002 0x242c46c806f07ae) (w 0x3540ab8045003e 0x16cc0b7800104c2 0x6405a805b009a 0x20ec1fa87328033)) (q (w 0x5c036839f0b5e 0xdb411180458c56 0x17438682430b66 0x405a81dd0556) (w 0x13600c80bb002a 0x16e44b875507a1 0x1ef4140826f005d 0x6d41b688850c02))) (q (q (w 0x224c44c85bd00b6 0x4143c3876704c2 0x6405d8001016a 0x13405f8001809a) (w 0xc943e6405b816a 0x1f4a033c8b9120a 0x76448588bf064a 0xcf418d827d00ce)) (q (w 0x5c0b1806d1aaa 0x1b3402d86430036 0x16cc11181ab00ca 0x13400081dd0556) (w 0x11405a80190176 0x2ec00082230b66 0x1743868019002a 0x605a81dd0556)))))) (q (q (q (q (q (w 0xe7c04480c7047d 0x605e8000802f 0x78c01784ab0a89 0x65c1e388868033) (w 0x94431b401b9116 0x2d413084c70472 0x1361d980458002 0x11202dc2610036)) (q (w 0xf2c1724067870e 0x2f410788910f7a 0x98444b87550266 0x7c0b487de817f) (w 0x3a423784970956 0x98405f8045035a 0x16e02d80b50002 0xbac0a084430c49))) (q (q (w 0x2341ba826a817f 0x1e0c05f834307f2 0x190c14882e7176e 0x2234410888b0036) (w 0x85c49385948037 0xecc059810d0272 0x83c48d87bd02c6 0x6c44b81330322)) (q (w 0x226408286db0312 0x2ce13080b51126 0x221413786010f79 0x190c148891b01e6) (w 0x1d9c0c4801b0166 0x413081050db6 0x22642de888d1042 0x6e05a889300b6)))) (q (q (q (w 0x39c2c38677051d 0x1141e78767112e 0x6b44488885020a 0x2d433280bd0b66) (w 0xae2022c01b029a 0xafc65289370c46 0x225c3aa858718b6 0x1e1c3b3888d1042)) (q (w 0x36c2a0405b820a 0x16c00c81b9080e 0xc34029846f0876 0x22141a686010f7a) (w 0x53413088910b66 0x1d9c44988990b7a 0x2ec05a8045020a 0xa2a00cc0bd0036))) (q (q (w 0xa2c487401b8b0e 0x11647a883d1a2e 0x1f2c3e387b50035 0xb8a02dc133041e) (w 0x203c4048c791016 0x1e5402d80cf00fe 0x2ce08286db050e 0x1f44187820f060d)) (q (w 0x2054054807f068e 0xc0c1f983eb09b2 0x7cc46f88bd01fe 0x23f4484884511da) (w 0x7c06285b30166 0x6b402281050e62 0x400c866504c2 0x24ac1454045816a))))) (q (q (q (q (w 0x2ce096883111c6 0x135c1c782df00a5 0x5c4114834d16e2 0x242447681f3117a) (w 0x98402285b30166 0x1cc400086650032 0x2d402e870d020a 0xec31883be808b)) (q (w 0x168c1b58b430c2a 0x414381c10432 0x540828787035a 0x50c05680b50176) (w 0x6ca01dc261002e 0xec09888ed1686 0x2ec05a80170b66 0xee02680bd008a))) (q (q (w 0x3b44808d050515 0xcf40008249007a 0x6405a81050db6 0x2ce05e803b008b) (w 0x168c1a9810d0205 0x2b40c782190a4a 0x6b412480170286 0x19436680150002)) (q (w 0x2f405a803b0166 0x6141a585768167 0x94c1c685e7120a 0x23c0d284e50f5a) (w 0x1a6419e83330416 0x97c0ee8a8f00ca 0x9f43cb82d90536 0x41436d80ed0506)))) (q (q (q (w 0x1fc2a5824e817f 0x984062819307b6 0x2d40d680190002 0x31601d85b3117e) (w 0x32c2058b0302cd 0x33fc5b8805305fa 0x135c062801f1bea 0x16cc45f82ff1846)) (q (w 0x6b400082611216 0x17438681050e62 0x1532062c0b50076 0x179c3a2890504ca) (w 0x23c2fb81a50212 0x19434c833d017e 0xa6c12f81dd151e 0x3b413e879705b2))) (q (q (w 0x406281050db6 0x190c05a803b0032 0x40d880bd0166 0x190c05a803b0032) (w 0xf6c40b40bf8166 0x33e10d81c0818b 0x14c415b831b011e 0xa6c19e85bd0246)) (q (w 0x314082879705b2 0x3040aa814f006e 0x75413e80ce818b 0x20c447182db11de) (w 0x190c05f80c1018a 0x405a803b0166 0x1b1437c403b8032 0xd406381750026)))))))) (q (q (q (q (q (q (q (w 0x1c0a059c0cb012a 0x16c1e6803f807e 0x1434332803502fa 0x2f41d286d30f1e) (w 0x6401d80010196 0x16c4b3837a817f 0x199405f803504c2 0x401d8019017a)) (q (w 0x202c3fb801a80b7 0x1e541d78295143a 0x1b6c02d86bb0652 0x199400c80bd020a) (w 0x19c01d82610002 0x2f4022401b816a 0x1f5c0d240458036 0xb64083829b0fde))) (q (q (w 0xca413d8a7080b7 0x135c05c83db1236 0x1e5c36d84ab0a82 0xd6c3e94067820a) (w 0x2fe3fa826f050a 0x16e082879700b5 0x16c3fa80bf04d1 0x6c01d801900ce)) (q (w 0x40228643016a 0x1161ac83628037 0x96c0dc84a507b1 0xc1401f4035806a) (w 0xe9413a80d3079a 0xfe065850d0f1e 0x16e3e6814b1021 0x19e3e583210f7d)))) (q (q (q (w 0x52c4018321101d 0x150a033c0bb00ce 0x19c1f489870292 0x2cc01f83df00b6) (w 0xfe05e81050ece 0x5401680eb1c45 0x107400c8035007e 0x401d85b3009a)) (q (w 0xd6130801b016a 0x1cbc20680410391 0x58c35e80c701f2 0x82c14480810d1e) (w 0x24446c382d90566 0x1e1c36d833d11ea 0x168a01fc1050f2e 0x70410c83b3045e))) (q (q (w 0x5401d8001018e 0x5640b540418036 0xacc040820b041e 0xf6c16c829b12ee) (w 0x1e5c3c386db0252 0x13c4001404d81ce 0x83c3df87b3057e 0x2041af829b088a)) (q (w 0x246c1ee81230622 0xfc02085b3009a 0x92401d852b0196 0x1b6c01e8019067a) (w 0x4143cb87870ece 0xe05a80350036 0x91c2d184c50475 0x70410c83b3085e))))) (q (q (q (q (w 0xec0008163015a 0x1fd201fc01b002a 0xb82020c7d302a2 0x388c13a836909ae) (w 0x10416c829b15ba 0xec001803f0b66 0x6419e8249002a 0x6c0828797007a)) (q (w 0x112001c0b5006a 0x1fa40ec403d8956 0xa1401e80690fea 0xfc13d831b04fa) (w 0x190c01d800104de 0xcf408286db0006 0xd400d8019016a 0xfe1448d86807b))) (q (q (w 0x174a022c3db07b9 0x48c338803f0c2a 0x150426b804505b2 0x1163cb86db0956) (w 0x7042de821b011d 0xcf436d803f12ee 0x4143cb82d90536 0xa1454687ee807f)) (q (w 0x78c1f4803f0636 0xf4022802d0082 0xc321803b0032 0x6c08287670002) (w 0x4ba000c0b5006a 0xe94069400388f2 0x6e6ee82388033 0xd6488828904bd)))) (q (q (q (w 0xdf201dc33b034d 0xf600087bb07f6 0x2022017c9af005d 0xfe11f88331b52) (w 0x1064938c6304c5 0x9e2022c29f1b05 0x322026c5b30002 0x13405e805b81ba)) (q (w 0x28436e81de809b 0x8c43d2877f0bee 0xc7c1b4830f049a 0x207432185cf077a) (w 0x115c43d803310ea 0x21a41f086db0882 0x7c43ab81dd0556 0x1f405e85b30002))) (q (q (w 0x3bc1f0813b0db6 0x21ec0198869009a 0x42d98ce3016a 0xf403f81c480cf) (w 0xf62d980011102 0x21c4034c38f0871 0x21e4256832116e2 0x1f444080bd0066)) (q (w 0x4ec36d870d09ae 0x19c0d7810500ba 0x21b467180b510f6 0x16cc00088690066) (w 0x3346634067809a 0x23e06687f48103 0xe5440780190b25 0x20404782ef022e)))))) (q (q (q (q (q (w 0x1d9c398808d00f6 0x6602e870d020a 0xe7c4568b431be5 0xc2c04288bf0666) (w 0x19a050c5b307e6 0x20404640ad81c2 0x6840b540818b66 0x184196823303be)) (q (w 0x5e43f081410f4a 0x1a1c6b381e1019a 0x2041fc83f70142 0x209445988b70a92) (w 0x2f40cf88851172 0x2a3c08286db00ce 0x2d405681af03ba 0x1f92030c04d0b66))) (q (q (w 0x13c1908b7100d2 0x2f425680cd199a 0xfcc0d7805d0e1a 0x83403a404f88de) (w 0x64047833f054e 0x1ec23b84d7009e 0xac17f8c230482 0x1d9c547806107e6)) (q (w 0x2f408281dd0e62 0x16cc05a80ad035e 0x21ca026c067009a 0x1942027c00101c2) (w 0x33465e87e7052e 0x2f4030c8ed1256 0x4143c3800110e6 0x19e026804f035e)))) (q (q (q (w 0x1a60a980f50cc1 0x23bc12f85eb00f9 0x11bc2058a5300d2 0x1bec186805311a6) (w 0x1ddc2b9858501ba 0x22c444588e7069a 0x2dbc08286db0b66 0x21cc0ee8a8f00ba)) (q (w 0x2d405e88e90002 0x13402781af00ce 0x1ff403f87ba809b 0x338c07780570656) (w 0x13401488710b66 0x13e000887f0002 0x1405181ad0859 0x2f42d980010052))) (q (q (w 0x13402780b5007a 0x8f4440400581c2 0x21fc43a881d034a 0x338c05a887b063a) (w 0x16cc000886910da 0xf600281af009a 0x99a027c0bd00b6 0x33413982a112de)) (q (w 0xe0434381ad06d6 0x1f46fa4057816a 0x23400c846f1c1a 0x6bc08280a10db6) (w 0x1402780570b66 0x2f401e80cd009a 0x1e1c0308c08800b 0x660008873020a))))) (q (q (q (q (w 0x23bc0d280b511d1 0x20c4471888b00ae 0x21cc02680190c86 0x21cc07080050002) (w 0x1605e8001000a 0xea41a482131101 0x1d9c3cb84d705ae 0xf840fc87fd0b0e)) (q (w 0xe4019887910fe 0x16cc002800110d2 0x22640e8885a807b 0x1444b822705e2) (w 0x83c259404d8b66 0x73a027c7d1102a 0x85407188bf1b7a 0x15e0fb89550b0e))) (q (q (w 0x15c3e8874d122d 0x2d4121806f006a 0x6bc2d98005009a 0xc32026c03d01c2) (w 0x47c36c88271972 0x58c06680dd01ae 0x16cc07081af009a 0x38401e404d807a)) (q (w 0x22bc1b2822480af 0xa94715852880b7 0x19e110805b069a 0x2dbc02b81af019a) (w 0xf42d9804d00ba 0x12fc18b8bd8807b 0xc7c19a853f089a 0x1360ee82ab092e)))) (q (q (q (w 0x135c27c80b91101 0xf8402686db0f2e 0x38405a88690b9e 0xf42d98001092e) (w 0xa346ed404d800a 0x77c16e818703de 0x83c1fa80710c02 0xd5c0b187df0f7a)) (q (w 0x3742c2858b016e 0x2d41b785750ae6 0x22344348885069a 0x28bc2d980011042) (w 0x15e0fb8955133e 0x2d43ca85cf0629 0xcc43687fd069a 0x25542d980010072))) (q (q (w 0x1a603286e503ee 0x130c18885fb00a5 0x1cbc48d89ad069a 0x43408f8243104e) (w 0x58c06e80d701f2 0x90c45f406f8b66 0x16cc3df820f04be 0x33419d80aa80e3)) (q (w 0x43413a8af30a86 0x35c009407589f6 0xeac1ae83f501ba 0xec21c8609071e) (w 0x2d40fb899f09f2 0x4e2d981af069a 0x1f4c2c485e705d1 0x83c2b987c70f66))))))) (q (q (q (q (q (q (w 0xb742a4820d0416 0x1d4009891b006a 0x1bc038802b069a 0x1402b8069016a) (w 0x7dc5368955035e 0xf402681050f2e 0x47c36c40138b66 0xae0b180dd01ae)) (q (w 0xee1078a1d05b9 0x21e401587cb00ea 0x142d980010026 0x83c10987ba8027) (w 0xb5c02382dd1102 0xe401988710ffa 0x4143cb800110d2 0x17439480650d32))) (q (q (w 0x20bc37d88268057 0x97c343800c809b 0x14470b8209001e 0x3840d7836d009a) (w 0xe7c06680dd01ae 0x16cc02e8b6f02c6 0x77a02bc03d033e 0x83c33b846f155a)) (q (w 0x221444487bd04ae 0x1a608287670b66 0x1be06b83a50099 0x1f0a038c5b307c5) (w 0x1c437d88070d8a 0x6bc03480dd00de 0x2dbc015805701c2 0x1401e85b300ba)))) (q (q (q (w 0x38443c402b8026 0xe4415c40578002 0x1e9423a847f05ba 0x1fb450e82f505f2) (w 0x58c066826f01f2 0x20e4448800110f2 0x1b942d988b711e2 0x1743948b6f00ca)) (q (w 0x24141a280a880d3 0x83c1fa80b50352 0x6bc50b80690f96 0x20e4448864300ae) (w 0xac46c85b3116e 0x4e01e80050026 0x182a015c4f90a1d 0x384014403d883a))) (q (q (w 0x13e41bf40298002 0x74c43d82d709ae 0x21a401c80b50ffa 0xab202bc0050002) (w 0x1a60b180dd023e 0x216c0fd83ab1a19 0x161c178835104f6 0x1a42d988971126)) (q (w 0x15c05a81ad0baa 0x1ec2037c0050026 0x24433b8481019a 0x1e1c5b7804f0b0e) (w 0x41402e8071145e 0xab2027c1ad03ee 0x1ba012c175004a 0x9403481af009e))))) (q (q (q (q (w 0x15c05a81ad0baa 0x1f2a014c0130052 0x1a401280290076 0x15c05a81ad0baa) (w 0x13e400d40258026 0x40e58881098e 0x1f4a00dc0050c86 0x1ef43da87c7034a)) (q (w 0x343408f81630512 0xb74194820f04f6 0x190c04a802b1236 0x6c1d985d5016a) (w 0x1401280b50766 0x135c100401b8026 0x74c02e83970202 0x2d4438887b0ffa))) (q (q (w 0x4434803910da 0x9600d85b3000a 0xe94014c0dd0559 0x216c328402b81ae) (w 0x161c06680e11c4e 0x27201dc8971122 0x6e409e800f0712 0xe7c20e821f0426)) (q (w 0x1be10c85a280af 0x2b7402b891b0986 0x35c07080f9024e 0xac05a8163019a) (w 0x3840124071800a 0x287471c84c280f7 0x6bc2d1804f0432 0x1e1c01d81ad00f6)))) (q (q (q (w 0x6c00980b5020a 0x83c15e404f804a 0x1b9448d80351336 0x4143cb80650d32) (w 0x13a01ac05d0e52 0xac0d6807101ae 0x2d408287870076 0x96012801b0026)) (q (w 0x130c4408219098d 0x1ff416b86430396 0x443480050072 0x21c43fe81ad0202) (w 0x44348039016a 0x9400d8013000a 0x1cbc5fd89ac8073 0x135c32c80dd0c2a))) (q (q (w 0x4f413a86d30706 0x30c1688c8502f6 0x330413d829f0652 0x9bc1d281e31a1a) (w 0x1405a85b301ae 0x29a027c1050f2e 0x1074287803d046a 0x15605a81ad00aa)) (q (w 0x28cc04b8021040d 0x58c066805100b2 0xd43de40218106 0x35c6868021041e) (w 0xb74194820904f6 0x8b402780551236 0x4c00280b5035a 0x942d980390036)))))) (q (q (q (q (q (w 0x1b6419081ae800b 0x1cbc070882f104e 0xe940f183e901ba 0x1a2009c5b301ae) (w 0x2f4002401b81ae 0x3740648018800b 0x660028001003a 0x90c237852900b5)) (q (w 0x32010c0bb0426 0xec08a8135008e 0x24cc36889e90042 0x7740f88b6f0e52) (w 0xac06685b300ba 0x6c06b80dd055a 0x1400e8163016a 0x15a006c0190002))) (q (q (w 0xaea010c0cd15ba 0x1b44010891b00de 0x6c00681f1005e 0x2d40d6802b055a) (w 0x58c06680d701f2 0x7406e8019002a 0xb2006c001000a 0x400e802b019a)) (q (w 0x3605e800d000a 0x4a406b8155007d 0x37406680370206 0x6e000801d0033) (w 0x4d41548c9302b5 0x35c65d8ad301f2 0x6c13782030176 0x7400680dd019a)))) (q (q (q (w 0x385a010c0050002 0x35c0938051001e 0xa7414c8163073e 0x6c13782030042) (w 0x7400680dd019a 0x262007c0050002 0x19740dd84a10372 0x28cc01140218cb6)) (q (w 0x841dc83810372 0x32ec0398ad300a2 0x334137820301ae 0x195c1b1402181ba) (w 0x9cc1b940238772 0x3c01080230126 0x400e8203002a 0x2f4002800d0036))) (q (q (w 0x7405a8012801f 0x3c03a801b0002 0x1400d8001003a 0xb405e800d0b66) (w 0x3400d800f008a 0x60008005003a 0x884294834d1c55 0x1bec3f6400580b6)) (q (w 0x1832006c7e10fca 0xabc000400f8082 0x563078c648027 0xb3c04d86491471) (w 0x200dc0010f4e 0x75c000402185ee 0x961bc80008047 0x2015c1210001))))) (q (q (q (q (w 0xb1c000402f823a 0xde0858000806b 0x201cc1190001 0xb34000403b8592) (w 0x1061658000807f 0x2022c2cf0001 0xe2c00040478092 0x13e11b80008093)) (q (w 0x2028c2fb0001 0x27ec0004055858a 0x166618800080af 0x202dc95d0001) (w 0x29f40004069856a 0x1ce24d800080e3 0x31c203acac30001 0x329c000407b8026))) (q (q (w 0x1fe2d4800080fb 0x2009c01305e5 0xe8c00040818736 0x23e39f8000811b) (w 0x2048c6e30001 0xe9c000409381fa 0x25e31a8000812b 0x2021c0430001)) (q (w 0x18b4000409998fe 0x27632980008137 0x204fc09f0001 0x2b24000408b8116) (w 0x28e62480008143 0x2053ca310001 0x7d400040a9821e 0x2b61bb80008157)))) (q (q (q (w 0x2059c1110001 0x4fc00040b7876e 0x2ee71d80008173 0x205fc1a30001) (w 0x49400040c3967e 0x31619387ba8003 0x292066c9ed0651 0x21b2011c1bf0046)) (q (w 0x29643c8871164e 0x5603880150075 0x144201dc5e3115d 0x86402040719bf6) (w 0x11c05f80aa819f 0x28e405883b081a3 0x2d405c802b0b66 0x4b40bb40d38166))) (q (q (w 0x2cc05a801f0366 0x234c37d88b081ab 0x275c06a80d991ce 0x34c00f85b303ba) (w 0x5b400f40db8166 0x6f206fc0b30b66 0x19b423c852f082a 0x16cc060801f01be)) (q (w 0x34c05980b501b6 0x16cc0ee89d701b2 0x366059801f01a6 0xe45e8dc30005) (w 0x11e465f80cb0001 0x4b40f940018166 0x76c26b807f0002 0x1cc4059801f02ee))))))))) (q (q (q (q (q (q (q (w 0x606c85b3020a 0x2b403fc0cb0fcd 0x3344eb82d10632 0x364059801f03ba) (w 0x2541b340db91da 0x22c41a6892b04e2 0x447388ed13da 0x12d4059801f0b66)) (q (w 0x22658180888003 0x2d400083ad0286 0xe1402040018056 0x32c35d81c10432) (w 0x66c1f98002812b 0x2cc00f80950152 0xa4c2d9800101b2 0x137c57240038b66))) (q (q (w 0x237c48788bd102a 0xc07c8037025a 0x7c02e87290526 0x2d42d980010166) (w 0x1ec18c807e8007 0xd3402e80db16de 0xc47388ed1162 0xe2d980b3003e)) (q (w 0x35203fc0c70155 0x36a04ac5b30002 0x23bc1a68bb3006e 0x25447388b1019a) (w 0x2cc00f85b30006 0x32c053807a8007 0x28400b81030286 0x5e00b8142812b)))) (q (q (q (w 0xf0c41340a18006 0xbc07c808f00ae 0x32c176408f8072 0x1743948031011e) (w 0xdc50080f90166 0x2842d980b50182 0x600180950002 0x32c03d80f11065)) (q (w 0x2dbc18c87e7018e 0x16cc458805d069a 0x7c00088e711da 0x1e1c03040018166) (w 0x32408280b31186 0x2aa000c00101ba 0xac00d80b9158a 0x50a001c5b3016a))) (q (q (w 0x2ac051401b8056 0x20c51c8025076a 0x2d401580030036 0x12c66340038b66) (w 0x102c00f80530646 0xc00380cb1472 0xac05985b3016a 0x28e420582c08007)) (q (w 0x22c41a6802b0172 0x1745b788e7003e 0x11bc089401b8166 0x1834028840b04ba) (w 0xa44477403180e6 0x6c05682d10062 0x4321805d16de 0x238c473802b003e))))) (q (q (q (q (w 0x23a40d688b11062 0xc05985b3016a 0x28e420580528037 0x22c41a6801b000e) (w 0xc47385b3016a 0xe059801f0056 0x112003c47b02d9 0x2e45ab800d00fe)) (q (w 0x16cc003805d16de 0x6e059801f0006 0x92018c04d0db1 0x2cc06385a3016e) (w 0x13c05882468097 0x2cc00d804b01ca 0x6e00180b5035a 0x212003c0070019))) (q (q (w 0x1c007885302c6 0x1cc45b780090196 0x6b4082805d0036 0x7c00085b3016a) (w 0x1bda004c0030166 0xdc07c80571ae6 0x236a00dc039005e 0x135c2dd815b03da)) (q (w 0x1a025c05900fa 0x6c5b780078196 0x242d9805d0e52 0x136059801f0006) (w 0x4ec0a080cb0455 0x3c2d18a01004a 0x405a81ad009a 0xbc01b80030166)))) (q (q (q (w 0x262d980090072 0x3e05a81ad001d 0xd34469841500a5 0xe72026c8e71162) (w 0x1341c0800f009e 0x7c00180090b66 0xa42007c0010166 0x2d401f88e905a2)) (q (w 0x134011883111c6 0x432180b3003e 0x2400788ef0b66 0x2d403b40238006) (w 0x8c07c80371402 0xc00485b3001e 0x50c05a80888007 0x26001802b075a))) (q (q (w 0x1ca400b80070035 0x7c026805d16de 0xa003c5b30166 0x7a43c5400f802e) (w 0x941cc80cb004e 0x6b403985a3006a 0x1c05983c1016a 0xdc00080030012)) (q (w 0x1e0078039005e 0x22c405a83c30181 0x1c40488d311de 0x16cc00780f9006e) (w 0xe00180950012 0x28a003c0491955 0x30a004c0070086 0x9ec06b809701a2)))))) (q (q (q (q (q (w 0x11c05f400f8652 0x3c168803f011a 0x264a007c0030002 0x82404080870036) (w 0xca40ef872905a2 0xe401780b300ba 0xecc04e401784f6 0xe470780d1002e)) (q (w 0x24059800f005e 0xc00c80010006 0xe052887a8003 0xfa007c2d1019d) (w 0x209a00bc2d1037e 0x21c2d78005018e 0x50c1f4806d0116 0x7c05980f10a8a))) (q (q (w 0x1745b7870d0b66 0x406980b3016a 0x3e44e5815a8033 0xec00f80010032) (w 0x2d40fb89550b66 0xca00cc0b301a6 0x77400c846f0256 0x6605980d3003e)) (q (w 0xe8441383250db1 0x50c581806d010e 0x16cc05a802b02ea 0x2cea00dc0b3003e) (w 0x1b419240238166 0x50c1d088270db2 0xce06380cb01e2 0x2c4579874106e5)))) (q (q (q (w 0x1d40118e23009e 0x65201dc1630166 0x63c10c804105a2 0x1e1c01986bb125a) (w 0x19408286e50d9a 0xfe2d980b3003e 0x1b645728a930641 0x32c02b872f104e)) (q (w 0x3e4059801f0002 0x702020c039005e 0x1aec496804380de 0x10405981050f0e) (w 0x6c00c805d0e52 0xe42d980b5035a 0x18c0204019807e 0x2cc019801e807f))) (q (q (w 0x1401d4041875a 0x2dbc02083c51606 0x21c5ab809300ba 0xeb407881430116) (w 0x64059801f0002 0x16cc05a803e800b 0x1aec021403b800a 0x2dbc00e8067035a)) (q (w 0x16cc01c80b500ba 0xec002802b0032 0x702002c0b3003e 0x341428137001e) (w 0x7c04d81bf0006 0x7dc536805d16de 0x2d42d980b30036 0x3409b80c48007))))) (q (q (q (q (w 0x1745b7809905a2 0x6c01981630006 0xe059801f0b66 0x1fb43d882c30fdd) (w 0x7041e982850fc2 0x16cc0198022801f 0x16a00cc0b3003e 0x13c0348091040a)) (q (w 0xc039803d0032 0x6b400d80b30002 0x1f82001c005016a 0x15a00cc361026e) (w 0x150406584d702b6 0x17a011c0f90956 0x22bc3e183930b7e 0x56c0098de111b6))) (q (q (w 0x15040ef84d703d6 0x11fc23a8137050a 0xfa40b6800d08de 0x2dbc0f8807904fe) (w 0x57c10e866500ba 0x79c30a819d0672 0x6fc02a804b18ca 0x3e402e87290892)) (q (w 0xac0ee82ab0c8a 0xc05a85b30046 0x27c059801f000a 0x8240c5400d8002) (w 0x4dc0c68d630fb2 0x1b9400a82d10042 0xbc04f800d00ca 0x17439484490072)))) (q (q (q (w 0x16cc011802b01f2 0x7c0028003016a 0x16b2006c0010166 0x4e0ad86b1072e) (w 0x238440383d30331 0x17439480190026 0x8c00680650dca 0x3e4000801f0892)) (q (w 0x16cc02e8729006e 0x1405a80030056 0xe64007400d8166 0x16cc01f801f0022) (w 0x9401a821900e6 0x6b400280b30b46 0x3401c802b016a 0x3a008c003005e))) (q (q (w 0x44007c02703d2 0xd410c803f003e 0xbc01c85a3004a 0xac0d685b3001a) (w 0x4605980b50006 0x21ec3fe834110d9 0x3401e801110e2 0x3e401580370b66)) (q (w 0x1405980010006 0x1c2001c0b5035a 0x1ac2d78def002e 0x15142a083e909ae) (w 0x1c3400f816d08de 0x91c082879700ba 0xf1405780b100da 0x405980410286))))))) (q (q (q (w 0x6b400d85b30006 0xac42a0400d816a 0x8c09a815b09ae 0xdc07c80b3003e) (w 0xe64007800a8023 0x86401a8025005a 0x4401f80730b46 0x3401b802f0072)) (q (w 0xc00e801f0002 0x6b400d805d16de 0x2cc05a85b3000a 0xe02280070003) (w 0x37400180f10175 0xe401440038002 0x160008003005e 0x2dbc06e8031175d))) (w 0xbc01c85b300ba 0x2d40d6809d0006 0x405980050012 0x17a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h56 h59 h61 h75 h79 h80 h95 h96 h97 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3947,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),Z2044,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z335 79),Z4049,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1398,Z2233,(R Z3229 u128 128)⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,Z1546,Z2364,Z3665⟩,⟨Z917,(R u98 Z1836 98),(R u119 Z2633 119),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1247,Z2091,Z2977⟩,⟨⟨(R u1 Z423 1),Z4087,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1436,Z2261,Z3432⟩,⟨(R u79 Z660 79),(R (R u32 Z1630 32) u64 64),(R u63 Z2388 63),Z3733⟩,⟨(R u18 Z972 18),Z1877,Z2710,Z3879⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,(R u18 Z1290 18),(R u34 Z2128 34),Z3017⟩,⟨⟨(R Z507 u66 66),Z4114,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1478,(R Z2302 u61 61),Z3524⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3769⟩,⟨Z1031,(R u98 Z1932 98),(R u56 Z2757 56),Z3907⟩⟩,⟨⟨⟨Z275,(R Z4029 u23 23),Z275,Z275⟩,Z1341,(R (R Z2193 u11 11) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4132,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,Z1509,Z2335,Z3617⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z1076,(R u119 Z1987 119),(R u127 (R u119 Z2852 119) 127),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R Z2060 u120 120),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u79 Z344 79),Z4055,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1403,Z2241,Z3318⟩,⟨⟨(R u79 Z646 79),Z4156,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1550 u96 96),Z2369,Z3683⟩,⟨Z948,(R u98 Z1840 98),(R u56 Z2653 56),Z3859⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3995,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1260,Z2102,Z2991⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4097,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R Z1443 u96 96),Z2267,Z3473⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R u63 Z2399 63),Z3739⟩,⟨(R u18 Z985 18),Z1892,(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4015,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1299 18),(R u98 Z2148 98),Z3091⟩,⟨⟨(R u75 Z541 75),Z4118,(R u75 Z541 75),(R u75 Z541 75)⟩,(R (R Z1495 u95 95) u125 125),Z2320,Z3574⟩,⟨Z790,Z1754,Z2499,Z3786⟩,⟨(R Z1046 u23 23),(R u98 Z1942 98),(R u56 Z2768 56),Z3911⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4034,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1363 u59 59),(R u75 Z2200 75),Z3196⟩,⟨⟨(R Z586 u11 11),Z4136,(R Z586 u11 11),(R Z586 u11 11)⟩,(R u32 Z1514 32),Z2343,Z3632⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R u18 Z1083 18),Z2011,(R u56 Z2875 56),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1211,Z2070,(R Z2963 u125 125)⟩,⟨⟨Z383,Z4059,Z383,Z383⟩,Z1410,Z2252,Z3328⟩,⟨⟨Z651,Z4161,Z651,Z651⟩,(R u63 Z1566 63),Z2375,Z3703⟩,⟨Z960,Z1854,(R u56 Z2664 56),Z3863⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,Z1273,(R Z2112 u97 97),Z2997⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4105,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1452,Z2273,Z3493⟩,⟨Z695,(R u34 Z1720 34),Z2450,Z3758⟩,⟨(R u82 Z1007 82),(R Z1901 u97 97),(R u119 Z2730 119),Z3895⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4020 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1319 82),(R u98 Z2158 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u75 Z546 75),Z4123,(R u75 Z546 75),(R u75 Z546 75)⟩,Z1500,(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨(R u32 Z794 32),Z1765,Z2525,Z3799⟩,⟨Z1058,(R u98 Z1949 98),Z2789,Z3916⟩⟩,⟨⟨⟨Z307,Z4040,Z307,Z307⟩,Z1369,Z2224,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u75 Z595 75),Z4141,(R u75 Z595 75),(R u75 Z595 75)⟩,Z1520,Z2349,Z3639⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2610,Z3831⟩,⟨(R u82 Z1103 82),(R u56 Z2017 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3981 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1235,Z2080,Z2968⟩,⟨⟨(R Z401 u80 80),Z4064,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1424,Z2256,Z3339⟩,⟨(R u79 Z656 79),(R u32 Z1620 32),Z2379,Z3719⟩,⟨Z966,Z1867,Z2682,Z3874⟩⟩,⟨⟨⟨Z184,Z4005,Z184,Z184⟩,Z1282,Z2117,Z3012⟩,⟨⟨Z460,Z4109,Z460,Z460⟩,(R Z1469 u61 61),Z2285,Z3500⟩,⟨(R Z719 u80 80),(R u98 Z1737 98),(R Z2459 u64 64),Z3762⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R Z2751 u125 125),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4025 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1331 82),Z2171,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4127,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,(R u32 Z1504 32),Z2330,Z3613⟩,⟨(R Z799 u15 15),Z1777,Z2541,Z3806⟩,⟨Z1069,(R Z1979 u55 55),(R u127 (R u119 Z2846 119) 127),Z3921⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1389 u95 95) u123 123),Z2229,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,Z1534,Z2358,Z3649⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3839⟩,⟨(R u82 Z1114 82),(R u56 Z2028 56),Z2921,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3949,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u119 Z1168 119),Z2046,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z340 79),Z4051,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u32 Z1399 32),Z2235,(R u63 Z3246 63)⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,(R Z1547 u96 96),Z2365,Z3672⟩,⟨Z926,(R u98 Z1837 98),(R Z2644 u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1248,Z2093,Z2978⟩,⟨⟨(R u1 Z424 1),Z4088,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1440,Z2262,Z3434⟩,⟨Z663,(R (R u32 Z1631 32) u64 64),(R u63 Z2390 63),Z3735⟩,⟨(R u18 Z974 18),Z1880,Z2719,Z3880⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4012,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1293 18),(R u34 Z2131 34),Z3071⟩,⟨⟨(R Z509 u66 66),Z4115,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1479,Z2307,Z3553⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1746,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3773⟩,⟨Z1032,(R u98 Z1936 98),Z2761,Z3908⟩⟩,⟨⟨⟨Z277,(R Z4031 u23 23),Z277,Z277⟩,Z1342,(R (R Z2195 u11 11) u59 59),(R Z3123 u128 128)⟩,⟨⟨(R u75 Z558 75),Z4133,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1510,Z2339,Z3618⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1794 u97 97),(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨(R u18 Z1077 18),(R u119 Z1990 119),(R (R u119 Z2855 119) u120 120),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 (R u32 Z1197 32) 56),Z2064,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u79 Z346 79),Z4056,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1404,Z2242,Z3324⟩,⟨⟨(R u79 Z647 79),Z4157,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1552 u96 96),Z2370,Z3684⟩,⟨Z949,(R u98 Z1841 98),(R u56 Z2654 56),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1262,Z2103,Z2992⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1445 u96 96),Z2268,Z3488⟩,⟨Z674,(R u34 (R u1 Z1668 1) 34),Z2435,Z3741⟩,⟨(R u82 Z998 82),Z1893,(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4016,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1303 18),(R u98 Z2151 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z4119,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨(R u32 Z791 32),Z1756,Z2511,Z3787⟩,⟨Z1051,(R u98 Z1943 98),Z2778,Z3912⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4036,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1364 u11 11) u59 59),(R u75 Z2205 75),Z3197⟩,⟨⟨(R Z588 u11 11),Z4138,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u32 Z1515 32),Z2344,Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2594,Z3828⟩,⟨(R u18 Z1087 18),Z2013,(R u56 Z2878 56),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3958,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1214,Z2074,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,(R u32 Z1411 32),Z2253,Z3331⟩,⟨⟨Z652,Z4165,Z652,Z652⟩,(R u32 Z1611 32),Z2376,Z3706⟩,⟨Z961,Z1855,(R u56 Z2665 56),Z3866⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4000,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1274,(R Z2114 u97 97),Z2998⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1453,Z2275,Z3495⟩,⟨Z707,(R u34 (R Z1729 u2 2) 34),Z2453,Z3759⟩,⟨(R u82 Z1008 82),Z1905,(R u119 Z2738 119),Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4022 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1323 82),(R u98 Z2160 98),Z3111⟩,⟨⟨(R u75 Z547 75),Z4124,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u32 Z1501 32),(R Z2327 u125 125),Z3593⟩,⟨Z795,Z1766,(R Z2537 u97 97),Z3800⟩,⟨Z1059,(R u98 Z1950 98),Z2799,Z3917⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4041,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u75 Z1370 75),Z2226,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u75 Z599 75),Z4142,(R u75 Z599 75),(R u75 Z599 75)⟩,Z1525,Z2354,Z3641⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨(R u82 Z1107 82),(R u56 Z2019 56),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3982 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1236,Z2083,Z2969⟩,⟨⟨(R Z403 u80 80),Z4079,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1428,Z2257,Z3341⟩,⟨(R u79 Z657 79),(R u32 Z1623 32),Z2380,Z3721⟩,⟨Z967,Z1868,Z2693,Z3875⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,Z1285,(R u34 Z2119 34),Z3013⟩,⟨⟨Z471,Z4111,Z471,Z471⟩,(R Z1470 u61 61),(R Z2297 u61 61),Z3501⟩,⟨(R Z720 u80 80),(R u98 Z1739 98),(R Z2460 u64 64),Z3763⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),Z2753,Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4026 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1332 82),Z2172,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u75 Z554 75),Z4128,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1506,Z2331,Z3614⟩,⟨(R u18 (R u1 Z833 1) 18),Z1779,(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨Z1070,(R Z1982 u55 55),(R u127 (R u119 Z2847 119) 127),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z332,Z4045,Z332,Z332⟩,Z1394,Z2230,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z624,Z4148,Z624,Z624⟩,Z1535,Z2359,Z3651⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2623,Z3840⟩,⟨(R u82 Z1115 82),(R u56 Z2031 56),Z2922,(R Z3943 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3950,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u119 Z1171 119),Z2052,Z2946⟩,⟨⟨(R u79 Z341 79),Z4053,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u32 Z1400 32),Z2236,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z638,Z4153,Z638,Z638⟩,(R Z1548 u96 96),Z2367,Z3680⟩,⟨Z937,(R u98 Z1838 98),Z2647,Z3854⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3993,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1256,Z2096,Z2989⟩,⟨⟨(R u1 Z426 1),Z4091,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1441 u96 96),Z2265,Z3439⟩,⟨Z664,(R (R u32 Z1632 32) u64 64),(R u63 Z2394 63),Z3737⟩,⟨(R u18 Z981 18),Z1886,(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1296 18),(R u34 Z2134 34),Z3086⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1481,Z2309,Z3559⟩,⟨Z788,Z1751,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3774⟩,⟨Z1043,(R u98 Z1937 98),Z2762,Z3909⟩⟩,⟨⟨⟨Z281,(R Z4032 u23 23),Z281,Z281⟩,Z1343,(R (R Z2196 u11 11) u59 59),Z3177⟩,⟨⟨(R u75 Z562 75),Z4134,(R u75 Z562 75),(R u75 Z562 75)⟩,(R u32 Z1512 32),Z2341,Z3619⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u18 Z1081 18),(R u119 Z1996 119),(R u56 Z2871 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3954,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2065,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z349,Z4057,Z349,Z349⟩,(R u32 Z1406 32),Z2247,Z3325⟩,⟨⟨(R u79 Z648 79),Z4159,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u63 (R u32 Z1557 32) 63),Z2371,Z3686⟩,⟨Z951,Z1850,Z2655,Z3861⟩⟩,⟨⟨⟨Z146,Z3997,Z146,Z146⟩,Z1265,Z2106,Z2994⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4103,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R Z1446 u96 96),Z2269,Z3489⟩,⟨Z675,(R u34 (R u1 Z1669 1) 34),Z2446,Z3745⟩,⟨(R u82 Z999 82),Z1898,(R u119 Z2727 119),Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4017 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1306 18),(R u98 Z2154 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4121,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,(R (R Z1497 u95 95) u125 125),(R Z2324 u111 111),Z3579⟩,⟨Z792,Z1763,Z2512,Z3789⟩,⟨Z1052,(R u98 Z1944 98),Z2787,Z3913⟩⟩,⟨⟨⟨Z300,Z4038,Z300,Z300⟩,(R (R Z1366 u11 11) u59 59),(R (R Z2217 u111 111) u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z590 u11 11),Z4139,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u32 Z1516 32),Z2345,Z3635⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z2597,Z3829⟩,⟨(R u18 Z1089 18),(R u56 Z2014 56),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R (R Z1232 u96 96) u120 120),Z2076,Z2965⟩,⟨⟨Z398,Z4062,Z398,Z398⟩,(R u32 Z1412 32),Z2254,Z3333⟩,⟨⟨Z653,Z4166,Z653,Z653⟩,(R u32 Z1617 32),Z2377,Z3716⟩,⟨Z963,Z1860,Z2671,Z3868⟩⟩,⟨⟨⟨Z172,Z4002,Z172,Z172⟩,Z1277,(R Z2115 u97 97),Z3003⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1455,Z2276,Z3496⟩,⟨Z716,(R u98 Z1735 98),(R Z2456 u64 64),Z3760⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),(R u119 Z2739 119),Z3898⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4023 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1325 82),(R u98 Z2161 98),Z3112⟩,⟨⟨(R u75 Z548 75),Z4125,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u32 Z1502 32),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨(R u32 Z796 32),Z1768,(R Z2538 u97 97),Z3801⟩,⟨Z1063,Z1958,(R Z2802 u120 120),Z3918⟩⟩,⟨⟨⟨Z329,Z4042,Z329,Z329⟩,(R u75 Z1375 75),Z2227,Z3222⟩,⟨⟨(R u75 Z600 75),Z4143,(R u75 Z600 75),(R u75 Z600 75)⟩,Z1532,Z2356,Z3642⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1109 82),(R u56 Z2021 56),Z2912,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1239,Z2086,Z2971⟩,⟨⟨(R Z404 u80 80),Z4081,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1429,Z2258,Z3357⟩,⟨(R u79 Z658 79),(R (R u32 Z1628 32) u64 64),Z2381,Z3722⟩,⟨Z970,Z1872,(R Z2696 u120 120),Z3876⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4007,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1286,(R u34 Z2122 34),Z3015⟩,⟨⟨Z472,Z4112,Z472,Z472⟩,(R Z1471 u61 61),(R Z2299 u61 61),Z3517⟩,⟨(R Z721 u80 80),(R u98 Z1740 98),Z2472,Z3764⟩,⟨Z1021,(R u34 Z1922 34),(R u56 Z2755 56),Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4027 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1334 82),Z2175,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 (R u75 Z555 75) 79),Z4130,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,Z1507,Z2332,Z3615⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨Z1071,(R Z1983 u55 55),(R u127 (R u119 Z2849 119) 127),Z3923⟩⟩,⟨⟨⟨Z333,Z4047,Z333,Z333⟩,(R u32 Z1395 32),Z2231,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z625,Z4149,Z625,Z625⟩,Z1536,Z2361,Z3652⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R u119 Z2626 119),Z3841⟩,⟨(R u82 Z1119 82),Z2039,(R (R Z2933 u59 59) u61 61),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3951,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),Z2055,Z2948⟩,⟨⟨(R u79 Z343 79),Z4054,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1401 32),Z2240,Z3317⟩,⟨⟨(R u79 Z645 79),Z4155,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1549 u96 96),Z2368,Z3682⟩,⟨(R Z938 u23 23),(R u98 Z1839 98),(R u56 Z2652 56),Z3858⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3994,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1259,Z2097,Z2990⟩,⟨⟨(R Z429 u11 11),Z4093,(R Z429 u11 11),(R Z429 u11 11)⟩,(R Z1442 u96 96),Z2266,Z3458⟩,⟨Z669,(R u34 (R u1 Z1663 1) 34),(R u63 Z2396 63),Z3738⟩,⟨(R u18 Z983 18),Z1887,(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4014,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1297 18),(R u98 Z2145 98),Z3087⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4117,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,Z1490,Z2311,Z3572⟩,⟨(R u32 Z789 32),Z1752,Z2488,Z3784⟩,⟨(R Z1044 u23 23),(R u98 Z1938 98),(R u56 Z2767 56),Z3910⟩⟩,⟨⟨⟨Z287,(R Z4033 u23 23),Z287,Z287⟩,Z1346,Z2198,Z3194⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,(R u32 Z1513 32),Z2342,Z3620⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1796 u97 97),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R u18 Z1082 18),(R Z2006 u111 111),(R u56 Z2872 56),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3955,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2067,(R Z2962 u123 123)⟩,⟨⟨Z361,Z4058,Z361,Z361⟩,(R u32 Z1407 32),Z2250,Z3327⟩,⟨⟨Z650,Z4160,Z650,Z650⟩,(R u63 (R u32 Z1560 32) 63),Z2374,Z3697⟩,⟨Z952,Z1852,Z2656,Z3862⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,Z1268,Z2109,Z2995⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4104,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1447,Z2271,Z3491⟩,⟨Z694,(R u34 Z1719 34),Z2448,Z3756⟩,⟨(R u82 Z1000 82),(R Z1900 u97 97),(R u119 Z2729 119),Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4018 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1316 82),(R u98 Z2157 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4122,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨(R u32 Z793 32),Z1764,Z2513,Z3791⟩,⟨Z1057,(R u98 Z1948 98),Z2788,Z3915⟩⟩,⟨⟨⟨Z304,Z4039,Z304,Z304⟩,(R (R Z1367 u11 11) u59 59),Z2223,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u75 Z594 75),Z4140,(R u75 Z594 75),(R u75 Z594 75)⟩,Z1519,Z2348,Z3637⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2598,Z3830⟩,⟨(R u18 Z1094 18),Z2016,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3960,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1233 u96 96) u120 120),Z2077,Z2966⟩,⟨⟨(R Z400 u80 80),Z4063,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1413 32),Z2255,Z3335⟩,⟨⟨Z654,Z4167,Z654,Z654⟩,(R u32 Z1618 32),Z2378,Z3718⟩,⟨Z964,Z1866,Z2681,Z3873⟩⟩,⟨⟨⟨Z176,Z4004,Z176,Z176⟩,Z1280,(R Z2116 u97 97),Z3004⟩,⟨⟨(R u65 Z452 65),Z4108,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1464,Z2281,Z3498⟩,⟨(R Z718 u80 80),(R u98 Z1736 98),(R Z2458 u64 64),Z3761⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),(R u119 Z2742 119),Z3899⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4024 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1329 82),Z2170,Z3113⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z4126,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,(R u32 Z1503 32),Z2329,Z3602⟩,⟨(R u32 Z797 32),Z1770,(R Z2539 u97 97),Z3803⟩,⟨Z1064,Z1959,(R u127 (R u119 Z2843 119) 127),Z3920⟩⟩,⟨⟨⟨Z330,Z4043,Z330,Z330⟩,(R u75 Z1381 75),Z2228,Z3223⟩,⟨⟨(R Z617 u80 80),Z4144,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1533,Z2357,Z3644⟩,⟨(R u82 Z909 82),Z1824,(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R u82 Z1113 82),(R u56 Z2025 56),Z2920,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3984,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1242,Z2088,Z2972⟩,⟨⟨(R u1 Z414 1),Z4083,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1430,Z2259,Z3410⟩,⟨(R u79 Z659 79),(R (R u32 Z1629 32) u64 64),(R u63 Z2385 63),Z3726⟩,⟨(R u18 Z971 18),Z1874,Z2700,Z3877⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4008,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1287,(R u34 Z2125 34),Z3016⟩,⟨⟨Z486,Z4113,Z486,Z486⟩,(R Z1473 u61 61),(R Z2300 u61 61),Z3521⟩,⟨(R Z723 u80 80),(R u98 Z1742 98),(R (R Z2482 u111 111) u128 128),Z3765⟩,⟨Z1023,Z1929,(R u56 Z2756 56),Z3906⟩⟩,⟨⟨⟨Z262,(R Z4028 u23 23),Z262,Z262⟩,Z1337,(R Z2191 u59 59),(R Z3121 u123 123)⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z4131,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,Z1508,Z2333,Z3616⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨Z1072,(R Z1984 u55 55),(R u127 (R u119 Z2850 119) 127),Z3924⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1397,Z2232,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z627,Z4150,Z627,Z627⟩,Z1545,Z2363,Z3661⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R u119 Z2632 119),Z3847⟩,⟨(R u82 Z1120 82),Z2042,(R (R Z2934 u59 59) u61 61),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
