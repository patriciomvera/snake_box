import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2353632 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105564391079976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 954873085387358340) (lf 7986667575)) (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 3288719399) (lf 46734814781461) (lf 3277089)) (node (node (lf 117110136316053) (lf 2080975) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 1794203) (lf 3473749)) (node (lf 10478020867438799962132) (lf 35738356244527) (lf 66528037642343) (lf 1597575))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 44535120453641) (lf 17114710206)) (node (node (lf 5435957257) (lf 13893107776) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 1761367) (lf 3440941)) (node (node (lf 100615582834835) (lf 1835120) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719541) (lf 123710025195735) (lf 3424613)) (node (lf 14966579355) (lf 140200686117023) (lf 1925227) (lf 917511))) (node (node (node (lf 22541666164741) (lf 102266661453876) (lf 22541666164741) (lf 22541666164741)) (lf 10920940888539839889416) (lf 876623) (lf 3449251)) (node (node (lf 14161191059) (lf 1835075) (lf 14161191059) (lf 14161191059)) (lf 91882494582086001678942224) (lf 48934106603545) (lf 3359035)) (node (lf 18143619751945) (lf 106115288604825) (lf 7181475939) (lf 3539313)) (node (lf 123705863954589) (lf 96718788228421268288176160) (lf 140203773485287) (lf 10201194520))) (node (node (node (lf 110512261177481) (lf 105565330604086) (lf 110512261177481) (lf 110512261177481)) (lf 10994736881380318601250) (lf 12396576851988690042896) (lf 3326223)) (node (node (lf 46732801155093) (lf 125357748158536) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 119311441666201) (lf 3227975)) (node (lf 1269787) (lf 12550750362) (lf 1892455) (lf 10200743943)) (node (lf 1335331) (lf 1630403) (lf 974931) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 11274936360) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 56630687899719) (lf 1693423836756623464)) (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 12544182333624451366932) (lf 3227943)) (node (node (lf 6641530511650192507012) (lf 126458065109076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437512784544503578646) (lf 1843419) (lf 3408215)) (node (lf 2214846487) (lf 34638576148527) (lf 66527500754985) (lf 1105999))) (node (node (node (lf 13221601413) (lf 109962706092076) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 99135754527523827993837576) (lf 70926621089857)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 103367511405016791359471638) (lf 3375413)) (node (node (lf 118209782161559) (lf 15301738596) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 140202699612375) (lf 3359079)) (node (lf 1318945) (lf 140200551866543) (lf 1925291) (lf 2080775))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (lf 828759099802173576) (lf 128657491869890) (lf 3383707)) (node (node (lf 945840594210685075) (lf 15435874371) (lf 945840594210685075) (lf 945840594210685075)) (lf 106114751766697) (lf 66526426865737) (lf 3211583)) (node (lf 10330573011789929414664) (lf 7084382990303170461848) (lf 15772459235) (lf 3408249)) (node (lf 88521223381137) (lf 106115691389089) (lf 1144045712696787118) (lf 125354526933016))) (node (node (node (lf 7379454317793297612932) (lf 12214460470) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1053937981860438178) (lf 5839167571) (lf 3375385)) (node (node (lf 46732801122309) (lf 17047289928) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 136903762026697) (lf 3457353)) (node (lf 50031738724379) (lf 35738222026781) (lf 108203214782563847118569510) (lf 11274616839)) (node (lf 2886000675) (lf 55530505183301) (lf 1007667) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 15033761832) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 127008023060679) (lf 2040024)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 119311307530437) (lf 3408169)) (node (node (lf 30238247673875) (lf 15034138710) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091735) (lf 1843413) (lf 3539291)) (node (lf 6375596055) (lf 106115691405495) (lf 62129454227497) (lf 14362001415))) (node (node (node (lf 188423) (lf 117659287601196) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 972891882211819716) (lf 3195139)) (node (node (lf 11879587985) (lf 17047224384) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 999917878962176198) (lf 3506485)) (node (node (lf 6715326495144419672198) (lf 136354877866086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297257) (lf 15101321425) (lf 3457387)) (node (lf 18143888220177) (lf 7084410014100092207262) (lf 15772459181) (lf 94568200896536))) (node (node (node (lf 84122371432581) (lf 117659824472116) (lf 84122371432581) (lf 84122371432581)) (lf 828759099802173576) (lf 647239) (lf 3293449)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (lf 864788446912544936) (lf 123709622509781) (lf 3408193)) (node (lf 88520954929289) (lf 9150449853405299277976) (lf 15772442787) (lf 3506553)) (node (lf 123705863938193) (lf 106115624206496) (lf 13577380161132323209296) (lf 17046896664))) (node (node (node (lf 42334217805837) (lf 15033876534) (lf 42334217805837) (lf 42334217805837)) (lf 11068316686594672508964) (lf 14430150867) (lf 3522841)) (node (node (lf 117108257235091) (lf 1835087) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 123709622395033) (lf 3195211)) (node (lf 102814874558611) (lf 35738221977645) (lf 130857387704486) (lf 12080021511)) (node (lf 15235113123) (lf 55531042021381) (lf 13651140118577370775602) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 136350717116456) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 1646665) (lf 8255266875)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 14564368581) (lf 3195179)) (node (node (lf 47832446984211) (lf 136353804124246) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 123159933780124) (lf 3342687)) (node (lf 12819112095) (lf 106115691372719) (lf 66528037642313) (lf 15301640199))) (node (node (node (lf 1237127) (lf 11543642156) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 972891882211819656) (lf 3293443)) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 999917328870719638) (lf 3424567)) (node (node (lf 13745439023113) (lf 17047683192) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184565) (lf 15101206689) (lf 3375473)) (node (lf 10625473221738958618640) (lf 70922862567457) (lf 1957999) (lf 105563317338136))) (node (node (node (lf 110511187370117) (lf 12080513076) (lf 110511187370117) (lf 110511187370117)) (lf 32438613270563) (lf 1695943) (lf 3211535)) (node (node (lf 29139004497941) (lf 13422420040) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 123709622509769) (lf 3547567)) (node (lf 7969822190145161576596) (lf 94905178124558541550665754) (lf 1603338648727339044) (lf 3416479)) (node (lf 123708011454617) (lf 581699) (lf 111225898279995991730552880) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 14430134419) (lf 3522845)) (node (node (lf 99516339658901) (lf 1695856) (lf 99516339658901) (lf 99516339658901)) (lf 12349513876) (lf 9150593986187708924056) (lf 3211601)) (node (lf 1286173) (lf 11658630518499585720348) (lf 62129454243941) (lf 12482723847)) (node (lf 55528088969251) (lf 117111478853765) (lf 8121147479) (lf 94569274638376))))) (node (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 1026930679425286276) (lf 2039929)) (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 4228259887) (lf 48933972254741) (lf 3359011)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (lf 65424633159703) (lf 14967070875) (lf 3490133)) (node (lf 10478020867438799912972) (lf 35738356244511) (lf 62129454243913) (lf 13422362631))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 44535120437257) (lf 17114579134)) (node (node (lf 3288604689) (lf 116561118134336) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 48934106488855) (lf 3457325)) (node (node (lf 118207768879251) (lf 16644833400) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974313) (lf 140202833862875) (lf 3457381)) (node (lf 12819095703) (lf 105015911309487) (lf 13355992209000575549482) (lf 1106032))) (node (node (node (lf 40133852209157) (lf 105565196386356) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 3482023)) (node (node (lf 10403111059) (lf 1835203) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 66526426882121) (lf 3440955)) (node (lf 48930482233365) (lf 136902151184553) (lf 6778806307) (lf 3359091)) (node (lf 106113677910169) (lf 11806492703664705503264) (lf 140203773485231) (lf 116558433779736))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 123709085524113) (lf 3178773)) (node (node (lf 29139004465157) (lf 126457259802696) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 136903762043033) (lf 3342663)) (node (lf 32437673631771) (lf 104466155389082) (lf 108203214782563847118798918) (lf 10201653272)) (node (lf 2617548835) (lf 1728707) (lf 974899) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 13892911144) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 98530627489893313900199942) (lf 1693423836756623448)) (node (node (lf 1187975) (lf 117660227125306) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 1531270608053633044) (lf 3309863)) (node (node (lf 7822122132367603810436) (lf 14227996756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512780695877238806) (lf 15101288605) (lf 3473751)) (node (lf 4228128799) (lf 34638576148511) (lf 57731273269289) (lf 1695879))) (node (node (node (lf 13221666949) (lf 11543371820) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 99135754527527676485877768) (lf 211114890494016)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (lf 62125695688745) (lf 103367511432038939215052822) (lf 3391797)) (node (node (lf 100615985488019) (lf 136354743648356) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719513) (lf 140202699579551) (lf 3408231)) (node (lf 18144022470681) (lf 140200551866527) (lf 16040943843) (lf 2080903))) (node (node (node (lf 40134926082057) (lf 12080242740) (lf 40134926082057) (lf 40134926082057)) (lf 101166882300070) (lf 5436448837) (lf 3178761)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 48933972287513) (lf 3277119)) (node (lf 10330573015638421454856) (lf 9150449853405433594008) (lf 15369789603) (lf 3424633)) (node (lf 106113677893785) (lf 869299194036617376) (lf 70926084202545) (lf 126454038577176))) (node (node (node (lf 1155085) (lf 13893025846) (lf 1155085) (lf 1155085)) (lf 1053944579064430763) (lf 6107603027) (lf 3408153)) (node (node (lf 83418980732527781374738436) (lf 14227767375) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125476) (lf 119311307448473) (lf 3490121)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 108203214782563297027211302) (lf 11275395112)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 811091) (lf 117658213859356)))) (node (node (node (node (lf 1597603) (lf 125355600674856) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 2039992)) (node (node (lf 1433735) (lf 12483166266) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 119311307530389) (lf 3424553)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 15101239453) (lf 3244383)) (node (lf 6375858207) (lf 106115691405487) (lf 66527500738633) (lf 14362402902))) (node (node (node (lf 319495) (lf 15033794604) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 7969930299079227113608) (lf 3227907)) (node (node (lf 14027071633) (lf 13423370312) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 999917878962176150) (lf 3522869)) (node (node (lf 7895918115861830975622) (lf 17047535718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297241) (lf 15101321377) (lf 3211631)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 1925293) (lf 98966247473176))) (node (node (node (lf 92918464454789) (lf 15033860148) (lf 92918464454789) (lf 92918464454789)) (lf 101166882300040) (lf 778319) (lf 3178765)) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (lf 864788446912544912) (lf 119311441764553) (lf 3440961)) (node (lf 119307817394327) (lf 1531963) (lf 8634112179769926238370) (lf 3539321)) (node (lf 123708011454621) (lf 869299194036617376) (lf 13577380161132323209264) (lf 92369446043676))) (node (node (node (lf 9887797112474236461060) (lf 125356540198966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068316686594672508940) (lf 14698586323) (lf 3277083)) (node (node (lf 99516339626131) (lf 15301640271) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 136904298930329) (lf 3244363)) (node (lf 120409073885339) (lf 35738221977629) (lf 127008761233574) (lf 12080701492)) (node (lf 124256223805603) (lf 97926090784102505085681668) (lf 1859795) (lf 10469900316)))) (node (node (node (node (lf 2483101701) (lf 17047027752) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 44535120453701) (lf 8255135803)) (node (node (lf 3288473613) (lf 13087801408) (lf 3288473613) (lf 3288473613)) (lf 12819226791) (lf 14564368533) (lf 3244331)) (node (node (lf 47832447049751) (lf 17047404630) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 1826911) (lf 3514795)) (node (lf 14966595743) (lf 106115691372703) (lf 66528037642281) (lf 15301927012))) (node (node (node (lf 1368199) (lf 136350985551916) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 972891882211803272) (lf 3326211)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 1777753) (lf 3473719)) (node (lf 48929945346069) (lf 101716973658265) (lf 1013431976446263456) (lf 3441009)) (node (lf 10625612834976808763408) (lf 11806208975238779502624) (lf 62129856929839) (lf 10201096216))) (node (node (node (lf 110512261111941) (lf 136351522422836) (lf 110512261111941) (lf 110512261111941)) (lf 58827831877675) (lf 1827023) (lf 3244303)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 136904298930391) (lf 3227973)) (node (lf 7969822186296669536392) (lf 104466155389082) (lf 13134550210374361710628) (lf 3383707)) (node (lf 123708011454609) (lf 680003) (lf 13577380161131920359472) (lf 102265050841116))) (node (node (node (lf 95118293049477) (lf 17047142454) (lf 95118293049477) (lf 95118293049477)) (lf 96768634470540) (lf 14698569875) (lf 3178785)) (node (node (lf 117108525703317) (lf 16643981391) (lf 117108525703317) (lf 117108525703317)) (lf 12349513876) (lf 12765696389844703002650) (lf 3244369)) (node (lf 18143888236565) (lf 11658630518499585654812) (lf 66527500755045) (lf 12483354682)) (node (lf 29140078338083) (lf 125907571875973) (lf 8121147447) (lf 98967321215016))))) (node (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 1026937276495052932) (lf 70926621139033)) (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 7449485359) (lf 1531272257522516036) (lf 3178789)) (node (node (lf 117110136348821) (lf 15034122324) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 14698569883) (lf 3539285)) (node (lf 10537361557) (lf 35738356211759) (lf 62129454243881) (lf 13422878792))) (node (node (node (lf 13221568645) (lf 11543273516) (lf 13221568645) (lf 13221568645)) (lf 88859811120685952352403462) (lf 99135754527527676485877828) (lf 140203706269886)) (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (lf 26941189365801) (lf 103367511432038939215151174) (lf 3522861)) (node (node (lf 100615985504407) (lf 2080992) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 140202833862871) (lf 3506533)) (node (lf 14966579351) (lf 105015911309471) (lf 1958123) (lf 16643981319))) (node (node (node (lf 22541666230281) (lf 12080144436) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331913224) (lf 1794243) (lf 3514795)) (node (node (lf 14161207443) (lf 15301640259) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 48934106505241) (lf 3244349)) (node (lf 48930482233353) (lf 136902151184537) (lf 6913024035) (lf 3252619)) (node (lf 123705863954585) (lf 11806492703664571285536) (lf 140203773452463) (lf 117657945423896))) (node (node (node (lf 7379382255801213173892) (lf 13087719478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 123159329751240) (lf 3211543)) (node (node (lf 46731190509573) (lf 13422690376) (lf 46731190509573) (lf 46731190509573)) (lf 1482805) (lf 136904298930389) (lf 3375433)) (node (lf 32437539397651) (lf 35738222026805) (lf 108203214782563847118798886) (lf 10469212167)) (node (lf 2885984291) (lf 1859779) (lf 1007715) (lf 10469629980)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 98531217785703672605851654) (lf 1693419988264484952)) (node (node (lf 1302673) (lf 15033909306) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 1531272257522401300) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 136353669906516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512784544503480342) (lf 1794261) (lf 3490135)) (node (lf 6375612447) (lf 11732417495893935505438) (lf 66528037642341) (lf 14227767303))) (node (node (node (lf 882786900221427845) (lf 13892943916) (lf 882786900221427845) (lf 882786900221427845)) (lf 127005338443943) (lf 99135754527527676485861384) (lf 3162371)) (node (node (lf 11879456905) (lf 12885819456) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 103367511432038389123694614) (lf 3424565)) (node (node (lf 118209782145171) (lf 17047519332) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184567) (lf 8265145767599913156766) (lf 3457383)) (node (lf 35736342749213) (lf 140200551833775) (lf 16040943787) (lf 85772107743256))) (node (node (node (lf 79791760533807327459983364) (lf 13893009460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96768366002312) (lf 5167947789) (lf 3211529)) (node (node (lf 29138736029715) (lf 917571) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 66526426865689) (lf 3350935)) (node (lf 10330573015638421438472) (lf 9150418326558640242840) (lf 15772475619) (lf 3449251)) (node (lf 123705863938201) (lf 106115624272048) (lf 70926084153393) (lf 10201464856))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064422562) (lf 5704933395) (lf 3424537)) (node (node (lf 86321931657363) (lf 14228774996) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125460) (lf 136903762026649) (lf 3539273)) (node (lf 87421711769747) (lf 33539064504349) (lf 131407143297191) (lf 11543085063)) (node (lf 11476983971) (lf 55530236715013) (lf 811059) (lf 15033663516)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 8486430125394151096454) (lf 16711876792)) (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 14295916741) (lf 3457321)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 1843357) (lf 3277151)) (node (lf 10805829787) (lf 106115691405471) (lf 66527500738601) (lf 1835015))) (node (node (node (lf 581639) (lf 125355869110316) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 936859236700815496) (lf 3252619)) (node (node (lf 14027202705) (lf 647235) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 972895731106496662) (lf 3359031)) (node (node (lf 7896026205551422750854) (lf 16643981424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288703145) (lf 123710025113761) (lf 3285391)) (node (lf 35736342732817) (lf 1581121) (lf 1876141) (lf 100065759117336))) (node (node (node (lf 110510650499205) (lf 125356405981236) (lf 110510650499205) (lf 110510650499205)) (lf 1400875) (lf 909391) (lf 3244301)) (node (node (lf 46732801122323) (lf 2080835) (lf 46732801122323) (lf 46732801122323)) (lf 864788446778294416) (lf 136903762043093) (lf 3473729)) (node (lf 6789122479188201341064) (lf 94902964506261946789871642) (lf 1876069) (lf 3187075)) (node (lf 106113677861009) (lf 106115221553312) (lf 13577312605488242360368) (lf 94568469331996))) (node (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11068316686594672459788) (lf 14295916691) (lf 3391773)) (node (node (lf 117110136283283) (lf 15435874383) (lf 117110136283283) (lf 117110136283283)) (lf 12349513876) (lf 136903761928345) (lf 3342667)) (node (lf 102815008776339) (lf 35738221912093) (lf 130857387475110) (lf 12214255623)) (node (lf 24741763391523) (lf 97926681115943859833552900) (lf 1851602) (lf 136349911810076)))) (node (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 48933166964805) (lf 140203773386943)) (node (node (lf 2214731785) (lf 109964048269376) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 14295802005) (lf 3309867)) (node (node (lf 84022336846697872777953286) (lf 15302656100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 12913148743045081579550) (lf 3375461)) (node (lf 10671579287) (lf 140200686117047) (lf 62129453998121) (lf 15435874311))) (node (node (node (lf 1630343) (lf 17047060524) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 647245) (lf 3350935)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 48934106603593) (lf 3506487)) (node (lf 48930482233367) (lf 136901614280873) (lf 1859683) (lf 3457393)) (node (lf 88521357631641) (lf 11806492703664705601584) (lf 62129856897071) (lf 13087473688))) (node (node (node (lf 92919001391241) (lf 17047126068) (lf 92919001391241) (lf 92919001391241)) (lf 10994736874783114616866) (lf 1958095) (lf 3260687)) (node (node (lf 29138736029701) (lf 117661166649416) (lf 29138736029701) (lf 29138736029701)) (lf 3557187603) (lf 123709622509721) (lf 3342661)) (node (lf 7969822190145161576584) (lf 12752216234) (lf 1603338648727093284) (lf 3277185)) (node (lf 8265006124671624773784) (lf 811075) (lf 1007735) (lf 105563585773596))) (node (node (node (lf 94568470151309) (lf 105565599039546) (lf 94568470151309) (lf 94568470151309)) (lf 1433647) (lf 8043744303020015894674) (lf 3211553)) (node (node (lf 99516071190661) (lf 16644694136) (lf 99516071190661) (lf 99516071190661)) (lf 1482900) (lf 1827035) (lf 3375445)) (node (lf 18143888187405) (lf 1564735) (lf 57731273498697) (lf 12885426183)) (node (lf 55528894275619) (lf 125908377182341) (lf 7986798679) (lf 100066832859176))))) (node (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 1630279) (lf 13872528070710259417176)) (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 3154468903) (lf 1531272257522515988) (lf 3211559)) (node (node (lf 117110136283269) (lf 125358553464916) (lf 117110136283269) (lf 117110136283269)) (lf 11437512784544503578662) (lf 15101288661) (lf 3359063)) (node (lf 720662262378037388) (lf 35738356211743) (lf 66527500755017) (lf 647175))) (node (node (node (lf 10000375941) (lf 13087637548) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 99135164195684672269221896) (lf 140203706269886)) (node (node (lf 5436219409) (lf 15033958464) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 103367511432038939215151126) (lf 3309873)) (node (node (lf 118208171548823) (lf 126459138850916) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297269) (lf 140202833862815) (lf 3539301)) (node (lf 14966841503) (lf 140200551866551) (lf 1925347) (lf 16644104312))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824393) (lf 1925339) (lf 3547567)) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 66526426882073) (lf 3309885)) (node (lf 10330573015638421454868) (lf 136901614182553) (lf 15504023779) (lf 3375481)) (node (lf 123708011454623) (lf 106115691389105) (lf 1076488969238724782) (lf 15033630744))) (node (node (node (lf 7379454313395251101828) (lf 109963377180726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167038635) (lf 1728595) (lf 3277079)) (node (node (lf 46732801187861) (lf 136352864600136) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 123709622493337) (lf 3408201)) (node (lf 50029725442067) (lf 35738222026797) (lf 108203214755541699262988326) (lf 10470088732)) (node (lf 6644080675) (lf 1613893) (lf 1007699) (lf 13892812828)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 98531217821735768159698950) (lf 1693423836756508760)) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 14564368595) (lf 3375401)) (node (node (lf 1237015) (lf 17047388244) (lf 1237015) (lf 1237015)) (lf 105015777091751) (lf 1794205) (lf 3539287)) (node (lf 4228112407) (lf 11732412989545260630046) (lf 62129454227529) (lf 14228185172))) (node (node (node (lf 73735) (lf 116559775957036) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 114912455614601) (lf 3187075)) (node (node (lf 14026940553) (lf 136352327729216) (lf 14026940553) (lf 14026940553)) (lf 35737416605737) (lf 122610110881991) (lf 3473717)) (node (node (lf 118209782210711) (lf 15435956326) (lf 118209782210711) (lf 118209782210711)) (lf 101717107875993) (lf 15101321433) (lf 3539303)) (node (lf 35736342749209) (lf 140200551833759) (lf 1925349) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101166412513416) (lf 663631) (lf 3227913)) (node (node (lf 46730922074131) (lf 1597552) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 66526426767385) (lf 3375425)) (node (lf 119307280507029) (lf 9150449853405433495704) (lf 15504007331) (lf 3473785)) (node (lf 106113677893777) (lf 106115624272032) (lf 70926083956785) (lf 136349643374616))) (node (node (node (lf 24740957888517) (lf 117659958689846) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 5839151123) (lf 3490073)) (node (node (lf 99516071190675) (lf 14362001487) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 136904298930377) (lf 3162443)) (node (lf 102815008792731) (lf 33539064438813) (lf 130857387704518) (lf 11543830572)) (node (lf 15235080355) (lf 55531042086981) (lf 679987) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 11275206696) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 8486466157489704943750) (lf 16711876792)) (node (node (lf 927837191354318982) (lf 17047175226) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 14295916693) (lf 3522857)) (node (node (lf 47832447000599) (lf 14362214486) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168998) (lf 1745053) (lf 3318163)) (node (lf 10805829783) (lf 140200686117051) (lf 57731139051561) (lf 1835143))) (node (node (node (lf 1122439) (lf 126455380754476) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 972888033719779464) (lf 3260675)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 999917878962077846) (lf 3408183)) (node (node (lf 1253401) (lf 2080880) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 15101272225) (lf 3342703)) (node (lf 35736342700049) (lf 35738221944865) (lf 15705342124) (lf 102264782405656))) (node (node (node (lf 92919001325701) (lf 126455917625396) (lf 92919001325701) (lf 92919001325701)) (lf 32438747504683) (lf 1712335) (lf 3162383)) (node (node (lf 15944596496389) (lf 2080963) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 119311441764505) (lf 3522881)) (node (lf 7969714099905612644488) (lf 94905178124558541550665770) (lf 1603338648727339076) (lf 3219847)) (node (lf 123705863905425) (lf 565315) (lf 13577380161132323012656) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 12214730806) (lf 86321394720901) (lf 86321394720901)) (lf 11879686315) (lf 14698602707) (lf 3490077)) (node (node (lf 86321931657349) (lf 917583) (lf 86321931657349) (lf 86321931657349)) (lf 1507509) (lf 8265118743802991411352) (lf 3178833)) (node (lf 981871590655615122) (lf 33538661785629) (lf 1071983720075411622) (lf 12214919222)) (node (lf 29139809902627) (lf 125908377215173) (lf 8121147495) (lf 17046929436)))) (node (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 40136939708425) (lf 17114710238)) (node (node (lf 3288473609) (lf 12885549120) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 972894631594852500) (lf 3391789)) (node (node (lf 84023517438318590189256710) (lf 15436873830) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 1576312102422429726) (lf 3391845)) (node (lf 12819095707) (lf 140200686117039) (lf 66527500509225) (lf 15436144742))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 745551) (lf 3416479)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 66526426882133) (lf 3522871)) (node (lf 48929945346057) (lf 136901614280857) (lf 6913040483) (lf 3482023)) (node (lf 106113677910173) (lf 11806492703664705601568) (lf 13503516619794991923246) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318609451) (lf 1712209) (lf 3293455)) (node (node (lf 46730922074117) (lf 15034024008) (lf 46730922074117) (lf 46730922074117)) (lf 3959873587) (lf 136903762043081) (lf 3211591)) (node (lf 7969822190145161560200) (lf 12752216218) (lf 15369781444) (lf 3342721)) (node (lf 8265006124671490523280) (lf 1614019) (lf 974947) (lf 10469531676))) (node (node (node (lf 94568470126724) (lf 12482797626) (lf 94568470126724) (lf 94568470126724)) (lf 3288719403) (lf 1744981) (lf 3244321)) (node (node (lf 117108257235077) (lf 2080847) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 1794259) (lf 3391829)) (node (lf 33537319477269) (lf 35738356244535) (lf 57731273498665) (lf 12886007872)) (node (lf 29140078370853) (lf 1026937276696404162) (lf 7986798647) (lf 102265856147496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21da49dc2b70779 0x24ba49ec8730b1a 0x24a249fc58d0af6 0x250649f89270b02) (w 0x250e48884c311bd 0x251625385ef0611 0x251e10f85bd0ac9 0x25a4a4c33b05ed)) (q (w 0x1aaa0e0c1d10382 0x252e3a481d18eb2 0x192408d86b50611 0x25363ac87488c93) (w 0x1bca320c6410d59 0x422186330e8a 0x253e06582fc8d5b 0x1bfa4a8c5090891))) (q (q (w 0x255636889538eb2 0x11224abc10f0611 0x191c36b49598a1a 0x257616b82ec92b7) (w 0x1c8a4afc4770971 0x258e35789618e7e 0x18d431949658ab2 0x1d5c32c46338002)) (q (w 0x18d600080890c62 0x1d2c4b3c74d0da5 0x1ad24b5c3bf12d3 0x25be367896d8eb6) (w 0x1c74394c75b0e51 0x25ce19e861292e3 0x184a23dc47b0be9 0x25b43a34975864e)))) (q (q (q (w 0x25e6276861492ef 0x1914381497b8666 0x25f610382ea8e07 0x12224aac955090d) (w 0x191c3a9497f87ce 0x260e359860d1303 0x26160e381db012d 0xbaa4c3c20d05d5)) (q (w 0x18f4330498983fe 0x1986371863d8112 0x17fc2b285ed0615 0x263608282fc9317) (w 0x13c32b87550c95 0x1d0c2f8464b8112 0x1d0e0eb80968be3 0x1ac24c7c4bf11b9))) (q (q (w 0x1d6433549918e06 0x524355c6ab1327 0x265e23884b0932b 0x11224ccc6470d65) (w 0x86c2b2450b8a16 0x267622f85d49337 0xf1235cc74d0d71 0x1ca43a3499f8366)) (q (w 0x268e2a385709343 0x1afa4d2c74d0e95 0x11c425a46bf8c8e 0x25662d98958934f) (w 0xc5c18d81a30265 0x19643ab86f09353 0x19a24d5c0890886 0x1ad60a386b50eb6))))) (q (q (q (q (w 0x17d24d6c1a102ed 0x25b434749af8aa2 0x26ce19386149363 0x26d619b833b1001) (w 0x26de440877b0029 0x322390c74d0e41 0x23b404b49b988ea 0x160430449bb8f1e)) (q (w 0xd1c1a088ae937b 0x270625f860a937f 0x22ec00a49c38c52 0xcec1a088429177) (w 0x271e4a98748938b 0x1d5c34c49c98912 0x272e1b983ba8d33 0x273627580f102b5))) (q (q (w 0xba44e7c1d10da1 0x1832174c3731396 0x3bc17c49cb8e92 0x1a7e3ac869e93a3) (w 0x18224e9c4110ae5 0xf0a36bc6d71302 0x18a4304898192d2 0x11a424449d58b1a)) (q (w 0x55a4ecc4bf13af 0x1d6438f49db83b2 0x277e163809693bb 0x1a8a4a6c94d0e3d) (w 0x191c33c46a38e7e 0x278627a86168cf3 0xc524f1c6430d5d 0x66404b49e58732)))) (q (q (q (w 0x27924f4c29313cf 0x1cfc38049eb8456 0xe5404b49ed8e46 0x27be4b1855a872b) (w 0x541ef83e1086d 0x27ce1ce862093e3 0x27d629f857b0ab5 0xbba4fbc2d705dd)) (q (w 0x89c18d49f99332 0x27f61fb855e93f7 0x159a36bc6d70789 0x25a41e249ff92e2) (w 0x280e20884b49403 0x1824502c6430e9d 0x13cc30b47238e46 0x2826117824e940f))) (q (q (w 0xbca505c3af0631 0x1d6433a4a0d939e 0x283e4a589f68ceb 0x252c3044a118c12) (w 0x28462fd8a109427 0x122250ac525096d 0x8ac04b4a179322 0x286e1c883189433)) (q (w 0x28761cf83a1012d 0xd944104a1f879e 0x18a44904a2186e2 0x289639189f49447) (w 0xf024acc9590fa9 0xe8c18a43c186fa 0xe9c18c4a278456 0xe4e1c983949453)))))) (q (q (q (q (q (w 0xd821cac3a50631 0x14943114a2b84ca 0xea41d58096945b 0x217c1b5881e945f) (w 0x28ce500860a9463 0xd72322c6450ced 0x1bc422146778746 0x28d620884b88de3)) (q (w 0xd7a33bc2630ced 0x19dc04b816f074a 0x28de23384b2874b 0x94251cc1d907a9) (w 0x229a51dc29d052a 0x24aa51ec1cb039a 0x183a51fc85b040e 0x258c1754a418b3e))) (q (q (w 0x1222522c55b1487 0x132c523c2ed0bde 0x11a42534a4981c2 0x77404681de9497) (w 0x77e3ab863083bb 0xbaa526c53f0ab1 0x280a527c2d906ca 0x1bbc2214a518252)) (q (w 0xa5404b462f8c5e 0x10444cb46ef8162 0x133c26687e30fd2 0x13243f14a538976) (w 0x11c42088a558fd2 0x1eb409484b3096e 0x188a529c4bb14a6 0x18a43ee8a57873a)))) (q (q (q (w 0x1f642928a530c1e 0x17e42fd87f10fd6 0x2952529c7f70bee 0x76c29d84630a22) (w 0x188c14f83a1012e 0x1fcc31487dd0c3e 0x12ec3f387670a4a 0xe7c3104a558fda)) (q (w 0x296e28887e894b3 0x29543f587ed097e 0x1fb252ac60d0c12 0x29543fb4a5b94b6) (w 0x295452987f294ab 0xfe421b4a538fda 0x3fc24f4a5580b2 0x297e0d483be94bb))) (q (q (w 0x27f2530c125012d 0x11dc2584a638a8e 0x1f844a84a658a42 0x29a63f68a678fce) (w 0x16343f785af12a1 0x1fb43f387e10fe6 0xff42af495194a6 0x29ae23885f494a7)) (q (w 0x151c2af4a6d8a8e 0x18b43aa866294df 0x25a075c00101d6 0x66e0cd86638162) (w 0x1b2e32e87350d95 0xf4a1c7c089071e 0x29c60ea82cf0682 0x1122539c50102ed))))) (q (q (q (q (w 0xe441af4a758b52 0x1c1e3ad870694ef 0xbaa53cc0e105e5 0x162c1204a7b9296) (w 0x86c11f4a7d8436 0x252c1764a7f8afe 0x17fc10d83069503 0x274e2a389d29507)) (q (w 0xc6a542c4cf0c1d 0x7143a14a878252 0x157c01284008e87 0x2622544ca53049e) (w 0x2a361b58a8b85b2 0x19b2547c4e30c21 0xfec2af4a9192ce 0x19be38d866e9527))) (q (q (w 0x183c0a38a958ea2 0x8641c48306952f 0x2a6e1b383bc9533 0x183a54ec2010489) (w 0x89c18b4a9f9502 0x24cc528887a9543 0x922551c5f70bf6 0x2a04305415182a2)) (q (w 0x2a9631489369503 0x161c3064aa79162 0x2aae2fb84c91553 0x1222556c37f1161) (w 0xcbc18c4aaf81c2 0x17dc4994ab18252 0x183c4a58a4e9567 0x2ade1998a06956b)))) (q (q (q (w 0x2ae6265804b0299 0x185255dc4ef0c21 0xdf418b4abd89c6 0x2b060948318957f) (w 0x2492561c4f30c21 0xfac4eb4ac589e6 0x2b2627987d0958f 0x2b2e2ad85eb0911)) (q (w 0x1572566c4f50c21 0x2492567c3eb0b1e 0x2b46474861109de 0x155a569c1290969) (w 0x27743484ad58a7e 0x264e4c986fe95af 0x1c7e37f871f1595 0x21ea379c6f30885))) (q (q (w 0x27b42444ad98bf6 0x18342ef85e10ab6 0x18fe38f863f0e92 0x184238fc9670d25) (w 0xcd417b49678976 0x1a4e3a6869295b7 0x11a430689c7090d 0xce43094add8bf2)) (q (w 0x2806500860e95bf 0x1832570c22f062d 0x25cc49c4ae392ee 0x2b9e3148a0095cb) (w 0x22437b87550cad 0x190e32186948def 0x1842502ca050d29 0x41417c4ae989be))))))) (q (q (q (q (q (q (w 0x2bae53d860c820b 0x25e24b1c96305e1 0x13b43084aed868e 0x196632c808895df) (w 0x19c2573c2b715cd 0x252c30746478c8e 0x1d34336467185de 0xb3416280968cdb)) (q (w 0x2bce204856695e3 0x2bd608b86010611 0x1a5257bc4db0c29 0x278e53c869593c6) (w 0x2b5257cc5ef090d 0x81c4fb4ad587d6 0x44c088863495f7 0x2bfe2f3848695fb))) (q (q (w 0xb7c1dd896f15e9 0x18c21b4b0186fe 0x2c164f685569607 0x11a425e83eb0912) (w 0x2c26070814c960f 0x182a585c37d063d 0xa6c4f3496b92d6 0xc2a4f3c31b0632)) (q (w 0xd941764b0d85ae 0xce430b4b0f85b2 0x53435582ec8c2f 0x29fc56b85589623) (w 0xc62589c53f0afe 0x16441224b15864e 0x1bd42214b17840e 0x1fdc1b988b08887)))) (q (q (q (w 0x39c57c8a808deb 0x182c3a487590dfe 0xbb44c884869633 0x2c76394868e9637) (w 0x21ea58fc2c90799 0x27aa590c91b0c02 0x13fc53a49eb8652 0x1c1c3724a7587c6)) (q (w 0x17d2591c425094a 0x271c2424b258a9e 0x193e3a2864e938f 0x1cea593c1110291) (w 0x181a3a5c74b0e9a 0x1b6a3a6c5f90b1a 0x18412846db8e8a 0x2cae13281f29653))) (q (q (w 0x25a596c5ad04d1 0x178458d4b2f8ef6 0x16c1274b318bc6 0x2cd62cd86089667) (w 0x2cde11685c50ae1 0x2da59cc4690951 0x1c1c3a34b3b80ba 0x2cfe50e8622967b)) (q (w 0x14ea5a0c12902b9 0xebc04b4b4388c6 0xb3c4ef4b45875a 0x2d1e16b898893bf) (w 0x2d2610681ff1025 0x2cfa5a5c4bf1225 0x2cfe292853b08c6 0x2d361cd8399012d))))) (q (q (q (q (w 0x2d3e27f84fd0961 0xc6418b81251431 0x2d4606581589433 0x156a5a9c469090d) (w 0x8fa5aac5eb0902 0x182a5abc2ef0d2a 0x2d6623484bf138e 0x17ec2ca820715d5)) (q (w 0xd041ea4b5b85ae 0x2cfe26c8b3e96bb 0x142e440850b0fb5 0x1012440c39707a1) (w 0x1e40c3440587be 0x17e42fd886e96bf 0x2d8e280835e96c3 0x2a0a5b2c4bf1221))) (q (q (w 0x81c41a4b6785ae 0x2dae26687c696d3 0x22232ec7350cb9 0x12da365c38d0d96) (w 0x2cfc4454b6d8822 0x17043104b3f8ef6 0x195c3aa867a96df 0x2dc626488de8cf7)) (q (w 0x183233dc67b0111 0x16943104b738b26 0x17dc2c0860696eb 0x2de6103892896ef) (w 0x1f225bdc59b153d 0xd725bec7af040e 0x169430f4b7f84ce 0x2e0e031815e9703)))) (q (q (q (w 0xc52597c887165d 0x12da5c2c0390076 0x4840864b878252 0xe401d831e821b) (w 0x1bfc57c82ec9713 0x1d2436c87590d66 0x13f431146b38ea6 0x1d6609783188dff)) (q (w 0x2be625f84cd0f89 0x2cec0af802700fd 0xf9c242402780ba 0x2cee132835c80ff) (w 0x18322f8c75b0be1 0x17b41774b8b8b3e 0x1d543424b8d8ab2 0x84e00082130c5a))) (q (q (w 0x7ca316c5ed0ab1 0x2c44f446858a96 0x1b063ad86c093d3 0x2e3e3a789610ab9) (w 0x2e462ca859b1251 0x9225c9c21b0481 0x18c40004b9580a6 0x2e5e2cd89208c63)) (q (w 0x77e00081df0cc9 0x199c32ec65d0111 0x2c0e2088b029733 0x2e6e2348117094d) (w 0x21da5cec39d07a5 0x15925cfc8670b32 0xa645964ba18a7e 0x1a601b8068965b)))))) (q (q (q (q (q (w 0x104a20ac3e10829 0xf8420b441387c2 0x14b622d852c882f 0x17222a9c3e50aa5) (w 0xf7c20145c988ba 0xffe1ef83fe8807 0x241223ec3e308f9 0xec11c4b6596ca)) (q (w 0x8d601d82348473 0x8da2e3c45d0b8d 0xe409842378076 0x4d601c81348263) (w 0x1192099c0390265 0xdc032445788ae 0x19e01b806680cb 0x66a200c3df0801))) (q (q (w 0x1174377419b88b6 0x1bbe1d3862688cb 0x118208fc031023d 0xd42054461889e) (w 0x103601a840c8817 0x132207c035081d 0xbc027404d805e 0xfce1eb83f2809f)) (q (w 0x147a1fac3d707e9 0x114c28e451f88a6 0x16fe22a85be8a3b 0x472111c0330445) (w 0xcc110411d8062 0x89601982248443 0x29525d1c57b1499 0x221c2854a5589d6)))) (q (q (q (w 0x251e2ff89468a17 0x270a5d2c34513c1 0x133458449c38bf2 0x2e6e2608b9a9613) (w 0x2b72325c02f0c95 0x1f844ac4add897e 0x2a260048a8892b3 0x286257ec03115f9)) (q (w 0x18ec0004a19865e 0x18de31b80008c77 0x222000c6390001 0x195c04446398cb6) (w 0x22632f80888caf 0x13ea0f5c68303d5 0x1cc42d144fb8e22 0x7ae3ad81ea8b47))) (q (q (w 0x1cb232dc73f0dd1 0x1cfc39e465f8e7e 0x168e39f85a28d07 0x1c32374c71b0dd5) (w 0x1b6435246eb8e36 0x1a5e36c86968d4b 0x18c232bc7550cad 0x1d5c37846318eae)) (q (w 0x1b863a286e08db3 0x18da344c7450d11 0x1c5c32846378e6a 0x638b80008ca3) (w 0x1a32044c7170111 0x1b3431d468d8d9a 0xf961f280148c77 0x521efc3df0029))))) (q (q (q (q (w 0xf8400a43e387c6 0x1116222801487c3 0x52366c8b70029 0x209c00a46f19166) (w 0x1c4640280148e1b 0x5238bc8d70029 0x1f8400a471b918e 0x1cc646580148e5b)) (q (w 0x5239ac8bf0029 0x226c00a473d908e 0x1d1643280148e7f 0x523aac8d30029) (w 0x230c00a47578f7a 0x5646780148eb7 0x1122008c0110891 0x4c22440098012))) (q (q (w 0x11263c084488027 0x1032205c3d90815 0xf64207440d87b2 0x102e228840a881f) (w 0x103a206c4510819 0x116420a440f88a2 0x104e22c8412882b 0xf8220bc459082d)) (q (w 0x1e2436643e1807a 0x11263c5844888b3 0x1c32366c7850de1 0x1dac38846f18ede) (w 0x1c463d587168e1b 0x1cb238bc79b0e35 0x1e7c398471b8ece 0x1cc63c987348e5b)))) (q (q (q (w 0x1cf239ac78f1175 0x1dfc39f473d8ee6 0x1d163bb87448e7f 0x1d5a3aac7a70ea9) (w 0x1e5c3ad47578ec6 0x563d180148eb7 0x2a8a3b3c6011735 0x1f9c4ac476f89c2)) (q (w 0x1e164438b3e8f03 0x243c4c0110e69 0x1e2e476826504ce 0xc223c7c2d7060d) (w 0x81c3f747bd85ae 0x14041b047e18fa6 0x25c0b7835a900b 0xd6e16282cd0726))) (q (q (w 0xd72413c053016d 0x8c43884847874e 0xb7431948659566 0xe9c1b1489b85b6) (w 0x15262a485f486c7 0x22ce3e384cf11bd 0x22de3e884cf11d1 0xbb445dc1d10d6d)) (q (w 0x1f1a45fc2d70f7a 0x1cc2461c911098e 0x42463c757098e 0x49418c48cb96fe) (w 0xe4419583cb15e2 0x233e16582488797 0x4941d1809700ba 0x234e113831b062e)))))))) (q (q (q (q (q (q (q (w 0x230447887950c69 0x24742ca881091af 0x2a8e2e0856e92b3 0x241259fc2030489) (w 0x228a5cdc90309b6 0xdd44104ba795be 0x10042af4ba986d2 0x20ea5d5c5470803)) (q (w 0xd9c3ed4bad8c22 0x29325d4cba90faa 0x19842074a4d8406 0x7d4120466188a2) (w 0xa941214baf842e 0x22c25d8cafd0432 0x85c57e4bb38672 0x4c0088754976b))) (q (q (w 0xdf428d8622976f 0x1c1c5dccaf50ece 0x8645da4bbb92da 0x1e260098788976b) (w 0x2ef600980110e35 0x2efe0098011136d 0x185254dc2af1535 0x17cc2584bc18692)) (q (w 0x4400986f09787 0x2f1e08182fc978b 0x976000869d04b9 0x11dc23c801307c5) (w 0x1a7625b84b3007a 0xbb25e4c0f305f1 0x2439f4bcb81c2 0x1cf25e6c0130022)))) (q (q (q (w 0x2f3e00980110012 0x2f125e8c46d090d 0x1b413a4bc58012 0x1041204bd38562) (w 0x12c2ce824497ab 0x22ee45d82ee97af 0x2efa5dbc009176d 0x14fc2b34bbf8012)) (q (w 0x17fc10d857f17b3 0x18e4370840c97b7 0x2f7e26d87c697bb 0x16e42e94be18c22) (w 0x2f961f5855a97c7 0x17225f3c32d0c25 0x274c2b7829d0b4a 0x17225f4c4110a8e))) (q (q (w 0x2fae2b78573053a 0x2fb600780070215 0x19a25f7c0c50be9 0x443a24bf18e0e) (w 0x1d1643580130012 0x1842435c1b30fd9 0x2f40994bf389b6 0xc5c18d81a317eb)) (q (w 0x2fe62d285c697ef 0x2f3a5fdc2030ab1 0x2774373484d909a 0x14fc2bf8558979f) (w 0x2ffe32f86ae97fb 0x3006018802f0291 0x2ef25b4c1ff16d1 0x13bc4904bbd8012))))) (q (q (q (q (w 0x2f32601c61111ca 0x2f9c40f48a19142 0xe6c5784bcd9046 0xcb4602c3d5079e) (w 0x96c3178652980f 0x18be13a827100e6 0x1c0c17785ef155d 0x156c39387251332)) (q (w 0x1a440e88a8c9813 0x303627789049817 0xdf4607c5b90c41 0x1e22609c5d31823) (w 0x273c17547898012 0x305e29e8558982b 0x156260cc10f028d 0x13bc4084c1b8a82))) (q (q (w 0x4c008870c983b 0x1b62386c80b0012 0x202e60d855d07de 0x121a60fc0e1161d) (w 0x6440a34c2188d6 0xe041de4c23835e 0xe0c1df42a98552 0xf5c2444c25835e)) (q (w 0x2d4c28e4c2787b6 0x1476610865d0e2a 0x174a363c0010d8d 0x30a61558715851e) (w 0x30ae1f183e50be9 0x166c15d89810c1d 0x30be2da8928985b 0x1762618c44b0919)))) (q (q (q (w 0x52a619c44f08aa 0x159a61ac031005e 0x16ec3794c378a8a 0x16ee31886330cb2) (w 0x30e611f801b0485 0x156261dc32105ed 0x81c5c64c3d83f2 0x31062da888f187f)) (q (w 0x310e15982bb1045 0x292a622c5fb107d 0x4400a4a4b8bf2 0x23e647c80130012) (w 0x311e02281b10299 0x11823c4c8ed0f11 0x174c2ed828d0dee 0x23b61ce83168def))) (q (q (w 0xc22624c7330b7d 0x78c121438b8716 0x6dc31c4c4b848a 0xc1c5da8308989b) (w 0x7d410b823e989f 0x2a760208a9c98a3 0x17d2629cc510c66 0x25a41de4c5588ee)) (q (w 0x2abc1f3855e98af 0x316e1ce8a2c98b3 0x23cc46287991355 0x317e065897e98bb) (w 0x20ac3b688251355 0x300461389aa98c3 0x30f62a18c3c984f 0x318e22784550ba1)))))) (q (q (q (q (q (w 0x236a632c39d0631 0x6dc1e24c67899e 0xb7c54142b98572 0x31ae0fb863098d3) (w 0x254c1f882091595 0x1f7c4d54acb93ba 0x150c3194c6d8eca 0x17ac2b346f38de6)) (q (w 0xb7c089838a98df 0x2a6616f8a988717 0x31c61468285047d 0xf3c1ea82cd1439) (w 0x31d62a08bfa98e7 0x244263bc46d0911 0x60263cc8df0822 0x2d4a63dc1630356))) (q (q (w 0xaec4cf4c7d8982 0x31fe19382fa933f 0x275a640c0f305f9 0x11e450149d78982) (w 0x1c2004c83825a 0x15cc2b785c5046a 0x1bac35e4c858a8e 0x36c0d98ab88d7b)) (q (w 0x155c2f58484990f 0x15bc14e82349913 0x16e42b14c8b8ae6 0x31ce19c8c72991b) (w 0x265a647c5c30c41 0x324e2738c918a4a 0x18c264ac10105f9 0x2c4a64bc2e105c6)))) (q (q (q (w 0x269a64cc2030566 0xc9418d4c9b8252 0xc641198a60993b 0x29861958b4d062e) (w 0x327e06c836d05d9 0x35e02080d70299 0x15a4650c65f0d75 0xbb2651c21b1506)) (q (w 0x81c6044ca59426 0x2afe10a8abe9813 0xbba653c2d716ad 0x17b42f58ca9942e) (w 0x2922604c2071812 0x292636881d112a6 0x4c2583c53f160d 0xcb430a4cab8346))) (q (q (w 0x2bd435e8766995b 0x32be0b8835e8d7b 0x32a600d801d1951 0x102a658c21105dd) (w 0x1882659c6310dbe 0xbb214ec29b053a 0x199c08f4cb59322 0xc2c1838637031e)) (q (w 0x32e62a38572996f 0x17d238fc71f0485 0x323430f4cbb8a8e 0x32f615d8bd6991b) (w 0xeea65fc5111119 0xcfc5034cc18da6 0x221c2868bbe9987 0x27f62a589fc998b))))) (q (q (q (q (w 0x331e2538bf1028d 0x222a662c5b31989 0x139430a4cc98812 0x33364c981469997) (w 0x1842604c0e11811 0x1a5c5eb4ccf89ca 0x1a545eb4cd18e4e 0x33564f6848499a7)) (q (w 0x38445f4cd78aae 0x336e14f85c699b3 0x337629186230c3e 0x14242978b81177d) (w 0x337e3088897110e 0x1c22670c2b317ad 0x11a424384a512a6 0x339616783d499c7))) (q (q (w 0xe7c2e34ce7839e 0x33ae274861099d3 0xbb24bec2d712f9 0x18ec36e4ced939e) (w 0x336e2d28cda8dbb 0x33be2f785e1189d 0x158a5fec20717f9 0x15342fa4cf18e52)) (q (w 0x33d62f5856299e7 0xbe267bc10f096d 0x1ca43724cf981f2 0x129267dc4250ac6) (w 0x194c0394cfd88d2 0x2f409840738cae 0x194e25a84b1034a 0x223232bc6b50f79)))) (q (q (q (w 0x28b444b46b599be 0x33fe2a5840099bf 0xf02680c231063d 0xf9c2ab43c18352) (w 0x341608082fa9a07 0x2782569c5f315a5 0x2ec08e49e1867e 0x278e4f18cbc9a0f)) (q (w 0x9b613d85a904d9 0x1ab2684c023049d 0x81c11f4d0b8b42 0x343e15d8d0d8b22) (w 0x3022688c0b30865 0xcc43094c0987d6 0x34560cb83189a27 0xbb268bc62d05d5))) (q (q (w 0x18e4318889b019a 0x146c6464d198cb2 0x346e087831a991b 0x159a591c3eb1645) (w 0x17fc10d8a7d083e 0x347e4a984849a3b 0x155c5e7cbcf0849 0x33c06f86309a43)) (q (w 0x34962048b389a47 0x1962693c5ff022e 0x68c3114d29992e 0x12c425b84790262) (w 0x17b42b34d2b8a4a 0x1afc32f830b1a5b 0x34be2ff870f0e16 0x17ac1858ca10acd))))))) (q (q (q (q (q (q (w 0x102469784a90bde 0x34be2ff8117098a 0x18d2698c23d0291 0x2f2a699c219042e) (w 0x45c16b80e1132a 0xd0c30949958982 0x34de10a824e9a6b 0x2aac69cc9a10ad1)) (q (w 0x4945054d3b8812 0x34fe4a6860c9a7b 0x2a0c10d85ed0ac9 0x17dc2c486089a83) (w 0x1bfc674861e9a87 0x34542324ce989fa 0x35161ce83cf079a 0x176a0e5c1cb16b9))) (q (q (w 0x224a5aec09f0142 0x6fc04b4d478c52 0x35262c68892837f 0x6fa6a5c6b5112a) (w 0x81c2ae41bf839e 0x39c1f589d8839f 0x35361068aea93b3 0x18ca160c20d0581)) (q (w 0x81c1604d4f83fa 0x354606882ec8583 0x7f4108889b0c62 0x355615688929aa7) (w 0x39c6abccbf1111 0x18243a9899905da 0x22541b985ed0bbe 0x1ad444a8d490d6a)))) (q (q (q (w 0x356635a88951a8e 0x356e35a8d471129 0x13246aec5111111 0x357e35a88951402) (w 0x8bc6b0c32f150d 0x17e42fd888b10be 0x12226b1c6b5112a 0x222407383eb0992)) (q (w 0x1ad444a846708e2 0x337e1be8cde9acb 0x359e117832f062d 0x35726b4c2d710be) (w 0xef466f888b13b2 0x1d4c3a4895b12a6 0x6cc3db8d630c12 0x81c3ff8d5b1abe))) (q (q (w 0x1ad444a8593111a 0x358c3db49d986e6 0x1ad444a8609150a 0x2cbc13e863899bf) (w 0x49402e81ad036a 0xdf418d8249077e 0x1de44428d69065e 0xb5c42f822f06e6)) (q (w 0xefc0878b0a9abf 0x1edc0d984cf152e 0x226c42f822f1abe 0x1de443f82ed05ae) (w 0x1d4c4cc895b06e6 0x2a5e35a889519be 0xe1c31c82bf1125 0x1de44428d6710be))))) (q (q (q (q (w 0x1ffc141837d0f6e 0x355432c4b0b9122 0x2c2c1df81ad036a 0x34406c86330c62) (w 0x337c3a9895b152e 0x22446ad89d90546 0xdcc3bc887f110a 0x1ad444a88830b26)) (q (w 0x81c3ff821103fa 0xa14140856493b3 0x18cc44d8d50850b 0x6b40da82850c72) (w 0x1ca44ad8999077e 0xdcc30487470ea6 0x254c5234a978bee 0x13243a987491332))) (q (q (w 0xdcc55580e707d6 0x6d404d8182948f 0x1d40d681828137 0x155c1f4809b0cb2) (w 0xb7444d86310caa 0x7f4106837305da 0x27740e886750422 0x324c6644075850a)) (q (w 0x225c110888d0ace 0xb043148a97070e 0x1de443f88850cb2 0x222410881fd040e) (w 0x1d1c3948285148e 0x22542c985f70c1a 0x127a04dcd590d6a 0x10244458d6509ae)))) (q (q (q (w 0x27c216842b07ce 0x1a9c345809b014e 0x36400086310f6e 0x1ba403a80cb01a2) (w 0x18343a387510e52 0x35643bc887f110a 0x17dc10881fd0b26 0x1ad444a8a471112)) (q (w 0x324c44b400192a6 0x222c44680758f6e 0x1ad444a84c3099e 0x183400087488137) (w 0x22242fb85930136 0x635a8895148e 0x6b40da83850c71 0x18ca04dca33077a))) (q (q (w 0xb5c04d82ed01a2 0x1a2431c409b86e6 0x158c2b3828f0442 0x217c64d888b0812) (w 0x6d43db84e70136 0x28cc1de81ad0366 0x1d4c394895b1332 0x21fc442860d0e8e)) (q (w 0x225444685f70ef2 0x222a04dc3730d6a 0x26c26184cf00ea 0x2224000888d1ab6) (w 0x27642b08415148e 0x1dec10381fd0422 0x225444185931ab2 0x149444b40018d6a)))))) (q (q (q (q (q (w 0xb5c42f81290966 0x46ac896505d6 0x12ec1b98593111a 0x222c23884cf0f6e) (w 0x220c26488890986 0x183a03ac6b5112a 0x26e35a88951a8e 0x29e17980e71ab9)) (q (w 0x1d404d87531332 0x220c2c98373111a 0x600086b5112a 0x8bc12889e902bd) (w 0xb5c6b4885f065e 0x56a03ac8870ef6 0x5720cbc15f032e 0xe3a160c32f024a))) (q (q (w 0x2a5c1de43e9813e 0x18243a9895b06e6 0x3524304442d8bee 0x324232ac1d10e92) (w 0x178c30546758822 0x1b4c0e889a505da 0xcbc50446898da2 0x1ad432a88948d4f)) (q (w 0x3424086465585da 0x217c197822f0636 0x356c32a82d700ea 0x5e4172888d09e2) (w 0x32fc44480e706e6 0x15ca03ac00100c6 0x1044270822f15a6 0x17e42fd888b10be)))) (q (q (q (w 0x435a889500ea 0x13642928bc280eb 0x1044117888d0ae6 0x17ec445885f112e) (w 0x43635a88950bf2 0x191c1178c19063d 0xefc3a9885f06fa 0x2a04344860b05ae)) (q (w 0x6cc266810d1ab6 0x1ad444a80750f6e 0x2224073800106e6 0x285444b4075997e) (w 0x356c508885f0252 0x223444587b70822 0x26c25d84bf099a 0x81c17981d10e92))) (q (q (w 0x225403a87ff0b2a 0x39c00083730d6a 0x1eda000ccbf1112 0x12fc266888b1562) (w 0xdf458c86b5112a 0xb5c3ff842d10be 0xbb410381fd0422 0x18243a9899905e6)) (q (w 0xdcc3bc887f110a 0x17dc2bd80e71ab2 0x32fc44480011122 0x22546a386b5112a) (w 0x1e1444b40018d6a 0x1d2430684bf00eb 0x165407382f303a2 0x443e81d9040e))))) (q (q (q (q (w 0x357435a88950bee 0x2e74056815e8137 0x32c42f832b14c2 0x221c3bd82f312fa) (w 0x2962086c1d9040e 0x12fc6ae442d8b8a 0x17b42ef8aeb0f0a 0x43435789610ab2)) (q (w 0x1ad444a8595112e 0x443e81d9040e 0x26e04d889109e2 0x1ad444a8add00e9) (w 0x39c662888903b2 0xddc4108cc51112 0x1ad444a85950136 0x156203ac00110fa))) (q (q (w 0x1d4446409b929a 0xfac264863e80eb 0x81c2ca80e7021b 0x1956502860c8b8b) (w 0x17146ab4785847e 0x22543ff80751106 0x316c44b40758d6a 0x17e42fd888b10be)) (q (w 0x35722e2c6b5112a 0x1edc44689d9899a 0x27a635a889500ea 0xbcc1bb8c411041) (w 0x1d4c3a4899913ba 0x22342e289e90c1a 0x81c03a87b701b2 0x1ad444a87ff0b2a)))) (q (q (q (w 0x2e3203ac00110fa 0x1d244ee87531332 0x11ac1f78d0a93d3 0x121c2468bbf08da) (w 0x1de443f88850a12 0x20846628889110e 0x27a410681fd0422 0x27a63a4895301b2)) (q (w 0x28261a082c91471 0x20841bb820d014d 0x1d4c4cc80751412 0x27a2053c00110fa) (w 0x225405387b713b2 0x1ad444a8d490d6a 0x352c4ec860c814f 0x171405386b5112a))) (q (q (w 0x28e2053c00110fa 0x1d405387b70682 0x2efa053c00110fa 0x149c28486250b4a) (w 0xb1c04b8897143a 0x221c3bd80a7059e 0x603a800110fa 0x269a03ac2470629)) (q (w 0x2732053c12909ae 0x49418e42478242 0xb1c5a68097063b 0x1bca2e2c341059e) (w 0xddc6a645418a82 0x2232379c5fb05ae 0x26c30640018002 0x155a04dc5e30bda))))))))) (q (q (q (q (q (q (q (q (w 0x269e244877b8bd6 0x2b724eccd310615 0x116c30f49e981ce 0x1124615445b88ba) (w 0x2baa22ec0110012 0x1ff2508c2d70bf6 0x240844a1583fe 0x4c22e41098022)) (q (w 0xf8401c895e9473 0xd62222c4450e62 0xcdc4e84a4786de 0x2986208857494b3) (w 0x2eda0cac1950cc5 0xef2331c8fd0b5e 0x1f9c5de4a978576 0x39c06c87c28fcf))) (q (q (w 0x92c056824e95a7 0x132c2cb8c089617 0x2e760128404971b 0x2ef60ac802302b9) (w 0xc6a604c06702b9 0x148c3114c198462 0x4ce0ce81329883 0x24140cec4c11221)) (q (w 0x15e42b24c918f8e 0x15e42ac4c938a7e 0x16a41344c9b8a7e 0x33161c883cc997f) (w 0x332601b803b04a1 0x337e45182b7105d 0x342645282b71061 0x94a685c4470a31)))) (q (q (q (w 0x1845a64d3180b6 0x3326664831704a2 0xc6a061c0c30265 0xfec21a4133845e) (w 0x31bc254405b80b6 0xb2c0298252886b 0x351e2d585f498df 0x352611583ad062d)) (q (w 0x352e1258b0b05a5 0x353601c803b0635 0x14b26aac403093d 0x355e310861f034e) (w 0x326a257c4af0c3d 0x1c924b1c20d12c6 0x9412446eb8dd6 0x336e66d861e804b))) (q (q (w 0xe9c3104d598c46 0x25c64b885629ab7 0x357618d81a3062d 0x2bce2be853f15e5) (w 0x6fa5ecc57d17b1 0x357e1e683cf058e 0xc6264dc20d1935 0xc5a6b1ca770186)) (q (w 0x93a1d1c22b0746 0x25a032cb0b00ca 0x104a3accb4d0eb2 0x16945f54413807a) (w 0x26a26b2c5470ade 0xe446b149a99a9a 0x17ac4bf855e9ac7 0x339c5a6497f8a7a))))) (q (q (q (q (w 0x8bc6644ce79abe 0xb3c16387589993 0xe4418b47599992 0x357e1f584889993) (w 0x12a26b3c22f1971 0x33d6383872919ea 0x175e05280a30bad 0x240400980110e21)) (q (w 0x1c6638c851e9ad3 0x572697c58b1a5d 0x86c6974d6b826a 0x35b61bf83be9a5f) (w 0x4d26b7c26706c1 0x347c3734d71832e 0x35d607e82fa9ae7 0x1bd26bbc69505d5))) (q (q (w 0xc2a37ac1d9039a 0x22ee16b80e11176 0x34a602280411a51 0x16146bcc2bb047d) (w 0x24040048d689af7 0x225635a88949ad3 0x105a20ac03d0829 0x23f45db4417807a)) (q (w 0x221e4438bbe91fb 0x2a8a416c82d1789 0x30bc41c4aa38a9a 0x2efe2d788f8976f) (w 0x2b625e2c5b311f1 0x2f1441c486590ca 0x198601a8660978b 0x2b52525c4bf1495)))) (q (q (q (w 0xb2c5ca4ad58afa 0x30be16c8c9e972b 0x182264fc4bd1a4d 0x13845284d278bf6) (w 0x2a265998a8894a3 0x234a4f3cd4d13cd 0x1f9463648d3865e 0x2c1e2c18b069667)) (q (w 0x339a636c00719fd 0xca43ac4ce78652 0x33d62fe8cf48eb3 0x328a654c0e91951) (w 0x17fc6a04ca38bfe 0x33be1ed8cee99ff 0x2512699c0331a65 0x111c67449458c02))) (q (q (w 0x34a60178d2899d3 0x3472614c5911851 0x11542dd4d1d8b16 0x1476229851c8b77) (w 0xb5237bcc330ded 0x2d62168c2d1011e 0x3446942d58bf2 0x2d663148c2c91a7)) (q (w 0x159a37bc0330ded 0x17fc10d8afb17fe 0x156a5ffc57f0a7e 0x2774321865f1a3a) (w 0x86c18586b70d76 0x81c29f82d70bfe 0x2cfe2cb8b3e985b 0x188a595c54f1655)))))) (q (q (q (q (q (w 0x2b5c5674c3386fa 0x33063498cc09a3b 0xc6233dc67b0371 0x34fc5fd4d418656) (w 0x7dc3194d3f8a7e 0x16a41ae41f7840a 0x35fe0b9835e9afb 0x281a6c0c26304f5)) (q (w 0x27e43a94d83868a 0xfac26489a693f3 0x361e105889a9b0b 0x1a26c4c9611745) (w 0x1a1c11240238046 0x2a145028bd680d3 0x33c5e84a058b36 0x37e06f8aca950b))) (q (q (w 0xbba565c0e1090d 0x5cc5154bd18136 0x226e071889a9457 0x362e27184f50825) (w 0x3636494859711c9 0x36342c8859d11c1 0x15fc2c8892e9b1b 0x36462d980129b1f)) (q (w 0x24826c9c2d715e9 0x1fea6cac8110576 0x2a5a6cbc8590576 0x2de442c4d9992d2) (w 0x25344fa4b79902e 0x349c16b8a7a93eb 0x2cae1148b2a94f7 0x341a515ca2b1b21)))) (q (q (q (w 0x77e07480d503be 0x26c653f89b116cd 0x341e2f685df060d 0x366e23481170951) (w 0x366a6cec9dd17f9 0x1aac0a34d9b8982 0x241c2ca890c8d57 0x31c46244d9f901a)) (q (w 0x31262e986311836 0xc1618685e30609 0x273c4ae430d92da 0x241c07087c89b43) (w 0x36960c781469b47 0x369e40b8b911269 0x36a627784db0825 0x36ae6ae83a3012d))) (q (q (w 0x290a6d6c2d705d5 0xb5c6d7cc9b041a 0x4441854db186e2 0x7fc1384db385c6) (w 0xd1455e4db5855e 0x36e619182f69b6f 0x28ca6c4cd890d5d 0x2e8a6ddc1b3098e)) (q (w 0xc2a391c57b0e46 0x27fc56a4dbd8176 0x9024ffc53f0812 0x26943054dbf840e) (w 0x370e08784b89b83 0x13241f58b8f0c19 0x371610d8304971f 0x371e026864f0c71))))) (q (q (q (q (w 0xbca6e4c32505f1 0x48418d4dcb83fe 0x116e22d89009b9b 0x7aa0f6c1ed0469) (w 0x193c02642358a86 0x373e07c8dc89203 0x14720bfc17f090d 0x226c179451d9a46)) (q (w 0x348e1038bd09137 0x18d26e8cd330615 0x10242524dd383c6 0x375e2c68d269bab) (w 0x12e26ecc11719b1 0x18ec37141318262 0x377608783149bb7 0x121249dc3711275))) (q (q (w 0x39c5874ddf8976 0x378e1bf83bc9bc3 0x379631482b706ce 0x2aba6f3c365077d) (w 0x145c3fa4de987d6 0x177c2ac4deb86e6 0x145c28687e69bdb 0x244c2da88309bdf)) (q (w 0x178c60a83c49be3 0xdcc676899e982b 0x9124cfc5e301b2 0x242a676c5e31aee) (w 0x2b5c2ad4d77971a 0xbbc34a8cbc9be7 0x16cc47e4df58bc6 0x2fea6fcc5091bef)))) (q (q (q (w 0x29943314dfb8b22 0x24c4473841109b2 0x15626fec92b1232 0x177c6fd4dff8b22) (w 0x24a46bb88e49bf7 0x38064c882ee9aef 0x23744818b8d1225 0xdac1598cec9c07)) (q (w 0xfac5824e0583fe 0x2d41284b059bd2 0x132c56540af815e 0x178c0708e010bc2) (w 0x2c162c78b049c03 0x1962a38a8900c9 0x23f2544c9911bd1 0x104453285730a9a))) (q (q (w 0x20ea703c22f09b2 0x2a245e54df99bf2 0x246154a898996 0x232e22d8b7f1196) (w 0x232c59686211079 0xd9444a835d16c6 0x2e2459d860306e2 0x232e3018365112a)) (q (w 0x225446583a71249 0x20b2465c60306ca 0xe9c42386ff0b52 0xd9444a88cb107a) (w 0x2252465c60306e2 0x143c1d387dd06da 0xdac44a4e098dfe 0x16cc2d48823108e))))))) (q (q (q (q (q (q (w 0x180c4588e091142 0x1f9c2d987d49c13 0x383628a8e0b8a12 0x38241b883731196) (w 0x2d8c22e48cb865a 0xf84645445d88b6 0x1d1400485ff0e5a 0x2492704c45b0dfe)) (q (w 0x3822707cd690a12 0x44004844907ca 0xe5c37f8b3b1c13 0x143c3f64e1188b6) (w 0x28e41b68e138a12 0x16cc7078e11112a 0xb9446583490c06 0x23a2708c45b026e))) (q (q (w 0x145c574890f1c02 0xddc30087f71236 0x206c41e887b03fe 0x1bfc0098e089c2b) (w 0x38541cb845b16ea 0x4dc17288cb0692 0x2da47004e099c22 0x20bc51c88290b5e)) (q (w 0x20c428b850f15d2 0xdb430087f90faa 0x382444a8a3106d6 0x116c30188cb1c22) (w 0x1f6430087ea9197 0x143c2d98d689463 0xdcc5b4c83d0fee 0x38264588e0186e2)))) (q (q (q (w 0x2292708c8cb0686 0xdcc70ac8610c02 0x2c144514a319462 0xdcc45488ad113a) (w 0x184425d84d50fda 0x17842ef8ae917e6 0x143c51c4b059462 0x116c2da85b3160a)) (q (w 0x2c1646583430662 0x385e40f86011061 0x385e70b83711c29 0x170455184af0c21) (w 0x17fc2878837105a 0xdc41b9881f0faa 0x17042578aa29c33 0x1f7428786111142))) (q (q (w 0x208c2ff83771156 0x2c1470b8e1910c2 0x232c19883431c22 0x232e4b282ea895f) (w 0x24b449b82070b22 0x2c162ef85e30b6a 0x2fcc4924e11895e 0x206a70cc91b1c2f)) (q (w 0x116c0e04e119c22 0x25e22d80968383 0xe921c9c45b0725 0x116c50f43a588b6) (w 0x261622d8984943f 0x29d23a1c45b0e85 0x116c4f34a7588b6 0x286622d8a1893cf))))) (q (q (q (q (w 0x28ba50ec45b1439 0x116c5a24a2f88b6 0x2d3622d8b4c968b 0x4a1e5c45b0795) (w 0x116c1ad401388b6 0x1a7622d869c86b7 0x2bc2469c45b11a5 0x116c0084af188b6)) (q (w 0x2622d80088023 0x31ca602c45b1809 0x116c6034c7388b6 0x6fe22d81be980f) (w 0x28e2673c45b19cd 0x116c0844a3988b6 0x171622d85c48213 0x28aa0cac45b0329))) (q (q (w 0x116c6c84a2b88b6 0x277e22d89de9b23 0x36aa3acc45b0eb1 0x180470c445b88b6) (w 0x38441988dab90f6 0x23a46fa89369c23 0x24da6fac0e11576 0x21ec18182410b3a)) (q (w 0x12c265832d0292 0x2aec6fa88e91162 0x190c667890f01c2 0x262435886af0cde) (w 0x20f425785e303fe 0x246a181c9251c22 0xcc443d860117e6 0x37d4181881a9beb)))) (q (q (q (w 0x12442fa4303924a 0x37d62a3855f0923 0x247a708c5af1bdd 0x139448885fd1bea) (w 0x32f270cc61109aa 0x204446f891d040e 0x386430884e509d2 0x1f8270cc6af0c86)) (q (w 0x3647088e1b8a2e 0x178c70c82ed05d6 0x18044384e11895e 0x13542728e199222) (w 0x387e2fe886e9c3b 0x38441988e1d0c21 0x20c42fe88369c23 0x184427289209c43))) (q (q (w 0x180448b4e119c22 0x180448a4e2390ee 0x17fc70f4e2590ea 0x389e0ff8df09c3f) (w 0x2442714c04b1621 0x203a715c91f0bfa 0x245a716c8150bfa 0x30aa717c92f0bfa)) (q (w 0x38c600884490012 0x38ce43986011225 0x38d6433860111b9 0x1b4c2ec8c110779) (w 0x304635786410d06 0x38de47185fd11b9 0x38e644e832d1c69 0x203c19686010ff9)))))) (q (q (q (q (q (w 0x15644544e3b9002 0x38ca71ec5df065a 0x22aa71fc8a9065a 0x3892720c8a50bfa) (w 0x39041968e439c3e 0x37d626a8df51c83 0xbac35789611c79 0x38fc2cb82070bc6)) (q (w 0x38e471d84af1bea 0x384430884d509d2 0x18426fac6111c3a 0x18044528e1d89aa) (w 0x37d4198834310c2 0x2c6c4834df59c22 0x17842f182071b46 0x81c4b24e11826e))) (q (q (w 0x178c46d88e11796 0x132c48349658bbe 0x12c67682071c22 0x25966bb82bb12ca) (w 0x20ba6bbc5b51c41 0x38458d4e118b6a 0x17842f18e111c43 0x28b271ccdf5095e)) (q (w 0x37a271ec4b70622 0x17fc4844de98996 0x37d46064e4590da 0x33b42ce890a9c8f) (w 0x12c70881ff055e 0x37d42578e4711b6 0xcb43088df51146 0x1ac43818c589c8f)))) (q (q (q (w 0x178c7238c599796 0x184425d84af0bc2 0xc3c2b94e478a8e 0x1c344088da91882) (w 0xc0c72385470b5e 0x17f45cd43038c22 0x13bc7154b9b9212 0x7fc4f14da989be)) (q (w 0x12bc46f8e391c57 0x38dc7158d769c73 0x2e6c6d48e3909b6 0x2e6e25d8df5095e) (w 0x2e6c7208bf3114d 0x2e6e181832d0c22 0x2e6c7178bf31241 0x2fcc4084b9b8606))) (q (q (w 0xc0c5cd8e2d1aef 0x164460689648607 0x241c19688a30c22 0x242c25783031bea) (w 0x12ec58d49659bea 0x38425786111737 0x25962f085e312ca 0x1c0c6f48c1d100d)) (q (w 0x20344098bcb0d62 0x12bc2f085e312ca 0xc0e18186111bea 0x259648e8b8d11bd) (w 0x240c606cbf31209 0x30766fa886d0c02 0x13bc70c4da98606 0x31646d444df89be))))) (q (q (q (q (w 0x12bc2f085e30a8e 0x391262cc6110976 0x17842f18c591c42 0x184425d8df5095e) (w 0x2e3471f4c598606 0x2fcc4b24df59c6a 0xed430884df1bea 0x4dc17283030692)) (q (w 0x38ea4b2cda918b2 0xd241da89651aee 0xc0e09b82e50606 0x259618183311839) (w 0x18424afc52912bd 0x29bc71944df89be 0x38d470f8de91c4a 0x29bc48e4c1d8bc2))) (q (q (w 0x237c2ff8de9123e 0xf9c60e8bf310e2 0x178430884bb155e 0x25945e586b10e06) (w 0xcc426f85e3095e 0x17f448d43038606 0x52e0c7814a895f 0x137e2d9850f0f11)) (q (w 0x24944b2c5150fed 0x241428a87e8983b 0x35de4c88de898b3 0x206c4968b8d121d) (w 0xc0e18186129b53 0x37d6481860110d9 0x23a26a2cd4513e5 0x16543384da99b52)))) (q (q (q (w 0x3072338c5e3040e 0xc0c49c8629133e 0x14444924e19926e 0x22c470c881a9c3f) (w 0x388618189229c33 0x2442712c59b1401 0x38b67108e2b8bf2 0x127c28b8aa30211)) (q (w 0x1044269847107ee 0x1abc4b08dec8213 0x145c3f680d905de 0x4245c8891d040e) (w 0x178c20889970a52 0x38b4269813705ca 0x17dc48f8e211c32 0x2392084c8111c42))) (q (q (w 0x24421fbc59f0b36 0x38842fc854714d6 0x165455a88829bdb 0x219c47083a7040e) (w 0x36545028920956b 0x229c46f82071446 0x4247108ded123a 0x38842fb891e8213)) (q (w 0x42640881091bdb 0x20ea717c0130d99 0x389271bc3710b6a 0x8546874e258576) (w 0xc5c34b890b1a1f 0x222430783a70ea6 0x38e6483886d1b3e 0xe9c22ecb7f08b9)))))))) (q (q (q (q (q (q (q (w 0x1fb4419888d1456 0x38ee1b9837106ca 0x38ec5118b7b1241 0x3842fd88710bc6) (w 0x229c4828811099a 0x42670c81091c42 0x144448680e11661 0x37f25bdc3031c6e)) (q (w 0x16bc2e34dfd8ac2 0x187c14f8dfd1c6f 0x132c48c8525145a 0x14444868b7b0982) (w 0x386418188af0aaa 0x164449a4b7b8212 0xbac35789610ab2 0x37ae2ef85e31bd6))) (q (q (w 0x38fe35887031595 0x243407082ef0bc2 0x28fc2f1892b1bd6 0x206445782e516f6) (w 0x14543fa4e418606 0x2c5c0a282e91c8b 0x1abc32183030576 0x23f20a2c5e305de)) (q (w 0x51449a4e478a12 0x130448c8a2d06fa 0x37ac48680e11c82 0xb945bd892b147e) (w 0x22bc40c81091c32 0x298c48141458606 0x274c1898d2a96f7 0x1364516841116da)))) (q (q (q (w 0x1fc25bdcb7b0a4a 0x2dec720c9090a26 0x244c70d855896f7 0x316270dc5df1206) (w 0x13642928411132e 0x2dec70d89979c82 0x17dc0848e19026e 0x1d244ee899f0bf2)) (q (w 0x514314859b0c1e 0x23747138a0496f7 0x1e0628b87809c83 0x28b41be893b1c22) (w 0xaec2fc85551c82 0x183c3a9895b133e 0x38e2720c6290b36 0x28141b287e10a2e))) (q (q (w 0x28b41be8ab5152e 0xd445bd8e411c36 0x386409b830305ca 0xaec2fd85f90212) (w 0x27743a9895b133e 0x18a42cd860f0e92 0x14444854a05828a 0x2dee2fc8916956b)) (q (w 0x28165028ab50211 0x183c3a489531595 0x386e2f086290b36 0x224c71cc3651661) (w 0x17ec43b8a2d074e 0x38642fc891701c2 0x4240a28a051c36 0xdb428a87dc940b))))) (q (q (q (q (w 0x188c1d3887d1662 0x229429285fb10c2 0x144445180e10bf2 0x5140848e19140a) (w 0x240c28b87ea940b 0x17dc55a899f132e 0x181630284cd0bf2 0x1334302851111b5)) (q (w 0x28140848e19099e 0x19d444e4605828a 0x181445588a51146 0x281425d84cd099e) (w 0x17e42fb81091c32 0x14440844605828a 0xe9c71c87fe8ceb 0x17ec3fe8801145a))) (q (q (w 0x42470c85f9101e 0x19d440684cd01c2 0x1fd2084c1450c0a 0x198c41d850f06ee) (w 0x17044f941458b6a 0x4c004872c8c0b 0x4c1ef46638022 0x19d61fe84490022)) (q (w 0x1cb62cf859511c1 0x4400480130eb5 0x17044cfc529132f 0x21c41ce89f30c46) (w 0x17dc084891f1222 0x249471085fb0bf2 0x2ad671f82ee940b 0x38418181451661)))) (q (q (q (w 0x17fc1ce8878828b 0x246470cc931145a 0x51426084cb1bfa 0xc0c49c8511121a) (w 0x16bc5f541458aaa 0x151c2fc891b0822 0x16d441e4beb9566 0x24da70dc3771bfb)) (q (w 0x20f40ff8ced0566 0x167c0258e1b160a 0x14543fb8beb11d2 0x4c3984b05828a) (w 0x170470dc0090022 0xe744f98e399882 0x17e42fb8b61122a 0x170462a87449c7f))) (q (q (w 0x187c1ce88750a8e 0x17dc71f8525145a 0x5145828e418bf6 0x3842668ab4828b) (w 0x24b41038511121e 0xc0c2f085e31272 0x2ad60848a05028a 0x3104582c5c111f9)) (q (w 0x24c443c839d13e6 0x392618185fd0c02 0x24c4725c4111a55 0x21e447385ff09b2) (w 0x28b4486839d171a 0x24ac72489190a22 0x39260a28303026e 0x219c23184d90a75)))))) (q (q (q (q (q (w 0x1ddc5c68985012e 0xe841cf887310da 0x14942888a2d073a 0x2ad472485fb1c7e) (w 0x5165028109028a 0x274c2318233012d 0xe745168a04956b 0x17e42fd880f0ffa)) (q (w 0x4240a288191036 0x14346b441098606 0x2816061831e828b 0xd7a71fc22b012d) (w 0xd9444583a7140a 0x16642c688e0940b 0x39361d3831e9c93 0x1e061b983710f01))) (q (q (w 0x3924494859311c9 0x12c4551899e9c9f 0x134e23884d30822 0x364728c5170fd9) (w 0x22cc46f8599153e 0x4dc2f1892109a6 0x1e0448f8a23124a 0x134e71085f71c5a)) (q (w 0x2d8448a822f1409 0x229a3c0c5f90bee 0xca418b44d389a6 0x38b6117839d140b) (w 0x394e48c860110f2 0x127a72ace2d16c1 0x38b443846538ca6 0x24940848e210bf6)))) (q (q (q (w 0x24c2269c4d31caf 0x245272cc9190bfa 0x396672c85f70bf2 0x23f2269c4d31bd9) (w 0xe9c5bf835f02e6 0xd943fa883b112a 0x22926f6c37306e2 0x1f723c0c5f90f02)) (q (w 0x1d1243ec87d06da 0x5cc0044e5b8a1e 0x2cac1af8b7f0eb6 0x20cc44683a7195e) (w 0xdcc1b883650fda 0x237a72ec871114e 0x16342cc891d13a6 0x39744908a23153e))) (q (q (w 0x241411780e1099a 0x229c48f891110e2 0x134c49281090bc6 0x38842fd85f90bee) (w 0x38842fb891f1cae 0x38866f688ae89a7 0x395e1b983650fb5 0xe9c28a887d90fa)) (q (w 0x38247108781145a 0x134c0848303026e 0x382656c89388f03 0xc0c45783731c89) (w 0xdcc28a87d89c43 0x134c71085fb10c2 0x2acc49c47818f02 0x3842668b309c43))))) (q (q (q (q (w 0x134c288890f1c8b 0x397618189390f02 0x15da72fc51109a5 0x2cc2730c5c10a9a) (w 0x397c48680e10982 0x398e18187811232 0x239c07084cb1661 0x398c2888e07121a)) (q (w 0x134c3c081090606 0x28b471c86209663 0x37c2703c5f909a6 0x2a7c344858d1276) (w 0x245c07084cd0c52 0x1e042f188a51206 0x381e703837d0bf2 0x13642088bc30ae5))) (q (q (w 0x2a7c06c8c589787 0x236c31484cf0b32 0x1e042f188a31216 0x3431480149c73) (w 0x38e2731c00b0006 0x381c2928bc31c8a 0x134c72e8b311cbe 0x2cc6084822f0f02)) (q (w 0x187a633c4cd18cd 0x370a703c4d30a4a 0x30cc47e830508ee 0x381c2e0856d0a4a) (w 0x134c18186011232 0x178c5e586a912da 0x13647254dc3842a 0x17846f488e71c0f)))) (q (q (q (w 0x180448c8e09026e 0x19271cc30310f2 0x38e44958dc31786 0x246435885250e06) (w 0x21e448686011796 0x1e0426981090bc6 0x382417281370696 0xd2e72f83031662)) (q (w 0x1c0c55783e714dd 0x17842f18bcb0d62 0x17ec4368781099a 0x370e5988e5f0696) (w 0x10445328aa30e89 0x21cc6f4886709b2 0x2f2c35887031b86 0xd2c2fd8b6110da))) (q (q (w 0x178c5988e091cbe 0x1e0426983030bc2 0x28b41d68e368697 0x388472c85250c3e) (w 0x24c42ff887909a6 0x26aa598c3030696 0x31ec0b483ef0b42 0x1fd424588fd04fe)) (q (w 0x6a40e085090776 0x239c26c84630a76 0x1b4c1ac83571bd2 0x190436086450e06) (w 0x225404c86a90d62 0xeb45a280e11796 0x28b4486837d074e 0x17842ee85e30a22))))))) (q (q (q (q (q (q (w 0x388472c85250f02 0x1e9446888fb09a6 0x17fc43c88af0f4e 0x2cc4495834b1262) (w 0x391448441c18606 0x17dc26987810a22 0x391a0e0c34b0382 0xc0c269827f8b5e)) (q (w 0x14541b687f48697 0x24e45168397112a 0x37a438289991796 0x381c473834b1256) (w 0x397c4868e531c5a 0x42409b85e10bc6 0x70426983031272 0xd2c70c8e588697))) (q (q (w 0x70426983031272 0x8bc3ac80648697 0x339c3fb45dd8652 0x2a223c0c7ab06da) (w 0x24b447485e10bc6 0x1eac3ac87810bba 0x225c09b85f91236 0xca4559822f1992)) (q (w 0x4240e0834b15b2 0x177472f890e8bbb 0x14541b687d88bbb 0x38b4516839710be) (w 0x21b454488728f03 0x17842f185111c82 0x1e047168e0710ce 0xd2c2fd85dd1caa)))) (q (q (q (w 0x4dc08484d30382 0x396462d88748213 0x17dc2fd85dd0212 0xc0c26981c10696) (w 0x143c2d98e308213 0x1eb43d887b71456 0x7061b9837106ca 0x184c08483330f8d)) (q (w 0x42419987d08607 0xd2c56486148697 0x2f921a5c3030212 0x24e2269c5df0b2e) (w 0xcbc099434b8696 0x1e0668989388bbb 0xd2e1a58dab1271 0x25a544c1c902bd))) (q (q (w 0x17c5444ac980be 0x2cc6028815e9513 0x242c49484d311c9 0x177c2f18a4498b7) (w 0x31ee10383eb148b 0xbac00f80d518d5 0x1f2a635c5e305da 0x19d2664c7c50bfa)) (q (w 0xccc55e46758a92 0x36ae1998614957b 0x31042fa801108f9 0x2a8c2b984e5061e) (w 0x151c30986110826 0x165c2ac4dc39576 0x1abc4b08abb0f7e 0x177c2f181c105d6))))) (q (q (q (q (w 0x370c3e48b7d0212 0xc0c55b81090f5e 0x2adc3dc4dc38696 0x370e18181091b86) (w 0x4246e18ab71991 0x273c1dd4cc98606 0xc0c5f98cc89b87 0x1de03b802c8607)) (q (w 0x2862664c227049d 0xc0a70ccd4d168a 0x8c42b943039a26 0x38de28889229c63) (w 0x38e66208b050c41 0x371a13fc27f1245 0x2a5c04e818b1852 0x1abc3418109182a))) (q (q (w 0x178c17586410da6 0x30a62c882bb19da 0x1e9c2318b451c71 0xfc47384f10876) (w 0x291467683e707d6 0x37ac48682bb0b22 0x24d408487cf1bda 0x28fc4958e591246)) (q (w 0xd2c172881904fe 0x23f251fc303115e 0x187c25985c108ee 0x4a4491852509ba) (w 0x28fc1a581090f9e 0x1d0c5a14ced8606 0xeb45a284151bd7 0x149426e8a2d096e)))) (q (q (q (w 0x1f3c09487a71246 0xd2c51f8ced0212 0xcbc70c4a3f8606 0xcbc6f6cb0b19db) (w 0x1f3c72c822f1c33 0x75c4914e398212 0xcbc676805d02ba 0x4243e78e390252)) (q (w 0x3dc07687549c83 0x38e426e89229c8b 0x28fc72081090f9e 0x1852181c34b0606) (w 0xd2430087c517be 0x28fe08482e50f6a 0x2f7e3fe8601101d 0x81c6868ad709a5))) (q (q (w 0x32147118e330576 0x362c2768e351bea 0x18445ef8e4309ea 0x2b5e51f8e15042a) (w 0x396c28786011c35 0x81c1f58a451462 0x37d46428e331b1a 0x362c2768e351cc2)) (q (w 0x2f7c56b861109ea 0x28fc5478a3f1c86 0x265a518c34b0606 0x2b5e4198a3f8b66) (w 0x187c28485c11471 0x4c38b4bdf8a4a 0x1f12642c0090022 0x25a6fac7b50c02)))))) (q (q (q (q (q (w 0xd1c3094e158392 0x38ce0848df51c47 0x38d61c282ad0779 0x38cc0848a8f17c1) (w 0x1d5a518c3031462 0x17047234e338022 0x248c71cc5250c3e 0x17fc498834b1c83)) (q (w 0xc0c43c86011232 0x2f846fa43039462 0x4243098be7068a 0xd161a286129463) (w 0x134a5f0c1090f8d 0x28c41814df5840e 0x7540e180969463 0xe740948d409c8f))) (q (q (w 0x1e9c1958d449a83 0xc0c1a581090f9e 0x390448c4e4b9462 0x28c41a588790c02) (w 0x390603882748697 0xd2a729c52b012d 0x8bc2e2434b9c96 0x24e46a088788b8b)) (q (w 0xd2c72c89310bfe 0x4241818a310f9e 0x26644c48dfc8607 0x243c264860f0ea6) (w 0x2fac53588e91c02 0xc0c2fc891b0bc6 0x28c61fe8a5c8697 0x22c431485470695)))) (q (q (q (w 0x2c5a52ec3030b36 0x32c34b8157007e 0x4a430786710ea6 0x1f442fc891b15b2) (w 0x19c6181859b0212 0x8540ab80cb16ad 0x320c1f1831f00b2 0x243c26488e90ede)) (q (w 0x81c33889250a22 0xaec2cd8a5d125a 0x22c431487ab0bc6 0x17e448d81291a02) (w 0xc0c56c81090fa2 0xcbc117831480b3 0x2fae26e892494bb 0x4a452e881b00b2))) (q (q (w 0x1f442fc891b15b2 0x206a02cc3030212 0x166c1a54d018bba 0x340418188b10c52) (w 0x246c56c81290a8e 0xc0c08487d10bf2 0x10cc01584048697 0x25c02f846302ae)) (q (w 0xc3c5de4e01853e 0x69c700857710ca 0x10446418b6d0be6 0x243c26488e90ede) (w 0x1eac15d86710a22 0x17e448d8ad90252 0x249431481090fa2 0xd2c6808303125a))))) (q (q (q (q (w 0x17e448d8ad90252 0xc0c45881090fa2 0x4243e88beb00b2 0x24dc18185f91236) (w 0xc0c2cd8e0480b3 0xd2c602883c8697 0xfc50d88970f56 0x17e448d812902ba)) (q (w 0x4243e88ad90656 0xd2e02c89370606 0x206c52e805d1699 0x4a43d5815d0696) (w 0x16419585f91236 0xc0c56c81090fa2 0x1f442fc891b17d6 0x12ca02cc3030212))) (q (q (w 0x2b6409484710a66 0x2a7a1a5c5f91236 0x243c07384c9154a 0x274c474859f0696) (w 0x22c42fc891b0bc6 0x1eac3a182330dea 0x24940e687f715b2 0xc0c08487d100b2)) (q (w 0x15dc14f831e8ce3 0x23a43b784110be6 0x29141a5890f07d6 0x19c44968595040e) (w 0x24943a186f50466 0x246c56c81290f56 0x16408487d10bf2 0x8cc4f2431f8606)))) (q (q (q (w 0xc7a1a5c32b1c8e 0x4a402c834b17d6 0x1f443d585f91236 0x34041818ad90212) (w 0x2b643e8891b0252 0x16618185f90212 0x2f8418fc5110f85 0x15b430f434b8212)) (q (w 0x17ec3da84b70636 0x1f1402c8be10a4a 0x15b608483030bf2 0x10e404b80550ead) (w 0x274c55a82330462 0x4bc09680390822 0xdc42da87b0825b 0x12421546718f72))) (q (q (w 0x19f420781b9014a 0x2b4c207c18b0dbe 0x2a7c7128a9718d6 0x1d444ad89990dd2) (w 0x1efc2648a410ea6 0x18a42cd856d025a 0x1d843dd85f70bc6 0x17ec3da85f90f8a)) (q (w 0x11fc5f081090606 0x1ee41a586710f9a 0x8ec30182e506a2 0x1f32096c1090606) (w 0x1edc1d383171a1e 0x1644cc8697149e 0x180c17283510f72 0xc0c2fd87b50476)))))))))) (q (q (q (q (w 0x704614434b8212 0x134c1f887cd0c52 0x156c3dc87610f82 0x8ec5be834b0e4e) (w 0x177c09687c90b2a 0x2f8418f81090606 0x38ac181412d8212 0x70453689048383)) (q (w 0xd2e71d8058863f 0x3dc02881c902ad 0x11dc4cb4051874a 0xd462088a511546) (w 0x312c121828b00d1 0x1a5c01f8a9718d6 0x32c0ab895b1332 0x183c54f81a90ea6))) (q (q (w 0x18a415d859b1c4a 0xc0c2fd85f70bc6 0x1e541a88b711242 0x4a402c83031182) (w 0xc7c0e0812d0696 0xdc42da881e80d3 0x17ec0348870863f 0x265a034c8a70606)) (q (w 0x11c4259852919e6 0x21c402c8129120a 0x70409683030bf6 0x1a5c6bc87f28697) (w 0x39343a98595042a 0x395c4a887ef0fc2 0x1d6a1a8c3730476 0x28ac5c48caf00a2)))) (q (q (q (w 0xd44419888d074e 0x164181837106ca 0x30a449040518252 0x29141f583f11446) (w 0x23c43ca891d040e 0xc0c11d805112b2 0x4b418185fb10e2 0x229c1a581c100d2)) (q (w 0x1a628a87ea80a3 0xe9c285434b8bf2 0xd46516836506e6 0x17041a88e5b0fb1) (w 0xdcc1a585250c3e 0xd4602c83030bf6 0x17e42d785071c35 0x232a1d2c0510606))) (q (q (w 0xe944898595040e 0xc0c2fc85df0bc6 0x386a1d2c05106a2 0x14ec1be852316de) (w 0x6a4369845f152e 0xbac60a86411822 0x18a402c85f90bc6 0x389c181859b0576)) (q (w 0xc0c2fc8555122e 0x2dec3148c2889a7 0x81c52283eb07e2 0x240c26989130b2a) (w 0x17e43c888ef074a 0xd4602883510606 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,837725059920863261),(4,15705260165),(8,15705260179),(9,15705260195),(10,89070240825456),(17,900812294652600457),(18,7268845924141365510277),(19,35893375083005421655375114166913409169),(38,9740205143287027277828),(39,9740205152083120300036),(40,69823731196972937333088297),(44,139653479850037),(45,8449545644995675234437),(50,69823915592351685700534424),(51,900812294115631236),(52,123709420126236),(57,1582216129874555527191914881269764),(58,57430765657770060844023945),(59,7231830823409233756293),(63,1531332181107581010),(68,14942214005766452543494),(75,95668115996806),(77,4464580495730201223204),(83,968391031162069145),(87,941353488532947089),(97,117658147291287),(107,84628054184646193965113349),(111,1032473428561955796012945842181),(117,1703885825068828578298268649308164),(130,117110337872029),(132,7986389017),(134,36573843421020160629440532),(142,10256632915856673923090),(143,10256777031044749778962),(150,69823435940959376690815017),(152,549710364954037452123745222802),(153,1040432681274646678),(154,963870386419851410),(162,17047568597),(165,84628054283725385901481992),(168,55617081717386495095152791),(191,102761941677051505128251421),(202,797232802361991302),(203,7969822189595405746312),(205,1004400035360940166),(206,1008923970248548377),(223,869290396399935622),(224,123159664582709),(229,869291496448434329),(231,13134550210372348321833),(232,3416373),(238,1008911880453062808),(239,14124386227962115924295612256487645190),(245,124825206662251983023669283),(246,819750801170038951),(251,119988322805682997972582406),(265,2028404381750012634529708617285636),(272,10846928735012546469922),(273,10847144907794660253730),(274,10847144912193109418018),(282,124825317342716425280978979),(283,1035923583082487970),(284,1035927981531652258),(291,64382716314359581811826824),(302,2150098839976533167854894152990724),(310,6862981524623493185676),(319,16644874360),(322,108203214755541699262816303),(334,17114194087),(340,96718788228420168709431337),(348,96718788228420167501291537),(352,65288746528717261757423752),(360,105564995944616),(362,576527278596071492),(372,1318510144822341965204441815818260),(385,8054038581),(386,1396149973036613654),(390,1860020734655774742),(398,7010591510957521100953),(399,8449428476629378056245),(418,16711688345),(421,1013427572023681052),(424,571993588040176097080277114921),(429,58337570675921678262050950),(433,1148520721598988442),(453,11437512782895235981337),(455,193137688850243785514731831302),(457,869299743993495686),(458,842274297670262934),(465,842274297670394025),(480,96721112950556404138606640),(485,58337570702943275355152518),(495,887298196832829572),(496,109412279795844),(497,950348591616016516),(498,1022406185653944452),(500,1582183947061197104456279076708358),(505,11953868503918762827780),(506,11953940565911115702276),(507,109959283810345),(511,125358554284229),(512,1031448573710499972),(513,125357748953220),(514,125358554259588),(517,179226167279687),(518,179227241021511),(519,4371392526659435375891985059913790728165359640),(521,14362935495),(522,15436677319),(523,15436792007),(534,140203236270255),(538,59489889687644719326815724927050891286),(545,15053020595190753755202),(546,8191340746115675881558),(548,15705260167),(555,15034097864),(556,89070240825423),(557,56524071293054690715107462),(558,104466155413666),(560,1513254010118275088),(562,1076457628526428294),(573,15168397459),(574,981902380739747986),(584,124259378307269),(599,139652338999399),(623,116559843663956),(637,15938536370522745880602),(654,4382559231316647436082831819563408216830377990),(655,192420910940190),(662,1008928926708973726),(672,2048768509300306193827614299308036),(676,15772459218),(681,1053968771944571042),(721,15680281962287979053098),(733,153826074712310752356334116195437035700228),(735,1648378493627318318),(738,69822587350213336656715910),(739,131407344877742),(740,139654017663150),(747,13577380161132322627601),(750,1040432130579177622),(760,15237560108916392214578),(770,1148547113099468983),(779,136903694753973),(790,1603338648726954020),(791,27404159339669091078440821501269462522740093353988),(792,14499438098204019703812),(793,14647012050793696116740),(794,1582191371073917402547305542893572),(795,14794586003383372529668),(796,14610172612439680614406),(797,15089733908562725355524),(798,15089787958356128956422),(799,299612925305010673274476331028),(800,3449141),(801,3481897),(802,3514653),(803,3547417),(804,124825944698659113875685407),(805,193140408490553001469529890820),(807,3252489),(808,3318025),(809,534855084593347405261384892568),(810,1337635617702215768),(811,2393542229418190921537392270819348),(812,14462598659850004201478),(813,3481929),(814,14794640053176776130566),(815,3481959),(816,3763523139640452431888),(817,128658297274470),(822,3449113),(823,3514649),(826,1031444175731179717),(827,102816619552941),(828,3547421),(829,193132549993065123368197554182),(833,3481969),(834,125905491247267),(836,97021019935540798365802516),(838,3350823),(841,3449129),(842,2531625),(843,3547433),(844,3219755),(846,8634076144375031840900),(847,3416365),(849,3481901),(850,3547437),(851,1040432130579177608),(853,11400484171913575448596),(854,2150158270771006118228631549427716),(857,13909241395077481668628),(858,16711630906),(860,3449143),(862,28412966877252667945926681),(863,3547447),(864,3383611),(867,11695532999000167858180),(869,193137991266184144307630505990),(870,900808995714924616),(875,316949224417000704401566203936),(876,14499618272979467206722),(877,3252549),(878,11990680904179520684036),(880,3252551),(884,3514697),(885,2924887),(887,1148548761762881719),(888,774708206148550700),(889,299612925305010656780795355165),(891,61147084234341281321424697274723975184),(895,17114554558),(897,3514709),(899,3383639),(902,128657491558440),(904,139648849559684),(906,111225898279992690443943983),(907,1026909785281298532),(908,224306748145694),(909,729668911339962396),(911,11843278096073809510408),(912,3449189),(913,4722911483302656122916),(916,3383655),(918,1026930674324283433),(920,963859390498111574),(922,954852191243370580),(926,810737003167514676),(927,864780198695960640),(930,128657491673142),(933,3088753),(934,113643749955255696165109847),(938,1116981777828708472),(939,729666712316706840),(940,69823399088026170202333318),(941,123156175143044),(947,12617996332616766644249),(957,1603338648727216196),(960,139650259034232),(962,299617156656059768576068075556),(964,128657491918932),(965,8043735282074315481172),(967,11437512784544503603238),(990,11437512784544503603222),(1008,8412471988114417819676),(1011,128657491460124),(1026,14698373290),(1029,7971868418978875625020946746196004),(1043,62870636635070970534658181),(1046,128657491591212),(1059,140200283398314),(1062,128657491656756),(1074,9371698170855431282807),(1077,1008892082800304153),(1086,864793393506000949),(1088,1148524020402356384),(1091,128657491705914),(1098,12483231802),(1101,8052879203663402824205443363217414),(1104,128657491755072),(1113,1008916277895307353),(1115,1144024266716422233),(1117,292179540974397115527594188822),(1119,35665599345142918407176212),(1121,1008923974476701785),(1123,64683508779089959310008409),(1125,31435797993669000260108324),(1127,6789181034780523896968),(1129,6899906537418279641241),(1131,67701543152012896275398660),(1142,1148524020201087142),(1148,15705260144),(1150,136355147104376),(1152,14647039066893768007684),(1181,96718788444595699803660333),(1182,1026920778719633462),(1183,126451958227045),(1184,126459139006569),(1185,1008923977697927257),(1186,846844682090604492249562013718),(1187,108203030288100962167349295),(1188,12148088985),(1189,3088693),(1190,3088741),(1191,1482773),(1192,206718655995932),(1193,3416405),(1194,1445703864602476564),(1195,11437661434119002185778),(1196,1026943871618064489),(1197,3547457),(1198,1387141674270367764),(1199,1148538315932745878),(1200,3481957),(1201,279805582444863566835836362772),(1202,17047494684),(1203,2039897),(1204,3088705),(1205,316949224416928646807662592032),(1206,3383607),(1207,2629943),(1208,107900983327660189825122374),(1209,16711590057),(1210,16711606453),(1211,3088695),(1212,136903493353625),(1213,136903493345433),(1214,11363649245956488470569),(1215,12544817348868894793748),(1216,13909421528067594387488),(1217,1391678813230661720),(1218,1013416030708703366),(1219,11363649245956354228269),(1220,11363464594523139973161),(1221,886458763938104537794700689430),(1222,14295670941),(1223,7896107249999589056584),(1224,2793781),(1225,2793753),(1226,26297272793356932942602248),(1227,15705309402),(1228,3547445),(1229,886400735498763035597200613417),(1230,13577744952702140219440),(1231,1148546562874138839),(1232,3088743),(1233,130857387729062),(1234,3449209),(1235,881516070503235678486194061332),(1236,7896035226495579521170),(1237,2150158270771006118235229424582662),(1238,1004422574141300882),(1239,15772303523),(1240,255046175757377598275650396196),(1241,136903694672053),(1242,833265447134036008),(1243,837758600931737658),(1244,959351393092796563),(1245,954858789118541908),(1246,13872528070710259490919),(1247,833258850064728128),(1248,13872528070710259277909),(1249,13872496541112740782145),(1250,833258850064269364),(1251,1697905443735224388),(1252,13909241395078958186516),(1253,1873563973359304792),(1254,64382716314343088936083592),(1255,2629941),(1256,101167217713299),(1257,1040457422434017446),(1258,299617156988159718045254025248),(1259,12544177830023884120084),(1260,421996660355358394052522362193109764456468),(1261,68010047216041584393093256),(1262,3416421),(1263,869292046204256390),(1264,136902688022681),(1265,2292122757084611827494454378659865),(1267,828762947555868816),(1268,4464580488033418518557),(1269,869295345141883030),(1270,2924885),(1271,11400556267445663858724),(1272,65289410579971019784634500),(1273,140203706032311),(1274,13909390023763541131300),(1275,1387138925356941332),(1276,1697886199932551188),(1277,828762948092846230),(1278,125908377215139),(1279,292185285143143915815728390182),(1280,316949223900419812743660830752),(1281,8523368657784919367830),(1282,869299193969451174),(1283,136904298659993),(1284,1013416030641660057),(1285,1148519072331456662),(1286,1445688469291827220),(1287,1697887299645505556),(1288,36573843362459620370456612),(1289,1391682661722800232),(1290,6715371477258046119973),(1291,11400484201054459166740),(1292,7010586999660439797894),(1294,1148524020670529670),(1295,9408708773485762183302),(1296,837764093053476917),(1297,123153960345665),(1298,316949224417000725295038758948),(1299,6899911046515867852950),(1300,1148520721666203798),(1301,102815948365981),(1302,140202833797310),(1303,1148522920890466438),(1304,8449581680390569140357),(1305,316949224416928646807528276000),(1306,8523395679382683590806),(1307,999917878961684563),(1308,1917146),(1309,1076461477756739720),(1310,88521223381056),(1311,15034171565),(1312,13872528070708245897257),(1313,1607818055877279780),(1315,777463219196379063835288641562),(1316,97019433299366682114301977),(1317,12618117933655130808342),(1318,13134550211474074476585),(1319,1387144423317872676),(1321,125909249728645),(1322,959377234837315717),(1323,140202632290487),(1324,106115020038291),(1325,10469670940),(1327,11806641357087226445884),(1328,1071983719337238694),(1329,127008962683081),(1330,1013430327178879174),(1331,128657961222172),(1332,15704752156),(1333,15168364757),(1335,15504023748),(1336,869299193029795985),(1337,86871888846994),(1338,1728683),(1339,106115422937242),(1340,11363577188362316185625),(1341,38690090808141321588875300),(1342,89464311009554755215458312),(1343,89464311135655545251635236),(1344,316949224416928644058279460884),(1345,11437445230550093021225),(1346,1531272257522049043),(1347,968375087236694169),(1348,65289410679056260041703569),(1349,11363464597821876183081),(1350,1387141124380270633),(1351,16711868569),(1352,2629913),(1353,125909249630341),(1354,3088665),(1355,96718788444595699803717673),(1356,11437512782895236112425),(1357,96718788228421268221042729),(1358,89464347790447414392070149),(1359,316949223900419809994412015636),(1360,855785096552456355),(1361,140203505017030),(1362,139646634762305),(1363,139650862686329),(1364,13872496543862593617993),(1365,1693419987257696329),(1366,1144019862696714295),(1367,102761941677051505598177305),(1368,968378385771602073),(1369,139653412757623),(1371,136904298651801),(1372,84627943648301887787311124),(1373,16711950537),(1374,136903627563161),(1375,101167351193639),(1376,968378385838825625),(1377,16711950489),(1378,139654688612505),(1379,102762421305910970848714772),(1380,7416374830838089588870),(1381,12544182333624451244057),(1382,16711753881),(1383,13134590742770135670820),(1384,17047691336),(1385,954846687443263509),(1386,1603338098971418697),(1387,15034171436),(1388,139650191532151),(1389,12953493673),(1390,544992735355641876),(1391,16711688373),(1392,1040435979876753577),(1393,1400686012485402712),(1394,139650124816504),(1395,299615645498785259636723654688),(1396,16711868617),(1397,299617156656059775173943246884),(1398,136903493230745),(1399,16711852185),(1400,869292046472691846),(1401,108203214751036999385817126),(1402,11437373172956055093273),(1403,136904298913976),(1404,963853891261898837),(1405,11363649243207575085076),(1406,1582191373794443236556237485244420),(1407,1531291499177353236),(1408,215421214094099937019488895001),(1409,69823436044569111323549849),(1410,9408956501706602659960),(1411,34155954888303855178162196),(1412,84629271867924987473240072),(1413,101166412513425),(1414,11437512780696078565398),(1415,1387144423317872660),(1416,217895582757101217208311382024),(1417,3800484172986323378212),(1418,1121500773102297238),(1419,89464680070535919931039752),(1420,316949224416928657802644594717),(1421,26599504347342530817703956),(1422,2941225),(1423,869299194036592809),(1424,139652339515511),(1425,160630559199384287956843076351652633583686),(1426,15503868067),(1427,84628054247692739853574152),(1428,7416419876731041923217),(1429,1040434329870999715),(1430,131403183644834),(1431,837765198806908986),(1432,65288783381669163501232261),(1433,386269332112014665571836854288),(1434,13872528070710259490857),(1435,1148544913740521641),(1436,103367511405016791560798230),(1437,104466155413667),(1438,3088727),(1439,89464237222574612355031048),(1440,65289927187904618030112904),(1441,8302034751047320469649),(1442,1148522920622030982),(1443,11363464595622852927529),(1444,1026913077574344741),(1445,8412679134458977919061),(1446,869299743725060230),(1447,120411020517574),(1448,7969822190145161576469),(1449,1531272257656758292),(1450,107598235323379625314517013),(1451,257507548283359593711190442004),(1452,36574175403855696391118880),(1453,36573732681995178113146921),(1454,13577380161131919843337),(1455,6383294111765882896529),(1456,117659958976631),(1457,14698397883),(1458,1008923978503233625),(1459,11437445230550093045801),(1460,17046011932),(1461,1008889887535603797),(1462,8523395679932774949014),(1463,140203505017022),(1464,1008916275814670421),(1465,13872496543862459400265),(1466,17114685630),(1467,13872528070709923864664),(1468,1026919682362179621),(1471,129205368479917),(1472,17114685662),(1473,65289410679062857581273236),(1474,104465954168967),(1475,8191327264457341984921),(1476,12752183431),(1477,13872496543861586862121),(1478,3726625148993387438105),(1479,36574359943373820277628964),(1480,125352446599209),(1481,89464348038150891455676424),(1482,6789181034780523896965),(1483,123153423343657),(1484,10293634499191645536262),(1485,65587362029914321701978132),(1486,125358554259593),(1487,900819989153259574),(1488,108203214782563847118823462),(1489,1603347994710417444),(1490,136902688120985),(1491,1121512867595190336),(1492,837764099160416317),(1493,1040457422232682628),(1494,118758799507500),(1495,89464347821972611783745544),(1496,27038940035551093305113510616247447296829231792132),(1497,1144051206966386752),(1498,1582191373794258791633498526580740),(1499,7517012012),(1500,846844688030451579284428832793),(1501,124830999106547954676547609),(1502,7969822190145161576581),(1503,15369715824),(1504,75263602129241704745992344),(1505,8523409194030191943846),(1506,14630649900),(1507,12147990661),(1508,101167217746067),(1509,11363577188362316300313),(1510,1121490869510651948),(1511,107900466719733738002497604),(1512,762607638043215271146415226900),(1513,90671650283070558885355537),(1514,89464347758918368374235141),(1515,89464679944432381115793433),(1516,108203214751036998446268454),(1517,13208332683067693391913),(1518,252563344724350988826827685894),(1519,140203236532439),(1520,123155503833141),(1521,13577880068937499869232),(1522,107598235323386772274618404),(1523,16711688375),(1524,1144041314314805449),(1526,954852741670437013),(1527,15167840403),(1528,2810137),(1529,16711950551),(1530,963857191877664917),(1531,7896035226495579521173),(1532,16040902830),(1533,13134550210374361522217),(1534,1603338098971156521),(1535,31133566412661804620914708),(1536,1261056275853246471),(1537,16711024712),(1538,7121271975400248180870),(1539,9187347844052364296326),(1540,4381495706021261492624337459609732),(1541,1337601528479195177),(1542,136903627800660),(1543,17114316911),(1545,111230583820546357634523184),(1547,1603406268893798436),(1548,1040432681274597526),(1549,1603340298196131876),(1550,2080796),(1551,11363577191111498047513),(1552,1531273906991308820),(1553,84628312650750550461325332),(1554,96718788228420168709300249),(1555,31060032041904160473561125012703293039438213578768),(1557,89070240841860),(1558,257522661737785269782520864790),(1559,1387141124380139545),(1560,12544182333624384331796),(1561,17114579007),(1562,1261056276323049479),(1563,108203214755541697383677987),(1564,10920940892388331929605),(1565,12953510069),(1566,1603338648726872099),(1567,107605761608481291773485076),(1568,140202833830078),(1569,864785694038827049),(1570,819754096349077556),(1571,84628054184644544429195281),(1572,18481970004133770608472190762365456163571514750482135342170116),(1573,10920940892388331905032),(1574,980472087565787576298069237766),(1575,421969742677092898114105378711087295365124),(1576,89464347821974261319671843),(1577,540417582215828345356596821566431277760518),(1578,15168397527),(1579,13909421528067594485808),(1580,14227767324),(1581,881482224565229062197917065252),(1582,564532698138107373520033136656),(1583,12544673261168609632338),(1584,425883413369146834369548369936),(1585,1657395039200673871),(1586,1148524020201087126),(1587,954873080286224409),(1588,11437445230550361497641),(1589,7971749581267985648158920499601414),(1590,125908310098083),(1591,828757450534559877),(1592,10920972448372451778596),(1593,77078208348275562740187270),(1594,13134563722822712401961),(1595,12544182333623511449619),(1596,1040454672580264008),(1597,294661165147855634778391224361),(1598,1531271707766235156),(1599,136901480063124),(1600,12147990675),(1601,8523368657784315240595),(1602,128658163056740),(1603,84627943648315082530856985),(1604,107606942200102011533959236),(1605,8523413684433464918178),(1606,886442141503232741825787453510),(1607,140203504681135),(1608,1008923978503487577),(1609,108203214796077944535818278),(1610,14295670937),(1611,14499438109751106387972),(1612,4169428086949006385193),(1613,13134590743870720876589),(1614,824258248752439446),(1615,103366957998189880329822233),(1616,2941239),(1617,272378244514438206082985115689),(1618,316949224417000701652317388820),(1619,257508152856949865468035104788),(1620,26599504347338682325344261),(1621,860287594587676818),(1622,136903694753975),(1623,104466155282579),(1624,11363649242107861958661),(1625,212947450041573385342862540804),(1626,1535760461839351828),(1627,3456776133339972999802994985281808532812906500),(1628,127008962560166),(1629,15504023762),(1630,89464679944441726964629529),(1631,95669055742114),(1632,10957658747848140128288),(1633,136904298635417),(1634,869297544769233072),(1635,2393557092557860895820887300947988),(1636,828762948092846216),(1637,136904298897592),(1638,12581075792630986752020),(1639,16711950549),(1640,107900798693555476030062617),(1641,93393688858179925933588505),(1642,1607833451187814468),(1643,31435797993684395570643012),(1644,292179541232683067103909191702),(1645,140203169398975),(1646,1148546563276808411),(1647,7822284272946888998961),(1648,89464679944430731848351769),(1649,35666780062882019718774804),(1650,869295894494970001),(1651,869295344739131526),(1652,140203169374401),(1653,16711852233),(1654,1148518521636069520),(1655,6287752498754880331020211216056324),(1656,124825944802264998271008838),(1657,15772475602),(1658,1022571721747150195846537592854),(1659,999917878962077719),(1660,101167217746073),(1661,19608344260406572436250161416688418884),(1662,103367511432038939215175750),(1663,886458763938104537795170590761),(1665,1603389776219381858),(1666,117110337872025),(1667,1396170314471628838),(1668,7896071249241727221809),(1669,129207650386076),(1670,89464680070535919931039782),(1672,65289410742128095838478472),(1673,16711606441),(1674,855785096552390815),(1675,107605761608481292243345444),(1676,3434420939639543337634424304236807586849013764),(1677,101167352037399),(1678,10957874942072408580132),(1679,1878049428830044228),(1680,257522057164262565765324521540),(1681,762607638043215271146415267860),(1682,846786653983304383377491697686),(1683,1693423836756508727),(1684,1582191373794627758048966672064521),(1685,77077323008161509486805144),(1686,108203214755541697383784486),(1687,3800421132487614603289),(1688,905324691983769733),(1689,1582191373794258791636246970105860),(1690,16711688361),(1691,101166412267559),(1692,113945612425733335698423846),(1693,2454463749140420897130723569901606),(1694,1148519072331456665),(1695,299617156656127351710690943017),(1696,1148536115432972441),(1697,1693423836756500521),(1698,1148524020201087110),(1699,16040943826),(1700,1148519072331587753),(1701,7084378482304959717542),(1702,12349530247),(1703,982954919004746136508650536964),(1704,11363464594523139842067),(1705,65970911040402277311308018207533801478),(1706,68916741670855888258367620),(1707,1148548761897353430),(1708,17114644702),(1709,140203705983159),(1710,101167352037535),(1711,102762421305909871135760404),(1712,968374536541356185),(1713,7896075761092457324696),(1714,139653480751302),(1715,1040457421293019305),(1716,17047568602),(1717,4381530368342877992108847482945672),(1718,96718788228420168709496864),(1719,129205167038618),(1720,4381530368342877960579801465110664),(1721,1481732661621440580),(1722,101167217713285),(1723,93393246190384046278090777),(1725,89464680079549715785760804),(1726,15772139707),(1727,120409275457693),(1728,842269899086995596),(1729,136904298733721),(1730,881516071130438494938026549268),(1731,119988322805688496067747846),(1732,1391678812224004132),(1733,136903761911961),(1734,125357748199465),(1735,126450884452393),(1736,14631149731),(1737,11437373172956055117849),(1738,123156577132593),(1739,810740296265924657),(1740,113945981374104165543280681),(1741,103367511400512091415044121),(1742,1878057676240756777),(1743,9150611997834485768276),(1744,1445688469426184212),(1745,8412670144302153113621),(1746,84628054283725385901482004),(1747,1117018063188656233),(1748,76775202215699647589425177),(1749,136903694672025),(1750,1387141674270367780),(1751,34155954888289009623515181),(1752,34155954888291758536826925),(1753,11437512780695071825939),(1754,90671834818071888065282089),(1755,136903627645081),(1756,12282405033),(1757,2596448046423442581159124217864217),(1758,93696104699460626340290579),(1759,89464348029142592689324040),(1760,1896085819988295768),(1761,11400380605617169367072),(1762,11437445230550092947478),(1763,1582206226354241226135316910358532),(1764,100617461899412),(1765,11363464594522804396052),(1766,828762947891437715),(1767,100617461932185),(1768,3456776132010745004018079223040450416768843780),(1769,12961311711839042777250506621497425924),(1770,846786653983331405525146026057),(1771,13872528070709923848247),(1772,292180146544152111757304176665),(1773,12064467880474358890500),(1774,855785096552431639),(1775,1531343176022507588),(1776,11363577191111498047517),(1777,96718788228420168709496880),(1778,96718530190178667668627501),(1779,96718788228421268221108256),(1780,102762421292397422382063641),(1781,557140121031308494659210322054),(1782,9408668240539964194969),(1783,15705219100),(1784,117654455762988),(1785,10957834409676634619940),(1786,107598788725701835930116137),(1787,136354072993912),(1788,136354542321708),(1789,13134617770966043172905),(1790,17047527468),(1791,13134590742771007823908),(1793,564565343267803042475728511001),(1795,77077544409622790849085592),(1796,139654621216887),(1797,123705527468060),(1798,15099854876),(1799,2081002),(1800,125908309147692),(1801,1794076),(1802,6420192104062886551686),(1803,17047691479),(1804,1148518521636176025),(1805,128657491935318),(1806,16711868629),(1807,2080981),(1808,139654621610103),(1809,16711491737),(1810,316949224232461206070432702496),(1812,1785032802502925537121267722952724),(1814,1148544911525994665),(1815,8634058121175798677576),(1816,1040455772025577635),(1817,8634058100285480402968),(1818,96718788444595699669458991),(1819,16644743288),(1820,9408956497308153471096),(1821,9408848384518078832693),(1822,631417430304224527546972577975),(1823,6752269531134546804870),(1824,90672277539926908315402269),(1825,126458199982199),(1826,9150314730021503279224),(1827,869290396399902854),(1828,1026930674324349033),(1830,1148520721598955670),(1831,125357748330601),(1832,15034130460),(1833,9408843898517953052806),(1835,837755296960454709),(1836,136354878636151),(1840,1148547113099509926),(1841,74225692909633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2353632,get4 s2353632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2353632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc23b80090d39 0x14243a243a58a4a 0x17041d2812909a7 0x17ec1a885250c3e) (w 0x14409680590606 0x187c2e083a486a3 0x218409483a58a4a 0x4b40288351114a)) (q (w 0xc0c02c85fb0bf2 0xc0c1b9834a80a3 0xc0c2cf8c7a825b 0x2a5c635840e8697) (w 0x39c4ad89990dd2 0x290454f87530ea2 0x4b448b86291c4a 0x13c448188dd0b3e))) (q (q (w 0x1e4445e81c109ce 0x4242f188a50f8a 0x12ec18185f90bee 0x38ec18f435180a2) (w 0xc7e18185fb00b2 0x8fc10a8e4d1119 0x1a5c1b280590576 0x1cb425d860f0ea6)) (q (w 0x4a4181805109c2 0x135c62d8be106a2 0x12ec307874913ba 0x2f84270831f0e5a) (w 0x103e181835100a2 0x81c1738487120d 0x254c26b85e1081e 0x1cb425d860f0e92)))) (q (q (q (w 0x1445f084e1063e 0x219a207c30306a2 0x103c439886d1bea 0x17ec307874913ba) (w 0xc7c39684d70976 0x1445f084e10606 0xc7e1818a2306a2 0x2624207c5b51065)) (q (w 0x178c30787531332 0x2f8427083f70606 0xd4402884bb0606 0x141e1818a23063e) (w 0x1384482834b11bd 0x4243e3891d09ae 0xc7c1a880510a0e 0xd946cc431f914e))) (q (q (w 0xe9c31487b71482 0x1efc51687cd06fa 0x137426c87b90f6a 0x14425d8351063e) (w 0xc0c02c85fb0212 0x240098e3280a3 0xcac5c28d44863f 0x3504028434b873a)) (q (w 0x7045f0887100b2 0x1f121a8c3030bf6 0x4241ce8a2d0696 0xd4418180590bf2) (w 0x1704269405180a2 0x2d84269c5250c3e 0xd4418185fb00a2 0x18c353405180b2))))) (q (q (q (q (w 0x1774028881086a3 0x7065f081c10252 0x21c2283ce530c45 0x70618185fb0382) (w 0x4a41d2c4dd0749 0x17e408487af101e 0x70402880590606 0x142e28881c080a3)) (q (w 0x132454f80e700d1 0x4b42f1850b1206 0x7041a888dd0b32 0x229431481090f8a) (w 0x1a618185f900a2 0x1a41ce8a7119d9 0x17e408487c5122e 0x1a602880590606))) (q (q (w 0x17042a38c55063d 0x1a402c822f1346 0x183a096c10900a2 0x1f0c26483eb138e) (w 0x2f0c3df85e10a22 0x70403480590a4a 0xc0c0848051045e 0x1664314812d0f92)) (q (w 0x1642928bc30f7e 0x14411781c100d2 0x1f3418181090f72 0x1640288e2d0212) (w 0x14411780691ac2 0x2d8426981c080a3 0xc0c2fd805100b2 0xa7c6f58b4480a3)))) (q (q (q (w 0x12dc01e861f145a 0x1054292812909ba 0x16629284dd096e 0x1f2c43a8129123e) (w 0x17ec0288e591566 0x42418186030bee 0x3d40838c2a80a3 0x3d62a78e3080d3)) (q (w 0x1cd2083c37305e5 0x1cc2084c0ed01ee 0x2072096c0ed01ee 0x706510884106ce) (w 0x183a07dc0fb0211 0x226c175410992d2 0xd459c87908607 0x11445ee40318062))) (q (q (w 0xb740688a8086a3 0x142e0fb830289a7 0x15b60d681b50c71 0x292a2eec0f70e79) (w 0x3f461545df821e 0xabc1e245e381de 0x19f61b987d48ce3 0x210234ec3750fad)) (q (w 0x2d7c04b46f590fa 0x2b22396c00b02e2 0xdc46da4743806e 0x226e20487e28edf) (w 0x61a4f2c09d0cf5 0x143c4cb4a1b837a 0x290619282f69443 0x29165c28e3f0629)))))) (q (q (q (q (q (w 0x292c528cb3d0c15 0x29b60de8e1494bb 0x29c602e81c902a9 0x25a54fc20b0c65) (w 0x3dc5388155037a 0x1a1c11041bd80ae 0x8ac12442218c62 0xdcc3f54ab38586)) (q (w 0xdf46f34ab590a2 0x20f2564ca45112e 0x25a5afc9371936 0x2dee12482c30596) (w 0x2df623780bb0951 0x279a338c3750ce1 0x4a40ad81590156 0x1bd61b486f48157))) (q (q (w 0x142e28582dd1aa1 0x11f250dc16f1435 0x2c742b445058a0a 0x17a42f288ca963b) (w 0x57405989e68bd3 0x10dc1fd89f10242 0x18c1978cc90872 0x232e07f87548167)) (q (w 0xf824f8c0cb15b9 0x1d3a4e6c9cd01fe 0x8341794bc38cb6 0x2f8615b8a3297bb) (w 0x27d655583eb13e9 0x2fae32783f10099 0x304641a83eb1051 0x34ca60ac3f10ab5)))) (q (q (q (w 0x30a618383090232 0x151c64580071755 0x316e2d9881e9757 0x16cc00880090d99) (w 0x31ee052867a98d7 0x2a6a680cddb0819 0x39c4ae4d0f92b6 0xabc1ba83bc9aa3)) (q (w 0x178e2f182f89ac3 0x2bca4b5c37312d5 0x14344cb4d798436 0x2bec241855a9b33) (w 0x14fc35b81d113ba 0x132241c57f16ce 0x343c3a946b79872 0x30561048c149a1f))) (q (q (w 0x2e826dacda1077d 0x101c67b4ddb8436 0x86c2c485691316 0x5c46b7801099ef) (w 0x35be2098baa82e3 0x5da6f3c33f0c29 0x35cc2124deb833e 0xd826b9c58f07d6)) (q (w 0x26226f5c35d1bd6 0xb0c6c04df586e2 0x31de06a8c769b03 0x285c658c0e91961) (w 0x88a50bc0e907e2 0x354c181422383c6 0x9326a9c6590c72 0x6b46a94e018452))))) (q (q (q (q (w 0x28c1408dd29c0b 0x28e1de83bf0f1e 0x36b26bdc21b1af5 0x32d463b49ef93de) (w 0x3f43884c7781aa 0x2ec0514cb581de 0x1eea051c01f0f7a 0xf6c1eb88b9155e)) (q (w 0xf5e5b185188177 0xf6e5e58d8714f1 0x5ae235846d02d5 0xabc0ff8a0d0775) (w 0x2abe28788a0941b 0xbe26c3c28b0ac9 0x40c00a4dd38646 0x143c6c840f381e6))) (q (q (w 0x389e0db86589c2b 0x121a715c3eb1239 0x2ce2716c469097e 0x12f46ea4e31967a) (w 0xf742b14e3388d2 0x132430343d987b2 0x38fe26e8b869c77 0x392e20a8b8711b9)) (q (w 0x17725a1c4f11685 0xadc2e945dd81da 0x395602e815e9ca7 0x3223bdc77b0915) (w 0x90a064c12b02da 0xd40178033163a 0x5b602582428257 0x313a58ecd1d1979)))) (q (q (q (w 0x6bc6264d1d8bda 0x16cc284884c989b 0x2fcc6b74e5b903a 0x1f9c1ba882c9cbb) (w 0x299a72fc5af0a12 0xdc47064a678b66 0x1a7472d4e0d86e6 0xdd462d469d8a2a)) (q (w 0x14543ec85090e8a 0x316e5338ba88e8b 0xdd464285b31069 0x396e28a87ef0a12) (w 0x31ae4148d9118d5 0x14543f1850906ea 0x440048e2e9ccb 0x397e28a8e5e9c5f))) (q (q (w 0xd846f580bf05f9 0x399e2db80bf8b52 0x12f45634e6984de 0xafc1568e049cd7) (w 0x256c4cc83bd077e 0x39b616b8bca9c0b 0x154a713c1af1c4d 0x333456345538b4e)) (q (w 0x333626581b301b6 0x12f44ae8991158d 0x279601789e49323 0x182a563c4bf122d) (w 0xcec67c4e6f899a 0x28ce0db8a3299f3 0xf0a738c10f1671 0x51a739c1b7057e))))))) (q (q (q (q (q (q (w 0xc2273ac1b301b6 0x6cc4b54e77992e 0xafc0da83c492d7 0xe409780969cf3) (w 0x5860b0835e825f 0xbb273dc59b0485 0x39fe06a8e7d85ba 0x922245c5eb0915)) (q (w 0xa5c0f64e8180ba 0xa5e2aa8bb683db 0x1772741c5111b31 0x1443c745dd81f2) (w 0x1ef602887bc8f1f 0x1bd2742c33b1ae9 0x17f457946f582f2 0xd4601a835095e7))) (q (q (w 0x2d0a719c5fd1c65 0x14466c4b4383ae 0x22ee02888ba99b3 0x1c8a616c58b1859) (w 0x18046ec47238bee 0x2c0e2708b029bb3 0x2dea029c05300ed 0x18046bc4077801a)) (q (w 0x35e62bf8dda96f7 0x31da0dec0030379 0x1445404c7785ba 0x2bae0288aea9503) (w 0x195a45fc051117d 0x15f44ff465780a2 0x116e6a6845a93ff 0x15026edc6291c49)))) (q (q (q (w 0x14426943dd87ba 0x15062da8e5e89a7 0x2c6263dc44f18f5 0x15fc69f4b1980a2) (w 0x36ee2fc8dba9a7f 0x25aa506c3711419 0x1804614496b80a2 0x1bd61da86f49853)) (q (w 0x35e26ebc6291bad 0x17f44ff4d798bfe 0x34fe2fb8d3e93ff 0x33da5c7c593171d) (w 0xdcc7024cf78bfe 0x28e17380a29c0b 0x20643e7894910b5 0x397e4a4883e9c4b))) (q (q (w 0x25723bdc3ef0ef5 0x1f5a743c0e706e6 0x4c615487d90fa 0x31c2824e898012) (w 0x254c4ee89a6818f 0xfac643866b0a0b 0x3a2e06d85910996 0x4ca58ec2031639)) (q (w 0xc8c57041338646 0x1a3634687369d1b 0x1cde01a80330acd 0x355255fcabf047d) (w 0x2cc26aac06300ae 0x273c6d64b3181fe 0x232a4e7c3711276 0xdcc6da48cb81e2))))) (q (q (q (q (w 0x22fa6dac1b301b2 0x16144034e8f81b2 0x16744714e918b06 0x2cfa748ce91102a) (w 0x1fc259fc2af1982 0x33063f587d91a5e 0x399a749c207149d 0xd9c59f4e958b66)) (q (w 0x3a5e2d48360967f 0x35de2348d77183d 0x354a59fc04b167d 0xadc40b4e99857e) (w 0xa6c5fa8b149d37 0x2c561938bf7012a 0x20625fac2270ea9 0x273a74ec2bb1b72))) (q (q (w 0x87457e49cf841a 0x3a7e1838309043e 0x2b02678ccf10e8d 0x17bc5404ea1864a) (w 0x1d244a984898912 0x164c26483eb0c12 0x2c00187569d47 0x41e07381069d4b)) (q (w 0x164c5c782e7134d 0x181a753c3eb0992 0xbca754c5930986 0x42a755c0e90416) (w 0x8d2756c0090022 0x17e452e423584be 0x22f43c889aa84bf 0x2e5e5cb881094bb)))) (q (q (q (w 0x3abe40d859b126d 0x1bba081c1031855 0x17ec30546ef8b72 0x140e28189ac9d63) (w 0x26b62fc8a5119f9 0x29462288cfd11dd 0x34aa759c32715ed 0x380c4074d2b89b6)) (q (w 0x45c3554e0390a2 0x29764778a5c9d6b 0x17d26d2c18b1b49 0x16b42d58363018e) (w 0xc45f88c009d6f 0x2942018c4c10942 0x376c4084bf188a6 0x80c11f4c019246))) (q (q (w 0x1bfc28c4eb98b22 0x38540814ebb945a 0x40e41982fd1902 0x175275ec5a511f9) (w 0x310475e4ebf8e76 0x16b414c85c69d83 0x3b1628a89209d87 0x1bfc763c5a51471)) (q (w 0x3b2e1be8ec98c42 0x31f2766c5150fad 0x39d43358ecf92a6 0x3b4e39d8e529da3) (w 0x1fe249ec5b51279 0x166c2c688130b6a 0x248c1ba8df89dab 0xfa45844df98fea)))))) (q (q (q (q (q (w 0xb6414186471b4a 0x2a0434483c50ea6 0xfa607080510c16 0x248a344cd7f1c35) (w 0x3b5e2668919145a 0x83476cc09b15d5 0x3b7628a89229db7 0x2c6a76fc953090d)) (q (w 0x16944cb4ee185b2 0x188451686230a52 0x3b966be8d689dc7 0x225c1be8ee78a12) (w 0x3ba6765887b06fe 0xd7c1eb81731dc9 0x3b2c774892487af 0x206c6ed89369dcb))) (q (q (w 0x25346c24ddb9b72 0x2f82774c5930c1a 0x13346ed4be18c52 0x225c1b481b31dca) (w 0x14543fb837d1dce 0x246c75989391d96 0x3b2c4928ee51d96 0x3ace7658c1c9bb7)) (q (w 0x3acc0d98aa507d1 0x3b9417f88ff0f52 0x24e42668ddb10ba 0x2cec22e43e99d96) (w 0xdc41b2883d112e 0x117470b83e888bb 0xdf448d8ddb10ba 0x36c0c043e99d96)))) (q (q (q (w 0x145449241818366 0x1d244e1893688bb 0x3b2c1f48c7d12a6 0x3acc06d8ecb1272) (w 0x17d45e4847c9bb7 0xdfc2d3887b064e 0xf5c28788971ad2 0x225a1ebc37d0a2a)) (q (w 0x2c6c6b482d91afa 0xf5c42e80e10a1e 0x11a4250837d08fe 0x1fdc6ed83e90982) (w 0x25d443d43d79d96 0x2494773889706fe 0x11f66ed8ecb06fa 0x19e444b81610301))) (q (q (w 0x2b2c58d870505b2 0xfa4260846906fa 0x11f442e83d701b6 0x15d42a941619d96) (w 0x1c1c59c84070b6a 0x45c2e48e750cd2 0x7b42fa826304ce 0x31c1ae887b1642)) (q (w 0xd7c4ba89731676 0xdd444b885d107a 0x376c759836906e6 0x1284765837d08fe) (w 0x5860b083e90982 0x248a0c0cdc10da5 0x381c5cf41ed899a 0x183c30585f710ea))))) (q (q (q (q (w 0x6dc28e8e2687af 0xef41708281035e 0x254c57a8305077e 0x1d4c3a4896d12b6) (w 0x584758825f0e8e 0xef2170c1170982 0x42615d859b0212 0xc5a0c0c1811535)) (q (w 0x397420a43e9874e 0x2c5411b447d9576 0x154e38f83ba8a3b 0x29322e4c099009d) (w 0x10c74f46798b0a 0x1aa4588896d008e 0x1c7e736804385ae 0x293642b8dd910e9))) (q (q (w 0x182c7588051107d 0x215c64f8850962b 0x1b3c3838e6d1092 0x147a590c6d103a2) (w 0x38f228fcc230e26 0x1c4e57b84db0a4a 0x187a57bc5931b09 0x14242928b3b9d8e)) (q (w 0x1fcc31482e10fd6 0x1f943b287df0fb2 0x36e43e942e18a2a 0xb843f986290212) (w 0xb8628a8161099a 0x39743f18d2b1981 0x1f4c09b8abb08fa 0x2c7455d87e288fb)))) (q (q (q (w 0x25cc3e9847d0fde 0x145470587f308fe 0xb843fa897508fb 0x16bc51c42e18a2a) (w 0x2b5a5cfc91d0a1e 0x2c764908811163a 0x69c2968ae911bd 0x16dc2d286210c3e)) (q (w 0x2c7456b855504de 0x143c4918b9f12e6 0x37ec68e8bfa963b 0xb8458e4bc98b22) (w 0x308e5df8928963b 0x143c64fc5af132d 0xef415b8ad69a3b 0x1634307875312b6))) (q (q (w 0x143c5cf89210c52 0xb8458e84cd02c2 0x3b34170c2e10fda 0x2e7e28d86bc963b) (w 0xb861708b1d10a5 0x217a58ec2d71501 0x25426c2c2d705b2 0x1f643fa8e6d1296)) (q (w 0x376e76287f29b83 0x2b3a70bc6291cdd 0x385c4914e27841a 0x38f60e887491c2f) (w 0x1440f686b31c2d 0x37644884e1781c2 0x3b162d7891c9d67 0x1ac4381848d07d6)))))))) (q (q (q (q (q (q (q (w 0x21c44cb88df1cda 0x385c0708ae912ce 0x21c270bc50f0a2a 0x58428a8e171d66) (w 0x1fac5f987ec9c2f 0x385c3ec8dc11bb2 0x370617081611bb6 0xc00684450891)) (q (w 0x5ac58d4ddb8016 0xd6412b865d0ce6 0x259c16c8aff06ae 0x5ae1dd81af036e) (w 0x38426686b312a1 0x1ace1d38ec88ce7 0x11a42608ee10fb5 0x1fd45f987eb0d66))) (q (q (w 0xb8407085150ce6 0x2c6e49086739b82 0x247446f8b8d1021 0x223471e8c1e9c2f) (w 0xadc0b54e3d80a2 0x1c0c35486c101c2 0x1b4c3ca88f10d62 0x5ae0b08c1f0c82)) (q (w 0x5ac759c50f15ad 0x1acc58d8e3d0d6a 0x1fb43398dc105c2 0x2c74491416b8ce6) (w 0x32842b542e190e2 0x17fc2f785eb1506 0x2a4464346738436 0x25a47374a918776)))) (q (q (q (w 0x336a58dc161077e 0x23e258eca2d0a4a 0x2c74650c5c10a12 0x38b258ec5250c3e) (w 0x45c73a866b12a6 0x133458e8877122e 0x2c760b580db126a 0x149430f85091d79)) (q (w 0x17ec4d283d699b7 0x18a41df8b1b0da6 0x58409b8cdb099a 0xf5e0b58b1d0366) (w 0x130466dc1171da1 0x370606d88791232 0x37043148b611635 0x5ac0d98b1d07ae))) (q (q (w 0x25364a68ad487af 0xeb42928bf90c3d 0x32846e0ca2d163b 0x2b72650c5250c3e) (w 0x36c2918c23127e 0x187c1d68bf8927f 0x245c0b5893f0c46 0x146c671493f9942)) (q (w 0x1704551861f080e 0x17e449f850911f2 0x24d42668ca1122e 0x24fe1eb816b01b6) (w 0x1882650cdc107ad 0x3b3c3684dc19d82 0x3b8442d8e9d0776 0x11a46e083a7112a))))) (q (q (q (q (w 0x6cc0b08ca11232 0x5ac1eb893f01b6 0x3b5c58e89189943 0x2c761eb8ca10982) (w 0x216c74e89550775 0x2dbc1d388951dc2 0x2464234850911fa 0x36c0d981611c72)) (q (w 0x2c740b583d7127e 0x2994582861e87af 0x239c48c84110a4a 0xf5c25d84cb0982) (w 0x178476f43d7963a 0x18a41df8b1b0da2 0x58449f83d7099a 0xf5e0b580db0366))) (q (q (w 0xf5c49045e19246 0x8bc1918d1a927f 0x214c48f88711cea 0x17dc2fd866d1802) (w 0x25ac1df8b1b0da6 0x7b42f0893f0c52 0x5ac0d9816107ae 0x24540218d5083db)) (q (w 0x23bc45e885111ba 0x10e72180db10de 0x37644248ccd10a9 0x7b21ebc161022e) (w 0x12c2a945e192e6 0x203c748821b0576 0x21bc48b88dd122a 0x331c28d8d588aa7)))) (q (q (q (w 0x11a406d81b3022e 0x255615d8a90927f 0x24fc43387fd10ee 0x6cc0b085e10aa6) (w 0x7b45f98e4302d6 0x244a2a9c1ed1576 0x245c46e880f1d16 0x299606d8cda927f)) (q (w 0x1ff443b8e8b10e5 0x2fcc49f8a6510ce 0x154c4b98abb1cba 0x154e0f6816b08fe) (w 0x21642da82b71039 0x2c846ec83d70776 0x147a548c1b302c2 0x19b471983db1842))) (q (q (w 0x1b4c38381d112a6 0xadc1dd86cf0da2 0x2c1c43985b5103e 0x218c41f886710ee) (w 0x10c0188a4d1522 0x390c06d81610366 0x2aec0b584151a56 0xc609b81ed0aa6)) (q (w 0x198421283eb1225 0xa042e785cd1972 0x11c3c783bb042a 0x44c4b686e90da6) (w 0x1aa435886411622 0x36d46a882d719b2 0x21bc48b885111ba 0x158406d81b302c2)))))) (q (q (q (q (q (w 0x85418640438826 0xf5c73a8cb90cd2 0x2922186c161022e 0xadc53783bb07ce) (w 0xf5e0b085b5103e 0x26641dd82ad1d31 0x39ac08a870512b6 0x21dc1eb8873199a)) (q (w 0x1dd4434883f10ce 0x6cc0b0830d10c6 0x2fcc209804301b6 0x5ac2a98abb0062) (w 0x264c735403183da 0x23944948817190e 0x5844aa404381b6 0x25d40f641158366))) (q (q (w 0x344c0f6430d8062 0x45448b43d78062 0x105438988dd101e 0xf5c55d81ed02d6) (w 0x204a1edc1ed0062 0x215228fc7fb1aee 0x7444a98c1f1cd6 0x36c28f8c870cd6)) (q (w 0x205c16c8e288a3f 0x3b843fd455390b2 0x6cc08a85528cd3 0x370c60f455381b6) (w 0x239442482bb0cd7 0x1acc44a86690aa6 0x36c0d981611576 0xc40f6860302d6)))) (q (q (q (w 0xf5c1ed8469061a 0x203c5068df087af 0x155430884db10a2 0x2fcc70143db82c2) (w 0x36c0d9847f07b6 0xc4689830d02d6 0x28e21edc1ed1576 0x184c2b9830f1882)) (q (w 0xba22a9c5af0a8e 0x212415d820705b2 0x10c28f880711c2 0x104c35988950aa6) (w 0x344c55d83db0942 0x584018830d07ae 0x180c0b580db0366 0xc60f6896703da))) (q (q (w 0x2304478871f10e1 0x454490404380a2 0xc40b588df1022 0x2ba40f642e98bc2) (w 0x10c46f42e985d2 0x6cc0b08ae910a6 0xc40f6816b01b6 0x7b448f896705d2)) (q (w 0x299448840438062 0x10c0cec19d10e2 0x38aa021c16b0062 0x198441984250b6a) (w 0xa042e682b70b9e 0x1b4c023878f0776 0x2c44089896d0dd2 0x336435486b10c82))))) (q (q (q (q (w 0x24847368db505ae 0x584429887111be 0x2ba42b080db0366 0x5ac25082e912ce) (w 0x10e021803103da 0xc4021819d02d5 0x11e0f689750087 0x5844298d950cd5)) (q (w 0x11c68986b3112a 0x5ac0d980310086 0x1832018c1ed0c06 0x14246b440439342) (w 0x2fcc49c40478b66 0x7fc6fe416b8062 0x11fc4748da913c6 0x159a0f6c0311036))) (q (q (w 0xc457242e992fe 0x21ec27789b2861b 0x1fdc08a8a6511d2 0x24e4186881b0a2a) (w 0x5ac48d84c1126e 0x1e0443d41158062 0x246c08a885d1bb2 0x5ae018816102d6)) (q (w 0x21740b58abb03d9 0xc449b8939022a 0x259208ac031124a 0x382458d89250366) (w 0x36e401881150c06 0x254c4ee8af682d7 0x7b62c9860d0e92 0xc408a8aa502d5)))) (q (q (q (w 0x584084893682d7 0x5ac40d8115099a 0xc408a8aa50062 0x5844b5896482d7) (w 0x5ac42e8925099a 0xc45528031022a 0x14a42594031822a 0x107c59c411588ee)) (q (w 0xc36070850482d7 0xf5e0188edd1bf1 0x214a1edc51510a5 0xc44b985058d3a) (w 0xdc4759451f87ae 0x1fb40188e0d0aa7 0xc428f83731c1a 0x3a5c0c282fc8a3f))) (q (q (w 0xf6c0c2c50f1472 0x14b62968b3a87b7 0xf6c44a836715ad 0xf6e018850f0a2a) (w 0x143c1ed837115ad 0x2da1edc0310a2a 0x9dc22b82fd0046 0x7c4517826904f2)) (q (w 0x140462a83611bb6 0x77428c844709fa 0x8e1d484a117e6 0x1d142658a65127d) (w 0xe9c2a08e6508fa 0xf5c1ed8ec90046 0xed423f80310a3e 0x13dc30841dd826e))))))) (q (q (q (q (q (q (w 0xed409b802303ba 0x3b241ed851f08fe 0x6743f6402387ae 0xe9c0118ae91576) (w 0x14141ed83d71d92 0x382c3f640238062 0x22541b38369033b 0x1fb20eec3db0062)) (q (w 0x77401183731c1a 0x189a011c03107b6 0x7761d4835d0532 0x11841838c970df1) (w 0x269c61886f707e2 0x1d1c4b685fb1dd2 0x176c3a489dd12a6 0x7c6758874f0d06))) (q (q (w 0x9a6306897715e9 0x4440f1801b0c69 0x1e3c4fb80bb0226 0x214c07086571612) (w 0x58423f813711e2 0x7c205dc4cd186a 0x143c51f41f18b1a 0x14542a9885284ef)) (q (w 0x1fca0c2c031030a 0x318213ccbc506ea 0x1dec243811308d6 0x20b406d8e750b42) (w 0x16cc75642998faa 0x277414c43d785fa 0x1d4c3a4864712a6 0x375c15b82ad057e)))) (q (q (q (w 0x9e42c683d713aa 0x396c3a285090bf6 0x58423f81370a82 0x61401184cd0062) (w 0xa664c0895084f3 0xa621ebc2791241 0x20cc3148375056e 0x8e214cc1610062)) (q (w 0x13e4208824d03de 0x11dc08a81dd0972 0x24444cb852918aa 0x5340878117007e) (w 0x1d4c2d986471cea 0x1fb443888111d62 0x13345ac862908fe 0xa6417e80cb02c2))) (q (q (w 0x180c0c2827907ae 0x53615181370046 0x2694758893d0c1d 0xa640a683c30da6) (w 0x58413c83d70c52 0x5360c28023099a 0x7761ba83710fad 0x7be0ee867d1039)) (q (w 0x7bc34e837314cd 0x9e60a681850062 0x53442c83730fe5 0x1f6214cc031030a) (w 0x26643a3896d0176 0x39cc3a489530c8e 0x1d4c4ad83c3055a 0x18a40b084cd162a))))) (q (q (q (q (w 0x2ec1b988528177 0xc40a682790532 0x7c205dc1850046 0x1f7c26687f3129e) (w 0x7c43f9414d8eca 0x1fbc0a687d701c2 0x1f7c3b287d90a82 0x6dc1dc83b710d6)) (q (w 0x61405d81b3035e 0x8c266803102c2 0xd9442940238d66 0x40a05dc515111a) (w 0x1454446879706ce 0xc405d80230062 0x16cc44340bb8046 0x2ea462d83690a12))) (q (q (w 0x22341b487ec8207 0x8c05d81030062 0x2ee22e80238062 0x1fdc1ba80471079) (w 0x249401180310176 0x8446a740238046 0xefc4b787bc8063 0x2ee75a895c808f)) (q (w 0x36b20a6c1e30425 0x5e462c4161841a 0x333c48841858046 0x61628b818483e3) (w 0x20ca13ccccf10e1 0x243214cc82f199e 0x20421dbc0231c6e 0x17b42b543b9999e)))) (q (q (q (w 0x1c2c35f865f0616 0x24421ebc5ff0e1e 0x1fb21edc90509aa 0x2c0222ec7e9199e) (w 0x1172235c8951752 0xedc0c2845d8046 0x8c70e8c0c88fb 0x324455d88da89ef)) (q (w 0x213c06c80bb098a 0x21b4481837512e6 0x6cc0118137105e 0x36405d44f989ee) (w 0x6cc25d84e510a6 0x9e427b81f10c22 0x11f427c897303de 0x20320f8c185076e))) (q (q (w 0x14b213cc0231c3a 0x1444764850d0756 0x205c15b846b08fb 0x1fe40d98279101e) (w 0x203440c87fd0fa6 0x6160c2802303e2 0xedc0c28d131019 0x344c0c241f18046)) (q (w 0xedc0f883b9076e 0x7c606c895c830b 0x18ca13cc6ab12b9 0x1ac0c141e583ca) (w 0x1e242848904876f 0x8c235c5b30773 0x13e62d98e8289ef 0x26f227bc18509ee)))))) (q (q (q (q (q (w 0x4ec6d045058bee 0x22fa023c047077e 0x11e023813d0286 0x130c2fb804315e5) (w 0x52e0c5814a827b 0x159a28cc2070489 0x147e2fc84090b0e 0x3a6a296c1d71249)) (q (w 0xdfc6344541855e 0x208c10188008aa7 0x35c40ad456b9152 0x1de11380768b9b) (w 0x34022e7c2b31d71 0x11a452584a50232 0x27b473545e1897e 0x26946fd86088c6b))) (q (q (w 0x16da32bc5910e42 0x16343044661888e 0x2dca335c0510cd3 0x8c3e8466d899e) (w 0x3154744467d921e 0x14745fb469d8b5e 0x15ec512451d864e 0x121c2f58dfe8d57)) (q (w 0xbaa37bc95313ba 0x1be616c820d06d6 0x3972389c1650c65 0x1c7e3088be709ca) (w 0x7ca3a2c18b13c9 0x34bc48141f384d6 0xd74761862084d7 0x1b6e36d86fa8f03)))) (q (q (q (w 0x26aa443ccc3114d 0x156a49ec2bd0556 0x14fc5ff8a7d083e 0x25843218597040e) (w 0x34a220fcafb0d5e 0x37146bc830b051e 0x25c45fe493f8436 0x2556028853f0afe)) (q (w 0x37420b6c58b02d9 0x18324b2c2df0716 0x260c57d49678b2a 0x18424b7c5fb0b2a) (w 0x2282248c5470922 0x37cc53e49718b66 0x25de29f83eb0b2e 0x310c4bfc1ff047d))) (q (q (w 0xaf412149819046 0x7c1738d189327 0x88e11e82229343 0x8f613a844d0ab9) (w 0x176a226c6290cd5 0xadc314860f0e96 0x278e2c68eda93ab 0x21424f2c37117b9)) (q (w 0x3a3a4f6c0510bf2 0x14c43114a0d822e 0x28966a386208a63 0xc2c183818f023d) (w 0x18a41b28ca4823f 0x302251fc2d900a2 0x7541c94a49977a 0x12d2526c3d5079a))))) (q (q (q (q (w 0x88a091c4790246 0x192c04484090d16 0xa2c4ec801b013a 0xbbc0a481471b4a) (w 0x191c6c9830b1672 0x1c144b687071332 0x38416b80510dfa 0x280c48f401b822e)) (q (w 0xa4202408996e2 0x27ec4e6815a8053 0x135c1978129014e 0x18c12744b580c6) (w 0x273625f89ac89af 0x1ef2532c0cd1cf9 0x144448f4a6786fa 0x2a465d78bb094fb))) (q (q (w 0x2bc404b807904d9 0x9b64a4885680f3 0xcbc0908a7119d9 0x2bde7408cec95cb) (w 0x3412582c32f044e 0x29043e54b11864a 0x29f448488ab0046 0x1660948058962b)) (q (w 0x3f458dc4050865 0x2c5661d8b14963b 0xf541e7839b13bd 0x2340568d6a9643) (w 0x183437b874896b3 0x198a37bc4cd01b6 0x2f225b9c5090b66 0x2b3a5d8c2b3153a)))) (q (q (q (w 0x287429846358c6a 0x1e7c0ec8b430a76 0xe5c51645318a4a 0x44c0d581469793) (w 0x36940c6894497e7 0x1d1c383896d028e 0x251608987530c8e 0x14245fbc5af0cc5)) (q (w 0x144437b89089803 0xcdc3e5892f0b36 0x24c458a88750bf6 0x300449382030672) (w 0xcd440a8b73106e 0x14543f846f785ee 0x1bde48f86f71813 0x247a606c9691bc9))) (q (q (w 0x9b440a4c1f9802 0x1d4c4ad83bd0576 0xdfc17286291bae 0x1bdc4558b1510ea) (w 0x249c28a8103125e 0x242401187cb183e 0x22ac448891f14fa 0x330c48f41038dee)) (q (w 0x24c448480230f96 0x29f437b88ab0206 0x9b607e82fc8207 0x30042848e950cc5) (w 0x40e48f81030a2a 0x94a331c2270495 0x287428346f780ae 0x20561a08a4c8a0f))))))))) (q (q (q (q (q (q (q (q (w 0xbca58ac4e11681 0x8607484890042 0x27aa244c1ff14f5 0x33b20a9ce4702a6) (w 0xe441ae4b4180ba 0x25041068bd09863 0x30d6056815497a3 0x18b2620c39716e9)) (q (w 0x391a316c987041a 0x2b2a1e5c3cb0cee 0x245462dc4690036 0x24cc5f388751a56) (w 0x1e7420a88e30996 0x215c48f87cb11ea 0x2aec48f48f58206 0x333c48448f591ea))) (q (q (w 0x23d648f88f518c3 0x23d4455802318c1 0x247a47ac7cb123e 0x30044a04c6196e6) (w 0x1440e887490c1a 0x24c4266810310ae 0x300648f87cb11ea 0x3846308bd1106d)) (q (w 0x215c60f8927099a 0x23d44988c010206 0x318441b47cb8f96 0x2f4653e890891eb) (w 0x2b0c49847cb8f96 0x30063e5891f1587 0x1be2630c44719b9 0x14449389411426)))) (q (q (q (w 0x31845fb810310ae 0x247c49786291266 0x2246600889111ea 0x215c54080e71811) (w 0x28ba5fbc91f0206 0x245451685251686 0x1e7c26484bf11c6 0x97a600c91f0f96)) (q (w 0x188c333851b023a 0xe9c0c58637122a 0x21d449d802100b2 0xb744ad899912a6) (w 0x1d4c3a482d705b6 0x30045f0860b17ee 0x23243ce892f0c52 0x4dc499889100a2))) (q (q (w 0x215c1b889090f96 0x247c561891f0206 0xc0a02cca7d0f96 0xdc4269856d153e) (w 0x26644ee862c8607 0x20da31bc7530e92 0x16648f805916e6 0x199e007850306bd)) (q (w 0x188c3338b2d06b9 0x1a342df46678c42 0xf3c16783928d1b 0x32921c9c341149a) (w 0x360c498479d80a2 0x21d61068634906f 0x238a448c4c91715 0x1444998531171e))))) (q (q (q (q (w 0x215c10680591156 0x1f2c48f84dd0206 0x14c65e88c1f124e 0x29f4484894115b9) (w 0x20dc2988915183e 0x247c3e580591156 0x1fc428a891e80b3 0x16453e890901ce)) (q (w 0x16647a810310ae 0xe45978e4d0f55 0x24c048808b0076 0x149471f41038eee) (w 0x1ddc1908d4c8a63 0x1fc65c6879a8f97 0x2c388839d1711 0x1ddc41bc00d0006))) (q (q (w 0x22ae731873e90af 0x34001800b10ae 0x1e9c667879690af 0xe7418a485790ae) (w 0x3a94011877f065a 0xec0068039156e 0x7442cd89ca9193 0xdb407382ed0ed6)) (q (w 0xb64194832b118e 0x2e14516871b00a2 0x1f2c1ce85150ee6 0x23243d386290efe) (w 0x215c39a81030eee 0x34001800b0e22 0xc005875b0f46 0x332c4dd47cb801a)))) (q (q (q (w 0x24404587971192 0x215e3d387770126 0x2440118ccf1375 0x3a943ad808b0126) (w 0x1ddc3d388570666 0xc00587110e7e 0x16d43784857801a 0x3a4c54688c78f36)) (q (w 0x1e5a464c7531332 0x232430548e38a22 0x14400680030016 0x12fc29887929193) (w 0xcbc3b9876b1192 0x1cd40118763193a 0xec01c879711c6 0x1f2c0818777007a))) (q (q (w 0xc00587110e7e 0xe418d8857001a 0x1ddc41b87770076 0x2c001875a8207) (w 0x14943d54531801a 0x12fc3c98797096e 0xe400588e30e6a 0x12ec01e800d0006)) (q (w 0x1eae16b879c8eef 0xd423e5c58d0bb1 0x2bd4185828b0436 0x2e4a1a8c1170bf6) (w 0x111459d48378096 0x34001800b0e22 0x1e1404f8240888b 0x11a425c879290af)))))) (q (q (q (q (q (w 0x12e601e803908ce 0x1d244a9894f1c59 0x40c2fd87770c16 0x1c4429284449193) (w 0x1e4c00680030016 0x23264648531088b 0x24446488e31375 0x29ca464c08b0126)) (q (w 0x1cfa471c0910016 0x55c0d481d91ada 0x1d8c54084e70196 0xe40058c2f06da) (w 0x14c401b800d0006 0x1d4c4cc895b05ae 0x1ddc46487730c16 0x1c6a39fc1030bf6))) (q (q (w 0x26dc39f88f58a26 0x14c4001800b001a 0x242628a85308e7f 0x354248ac189077d) (w 0x242438d891f86da 0x2c4db873f0e6a 0x1d4c4cc800d0006 0x1ddc46487730c16)) (q (w 0x276a39fc1030bf6 0x3644dd876309ce 0x22c01b803901ce 0x249e06580930122) (w 0x1ddc16b8a8111ea 0x14c446487730206 0x1dfc001800b001a 0x2d6c4c488c691eb)))) (q (q (q (w 0x1d8c0aa83410ed6 0x74c47a87351cda 0x2a0406589270e36 0x3400180390016) (w 0x266416b8531006e 0x23243b9860b0ea6 0x1dfc08185fb0eee 0x1dac164824c918f)) (q (w 0x1bc42da879b12de 0x242438d892706ee 0xc005877f118e 0x14c401d8037001a) (w 0x40c3bb88c90ee6 0xdf4471835e8f37 0x55c4ad81a9077e 0x1d8c27380370072))) (q (q (w 0x26646a889bb01b2 0x22c04980910ea6 0x2a0406585fb0c16 0x2c006871b06e6) (w 0x1ddc16b879b0006 0x1cfc08188c90ee6 0x284201bc9090a62 0xbd2045c1ff0b12)) (q (w 0x32c06d8763066e 0x34484871b15ba 0x1122048c0030016 0xc005875b0a12) (w 0x2442224093801a 0x16043cb85110e6a 0x2c3888e6100b2 0xf401d800d0006))))) (q (q (q (q (w 0x2e6a048c7a30126 0x26dc25c84b706da 0x27a43c98bc90a4a 0x2443b982d7124e) (w 0x1c4473080590b02 0xf401d80390f46 0x24c484871b0206 0xc3cb85110e6a)) (q (w 0xdc455800d0016 0xde001800b001a 0xb5c4c3820d1b11 0xdc30887a68073) (w 0x2461cb86208077 0x8ec6978bab0f3d 0x106408182ff007a 0xce43b587730fe2))) (q (q (w 0x1dfc01b87a70686 0x2c00187350046 0x158420a403d801a 0x40e2b084168127) (w 0x16220ac54700b1 0x15844a044178a9a 0x11262b78058888b 0x16225cc57300b1)) (q (w 0x15d402c45318ae2 0x15362bb80588a8f 0x171a11cc5610471 0x158411b456f8ac2) (w 0x8be1178058846f 0x1622a7c54f00b1 0x104402c45718b82 0x8c611880588823)))) (q (q (q (w 0x162114c22900b1 0x8cc02c422d845a 0x15ce50180588467 0x1622bac9d300b1) (w 0x2c9402c457794c6 0x171e59b80588b83 0x16238dcaa300b1 0x320c02c473f98f2)) (q (w 0x1dae64580588ec7 0x33a2353c6a700b1 0x15846ac47738ac2 0x10b621680588eef) (w 0x1623bfca6100b1 0x28d402c47939656 0x1d663ac80588f2f 0x1623cdc5611b1d))) (q (q (w 0x2db402c406580ca 0x1e8e58180588f3f 0x16207ac0f500b1 0x32ec02c47f194de) (w 0x231e73080589157 0x162302c60500b1 0x158471048c996de 0xe961d2805891c7)) (q (w 0x16247acbdf00b1 0x2b8402c49099c0e 0x24be4d18058924f 0x162498c5611cb1) (w 0x33cc02c45c58b8a 0x250660c80589267 0x1624b7cbe900b1 0x359402c49a39756))))))) (q (q (q (q (q (q (w 0x26ee6b78058936f 0x392a4e9ce0100b1 0x359c02c49db8ac2 0x28d674680589407) (w 0x3302099c13300b1 0x15845fc4a618ac2 0x1e062b0878094c7 0x16228ec5610a39)) (q (w 0x1c7c02c44918922 0x15862b08ec280b3 0x184a01bc0370f4d 0x1b3426d8731007a) (w 0x13cc3ab84e509de 0x3400580030076 0xc006875b006e 0x2e61580038016))) (q (q (w 0x26841c082a70779 0x7ec4ad8a81184a 0x182c3a9899905d6 0x3616c836b00a2) (w 0x14400682b51465 0x2a440a4400d86d6 0x1a5c3238c470096 0xee1bb8dca806f)) (q (w 0x183201ec40b186d 0x2d0c50e42b5899a 0x1c7e0018525145a 0x2aa23d3c203171d) (w 0x1bfc47c49a18986 0x1bfe456839716ea 0x287a04bc003012d 0xc4c24a1f8006)))) (q (q (q (w 0x66e001819a930b 0x2862232c00308c9 0xc50e4a198006 0x28be0018a2e943b) (w 0x2d32519c0031689 0xc1ad4a6f8006 0xf8e00183e286b7 0xf7a1f2c00307c9)) (q (w 0xc57843df8006 0x29f60018c0494e7 0x301a548c00318e5 0xc0df4a9f8006) (w 0x2a8e0018ce6837f 0x277a0cac0030329 0xc3ac49df8006 0x1a600180688eb3))) (q (q (w 0x391a55bc0031a89 0xc2e24ac38006 0x178e00185e28b8b 0x2932059c0030165) (w 0xc34e4a4d8006 0x29b60018a6c8d3b 0x141a03cc00300f1 0xc40a45078006)) (q (w 0x54e0018152902b 0xe4a1e5c0030795 0xc59043938006 0x2b8637f88928007) (w 0x2482578c50111f1 0x28ac6f54af58a22 0x245a581c00f04ca 0x2c8620384111b36))))) (q (q (q (q (w 0xa146df80450c79 0x102c39486430dc6 0x45c08986a90d5e 0x22ec4fb8bff16ae) (w 0x14fc16b805101c2 0x25845fe46e38436 0xa0c04f8dc6964b 0x2d9c0c78a7f1b7e)) (q (w 0x86c16b80510616 0x27c6ce8690813f 0x2de447b87a10d76 0x205c3cd82e50aaa) (w 0x2c9640b8b2501d2 0x63c1418b99023d 0x1a5c5b38b7b14fe 0x1c74393896d0e52))) (q (q (w 0xfac4bb855b0092 0x14fc16b8051185a 0x1e8406a8b250436 0xb942aa8b7911ee) (w 0x27a024c8170f36 0x25b43218961182a 0x27dc20f86a90d5e 0x2de447b87a10092)) (q (w 0x1e6c29f82e50aaa 0x2e343714049902e 0x23dc3d0879b0092 0xb942aa8b79102e) (w 0x1c1c39484348093 0x2ce43758ad4823f 0x24da20fc4090bfa 0xd1c45687cd09ee)))) (q (q (q (w 0x10d611d86030686 0x190c65e8ceb11bd 0x3640ff803b0d5e 0x180c4538921030a) (w 0x145c3f68aef0f8e 0x1b8e49284f91066 0x13e437183970ccd 0x237a371c9250a2e)) (q (w 0x7fc159803b19a6 0x248469a881119d6 0x1f1c28b87ed01b2 0x248467088de8dd7) (w 0x1a440e88df48f37 0xb6446f892117ae 0x61467581ff055e 0x180c41986eb114e))) (q (q (w 0x2bbc37186b50f8e 0x16d448e4185924a 0x61627c81848dc7 0x21c2375c36b081d) (w 0x324462d897797ce 0x24143ca88f11222 0x2bbe0c287c7114e 0x1e6a4bbc977114d)) (q (w 0x27dc357864315d2 0x1e6e070881103fe 0x385a592cd35114d 0x1e6c41985b515d2) (w 0x1f1c5778977164a 0x229c1a28185120a 0xd1c636876a8f37 0x184c6c584f50666)))))) (q (q (q (q (q (w 0x35ea27ac4150c22 0x7fc1b88b470d2a 0x293c35988948d2b 0x25de19986128ed7) (w 0xccc43886951241 0x13d471188110c26 0x2bbe48280230f8e 0x24845678acd11bd)) (q (w 0x1abc4b080230f8e 0x1dac4384b25841a 0x24943018b2502c2 0x2bbc48e820d06e2) (w 0x1dae0c289050f36 0x237c1f585970ab9 0x41c3578961159a 0x1b8c01187c7040e))) (q (q (w 0x3acc3f68e231022 0x8c3e3876b1066 0x6160c289050f36 0x361a051c9150145) (w 0x1e741c785ed0b7a 0x39c6a881b5147e 0x26643a387290b02 0xadc1e2893b0316)) (q (w 0x1444de875312b6 0x49404b476b86e2 0x8bc26b479b837a 0x18b2577c32f122b) (w 0xcbc493462d86e2 0xfec114875a964b 0x1cfc3d185750246 0x241425d84bf16ca)))) (q (q (q (w 0xacc4bf4b2b91be 0x143c620899692ff 0x21c44fb80e70fda 0xa8c53f434b8696) (w 0x1fb2596c3d11192 0xbbc41980e704ee 0xd2c44682d9151a 0xdac56b4b2f9332)) (q (w 0xb5c1a582eb111a 0x15321a5c44710e2 0x105c2b8873f042a 0x2cb41be8483060e) (w 0x1aa4357896d0c86 0x12fc26480510696 0x2884762887105ae 0x1d4c30683b5147a))) (q (q (w 0x166c48287c7165e 0x172c6bc434b80a2 0x18742a6448394fe 0x43c044879f0be6) (w 0xdf418387bd042a 0xb5c5b884bb00a2 0x2244cf86228113 0x182439784830e7e)) (q (w 0x342c354896d16ca 0x39c4fb86af0c86 0x183426484bf0fda 0x241459780510ea6) (w 0x86c2ba40898b36 0x16d4419897f042a 0x1abc3218089123a 0xd2c3f680e713ee))))) (q (q (q (q (w 0x18345b88b6510e2 0x166c3e38b2f0ea6 0x2d946a0890500a2 0x249459787530c1a) (w 0x166c3e3890500a2 0x2472044c1851246 0xd2e10381ff081e 0xfc404f40898112)) (q (w 0x2260448920881f 0x2232241c37717b9 0x5422e5c36d149a 0xd0456189eb0456) (w 0x27ae1ce892482a3 0x5461a0815107a6 0xc1c10a8e811439 0x28f61a0805106fa))) (q (q (w 0x237c0318a3b0c41 0xf4c561842d1556 0x25b43a48925147a 0x21c46a886a903a2) (w 0x22342e582d902a2 0x24140e588150fda 0x24920a8c9230682 0x70c1678341143e)) (q (w 0x224408815113be 0x652044c1850f8e 0x29dc0018cc50522 0x282a0a8c39106ba) (w 0x24940caca57034a 0xf320d2c32913be 0x24941ce81a50652 0x70e5dd86a8834b)))) (q (q (q (w 0x18c4283864d0b91 0x7f408b81111222 0x32c458481471d4e 0x191c4a989dd13ee) (w 0xad43a987491332 0x20cc2da891d0b1a 0x6a40df87ed06ee 0x1443ca88c107a2)) (q (w 0x6fe16b84cd01c2 0x160431188c9133d 0x70c3a48911056a 0x170c4cb41c383a2) (w 0x14ac29489df037e 0x257411d86210c46 0x38402882d70386 0x244400d8c7c837f))) (q (q (w 0x3843ca88f1037e 0x1844e941bf899a 0xfac74f88df00f2 0x25b44cc830d1962) (w 0xad43a387530e92 0x20cc3f6891d0b1a 0x23c41b5836d0dd6 0xb5c26680511182)) (q (w 0x1e6446809913be 0x163446f85751239 0xad410a85990b02 0x24444b68749060e) (w 0x39b46ec86a903a2 0x28741cf839700f2 0x24940df837d0742 0x24840d2887105ae)))))))) (q (q (q (q (q (q (q (w 0x248c044890500a2 0xe446bf4079830a 0x2a3401d888d0fda 0x16d42d78833132e) (w 0x20420dfcd23123a 0x6fa0e1c0790696 0x166c15a87531332 0x133407080511242)) (q (w 0x6144918089120a 0xad20dfc0791022 0x1442cd81c3141e 0x248c044890501c2) (w 0x21c403c8811030a 0x2cd203cc921037e 0x6fe49080898c52 0x265a0e1c8a700a2))) (q (q (w 0x211c6ad8d7f0b5a 0x21c444687ed074e 0x26644fb8b0f020e 0x61449181c30ea6) (w 0x241403c88a7124a 0x30f462441c38696 0x1d3c34b89dd0d06 0x6fc39187530e92)) (q (w 0x23044908a231b2a 0x2564103823b0f2a 0x1444538923123a 0x3543f68d1d0476) (w 0x6140e180e901ce 0x19a206ac079120a 0x1d240e1c9211446 0x3acc02886f903a2)))) (q (q (q (w 0x288c1be89ce8523 0x28844388b751242 0x223413b88330d66 0x248c68e891d0522) (w 0x1e44538925030a 0x9de48280e70fda 0x21c444683a71561 0x1fb2148c2d705b2)) (q (w 0x229c1b983711d66 0x1324595430d80f2 0x70c4de860b123a 0x8c3e389211446) (w 0xbb40e88749120a 0x249401187c70522 0x8ba148c90500a2 0xfa41d18d5b14c6))) (q (q (w 0xb8416c832f111a 0xa445b28a231502 0x3544088277061a 0x229c01187c7124a) (w 0x614491890500f2 0xadc609893a80f3 0x9de2868ad681ab 0x256c2c0892501aa)) (q (w 0x26f43a786830ea6 0x248c51180511242 0xe0c0d683be8523 0x78c0f3856485c3) (w 0x232449241e78b72 0x16642bb88de861b 0x24840e18609123a 0x15dc48e434b9446))))) (q (q (q (q (w 0x3542cc858d11be 0x1d3c4ad8683124a 0x13e4419834b0ea6 0x248c511892100a2) (w 0x35603c81850522 0x354c1c082850779 0x1ca44ad899905c2 0x14430487470ea6)) (q (w 0x284c4f242858a7e 0xbaa148c0510af6 0x29a1a5c2d906da 0x1e2053c4b50126) (w 0x261c762438389f2 0x18343a9899905ae 0xe6450c44b580a2 0x2862295cac303aa))) (q (q (w 0x14ac0af805d14de 0x123e1a0848f092e 0x3c407f89af0eb5 0x123e2478e83093e) (w 0x277c092807502a9 0x126c0a989eb07a6 0x248203ac341091e 0x13ac25a88df0b32)) (q (w 0xe448e41538976 0x1d4438848f8b5e 0x3a0c28b87ed06ee 0x9a186ce83061a) (w 0xb3c0ea87a308ae 0x24942b88a1d1aae 0x1d443881530682 0x3a0c28b87ed06ee)))) (q (q (q (w 0x21c42478833061a 0x145c3f6837700ea 0x20cc45389231d06 0x20cc2478922804f) (w 0xe6411582a080eb 0xc0cb8ac313be 0x16bc2d285a91aaa 0x127424c84950682)) (q (w 0xddc7284153914e 0x54c43880750543 0x261a03ac0271066 0x157439389990542) (w 0x3b1416b820d0b1a 0x92a0a9c92107ce 0x21c42e2824b845e 0x20cc491807502a6))) (q (q (w 0x265c01388a70682 0x1d61508988804f 0x18aa0a9c69103a2 0x350c0c7863d0ebe) (w 0x25b43a48a830616 0xa9403a86a903a2 0x54c4bf823f0562 0x1e5447885890436)) (q (w 0x248c06a807900a2 0xe0c41981ff030a 0x1694298415385ae 0x85474182a1882e) (w 0x1abc321859b12fe 0x248441989231022 0xe0c013881102a6 0x1d40c2807901aa)))))) (q (q (q (q (q (w 0x9c408887105ae 0x20cc0c2807901aa 0x35f474140758706 0x54e546888d0722) (w 0x25fc10a88ed1249 0x166c0a986af0c86 0x248c01388111066 0x1d449088a70656)) (q (w 0xe0c06a8079030a 0x11c45128e82804f 0x1d2430689251186 0x1442cd815303a2) (w 0x248449188a713d6 0x54e203856280eb 0x20420a8c32902a1 0x20cc4538075034a))) (q (q (w 0x123c39f871a80eb 0x1f1c26784c71d06 0x163464f891c834b 0x7443a481a50c1a) (w 0x1fb41bb80d912ba 0x24943e380510a2e 0x1d443889231242 0x3541c18833004e)) (q (w 0x1e4286818500f2 0x9c56d8852804f 0x24142d78d9880eb 0x1d445387c70046) (w 0x21ac1ba8ae680f3 0x6164c680d58fda 0x2414013898d10a5 0x1d445387c70046)))) (q (q (q (w 0x16e4117877e834b 0x375c72985f710e2 0x1b544d286830386 0x22cc46183c50da6) (w 0x1fb443580d506ea 0x18a43e382b7034a 0x24742c68075114e 0x241203cc92100f2)) (q (w 0x20cc06ac02309f2 0x1f1c03a88a700f2 0x20cc06a87c680eb 0x9c4a4885280f3) (w 0x89c6f6407580ea 0x6964b48dd681ab 0x18a46f286570da5 0x1d440889210387))) (q (q (w 0x8c0828904859f 0x4161da87c7069e 0xbfc08280f905f9 0x9c429860300ea) (w 0xc3668585b6820b 0x214c186850d1ccd 0x22342aa826f004e 0x19c2082c105059e)) (q (w 0x2412167c7ed10d6 0x373c4c687c70046 0x3a0a186c02710a6 0xd3e2388d431266) (w 0x36ec3698911134a 0x1d440882af059e 0x21c418687ed06ea 0x288c0118905020a))))) (q (q (q (q (w 0x1a5c55f8a9a859f 0xabc304875312b6 0xb3c58887c68707 0x414438802710a6) (w 0x1c1c2ef8c9c88af 0x18343c28747042a 0x1f1a247c5f9097e 0x9c42982cf1b92)) (q (w 0x60224ac10510e2 0xdf44468b651446 0x327418b83e90252 0x6063e38325042a) (w 0xeec3a181a91629 0x2b041be83ad075e 0x1a4c5b28b710da6 0xabc0c0823f0f0a))) (q (q (w 0xc941ba82030b2a 0x24420c0c9050f8e 0x17dc2fc89410252 0x3f4077875b0302) (w 0x1f1c1928457092a 0x249418687ed059e 0x9c429810510e2 0x2a082c0751022)) (q (w 0x1832005c9411aea 0x29043e341819392 0x9c42989050046 0x9c17b8852859f) (w 0x248460681be861b 0x11e434e44578bf6 0x126620a84958bea 0x12640638a7506c1)))) (q (q (q (w 0x105422b888d0bea 0x41448e80751022 0xbf2063c2cf10e2 0x241448882cf93e2) (w 0x1d440880c70b12 0xbf2063c02710a6 0x152c136875b01de 0x9c42980c7092a)) (q (w 0x8c3e38105123a 0x152474140c7920a 0xd864a1826d88e2 0x4dc0c2826d1185) (w 0x24842cd8105123a 0x2044063802710a6 0x32543e3410580ea 0x9c42980c7020a))) (q (q (w 0x183c1a788c2818f 0x8c4828b971446 0x41603a88110f8e 0x4140138c9510a5) (w 0x48c192800a830b 0x12ec20888710252 0x183c6a185fb1222 0x288c0df859b1386)) (q (w 0x4140c289051242 0x9c42980751022 0x9c52088528017 0x6161b48de2820b) (w 0x223413288051605 0x3bc3f6875b030a 0x365451180f901fa 0x21c403a802710a6))))))) (q (q (q (q (w 0x241401187c7020a 0x48a0dfc0c71066 0x6fc17e41238822 0x214c005875312b6) (w 0x5fc1de400b804e 0x254c3a9895b0786 0x31c13b417f8e92 0xbf4429400b8016)) (q (w 0x214c64a81bf004e 0xd8448e41bf804e 0x38ec6eb860f120a 0x288c0df86d3134a) (w 0x41443885fb1242 0x204400588df0b3e 0x2e063807900ea 0x169c4928a6b1aad))) (q (q (w 0x1e6741850d0b4a 0xbda063cc3b10e1 0x9c4298105866e 0x24920dfc00b114e) (w 0x33bc1be80791d76 0x311c243891104db 0x23c43f680db15ba 0x191c3a3896d16d6)) (q (w 0xad43a489530ea6 0x214c19088710bf6 0x241400588a7004e 0x6fc3e3859b00f2) (w 0x2f1c00b80751022 0x42a13bc02710a6 0x9dc3ad82fd1c2a 0x6fc03c802710a6)))) (q (w 0x1e1213bc833061a 0x308460d8d33127a 0x254c4ee8c4717e6 0xad43a987490c8e) (w 0x18fc1f783f10bf6 0x1a7c59b01b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,837725059920863261),(1,869295895434567840),(4,15705260165),(5,15033376833),(6,174244678222001923862975351829576158486534),(8,15705260179),(9,15705260195),(10,89070240825456),(13,6916519578589406715916121169666054),(16,6896781874995858474488875079606277),(17,5704785945),(18,7268845924141365510277),(19,1835061),(20,125358554259597),(24,119989614136321549866778630),(27,39553047818810238426199148487751283344807488028676),(28,36573806527518268107169837),(29,11363433064927097757716),(30,7261909810680061145029287881261091),(33,1616858794599186520),(35,316939551054899761621491949593),(36,50779016958413228938289205),(38,9740205143287027277828),(39,9740205152083120300036),(40,974901),(41,7231884871552765927557),(44,75264081893216305374625894),(45,8449545644995675234437),(50,69218382699322255382610022),(51,900812294115631236),(52,117110136389781),(57,1582216129874555527191914881269764),(58,15033770105),(59,55617339989819574940057736),(60,1835221),(63,1531332181107581010),(68,13872496543863264518185),(69,299612622593814306417486962729),(72,140203706032315),(73,13423403111),(75,11678236816),(77,4464580495730201223204),(79,231996578817230496323125107838576020989261883807678468),(81,1961826273541543848402864064812046847252189692870795632646),(83,7933059319032393703527),(85,7969961814929762885780),(87,941353488532947089),(89,69218973071709751813152921),(93,217903743264660562530653118484),(95,1058465771750334620),(97,117658147291287),(99,123158255804470),(100,7748456757111532191891),(106,9408668240539964170393),(107,84628054184646193965113349),(111,1032473428561955796012945842181),(117,1703885825068828578298268649308164),(121,815240603533222000),(122,108863933407334),(125,729669461565677652),(129,14362927207),(130,12953493657),(131,11363577191111095255069),(132,316949224232461206070567075881),(134,36573843421020160629440532),(138,1148538315999994006),(142,10256632915856673923090),(143,8376927351593282970459234346778646),(145,7969961824273598406758),(149,35667370430758766072111111),(150,7895936133009253769302),(151,968374536876777616),(152,549710364954037452123745222802),(153,824258248953741414),(154,963870386419851410),(158,36573843430036156917030950),(162,17047568597),(165,10330573032681254363144),(166,2028404381750012643538557139468292),(168,106115422937257),(169,108206203191135883687157858),(176,11363649245956488470573),(181,6936876264897720782571608570249225),(182,89464311009550906924777497),(184,981887534715084947),(191,7646785359826241154523768111366173),(192,299617156656059788919784898580),(194,96718788228419618685190173),(202,1148524020201087135),(203,7969822189595405746312),(205,122607426191521),(206,10469343260),(210,11843354693005629464631),(222,55617007930405251917725829),(223,15033639033),(224,837768498280669245),(225,299615645388001209104166395945),(229,869291496448434329),(231,13134550210372348321833),(232,3416373),(238,810733699196231725),(239,14124386227962115924295612256487645190),(242,119988322760644801400455172),(243,108207678930658481848754211),(245,124825206662251983023669283),(246,36574359929855874569936916),(247,810742501396193341),(248,11363464595622852796441),(249,70730499213542323184255139),(251,119988322805682997972582406),(265,2028404381750012634529708617285636),(272,1338772745269375909803418336673796),(273,10847144907794593128457),(274,10847144912193109418018),(276,92919941062758),(278,96218610196582),(279,100616656707686),(280,100616522457190),(281,100617059360870),(282,562195986046418829164042496053483441258531),(283,783718705347706983),(284,819750800901554279),(286,7221280614359363798183568682098724),(291,64382716314359581811826824),(293,828762948562657382),(302,2150098839976533167854894152990724),(303,38690090763120720625704982),(308,2454463747326441799827081155461145),(309,529902413682989954691817087001),(310,421987357726949999504480696407083221909508),(315,1008886589000917036),(316,217895582830901704302031716372),(319,16644874360),(322,95792025070029332042565072731626171200080424518942726),(328,316949223863584871390927757332),(331,15368847404),(332,136900741070892),(334,17114194087),(336,15771943014),(340,96718788228420168709431337),(346,13872496543862660702233),(348,96718788228420167501291537),(352,65288746528717261757423752),(359,815218059987574869),(360,105564995944616),(362,576527278596071492),(368,96718788228420168709300253),(372,487340846265568723125526462094194591973396),(385,230484655562947590677964542145734603261425427471900678),(386,1396149973036613654),(390,1835192),(398,7010591510957521100953),(399,128657491427352),(418,16711688345),(421,1387141124380196893),(423,90553272417545173133996781855788513394183805669097478),(424,421970241320147861890977270150474930266128),(429,7121285482900595490973),(433,1148520721598988442),(449,250478230740662335483706156113365702090788),(453,11437512782895235981337),(455,193137688850243785514731831302),(457,869297543762411673),(458,842274297670262934),(465,842274297670394025),(466,9408852905715798556774),(475,10478385674401981112340),(476,15705210964),(480,96721112950556404138606640),(485,869297544702042265),(491,103669447779559916049842198),(492,13208400242012188368963),(493,1121519467080892500),(494,250093812170447533423001124868),(495,108312768168068),(496,109412279795844),(497,116009349562500),(498,124805442584708),(500,1148520721666203814),(505,11953868503918762827780),(506,11953940565911115702276),(507,109959283810345),(511,125358554284229),(512,1031448573710499972),(513,125357748953220),(514,125358554259588),(517,179226167279687),(518,179227241021511),(519,1900515973670752225880204079646478984798413519482419085318),(520,118210990497894),(521,14362935495),(522,15369789542),(523,15772442726),(527,31133566493744192247373846),(534,140200685985894),(538,136901614182512),(545,15053020595190753755202),(546,125352446599271),(548,130857051930726),(550,13872496541113680142389),(556,89070240825423),(557,6899911046515465175184),(558,1121482073484525593),(560,1513254010118275088),(562,131403519107230),(565,14228496468),(573,15168397459),(574,140202095583419),(577,11363649242107526488084),(580,316949223900293706456066531369),(581,1531278304836354068),(583,249116769473039871260566987891364193443876),(584,1121522215592435814),(599,139652338999399),(604,124258102853734),(617,38690090736083727416533011),(619,905324691513983129),(623,116559843663956),(634,1121522215524966502),(635,1148483880039546905),(637,15938536370522745880602),(641,122606016749714),(642,1693423836756582503),(643,1148536115432898704),(645,983017480915942727563469889542),(652,89464348029142593159110664),(654,5050849884961114803738298037739623),(655,108203325431499792375685158),(661,869295344739164313),(662,139648782508177),(664,130857051668582),(672,92363339210797),(675,130855172620390),(678,1071980969417031782),(679,15235047526),(681,11437445232199628939305),(688,16040419431),(693,8412580083309285474341),(694,119686534126683053747314694),(695,131407344418919),(696,140203773485158),(697,7969961829224621981798),(698,1031442525658071142),(721,15680281962287979053098),(733,153826074712310752356334116195437035700228),(735,1648378493627318318),(736,14094196838),(739,1148542161538850918),(742,534854781291855219797137703048),(743,10920981453922304860198),(747,13577380161132322627601),(750,729669461565677620),(752,31240946853662787729694968644781354263002304528388),(753,101167217787033),(756,4538367472023160397860),(760,15237560108916392214578),(770,1148547110549250150),(779,136903694753973),(790,107605761608481292578889773),(791,27404159339669091078440821501269462522740093353988),(792,14499438098204019703812),(793,14647012050793696116740),(794,34155881038276065239531540),(795,13909313461467612618797),(796,14610172612439680614406),(797,15089733908562725355524),(798,15089787958356128956422),(800,3449141),(801,3481897),(802,3514653),(803,3547417),(804,124825944698659113875685407),(805,193140408490553001469529890820),(807,3252489),(808,3318025),(809,534855084593347405261384892568),(810,1337635617702215768),(811,127244165425920274380202025),(812,14462598659850004201478),(813,3481929),(814,14794640053176776130566),(815,3481959),(816,15302615212),(817,828762948562657443),(819,1148522371134881948),(821,13872528070709923848245),(822,13872496543862459277337),(823,3514649),(825,33249260442518742611976233),(826,1031444175731179717),(827,102816619552941),(828,13134590743870720811049),(829,193132549993065123368197554182),(830,139652205051969),(833,3481969),(834,125905491247267),(836,8634040101282482724950),(838,1328622920084013102),(841,3449129),(842,34155954726156674259066921),(843,3547433),(844,3219755),(847,3416365),(849,3481901),(850,3547437),(851,824251650810118246),(853,38690090871215358959190052),(854,2150158270771006118228631549427716),(857,17114292407),(858,16711630906),(859,49186790657690541945617043362045624329),(860,3449143),(862,28412966877252667945926681),(863,3547447),(864,3383611),(867,11695532999000167858180),(869,193137991266184144307630505990),(870,900808995714924616),(875,316949224417000704401566203936),(876,14499618272979467206722),(877,2761029),(878,11990680904179520684036),(880,3252551),(881,15033802852),(884,3514697),(887,1148539963321016431),(888,774708206148550700),(889,299612925305010656780795355165),(890,837768491099987997),(891,828759099802067077),(892,1387164214527172653),(895,140200282816576),(897,3514709),(899,3383639),(902,128657491558440),(904,139648849559684),(905,982944340645484518681075564548),(906,111225898279992690443943983),(907,1026909785281298532),(908,224306748145694),(909,140203504746598),(911,9408852905719020134553),(912,3449189),(913,576527279669944356),(916,3383655),(918,463042169349179571497212215443),(920,963859390498111574),(922,954852191243370580),(923,13208400238713586335751),(926,810737003167514676),(929,905319193217540233),(930,23576377979422282990419977),(933,3088753),(934,113643749955255696165109847),(938,1116981777828708472),(939,729666712316706840),(940,7933005281335363051622),(945,7969961824275611672678),(947,12617996332616766644249),(949,174244678729124066699108666979005189300230),(951,11068339207341588430889),(953,140202430963815),(955,17114579047),(957,107606942200102011332567060),(960,140200484757607),(962,299617156656059768576068075556),(964,128657491918932),(965,8043735282074315481172),(967,1396149973036736550),(969,842268249416818790),(971,8191322758109136601190),(973,455617249233495442757501714565),(974,38690090808141321454632980),(975,8191327264457543041126),(979,36574359929854224496959529),(981,38690090808141321588875284),(990,1396149973036736534),(997,911162559004888583534868561968),(1008,8412471988114417819676),(1011,128657491460124),(1016,15369535590),(1026,14698373290),(1029,7971868418978875625020946746196004),(1034,869297544232247449),(1043,62870636635070970534658181),(1046,128657491591212),(1051,732891939128613175295111102489),(1062,128657491656756),(1067,6003892859837550505253113956696081),(1074,9371698170855431282807),(1077,1008892082800304153),(1082,279804977465557526443383431188),(1086,7084387492801674715164),(1088,1148524020402356384),(1091,1121501872479477824),(1096,13872496543861385535529),(1098,12483231802),(1101,7379400247656378327068),(1104,128657491755072),(1109,15369650278),(1115,1144024266716422233),(1117,25691703047370651400871958),(1119,2287666511357753344020),(1123,1148547110884655206),(1124,140203504681062),(1125,9150544416351278243960),(1127,6789181034780523896968),(1129,6899906537418279641241),(1131,67701543152012896275398660),(1137,139654620700775),(1146,140202833797222),(1148,15705260144),(1150,136355147104376),(1152,14647039066893768007684),(1156,77077323003650212204052582),(1162,7416419880579332513894),(1167,11363577187812694728733),(1171,855785096552456294),(1175,130857252995174),(1176,136353804116071),(1177,15772303462),(1181,96718788444595699803660333),(1183,32704555911415118087239580279188126579655773962249),(1184,828762947690086502),(1186,113944505517479178828718100),(1187,108203030288100962167349295),(1188,12148088985),(1189,3088693),(1190,1697913691146199113),(1191,1482773),(1192,206718655995932),(1193,3416405),(1194,4058747622507755773993),(1195,11437661434119002185778),(1197,3547457),(1198,1387141674270367764),(1199,1148538315932745878),(1200,3481957),(1201,279805582444863566835836362772),(1202,3456776132010745013923110694575492904293367812),(1203,13872496543862459400233),(1205,316949223310020417943788298265),(1206,3383607),(1207,1144040213863538790),(1208,119859653746752),(1209,16711590057),(1210,16711606453),(1211,16711606425),(1212,136903493353625),(1213,136903493345433),(1214,11363649245956488470569),(1215,89464680084046718611824678),(1216,6004068663643959707513209691119654),(1217,1391678813230661720),(1218,123708011561121),(1219,11363649245956354228269),(1220,11363464594523139973161),(1221,886458763938104537794700689430),(1222,14295670941),(1223,7896107249999589056584),(1224,250090185208498722006635028500),(1225,89464680084040121072099336),(1226,26297272793356932942602248),(1227,15705309402),(1228,3547445),(1229,886400735498763035597200613417),(1230,13577744952702140219440),(1232,13872496543862593609801),(1233,69218825493253562442252390),(1234,3449209),(1235,881516070503235678486194061332),(1236,7896035226495579521170),(1237,2150158270771006118235229424582662),(1238,38690090763120720625705030),(1240,255046175757377598275650396196),(1241,136903694672053),(1242,833265447134036008),(1243,139653346279526),(1244,959351393092796563),(1245,69218899334274152320532582),(1246,13872528070710259490919),(1247,833258850064728128),(1248,13872528070710259277909),(1249,13872496541112740782145),(1250,833258850064269364),(1251,1697905443735224388),(1253,1873563973359304792),(1254,4722911470107442716742),(1256,101167217713299),(1258,36574175475925936020922413),(1259,12544177830023884120084),(1260,421996660355358394052522362193109764456468),(1261,549710666816489904365827178568),(1262,3416421),(1263,106114751733918),(1264,136902688022681),(1265,36574175462415135796535341),(1266,11363649248705133256724),(1267,828762947555868816),(1268,4464580488033418518557),(1270,117659824758903),(1271,257522057164172482776452735012),(1272,671102871911718997),(1273,140203706032311),(1274,4464575992130372706340),(1276,1697886199932551188),(1277,828762948092846230),(1278,125908377215139),(1279,3800484190580992712742),(1280,316949223900419812743660830752),(1281,1031433178601300070),(1282,869299193969451174),(1283,136904298659993),(1284,1013416030641660057),(1285,1148519072331456662),(1286,26296424243129542303260697),(1288,36573843362459620370456612),(1290,6715371477258046119973),(1291,30528623955077411402825733),(1293,6899798442230055862412),(1294,140200686117008),(1295,1148524020200898704),(1299,6899911046515867852950),(1300,1148520721666203798),(1301,102815948365981),(1302,140202833797310),(1303,140200551866512),(1304,8449581680390569140357),(1305,140200551833744),(1306,855784546662424678),(1307,999917878961684563),(1308,1917146),(1311,36574175475913290227818516),(1312,12282405017),(1313,1607818055877279780),(1314,57430765657765662059315344),(1315,777463219196379063835288641562),(1316,534850550051423522048869318800),(1317,12618117933655130808342),(1319,1387144423317872676),(1320,103371053314990781107970127),(1321,125909249728645),(1322,959377234837315717),(1323,140202632290487),(1324,106115020038291),(1325,10469670940),(1326,529870376669163829950157144080),(1327,11806641357087226445884),(1328,529893348694783285178199670809),(1329,16040444007),(1330,1387141674135920659),(1331,1396220891536728086),(1332,15704752156),(1334,95668317429913),(1335,106115691372688),(1336,55616823408919120069165201),(1337,106114751766686),(1338,1728683),(1340,11363577188362316185625),(1341,38690090808141321588875300),(1342,869295895434600608),(1345,11437445230550093021225),(1346,1531272257522049043),(1347,968375087236694169),(1348,65289410679056260041703569),(1349,11363464597821876183081),(1351,16711868569),(1352,9408960980014106779808),(1353,125909249630341),(1354,3088665),(1355,96718788444595699803717673),(1356,11437512782895236112425),(1358,89464347790447414392070149),(1359,1121502422369673376),(1360,855785096552456355),(1361,106115154387101),(1362,139646634762305),(1363,139650862686329),(1364,13872496543862593617993),(1365,1693419987257696329),(1366,1144019862696714295),(1367,128655746637888),(1368,968378385771602073),(1369,6789226074075802443912),(1370,7896017197248293642301),(1371,140200686059703),(1372,84627943648301887787311124),(1373,16711950537),(1374,136903627563161),(1376,968378385838825625),(1377,106114550341785),(1378,139654688612505),(1379,963836848227688533),(1380,29232865194458928698393370532012474930599511367712),(1381,12544182333624451244057),(1382,16711753881),(1383,13134590742770135670820),(1384,17047691336),(1385,954846687443263509),(1386,1603338098971418697),(1387,15034171436),(1388,139650191532151),(1389,12953493673),(1390,544992735355641876),(1391,16711688373),(1392,140195249258554),(1393,1400686012485402712),(1394,77075773269958246540673171),(1396,16711868617),(1397,36573843362459620236214308),(1398,136903493230745),(1399,905324141758062694),(1400,15704744048),(1401,13208332683068834390054),(1402,1745008),(1403,77075810226507235177316505),(1404,963853891261898837),(1405,11363649243207575085076),(1406,1582191373794443236556237485244420),(1407,1531291499177353236),(1408,215421214094099937019488895001),(1409,119859318202531),(1410,9408663733092046102681),(1411,34155954888303855178162196),(1413,101166412513425),(1414,11437512780696078565398),(1415,1387144423317872660),(1417,3800484172986323378212),(1418,64987179224166896868991112),(1419,89464680070535919931039752),(1420,38690090736097471781838877),(1421,564565947730748941818984988804),(1422,37887379405293939354674200972111290504),(1423,869299194036592809),(1424,6937081796493077469748905346785305),(1425,160630559199384287956843076351652633583686),(1426,855784545856987238),(1427,84628054247692739853574152),(1428,7416419876731041923217),(1432,65289853400915678338359429),(1433,386269332112014665571836854288),(1436,103367511405016791560798230),(1438,3088727),(1439,2048704128861886609078791503609881),(1440,1148518521636069513),(1444,1026913077574344741),(1445,8412679134458977919061),(1447,120411020517574),(1448,7969822190145161576469),(1449,1531272257656758292),(1450,107598235323379625314517013),(1452,4381530368342878068671140659871889),(1453,36573732681995178113146921),(1454,13577380161131919843337),(1455,13135225789351465885749),(1456,117659958976631),(1457,14698397883),(1459,11437445230550093045801),(1460,17046011932),(1461,1008889887535603797),(1466,17114685630),(1467,13872528070709923864664),(1470,103367511405016790553763859),(1471,129205368479917),(1472,17114685662),(1473,65289410679062857581273236),(1475,8191327264457341984921),(1477,13872496543861586862121),(1478,3726625148993387438105),(1479,4464643546124783263780),(1480,125352446599209),(1482,6789181034780523896965),(1486,125358554259593),(1487,67400824559824458830200857),(1488,108203214782563847118823462),(1489,1603347994710417444),(1490,136902688120985),(1491,1121512867595190336),(1492,837764099160416317),(1494,118758799507500),(1495,89464347821972611783745544),(1496,266419146334465737245255389067738824866011215206490128),(1497,1144051206966386752),(1498,1582191373794258791633498526580740),(1499,7517012012),(1500,846844688030451579284428832793),(1502,7969822190145161576581),(1503,15369715824),(1504,75263602129241704745992344),(1505,3088713),(1506,14630649900),(1509,11363577188362316300313),(1510,1121490869510651948),(1511,107900466719733738002497604),(1513,90671650283070558885355537),(1514,89464347758918368374235141),(1516,108203214751036998446268454),(1517,13208332683067693391913),(1520,299617156988101171249963966496),(1521,13577880068937499869232),(1522,107598235323386772274618404),(1523,16711688375),(1525,982954919705807997295122317321),(1526,954852741670437013),(1527,15167840403),(1528,12618536781614682906703),(1529,84628054247696038992486420),(1530,74960153085638142573183096),(1533,13134550210374361522217),(1535,31133566412661804620914708),(1537,16711024712),(1541,1337601528479195177),(1543,17114316911),(1544,8412616112100734443564),(1546,107598235323386772274356229),(1547,1603406268893798436),(1549,1603340298196131876),(1550,2080796),(1552,1531273906991308820),(1553,14630649956),(1554,96718788228420168709300249),(1555,31060032041904160473561125012703293039438213578768),(1556,421964591918609231565097876458729044574212),(1559,1387141124380139545),(1560,106115422937258),(1561,17114579007),(1562,55617118570335098304102545),(1564,10920940892388331929605),(1565,12953510069),(1566,1603338648726872099),(1567,107605761608481291773485076),(1569,864785694038827049),(1570,819754096349077556),(1571,84628054184644544429195281),(1573,10920940892388331905032),(1574,119686534126683053747281926),(1575,421969742677092898114105378711087295365124),(1576,89464347821974261319671843),(1577,540417582215828345356596821566431277760518),(1578,15168397527),(1579,13909421528067594485808),(1580,14227767324),(1582,564532698138107373520033136656),(1583,12544673261168609632338),(1585,1657395039200673871),(1586,1148524020201087126),(1587,954873080286224409),(1588,11437445230550361497641),(1589,119860189790252),(1591,828757450534559877),(1592,10920972448372451778596),(1594,13134563722822712401961),(1595,3247009800328629886995),(1597,24482445096286304323436550),(1598,1531271707766235156),(1599,136901480063124),(1600,12147990675),(1602,128658163056740),(1604,107606942200102011533959236),(1606,886442141503232741825787453510),(1607,140203504681135),(1609,108203214796077944535818278),(1611,14499438109751106387972),(1612,4169428086949006385193),(1613,13134590743870720876589),(1614,824258248752439446),(1617,272378244514438206082985115689),(1619,257508152856949865468035104788),(1620,26599504347338682325344261),(1621,860287594587676818),(1622,136903694753975),(1623,104466155282579),(1624,11363649259700249575429),(1625,212947450041573385342862540804),(1626,1144013822027309205),(1627,3456776133339972999802994985281808532812906500),(1630,89464679944441726964629529),(1631,95669055742114),(1634,869297544769233072),(1636,828762948092846216),(1639,16711950549),(1640,107900798693555476030062617),(1641,93393688858179925933588505),(1642,1607833451187814468),(1643,31435797993684395570643012),(1647,7822284272946888998961),(1649,35666780062882019718774804),(1650,869295894494970001),(1653,16711852233),(1654,1148518521636069520),(1656,113945612425733335698653254),(1658,1022571721747150195846537592854),(1659,59489240908062784699889769356160589865),(1660,99517144998041),(1661,19608344260406572436250161416688418884),(1662,103367511432038939215175750),(1663,886458763938104537795170590761),(1665,1603389776219381858),(1666,117110337872025),(1667,1396170314471628838),(1668,7896071249241727221809),(1670,89464680070535919931039782),(1671,113945981157929733960605737),(1672,65289410742128095838478472),(1673,16711606441),(1674,855785096552390815),(1675,107605761608481292243345444),(1676,3434420939639543337634424304236807586849013764),(1679,1878049428830044228),(1680,257522057164262565765324521540),(1681,762607638043215271146415267860),(1682,846786653983304383377491697686),(1683,1693423836756508727),(1686,108203214755541697383784486),(1687,3800421132487614603289),(1688,905324691983769733),(1689,1582191373794258791636246970105860),(1690,16711688361),(1691,101166412267559),(1692,113945612425733335698423846),(1693,2454463749140420897130723569901606),(1694,1148519072331456665),(1695,4464575992130573803561),(1700,1148519072331587753),(1701,7084378482304959717542),(1704,11363577188362450542621),(1705,419244659132234346855631746457575073382406),(1709,140203705983159),(1710,101167352037535),(1711,102762421305909871135760404),(1712,96718788228421267281485853),(1713,7896075761092457324696),(1716,17047568602),(1721,279804977502451019540417028166),(1722,101167217713285),(1724,13208364209366676987945),(1726,15772139707),(1728,842269349196931212),(1730,102266795630643),(1734,125357748199465),(1736,14631149731),(1738,123156577132593),(1739,810740296265924657),(1742,1878057676240756777),(1743,9150611997834485768276),(1745,8412670144302153113621),(1746,10330573032681254363156),(1747,1117018063188656233),(1749,136903694672025),(1751,34155954888289009623515181),(1752,34155954888291758536826925),(1753,11437512780695071825939),(1755,136903627645081),(1756,12282405033),(1757,316949223273126928696522022937),(1758,93696104699460626340290579),(1762,11437445230550092947478),(1764,100617461899412),(1766,828762947891437715),(1769,100617462030484),(1770,846786653983331405525146026057),(1771,13872496541113680142391),(1774,855785096552431639),(1775,1531343176022507588),(1776,11363577191111498047517),(1777,96718788228420168709496880),(1779,136903694655641),(1780,102762421292397422382063641),(1781,981887534513750162),(1782,9408668240539964194969),(1783,15705219100),(1784,117654455762988),(1786,11363487112521276825641),(1787,136354072993912),(1791,13134590742771007823908),(1794,589390329447160350049594431177418810302470),(1799,2081002),(1800,125908309147692),(1801,1794076),(1804,1148518521636176025),(1805,128657491935318),(1806,16711868629),(1807,2080981),(1809,16711491737),(1810,1116958681775538200),(1811,107598567364772951415496749),(1814,1531290399598616596),(1815,128657491820616),(1816,113945612326644796839477270),(1817,12618036868861838139465),(1818,96718788444595699669458991),(1821,113643749955258445145481289),(1824,90672277539926908315402269),(1826,9150314730021503279224),(1828,1026930674324349033),(1830,1148520721598955670),(1831,125357748330601),(1833,111225898279995991730429997),(1834,65288783422205408773832849),(1835,837755296960454709),(1839,819748051182075956),(1843,8412697185146807615644),(1844,8412697185146807484461),(1845,12544240881519320178708),(1846,11363577188362450542617),(1848,103368729025234195102474310),(1851,7971754532725210340484412470247428),(1852,96718788444595699669245969),(1853,89464975272481545563455496),(1855,1387155418501259283),(1858,99517144965253),(1859,11363577191111229612061),(1865,11363649248705535975465),(1872,968378385771700377),(1873,2596448046423959180072328263802900),(1876,113643749955258444944171081),(1877,11363577188362316259333),(1879,139649252008041),(1880,1693423836756377655),(1883,77077839602563417458041015),(1887,15495773989154035728432),(1890,15772418148),(1891,1958106),(1897,126941933934986171001610285),(1898,756671265435885612),(1900,36573843421021809024606244),(1905,17114521790),(1908,841835801073988442805974409236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2353632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec35682890b45 0x1dec0fc8c4f11ae 0x2304478834f01be 0x1d1c4b6874f0f2a) (w 0x191c5f98c4713ba 0x17bc57f8c210ea6 0x1d244a984870bd6 0x1b8c2cd85fb056a)) (q (w 0xbf443887ed0196 0x9dc05c8c3b1902 0x214c00588a71066 0x1e44828b6b004e) (w 0x1d440881bf0f8e 0xde4130827084ef 0x8640228bb512ca 0x31442fd8785048a))) (q (q (w 0x80c7624261953a 0x18cc34d86c504c2 0x254c6288a9d150a 0x1d244b686a50d2e) (w 0x17ec15a87470ea6 0x2c3ca88c111e2 0x24145b5859b004e 0xacc0df87c700f2)) (q (w 0x5e403a881104ee 0x31c28789970b42 0x9c429800b114e 0x2a741368486818f) (w 0x191c34b8953188e 0x1d1c3a9874912da 0x2b742fd8911056a 0x1fb461d80db10e2)))) (q (q (q (w 0x2dac13b82b3018e 0x23c42cd81bf0f8e 0x1d4408802710a6 0x1e4482800b114e) (w 0x3344567400b9242 0x2c56f892280eb 0x2b3a03cc02710a6 0xcfc17b40c78406)) (q (w 0x241401187c7037f 0x214c1378ad70a1a 0x248c03c88a7004e 0x335406342618016) (w 0x9de11d84f684db 0x9c429833f0619 0x21c2186c00b1246 0x11f435a8b0112ea))) (q (q (w 0x365443584d507b6 0x984419837504ee 0x24144c687ed124a 0x248c18687c70046) (w 0x229c01388530016 0x2c491861100f2 0x9e0928a488017 0x395203cc1d51439)) (q (w 0x1b6c23041d583aa 0x18e2130c44b07e6 0xc366298243008a 0xc221a7c1211451) (w 0x1d4c4b6895b0146 0x182453d879d0e8e 0xd3a051c2d700a2 0xe9c3c04361865e))))) (q (q (q (q (w 0xb2c161809686f3 0x162c1f589ee87b7 0x27ba1f9c53f040e 0x14fc1f9857f081e) (w 0x190c354896d040e 0x9ea1f9c97d0d5e 0x16cc0a2435b86b6 0x112e66f890a881f)) (q (w 0x115e22884550ac5 0x2aa224ac4c31ba9 0x319447f4499899e 0x198c37b84590242) (w 0x282c47f449b8682 0xd0424d89df024a 0x23644d088ee8937 0x57c50e8063145a))) (q (q (w 0xdac17680cb03aa 0x7644158393110a 0x2c47f84bb0b6a 0x126c43482d70c1a) (w 0x1d1c39789990682 0x23dc2c084570e52 0x144447541d580a2 0x14415a849b8016)) (q (w 0x7543e0449d8b02 0x115c3948747093a 0x75647b80510b02 0x16d441582b30ba9) (w 0x115422781d51012 0x160422b87290e72 0x26f20eac05111ee 0x1d1c0ea889f0c52)))) (q (q (q (w 0x23dc2c084570e52 0x1d1c4de41d580a2 0x23cc2bd84570e52 0x202224fc05103aa) (w 0x227c0058a0912aa 0x20ac3e0849f0c52 0x11542288c9b093a 0x1ca43a3872b13ba)) (q (w 0x754479857b08ae 0xddc4c341d580a2 0x7560ea88f6893f 0x23fc1ce832b079d) (w 0x277c1ea44b583b2 0xf3c1be8ca31012 0x7542f6845508a2 0xe8431144f98b02))) (q (q (w 0x76447f84f90a4e 0x20aa27cc4b510d2 0x1a5c4bf85178b6a 0x202410d85690e5e) (w 0x12d443484f90682 0x23cc22a845100a2 0x12d62c081d50a7e 0x1f9227cc5b511e5)) (q (w 0x1f922a4c3770a2a 0x2f2c06c88eb0a26 0x13e4415854912ba 0x26640ea853f0bda) (w 0x12d43e0849d0ea6 0x2994105822089f3 0x1e1c2a4898905d6 0x13e428b88b5010e)))))) (q (q (q (q (q (w 0x1d4c39489990ad2 0x12d43e0849d0e8e 0x17b422a845100a2 0x75429f88f30a8a) (w 0x1a0c2e841d58b02 0x18a44de849d8e9e 0x1442c081d5113e 0x26820eac455089e)) (q (w 0x23aa25ac495167a 0x75447b44f98046 0x333c00541d58016 0x15260ea88fb0a2f) (w 0x1ca425285eb08ad 0x10ac372854b8e0e 0x1144227804b0b16 0xdf4771457788a6))) (q (q (w 0x2af443482d71946 0x227c01188ff0f82 0x75447d845508a2 0x20aa2bfc8d90b16) (w 0x86c0ff8869153e 0x2ae42f681a905de 0x2664323856908ae 0x10ac37286ed0e52)) (q (w 0x36dc3e080e10096 0x14446c858b0afe 0x23ec22a8451089e 0x75447d8ae903aa) (w 0x8c56687c08aff 0x2e9456587c08b47 0x75447d85a3113e 0x1c244a988ef08d2)))) (q (q (q (w 0x144229857f14a2 0x16a6503800a8b47 0x1f0410d897710d1 0x23642c585770ad2) (w 0x2944385865f0b46 0x1144028857f11de 0x75447d845308aa 0x15fc71188088aff)) (q (w 0x75447d854911d6 0x15f41f58cfa8b47 0x1154228844f0a7e 0x8c69a889e8b5b) (w 0x75447d85a30f82 0x1524475857f1012 0x75430888fa8a93 0x23fa0eac5490976))) (q (q (w 0x180c1a1889f09ee 0x184c1a387c10476 0x23cc2348b228a93 0x138c47584f511de) (w 0x114422784bb09da 0x184456688d908a6 0x2b3446c88f70b3a 0x152440481d500a2)) (q (w 0x13b6277800a89c7 0xfd2277cabb0015 0x37410b85970dba 0x109c21580e1019a) (w 0x1afc32d81490616 0x12ac387870b0c8e 0x113c02884c5022e 0x10f43c3845308a2))))) (q (q (q (q (w 0x12c43482d7116a 0x152440484ef11b2 0x23ba066c4e30f82 0x184c19680cd1c3a) (w 0x23cc02c800a819b 0x236406688eb171a 0x138c3e081d509de 0x23aa02cc5491012)) (q (w 0x16444f80230a2e 0x183202cc4e30f82 0x133c025842b1786 0x132424d40cd8b3e) (w 0x2a06ec05911f6 0x1ef443443f58a22 0xdf41d2810f0252 0x2c0ea88ff145a))) (q (q (w 0x1c1c1fa88eb17e2 0x374306874712da 0x1442cf80cd0f82 0x16447d8451089e) (w 0x37627c87c0819b 0x18243a7868318c5 0x23dc2cc80510c52 0x1fc21d2c05911f6)) (q (w 0x10941f588f307ce 0x14415a87510dd2 0x113c22888f70b32 0x23ac02c88fb0992) (w 0x2572213c1d507ea 0x280c38788691332 0x39c47a841317e2 0x106402885150fca)))) (q (q (q (w 0xe4c442836b0992 0x1f04504882b03b2 0x23ac0668809084e 0x16447d88ff07ea) (w 0xe9444f81d50016 0x389c1f58bce8857 0x2824415842b11e6 0x23ac26484270f82)) (q (w 0x16641d2889f07ea 0x334404800b11ee 0x16447d8451089e 0x23bc0658ce2819b) (w 0x13c4031871f02be 0x23fc22984510682 0xe964c2851111d6 0x1c1c52887591211))) (q (q (w 0xe943e082b50e8e 0x14421688f70b1a 0x16447d81d508a6 0x236428888eb11fe) (w 0x1c6c51c43a5819a 0x23fc0ea8411169e 0x227c01187c109e2 0x33446c851111d6)) (q (w 0x10ae31488f6884f 0x227c21388ef135a 0x23ec2298451074a 0x144447588f300b2) (w 0x23bc38f8426874b 0xe9426684bf0f82 0x23ec47f851111d6 0xe9606688d900b2))))))) (q (q (q (q (q (q (w 0x2a213c4110971 0x2422c43a5874a 0x142422cc0130022 0xe94255c00b0b5e) (w 0x138e284800a874b 0x1c6a288c2bb0f95 0x23bc28484590822 0x23fc28a87e513d2)) (q (w 0xe9440488f70b36 0x33446c800b0936 0xe960ea805911f6 0x2a0e9c1d30015) (w 0x136c00544e589ca 0x13ce279800a89b7 0x2a273c4e70015 0x145400545098a5e))) (q (q (w 0x7360e6800a8a2b 0x2a289c5130015 0x148c00545258a4a 0x149e293800a8a47) (w 0x2a297c5330015 0x14d4005446388c6 0x14d629c800a8a67 0x2a278c4f10015)) (q (w 0x137400544d989b2 0x1346268800a89bb 0x2a0ecc1d90015 0x148400545378a6e) (w 0x71e0e3800a8a43 0x2a0e2c1c50015 0x75c00541db83b6 0x2e29d800a83af)))) (q (q (q (w 0x58229cc3f518b1 0xca4001416186e2 0x48e27081228007 0x4f2270c1991a29) (w 0x17f44d0413d8afa 0x15262fe8dd48a77 0x882170c36905c1 0x162c41b40338066)) (q (w 0x12d62fe84b48443 0x17822bfc0511d45 0x17fc49f458b8c02 0x16ee292861e8b47) (w 0xf522e2c4e308b1 0x1f0419b8a5916b2 0x23bc25f8ce301b6 0x1424292852f0bf6))) (q (q (w 0x2ccc30f8a1d10d2 0x14542d288c90c0a 0x114c22888ff0b8a 0x10f404380850106) (w 0xfd44758441087e 0x23ea2e4c3a51096 0xe9442585c915be 0x1f0427484f8874b)) (q (w 0x16442589e10c22 0x1661d2889f11f6 0x13a622984511399 0x104423b871b08b1) (w 0x21404184e914ba 0x110421f843d010e 0xe9444f80590856 0xf94294800888b3))))) (q (q (q (q (w 0x297420881230962 0x24cc2fa85c109d2 0x10f404380850106 0x1642158441087e) (w 0xe9444f80230f82 0x23fc1fa88eb08b2 0x23ac01187c109e2 0x1661d2889f07ea)) (q (w 0x347a091c525170d 0x109469086e70bd6 0x12ac479859307d6 0x113c1fa88eb0992) (w 0xe9602c88d908a2 0x113c6b985eb1a41 0x1f021f2c3eb08a2 0x212c25d84cb1bce))) (q (q (w 0x13d43e0442b819a 0x184c19c889f0046 0x167421583e518ba 0x20241fa88eb11ee) (w 0x21c042808312e6 0x212c220843f087a 0x16602c88d9019a 0x16602c83a511f5)) (q (w 0x33602c858111ed 0xe9602c85fd0c19 0x152a1f2c4bf0935 0x10ae2fe845308a2) (w 0xf9421587470749 0x33602c88ef019a 0x12b4442837f0ce5 0x86c47583d708fa)))) (q (q (q (w 0x1f0408b84f70046 0x185c6f38869113e 0x33447d85091366 0x212c229845508a2) (w 0x16447785fd03aa 0x18a45bb40cd91fe 0x1c1c3a388f7074b 0x23ac23484bf094a)) (q (w 0x17f4229845107ea 0x139406e43e580b2 0xf5c25640dd89e6 0x45c27b821b0ce6) (w 0x26cc6f388690f82 0x23fc311837d01ba 0x115422883e511f6 0x17f40ea884b08a6))) (q (q (w 0x185c44f40dd80b2 0xf5e02c81d51096 0x23642bb89731011 0x212c1eb84bb09da) (w 0xf5e02c85fd03aa 0xce41eb85a90f81 0x227c02c81d51096 0xf5e47780cd01ba)) (q (w 0x12fc0d18b5119c5 0xfd405a88eb012e 0x17f422984510016 0x7641e783d50526) (w 0x212c06e889f066e 0x317206ec05903aa 0x23ac2d681d58956 0x12ec27884e711b2)))))) (q (q (q (q (q (w 0x21c042808301ba 0x17f4220843f087a 0x14fc0ea40dd80b2 0x214041858108ae) (w 0x110421f843d010e 0x1c2c32f88f700b2 0x131c1fa88eb19fa 0xf5c47d80dd0f82)) (q (w 0x17f42298451019a 0x171202cc05911de 0x16447f85251702 0x20e26d861480b3) (w 0x10e2042c5250eed 0x149c312408788c6 0x76c00540cd8742 0x49c4ef40dd88c6))) (q (q (w 0x18c0ec815d07a6 0x71c04b41d589b2 0x66c53186248527 0xcd41e683cf058e) (w 0x1ec401188228337 0x25142d1814887af 0x1d1c394896d022e 0xf9602c87530c8e)) (q (w 0x12fc234817f1385 0x118c219417f8c52 0x7fc669803a8857 0x2f2c3d6443d8566) (w 0x13240c0443f8fd2 0x17bc16c88891106 0x38466982f08883 0x113e117892e85e3)))) (q (q (q (w 0xad2228c4c90c19 0x192a229c0e113f2 0x1641c7445580b2 0x115e02c8afc871f) (w 0x196222cc0590c71 0x16432e447d80b2 0x129602c863c8937 0x1b62221c0590885)) (q (w 0x16461344ab80b2 0x13a602c862e895b 0x26aa27cc0591015 0x164365454b80b2) (w 0x1ce02c80728aef 0x34ca2cec0591a31 0x16433d45a380b2 0x15b602c856c8b5b))) (q (q (w 0xf722e2c0591851 0x1646a943dd80b2 0x172e02c8c4c8b93 0x1ab22e8c0591c09) (w 0x1643a245df80b2 0x6e02c801a8bc3 0x3230bc0591761 0x16401b400d80b2)) (q (w 0xc0e02c8302806f 0x1daa04fc059013d 0x164142462f80b2 0xc3602c830c850b) (w 0xfca051c0590145 0x136c308405980b2 0x121a31cc8a507e7 0x26ea31ec469097a))))) (q (q (q (q (w 0x1f7231fcacd151e 0x16bc073864b955e 0x196e277889c8cb3 0x5aa325c5af0c95) (w 0x45c35489d70e0e 0x2184736801b132a 0x1df421e88010662 0x13041bb8051115a)) (q (w 0x16d441186590cb6 0x210c32583f3114a 0x310c0ff8ca682d7 0x200443085850436) (w 0x1ee44df83330c7e 0x180c23f865902d6 0x210c2da8823115a 0x18fe319845882d7))) (q (q (w 0x5ae0b585171145 0x196615d86290789 0x5dc6f58095197d 0x246c2578d2482ef) (w 0x12be18c8ac1021e 0x183221ec0d90879 0x1976301858911c6 0x2ac5de80ef10c9)) (q (w 0x2b641928a870252 0x17c5378ac08157 0x4a419581d902ba 0x19a60eb89e68cc7) (w 0x217448d84dd0155 0x9a055c0510bf2 0x4a44f34027811a 0x217448d81d7064a)))) (q (q (q (w 0x2ae02885f90156 0x104a338c4c71205 0x1fa2339c4ed09b6 0x93233dc82f09be) (w 0x148c3c4469b80c2 0x9ae13588da8d3b 0x9aa356c1d307a1 0x115a135c4ed09b6)) (q (w 0x2ebc10082a50562 0x86c025822102da 0x71c0ed80968d6b 0x1b664ba886c8d97) (w 0xf3236dc5250961 0x71c0ed8a73143a 0x1b8e29386228dbb 0x16e42dd46e5875e))) (q (q (w 0x1b543418e53121e 0x6cc6dd83c51206 0x1b561b386290b1a 0x17e41be8ea11205) (w 0x1b4c19283831ac2 0x80c0e1865710da 0x1b543e18949101a 0x241c2c6846b105e)) (q (w 0x228c22585390c52 0x20320e1c90b08d6 0xee44648c990336 0x9821c1c46b105e) (w 0x176c5ae801d0846 0x80c15982450aba 0x1b560e389de8847 0x1b9e19a83cd079e)))))))) (q (q (q (q (q (q (q (w 0x1cec34b89dd0845 0x108e32b87530e92 0xe0c2d289f310d9 0x1822375c90f0772) (w 0x177a211c58d0846 0x1c720b2c16502d2 0x186c5fd854b0c92 0x95c0b28a470bca)) (q (w 0x9c4038806f04b2 0x80c36186a104ea 0x1712038c36f05be 0xc242ae801d0236) (w 0x1a4c35c8721048a 0x187c292890300e2 0xee429c85a10b4a 0x21b404c82df0bf6))) (q (q (w 0x22e4487839d143a 0x1bac1be858d0f1a 0x11ac41782b30406 0x1c6483890b0386) (w 0x59653781db0005 0x28744ef81db07a9 0xcd448782598742 0x70c3758071101a)) (q (w 0x2c2a038c90b120e 0x98420d8bd9042a 0x2e8c2ab85db041e 0x1d3c39489dd0d06) (w 0x2642c687470e92 0x28d20e1c53f0bee 0x222448783a706f2 0x356c487420f80e2)))) (q (q (q (w 0x1cec2e985b904c3 0x18a4107880d0cae 0x11ac41788a30896 0x222448589070b1a) (w 0x1194130420f80e2 0xc8466283cf09c2 0x1c4444820f0722 0x9862fd8422841f)) (q (w 0x18a445183970705 0x11ac417890f04c2 0xe5c6be83b88707 0x1b9a1c8c6291146) (w 0xdd462c441b872e 0x174c607837d077a 0x1d4c3a7895b0d06 0x106c451844b1a4e))) (q (q (w 0x20342c6846b105e 0x242c1c8886d0706 0x1c4444820f121e 0x25243e14071920e) (w 0x2432107c90f04ee 0x1a4c30b4383837e 0x1b44369896d13ba 0xeec43680990d9e)) (q (w 0x199c1be83a7145e 0x22e40bc83750366 0x14e42c8882f056e 0xe0c3e1846b1216) (w 0x83e487820f101a 0x1b621c1c0710705 0x2434107888906fe 0x1ca1c8c90700e2))))) (q (q (q (q (w 0x2cfc0db81b3035e 0x157412b83ed0722 0x27741388275047a 0x236c65e86910d3e) (w 0xd9c15b878d09de 0x20bc101820f1112 0x241c485859108d6 0x243c4868277101a)) (q (w 0x2e9c1c187c300e2 0x2432038c071121a 0x184c486407392ea 0x20341358610835f) (w 0x1f0c039886d12e6 0x6be48681af067e 0x184433984ed1345 0x1cc4b981af0367))) (q (q (w 0xee2039c071121a 0x522038c0710b5e 0xe0431f41af929e 0x18820dbc93b03f6) (w 0xe0423e863103ce 0x1443c688b906fa 0xd520f3c071109e 0xab40bd856d03ca)) (q (w 0x5ee00f83bd077e 0xb840bd8e7903cd 0x243c00f853901a2 0x1ca44ad8999149e) (w 0x1e743a387530d82 0x242c3148581137a 0xb64028878d1172 0x1c4427888906ca)))) (q (q (q (w 0xd942bd828482f7 0x83e1bf80a283cf 0x161c29d840919e1 0x241c2ba8902847b) (w 0x182c2268c67098e 0x241a142c62900a2 0x384415685cb0062 0x22e41de83bf1276)) (q (w 0x293c4ad86290f1a 0xd943a9899914ca 0x1b5a156c071109e 0xc42e58459057e) (w 0xb8631480510b1a 0xadc00681430789 0x241c708862906ca 0x2994156838105c2))) (q (q (w 0x26646128a4f161e 0x8bc142875312b6 0x213c1b2878d1172 0x36485862900e2) (w 0xdfc02382ad0c15 0xd94028800d10da 0x242c3148071109e 0x93405882d2801b)) (q (w 0x85408780cb02ae 0x7443c787bd161e 0x24ec36786d112da 0x171c43685b5105e) (w 0x241c03184150d4e 0x16642c684bb11b6 0xed402886090c16 0x241a023c90b0c52)))))) (q (q (q (q (q (w 0x22e4051858d0b6a 0x2c631483650f1a 0x21b4117832f15ed 0xef41518cdf0162) (w 0xed4023875312b6 0x11e485862906ca 0xdf41bf8b2510d9 0x213c00687c3008e)) (q (w 0x3844483400d80e2 0x266474982d91bea 0x18a42cd86090ea6 0x3440680511216) (w 0x5ec4878071109e 0x3b4388400d9112 0xcec4e8404781ee 0x29c406480968163))) (q (q (w 0x243a064c12101da 0xfac64440f79a0a 0x22c20a1c4c90b26 0x25243e8802315b6) (w 0x5ee2d78e0e82af 0xfd4487424d925a 0x352a0abc157050b 0x92c6ae829507b6)) (q (w 0x2d9a125c22f089e 0x143c6b4429586fa 0x1160228992855b 0x2f52169c0511619) (w 0x1ec1ad42098412 0x111c13381710e22 0x30520b8ca2b055a 0x99e07283f10916)))) (q (q (q (w 0xc1c08882170c61 0xf2156cc971cee 0x44c22c84570dc2 0x16fc2ea403d822e) (w 0x9e404e857685c3 0x1ac43378bf30292 0xc0414580d912ba 0xc062668eb084f3)) (q (w 0x5940e389df0799 0x1eba0b2c3290006 0xd564da87b9066a 0x5de008801302ed) (w 0x2e0a1adc2c71585 0x2b6c3e9438189e2 0xe46319856c8707 0xb4a1f6c4e31789))) (q (q (w 0x109c3cf8215021e 0x7c61b981f08837 0xea41d581c90e59 0x7260768caf145e) (w 0x2baa107c365041d 0x2efa1d4c1ff0b3e 0x8bc298442389c6 0x75c231800a884f)) (q (w 0x111c5198ee2888f 0x138c47c444d8a4a 0x11ae2318096889f 0x245a270c1d7012d) (w 0x113c716871b0822 0x4547634445888a 0x187c14f8097024e 0x245c2928ee3088e))))) (q (q (q (q (w 0x144222860d097e 0x23947278450888b 0x7443818749088a 0x24dc02889e50d62) (w 0x1fcc07384231252 0xfb401187cd0a2a 0x183423489c687db 0x2394727891707d6)) (q (w 0x1f3425d84f109ba 0xfd4485802307da 0xfb602884231252 0xf8a222c5251701) (w 0x71404b447588ea 0x11c436d457583ae 0xfd448544d189a2 0x16fe1b589628aef))) (q (q (w 0x24322e5c0010fb5 0x1d1c30345df9196 0x10242c385f7023e 0x14ac00146178986) (w 0x18c278815c8007 0x12940b487188a57 0x6442f285bd06b2 0x47c2a4851f0ad2)) (q (w 0x17f436087070e52 0x3fc39844a58812 0x15f45f2454981e2 0x139c0af457d8a7e) (w 0x16fe16c85be8c93 0x25a337cb5f10b9 0x75c0aa46b98456 0x16042c388e48da3)))) (q (q (q (w 0x65c270815e8db3 0x12ec25f88db01fe 0x237429289da89c3 0x15c19784bb09c2) (w 0x1f8c6f0888289c3 0x227419781bd1452 0xcbc12746db8006 0x31bc31688288dd7)) (q (w 0x2a432446ed91c2 0x3fc37683fd005a 0x1d244ee87531332 0x239431488490c0e) (w 0x13846e98ced0bee 0x8ac11386cd01fe 0x227436c832f0dd6 0x23a45a088e90006))) (q (q (w 0x13862b086268153 0x1b6c0928c6f012d 0x1d4c4cc88e9065e 0xc44e8629137a) (w 0x239405488db0bee 0x192607e8dd28c0f 0x1e0c31785150fc5 0x181a36dc8db0c52)) (q (w 0x23a45a0832f1566 0x20a2303c6491092 0x192442486070db6 0x2a4001889d11ca) (w 0x2a466486cc8153 0x2a619788e91682 0x32c0738ae50fc5 0x181c51f88e48c0f))))))) (q (q (q (q (q (q (w 0xcbc474834f1106 0xc44e80b11092 0x1b36273815a8c0f 0xcbc30388db01e2) (w 0x2a605486d90242 0x2a402e8ced11d1 0x181e31483ec8153 0x3b458785cb111d)) (q (w 0x395c52f45cb8196 0xdf41a78ae502aa 0x1b6e090832f0632 0x132416d80210425) (w 0x21fc44482f305da 0x2c3c72b85550ef2 0x32c07880ed0b96 0x256c4cc89530db6))) (q (q (w 0x181c30487530e92 0x2e4197823b069e 0x84a2e5c26f00ba 0xbb4010857f05b6) (w 0x1fdc010c373020e 0x12ec4cc8953121e 0x1d2406580f101da 0x18240aa815d0ea6)) (q (w 0x2a943d488d50a5a 0xcbc11d826f0b96 0x15fe02e81210172 0x243c3fb862f126d) (w 0x14b40aa80f101da 0x172e552883d0f52 0xef420e82a70605 0x21fc41087db077e)))) (q (q (q (w 0x256c4cc87370ace 0xb6c16c84410e52 0x1e743a387530bda 0xb940e085f70c12) (w 0x32c07880ed0c0e 0xc6410a86d106fa 0x15fc2e5834f1b9a 0x1b642fb832f00ba)) (q (w 0x12ba153c1210152 0x13241f6893b06fa 0x2a419783f5121e 0x1d4c4ad87470e0e) (w 0xa9c6768aa50c12 0x25a181c6d90bee 0x821caca27072a 0x3b448787f70992))) (q (q (w 0x2a9405c80cb01e2 0x84a010c8d50f52 0x3b628f8af30a8a 0xcc0cf827d0765) (w 0x3b410a81e3062a 0x243c05389b91236 0xbfc11d80e701c6 0x48405c8003065e)) (q (w 0x322053c8d50f52 0xcbc54384790456 0x84c4a680ea8193 0x246c0cfc0ed03c6) (w 0x29c00f87f70192 0xe5444b8b0f149e 0x26644a983030042 0x1d1c3a987490e52))))) (q (q (q (q (w 0x2a943d488d50c12 0x2e409082a719da 0x17dc19781370476 0x67a010c0a90db2) (w 0x2c3c5278b7d003e 0x1ca438388d50f52 0x18243a989990e8e 0x130c20485f7154a)) (q (w 0x109422f8826814f 0xf9c536809707b6 0x1ec0168ab31436 0x234c388804700ae) (w 0x8ec41e80a7112e 0x1d44374832f026e 0x1fdc2fb8aa50c12 0x243a053c4c30812))) (q (q (w 0x57c0878b3909ce 0x1742968a710193 0x3240aa419f865e 0x89c22d40c9865e) (w 0x67c06480570e22 0x130c44b81cd065e 0x2a9430487470e0e 0x147c14680328193)) (q (w 0xb74105819f847a 0x1e7417981e10bda 0x1ca446a80cb008e 0x18243a989990e8e) (w 0x64408e41e18bee 0x3ac3328e331672 0x2df400f81fb0c62 0x7840648b0f149e)))) (q (q (q (w 0x102426180a706e2 0x1ea409b82ff0476 0x26643a3870711aa 0x17dc55286090ea6) (w 0x6a456440a78fee 0x29c40aa80950746 0x1c440238057037a 0x29c48d812913f6)) (q (w 0x1d4c4ad832f0fee 0x11e2fb8aa50c12 0x1c4426e86691779 0x29e197812913f6) (w 0x14b419781c51489 0x17bc0f18aea8193 0x47c25480338066 0xdf414180c9021e))) (q (q (w 0x8ec0d48a01077e 0x1d1c38388d505fe 0x17dc304875312b6 0x2a9426184d30812) (w 0xa3401940c986e6 0x17dc08f8cf50952 0xb6c0cf40338e0e 0x554065879d0bda)) (q (w 0x15c0648033021e 0xcbc17f823b002e 0x18243a3872911aa 0x130c26984090bee) (w 0x27ea064c373154a 0x38c3ce40eb865e 0x43c25480330bde 0x134c064871101d6)))))) (q (q (q (q (q (w 0x29c48d84090986 0x1d1c383804706e6 0x8ec55288d50c12 0x1e72019c5f705fe) (w 0x181c30440478c0e 0x25c5598d08814f 0x57c0d481d70dae 0x139c1f68003065e)) (q (w 0x16e46ad40c99682 0x1ca43a380a681d7 0xfa410a80eb0aca 0xcbc2f682d91116) (w 0x181c06440a78bee 0xdcc19784e7032e 0x32c07389031682 0xdcc36c85f7008e))) (q (q (w 0x48a023c6d9014e 0x24c02380a789ba 0x3267118918808f 0x246c00188a5008e) (w 0x16a075c64910a2 0x3ac02dcd31016a 0x40c39885150fd6 0xd846768b251542)) (q (w 0x47648d832f074e 0x246402980470fd5 0x2294576854907fa 0x104c501891b0006) (w 0x24ea023c64910a2 0x18a40db8be10316 0x1e4416583ed1062 0x94c04c8051117a)))) (q (q (q (w 0x31dc575875312b6 0xcbc48c86d90c1a 0x15c00b8003114a 0x47444582d900a2) (w 0x280c481864910a2 0xf9c71184bb0826 0x29b4096805302be 0x23c02380eb0fd6)) (q (w 0x15c2098a03065e 0x14e197879a808f 0x11e48d804719d9 0x2c442880210191) (w 0xc45280470e62 0xcbc06a84131406 0x13c405940479236 0x32603186a70206))) (q (q (w 0x13c421b4047808e 0xcbc48a80630206 0x33b402e86a681d7 0xa44428411d9236) (w 0x240a091c0cb01fa 0x12ec2738b77129a 0x18a409181d702be 0x3322091c6131232)) (q (w 0x246c676805d065e 0x5540778850825b 0x1cc40eb81210042 0xc452832f0246) (w 0x20c448b805d11ba 0x48e48d8ced1226 0x4b409186131231 0x47608e8047065e))))) (q (q (q (q (w 0x474091c2cb04a5 0xcbc0758ced00ba 0x178c42840eb9236 0x1b5a0cbc20d023b) (w 0x67e02881e7036a 0x6de566897907fd 0x18a40f382bf033d 0x36e442881b71232)) (q (w 0x229445e8791065e 0x244c2bc80eb0006 0x67e117888b008e 0xd741af850309c1) (w 0x5e40cf81e1874e 0x67e48d8917045e 0x67c3f58c6f00a5 0x246c5a0832f1566))) (q (q (w 0x28cc18e419f9062 0x67c1248b9507b6 0x246c1978b4107be 0x10120cfc83101d6) (w 0x1740028403048e 0xcbc0cf820b99da 0x67e07580471236 0x11c48d832f0415)) (q (w 0x18a4355420b81d6 0x214402881b71232 0x2294197819705f2 0xf9c02389130006) (w 0xf7c015822f033e 0x37b448b80eb0416 0x246c06a891b065e 0x33e43f54047865e)))) (q (q (q (w 0x3561b2836910a2 0x29045bf86891569 0x35444583a71062 0x246c00188a5008e) (w 0x3541b8811c81ab 0xcbc4528047025a 0x177453840478006 0xdcc42e40d58fae)) (q (w 0x476558804681d7 0x174096c1d702b9 0x69c0498b86832f 0x65c4f380970a56) (w 0x1374543822b045e 0x4740238129065e 0x17b42f28358808f 0x5a40b1854a823b))) (q (q (w 0x5a61fe802c82c7 0x161c2048e311c75 0x128420988491406 0x1ae4127419f8bf2) (w 0x3324081873d00b6 0xcbc0cf80630d4e 0x48408780470942 0x89c057419f824a)) (q (w 0x13ac52a84390e7a 0x2172057c05d065e 0x34b425241b79c32 0x17e41d287470e52) (w 0x213c23488590812 0x139c37a88490db2 0x3541be852b0976 0x210404c81d7032e))))))))) (q (q (q (q (q (q (q (q (w 0x4841b08ced0632 0x854113822f0e7a 0x21742d4885b036e 0x3563b88047065e) (w 0x2340dbcced10b9 0x1ca44a982e88417 0x10241d287470e92 0x32c42d884f0b06)) (q (w 0x12ec27984e71092 0x75c0cb805b02aa 0x854115820b012e 0x1284081832f049e) (w 0x35402b86a70bfa 0x67a105c859008e 0x16a442d8629097e 0x82c42c8047065e))) (q (q (w 0x242d8807c833f 0x5a4239851303ae 0x139c07f8a3102be 0x35402b819f109e) (w 0x75c0db407d865e 0x356273832f02be 0x5a642e832f1a91 0x25c09281c502b1)) (q (w 0xcbc06a805d02d2 0x1740db40d589ce 0x65c4f3815c82d3 0x67e0b484e7065e) (w 0x269475484d71091 0x16343148e530e76 0x216c42c85b90bf2 0x11c689854f0a62)))) (q (q (q (w 0x2074113807d10aa 0x1cf40cf812500ee 0xcbc06a80ff01e2 0x70c1d2420b82d2) (w 0x212442c84c30c52 0x215412880af0546 0x1dc40e822708fe 0x3c439e819f024a)) (q (w 0x5a419780d501fe 0x12841058103036e 0x216a057c07d008e 0x10ea057c0af12f6) (w 0xfac42484f108c6 0x109a06ac05d07ce 0x394c29e853f0b72 0x1d3c4ee86830aae))) (q (q (w 0x12fc314874d0e92 0xcbc2d4885b0b1a 0x2bc42781b701aa 0x2074023807d10aa) (w 0x31bc39e40d590b2 0xcbc04680770242 0x18a442c40f180ba 0x254c3a48ea901ff)) (q (w 0x3c40aa80cb1abe 0x13c442d88490bf2 0x215419784bb09e6 0x2bc023884f08d2) (w 0x3540eb805d00fa 0x3c40cb407d836e 0xcbc0db80d500fa 0x2be197812280fb))))) (q (q (q (q (w 0xfb431486170151 0x3ec3f440d5808e 0x33b417680eb090e 0x17ac08781550196) (w 0x89c2b3811f0bda 0x1024273832f042a 0x1d1c39480470152 0x1d244a987531332)) (q (w 0x14427886d90c1a 0x243a075c4bb00fa 0x28cc6ee40f199da 0x8407880331672) (w 0x10243a3870701d6 0xcbc36c80a90c1a 0x1f40578051008e 0x1a9c27884e70976))) (q (q (w 0xce55980968043 0x2bc19780210582 0xcbc09280328043 0x13cc676893881d7) (w 0x2bc01080eb02ba 0x7140194021865e 0x86197802103ae 0x19a019c08d13cd)) (q (w 0xcc0aa815909e2 0x494046800501de 0x10044964005864a 0x2194487818107d6) (w 0x12ec06580fd0926 0x23a401382fb0b3e 0x279c6ae84670be6 0x34f440d8125011a)))) (q (q (q (w 0xaec49b4033864a 0x19743a986970486 0x10bc00540af8b12 0x2bc25f891b170e) (w 0x40401f8231121e 0x2ef40ac815d07c6 0x69c40d803309e2 0x35744f38319042a)) (q (w 0xc9469e8125011a 0x12fc0574005800a 0x12cc0ae891b007e 0x254c5a9403389e2) (w 0x1d2448d80cb015f 0x132455584dd02aa 0xcc474802700ce 0x23404a8237000e))) (q (q (w 0x69c0cc881b024a 0x32d417d4027842a 0x1409280271282 0x49464e83251a7a) (w 0x3dc19281250632 0x16a2002c3251a7a 0x34f40028939064a 0x1d0c0964005864a)) (q (w 0x9e189829b012e 0x10ac0ae84071ce1 0xce04b874303ae 0x33b2033c6290211) (w 0x31ba04ac227119e 0x1d5449c8ced065e 0xcbc5a0809481d7 0x3bc01040959272)))))) (q (q (q (q (q (w 0x484676805d02aa 0x22bc49c832f01d6 0x33b2010c0950006 0x2064010893903ae) (w 0xfe46888b308043 0xac0af409589d6 0x13c467681d70856 0x12841978aef0206)) (q (w 0xae02b8939008e 0x2ce438489530c79 0x12844988197021e 0x1162075c4bd0812) (w 0x151408e85bd0e26 0x47c2b385690322 0x338c37e86c10e52 0xdf410a8469090e))) (q (q (w 0x28a418c831b112a 0x7bc25e80eb029e 0x3f472285df0fea 0xcbc3d288d10196) (w 0x1c00188af1272 0x12844988099002e 0x3ae2c180470812 0x24aa078c4e311f9)) (q (w 0x1f464d80f784fe 0x2ce438489dd1d0a 0x12ec273810f121a 0xcbc075815f02aa) (w 0x15c41d8003115e 0x11c20484a11262 0x2064010802b11ce 0x206402b86a703ae)))) (q (q (q (w 0x24ac69b89fe8057 0xac67640eb91ce 0x1b32015c8191272 0x89c3aa85df0242) (w 0x24e4676805d065e 0x231c0f94109921a 0x424127411d8a9e 0x24e4676805d065e)) (q (w 0xfbc6ef8a888213 0x39c30d84e90fea 0x16fc2f880cb01d2 0x14fc04c88d105b2) (w 0x1a9439287030e3a 0x47e1068c9b0e4e 0xcbc1a78bf507d1 0x27443aa41219272))) (q (q (w 0xcbc17d4123865e 0x4940a78b1a824b 0x48c4fd8b05016a 0x1554075811f10b6) (w 0x33b402e82b7065e 0x424234847f1272 0x22bc090889506ce 0x40c498883b0006)) (q (w 0x3ae07b80470942 0x3734209811d0ea9 0x484075822f09ae 0x1284197802b1a92) (w 0x8440c8939008e 0xae22f8ebe8043 0x24e2010c0211269 0xe7449c40eb89ee))))) (q (q (q (q (w 0x29bc4ef8b2881ef 0x8bc49383290736 0x8407587ce8213 0x65449c4021915e) (w 0x206401089df0652 0x4760ed83d281d7 0x206401080f71409 0x47414983d281ef)) (q (w 0xca449c839d023b 0x3ac01080f70456 0x9dc41e40219032 0x34d41a388230f62) (w 0x1842075c83b0c26 0x1ec441d80f789e6 0x20ec1eb8298823f 0x26ea090c11f026e))) (q (q (w 0x1064697861109ca 0x37a2091c23b0942 0x16bc41641258036 0x20d40a7c4e3025b) (w 0x47c08b841f02b3 0x20a426d88310976 0x2eb4272882f09da 0x4841da8bcd1076)) (q (w 0x2b7c40e41699076 0x13bc4148835171a 0x48407587f9023e 0x20ec5d684e5105e) (w 0x184c19689a2823f 0x2eb433984e5023e 0x4840b480eb09de 0x163441c40eb9076)))) (q (q (q (w 0x207452083d6823f 0x5a631488388243 0x3aa013c4f1004d 0xfd4417419582d2) (w 0x3b2090c121032f 0x47c07540ed829a 0x39fc07480ec823f 0x1d4c3948999161e)) (q (w 0x1b6429d8aeb0e8e 0x1db441484131406 0xb9441181c1104a 0x1284090882105b2) (w 0x1fe41eb8047097e 0x20d407583f5105e 0x11c25088350192 0xfd441787f907ae))) (q (q (w 0x110c1f785568193 0x18ec2f8861b0c32 0x27745778e7f0a7e 0x1d4c3a481fd1332) (w 0x47c3068aeb0e8e 0x285c02888250eda 0x12fc09082d908d2 0x3a607583d7008e)) (q (w 0x280412f818d0371 0x20e4151810f0c52 0x2d04124809914e2 0x1f5433f822f19da) (w 0x32c0738031129a 0x60463b860d15d6 0x3a44148c110b26 0x12fc23480c90aaa))))))) (q (q (q (q (q (q (w 0x8c41e832f008e 0xb641fa882f07ae 0x20943b688210382 0x3ac090805105ca) (w 0x20f2064c7f91046 0x3b611780e987d2 0x854074414d865e 0x324075814d027a)) (q (w 0x4f63fc8047065e 0x1ca428d86ef0ac9 0x20bc3a384bf04be 0x20e404a8629137a) (w 0x2a8410a810f0de2 0xe9c1f48ced1452 0x208c0908051069e 0x20a4031832f0192))) (q (q (w 0x14fc075857b027a 0x1fe402384a10206 0xcbc06480ed107a 0x2c2c22d40958ff2) (w 0x3a2076c32f045e 0x3a63fc80c9065e 0x1bc4087805b01a9 0x3ac1a78ced1452)) (q (w 0x40c19781211046 0x32404a883501da 0x89c10a80470942 0x16e41e87f901d2) (w 0x16e02d83d7032d 0x25610a8ba1045d 0x7dc0a080d10bc1 0xaa45278a3f08b2)))) (q (q (q (w 0x2a5c0c589990b36 0x1d4c4ad8659013a 0x48402d80510112 0x1db441280eb1046) (w 0x32438a838e8193 0x2740c582ff0eda 0x1d4c4ad8a970cb2 0x1d3c3418c430b36)) (q (w 0x208c028805b0112 0x176a064c0eb0242 0x1d3c341859b014a 0x2243a9895b0cb2) (w 0x16b2052c0eb00a2 0x1db405284590a16 0x19640c58999104a 0x256c54b82430516))) (q (q (w 0x1a5c621859b0192 0x208c02880890ea6 0x296090805b01d6 0x81405282b90b39) (w 0x90c1228c4b0516 0x196454b818b0192 0x310c2cd88250eda 0x1d4c34b899912b6)) (q (w 0x208c028805b0112 0x7ba02dc0eb0242 0x16c17288230a2a 0x208c0b488390242) (w 0x16942db405b81d6 0x295c4f98523025a 0x57a02dc83d00b6 0x23c02f803318be))))) (q (q (q (q (w 0x2c52019c46909e2 0xa421d405f8e86 0x17ec2c4899a8053 0x17ec2c48043014b) (w 0x3261718dbc8087 0x6600c801f0481 0x20f206ac629041d 0x2ea2074c4b70a4a)) (q (w 0x207c1a98de30a2a 0x3b6075816900b6 0x2d541ab81e304b9 0xa042f3846d01ca) (w 0x27741838485091a 0x1d244b686c112a6 0x30442c9860d0e8e 0x17ec412876d106a))) (q (q (w 0x132402d881f05be 0xdfc2d780eb1052 0x16843ea805b103e 0x48641783531752) (w 0xcec4b689570a55 0x1fe43a381a9103a 0x375c2c683bf0146 0x20943b686290576)) (q (w 0xdfc16f80eb0bf6 0x20e4076805b103e 0xf5c09085af106a 0x1454416882f1752) (w 0xd4c1da84e307ea 0x143441740ed81da 0x12ec08a8831097e 0x16c40f85fb0c16)))) (q (q (q (w 0xc24087812d01d6 0xb7c2fd86cf12da 0x375c41a862906fe 0x3b436989a51072) (w 0x20f402d881f01d6 0x38d41c385c881db 0x256c1b985d11cf2 0x1adc73d41159332)) (q (w 0x18c401882348243 0x63c23e84590d32 0x25b416b82d30f1e 0x5061c38308827b) (w 0x251c10f83851a0d 0x4b20a6c72912da 0x20d4418841518aa 0x17ec6eb89bd1386))) (q (q (w 0x3ac0ca805b103e 0x399a096c1971072 0x5a60a786610a2a 0x207474385150fa9) (w 0x4b43a9899902d2 0x207c0768821032e 0x111c51740ed80b6 0xc2c42b803c825b)) (q (w 0x18c464b828f03f2 0x36cc20586df055a 0x17ec10d8d7917b6 0x41441141698b2a) (w 0x62e3d8818181da 0x146c1be86251079 0x16e408b87671b8a 0x1db406f8d7902d2)))))) (q (q (q (q (q (w 0x25b43a484cd104a 0x1a5c3a387290e0e 0x17ec2c482b50ea6 0x5a6075805b103e) (w 0x208c0b48adb0ff1 0x2b6c411416981da 0x88c0d7418d81da 0xc14343809b0432)) (q (w 0x16542fd82ad0612 0x20b4464883c8137 0x1db404d837d09c6 0x25b420c8169104a) (w 0x37c3a986470e8e 0x17ec15a8749099a 0x1fe42ca805b103e 0x53c41a80eb031a))) (q (q (w 0x136420880e88137 0x26c08781171062 0x207c417841902d2 0x26e0a7883500b6) (w 0x1d244a9894f1dd1 0x20d404d88290cda 0x16c40f85fb029e 0x26e075882f099a)) (q (w 0x37450e40e98316 0x37626c85251dc6 0x32400c82bd0279 0x20f2064c96d1a1a) (w 0x4f6076882301ba 0x16da0b4c35b0725 0x29d46f5418b882e 0xc2a0c7c47708f2)))) (q (q (q (w 0x11bc04e80410b46 0x12a40a381490bde 0x25144b687070c8e 0x45c30687470ea6) (w 0x20ba0cac5fb098e 0x6543d8810115ba 0x20d40c687f90b2a 0x207c0758825029e)) (q (w 0x32c09e883100b6 0x10464b83508203 0x51c0a486df013a 0x25144b68647081a) (w 0x18343a3875307ca 0x45c26385fb0b2a 0x1fe40c087b102b2 0x207c07588250eda))) (q (q (w 0x4f4418841900b6 0x208c56d81010196 0x26a080c2f501da 0x40419b87b107ea) (w 0x1f5204dc0ed1046 0x26c40e851513d2 0x4f441883f5105e 0x47c0ac409b81d6)) (q (w 0x7b441a409b8136 0x16c40f85fb029e 0x26c41480eb0992 0xfd441787d501ce) (w 0x16c074881c80b7 0x384774405b87ea 0x19b43a48953099e 0x16e28a805a8137))))) (q (q (q (q (w 0x1852074c20d0ab9 0x163407440eb89ca 0x3b6028889081d3 0x1ed2080c4350c25) (w 0x19bc496411f9cbe 0x2c7c03c83d4827b 0x1f5c37c805b0592 0x1e611d83410706)) (q (w 0x37ba0a4c09b14b5 0x3743f5414f8b66 0x5243f18147022e 0x25443a984cd0c8e) (w 0x1a6a0a4c5fb01c2 0xdf450e8307042a 0x26c0d487e307a2 0xb240a787e90292))) (q (q (w 0xb7c2fd86f900b6 0x1fdc03c87ad12da 0x25443a989990e8e 0x277a03cc1650fb2) (w 0x5261e783d50742 0x1b541e681db1439 0x1f5c0a7c3350292 0x1e63f787f700f2)) (q (w 0x1e603c8d350fe9 0x56619b81d9079d 0x2b0c1cf82c70799 0x11620a4c3410292) (w 0x4b431141818dc2 0x38d40a686ce825b 0x65629389de831b 0x16c69a82030ff5)))) (q (q (q (w 0x1c042d989610aba 0xfac2718485109a 0x1394428884f08d2 0x163c30884bb09b6) (w 0x232418788c6832f 0x8c28b884e8333 0x210c07b87b3033f 0x67c4214197832e)) (q (w 0x69e6348840833f 0x266c4c5854508ad 0x86c2ff896d0e52 0x34d409187fa835f) (w 0x65c42a41b785fe 0x21240cf8859036e 0x65e26d885109da 0x67c0cb8be7107d))) (q (q (w 0x3dc3d941978c22 0x32347194197832e 0x17f420487070e52 0x13542388652833f) (w 0x1961178064836f 0x189a0dcca7d00b5 0x1d1c69341c1945e 0x4740ca86228387)) (q (w 0x65628a87e6823b 0x1eba0e2c8870f71 0x8c3e441d789ee 0x24ac2778d8c83c7) (w 0x16442cb8c0283df 0x7bc2c8893503de 0x2400883e083df 0x19cc30840138026)))))))) (q (q (q (q (q (w 0x7bc20a84b903e7 0x3c20fbc21b042a 0x85420a85310ae2 0x7de0fb81ef0436) (w 0x81628b81fd9272 0x6cc4968591126d 0x7dc10d82ff0476 0x17020fbc20503fa)) (q (w 0xfec00a868514ea 0x15c447c847b0abe 0x166c10a89370a62 0xfdc10d841503ee) (w 0x138c64241fd83ee 0x7dc0fe8b90840b 0x126c34081ba83ef 0x1f603e883e8377))) (q (q (w 0x24644378b5b101d 0x1f120fec91310a2 0x27f4209420b87e6 0xbda109c47108ea) (w 0x87e30e87970622 0x87c3118529063d 0x231c25c85470be6 0x1f442fc87c50822)) (q (w 0x87e2fb80510f66 0x88e31486571da5 0x10443b180f50ead 0x13642fb85f90f8a) (w 0x1f1207ac5f90f8a 0x8c63e885f90a4a 0x1e7c0978055010d 0x8c4119841109b2)))) (q (q (q (w 0x3d410f85f90f8a 0x138c18f40558bee 0x3d6314893a810f 0x4be3148d0f0111) (w 0x36ba10fc5af010d 0x21d43e4423186d6 0x11fc3e68ad3043e 0x8cc28a87ac8467)) (q (w 0x9b43d7420b8416 0x1f1423484bd12e6 0x1f343e483eb07e6 0x6ca105c20b0f66) (w 0x82a119c613064e 0x13bc3df420b843e 0x145c3e1420b8416 0x16d402d420b8416))) (q (q (w 0x8de2d98086846b 0x2be2105c20b00b6 0x1f0c1b98b19088a 0x21c28a83f50f5a) (w 0x1f343dc86290fa2 0x1f4211ec20b0f9e 0x1664228424781ba 0x1f1412387bf049f)) (q (w 0x74438187491c5a 0x1f3c02882ed0d62 0x2443e8424785b2 0xddc2d282470f6e) (w 0x1f0c2d98ad300b6 0x14541fa80870f5a 0x1ecc11e820b0f9a 0x85c383858a847b))))) (q (q (q (q (w 0x1e1407282478e8e 0x2be428d8add0c1a 0x1efc06e861f0f8a 0x80c15987a71932) (w 0x17ec2c687610f76 0x1b9a129c9f30f6a 0x94c3d7835504b2 0x5fc3e24253876a)) (q (w 0x21a12cc61f0a4a 0x96212ec7d116ea 0x1ee415b825d06fa 0x1f0c3d685a504a6) (w 0xfd428a87c9010e 0x82c3e787cd043e 0x8dc02d87d1047a 0xadc2c686d6810f))) (q (q (w 0x8de15985d2843f 0x8f60b68c391965 0xc2c0fc813f0481 0x102c36f8c970c62) (w 0x4fe1048db3006a 0x133c24c8a9501ad 0xf4420587ef0352 0x116422b86e10d5a)) (q (w 0x231415182ab057a 0x341c1be85450f32 0x17b41858113022e 0x24b206bc5fb0436) (w 0x1d3c15a890709a2 0x244c06b823d0c86 0x17ec6d9830b022e 0x1e64462821b0b12)))) (q (q (q (w 0x35e20385450bda 0x24b426384d11225 0x1d1c15a860d120e 0x17ec20380d712da) (w 0x45c48940d78b12 0xdf435f8ee30616 0x15a4651892d0e5e 0x16242fd85ed01ae)) (q (w 0x131c30640d78436 0x82639487470bf6 0xad4129c3f5120d 0x35c05287290e8e) (w 0x35e2c485fb1152 0x240c48780dd18cd 0x228a12cc4cd07ea 0x133412c825d87ea))) (w 0x35e4021820904b3 0x35e2c480d70a7e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,837725059920863261),(1,106115154387097),(2,6752323574879898247233),(4,15705260165),(5,122060287901856),(6,954865383704789057),(8,15705260179),(9,15705260231),(10,89070240825456),(12,10920940888539839766533),(13,844301706370777174356961468422),(16,136351723749416),(17,5704785945),(18,7268845924141365510277),(19,60755569920634221036290201),(20,68916741666351189186420872),(21,15496206336367933587504),(24,119989614136321549866778630),(25,3813890246368334787164572014708374904375009365),(27,4828252907569507753503134519829415295063326724),(28,36573806527518268107169837),(29,11363433064927097757716),(30,267898183850559455327238934565401592238895234302394372),(33,36574064790963392231170089),(34,89464680084040121072164881),(35,100616656592982),(36,50779016958413228938289205),(38,9740205143287027277828),(39,9740205152083120300036),(40,974901),(41,55314776475501594624000133),(42,7416415359934053408792),(44,2089338278755945224308930929426438),(45,1409068),(47,532374972204375226847826526361),(50,69218382699329952165331046),(51,36574175403855696391274537),(52,117110136389781),(56,14228562004),(57,116560380231764),(58,279804977391716493208316051481),(59,55617339989819574940057736),(60,8412584585258840055836),(62,6641589058989466239028),(63,1531332181107581010),(65,16711868600),(66,17114521703),(67,1245208),(68,13872496543863264518185),(69,299612622593814306417486962729),(72,140203706032315),(73,13423403111),(74,886420382720331309042683936869),(75,11678236816),(77,36574359929854224497025049),(79,28319894875150207070679122471971175489453024133124),(81,21270102361632173664320934890470547462),(82,108203325463027739284398121),(83,1148536115768516761),(84,60453043250254894217355336),(85,1144014920934695031),(87,1878049428964286484),(88,99517144965267),(89,69218973071709751813152921),(93,217903743264660562530653118484),(95,1058465771750334620),(97,117658147291287),(99,107598567364772951415431209),(100,169913210443746381123586412665374953641251481775825170452336254982),(102,140203706032287),(106,2454451367925237190204247874379782),(107,4624689005278301070401938850652185),(110,140202162593985),(111,1032473428561955796012945842181),(116,107598862566730122054246445),(117,16711852216),(118,13872496525718638207017),(120,16644915320),(121,815240603533222000),(122,96718530190178667869937709),(123,2039961),(125,729669461565677652),(127,810718859547385908),(128,16711491696),(129,14362927207),(130,12953493657),(131,11363577191111095255069),(132,7416460413526674317414),(134,36573843421020160629440532),(138,71947061700092815725437015845268332550),(142,9408708776785907925161),(143,819748044538282008),(144,402938189412703410889899835394244791697424),(145,616563357282299010553739550745),(146,16783288514256943777325671297853890566),(149,35667370430758766072111111),(150,9408839395469893787801),(151,299617156987997586809199894569),(152,549710364954037452123745222802),(153,824258248953741414),(154,963870386419851410),(158,13135225820142959427687),(159,231996578973337073842530294756279769690290523084210201),(160,93696104744499372198453270),(161,13135613070881738891337),(162,17047568597),(164,140200685936793),(165,10330573032681254363144),(166,124825760307802111104966703),(167,140200686035113),(168,106115422937257),(169,108206203191135883687157858),(171,17047134377),(172,106115624247449),(176,11363649248705267540013),(177,2150123604822501389363800002658310),(178,12953510057),(180,869297544299356313),(181,9187509978587557429312),(182,89464311009550906924777497),(184,1144020420774961309),(187,8634058114030718124187),(189,2080997),(191,299615644871582450331851030557),(192,1472702368930988038),(194,96718788228419618685190173),(197,125359560687718),(198,316946806048848137479722033199),(199,118211661488284),(202,15705260060),(203,16711581748),(204,9408897932368371179622),(205,9408708776785706557543),(206,10469343260),(207,1022615545308111231651678953545),(210,11843354693005629464631),(211,767579046048839622079690473513),(215,562164749147958018611919163929117251993604),(217,9187509989582472282214),(219,75263565330337946668548248),(220,869295895434493996),(221,19344510362924130062434310),(222,55617007930405251917725829),(223,16711590041),(224,1148548761762881680),(225,1855553423341846583),(226,1121501872478748696),(227,12953329823),(228,9408681745840482754707),(229,869291496448434329),(230,10805813401),(231,13134550210372348321833),(232,3416373),(233,12953329821),(234,64987179264703143416766617),(235,9408596165900206874664),(236,12953329817),(237,12953329809),(238,810733699196231725),(239,14124386227962115924295612256487645190),(240,9408681751337973727335),(241,1026904284635766849),(242,119988322760644801400455172),(243,174244678526295013159557535681429213675526),(245,124825206662251983023669283),(246,36574359929855874569936916),(247,125352379490345),(248,11363487113620989648921),(249,2040007),(251,57728051781671),(254,5030602147047775173510061252853820),(258,15705342052),(260,13245307237658813456409),(261,16711352344),(263,2596448042191427449256277019369478),(265,1031441426817802372),(271,2596448046424401973983293284392992),(272,89464311009554755215458329),(273,299615645720218265906821046313),(274,10847144912193109418018),(276,92919941062758),(278,96218610196582),(279,100616656707686),(280,34155954888288459867701293),(281,9187509989582405173350),(282,1876012),(283,111225898279995991730266153),(284,819750800901554279),(286,27038940069582653391767368508222377607834600882182),(291,34437981663544737010347859723870185973354376249348),(293,8449473578054781837414),(294,2080868),(295,13872496543863264682057),(297,15301640276),(300,544984488951152665),(302,12885590080),(304,316949224232519763310613471273),(307,881516070503235676833973510149),(308,2454463747326441799827081155461145),(309,616559731611716874730140409881),(315,1148510821765619737),(316,119790028258076993832314339586583136772102),(322,2080852),(330,11437841569857290018857),(331,15368847404),(334,17114194087),(336,15771943014),(340,96718788228420168709431337),(346,13872496543862660702233),(352,65288746528717261757423752),(359,815218059987574869),(360,105564995944616),(361,1396146124611698710),(362,576527278596071492),(368,7464832940408637196661156951228462),(376,18777069626035628675292128001323728921),(384,13872528070708044423193),(386,1396149973036613654),(390,27038940019215711862439869974381233780620670418950),(418,16711688345),(421,1387141124380196893),(432,9408681751338846199955),(433,1148520721598988442),(444,140200283398247),(448,7416419872882147139732),(449,869294244354129948),(453,11437512782895235981337),(455,19042721724462630468452358),(456,1338799979950018800216235059494916),(468,299608088568588428247082311721),(475,10478385674401981112340),(476,15705210964),(480,96721112950556404138606640),(485,869297544702042265),(492,13208400242012188368963),(493,97318390276254),(494,30529029805961730265759748),(497,116009349562500),(502,66527970205749),(505,2040023),(506,213),(507,109959283810345),(511,125358554284229),(512,1031448573710499972),(517,179226167279687),(519,17047396525),(520,118210990497894),(521,14362935495),(522,15369789542),(523,15772442726),(525,6288106593133127773744091674107957),(527,31133566493744192247373846),(529,1876080),(533,7969898772232433442952),(534,140200685985894),(542,34154847867463557793947673),(543,762635143024302555813766381596),(547,999917878022185105),(548,130857051930726),(549,954868685662224433),(550,9408812373322373718169),(551,1917040),(553,299617156656046260526568996889),(554,21762362033678585266511876),(555,163424709612943488351884935172),(556,1783450743219552262),(558,1121482073484525593),(560,1513254010118275088),(561,14027399313),(562,131403519107230),(565,114912455409822),(577,11363649242107526488084),(580,316949223900293706456066531369),(581,1531278304836354068),(583,249116769473039871260566987891364193443876),(584,1121522215592435814),(586,846787561231138974403494821961),(589,1805968741356404742),(590,13909421554459095138384),(591,11363649242107862163485),(597,1769972933713297474),(598,3791507817615253964057754444230164371015368720),(602,4464575988282216300617),(604,124258102853734),(616,140202162692294),(620,14564384969),(621,16711885015),(622,14564384921),(623,116559843663956),(625,219),(626,16711885013),(627,14564368537),(630,16711885001),(631,2040009),(632,14564270233),(633,16711884953),(634,1121522215524966502),(635,1148483880039546905),(636,973128469113632278444939690020),(637,15938536370522745880602),(642,1693423836756582503),(643,1148536115432898704),(644,1827033),(645,983017480915942727563469889542),(648,7464243683368047276317643259781161),(650,157),(651,2040021),(652,89464348029142593159110664),(654,5050849884961114803738298037739623),(656,14967070935),(657,17114587355),(658,17114587351),(659,17114587295),(661,7416419872882147139734),(663,1826977),(664,130857051668582),(665,14966988961),(666,1712289),(667,1777825),(668,688156),(669,1693419987257712713),(672,92363339210797),(678,1071980969417031782),(681,11437445232199628939305),(688,16040419431),(693,8412580083309285474341),(694,14610114065644726231046),(695,131407344418919),(696,140203773485158),(697,7969961829224621981798),(698,11678261401),(699,917588),(702,13134545706773861965860),(709,3813592142563889999606603900427650984375795716),(721,163424709428498568361369796612),(724,16711614617),(733,17114710231),(738,51509349569727833335590680667038547972),(739,1148542161538850918),(742,534854781291855219797137703048),(743,10920981453922304860198),(744,71947061700092815725437019693559029766),(747,13577380161132322627601),(756,4538367472023160397860),(770,1148547110549250150),(790,107605761608481292578889773),(792,14499438098204019703812),(793,14647012050793696116740),(794,34155881038276065239531540),(795,13909313461467612618797),(796,136902083264576),(799,163421989087109479419942584324),(800,3449141),(801,3481897),(802,3514653),(803,3547417),(805,125906966806556),(807,3252489),(808,3318025),(810,1337635617702215768),(811,127244165425920274380202025),(812,96718530190178667735621664),(813,136902083149888),(815,3481959),(816,15302615212),(817,7969961824276283056281),(819,1148522371134881948),(821,13872528070709923848245),(824,7896161293195117494297),(826,1031444175731179717),(827,102816619552941),(828,13134590743870720811049),(829,116553870049308),(830,139652205051969),(833,3481969),(838,1328622920084013102),(841,3449129),(842,34155954726156674259066921),(843,3547433),(846,1148546562806939732),(847,3416365),(849,3481901),(850,3547437),(857,17114292407),(858,49183545469678380495379195807093956631),(862,28412966877252667945926681),(863,3547447),(864,3383611),(867,11695532999000167858180),(869,12953436321),(875,316949224417000704401566203936),(876,109959283810407),(878,1148524020201005217),(881,17114316959),(882,17114259615),(884,3514697),(889,299612925305010656780795355165),(892,1387164214527172653),(895,140200282816576),(897,3514709),(899,3383639),(902,128657491558440),(907,1026909785281298532),(912,3449189),(913,576527279669944356),(916,3383655),(922,954852191243370580),(929,905319193217540233),(933,3088753),(934,113643749955255696165109847),(947,12617996332616766644249),(951,11068339207341588430889),(953,140202430963815),(962,299617156656059768576068075556),(964,128657491918932),(965,8043735282074315481172),(967,1396149973036736550),(969,842268249416818790),(975,8191327264457543041126),(979,36574359929854224496959529),(981,38690090808141321588875284),(1008,8412471988114417819676),(1011,128657491460124),(1016,15369535590),(1026,14698373290),(1034,869297544232247449),(1062,128657491656756),(1067,6003892859837550505253113956696081),(1086,7084387492801674715164),(1088,1148524020402356384),(1091,1121501872479477824),(1098,12483231802),(1101,7379400247656378327068),(1104,128657491755072),(1109,15369650278),(1115,1144024266716422233),(1117,25691703047370651400871958),(1119,2287666511357753344020),(1124,140203504681062),(1150,136355147104376),(1152,14647039066893768007684),(1167,11363577187812694728733),(1177,15772303462),(1187,108203030288100962167349295),(1188,12148088985),(1189,3088693),(1190,1697913691146199113),(1191,1482773),(1192,206718655995932),(1193,3416405),(1197,3547457),(1198,1387141674270367764),(1199,1148538315932745878),(1200,3481957),(1203,13872496543862459400233),(1205,316949223310020417943788298265),(1206,3383607),(1207,1144040213863538790),(1208,119859653746752),(1209,16711590057),(1210,16711606453),(1211,16711606425),(1213,136903493345433),(1215,89464680084046718611824678),(1216,6004068663643959707513209691119654),(1217,1391678813230661720),(1219,11363649245956354228269),(1221,886458763938104537794700689430),(1223,7896107249999589056584),(1224,250090185208498722006635028500),(1226,26297272793356932942602248),(1228,3547445),(1230,13577744952702140219440),(1235,881516070503235678486194061332),(1236,7896035226495579521170),(1240,255046175757377598275650396196),(1241,136903694672053),(1242,833265447134036008),(1243,139653346279526),(1247,833258850064728128),(1248,13872528070710259277909),(1250,833258850064269364),(1253,1873563973359304792),(1256,101167217713299),(1258,36574175475925936020922413),(1260,421996660355358394052522362193109764456468),(1262,3416421),(1263,106114751733918),(1265,36574175462415135796535341),(1268,4464580488033418518557),(1270,117659824758903),(1272,671102871911718997),(1274,4464575992130372706340),(1281,1031433178601300070),(1286,26296424243129542303260697),(1288,36573843362459620370456612),(1290,6715371477258046119973),(1293,6899798442230055862412),(1294,140200686117008),(1295,1148524020200898704),(1301,102815948365981),(1303,140200551866512),(1307,999917878961684563),(1308,1917146),(1312,12282405017),(1313,1607818055877279780),(1315,777463219196379063835288641562),(1317,12618117933655130808342),(1321,125909249728645),(1324,106115020038291),(1325,10469670940),(1328,529893348694783285178199670809),(1329,16040444007),(1331,1396220891536728086),(1332,15704752156),(1334,95668317429913),(1337,106114751766686),(1340,11363577188362316185625),(1341,38690090808141321588875300),(1345,11437445230550093021225),(1346,1531272257522049043),(1347,968375087236694169),(1349,11363464597821876183081),(1352,9408960980014106779808),(1353,125909249630341),(1355,96718788444595699803717673),(1356,11437512782895236112425),(1361,106115154387101),(1362,139646634762305),(1363,139650862686329),(1366,1144019862696714295),(1369,6789226074075802443912),(1371,140200686059703),(1377,106114550341785),(1378,139654688612505),(1379,963836848227688533),(1384,17047691336),(1386,1603338098971418697),(1389,12953493673),(1390,544992735355641876),(1391,16711688373),(1392,140195249258554),(1393,1400686012485402712),(1396,16711868617),(1397,36573843362459620236214308),(1399,905324141758062694),(1400,15704744048),(1402,1745008),(1404,963853891261898837),(1405,11363649243207575085076),(1407,1531291499177353236),(1409,119859318202531),(1410,9408663733092046102681),(1411,34155954888303855178162196),(1415,1387144423317872660),(1417,3800484172986323378212),(1419,89464680070535919931039752),(1420,38690090736097471781838877),(1422,37887379405293939354674200972111290504),(1424,6937081796493077469748905346785305),(1427,84628054247692739853574152),(1436,103367511405016791560798230),(1444,1026913077574344741),(1445,8412679134458977919061),(1447,120411020517574),(1452,4381530368342878068671140659871889),(1453,36573732681995178113146921),(1456,117659958976631),(1457,14698397883),(1459,11437445230550093045801),(1460,17046011932),(1471,129205368479917),(1475,8191327264457341984921),(1477,13872496543861586862121),(1478,3726625148993387438105),(1479,4464643546124783263780),(1480,125352446599209),(1482,6789181034780523896965),(1486,125358554259593),(1487,67400824559824458830200857),(1489,1603347994710417444),(1490,136902688120985),(1495,89464347821972611783745544),(1497,1144051206966386752),(1499,7517012012),(1500,846844688030451579284428832793),(1504,75263602129241704745992344),(1506,14630649900),(1513,90671650283070558885355537),(1521,13577880068937499869232),(1525,982954919705807997295122317321),(1526,954852741670437013),(1527,15167840403),(1529,84628054247696038992486420),(1533,13134550210374361522217),(1535,31133566412661804620914708),(1541,1337601528479195177),(1547,1603406268893798436),(1549,1603340298196131876),(1550,2080796),(1552,1531273906991308820),(1553,14630649956),(1559,1387141124380139545),(1560,106115422937258),(1561,17114579007),(1562,55617118570335098304102545),(1564,10920940892388331929605),(1565,12953510069),(1566,1603338648726872099),(1567,107605761608481291773485076),(1569,864785694038827049),(1570,819754096349077556),(1571,84628054184644544429195281),(1576,89464347821974261319671843),(1579,13909421528067594485808),(1587,954873080286224409),(1589,119860189790252),(1591,828757450534559877),(1592,10920972448372451778596),(1594,13134563722822712401961),(1597,24482445096286304323436550),(1598,1531271707766235156),(1599,136901480063124),(1602,128658163056740),(1607,140203504681135),(1609,108203214796077944535818278),(1611,14499438109751106387972),(1612,4169428086949006385193),(1613,13134590743870720876589),(1617,272378244514438206082985115689),(1620,26599504347338682325344261),(1621,860287594587676818),(1622,136903694753975),(1624,11363649259700249575429),(1627,3456776133339972999802994985281808532812906500),(1630,89464679944441726964629529),(1643,31435797993684395570643012),(1650,869295894494970001),(1653,16711852233),(1654,1148518521636069520),(1659,59489240908062784699889769356160589865),(1660,99517144998041),(1662,103367511432038939215175750),(1663,886458763938104537795170590761),(1665,1603389776219381858),(1667,1396170314471628838),(1670,89464680070535919931039782),(1673,16711606441),(1675,107605761608481292243345444),(1681,762607638043215271146415267860),(1683,1693423836756508727),(1687,3800421132487614603289),(1690,16711688361),(1692,113945612425733335698423846),(1693,2454463749140420897130723569901606),(1695,4464575992130573803561),(1700,1148519072331587753),(1704,11363577188362450542621),(1709,140203705983159),(1710,101167352037535),(1712,96718788228421267281485853),(1713,7896075761092457324696),(1716,17047568602),(1722,101167217713285),(1724,13208364209366676987945),(1728,842269349196931212),(1730,102266795630643),(1734,125357748199465),(1736,14631149731),(1739,810740296265924657),(1742,1878057676240756777),(1743,9150611997834485768276),(1745,8412670144302153113621),(1746,10330573032681254363156),(1747,1117018063188656233),(1749,136903694672025),(1752,34155954888291758536826925),(1753,11437512780695071825939),(1755,136903627645081),(1757,316949223273126928696522022937),(1762,11437445230550092947478),(1764,100617461899412),(1766,828762947891437715),(1771,13872496541113680142391),(1777,96718788228420168709496880),(1784,117654455762988),(1786,11363487112521276825641),(1787,136354072993912),(1791,13134590742771007823908),(1799,2081002),(1800,125908309147692),(1801,1794076),(1805,128657491935318),(1807,2080981),(1809,16711491737),(1810,1116958681775538200),(1814,1531290399598616596),(1815,128657491820616),(1818,96718788444595699669458991),(1824,90672277539926908315402269),(1828,1026930674324349033),(1830,1148520721598955670),(1833,111225898279995991730429997),(1839,819748051182075956),(1844,8412697185146807484461),(1845,12544240881519320178708),(1846,11363577188362450542617),(1852,96718788444595699669245969),(1855,1387155418501259283),(1859,11363577191111229612061),(1872,968378385771700377),(1877,11363577188362316259333),(1879,139649252008041),(1883,77077839602563417458041015),(1891,1958106),(1898,756671265435885612),(1900,36573843421021809024606244),(1905,17114521790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2353632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf640228c39035d 0x1d4c394814d0d2e 0x53615d821b0e8e 0x8c0a68dd704a5) (w 0x35e2c485fb01ae 0x5362c485fb0c19 0x1ca46bc80d71251 0x4ec5ff425f810e)) (q (w 0x22e4427813f05a6 0x1cbc35f83f500e2 0x133c26389291af2 0x1a3c3a382b5029a) (w 0x16242fd80d704be 0x15da06bc0870436 0x17ec32a413b899a 0x37449b413f8b12))) (q (q (w 0x242c48b8023115a 0x1ad414b414d810e 0x1d1c4b687291316 0x242c47288cd056a) (w 0x21c10d85890bf6 0x4ec0a6813f01ae 0x60209dc3f5010e 0x8f420581130556)) (q (w 0x15a44c58545006a 0x1ca46d983d9014a 0x86c02285fb12da 0x5c0d7414d8b12) (w 0x5b429e82ab0802 0x5341ec80a50832 0xfd430687470e52 0x4fc02280d70bf6)))) (q (q (q (w 0x4ec2c480870436 0x37404488a2808b 0xfd46338903121e 0x114266813b0bf6) (w 0x1a5c0a640a5810e 0x133c05287470ea6 0x116043813b008a 0x131c1048ae31315)) (q (w 0x86c2c485fb022e 0x1822022c087008a 0x16242fd896d0e8e 0x35e3278458814b) (w 0x33fc09dc7290385 0x27a052c0a50b12 0x1c442740198032 0x14544f487ee829b))) (q (q (w 0x102469c853a8303 0x70e4288849035f 0x24a2104c9f51205 0x242c024823d8846) (w 0x11212fc23b15ea 0x2bc2136c859020a 0xdf4449835f0b5e 0x25b44948a830aa6)) (q (w 0x10c3a385ed0a7e 0x16242fd84bf0c1a 0x97c13688ad0aee 0x4ec6bc425f922e) (w 0x6457d413b8b12 0x1cbc4cc86bf0d2e 0x6610d8d79040e 0x1ca416984a30ad1))))) (q (q (q (q (w 0x35c090426d92da 0x176412180a10842 0x35e01a83850576 0xa8c052837d07a1) (w 0x22a213ec04503b2 0x16c13e827f8b6a 0x4ec12f82bb0566 0x190c3a7860884fb)) (q (w 0x349a140c5890bf6 0x1a0c2e9428d8b12 0x162413e828d0e9e 0x12fc483427d84be) (w 0x1d1c00c860d1be2 0x2d9c651896d006a 0x4dc2c485fb05ae 0x14fc0214035808a))) (q (q (w 0xa364278855097e 0x16d41fa803510a2 0xf441ea837d066e 0x16c151804503b2) (w 0x25c201ac25f0566 0x6413f429189c6 0x18a401a82908527 0x97c159805b04fa)) (q (w 0xfd41038208806b 0x8262c481af1be2 0x7641ea83370385 0x16c2c482090522) (w 0xa8c15980350832 0x18a4022821b0bf6 0x4fa01ac25f04fa 0x17ec4bf868f04da)))) (q (q (q (w 0x112136c21b0b12 0x128c4c5429793a2 0x4fc4b687290ad2 0x86c2c485fb0d1e) (w 0x57405e815e827f 0x16c2da88e0817b 0x70c0d7897f0032 0x11409b821b09e2)) (q (w 0x17ec01a812b04be 0xa4a0afc13f0b12 0x210c4c0897f0412 0xfc0af80bd03b2) (w 0x86c14b813f0486 0x4ac3148045026e 0x97c2c485fb006a 0xdf41e741c384fa))) (q (q (w 0x1a3c4b6872919fe 0x18a445281d90b12 0x826022825f04fa 0x17b42a2896d196d) (w 0x23745c580430e8e 0xfc05e84bb09e2 0x76410482431872 0x2e40e188bd114a)) (q (w 0x18a402281370436 0xd4095825f04fa 0x56205cc5890bf6 0x341c42881c386fa) (w 0x1d1c6f8896d12fe 0x17ec021860d0a7e 0x2294022821b0b12 0xa4e12f827d0c52)))))) (q (q (q (q (q (w 0xa4a14bc08d143d 0xa5c09a815d0976 0x246c1048243007e 0x86c2c482ff114a) (w 0x97c13e8629008a 0x1c2104c0b9006a 0x139c0af80cb15ba 0xa5c09a815d02aa)) (q (w 0xfc05c804505fe 0x86c104813f0486 0x23a2149c0350b12 0x13c40af80711a76) (w 0x86c2c485fb09ce 0x68c1e7415f808a 0xa4c0af815d026a 0xfc05c804505fe))) (q (q (w 0x86c104813f0486 0x1b8a0afc0350b12 0x22720d1c1350346 0x139c27888a31a76) (w 0x57c45881a302ba 0x82409f8243007e 0x86c2c485fb05fe 0x97c01a8629008a)) (q (w 0x17320afc0b904fa 0x6bc44e84f113e2 0xfc05c85fb05fe 0x764452813f0486) (w 0x9f4314804502be 0xd42c4821b04be 0x1140af81d904ba 0x2e613e825f0c52)))) (q (q (q (w 0x193409080a10ba9 0x1a0c18581190c62 0x17b43a3874f12da 0x12fc0d780430c1a) (w 0x16c62883f51146 0x11409b88990522 0x97c2fd812b0c52 0x4fc61c824304fa)) (q (w 0x10e10d8589006a 0x16c271826d1099 0xcdc12f85b50b5e 0x48602280b90086) (w 0xa3400c8181120d 0x4dc10d81af0242 0x16242fd80350256 0x11405c8043066e))) (q (q (w 0x34346f8401987ea 0x138c70d404392fe 0x35e448985af0243 0x2144021868f0e52) (w 0x2e400c88a5066e 0x97c13e8629006a 0x66022821b0b12 0x148449685af1ad1)) (q (w 0x1ca467b8d790a4a 0x6426e868f12da 0x298c30f4035808a 0x24b47718525073e) (w 0x16c00c827f0b6a 0x86c2c4803512fe 0x35e46ce872a806b 0x35c2b44035806a))))) (q (q (q (q (w 0x1d3c1c387290d06 0x22405282810e8e 0x16242fd80350c52 0xd602281370436) (w 0x3b44854043926e 0x101c26880dd11ca 0x25b432f87470ad2 0x2a0a05cc5890d76)) (q (w 0x17ec29280b91866 0xd416b80190436 0xfb401a88ad0086 0x3b8c42e4035806a) (w 0x6407f80a506fa 0xe5c0d34043806a 0x6442e8ee306fa 0x2e601a80431086))) (q (q (w 0x53426480dd1091 0x1834203885d09a2 0x25b432f87470ad2 0x10c42180b90d76) (w 0x6410d85890bf6 0xd60228105006a 0xd45568aa70149 0x140428a81768087)) (q (w 0xdf42da835f0b5e 0xd44588aa5014a 0x4ea021c043112e 0x22c4021892d154a) (w 0x6600c8085006a 0xd643080471001 0x2052021c27b00b5 0x98c02d404582d2)))) (q (q (q (w 0x21641f688ac810b 0x2e62878bc4814b 0x242c01189490f99 0x24d41f6885907ea) (w 0x3fe45680d78202 0x30bc095c94b0569 0xe746a4811c8277 0x21dc07f89370652)) (q (w 0x4ee028813a823b 0x3fa09fc0db15b9 0x32a422a415f8292 0x26540d881ab0712) (w 0xb7c1b680bb141a 0x245a05dc46901b6 0x161c47280bb01ba 0x13340a788590276))) (q (q (w 0x1fcc11d815f0f9a 0x242c07f88930a2a 0x24dc08e8101126a 0x4ee56d80fe81bb) (w 0x3fc3e68149126d 0xa1c57f8356829f 0x57e16f8389060e 0x245c24d80990a0d)) (q (w 0x18ac2168bb90eba 0x57c1da87a1126e 0x53c266838b0602 0x1b0438387030e92) (w 0x1aa435881d112da 0x21641b680e705da 0x17ec16f80dd0276 0x40449a890b023a))))))) (q (q (q (q (q (q (w 0x3fc44985150fe6 0x35c49b86ff07ea 0x33e0678b2681af 0xa94319814b08b1) (w 0x2ebc1008dc50562 0x12c11086b502da 0x64c1c640dd8436 0xb7c2b3840b0ece)) (q (w 0x1b2436f80230bda 0xac418640ff851e 0x3fc185811308ae 0x36cc1008631051e) (w 0x102a080c1f50436 0x341c1828567022e 0x7d431886df0202 0x40610d8db30402))) (q (q (w 0x37141858c9701fd 0x215c6388041007a 0x133406e81010482 0x191c39487070032) (w 0x25b46d987530d2e 0x86c2c482b50e8e 0x30ec456403d8bf6 0xdc3a940418046)) (q (w 0x23941fb8bb71716 0x30400a80171526 0x32c07985f50fe6 0x17ec06b8817119a) (w 0x2fb200ac4150aaa 0x4dc17e80150a2a 0x242c0208877099a 0x5e4ee8558802b)))) (q (q (q (w 0x13344a9894f090d 0x21dc2fd82b50e92 0x242c00a8b910082 0x24da01bc0d7102e) (w 0x2764590810f12be 0xfac2408bc511ca 0x15642ab8bfb122e 0xdc2f785eb08d2)) (q (w 0x191c3a3870712da 0x13343a489dd0ea6 0x545c882b51252 0x242c02088770bf6) (w 0x311a00ac0d7102e 0xe2c3f9845901b6 0x24dc57080b91532 0x5c6d981f90c66))) (q (q (w 0x10443b821b007a 0x23343d0853f01be 0x25b43a48023099a 0xad43a986470e8e) (w 0x35c40b85f70b12 0x1e8401e8234802f 0x24a406b8817119a 0xdc61d8876806f)) (q (w 0x8c4568015002e 0x2b1c69f40159216 0x138c2d28bc50b76 0x24dc06b8817089e) (w 0x21da00bc23d1216 0x18343c280e5048e 0x12fc56e848f171e 0x80c48b851b0bf2))))) (q (q (q (q (w 0x2e442dd861f0a82 0x16bc2d28c23178a 0x145422784e30fe6 0x41445688cd0f42) (w 0x242c49b80d7102e 0x5600b80150f9a 0x277424385eb17f5 0xb3402d401792a6)) (q (w 0xf6165805a806f 0x16a020c2c900b5 0x1ec02d40b984ca 0x30613785b680f7) (w 0x16a06fc5b300b5 0xb1402d40f38586 0x40633b805a81ff 0x16a082cb7f00b5))) (q (q (w 0x1e2c02d411394e6 0x4ee1378c42823b 0x16a0a5ca9100b5 0x9bc168414f98de) (w 0x5a65ca805a82bf 0x16a0b6cd9100b5 0x137c02d41779456 0x68e6fb805a8327)) (q (w 0x15aa0d3cd8100b5 0x1dc02d41ab84de 0x6be137866680ef 0x16a0fac3cb00b5) (w 0xf6c02d41f98f26 0x826137844a8403 0x16a110cb0300b5 0x72402d423d881e)))) (q (q (q (w 0x5c60b8805a8393 0x4f2120c6dd00b5 0x2acc02d413d84de 0x62e137818a8487) (w 0x16a123c26f0cc1 0x145c33e405b8522 0x97e19f8bb304bb 0x3ac30a84f30cf9)) (q (w 0x97e12f82f681d7 0x97c19c82410295 0x78e0f188a88297 0x82c02d802300e1) (w 0x52c309833f07ea 0x1f8c53087ac8297 0x78e0f189068483 0x9a212fc4e31141))) (q (q (w 0x14d421942638bf6 0x13c4031838107ce 0x25344a9889d090a 0x183406589c50e92) (w 0x12fc2348add13d2 0x205a132c4a10206 0x11a4092426981ae 0x13cc1054125898a)) (q (w 0x302c122420b8c22 0x2da136c1ff055e 0x11c43740298052 0x50608d814084df) (w 0x24b447481251235 0x138c0ca427b90f6 0x206c69788e884fb 0x388c3d6427f90f6)))))) (q (q (q (q (q (w 0x180c3ee87f704ee 0x32643f742819a6a 0x1dcc3f385af01be 0x1f4c3f982e50692) (w 0xa363ec87f70502 0x11c40db8b4f0ce9 0x33ac120809309aa 0x1f4c3f98c990fde)) (q (w 0x1fa40a587d90502 0x65c19c87dd0046 0x1fc20dbc7ad051a 0x6dc14081b30922) (w 0x1c0c63e87ea836f 0x2bec3f186b115d2 0xce40cb80e1171a 0x1f643d680230fba))) (q (q (w 0xa043e981b70fde 0x11743ee41b794b6 0x3dc3d681b7065a 0xb6417841b78c26) (w 0x12c06780dc8483 0xb643f0845281bb 0xde419087db0fae 0x1fbc2bd85f7156e)) (q (w 0x8ec3fb81b70fea 0xe6407f83cc8503 0x3fe19581b91586 0x19e44ee874912a1) (w 0x1fbc14087ad01fe 0x672140c1b70fea 0x1fbc14087d91932 0x16e404887f68503)))) (q (q (q (w 0xdec08886c68123 0x3847368211028e 0x22040cd81a90fae 0xed43ef8765072e) (w 0x1d4c3238999099a 0x1f6402287ad12a2 0x6dc3fa87db02a2 0x324c10e87f70082)) (q (w 0x1d1c39485f70122 0x1f640db87f512a2 0x2463e987db02a2 0x66e0db8ba30fe9) (w 0x24456d820d0fad 0x25443a489dd0336 0x1fd414087d300f2 0x2463f987ef036e))) (q (q (w 0x24604885af14d1 0x147508027150d 0x121a013c325008e 0x2ce40c8854503be) (w 0x226c36c84b5033e 0x17dc3ef87650fc6 0x1d244a987470e0e 0x1fd425f87f712a2)) (q (w 0x1f640238469036e 0x2443ee80230f5a 0xce01980968337 0x278c12185750582) (w 0x18c05987f30fde 0x12fc081819b09e2 0x17dc19780470942 0x1c1c3ec80230f5a))))) (q (q (q (q (w 0x25443a489530e8e 0x6dc3fa80910fba 0x1d1c38380328167 0x652019c74912a6) (w 0xeb464786230a46 0x1d0c03f842a8337 0x12fc234819b012e 0x13c422687eb0206)) (q (w 0x8c3d681b70fea 0x2443ee87f70dca 0x15140ef82ec80ff 0x67c59c81910bda) (w 0x1fac234889b096a 0x1f8c04984c9014e 0x2cc3e9858900fe 0x1eb42fb87df0eca))) (q (q (w 0x1c1c3fb87d90046 0x254c3a989990e8e 0x2443ee89510e92 0x121a059c1b70fea) (w 0x1fac2348dc90196 0x1f8c04984c9014e 0x25443a4895300fe 0x1fd43ec80b30fae)) (q (w 0x1fdc01187ad036e 0x65203fc0910fba 0x1f82053c4e3017e 0x1f5c508808b046a) (w 0x16ec3f584bf014e 0x154c00c87db0b72 0x1d1c4b687d30b12 0x6dc3fa807f12a2)))) (q (q (q (w 0x22e04887dd0fee 0x2ce27185af0329 0x2cc3f789870339 0x25443a9899905ae) (w 0x1fe0db87f500fe 0x22c03f89490fad 0x2443ee80230f5a 0xdf431087f680ff)) (q (w 0x6dc3fa80190b72 0x2d9c05387d68117 0x25b42a987db0116 0x1f743e989510e8e) (w 0x22e0db87f50122 0x1fda059ca4110f9 0x1eb403f80b306f2 0x1f6404887dd0046))) (q (q (w 0x6841af408b8116 0x25c042835c817f 0x7743fb8a2f017e 0x8c3d6808b1292) (w 0x21604887dd00fe 0x2143fb8a2f0c45 0x38b42dd87ea810b 0x298c3f78ba305ce)) (q (w 0x1fdc042808f046a 0x25443a4895313ba 0x1fd44a487d703ba 0x1f7401187ad036e) (w 0x216045807f0122 0x22c042894910f9 0x1f7401187ad00fe 0x62463d407f8122)))))))) (q (q (q (q (q (q (q (w 0x18a415d85db0786 0x1d4c4ad87650fe6 0x1fd44a8874f0d06 0x1eb44a487d3036e) (w 0x1f4c0fb8a990046 0x25b418383091292 0xdfc16f89510e8e 0x21f405987d90bf6)) (q (w 0xed43ed81b70fea 0xec2042c0230f5a 0x1f4c29885c7045e 0x1fac1be84bf00ce) (w 0x149c2d288c9082e 0x1fd427e81950a4a 0x1fc3fb83b5036e 0x187c2b88a6880cf))) (q (q (w 0x2143fb87f300ce 0xcdc3eb406780fe 0x1f8c57587ad0066 0x80c25f826312a2) (w 0x1fac5b082df0f4e 0xdf41d0858d0fa6 0x1fbc03c85bb0fb2 0x169430280df1192)) (q (w 0x138c36581950b5e 0x1fc21681b70fea 0x1eb419b8032810b 0x12fc13189510fc6) (w 0x2d8416f87d70f4e 0xe842c687d30fd6 0x16ec3ec836b06fa 0x37c46487ef00f2)))) (q (q (q (w 0x6542d785a50c0a 0x6dc3fa84e30d96 0x1fcc042807f085a 0x196084806480f3) (w 0x19c3ee80790fed 0xf412440678fb6 0x1fc41f3848c807b 0x25443a4895300fe)) (q (w 0x13a03cc1b70fea 0x4440678147013a 0xdec362864f0062 0x1fbc1068cb10136) (w 0xd4c3ef876500f2 0x11fc21f85fb0c8e 0x1eb407082ef099a 0x1fd44a887531332))) (q (q (w 0xe0c3eb82d7036e 0x1f7402280670fba 0x9f2018c7d300ce 0x25243eb816101be) (w 0x1fd44a887531332 0x8c3d687d3036e 0x16e40e0404f8062 0x11642eb80990a46)) (q (w 0x1f9c71a8387078a 0x16bc31480f5056e 0x1fdc0fd86330fe6 0xdc41758e7f1d56) (w 0xb5c02787ef046a 0x8c3d689490fae 0x1f7c3b287d30062 0x1d4c4cc895b00ce))))) (q (q (q (q (w 0x1fd44a8874f0d06 0xe5c0d74031836e 0x13e16b8df50fba 0x17d42d784ff0fcd) (w 0x1e63f7807f082a 0x652042c0a700cd 0x148416982150542 0x10442b984b1021e)) (q (w 0x1fd44a8874712da 0x22e26e818f036e 0x1fc0458b8f0fc5 0x1eb410385fb00ce) (w 0xc403c8afb01c2 0x1fd44a887531332 0x22e04287d7036e 0x1e3c0f582890191))) (q (q (w 0xb5c4b68543042e 0x146c096408f840e 0x2e3c3f1858b09e2 0x1fac3fb804f011e) (w 0x1fc3ef87650116 0x1d1c383806706a6 0xb5c65885fb0d2e 0x27742ca82071836)) (q (w 0x2bec07087ad0e92 0x1d4c4cc803100f2 0x1f5c0db87f512a2 0x1fda018c7f3010a) (w 0xc43ec80670d66 0x18a40d28de28063 0xc60188a5a809f 0x1fea033c11307a1)))) (q (q (q (w 0x1e61da8341136a 0x1fe00082070695 0x43ff83351081 0x21c0e18306810b) (w 0x1e1434784cd12da 0x243c15082150b9e 0xdbc02788b107ea 0xc4734889705be)) (q (w 0x17ec15982030b22 0x24b40ab881b1932 0x145449b80df0b5e 0x30f43468224809f) (w 0x27742e78c7118ea 0x80c3a987490d2e 0x2ac02a88b68117 0x22c3078609099a))) (q (q (w 0x195c391873b0ba6 0xacc101859510f6 0x11c4499814480ab 0x22c30485f91236) (w 0x1c8c487873b0ba6 0x165415980550cae 0x2b7c45840558406 0x104c13f89b68117)) (q (w 0x974045408f9236 0x1f42045c939026e 0x22e49c808b037e 0x8f402a862904c1) (w 0x22c23f89370c52 0x35a202ac1571036 0x21ec04584e3009e 0x8c3e88a41009f)))))) (q (q (q (q (q (w 0x1564968055121e 0xc2045c5150061 0x30ec458409183a6 0x383a027c04f00aa) (w 0x5ec027405581be 0xacc0ff8e40809f 0x225c5b18d688137 0x19641be856d0552)) (q (w 0x1ea4285895b152e 0x18243a9899911aa 0x13c42e80510b36 0x30c412a8270813b) (w 0x2a2c15981ff112e 0x1d4c3528999046a 0x2174028859b0c12 0x25fc08240a7809e))) (q (q (w 0x15b4154828b112e 0x2a5c32c809d06fa 0x1a5c4ad80a71162 0x266446a87a90a16) (w 0x1442cd86090ea6 0x345a04ec04f10ba 0x21ec04e892d040e 0x1d244ee87531332)) (q (w 0x2174028859b0c12 0x166c61f409d809e 0x29e027885d01b2 0x1f4405382351259) (w 0xddc458889703ea 0x277404e837306da 0x18243a987491332 0x13c42e80510b36)))) (q (q (q (w 0x1f4204ec93710f6 0x8f401d80d912f6 0x14c2055c04f10ba 0x156410a85b90a7a) (w 0x16444bf813d046e 0x21744968207126e 0x2584341823d009e 0x2ae05586af0c86)) (q (w 0x2e9448d863511d1 0x2b42059c9371b6e 0x81c05987d1171a 0x36aa059c04f10ba) (w 0x2cc458867d158a 0x243c073890f1272 0x13c42e892d0156 0x23a2055c17b1272))) (q (q (w 0x13c42e84ef087a 0x27405540b3926e 0x97204ec08b10f6 0x24e4055c0eb0666) (w 0xad414240bf954a 0x14405989390b36 0xec0e88749126e 0x2ce027885d01b2)) (q (w 0x12fc47486631235 0xea064c4bb0992 0x14407380c91306 0x166c142804f10ba) (w 0x1f4419585a91272 0x24dc05f88b10166 0x14dc0dc403b8116 0x22c2059c32d0c2a))))) (q (q (q (q (w 0x2ae01d80b30156 0x1d244cc89dd014d 0x8d4306892d0ea6 0xc43e889370b36) (w 0xec028817103ea 0x2ac49c8aa51162 0x114a053c04f10ba 0x24b448782070b2a)) (q (w 0x3fc11a83f50fa2 0xb64027885d00a2 0x24e455288b10076 0x2fe027885d0156) (w 0x29c3e884c704b1 0x22c405f889703ea 0xec0558939154a 0x3aa01dc87b013a))) (q (q (w 0x21ec55280210662 0x22c204ec03b1036 0x206c43d809d02ca 0x83411e409d8076) (w 0x243c496804f10ba 0x21ec0b288b10046 0x22c2053c03b1036 0x21ec19880eb0166)) (q (w 0x2da2055c03b1036 0x59445883730c5a 0x27742c6881b10f6 0xec134866b0e92) (w 0x345c04e804f10ba 0x1634335874913ba 0x9a4027885d013a 0x54444b40b38076)))) (q (q (q (w 0x2ac07586f91162 0x21ec027885d0662 0x3072055c03b1036 0x32648780bf81ce) (w 0x13c42e820d0165 0x2172067c0ab1272 0xca075c04f017e 0x23a427880630582)) (q (w 0x1d244a980eb1cd6 0x11c2ba84bf0c16 0x14401187d1065e 0x24e4027885d013a) (w 0x206c0a888b10156 0x33c43d81010076 0x24e405380b28067 0xa12053c92d0156))) (q (q (w 0xfd406440338066 0x22c40198897161e 0x21ec05387d10006 0x2174496803b1036) (w 0x16341344033809e 0x19ac6898020814f 0xcc0e8874904d2 0x206c43d804f10ba)) (q (w 0xce496809d0076 0x1d244a980bf090d 0x13c42e809d0a0a 0x16a449c84bf08d2) (w 0xec40d8047065e 0x92a055c28510f6 0x9a2001c32f0006 0x206c01980030156))))))) (q (q (q (q (q (q (w 0xe3a001c87b0076 0x25ac6dd8da50506 0xa12055c0d9185e 0x30bc44b40b38046) (w 0x217455181510062 0x206c00187d1009e 0x22c205fc87b0076 0x1d4c4cc80bf0166)) (q (w 0x344c49c85810c12 0x21ec027885d00a2 0x1f44134809d1036 0x84a04ec03b0006) (w 0x280c20a88ab14a6 0x22c419480648167 0x274059890f0046 0x21ec01980030fa2))) (q (q (w 0x22a001c03b1036 0x247c018403386ee 0x225c37c80410396 0xc027885d008a) (w 0x43c53381d48077 0x23a425f852b1236 0x25b43a4824f0c1a 0xd0401d86a903a2)) (q (w 0x217402888b103b2 0x24b42c68003009e 0xee1fa890f02f6 0x375c3a981151839) (w 0x23543d4803b154a 0x24b4001804f10ba 0xee11d826902f6 0x2672020c97f126d)))) (q (q (q (w 0xfc2a684330b72 0x25fc1f38b17042a 0x105c49b80e90566 0x99c6b4809f0822) (w 0xc3d48c1d09c6 0x1aa44b681ff026e 0x258432186b10e06 0x13c42ca86af0d06)) (q (w 0x7443a480ed11d2 0x13c42e803b1036 0x12fc48d83f5121e 0xc16b82eb16b6) (w 0x217401d881b03fe 0xfe1fa890f009e 0x246c4b7821b0081 0x1abc3218aeb097e))) (q (q (w 0x7443a480ed11d2 0x7fc00182d705d6 0x13c42e803b1036 0x3aba020c3f5121e) (w 0xfc496403b8076 0x307201dc03b0082 0x13c42e803b06ee 0x83402a403b80aa)) (q (w 0x1634028828508a6 0xb5c01d87d1126e 0x934027885d0006 0xec69a89388077) (w 0x9ec04780231162 0x13cc276890f0fa2 0x1ea430883f31c3e 0xc17f804f10ba))))) (q (q (q (q (w 0x812001c03b1272 0x734018403b81be 0x266424f808a807f 0x2d62020c0c70e4e) (w 0x39c2414045817a 0x1560288966809f 0x1962188b9d0871 0xce440081d70005)) (q (w 0x144622408f8c06 0x10e1008042813b 0x27e157813b1159 0x228a059c19710b5) (w 0x2132006c90d001a 0x8c40640bd93d2 0x2f447e40bf9002 0x138c0ca83b90242))) (q (q (w 0x131c0198ed8817b 0x132471740c9841a 0x95c0b140cf8f12 0x2baa074c357148e) (w 0x21bc6c28a15097e 0xea2075c83f10da 0x219c3fe8d850992 0x27d2076c83f10da)) (q (w 0x27740a140ff8406 0x4ac53c410192a6 0x36c06c884e820b 0x21b4019895c8213) (w 0x13343384111909e 0x4ae2b885ba8227 0x292096c5250005 0x5ac30940a5802a)))) (q (q (q (w 0x4f60e480308277 0x28bc04b817506bd 0x51627181a28287 0x30d20a8c4e31cd1) (w 0x76450e83d5026a 0x21540ac833714b2 0x2b744f487c90196 0x16ec0668913027e)) (q (w 0xec06085a50006 0xfd44838b9105fe 0x55e1ba808a819b 0x122442a851502a1) (w 0x55c49486291722 0x223c1bf812e82a3 0x4be2fd892902a2 0x22a428a80cd0061))) (q (q (w 0xa5409540cd825e 0x244c4b6892d1dc6 0x32146a881810d52 0xfd42718031120e) (w 0x4ae42a8b910a2a 0xbca0a4c1490005 0x54617283730212 0x2aa0abc3b50019)) (q (w 0xc41b981f11cf2 0x3b8c48181130a2a 0xc0a686290f1a 0xdf42e885388157) (w 0x256c4cc86470156 0x18a40a6866b0ea6 0x22e43c683b5014a 0x13bc46d40ab920e)))))) (q (q (q (q (q (w 0x5443578643197a 0x75c10381930062 0x9dc0a581971216 0xc09b80ab121a) (w 0x3dc48640ab920e 0x56605587c302a3 0x10c0c381730239 0x1ec0d38a1b14da)) (q (w 0x7e407d81c90e6a 0x35408a88890062 0x18a400188b90f1a 0x2946eb87530b1a) (w 0x25244274043876a 0xf467640438086 0x10c436832f045e 0x1cd2021c00300c6))) (q (q (w 0x23402e816900ee 0xcbc1178ced1b9a 0x45409e888880bb 0xc45c878d01aa) (w 0x1de6eb87530c52 0x50c01881851111 0x256c03b884f19f2 0x2943148dd70ea6)) (q (w 0xed412882a301e6 0xc02e886d007a 0xf602188db0b26 0xc41d5816f06bd) (w 0x213c06a81151112 0x18a46eb87531aea 0xed41248201014a 0x236c2c988b90f1a)))) (q (q (q (w 0xc02e886d0086 0x35417b884e811b 0x1cd40fc80a51112 0xed401e808d01e7) (w 0x236c2c988b90f1a 0xc02e886d0086 0xc408781bc807b 0x1d4c4b6811505a6)) (q (w 0x2943148dd70e8e 0x1e341da8d75109e 0xc02e886d1172 0x23601e822d042a) (w 0x164c03b89d1109d 0x174436804311b6 0x1cd408ec0a50006 0xed401e8229011a))) (q (q (w 0x3cc1da811c807b 0x1e341da803d00ae 0x10c46d85931172 0xf6001805d10da) (w 0x1ec02b83ff0059 0x7e4018873501f6 0x3543a98889022a 0x22e43c686291bae)) (q (w 0x21b402188db0b26 0xcec427800300ba 0x1f0c4838159007a 0x5641da80a50156) (w 0x23403b80a4811b 0x21b401e833b109e 0x10c46d859300ba 0x1f0c4838003076a))))) (q (q (q (q (w 0x3201ec1590156 0xed4301800306c2 0x1dc058884e8087 0xed4052804310da) (w 0x80401240438af6 0x69c50d802d0472 0x1cd407d805700f6 0x454444803102ee)) (q (w 0x1e3417b884f041e 0x18a4021857b1172 0x966eb875305fe 0x15c03d8d030059) (w 0xc40bb873501f6 0x213c10781151112 0x1d244ee80250676 0x22e43c68dd70ea6))) (q (q (w 0x18a4021853f0af6 0x90c0a78052804b 0xb6197873500ae 0x89c5828d5d0401) (w 0x7844444053865e 0x256c1b98e7903ce 0x22e43c686090ea6 0x18a42bd85f70006)) (q (w 0x14c016814d0062 0x10c001802510da 0x2ac3e18159007a 0x5641da80a5120e) (w 0xe3c1458d0c804b 0x6d40d686970ba2 0x22453d86d70ea6 0x213c028820706e6)))) (q (q (q (w 0x22e43c6835300e2 0x241c00682bb0c52 0x56405286031b3e 0x19ec012880d076a) (w 0xdc431b8608801b 0x962c6862900a2 0x2940068907029a 0xf60a8802d876a)) (q (w 0x1f0c27b843d0a71 0x53427788db007a 0xb4486890b0006 0x1a5411a400d801a) (w 0x242c711880d09ea 0x534006897710da 0xbfc1358bc0805b 0xf63e1860300e6))) (q (q (w 0x15bc061829d1c99 0x3b8c2b08eb706c6 0x188a021c3a71ab6 0x9b470840538d3a) (w 0xf44368043112a 0x13bc46d804b04ee 0x13dc4858585001a 0x1f0c00183b5029a)) (q (w 0x14a01ec603005a 0x9dc0d9830f0332 0x7cc20a84b90c26 0x180c001800d007a) (w 0x55c016c02d0f86 0x105427f85f4807b 0x16bc0064043801a 0x12c02187888097))))))))) (q (q (q (q (q (q (q (q (w 0x188c75b869c8087 0x12e1d38d5b1dc6 0x14e4029c0d10721 0x1b5c53d801f03f6) (w 0x18a42c0818d0f56 0x29443683710412 0x1e341da804b046a 0x10c2fb800d1172)) (q (w 0x24340a68003007a 0xe14029400d805a 0x22a00fc01f03f6 0x26c440c402d86e6) (w 0x28e201ec8791256 0xfd4006404381be 0x18a4494404b8046 0x15e291800280a7))) (q (q (w 0x17642682cf0241 0x1ce1fa80df0179 0x4d203bc01510b1 0x315c6eb407b97de) (w 0x2292046c629056e 0x228a055c8430192 0x52c0a240b1801a 0x30e06b8da6817b)) (q (w 0x111a047c33d011d 0xb453d40c989e2 0x35625e841e81a3 0x122079c5f90929) (w 0x47c3fe404981ae 0x4564b9823281f7 0x9a053c595014d 0x17e44e040278942)))) (q (q (q (w 0x26e1bb809a823b 0x8c208fc6010281 0x130400d413d85b2 0x50631485108037) (w 0x1620a1c4c704c5 0xbfc09140598046 0x51626481ec8247 0x3a205dc4c10175)) (q (w 0x132c06e40e986de 0x53e30e800281bb 0xa0a8c39d0005 0xebc0014157872e) (w 0x58e1d6800282b3 0xa0b4c39f0005 0x170c001416b8742 0x5c62b8800282df))) (q (q (w 0xa0b9c5270005 0x188400141758c4a 0x5ee311800282ef 0xc2001c61f0005) (w 0x5e4085403181f2 0x1e28e800f000e 0x2c1c06a81390851 0xfac2c184cb0812)) (q (w 0x3e56a87250dd2 0x2182047c08f0105 0x22643be80dd12ea 0x1c744b68583038a) (w 0x2b5439386970c8e 0x2274456814b1152 0x22a400788a5011e 0x71444e8887115a))))) (q (q (q (q (w 0x12c40628caa811f 0x136c25b817b1366 0x31fc43040d5825a 0x221c06a88a50246) (w 0x1c43040dd838a 0x35406e88a50246 0x714443847f0c96 0x8ec0478093113a)) (q (w 0x1c4b98800800f 0x1d432d400789de 0x25cc40081ab013e 0x7140a588ad1152) (w 0x1c23f811480eb 0x1d609d800780ea 0x2182047c51b02f5 0x49431c40939a26))) (q (q (w 0x1ee4277889d0efa 0x24c3098603137e 0x1c42180751152 0x20045c6865a8127) (w 0x35600388430126 0x16a06ec153096d 0xb5c277889d0082 0x210c456897710c2)) (q (w 0x1ee40498801000e 0x4b4209400781aa 0x105c0b880030a9a 0x1c03a88a88083) (w 0x1c28b80b0800f 0x81c52181ce800f 0x24e1fa80b080eb 0x5ea06ac0170e91)))) (q (q (q (w 0x5a404b40f982a2 0xb7c0a1410b82d6 0x48e0968002822b 0x22a209cc16302ed) (w 0x345a097c873025e 0x272a09dc6410e42 0x50e2c984c90202 0x5ea0a9c12d0015)) (q (w 0x5cc4ef4179825a 0x61e0a881768303 0x63606f8e131909 0x17d42a8850d1909) (w 0x1a617e8069092e 0x223c11080b91009 0x18243a9895b030a 0x204c76a85fb0576))) (q (q (w 0xbdc192833b10e6 0x78c07e80ef0e2e 0x24a40c682fd00d2 0x52c4958053076a) (w 0x2e626e815280d3 0x4ba077c163062d 0x1a44a488131482 0x1a61da83f503c6)) (q (w 0x1a603481bf1255 0x1a41da83f503c5 0x1a456f88a880d3 0x4be0ed8ce481fb) (w 0x52e0348adb1151 0x1a60348c3b1151 0x21cc07e80cd1255 0x52c409406980d2)))))) (q (q (q (q (q (w 0x244a034c03b00d2 0x6c63e40cd8246 0x2154019803a8037 0xd14495403380d2) (w 0x4ae034812a81fb 0x7641958151079d 0x3f4019812b10e6 0x13bc47040fd9026)) (q (w 0x204c3e4890705e2 0x1a442a82d71252 0x21545a4803307ea 0x24a415980fd00d2) (w 0x4ae409803b1256 0x241c4708241111d 0x20c27284ed1ac6 0x4ac439832d195a))) (q (q (w 0x1a442a8b490066 0x24a415980fd0f92 0x20e409803b1256 0x2e4412980510209) (w 0x3f43e488130106 0x2154019803b1692 0x34d4495408380d2 0x38400d40fd8106)) (q (w 0x38b42d280cc8037 0x4b420d40cd990a 0x1c0c06640e189b2 0x241c6d18e6d0d62) (w 0x59443987c907ea 0x215407e80830292 0xcc01d824700d2 0x12c105892a8067)))) (q (q (q (w 0x342041c0331152 0x1b5c05187ab003e 0x2d2a00fc02d00a2 0x340b88b190246) (w 0x215401683f5040a 0x22a4034808300a6 0x1e6400f85810066 0x24a415b8855118a)) (q (w 0x1a404180530076 0x3604580331152 0x3d41be8be302ed 0x1d4c3a7895b0d06) (w 0x24a415b80510c12 0x215404180530076 0x7e01988a900d2 0x39242c08aef1025))) (q (q (w 0x34439801f1722 0x12c3e489290106 0x48a006c0331152 0x1c457401f8b72) (w 0xce2778934800f 0x50201dc0f71031 0x2c091845f0b72 0x564235404b825a)) (q (w 0x15d4430889d0016 0x5c40b7801913ea 0x1374091817b0b72 0x2c44f488a5025a) (w 0x1c2ca83f504be 0x26646914053840e 0x1562ca80550ea6 0x152029c0531085))))) (q (q (q (q (w 0x21c06c8093099a 0x14e003884300a6 0x51c243810f146d 0x1d4c3a4864712a6) (w 0x20405082e080ab 0x1a63268733009a 0x13e431880d31841 0x157461e801d00d2)) (q (w 0x2774341824518ea 0x1d243a7869712a6 0x18345c78d3f0ea6 0x80c2ca85f9097e) (w 0xc940ac805e803b 0x3fc589889d10c2 0x97c14f81710aea 0x2294096812302f6))) (q (q (w 0x22643be8137003a 0x16c04f8203000e 0x165409f405f915a 0x48c0b8825e8103) (w 0x133469f8081114a 0x16c003805f010e 0x3404580530126 0x13bc020812080a7)) (q (w 0x21bc11f8059042a 0x245c3c889770576 0x166103802d1232 0x1ca02fc4e318d5) (w 0x164735805f09de 0x190c358870301ce 0x2cc10381070d5e 0x14c045800d03de)))) (q (q (q (w 0x2f4c5f584588103 0xb5c08f821900ea 0xb401188670107 0x39ac35186a912da) (w 0x8fc358870301ce 0x190c1578519005e 0x24e10381070d5e 0x24c277808310f1)) (q (w 0x1aa44b6802d0046 0x1c0c0738e6b0d46 0x1464017823f0d62 0x41c3578643055e) (w 0x1944026402f840e 0xa1c11283f10d16 0x1dbc5e98c3d039e 0xbfc4bb89351936))) (q (q (w 0xabc28c823f005e 0x1a8c01680230102 0x190c4b080591cd6 0x1c0c07381ef0d5e) (w 0x3410381070d62 0xbe029808b0166 0x292026c207020d 0x1340e887490112)) (q (w 0x1ca040c0b100b3 0x1dc6cb801d0c06 0x204422877110a2 0x22c017859513da) (w 0x14c0588023001a 0xfac245855a805f 0x81c358870301ce 0x20602686af12c2))))))) (q (q (q (q (q (q (w 0x326c27180411c5d 0x8544b0808100be 0x1abc32182bb1a1a 0x113a020c0b3009a) (w 0x23942be812302e2 0x1abc4b082070082 0xf2020c0b3009a 0x25c093879f0c22)) (q (w 0x48c0bd837d053e 0x324006820709ba 0x7c2b1403d825a 0x2e1c3cf84070a7e) (w 0x7e26e812d0252 0x7c01982bb0079 0x7bc35487290082 0x340598051009a))) (q (q (w 0x16200fc0530116 0x1412019c0b100a2 0x15d40b8804b0e96 0x18a4271829f109a) (w 0xcc03b812302f6 0xbc09684dd003e 0x3405880530116 0x11a425e8484803f)) (q (w 0x117c005402f87d6 0x16e414f85d50aea 0x4b426e812302f6 0x1c0c39d802f1232) (w 0xbe06387250e42 0x9d42b6806f1201 0x256c35283bb17a6 0x13ea019c375055e)))) (q (q (q (w 0xfbc255863102ce 0x37fc2ae80690bca 0x1c9c3a082671836 0x314410c80330e0a) (w 0x80c01185cf048a 0x1712019cc99055e 0x37fc1dd85ed035a 0x27743698bd304ce)) (q (w 0x1a4c4b6869f12a6 0xdf4019868f0d22 0x80c00181770a36 0xce2348375055e) (w 0xcc01ec17101e1 0xbc3d288d11932 0xce00682af126a 0x1d0c04b84630051))) (q (q (w 0xa627881390aea 0x40c390802b00c9 0xa42dc803d0cf2 0x6fc49a82af000a) (w 0x1627880bd001a 0x2464002803310f1 0xabc49a802f11ce 0x160df800d017a)) (q (w 0x21e40788c9902e1 0x239c00280270246 0x24d40af81ef005e 0x14c04580bd055e) (w 0x7c0df800d0162 0x37c271805c800b 0x9e006859505ca 0x3584014c37d02ed))))) (q (q (q (q (w 0x88c32b85b90da6 0x18a40068595004e 0xc2718ec6804f 0x54013802b825a) (w 0x2c4029808b000a 0x2c40118087003e 0x1c32002c3f500a6 0x5600284e301be)) (q (w 0x7e05f803b0f5d 0x9cc37d81e504e9 0xfbc0da84610d4a 0x1d4c06980e502fa) (w 0xb5410f814313aa 0x17e425f811d15ba 0x3042d28123101e 0x2c400f80a70c52))) (q (q (w 0x22c1ba87691006 0x1413488010a82 0x161fa8015001a 0x1c2fc85fb0069) (w 0x7e11580ee802b 0x9e12781010e91 0x25844528c1701c1 0x1aa435784bf12da)) (q (w 0x83402786f30072 0x2c72017c00706ee 0x43c295815b0a66 0x146c67e84a7080e) (w 0xce234806309e2 0x97c13281710005 0x35c2c6823b002a 0x25244214035800e)))) (q (q (q (w 0x22c013889d005e 0x3400380d70b1a 0x1411d801500b6 0xd2017c8610162) (w 0x266402788430066 0x22743a387530e0e 0x35c2c680270c1a 0xcbc02384bf0116)) (q (w 0x16c0068007005e 0x2c4002823b002a 0x1634061401587ea 0x51406d808a804f) (w 0x251c256402f800e 0x16840b883dd0362 0x97c5428c2100aa 0x254c3a387290efa))) (q (q (w 0x1d4c3238bf30e92 0x13342fd858d056a 0x48c09680db000e 0x229201ac86109b2) (w 0xbc44e803515ba 0x27744d383f107de 0xad43a48953099a 0x1c2c688610bf6)) (q (w 0x3400a87b901b6 0x1405880d70116 0x184215402f87ea 0x3c66b889d07ce) (w 0x43c20381330a7e 0x14245258cfd012e 0x1634266851b02e6 0x7c23480070bf2)))))) (q (q (q (q (q (w 0x3144d4400f8646 0x16ac04a85f50636 0x1ca400780030b72 0x97c71686fd0e0e) (w 0x35c2c680ab0646 0x1c45285f90f72 0x22c05887b901b6 0x1402d8015005e)) (q (w 0x1e1fa802b001a 0x3e11d8e230041 0x5601f80310701 0xa00fc0570345) (w 0xae711801f007a 0x15e435789610aad 0x10da017ce870a7e 0xac081802f07ce))) (q (q (w 0x264447384f100c6 0x39c01680d71232 0x2f40598e2310f2 0x8c043800f0116) (w 0x14fc2bc80dc8057 0x3c445f8171021e 0x48c0bd85b906fa 0x1ca4015812d09ba)) (q (w 0x39c43c8e870d52 0x2cc028802d0116 0x388c06b80bd001e 0x2142007c023010e) (w 0x388c039402b9292 0x35c007802f8b1a 0x8c043800d000a 0x21c4a480070162)))) (q (q (q (w 0x1400380b10046 0x1dd443185d08063 0x39c30487ab0ea6 0x16343148051005a) (w 0x35c2c6849c806b 0x15d4005845f0b72 0x4b4091817b053e 0x375c72f403989ba)) (q (w 0xdf404580350072 0x21c018812d02f6 0x2c400786290046 0x1406b8007001a) (w 0x1284520802e8063 0x3c018804701ae 0x2c40118087001a 0x5da007c005000e))) (q (q (w 0x46431f402f807a 0xc1c184828703d2 0x1bc036802f06fa 0x47c13882750116) (w 0x1aa4357896d0d46 0x8346d8816105ae 0x234415b800d005a 0x246471286010f4a)) (q (w 0x8443c800f01ae 0x8c0438e230476 0xb600280070162 0x3c40b88db11c49) (w 0x8443c802d0246 0x388c06b823b001a 0x1c0588023010e 0x5fa010c00f000a))))) (q (q (q (q (w 0x394c2dc82b70052 0x18a46eb874f0d06 0x21c015808b0b1a 0xa606b80250046) (w 0x43c09980f30151 0x3ec001851b1496 0xf02015c4690476 0x13c4005817506ea)) (q (w 0xcec0158033002a 0x394c22f85b900fa 0x1c1c4ad86830bb6 0x1d343a387530e9e) (w 0xa413784bf0bf2 0xadc0588023010e 0x3c00380250c52 0x35c00680210b1a))) (q (q (w 0x23472f400b800a 0x5ec1be808b06ea 0x2c250812d008e 0x35c0078021004a) (w 0x340588023010e 0x161fa8007000a 0x1d2003c0ad0089 0x344738d8d07d6)) (q (w 0x26c12d80e88017 0x17a436186a106ae 0xf42007c2030276 0x71c23240158122) (w 0x2102010c3cf079a 0x163406b40018002 0x7c064800a8047 0x7bc16f836d001e)))) (q (q (q (w 0x24d443c890d0166 0xcdc40c88d10f4a 0x42c04c837d068a 0x22c0ab889507ea) (w 0x10a005c00d000a 0x1424308401f89c6 0x9606085a50006 0xa6005801f069a)) (q (w 0x48c0018b9f1231 0x21e407882df0b4a 0x21c014833900e2 0x55c1be88950016) (w 0x6ea005c00507ea 0x2dc03581830312 0x237454c874308c6 0x43445f896d0c8a))) (q (q (w 0xdb407386a90d62 0x1e44428807f040e 0x27409b8099101e 0x2a0c2a640298002) (w 0x247c10a84070ff6 0x1c1c4cc830719fa 0x18343a3875312da 0xb7c04e8029097e)) (q (w 0x38c1db40298002 0x1d0c23185a3016e 0x236c08c811b0376 0x130c18483071532) (w 0x1ac45ad896d0c8a 0x22e403f836d0d52 0x20340a689030f1a 0xae16f81370132)))))))) (q (q (q (q (q (w 0x9e30180270019 0x8543fd80190971 0x25b44cc8307123e 0x6616f87470ea6) (w 0x64306824f131d 0x130c575402d8826 0x240c46d820706da 0x1832017c80d029a)) (q (w 0xbc00c802d158e 0x66209809d05be 0xb64498c990ffd 0xc664c813d00f1) (w 0xb4018804900ed 0xcc018890a8067 0x62c014402d805a 0xdbc075802d0056))) (q (q (w 0x4b40a7808b0002 0xdf41da800d0a36 0x5a4085816b02ae 0x9c1fa83c70792) (w 0x2c0028337013a 0x640004029803e 0x62c22485b90116 0x55c1be800d005a)) (q (w 0x7c19b802707ea 0xa406484130016 0x20fa00cc0050216 0xae075885f06d6) (w 0x9c1fa81570032 0x7c00283370016 0x213406783a88033 0xb7c0b88e2f0e1a)))) (q (q (q (w 0x41b780ed005a 0x6427181230116 0xcdc00f80290192 0xfd40858157001a) (w 0x4c200cc00b000a 0x24008812d07c6 0x37c0b680130242 0x203c06a82b48013)) (q (w 0x3042d2812316c2 0x133406d8add0012 0xd3427180710116 0x180c0138019010e) (w 0x340b583f50016 0x16940604009800a 0x5cc29780668017 0x2476381768023))) (q (q (w 0x50c403401380ae 0x4c0bd40199032 0x4407c40098012 0x61c005800502a2) (w 0x2432004c009000a 0x246405988790036 0x45442840118f4a 0x8c08989e3107e)) (q (w 0x2c09140118022 0x2141b780110027 0x35c11d800d0116 0xd0404383290686) (w 0x2419a83f5003e 0x46002815706fa 0x560bd81810029 0xddc45f82791175))))) (w 0x243408b84c1041a 0x1e9448c80b310f2 0x1b8212 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,837768493515882525),(1,1949918),(2,1867968),(3,534854781291855232992082600081),(4,15302336680),(5,16040886317),(6,1867876),(7,84566139616336847477958368037215892781745362660622342),(8,15302385849),(9,15302582317),(10,106115624149020),(11,1032473428561955796013214408724),(12,74960780270406108015403048),(13,2765583721552115325417974594296306910758150169),(14,1349348908924219191138232717183636292761747462),(15,44),(16,131404593086648),(18,16711974957),(19,15301812329),(21,35561149218651181134845181369965264941),(23,291316934683109530152658008430117315297309),(27,106114751537196),(56,14228562004),(61,1017931175745011863),(66,58337533818422737926160413),(67,1245208),(69,28),(71,1556575),(78,100067638714487),(87,1878049428964286484),(89,12080578612),(92,118211459940505),(93,1764780107087215558121285832908825),(96,15705341997),(106,933438225419125374021284470804),(107,1384560),(132,954862078995406869),(133,12953575568),(136,93095110349567793167704084),(137,963886876610732057),(138,36573843357957120523165721),(145,1949911),(146,250090185208498719257721511942),(151,106115221495953),(154,963870386419851410),(166,14227767348),(168,12953575607),(171,12953575611),(181,12953575583),(187,1949886),(188,1761470),(237,12953329809),(247,125352379490345),(254,5030602147047775173510061252853820),(346,13872496543862660702233),(506,213),(577,11363649242107526488084),(625,219),(632,14564270233),(644,1827033),(862,28412966877252667945926681),(889,299612925305010656780795355165),(899,3383639),(947,12617996332616766644249),(1098,12483231802),(1228,3547445),(1256,101167217713299),(1265,36574175462415135796535341),(1308,1917146),(1390,544992735355641876),(1404,963853891261898837),(1456,117659958976631),(1730,102266795630643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2353632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x20fc428808f0ecd 0x1c1c4cc84830222 0x44c30687470ea6 0x42400d8027013a) (w 0xed40068353002a 0xd0404383290686 0x2419a83f5003e 0x56002801102f2)) (q (w 0x21e448681250175 0x6e3d289190166 0x1d2442880af0299 0x274089860d13c6) (w 0x4241b7801b004e 0x5e400a808b010a 0x8ec00683f50022 0xca41a1833501ae))) (q (q (w 0x140048341010e 0x36140074009803e 0x1e9449a80b303de 0x41b7881911a2) (w 0x7442c400f801a 0xbc3fd88450ee2 0x12ec27886f303fa 0x2401582df000e)) (q (w 0x41b782a303b6 0x9c0028037001a 0x76c04380b9010e 0x7f2008c0b5000a) (w 0x4c089802b022a 0xfd400780270022 0x9404c815106fa 0xdc006800106de)))) (q (q (q (w 0x76c00483d50116 0x600281570216 0x21a007c02102ed 0x146c28486bd02ba) (w 0xb7c091800300f6 0xdf444a88791232 0x1c40b5815102ae 0x169c01280ad07ea)) (q (w 0xdc00581230182 0x408581db07aa 0xe0028009001e 0x183400c80cb01a9) (w 0x4d425d84f102aa 0x2d8405689d1000e 0x1d2400b880e800f 0x2be406d82b515ba))) (q (q (w 0x9c5b08007010e 0x9400581230006 0x1c41ea808b006e 0x5ac085800103b6) (w 0x341fa800f02a2 0x3a000c009000a 0x24000812f0216 0x28e2000c5af000a)) (w 0x109c6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h63 h82 h89 h94 h116 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u102 := (R u118 (R u110 (R u101 Z1939 101) 110) 118)
  have u46 := (R u110 Z2329 110)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2353632 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,(R Z1760 u102 102),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),Z2126,Z3472⟩,⟨⟨Z482,(R Z4131 u63 63),Z482,Z482⟩,Z1358,(R u110 (R u101 Z2311 101) 110),Z3712⟩,⟨(R Z675 u46 46),Z1555,Z2652,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z938,Z1825,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4069,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,Z2170,Z3530⟩,⟨⟨Z522,(R (R Z4149 u48 48) u120 120),Z522,Z522⟩,Z1421,Z2409,Z3778⟩,⟨(R u71 Z746 71),Z1589,Z2700,(R Z3931 u120 120)⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,(R Z994 u28 28),(R u37 Z1880 37),Z3333⟩,⟨⟨(R u65 Z422 65),(R Z4089 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1205,Z2227,Z3589⟩,⟨Z557,Z1437,(R u57 Z2493 57),Z3832⟩,⟨Z788,Z1630,Z2843,Z3949⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,(R Z1049 u5 5),(R Z2033 u48 48),Z3390⟩,⟨⟨Z456,Z4108,Z456,Z456⟩,(R u57 Z1250 57),Z2258,Z3645⟩,⟨Z599,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2594,Z3895⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u57 Z2921 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1773,(R (R Z3074 u28 28) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),(R Z2141 u58 58),Z3501⟩,⟨⟨Z487,Z4135,Z487,Z487⟩,(R Z1364 u28 28),(R u126 (R u110 Z2358 110) 126),Z3718⟩,⟨(R u7 Z710 7),Z1564,Z2656,Z3919⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4005,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,Z1842,Z3282⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,Z2194,Z3563⟩,⟨⟨Z529,(R Z4154 u120 120),Z529,Z529⟩,Z1425,Z2420,Z3784⟩,⟨Z758,Z1594,(R u118 (R u101 Z2736 101) 118),(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z160,Z4022,Z160,Z160⟩,(R Z1017 u82 82),(R (R u101 (R Z1904 u69 69) 101) u102 102),Z3341⟩,⟨⟨(R Z436 u89 89),Z4093,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1219,Z2237,Z3608⟩,⟨(R Z570 u28 28),Z1441,(R u121 Z2519 121),Z3859⟩,⟨Z795,Z1638,(R Z2856 u120 120),Z3954⟩⟩,⟨⟨⟨Z191,Z4039,Z191,Z191⟩,(R Z1072 u69 69),(R u57 Z2067 57),Z3432⟩,⟨⟨Z460,(R Z4113 u63 63),Z460,Z460⟩,(R Z1309 u28 28),Z2263,Z3656⟩,⟨Z609,Z1503,Z2619,Z3899⟩,⟨(R u1 Z823 1),Z1724,(R u57 Z2925 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3992 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1799,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4060,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1158 71),Z2145,Z3509⟩,⟨⟨Z496,(R Z4140 u48 48),Z496,Z496⟩,Z1373,(R u126 (R u110 Z2367 110) 126),Z3741⟩,⟨(R u7 Z723 7),Z1580,Z2660,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4009,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R Z1865 u116 116),Z3319⟩,⟨⟨(R u71 Z368 71),(R Z4078 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,(R Z2217 u123 123),Z3569⟩,⟨⟨Z540,Z4159,Z540,Z540⟩,Z1429,(R u110 Z2463 110),Z3806⟩,⟨Z769,Z1600,(R u118 Z2786 118),Z3941⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,(R Z1021 u116 116),(R u37 (R u7 Z1971 7) 37),Z3357⟩,⟨⟨Z446,Z4097,Z446,Z446⟩,(R Z1230 u120 120),Z2250,Z3615⟩,⟨Z577,Z1446,(R u121 Z2532 121),Z3863⟩,⟨Z799,(R (R Z1656 u94 94) u128 128),(R Z2880 u54 54),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z267,(R Z4043 u48 48),Z267,Z267⟩,(R Z1098 u54 54),(R u121 Z2093 121),Z3439⟩,⟨⟨Z470,(R Z4118 u48 48),Z470,Z470⟩,(R Z1313 u58 58),Z2267,Z3663⟩,⟨Z631,Z1511,(R (R Z2642 u116 116) u123 123),Z3903⟩,⟨(R u65 Z856 65),Z1732,(R (R u57 Z2929 57) u58 58),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z1818,(R u57 Z3123 57)⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,(R u71 Z1171 71),(R u110 Z2154 110),Z3519⟩,⟨⟨Z509,Z4144,Z509,Z509⟩,(R (R Z1390 u89 89) u123 123),(R u110 (R Z2377 u102 102) 110),Z3757⟩,⟨(R u71 Z739 71),Z1584,Z2664,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4013 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R Z1869 u116 116),Z3325⟩,⟨⟨Z387,Z4085,Z387,Z387⟩,Z1199,(R Z2222 u123 123),Z3575⟩,⟨⟨Z548,(R Z4166 u63 63),Z548,Z548⟩,Z1433,(R u110 Z2476 110),Z3826⟩,⟨(R Z780 u48 48),Z1622,Z2806,Z3945⟩⟩,⟨⟨⟨Z182,(R Z4030 u120 120),Z182,Z182⟩,Z1028,(R u101 (R u71 Z1997 71) 101),Z3384⟩,⟨⟨Z452,Z4103,Z452,Z452⟩,(R u57 Z1242 57),Z2254,Z3620⟩,⟨Z595,Z1470,(R (R Z2563 u54 54) u58 58),Z3875⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),Z2884,Z3963⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,(R u118 Z1112 118),(R u121 Z2106 121),Z3458⟩,⟨⟨Z478,(R Z4125 u120 120),Z478,Z478⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2275,Z3690⟩,⟨Z652,(R Z1523 u62 62),Z2648,Z3907⟩,⟨Z868,Z1753,(R u57 Z3002 57),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,(R Z1761 u102 102),Z3052⟩,⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),Z2132,Z3477⟩,⟨⟨Z483,Z4132,Z483,Z483⟩,Z1361,(R u101 Z2317 101),Z3713⟩,⟨(R Z678 u46 46),Z1556,Z2653,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,Z940,Z1831,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4070,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,Z2179,Z3531⟩,⟨⟨Z523,(R Z4150 u48 48),Z523,Z523⟩,Z1422,Z2411,Z3780⟩,⟨(R u71 Z748 71),Z1590,(R Z2722 u54 54),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z156,Z4019,Z156,Z156⟩,(R Z995 u28 28),(R u37 (R Z1888 u5 5) 37),Z3335⟩,⟨⟨(R u65 Z424 65),(R Z4090 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1209,Z2231,Z3593⟩,⟨Z559,Z1438,(R u57 Z2497 57),Z3833⟩,⟨Z790,(R Z1631 u28 28),Z2847,Z3951⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,Z1051,Z2055,Z3412⟩,⟨⟨Z457,Z4109,Z457,Z457⟩,(R u57 Z1251 57),Z2259,Z3651⟩,⟨Z602,(R (R Z1499 u89 89) u125 125),Z2615,Z3896⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),(R u57 Z2922 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1787,(R (R Z3075 u28 28) u58 58)⟩,⟨⟨(R u71 Z319 71),Z4057,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),(R (R Z2142 u46 46) u58 58),Z3505⟩,⟨⟨Z488,(R Z4136 u120 120),Z488,Z488⟩,(R Z1365 u28 28),(R u110 Z2359 110),Z3721⟩,⟨(R u7 Z713 7),Z1565,Z2657,Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,Z1843,(R (R (R Z3288 u48 48) u62 62) u63 63)⟩,⟨⟨(R u71 Z365 71),Z4074,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1189,Z2195,Z3564⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,Z1426,Z2427,Z3786⟩,⟨Z759,Z1595,(R u101 Z2738 101),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z161,Z4023,Z161,Z161⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1906 37),Z3351⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,Z1220,Z2238,Z3610⟩,⟨(R Z571 u28 28),Z1443,(R u121 Z2523 121),Z3860⟩,⟨Z796,(R Z1653 u94 94),Z2868,Z3955⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,(R Z1073 u69 69),(R u57 Z2070 57),Z3433⟩,⟨⟨Z462,Z4114,Z462,Z462⟩,(R (R Z1310 u28 28) u58 58),Z2264,Z3658⟩,⟨(R Z621 u5 5),Z1505,Z2620,Z3900⟩,⟨Z833,Z1726,(R u57 Z2926 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,Z1813,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z4061 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),Z2147,Z3510⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,Z1384,(R u110 Z2368 110),Z3753⟩,⟨(R u7 Z725 7),Z1581,Z2661,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,Z1866,Z3321⟩,⟨⟨(R u71 Z369 71),Z4080,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,(R Z2219 u123 123),Z3570⟩,⟨⟨Z541,(R Z4161 u63 63),Z541,Z541⟩,Z1430,(R u110 Z2465 110),Z3820⟩,⟨Z770,Z1603,(R u126 (R u118 Z2788 118) 126),Z3942⟩⟩,⟨⟨⟨Z179,(R Z4027 u48 48),Z179,Z179⟩,(R (R Z1022 u82 82) u116 116),(R u37 (R u7 Z1973 7) 37),Z3372⟩,⟨⟨Z447,Z4098,Z447,Z447⟩,(R Z1232 u120 120),Z2251,Z3616⟩,⟨Z579,Z1447,Z2537,Z3864⟩,⟨Z800,(R Z1657 u128 128),(R Z2881 u54 54),Z3960⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4044,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1100 u54 54),(R u121 Z2096 121),Z3446⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,(R (R Z1314 u28 28) u58 58),Z2268,Z3665⟩,⟨Z635,Z1512,(R (R Z2644 u116 116) u123 123),Z3904⟩,⟨(R (R Z859 u82 82) u89 89),Z1734,(R u121 Z2942 121),(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3998 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1819,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z337 7),Z4066,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1172 71),(R u110 Z2156 110),Z3521⟩,⟨⟨Z512,(R Z4146 u63 63),Z512,Z512⟩,(R (R Z1391 u89 89) u123 123),Z2382,Z3763⟩,⟨(R u71 Z740 71),Z1585,Z2665,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4014,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R Z1870 u116 116),Z3327⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1200,Z2223,Z3577⟩,⟨Z550,Z1434,(R Z2486 u128 128),Z3828⟩,⟨(R Z783 u48 48),(R Z1627 u28 28),Z2810,Z3946⟩⟩,⟨⟨⟨Z183,Z4031,Z183,Z183⟩,Z1032,(R u101 (R u71 Z1999 71) 101),Z3385⟩,⟨⟨Z453,Z4105,Z453,Z453⟩,(R u57 Z1244 57),Z2255,Z3635⟩,⟨Z596,(R (R Z1494 u89 89) u94 94),(R Z2565 u58 58),Z3881⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),(R Z2885 u54 54),Z3964⟩⟩,⟨⟨⟨Z290,(R Z4049 u63 63),Z290,Z290⟩,(R (R Z1123 u82 82) u94 94),(R u121 Z2109 121),Z3469⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),(R Z2299 u46 46),Z3691⟩,⟨Z653,(R Z1524 u62 62),Z2649,Z3908⟩,⟨Z869,Z1754,(R u57 Z3003 57),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,(R Z1763 u102 102),Z3058⟩,⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),(R (R Z2138 u46 46) u58 58),Z3488⟩,⟨⟨Z485,(R Z4133 u48 48),Z485,Z485⟩,(R Z1362 u28 28),(R u101 Z2320 101),Z3715⟩,⟨(R u110 Z685 110),Z1558,Z2654,Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1839,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4071,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1183,Z2191,Z3534⟩,⟨⟨Z525,(R (R Z4152 u48 48) u63 63),Z525,Z525⟩,Z1423,Z2414,Z3782⟩,⟨(R u71 Z749 71),Z1591,(R u118 (R u101 Z2729 101) 118),Z3933⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,(R Z996 u28 28),(R u101 Z1898 101),Z3337⟩,⟨⟨(R u65 Z428 65),Z4091,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1210,Z2232,Z3601⟩,⟨Z564,Z1439,(R u57 Z2503 57),Z3854⟩,⟨Z791,(R Z1632 u28 28),Z2850,Z3952⟩⟩,⟨⟨⟨Z189,Z4037,Z189,Z189⟩,Z1054,(R (R Z2058 u102 102) u120 120),Z3424⟩,⟨⟨Z458,(R Z4110 u120 120),Z458,Z458⟩,Z1288,Z2261,Z3652⟩,⟨Z605,Z1501,Z2616,Z3897⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1788,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u71 Z320 71),(R Z4058 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R (R Z2143 u46 46) u58 58),Z3506⟩,⟨⟨Z491,Z4137,Z491,Z491⟩,(R Z1366 u28 28),(R u126 (R u110 Z2361 110) 126),Z3722⟩,⟨(R u7 Z714 7),(R Z1577 u63 63),Z2658,Z3921⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4007,(R Z87 u82 82),(R Z87 u82 82)⟩,Z950,Z1844,Z3317⟩,⟨⟨(R u71 Z366 71),(R Z4075 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,Z2196,Z3566⟩,⟨⟨Z535,(R Z4157 u63 63),Z535,Z535⟩,Z1427,Z2430,Z3789⟩,⟨Z761,Z1597,(R u101 Z2742 101),Z3939⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1912 37),Z3352⟩,⟨⟨Z443,(R Z4095 u120 120),Z443,Z443⟩,Z1222,Z2239,Z3613⟩,⟨(R Z572 u28 28),Z1444,(R u121 Z2525 121),Z3861⟩,⟨Z797,(R (R Z1654 u94 94) u128 128),Z2877,(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,(R Z1075 u69 69),(R u57 Z2074 57),Z3434⟩,⟨⟨Z467,Z4115,Z467,Z467⟩,(R (R Z1311 u28 28) u58 58),Z2265,Z3660⟩,⟨Z626,Z1506,Z2639,Z3901⟩,⟨(R u65 Z849 65),Z1728,(R u57 Z2927 57),(R Z3973 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,Z1814,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4062,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R u110 Z2148 110),Z3512⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R Z1388 u89 89),(R u126 (R u110 Z2371 110) 126),Z3754⟩,⟨(R u71 Z733 71),Z1582,Z2662,(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4011,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,(R Z1867 u116 116),Z3322⟩,⟨⟨(R u71 Z370 71),Z4081,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,(R Z2220 u123 123),Z3572⟩,⟨⟨Z545,(R Z4162 u120 120),Z545,Z545⟩,Z1431,Z2470,Z3823⟩,⟨Z772,Z1606,(R u126 (R u118 Z2797 118) 126),Z3943⟩⟩,⟨⟨⟨Z180,Z4028,Z180,Z180⟩,Z1023,(R u37 (R u7 Z1974 7) 37),Z3375⟩,⟨⟨Z450,(R Z4101 u63 63),Z450,Z450⟩,(R Z1234 u120 120),Z2252,Z3617⟩,⟨Z593,Z1468,Z2541,Z3866⟩,⟨Z801,(R (R Z1658 u94 94) u128 128),(R Z2882 u54 54),Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4045,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1102 u54 54),(R u121 Z2100 121),Z3452⟩,⟨⟨Z476,Z4122,Z476,Z476⟩,(R (R (R Z1335 u82 82) u89 89) u94 94),Z2269,Z3670⟩,⟨Z637,Z1514,(R (R Z2645 u116 116) u123 123),Z3905⟩,⟨Z865,Z1737,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1820,Z3257⟩,⟨⟨(R u7 Z339 7),Z4067,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R u110 Z2161 110),Z3524⟩,⟨⟨Z514,(R Z4147 u48 48),Z514,Z514⟩,(R Z1392 u123 123),(R Z2404 u48 48),Z3775⟩,⟨(R u71 Z742 71),Z1586,Z2666,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4016 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z973,(R u37 Z1873 37),Z3328⟩,⟨⟨(R u65 Z415 65),Z4087,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1201,Z2225,Z3578⟩,⟨Z553,Z1435,Z2488,Z3829⟩,⟨Z785,(R Z1628 u28 28),Z2813,Z3947⟩⟩,⟨⟨⟨Z184,(R Z4033 u63 63),Z184,Z184⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z3386⟩,⟨⟨Z454,Z4106,Z454,Z454⟩,(R u57 Z1245 57),Z2256,Z3641⟩,⟨Z597,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2567 u54 54) u58 58),Z3890⟩,⟨Z807,(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57),Z3965⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4050,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1129,Z2112,Z3470⟩,⟨⟨Z480,Z4127,Z480,Z480⟩,(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),(R u110 (R u101 Z2304 101) 110),Z3707⟩,⟨Z663,Z1553,Z2650,Z3909⟩,⟨Z873,Z1758,(R u57 Z3013 57),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1765,(R Z3073 u58 58)⟩,⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1141 7),(R (R Z2140 u46 46) u58 58),Z3500⟩,⟨⟨Z486,Z4134,Z486,Z486⟩,(R Z1363 u28 28),(R u110 Z2356 110),Z3716⟩,⟨(R Z699 u94 94),Z1559,Z2655,Z3917⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,Z1840,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z4072 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,Z2193,Z3550⟩,⟨⟨Z526,Z4153,Z526,Z526⟩,Z1424,Z2418,Z3783⟩,⟨(R u71 Z751 71),Z1592,(R u118 (R u101 Z2732 101) 118),Z3934⟩⟩,⟨⟨⟨Z159,Z4021,Z159,Z159⟩,Z1002,(R u101 Z1901 101),Z3339⟩,⟨⟨(R u65 Z431 65),Z4092,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1213,Z2233,Z3603⟩,⟨(R Z569 u28 28),Z1440,(R u121 Z2516 121),Z3858⟩,⟨Z794,Z1637,(R Z2855 u120 120),(R Z3953 u48 48)⟩⟩,⟨⟨⟨Z190,Z4038,Z190,Z190⟩,Z1058,Z2064,Z3427⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,Z1305,Z2262,Z3653⟩,⟨Z606,Z1502,Z2618,Z3898⟩,⟨(R u1 Z821 1),Z1712,(R u57 Z2924 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1791,(R (R Z3078 u28 28) u58 58)⟩,⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R u110 Z2144 110),Z3508⟩,⟨⟨Z493,(R Z4139 u63 63),Z493,Z493⟩,Z1372,(R u126 (R u110 Z2365 110) 126),Z3724⟩,⟨(R u7 Z722 7),(R Z1579 u63 63),Z2659,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,Z1851,Z3318⟩,⟨⟨(R u71 Z367 71),Z4076,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1193,Z2201,Z3568⟩,⟨⟨Z538,(R Z4158 u120 120),Z538,Z538⟩,Z1428,(R u110 Z2462 110),Z3792⟩,⟨Z764,Z1598,(R u126 (R u118 Z2784 118) 126),Z3940⟩⟩,⟨⟨⟨Z164,Z4025,Z164,Z164⟩,(R (R Z1020 u82 82) u116 116),(R u37 (R u7 Z1962 7) 37),Z3353⟩,⟨⟨Z444,(R Z4096 u120 120),Z444,Z444⟩,Z1225,Z2243,Z3614⟩,⟨Z576,Z1445,(R u121 Z2529 121),Z3862⟩,⟨Z798,(R (R Z1655 u94 94) u128 128),Z2879,Z3957⟩⟩,⟨⟨⟨Z264,Z4042,Z264,Z264⟩,Z1076,(R u57 Z2080 57),Z3437⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2266,Z3661⟩,⟨Z628,Z1508,(R (R Z2641 u116 116) u123 123),Z3902⟩,⟨(R u65 Z853 65),Z1729,(R u57 Z2928 57),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3995 u120 120),Z35,Z35⟩,Z919,Z1817,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4064 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u110 Z2150 110),Z3515⟩,⟨⟨Z503,(R Z4143 u120 120),Z503,Z503⟩,(R (R Z1389 u89 89) u123 123),(R u126 (R u110 Z2374 110) 126),Z3756⟩,⟨(R u71 Z736 71),Z1583,Z2663,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4012,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,(R Z1868 u116 116),Z3323⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,Z1197,(R Z2221 u123 123),Z3574⟩,⟨⟨Z546,(R (R Z4164 u63 63) u120 120),Z546,Z546⟩,Z1432,(R u110 Z2474 110),Z3825⟩,⟨Z775,Z1620,(R (R u118 (R Z2802 u102 102) 118) u120 120),Z3944⟩⟩,⟨⟨⟨Z181,Z4029,Z181,Z181⟩,Z1025,(R u101 (R u71 Z1988 71) 101),Z3382⟩,⟨⟨Z451,(R Z4102 u63 63),Z451,Z451⟩,(R u57 Z1239 57),Z2253,Z3619⟩,⟨Z594,Z1469,(R (R Z2562 u54 54) u58 58),Z3868⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),(R Z2883 u54 54),Z3962⟩⟩,⟨⟨⟨Z284,(R Z4046 u120 120),Z284,Z284⟩,(R u118 Z1106 118),(R u121 Z2102 121),Z3456⟩,⟨⟨Z477,(R Z4124 u120 120),Z477,Z477⟩,(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),Z2271,Z3689⟩,⟨(R Z647 u69 69),Z1517,(R Z2646 u123 123),Z3906⟩,⟨Z866,Z1752,(R u57 Z3001 57),(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z935,Z1822,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4068,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R Z2167 u122 122),Z3528⟩,⟨⟨Z515,(R Z4148 u48 48),Z515,Z515⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2406 u48 48) u63 63),Z3776⟩,⟨(R u71 Z745 71),Z1588,Z2667,Z3930⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R Z992 u28 28),(R u37 Z1879 37),Z3331⟩,⟨⟨(R u65 Z418 65),Z4088,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1202,Z2226,Z3579⟩,⟨Z555,Z1436,(R u57 Z2490 57),Z3830⟩,⟨Z787,(R Z1629 u28 28),(R Z2832 u63 63),Z3948⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,(R Z1047 u5 5),Z2011,Z3388⟩,⟨⟨Z455,(R Z4107 u48 48),Z455,Z455⟩,(R u57 Z1248 57),Z2257,Z3644⟩,⟨Z598,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2591 u82 82) u116 116) u122 122),Z3892⟩,⟨Z810,(R u101 (R u65 Z1692 65) 101),(R u57 Z2920 57),Z3966⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4051,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u7 Z1132 7),Z2117,Z3471⟩,⟨⟨Z481,(R Z4130 u63 63),Z481,Z481⟩,Z1341,(R u110 (R u101 Z2307 101) 110),Z3708⟩,⟨Z664,Z1554,Z2651,Z3910⟩,⟨Z875,(R Z1759 u102 102),(R u57 Z3014 57),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
