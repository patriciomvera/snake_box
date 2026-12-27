import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2375787 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 3375457) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 169328347742228) (lf 17046683676) (lf 169328347742228) (lf 169328347742228)) (node (lf 1876069) (lf 125359358771296) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 46732801122323) (lf 3441009) (lf 46732801122323) (lf 46732801122323)) (node (lf 1638599) (lf 647220) (lf 1638599) (lf 1638599)) (lf 16712016101) (lf 3408153)) (node (node (lf 35736342749209) (lf 3408255) (lf 35736342749209) (lf 35736342749209)) (node (lf 123709085524113) (lf 1015872) (lf 123709085524113) (lf 123709085524113)) (lf 1657385143260479536) (lf 3522869)) (node (node (lf 1333122667058069512) (lf 10201194520) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 68725987057749) (lf 704591) (lf 68725987057749) (lf 68725987057749)) (lf 1711436586065690716) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (node (lf 1432213954964602910) (lf 13422362664) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 13134550210374361710628) (lf 16644866148) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3350935)) (node (node (lf 1302681) (lf 3449251) (lf 1302681) (lf 1302681)) (node (lf 8560262142083443753096) (lf 15301640244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13355992209000642732130) (lf 3178785)) (node (node (lf 53330676293661) (lf 524295) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531274456545656852) (lf 15301640259) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 974947) (lf 3375425)) (node (node (lf 7449600047) (lf 125354526933016) (lf 7449600047) (lf 7449600047)) (node (lf 68725718556701) (lf 1015887) (lf 68725718556701) (lf 68725718556701)) (lf 2089087) (lf 3244369))) (node (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 565315) (lf 15033172008) (lf 565315) (lf 565315)) (node (lf 15571132612) (lf 17047683198) (lf 15571132612) (lf 15571132612)) (lf 3547567)) (node (node (lf 153933775577096) (lf 3391869) (lf 153933775577096) (lf 153933775577096)) (node (lf 6241755205) (lf 548928) (lf 6241755205) (lf 6241755205)) (lf 7315693645) (lf 3424553)) (node (node (lf 53330676293649) (lf 2031623) (lf 53330676293649) (lf 53330676293649)) (node (lf 65427317907527) (lf 13422420040) (lf 65427317907527) (lf 65427317907527)) (lf 811059) (lf 3522881)) (node (node (lf 4362477609) (lf 327708) (lf 4362477609) (lf 4362477609)) (node (lf 69825498701855) (lf 15301640276) (lf 69825498701855) (lf 69825498701855)) (lf 17181958382) (lf 3490133))) (node (node (node (lf 1220629) (lf 3539307) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 17046683688) (lf 55531042086981) (lf 55531042086981)) (lf 7047258185) (lf 3244303)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (node (lf 778319) (lf 704576) (lf 778319) (lf 778319)) (lf 7449960495) (lf 3391797)) (node (node (lf 29139809902627) (lf 10200875032) (lf 29139809902627) (lf 29139809902627)) (node (lf 136904298930377) (lf 16644636744) (lf 136904298930377) (lf 136904298930377)) (lf 17181909208) (lf 3424585)) (node (node (lf 3557187603) (lf 15033171996) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401457348640) (lf 15033172054) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162371) (lf 3539287)))) (node (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 69823350956079) (lf 426024) (lf 69823350956079) (lf 69823350956079)) (node (lf 59930162274341) (lf 16644833376) (lf 59930162274341) (lf 59930162274341)) (lf 3285391)) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 12101532530700077023300) (lf 688180) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15638241481) (lf 3424537)) (node (node (lf 53330676293663) (lf 10200743943) (lf 53330676293663) (lf 53330676293663)) (node (lf 15034097864) (lf 17046683712) (lf 15034097864) (lf 15034097864)) (lf 1657385142991847472) (lf 3244351)) (node (node (lf 1333122667527872520) (lf 10201235480) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 53332555767837) (lf 15033172047) (lf 53332555767837) (lf 53332555767837)) (lf 208915598884972) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (node (lf 175926223028272) (lf 647208) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568226422339960868) (lf 15301836900) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3449251)) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (node (lf 1486246156383649858) (lf 2031668) (lf 1486246156383649858) (lf 1486246156383649858)) (lf 7315742821) (lf 3244321)) (node (node (lf 35736342700049) (lf 688135) (lf 35736342700049) (lf 35736342700049)) (node (lf 186923151433748) (lf 2031683) (lf 186923151433748) (lf 186923151433748)) (lf 974899) (lf 3408193)) (node (node (lf 35737416622121) (lf 16644243480) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725718491165) (lf 17046683727) (lf 68725718491165) (lf 68725718491165)) (lf 14093884496544902529118) (lf 3391829))) (node (node (node (lf 1294480) (lf 3457381) (lf 1294480) (lf 1294480)) (node (lf 581699) (lf 15301640232) (lf 581699) (lf 581699)) (node (lf 1958121) (lf 17046683772) (lf 1958121) (lf 1958121)) (lf 3383707)) (node (node (lf 1261025489527668744) (lf 3416479) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7315628109) (lf 13422362688) (lf 7315628109) (lf 7315628109)) (lf 8389501005) (lf 3457321)) (node (node (lf 87046200935750735069642768) (lf 1015815) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1540295950055694406) (lf 13422477384) (lf 1540295950055694406) (lf 1540295950055694406)) (lf 8523800663) (lf 3547567)) (node (node (lf 3288670225) (lf 426012) (lf 3288670225) (lf 3288670225)) (node (lf 12913288357932668928030) (lf 2031700) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 2097407) (lf 3539285))) (node (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (node (lf 11953940561512800755778) (lf 524340) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 7047258153) (lf 3260687)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (node (lf 909391) (lf 15033172032) (lf 909391) (lf 909391)) (lf 8523735087) (lf 3424565)) (node (node (lf 55528894308389) (lf 10200973336) (lf 55528894308389) (lf 55528894308389)) (node (lf 123709622395033) (lf 13422788680) (lf 123709622395033) (lf 123709622395033)) (lf 16712007896) (lf 3457353)) (node (node (lf 169328347856932) (lf 15301640220) (lf 169328347856932) (lf 169328347856932)) (node (lf 1585320401457250336) (lf 15301640278) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3187075) (lf 3342685)))) (node (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 69823350956063) (lf 524328) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134568226422340206660) (lf 15033401440) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3293443)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 12101532530700077023240) (lf 704564) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16712016073) (lf 3473689)) (node (node (lf 35736342732825) (lf 229383) (lf 35736342732825) (lf 35736342732825)) (node (lf 51132995510293) (lf 688195) (lf 51132995510293) (lf 51132995510293)) (lf 1657384043480219696) (lf 3277119)) (node (node (lf 4228259887) (lf 10201251864) (lf 4228259887) (lf 4228259887)) (node (lf 68725987057693) (lf 15301640271) (lf 68725987057693) (lf 68725987057693)) (lf 208915598884956) (lf 3342667))) (node (node (node (lf 10268844169) (lf 3375461) (lf 10268844169) (lf 10268844169)) (node (lf 175926223028256) (lf 688168) (lf 175926223028256) (lf 175926223028256)) (node (lf 1900773) (lf 139653278580836) (lf 1900773) (lf 1900773)) (lf 3482023)) (node (node (lf 153933775577108) (lf 3219847) (lf 153933775577108) (lf 153933775577108)) (node (lf 5436448837) (lf 1015860) (lf 5436448837) (lf 5436448837)) (lf 8389501035) (lf 3309861)) (node (node (lf 53328528744465) (lf 15033171975) (lf 53328528744465) (lf 53328528744465)) (node (lf 186922681532436) (lf 1015875) (lf 186922681532436) (lf 186922681532436)) (lf 1007715) (lf 3440961)) (node (node (lf 4362477615) (lf 10201563160) (lf 4362477615) (lf 4362477615)) (node (lf 12839492374438441746460) (lf 704596) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 14093884496544902529086) (lf 3424597))) (node (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 2031656) (lf 1613893) (lf 1613893)) (lf 15973810374) (lf 3162383)) (node (node (lf 14563942553) (lf 3441021) (lf 14563942553) (lf 14563942553)) (node (lf 663631) (lf 647232) (lf 663631) (lf 663631)) (lf 1957999) (lf 3522857)) (node (node (lf 123705863954585) (lf 17046683655) (lf 123705863954585) (lf 123705863954585)) (node (lf 188024407965783) (lf 123158724870216) (lf 188024407965783) (lf 188024407965783)) (lf 140754200363224) (lf 3178821)) (node (node (lf 4362477585) (lf 524316) (lf 4362477585) (lf 4362477585)) (node (lf 1843297) (lf 1015892) (lf 1843297) (lf 1843297)) (lf 141304358969569) (lf 3359063))) (node (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (node (lf 1630279) (lf 548916) (lf 1630279) (lf 1630279)) (lf 57731139051561) (lf 3326223)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (node (lf 6510223433) (lf 15301640256) (lf 6510223433) (lf 6510223433)) (lf 2081007) (lf 3473717)) (node (node (lf 1315106069458231330) (lf 10201071640) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 136904298930329) (lf 139651399532616) (lf 136904298930329) (lf 136904298930329)) (lf 8523849851) (lf 3162443)) (node (node (lf 169328347856916) (lf 2031644) (lf 169328347856916) (lf 169328347856916)) (node (lf 1585320401323032608) (lf 2031702) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3195139) (lf 3277151)))) (node (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 1432179870104141854) (lf 548904) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 13134568226422340206628) (lf 139653010145376) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3326211)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 12101532530700077006856) (lf 15033172020) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 136904835899593) (lf 3522841)) (node (node (lf 35736342732817) (lf 327687) (lf 35736342732817) (lf 35736342732817)) (node (lf 186923151433796) (lf 15033172035) (lf 186923151433796) (lf 186923151433796)) (lf 1007735) (lf 3350935)) (node (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (node (lf 68725718556749) (lf 2031695) (lf 68725718556749) (lf 68725718556749)) (lf 208915598770268) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 3391845) (lf 110511187435657) (lf 110511187435657)) (node (lf 175926222913568) (lf 704552) (lf 175926222913568) (lf 175926222913568)) (node (lf 15571132612) (lf 2031740) (lf 15571132612) (lf 15571132612)) (lf 3514795)) (node (node (lf 153933305774088) (lf 3375485) (lf 153933305774088) (lf 153933305774088)) (node (lf 6241787981) (lf 17046683700) (lf 6241787981) (lf 6241787981)) (lf 8389501029) (lf 3408169)) (node (node (lf 53330676293657) (lf 15301640199) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531274456545656852) (lf 17046683715) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 1007667) (lf 3506497)) (node (node (lf 35737416572945) (lf 139648178307096) (lf 35737416572945) (lf 35737416572945)) (node (lf 69825498701911) (lf 15033172052) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902398014) (lf 3473749))) (node (node (node (lf 114359947894920) (lf 3539301) (lf 114359947894920) (lf 114359947894920)) (node (lf 55531042054213) (lf 1015848) (lf 55531042054213) (lf 55531042054213)) (lf 1908841) (lf 3211535)) (node (node (lf 972865490711117960) (lf 3473789) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 647239) (lf 688192) (lf 647239) (lf 647239)) (lf 8523735147) (lf 3375413)) (node (node (lf 123705863905425) (lf 10200776728) (lf 123705863905425) (lf 123705863905425)) (node (lf 188024407908422) (lf 125357748158536) (lf 188024407908422) (lf 188024407908422)) (lf 17181909224) (lf 3211591)) (node (node (lf 3557187619) (lf 688156) (lf 3557187619) (lf 3557187619)) (node (lf 1585320401457348688) (lf 17046683732) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17249059040) (lf 3424599))) (node (node (node (lf 29139004465171) (lf 3408241) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027628456416746422278) (lf 13422362676) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7047028777) (lf 3375385)) (node (node (lf 35736342749213) (lf 3383707) (lf 35736342749213) (lf 35736342749213)) (node (lf 101553310987325458780586000) (lf 2031680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1657385143260479568) (lf 3506485)) (node (node (lf 1333122667527872548) (lf 10201096216) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 136903761928345) (lf 688207) (lf 136903761928345) (lf 136903761928345)) (lf 8389615723) (lf 3195211)) (node (node (lf 1387137825643986964) (lf 1015836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181475939) (lf 1015894) (lf 7181475939) (lf 7181475939)) (lf 3227907) (lf 3318163)))))
set_option maxRecDepth 65536 in
private def p2375787 : Prog := (q (q (q (q (q (q (q (q (w 0x6ea0dcc2330371 0x89c0f043158316 0x89e00080ab02fe 0x74218bc23303d5) (w 0x89410941d18322 0x41c18dc1bd0633 0x40c0817e863b 0x5f4116819682ff)) (q (w 0x7320c0c0010022 0x8cc118431f8452 0x234191c1cb0643 0xc9e0c781f0864b) (w 0x332194c3150469 0x6240ce432b812a 0x15c00941898022 0x676074816480af))) (q (q (w 0x702196c327037d 0x8fc0e441c18322 0xcbe022808e8393 0x64e0c981f501a9) (w 0x3e2198c23f0479 0x8f2199c0e30092 0x8720e4c16d0392 0xc8410f421d8662)) (q (w 0x8c41198202847b 0x81a19bc0f9066b 0xc8c04742078412 0xce609081568647) (w 0x2ac0cb822d03bd 0x4840aa433b8022 0xbdc0ba82f282ab 0x8a4108433d85de)))) (q (q (q (w 0xcfe0dc81ca8423 0x6f20c5c18b0409 0x89411b4341831a 0x23c19f80808687) (w 0xd1e19f808e868b 0x5ba1a4c32d0199 0x77c055434b81de 0xd360a7816483bf)) (q (w 0x6fc0c781f1019d 0x7b611481ec831f 0xc6c03d434f846a 0x5340a7831b8212) (w 0xd4e01280cc86a3 0x58a1aac2290469 0x774055435782ba 0x8ac0ea417b82f6))) (q (q (w 0x4a0eec09b03ba 0x86c0e243598052 0x44044819b8336 0x7d611f81f4838b) (w 0x58a10dc0250101 0x58a11fc04f0646 0x8c41adc107029a 0x2f4052420f841e)) (q (w 0x15402b40a5823e 0x15e18f81a280ab 0x60e055818303c5 0xca0f1c0dd02b1) (w 0x13c01642318016 0xd7606f815a863f 0x3f20f0c1e10155 0x8a40d8435f817a))))) (q (q (q (q (w 0x79c11581948363 0x6340d941e78022 0x65e0cb8010831b 0x68a0c8c191034d) (w 0xd0c10941a38452 0x58c11e8144834f 0x8f61a780ca8427 0x32a0d9c3410365)) (q (w 0x384065434183d6 0x69e0d381068687 0xd0e1a1834f02c9 0x562107c233041d) (w 0x794055434f82ee 0xcb619680ca83cb 0x62c0fb436180fa 0x7ae0f580c68317))) (q (q (w 0x5e611581790001 0x5920b7c15d02dd 0x32a0ddc1bb06aa 0x1f20f8c20903e2) (w 0x52c1b041f78376 0x7ae11981ea8413 0x17a0ddc15d0375 0x66c00841b38366)) (q (w 0x2ae0ee80aa8337 0x7da0eec15d02c9 0x8ac0d441f7804e 0x31a0cac011032a) (w 0x8cc1a041a9812e 0x8ce11e81648457 0x21a0bec17d0001 0x1dc0bf40878336)))) (q (q (q (w 0x3a40fb419b80f2 0x2fe05a80be83ef 0x3ca002c005013d 0x24404d409f8172) (w 0x3ce0c380008137 0x42000c1850001 0x86409440118332 0x61611281da8253)) (q (w 0x7620c3c2250445 0x74c0da41998452 0x5f6116817c836b 0x20e9c22d03bd) (w 0x71c079400183fe 0x2dc049800481e7 0x24e0978292800b 0x60614582870301))) (q (q (w 0x3f2052c00b0149 0x2f411880a7018a 0x29e027800b023e 0x1f2062c1850349) (w 0x13401940fd804a 0x54c1a5404d800e 0x4f609e8114834b 0x7340cc81a3014d)) (q (w 0x432053c1cf040e 0x7d40cf41998242 0x71e18f80d5033f 0x73e04180850021) (w 0x42410a832706a5 0x76619f807a8213 0x41a0edc15305f9 0x23a07fc12b01fe)))))) (q (q (q (q (q (w 0x29e038804f014e 0x3fc085809903a5 0x2ec05c816a83bf 0x81e04880cc83ff) (w 0x2c606580b10199 0x86605a80b901f5 0x2b605780ad0191 0x2be05a80bb0285)) (q (w 0x5fc0cb813903c1 0x12c01940c982fa 0x5fc0e74033800e 0x78209cc07700f2) (w 0x79c05f42238336 0x3cc00e80cc83cf 0x4c4095810303ca 0x77c09881d2803b))) (q (q (w 0x4cc0b040f381fe 0x12c04740ff81ce 0x26a095c06f0207 0x1a419d41318016) (w 0x22c0af80e70082 0x4ac0b18167011e 0x1ac041808a83a7 0x1c40e9814083bf)) (q (w 0x79607780d483a7 0x1c4197422582a6 0x8d40f681a88453 0x8b607081a982ca) (w 0x58c118c32900f5 0x5aa194c12f00b6 0x58a0b5c15301de 0x74a197c319046e)))) (q (q (q (w 0xc540c381cb046a 0x16c10d81bd0372 0xc8c0b341d3825e 0x42602d81088647) (w 0x4240a8834900fd 0x67c016410980b6 0x94084419f81aa 0xd060dc80fc8213)) (q (w 0x9c047833f00f9 0x47c0a1434b8092 0x7440474143817a 0x2f407d420b8416) (w 0x62e0c580d281f7 0x5921aac22b0405 0xcdc0b24335866a 0xd0e0708342866f))) (q (q (w 0x57e096815f02c5 0xd8e04180850675 0x17a1a4c3490101 0xcba1b2c11b00b6) (w 0x42e02d810b06a2 0x4220e9c11b03a5 0xcb407e432f812e 0x9411e8025069a)) (q (w 0x66c00d807c847b 0x65c008817d065b 0x65e0cd807a82fb 0x56a0c5c18b01ed) (w 0xd4411643678242 0xd4608e805b012e 0x5940b180b303c1 0x78e0ba81e28167))))) (q (q (q (q (w 0x3e21b4c321035d 0xdb6027836b81c2 0x1f21b7c04f011d 0x2f407b401f803e) (w 0xdc6038808a81ef 0xcda09ec1210279 0x474197433781ca 0x55c06c8176865f)) (q (w 0xd5407c437382b6 0x3e40c9820086ab 0x64e074823281f3 0x8ce02480e306a9) (w 0x42a195c32b021d 0x38411e410b825e 0x15e02b802c86ab 0x602093c1270619))) (q (q (w 0x2ec0644181848e 0x8bc0fa82248177 0x326070815d02ca 0x896071802706c1) (w 0x5fa0cac19500a5 0x6d4030417f80b2 0xc841a6807c80c3 0x5d415d43758372)) (q (w 0x5d412643778586 0x37c050437984aa 0x46c08f82d686f7 0xdf408c829286fb) (w 0xdfe038829086fb 0x72a1c0c0710505 0x83e08d8371041e 0xdc21c1c1530549)))) (q (q (q (w 0xd6a0e4c15d0392 0x6f418a8319046a 0x14e0d5805286b7 0x5fa050c0d90141) (w 0x78200dc0b30036 0x82c07d40d982fe 0x59a07dc04f00e2 0x59a075c13301d6)) (q (w 0x1d404741678266 0x1d408141ab80a2 0x82e04a810e8207 0xe160a3814b0651) (w 0x7660a581d9011d 0xbfa1c3c13d05f5 0xcaa1c4c38502a6 0x9407e81bf064e))) (q (q (w 0xbec17681210296 0x54c17e81530712 0xe2608d81068657 0x4bc0838061042d) (w 0x1ea030c05b0292 0xa22083c14b0376 0x54c14741bb824a 0xd1c07e432b8656)) (q (w 0x41618c8104868f 0x1ea116c1470459 0x1c41a3431d863a 0x6c03e434785ea) (w 0x4b40e581b90642 0xb1411f836f03b2 0xd5403882df0496 0x51c0a5804f068e))))))) (q (q (q (q (q (q (w 0xc140fb82788037 0x51c0a5801b05de 0xa5c1aa828c83b3 0x7660ec8291068f) (w 0xc0200dc01b068d 0x18a1a3c291070a 0x81c0bd81d50262 0x57c098c02506a6)) (q (w 0x39c193818d046a 0x5ee0df81bd062a 0xb02103c01b056d 0x81c01283430036) (w 0x5d4182401b828e 0xe36195833c8717 0x49a1c5c38b0625 0xa64161837303a6))) (q (q (w 0xe2c1bc82cf05d6 0x5d40ec8376824f 0xcac00d838d024e 0xc406280a48037) (w 0x3ec17f800b01a2 0xb0414b82db009e 0xc600d832b0716 0x2960188355040d)) (q (w 0xbdc07e817b0479 0xb0c1948071023e 0x52c175829905ba 0xc400d832b028e) (w 0x3160cc83008037 0xa440a3814b0652 0xc4052801b02ea 0xc611682b28037)))) (q (q (q (w 0xb5a052c11302e1 0x34616d81bb070a 0xa64186800b00c1 0x55c08b832b0626) (w 0x342030c01b0672 0x6c0ab81250672 0x344052806081a3 0xbcc00dc01b02ae)) (q (w 0x4c408b811080c3 0x39c080807102be 0x8d40de818d0412 0xd4c04a8025062a) (w 0x52c07e81bf064e 0xc3c14a82e700c2 0xc22030c01b057e 0xc3c14a8061070a))) (q (q (w 0xd6c03d401b8036 0x51c19a835e80c3 0x34601e81c4814b 0x6c137815304c9) (w 0x25c08e831a81f7 0xbd418582db00b6 0x41a080c1490296 0xbec17680e100b6)) (q (w 0x54c17f828f05f2 0x16c1188164820f 0xc4c18682f701c2 0xce40838299060e) (w 0x41e0bb81470296 0xa3c1b3838505f5 0x3ec06e815305fe 0xd9c1864111820e))))) (q (q (q (q (w 0x44414c838b070a 0x41c07d80dd01ea 0x41c07d80dd02b2 0x3ec0ed831081f7) (w 0x7b410580c681f7 0x41e0708165046a 0x51c133826d04c6 0x37c1b341118036)) (q (w 0x9a2088c1110227 0x6c12c826d070a 0x446088835d023b 0x17a093c0710285) (w 0xe1416d4131823e 0xa5a0a1c28905ae 0x16405d41018202 0x7040c3807b024e))) (q (q (w 0x8ec11b804300a2 0x4cc0b280a50042 0xbc410980e10686 0xe14038824f0592) (w 0x10e05e81470296 0x10c149822d0519 0xd1c080814306fa 0x4440cc80438202)) (q (w 0x3e007801280a3 0xadc0a381070581 0x37c01882c080f7 0x1ec15e82b702b6) (w 0x14415d801b04ba 0x48409280428037 0x8b415b40318036 0xaec15e82b30582)))) (q (q (q (w 0x6c09081250062 0x4740ba83388037 0x6e07d801b03c6 0xc3c17981f704f9) (w 0x6e00d81470296 0x8ca018c1a702c5 0xe0c1574043804e 0x57419b40518036)) (q (w 0x9f4024830f00f7 0xafc18882fd01de 0xd441c340a58606 0xc3205dc2d305da) (w 0x3bc02140fb827a 0xa3c14682710087 0xbd4021827e8203 0x12403d404385fe))) (q (q (w 0x2ec07780c904ee 0xdec06f81010086 0x16c04b83488087 0x2ee0ae819280f7) (w 0x9c03d813d0601 0xa4416a82ef04f2 0x10e1bd80df0086 0xa04013807b01f5)) (q (w 0x10c14c82dd05ee 0x3da021c37b01be 0x38c06581ed040a 0xacc13a80ef004e) (w 0xb0c15c82bb056e 0x3e2021c0df0086 0x9cc077804901c6 0xa6c15782a50546)))))) (q (q (q (q (q (w 0x10e0528043054e 0x4203dc17f032d 0x73a052c03f008e 0x53c1a140f780de) (w 0xbf207cc027044a 0xa9207dc30f0192 0x3dc047410183ca 0x2960ef80a5011a)) (q (w 0x7e03d8079003d 0x3ec17940a5814a 0x7440e080a481ef 0x3de07b830281f7) (w 0x41e0a7814d0639 0x10e07b8043069d 0xccc037806b01a1 0x72c101808f011a))) (q (q (w 0x38c01380490456 0xc1c17582550502 0xbdc15782990586 0x53408240438086) (w 0xc940ee406b83de 0x346092835c80df 0x12071c02106c1 0x38a002c0d703ae)) (q (w 0xd5418740d780f2 0xbcc021830304d6 0x7340d1831e81c7 0x3de0278025011a) (w 0x99c13680c904c9 0x3de02180f70193 0xb1c17181d30189 0x3241828291049a)))) (q (q (q (w 0x31607180f70086 0x71a064c0430191 0xd5401282ff01de 0x57c19d40e38192) (w 0xc54025823501fe 0x574012821b068a 0x6e4111807c81ef 0x72c095833a820b)) (q (w 0x94099812d020a 0x704095817c820b 0x4141ab823b03a2 0xdfc07bc0f700b2) (w 0x93416382e30522 0x20c07180c9060a 0x2ca062c0c5010a 0x4b40dc8321032e))) (q (q (w 0x3261b7823f0396 0x92c06480710519 0x3260ae82df058a 0xc84059832d02fd) (w 0x8fc0e5812d0372 0x324146807106de 0x57416f82c50496 0x10c13182ef05ea)) (q (w 0x69415c40b3818a 0x384115824102ba 0x5ac15c40c5804a 0x92415a80868193) (w 0x9411581a1009a 0x1a4064404d84ba 0x3c401c836a810f 0x904043804c8193))))) (q (q (q (q (w 0x32412e80250456 0x8ac101815d018a 0x9415d82c101c2 0xadc142804304ba) (w 0x3bc152404d8166 0x402043c2ad06da 0x96c043820103ea 0xa9c0b4804d0086)) (q (w 0x4a026c169009a 0x2ec1394087801a 0x2ee06e83668167 0x57407d823b0339) (w 0x23c0428194818b 0x32603881df06e2 0x2be0ff821d015d 0x2e003800b03cd))) (q (q (w 0x1c4041808501ed 0x4ac09c80fc81c7 0x66c07e40ef8382 0x32e07680ca81e3) (w 0x21c01b80190165 0x96c06e802900aa 0x57c1b14019809a 0x31406481cb0642)) (q (w 0x97c0628256806f 0xb2408d810a80ab 0x4cc19140878122 0x31401b819501ce) (w 0xa40098015010e 0x1c407a80550176 0x13400c80850106 0xc840ce82448033)))) (q (q (q (w 0x93c08d8063035e 0x6400182430176 0x66038815d009a 0xd5c097819904f5) (w 0x22c0e58321033a 0x6600c807102ba 0xa0c138819b03ed 0xa40098015039e)) (q (w 0x56143824702ba 0x72c045806d0301 0x1dc03c8047007e 0x3a40fb806f06ea) (w 0x65201bc15d004e 0x23409d803b00ea 0x7440b6816f0116 0x574117823b0662))) (q (q (w 0xd5c05d8092807f 0x541418037007e 0x3d400c824704b2 0x2ec1724015809a) (w 0x98403880af0236 0x57402680150516 0xac056800a802b 0x46c10980630006)) (q (w 0x7b40da80850106 0x8ec0e8808f046a 0x4bc038815d02c6 0xd9c050813c8007) (w 0xc0b482a90017 0x6600a804d01ea 0xd5c09781990551 0x1c404581cb0642)))))))) (q (q (q (q (q (q (q (w 0x93c07140198032 0x5a4001800b010e 0x93c06c400381ea 0x1e402d8199010e) (w 0xc8407e821b01fe 0xdc409b81cb0372 0x13400c80030392 0xb92001c01502ba)) (q (w 0x2bc08b811b021a 0xe0ae80710006 0x1dc03c81030301 0x8ec0e881c101fa) (w 0x214041809306ae 0x1dc0be40198332 0x3f409d80410096 0x7440e0816d011a))) (q (q (w 0xd5c117823b0662 0xa1c123815d0126 0xa0c00c800b0516 0x1340b480150006) (w 0x560e880ee8007 0x9fa00cc0030559 0x6c40dc81cd014a 0x2ec1858365035e)) (q (w 0x1c417482cd04a6 0xa5c1368019009a 0x2c4065402b8006 0x8a40c481fb03e6) (w 0x20c01280f50256 0xb3400a804d010a 0x73a00ac25305d2 0x6e40d180f10066)))) (q (q (q (w 0x94c00a81cb039a 0xa5c01282e9059a 0x5600c802b0006 0x16c1b8833f0435) (w 0x6400a800b0616 0x5a400182970056 0x2e1558003809a 0x94417380c504f9)) (q (w 0xc14a80030596 0x2e001830f0016 0x5603a8047011d 0x66010807900f9) (w 0x2a010c05b041d 0x98a005c16900a2 0xae12d801b0006 0x4bc1b2836906ad))) (q (q (w 0x2c151403380e2 0xbd4019828c806f 0xbc201fc01b0006 0x5a4021803f0176) (w 0xac01b801b0006 0xfe00582f28057 0x6c001803305e1 0x6c00182f5051a)) (q (w 0xe01f8199006e 0x8e01180570119 0x59a019c0270101 0xe40cf403781ce) (w 0x1060ba8172807f 0xf401f40438556 0x8f4074827c807b 0x7aa01fc0410086))))) (q (q (q (q (w 0x4cc097812d0156 0xdbc19180a70396 0xa7415083810506 0xfc15380e1009e) (w 0x8f407482788083 0xfe01f804106aa 0xabc11e80e90501 0xab4020c003007e)) (q (w 0x11e02082fe8087 0x5ca025c041061d 0x104001804d8716 0x66c1a040518096) (w 0x2240d581c30396 0xba41298003038a 0x17202ac041059a 0x75400e809b014e))) (q (q (w 0x40bc8129035a 0x53c0a88077044e 0x6407e80cd0162 0x72c0e881b9062e) (w 0x1a40328345011e 0xba4129805100aa 0x10400d803d059a 0x60218025008e)) (q (w 0xc000804f0099 0xc4a000c0410096 0xc000801d8082 0xf601f827e8003) (w 0xf402280010045 0x4001801c8003 0x5840a683888003 0x240398062803b)))) (q (q (q (w 0x41c0a880308013 0x4bc010402380c2 0x1c4024808e8043 0x8e410a801c8063) (w 0x6a403580c6803b 0x464097809701c2 0xfe090810e807b 0x10601380e906c1)) (q (w 0x64a021c12502b5 0x1060138041029e 0x11609e837b06cd 0x2e177800b0575) (w 0x17c020817f00a5 0x44c16a811f0012 0x641b280390602 0x7040da8371011e))) (q (q (w 0xa44163824d03a2 0x99c18282a706fe 0xc0c17782bb0002 0xe404f80d48013) (w 0xb540bf81308083 0x6e40d881130032 0x840e581cd0602 0xdfc148824d06e2)) (q (w 0x57c0f0800104ce 0xa9c004823b006e 0xbbc15d83050606 0x1ea010c2c705c6) (w 0x23c0e581b90032 0x60c0fe80210082 0x8ec01b815f03c2 0x93417c800903f2)))))) (q (q (q (q (q (w 0x2c14882e3058e 0xa9c00d82ef06fe 0x8a004c2bb060a 0x2e097811b00b6) (w 0x5d417580030569 0x3840c5402185ce 0x37416f82e10012 0x8e05c80b7016a)) (q (w 0x80410c804f0569 0x86010800903ea 0x8c1b3800b05c9 0x8e174828b0036) (w 0x494168832f05bd 0xce4172802304c2 0x34a020c1570516 0x2e405b82e10042))) (q (q (w 0x6c01182610082 0x8e0ba80088043 0x22020c0dd0011 0x36c00440478182) (w 0x12e07a80c28013 0xa8200ec12f0039 0xba010c2e70042 0x712003c191000e)) (q (w 0x84008402f8042 0x13601081e08023 0x89a027c02101e5 0x7c400e40218042) (w 0x76070802500b6 0x146020802302b1 0x3ac00f815f0099 0x10e021829e803f)))) (q (q (q (w 0x14e14d8003055d 0xf4151405580a2 0xaa402182ad00aa 0xa6c00082a280ab) (w 0x176090811480af 0x10e14f80df0085 0xab202ac15500a9 0xa8c19c82a9007a)) (q (w 0x96c02180550082 0x27402e404180ae 0x47c09380a3026a 0x61401e82a9017a) (w 0x38406381ef030e 0x15c12d8043055a 0xa0c02080230536 0xf401f82a880ab))) (q (q (w 0x8c02b825b0086 0x15404a8041055a 0xaac01fc0530546 0xc3400182bc8083) (w 0x514033813e8087 0xd341a5803e80a7 0x23c0e5832101ca 0x97403882630092)) (q (w 0xc8400f404984b2 0x9b40248256803f 0xee01d80d48093 0x9ec138800b04fd) (w 0x15613e803f0332 0xdc0af807b0099 0x6e400f40198032 0xde00582ae803f))))) (q (q (q (q (w 0x72c114804504dd 0xb3c12a82c3003e 0xc4401b830d055e 0x6201bc2810626) (w 0xdc14c40198642 0x10e0228042806f 0xfc001800b0509 0xc16080370086)) (q (w 0xc15f4043806e 0xbd4005828c808b 0x2e179803f05e2 0x7e018801f0395) (w 0xa8c14682f500aa 0xda018c2c50496 0xce4005404d80a2 0xbcc0018031067a))) (q (q (w 0x62000c0010007 0x4024400b8372 0x6401183388033 0x66000802b006e) (w 0x64000802b0099 0xd402580168047 0xd64089800d06ce 0xada006c0230032)) (q (w 0x14402140038006 0xc640278004802f 0x6c0db81bd03ea 0x16197805b0236) (w 0x14c008803b0059 0x6440038221017e 0x83410b821103ea 0x5440cd838903d2)))) (q (q (q (w 0x42404c800500fe 0x46c00d82b10492 0x74197802500b6 0xb0415c82850536) (w 0x1409782c0800b 0x1400b825c800b 0xf406882b2800f 0xb04003800504ba)) (q (w 0x140cc82bc800b 0x1e15f80058006 0xc24000801704d1 0x93c00f4011857a) (w 0x1540088293057a 0x4616482a90616 0x4200cc0710365 0x16c01980190236))) (q (q (w 0x1c02a80410022 0x5c12c40078006 0xa5400382850002 0x3e402a4011800e) (w 0x4414b803f002f 0xe0018007052a 0x3400140078246 0x9ac00082be8007)) (q (w 0xe00180048003 0xc3c020801705e5 0x7b411a834c800b 0x3a40c780cf00fa) (w 0x2a404a8055004e 0xa40078013008e 0x24003830f0082 0x61798001000a))))))) (q (w 0x4cc02c80d70041 0x1a40a0805f025a 0x1540748015005e 0x87c04783710072) (w 0x1c400581cb035e 0x94402282bf023e 0x10414a82f30596 0xc00082d9061e))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2375787 : (runProg 5 (evenMask 217) (s2375787,get4 s2375787 0) p2375787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h106 h107 h123 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u109 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u106 106) u107 107)
  have u45 := (R u109 Z2276 109)
  have u111 := (R u109 (R u105 (R u101 Z2313 101) 105) 109)
  have u77 := (R u109 (R u105 (R u101 Z2320 101) 105) 109)
  have u94 := (R (R (R u93 (R (R Z1496 u77 77) u89 89) 93) u95 95) u125 125)
  have u85 := (R (R (R u93 (R (R Z1499 u77 77) u89 89) 93) u95 95) u125 125)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u81 := (R u85 (R u83 (R u65 Z849 65) 83) 85)
  have u21 := (R u85 Z1023 85)
  have u87 := (R u85 (R u83 (R u71 Z1167 71) 83) 85)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have u115 := (R (R (R u83 (R (R Z966 u67 67) u81 81) 83) u84 84) u87 87)
  have u86 := (R (R (R u85 (R (R Z1072 u69 69) u81 81) 85) u87 87) u117 117)
  have u88 := (R u94 (R u86 (R u85 Z1104 85) 86) 94)
  have u82 := (R u94 (R u86 (R u85 Z1107 85) 86) 94)
  have u70 := (R u94 (R u86 (R u85 Z1110 85) 86) 94)
  have u118 := (R u94 (R u86 (R u85 Z1111 85) 86) 94)
  have u96 := (R u94 (R u93 (R u86 Z1528 86) 93) 94)
  have u90 := (R u94 (R u93 (R u86 Z1531 86) 93) 94)
  have u78 := (R u94 (R u93 (R u86 Z1534 86) 93) 94)
  have u126 := (R u94 (R u93 (R u86 Z1535 86) 93) 94)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2375787 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3758,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z3979 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2541,Z4147,Z2541,Z2541⟩,Z3322⟩,⟨⟨Z450,Z3828,Z450,Z450⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R Z4023 u90 90),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩,(R u115 Z2675 115),Z3433⟩,⟨⟨Z764,Z3882,Z764,Z764⟩,⟨Z2055,(R (R Z4077 u96 96) u126 126),Z2055,Z2055⟩,(R (R u56 Z2881 56) u64 64),Z3570⟩,⟨⟨(R (R Z994 u19 19) u28 28),Z3949,(R (R Z994 u19 19) u28 28),(R (R Z994 u19 19) u28 28)⟩,⟨Z2341,(R Z4116 u107 107),Z2341,Z2341⟩,(R (R Z3179 u58 58) u64 64),Z3665⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z3987 u84 84),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R Z2565 u58 58),(R Z4155 u60 60),(R Z2565 u58 58),(R Z2565 u58 58)⟩,Z3328⟩,⟨⟨(R u91 (R u75 Z525 75) 91),Z3861,(R u91 (R u75 Z525 75) 91),(R u91 (R u75 Z525 75) 91)⟩,⟨Z1870,(R Z4028 u90 90),Z1870,Z1870⟩,(R Z2722 u21 21),Z3469⟩,⟨⟨Z774,(R Z3909 u96 96),Z774,Z774⟩,⟨(R (R Z2139 u41 41) u44 44),Z4091,(R (R Z2139 u41 41) u44 44),(R (R Z2139 u41 41) u44 44)⟩,(R u57 Z2920 57),Z3614⟩,⟨⟨(R u7 Z1149 7),Z3954,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2348,(R Z4128 u126 126),Z2348,Z2348⟩,Z3211,Z3691⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3778,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3992 u84 84),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z4166 u60 60),(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,Z3339⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z3874,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R u37 Z1910 37),(R Z4065 u96 96),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u56 Z2765 56),Z3510⟩,⟨⟨Z778,(R Z3933 u60 60),Z778,Z778⟩,⟨Z2187,Z4103,Z2187,Z2187⟩,(R u57 Z2927 57),Z3619⟩,⟨⟨(R u56 Z1200 56),(R (R Z3960 u78 78) u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2392,(R Z4134 u106 106),Z2392,Z2392⟩,(R (R (R Z3259 u95 95) u123 123) u125 125),Z3713⟩⟩,⟨⟨⟨Z440,Z3809,Z440,Z440⟩,⟨Z1729,(R Z3998 u84 84),Z1729,Z1729⟩,(R u56 Z2659 56),Z3385⟩,⟨⟨(R u7 Z713 7),Z3878,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R (R Z4071 u96 96) u107 107),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u56 Z2810 56),Z3564⟩,⟨⟨Z866,(R Z3940 u84 84),Z866,Z866⟩,⟨Z2266,(R Z4111 u60 60),Z2266,Z2266⟩,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3654⟩,⟨⟨(R u57 Z1245 57),(R Z3973 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z4140 u107 107),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3317,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1562,(R (R Z3981 u84 84) u90 90),Z1562,Z1562⟩,⟨Z2560,(R Z4150 u60 60),Z2560,Z2560⟩,Z3324⟩,⟨⟨Z453,Z3829,Z453,Z453⟩,⟨(R Z1839 u44 44),(R (R Z4025 u90 90) u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u115 Z2676 115),Z3434⟩,⟨⟨Z768,Z3895,Z768,Z768⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z4078 u96 96),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,(R (R u56 Z2884 56) u64 64),Z3609⟩,⟨⟨(R (R Z995 u19 19) u28 28),(R Z3951 u106 106),(R (R Z995 u19 19) u28 28),(R (R Z995 u19 19) u28 28)⟩,⟨Z2342,Z4118,Z2342,Z2342⟩,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3666⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3988 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2567 u58 58),(R Z4156 u126 126),(R Z2567 u58 58),(R Z2567 u58 58)⟩,Z3333⟩,⟨⟨Z557,Z3866,Z557,Z557⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u45 45),(R (R Z4031 u60 60) u90 90),(R (R u37 (R Z1888 u5 5) 37) u45 45),(R (R u37 (R Z1888 u5 5) 37) u45 45)⟩,(R u56 Z2754 56),Z3471⟩,⟨⟨Z775,(R Z3921 u106 106),Z775,Z775⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z4097 u60 60),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,(R u57 Z2922 57),Z3615⟩,⟨⟨Z1187,(R Z3957 u60 60),Z1187,Z1187⟩,⟨Z2349,Z4130,Z2349,Z2349⟩,(R Z3232 u64 64),Z3708⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),Z3780,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3993 u84 84),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u115 (R u83 Z2627 83) 115),(R Z4167 u126 126),(R u115 (R u83 Z2627 83) 115),(R u115 (R u83 Z2627 83) 115)⟩,Z3341⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3875,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u37 Z1913 37),(R Z4067 u96 96),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u56 Z2767 56),Z3512⟩,⟨⟨Z780,(R Z3935 u126 126),Z780,Z780⟩,⟨(R (R Z2191 u41 41) u44 44),(R Z4106 u107 107),(R (R Z2191 u41 41) u44 44),(R (R Z2191 u41 41) u44 44)⟩,(R u57 Z3011 57),Z3620⟩,⟨⟨(R u56 Z1201 56),(R (R Z3962 u78 78) u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2406 u45 45),(R (R Z4137 u60 60) u106 106),(R Z2406 u45 45),(R Z2406 u45 45)⟩,(R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125),Z3715⟩⟩,⟨⟨⟨Z443,Z3823,Z443,Z443⟩,⟨(R Z1735 u2 2),(R (R Z4019 u90 90) u96 96),(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u56 Z2660 56),Z3386⟩,⟨⟨(R u7 Z714 7),Z3879,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z4072 u96 96),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u56 Z2815 56),Z3566⟩,⟨⟨Z879,(R Z3942 u90 90),Z879,Z879⟩,⟨Z2267,(R Z4112 u126 126),Z2267,Z2267⟩,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3656⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z3974 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z4141 u107 107),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3318,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1563,(R (R Z3984 u84 84) u96 96),Z1563,Z1563⟩,⟨(R Z2562 u58 58),(R Z4151 u126 126),(R Z2562 u58 58),(R Z2562 u58 58)⟩,Z3325⟩,⟨⟨Z456,Z3830,Z456,Z456⟩,⟨(R Z1843 u44 44),(R (R Z4026 u90 90) u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u115 Z2681 115),Z3436⟩,⟨⟨Z770,(R Z3897 u78 78),Z770,Z770⟩,⟨Z2135,(R Z4085 u106 106),Z2135,Z2135⟩,(R (R u56 Z2885 56) u64 64),Z3610⟩,⟨⟨(R u7 Z1137 7),(R Z3952 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2345,Z4120,Z2345,Z2345⟩,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3670⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3775,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3990 u84 84) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2589 u82 82) u113 113) u118 118) u122 122),Z4157,(R (R (R (R Z2589 u82 82) u113 113) u118 118) u122 122),(R (R (R (R Z2589 u82 82) u113 113) u118 118) u122 122)⟩,Z3335⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z3868,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R u37 Z1906 37),(R (R Z4032 u90 90) u126 126),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u56 Z2755 56),Z3495⟩,⟨⟨Z776,Z3925,Z776,Z776⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z4099 u126 126),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,(R u57 Z2923 57),Z3616⟩,⟨⟨(R u56 Z1191 56),(R Z3958 u126 126),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2353 u45 45),(R (R Z4132 u106 106) u107 107),(R Z2353 u45 45),(R Z2353 u45 45)⟩,(R Z3233 u64 64),Z3710⟩⟩,⟨⟨⟨Z334,Z3782,Z334,Z334⟩,⟨Z1712,(R (R Z3996 u60 60) u84 84),Z1712,Z1712⟩,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3382⟩,⟨⟨(R u75 Z579 75),Z3876,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z4068 u96 96),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2806,Z3515⟩,⟨⟨Z791,Z3937,Z791,Z791⟩,⟨(R (R (R Z2193 u11 11) u41 41) u44 44),Z4107,(R (R (R Z2193 u11 11) u41 41) u44 44),(R (R (R Z2193 u11 11) u41 41) u44 44)⟩,(R (R Z3099 u122 122) u123 123),Z3632⟩,⟨⟨(R u56 Z1202 56),(R (R Z3965 u78 78) u96 96),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2435,(R (R Z4138 u106 106) u126 126),Z2435,Z2435⟩,Z3296,Z3716⟩⟩,⟨⟨⟨Z444,Z3826,Z444,Z444⟩,⟨Z1765,(R Z4020 u90 90),Z1765,Z1765⟩,Z2663,Z3390⟩,⟨⟨(R u7 Z725 7),Z3880,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u56 Z2028 56),(R Z4073 u96 96),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R (R (R (R Z2856 u87 87) u103 103) u117 117) u120 120),Z3568⟩,⟨⟨(R (R Z887 u2 2) u22 22),(R Z3945 u96 96),(R (R Z887 u2 2) u22 22),(R (R Z887 u2 2) u22 22)⟩,⟨Z2268,Z4113,Z2268,Z2268⟩,(R u57 Z3106 57),Z3661⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z3977 u60 60) u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z4144 u60 60) u107 107),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3319,Z3754⟩⟩⟩,⟨⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z3985 u84 84),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2563 u58 58),Z4152,(R Z2563 u58 58),(R Z2563 u58 58)⟩,Z3327⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R Z1844 u44 44),(R Z4027 u90 90),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2687,Z3439⟩,⟨⟨Z772,(R Z3899 u84 84),Z772,Z772⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),Z4089,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,(R u57 Z2919 57),Z3613⟩,⟨⟨(R u7 Z1139 7),Z3953,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2346,(R Z4126 u60 60),Z2346,Z2346⟩,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3689⟩⟩,⟨⟨⟨Z185,Z3776,Z185,Z185⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3991 u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2591 u82 82) u113 113) u122 122),(R (R Z4165 u60 60) u126 126),(R (R (R Z2591 u82 82) u113 113) u122 122),(R (R (R Z2591 u82 82) u113 113) u122 122)⟩,Z3337⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z3873,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨(R u37 Z1907 37),(R Z4033 u90 90),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u56 Z2764 56),Z3509⟩,⟨⟨Z777,Z3927,Z777,Z777⟩,⟨(R (R Z2142 u41 41) u58 58),Z4101,(R (R Z2142 u41 41) u58 58),(R (R Z2142 u41 41) u58 58)⟩,(R u57 Z2925 57),Z3618⟩,⟨⟨Z1199,Z3959,Z1199,Z1199⟩,⟨Z2388,(R Z4133 u106 106),Z2388,Z2388⟩,(R Z3234 u64 64),Z3712⟩⟩,⟨⟨⟨(R (R Z386 u70 70) u88 88),Z3783,(R (R Z386 u70 70) u88 88),(R (R Z386 u70 70) u88 88)⟩,⟨Z1726,(R (R Z3997 u84 84) u126 126),Z1726,Z1726⟩,Z2647,Z3384⟩,⟨⟨(R Z598 u92 92),Z3877,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R Z4070 u96 96) u106 106),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u56 Z2808 56),Z3563⟩,⟨⟨Z802,(R Z3939 u78 78),Z802,Z802⟩,⟨(R (R (R Z2194 u11 11) u41 41) u44 44),Z4108,(R (R (R Z2194 u11 11) u41 41) u44 44),(R (R (R Z2194 u11 11) u41 41) u44 44)⟩,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3644⟩,⟨⟨(R u57 Z1244 57),(R (R Z3971 u78 78) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z4139 u106 106),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R (R (R Z3314 u96 96) u120 120) u126 126),Z3719⟩⟩,⟨⟨⟨Z446,Z3827,Z446,Z446⟩,⟨(R Z1788 u51 51),(R Z4022 u90 90),(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u56 Z2666 56),Z3432⟩,⟨⟨Z761,Z3881,Z761,Z761⟩,⟨Z2033,(R (R Z4076 u60 60) u96 96),Z2033,Z2033⟩,(R (R u56 Z2880 56) u64 64),Z3569⟩,⟨⟨(R (R Z992 u19 19) u28 28),Z3946,(R (R Z992 u19 19) u28 28),(R (R Z992 u19 19) u28 28)⟩,⟨Z2269,(R Z4114 u106 106),Z2269,Z2269⟩,(R u57 Z3110 57),Z3663⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R (R Z3978 u78 78) u126 126),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2493 57),(R (R Z4145 u107 107) u126 126),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3321,Z3756⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2375787 ok2375787)
