import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2306869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293443) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 16913399932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084410014100092207262) (lf 139103053766861)) (node (node (lf 1433745) (lf 3277149) (lf 1433745) (lf 1433745)) (lf 7315267629) (lf 113263053914246) (lf 9445746397716005191888)) (node (node (lf 819742003734659206) (lf 15033171975) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282388643) (lf 14966972619) (lf 139104127639757)) (node (node (lf 14832607389) (lf 17047027838) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 51682550005782) (lf 16443547861))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (lf 3691372583) (lf 106115557105825) (lf 6510338139)) (node (node (lf 1450129) (lf 1089553) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 119309428007061) (lf 12214255633) (lf 119309428007061) (lf 119309428007061)) (lf 34638307581975) (lf 8265082710607389065360) (lf 69826438324303)) (node (node (lf 14966595743) (lf 123157785346106) (lf 14966595743) (lf 14966595743)) (lf 8389107741) (lf 123159866671304) (lf 139104664527069))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (lf 828759099802173604) (lf 6644359235) (lf 123710025195727)) (node (node (lf 12013756563) (lf 14630469637) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 6241755211) (lf 7449894983)) (node (node (lf 102815008792731) (lf 15704342545) (lf 102815008792731) (lf 102815008792731)) (lf 4362543159) (lf 14698569923) (lf 141303419363565)) (node (node (lf 87046201075363972919820304) (lf 14631370842) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356244527) (lf 122610245001371) (lf 141304358953151))) (node (node (node (lf 1417361) (lf 3277117) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 125907571876035) (lf 436900847076180000)) (node (node (lf 954848892909928580) (lf 1105937) (lf 954848892909928580) (lf 954848892909928580)) (lf 132504104607917) (lf 15906480325) (lf 1071986469458690250)) (node (node (lf 6241361947) (lf 15302066200) (lf 6241361947) (lf 6241361947)) (lf 34638576115739) (lf 134705007206597) (lf 811059)) (node (node (lf 2617548835) (lf 128657491050586) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 53332555767885) (lf 141304358904033)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 35738356260897) (lf 123709890928797)) (node (node (lf 1695879) (lf 3195245) (lf 1695879) (lf 1695879)) (lf 3984766962290204688420) (lf 119311039013061) (lf 9445746397715736690848)) (node (node (lf 3246879172297385738248) (lf 15704342535) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 837769598262853778) (lf 16040845519) (lf 132507057823917)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 5973385241) (lf 2072701))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (lf 100617059377319) (lf 7121298999747529801888) (lf 8523620447)) (node (node (lf 3422724115) (lf 1376261) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 120410282221763) (lf 125909316706469)) (node (node (lf 7969822190145161576596) (lf 12885426193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135801968320663) (lf 696403) (lf 140203907735787)) (node (node (lf 12819095703) (lf 138550948364346) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 1794139) (lf 1153060609204256956))) (node (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 828759099802157192) (lf 15235326147) (lf 140202833862815)) (node (node (lf 1677893651) (lf 1867781) (lf 1677893651) (lf 1677893651)) (lf 16040583343) (lf 7315529805) (lf 1925227)) (node (node (lf 120409073885339) (lf 16912449553) (lf 120409073885339) (lf 120409073885339)) (lf 466969) (lf 51132995624981) (lf 141303419363505)) (node (node (lf 123705863954585) (lf 1966280) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 990912328639266970) (lf 140204310388959))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (lf 129205167055019) (lf 117111747322053) (lf 141302345490653)) (node (node (lf 2080579607) (lf 1376391) (lf 2080579607) (lf 2080579607)) (lf 8855301943827363070096) (lf 5436465223) (lf 1071985919098699946)) (node (node (lf 4093878293) (lf 139648178307096) (lf 4093878293) (lf 4093878293)) (lf 279256166205571098) (lf 8117540287063797563540) (lf 2007267)) (node (node (lf 3422871587) (lf 15302656096) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 68725987057693) (lf 141304224686273)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (lf 774711505958748292) (lf 292766964886405152) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 936859236700815496) (lf 811075)) (node (node (lf 88520954929289) (lf 16912449543) (lf 88520954929289) (lf 88520954929289)) (lf 32989107339300) (lf 114912858317001) (lf 139104127590573)) (node (node (lf 4228112411) (lf 128655075131446) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 6510288981) (lf 8389361724))) (node (node (node (lf 1105927) (lf 3227927) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 9445602264933327044768) (lf 6376087631)) (node (node (lf 3025491222364862709779) (lf 12482723845) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 129206509461699) (lf 1062975421309026468)) (node (node (lf 1269787) (lf 14227767313) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 745555) (lf 140203907735727)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 423388948615282714) (lf 2089087))) (node (node (node (lf 368657) (lf 3162411) (lf 368657) (lf 368657)) (lf 58826892337187) (lf 14161633475) (lf 1008928926708908190)) (node (node (lf 5704458261) (lf 1966085) (lf 5704458261) (lf 5704458261)) (lf 1369121227842879504) (lf 14027432139) (lf 495455339820105770)) (node (node (lf 120409073868947) (lf 11275534360) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 414379549934518292) (lf 132507057660081)) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148527) (lf 53332555817037) (lf 1153061708850118878))) (node (node (node (lf 918828892453732484) (lf 3342661) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053944579064430763) (lf 7822338331541218279556) (lf 141302345490593)) (node (node (lf 84022336846697872777953286) (lf 12885426183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 417827) (lf 6375989319) (lf 1639370194860736556)) (node (node (lf 10537361557) (lf 1638568) (lf 10537361557) (lf 10537361557)) (lf 103916399648939) (lf 9003002018649834291348) (lf 2023635)) (node (node (lf 11208532131) (lf 139653010145376) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 105181121531399715726917660) (lf 1157564758318907584)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 141300197744825) (lf 9298167940976811278492)) (node (node (lf 401425) (lf 1089543) (lf 401425) (lf 401425)) (lf 12684992677) (lf 1663051) (lf 15772459235)) (node (node (lf 119309428007063) (lf 10200743953) (lf 119309428007063) (lf 119309428007063)) (lf 32989107224596) (lf 123709085556937) (lf 9298240007367613317292)) (node (node (lf 6375858207) (lf 105565599039546) (lf 6375858207) (lf 6375858207)) (lf 8389140541) (lf 123709622493385) (lf 141304224719069))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (lf 101716705222823) (lf 5033730115) (lf 69825364451359)) (node (node (lf 14161191059) (lf 1638405) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 1053955576194228418) (lf 811079)) (node (node (lf 10404224882845128286226) (lf 15033171985) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543159) (lf 6107586579) (lf 1144046262788374702)) (node (node (lf 53330676293661) (lf 16107700288) (lf 53330676293661) (lf 53330676293661)) (lf 1135011022429847708) (lf 122610379350171) (lf 8523595838))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (lf 10994736874783114616866) (lf 46734412128323) (lf 1144036915530023070)) (node (node (lf 117108257235091) (lf 17046683653) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 14027432133) (lf 131407546245291)) (node (node (lf 1286173) (lf 13423018008) (lf 1286173) (lf 1286173)) (lf 101717040758936) (lf 121510599237781) (lf 9445818464107209818288)) (node (node (lf 8265006124671624773776) (lf 138552693194836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705567) (lf 68725718605909) (lf 1148553160883421374))) (node (node (node (lf 647199) (lf 3211601) (lf 647199) (lf 647199)) (lf 3288703019) (lf 581699) (lf 141302345474209)) (node (node (lf 100615985488019) (lf 14227767303) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 14027448519) (lf 132507057873069)) (node (node (lf 12684894365) (lf 1867944) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 51682952757318) (lf 1728691)) (node (node (lf 11476983971) (lf 17047519358) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 123709890977949) (lf 3195139))))) (node (node (node (node (node (lf 286727) (lf 3326211) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 17047617662) (lf 1351717) (lf 1351717)) (lf 9371810785588483047582) (lf 139103053766813)) (node (node (lf 1695889) (lf 3162463) (lf 1695889) (lf 1695889)) (lf 4094009381) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 1253401) (lf 15033491552) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 16040714443) (lf 139104127639725)) (node (node (lf 8117414157133615939732) (lf 102266795671606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 1777753) (lf 138554908639444))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (lf 10846928735012479320070) (lf 141300197728433) (lf 69825498701915)) (node (node (lf 1712273) (lf 1187973) (lf 1712273) (lf 1712273)) (lf 3288719403) (lf 12175328513094859710530) (lf 1053967672365564066)) (node (node (lf 119309428072601) (lf 12215001142) (lf 119309428072601) (lf 119309428072601)) (lf 279253966913945638) (lf 8855378520966094717072) (lf 69826438324271)) (node (node (lf 10671579287) (lf 15302344762) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 123159866671256) (lf 139104664527037))) (node (node (node (lf 1122313) (lf 3326241) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 13356277955) (lf 140202833862875)) (node (node (lf 14161240211) (lf 14630821978) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 7315497035) (lf 7449894951)) (node (node (lf 120407194837147) (lf 15704662122) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 14698569875) (lf 132507192107217)) (node (node (lf 88521357631641) (lf 15034024032) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244511) (lf 999920078253867210) (lf 141304358887647))) (node (node (node (lf 1679505) (lf 3162431) (lf 1679505) (lf 1679505)) (lf 129205167038635) (lf 117111747289283) (lf 436900846807679008)) (node (node (lf 1237015) (lf 1187975) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 15906611405) (lf 1071986469458690218)) (node (node (lf 2214830101) (lf 128653061865496) (lf 2214830101) (lf 2214830101)) (lf 2287666513556575436826) (lf 121510330671253) (lf 679987)) (node (node (lf 2885984291) (lf 16107913306) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 68725987057749) (lf 141304358904001)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 292768064666533936) (lf 139103322218701)) (node (node (lf 1433759) (lf 3342701) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 114912455598217) (lf 9445746396616225063072)) (node (node (lf 3246879176145877778440) (lf 15704580202) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3825623061) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 4228128799) (lf 119858981978166) (lf 4228128799) (lf 4228128799)) (lf 68723839311931) (lf 794713) (lf 68726792364093))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (lf 100617059360931) (lf 9445602264933595545776) (lf 6510338079)) (node (node (lf 5570207763) (lf 1376389) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 12886089792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7010591510958326464662) (lf 6107603027) (lf 132507192090831)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 52233044189259) (lf 1153060609204125884))) (node (node (node (lf 7379382255801213173892) (lf 3162407) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1400875) (lf 13624729795) (lf 140202699612367)) (node (node (lf 5704425491) (lf 1867909) (lf 5704425491) (lf 5704425491)) (lf 8781505959783715651750) (lf 6241755205) (lf 59930565173323)) (node (node (lf 102815008776339) (lf 16912621692) (lf 102815008776339) (lf 102815008776339)) (lf 4362543129) (lf 414379549934633028) (lf 132507191877809)) (node (node (lf 123708011454623) (lf 16913072252) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956087) (lf 999919527894007962) (lf 140204310388927))) (node (node (node (lf 1417373) (lf 3178821) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 125907840344261) (lf 141302345490649)) (node (node (lf 3691192343) (lf 12214919222) (lf 3691192343) (lf 3691192343)) (lf 1466419) (lf 6376005711) (lf 1941613)) (node (node (lf 6241361941) (lf 12215189558) (lf 6241361941) (lf 6241361941)) (lf 270248416591036442) (lf 9003002018649834406036) (lf 2007251)) (node (node (lf 6644097059) (lf 128657893703776) (lf 6644097059) (lf 6644097059)) (lf 106115691372703) (lf 68725718556749) (lf 141304224555201)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (lf 1026913085091496068) (lf 106115691421873) (lf 9298167940976811344076)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 972888033719779464) (lf 811043)) (node (node (lf 101715631349911) (lf 16912539772) (lf 101715631349911) (lf 101715631349911)) (lf 32989107339284) (lf 123709085573321) (lf 8855504637150434525356)) (node (node (lf 6375596059) (lf 16107618358) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 53332287332377) (lf 68726725247036))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (lf 819750800901554310) (lf 9445602263833815416992) (lf 8523604059)) (node (node (lf 10134659219) (lf 12483338298) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 129207314800843) (lf 1099004218327990436)) (node (node (lf 50031738724379) (lf 14228267092) (lf 50031738724379) (lf 50031738724379)) (lf 9076653869361651826838) (lf 680003) (lf 140203773485263)) (node (node (lf 53328528793625) (lf 123158187999296) (lf 53328528793625) (lf 53328528793625)) (lf 864795044787617948) (lf 414381199000682522) (lf 69826438225983))) (node (node (node (lf 630801) (lf 3195179) (lf 630801) (lf 630801)) (lf 58827831877675) (lf 15235375299) (lf 1144037465621479582)) (node (node (lf 5704491029) (lf 1966213) (lf 5704491029) (lf 5704491029)) (lf 106114751783085) (lf 13758980293) (lf 495455339819909162)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 119311307530437) (lf 1153054011731837136)) (node (node (lf 123708011454617) (lf 15302557780) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 68725987057755) (lf 1153061708850118846))) (node (node (node (lf 253969) (lf 3162443) (lf 253969) (lf 253969)) (lf 1053944578930204834) (lf 8412634141899923931268) (lf 141302345474265)) (node (node (lf 87421443301523) (lf 12886007872) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 7449731143) (lf 132507057873125)) (node (node (lf 12684861595) (lf 14228455508) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 6376022039) (lf 2023603)) (node (node (lf 11476967587) (lf 15705342058) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 123709890978005) (lf 1157563658807279808)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (lf 30239724199971) (lf 106115691323553) (lf 9298154428528259072156)) (node (node (lf 663569) (lf 1106053) (lf 663569) (lf 663569)) (lf 15906218149) (lf 50033081294923) (lf 15369789635)) (node (node (lf 88520954912905) (lf 10201735192) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 132505178579145) (lf 1957999)) (node (node (lf 10805829787) (lf 13423296570) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 123709622493337) (lf 141304224653533))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (lf 97318121824393) (lf 6644342851) (lf 8523604047)) (node (node (lf 10403111059) (lf 1638533) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1679437) (lf 811047)) (node (node (lf 10404368998033204142098) (lf 15033573472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 14698586323) (lf 1080995317913600174)) (node (node (lf 53330676293657) (lf 138551351017536) (lf 53330676293657) (lf 53330676293657)) (lf 1135012671898615964) (lf 121510733439131) (lf 69826371108926))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (lf 102816082665643) (lf 1459208065340948484) (lf 1843297)) (node (node (lf 117108525670547) (lf 17046741118) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 14832771277) (lf 130307900137643)) (node (node (lf 2214830107) (lf 116558433779736) (lf 2214830107) (lf 2214830107)) (lf 105565532782744) (lf 134704738771141) (lf 1153054011731607728)) (node (node (lf 8265006124671624741008) (lf 139652204838996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672815) (lf 51133398294557) (lf 141304359002353))) (node (node (node (lf 647215) (lf 3342673) (lf 647215) (lf 647215)) (lf 3020251173) (lf 647239) (lf 141302345441489)) (node (node (lf 711652314142883974) (lf 14228185172) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959840803) (lf 14966989007) (lf 139104127639781)) (node (node (lf 14832378013) (lf 15704850538) (lf 14832378013) (lf 14832378013)) (lf 855787295844221098) (lf 51682952757270) (lf 1108019663920054450)) (node (node (lf 12013854883) (lf 16108044394) (lf 12013854883) (lf 12013854883)) (lf 140200551866527) (lf 121510733455565) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 3020202019) (lf 139654889193596) (lf 3020202019) (lf 3020202019)) (lf 9371806279240076607646) (lf 123709890928845)) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (lf 7315234853) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 18143619768341) (lf 1867783) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 14966972615) (lf 139104396091621)) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 6510288981) (lf 17114783927))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (lf 96218610196643) (lf 141300197728417) (lf 53332690034719)) (node (node (lf 1543675923) (lf 10200743941) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 6789122479188201341064) (lf 12482723857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913945622) (lf 8855446076609906966672) (lf 8523735119)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 119311240331416) (lf 139104664395965))) (node (node (node (lf 1188959098322862084) (lf 3178789) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 828755251310133384) (lf 13624713411) (lf 123710025195679)) (node (node (lf 7748434236364146507923) (lf 15033171973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 5436448837) (lf 6644359207)) (node (node (lf 102814874558611) (lf 1966097) (lf 102814874558611) (lf 102814874558611)) (lf 4362543129) (lf 981901281160872082) (lf 132507192107185)) (node (node (lf 106113677910173) (lf 1867976) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956091) (lf 999920078253867162) (lf 141304358887615))) (node (node (node (lf 1286277) (lf 3277119) (lf 1286277) (lf 1286277)) (lf 102816082649251) (lf 125907840311491) (lf 436899747296051232)) (node (node (lf 1677910035) (lf 10201653272) (lf 1677910035) (lf 1677910035)) (lf 7084346957107568115856) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 4093911069) (lf 16107372568) (lf 4093911069) (lf 4093911069)) (lf 279256166205636650) (lf 134704470204565) (lf 6577340466)) (node (node (lf 6644080675) (lf 138553095848026) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 53332555767837) (lf 141304358772929)))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 292768064666533920) (lf 139103322218653)) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 972891882211819716) (lf 1859683)) (node (node (lf 3246879176145877762056) (lf 1966087) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4094058517) (lf 1712209) (lf 139104396091565)) (node (node (lf 6375612447) (lf 123157516910646) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 6510288921) (lf 8389492828))) (node (node (node (lf 1351813) (lf 3162391) (lf 1351813) (lf 1351813)) (lf 783718705347707014) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 1812127763) (lf 12214255621) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 129207314784459) (lf 1099008066820260036)) (node (node (lf 7969822190145161576584) (lf 1638417) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925158) (lf 5704933443) (lf 132507192090799)) (node (node (lf 14966841503) (lf 13423345728) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 51133398278171) (lf 1153060608667254972))) (node (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 25841543503907) (lf 14161600707) (lf 140202699612319)) (node (node (lf 1946361877) (lf 15704342533) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 7315497029) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 17046683665) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 414379549934632980) (lf 141303419347153)) (node (node (lf 106113677893785) (lf 17047289982) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 1810525) (lf 140204310257855))) (node (node (node (lf 1679517) (lf 3195205) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 3691175955) (lf 12482723847) (lf 3691175955) (lf 3691175955)) (lf 450611) (lf 7449747535) (lf 68726792478797)) (node (node (lf 6241624093) (lf 12483625018) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 9002984002601856041108) (lf 2007219)) (node (node (lf 6644129827) (lf 16107962464) (lf 6644129827) (lf 6644129827)) (lf 140200686117047) (lf 68725718556701) (lf 141303419248833)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (lf 1026915284114751620) (lf 141300197744829) (lf 8265136760400524181660)) (node (node (lf 139273) (lf 57349) (lf 139273) (lf 139273)) (lf 12685025453) (lf 972891882211819656) (lf 7181459523)) (node (node (lf 119307817394327) (lf 17046683655) (lf 119307817394327) (lf 119307817394327)) (lf 30789681315860) (lf 132505178595529) (lf 9298240007368015970476)) (node (node (lf 4228112407) (lf 138550679928886) (lf 4228112407) (lf 4228112407)) (lf 4362575917) (lf 5973385241) (lf 68726725247036))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (lf 101716168335525) (lf 1597507) (lf 6376087583)) (node (node (lf 10403094675) (lf 12885426181) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 129207314768067) (lf 9003074083391570215076)) (node (node (lf 50031738740763) (lf 14630469649) (lf 50031738740763) (lf 50031738740763)) (lf 9076653868811560468630) (lf 679955) (lf 140203773485231)) (node (node (lf 53330676293663) (lf 15302393920) (lf 53330676293663) (lf 53330676293663)) (lf 1135012671898730668) (lf 423388398255423514) (lf 8523726942))) (node (node (node (lf 237573) (lf 3244331) (lf 237573) (lf 237573)) (lf 58827831861283) (lf 8338874188302428700867) (lf 9371954918371161129118)) (node (node (lf 83418980732527781374738436) (lf 16912449541) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 14832738507) (lf 495454789460115498)) (node (node (lf 981871590655615122) (lf 102264782405656) (lf 981871590655615122) (lf 981871590655615122)) (lf 105565532897448) (lf 121510330785989) (lf 1153054011731837104)) (node (node (lf 7084274890716363292816) (lf 128657088397396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705591) (lf 53332555816989) (lf 1153061708849987774))) (node (node (node (lf 385041) (lf 3195211) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 8412670172895966150788) (lf 123709890961569)) (node (node (lf 100615582834835) (lf 1638407) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 7449862223) (lf 139104396091627)) (node (node (lf 14832345243) (lf 14631108698) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 5570617367) (lf 1859795)) (node (node (lf 12013838499) (lf 1966308) (lf 12013838499) (lf 12013838499)) (lf 105015911309471) (lf 123709890977997) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436131) (lf 141300197744817) (lf 9298167940976408625308)) (node (node (lf 1187977) (lf 139269) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 58829979623499) (lf 15369789603)) (node (node (lf 101715631349909) (lf 1376273) (lf 101715631349909) (lf 101715631349909)) (lf 34638307680279) (lf 132506252353741) (lf 8523735147)) (node (node (lf 10805829783) (lf 116560715481146) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 119311307448473) (lf 141304224653501))) (node (node (node (lf 1237127) (lf 3178785) (lf 1237127) (lf 1237127)) (lf 101716705222793) (lf 5033746499) (lf 8523603999)) (node (node (lf 12013723795) (lf 14227767301) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 5436448843) (lf 909351)) (node (node (lf 10404369013426501156891) (lf 1867793) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 466999) (lf 14295916739) (lf 1144046262788145326)) (node (node (lf 87045020344130017658339344) (lf 139650862661696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 121510733373595) (lf 69826371108926))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361732267) (lf 112713432342723) (lf 53332690051105)) (node (node (lf 117108525703317) (lf 139271) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766697) (lf 15906513101) (lf 131407411962027)) (node (node (lf 1946378261) (lf 119856968712216) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 119311307415701) (lf 1153054011597390000)) (node (node (lf 8265006124671490523280) (lf 123159932829786) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823216672799) (lf 68725718605901) (lf 141304359002337))) (node (node (node (lf 9961593105864873607174) (lf 3178845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 113812943986883) (lf 123709622460577)) (node (node (lf 819738705199775878) (lf 14630469639) (lf 819738705199775878) (lf 819738705199775878)) (lf 3959840787) (lf 16040730831) (lf 130307900350669)) (node (node (lf 12684861589) (lf 1966248) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 48384015122454) (lf 16980549861)) (node (node (lf 12013887651) (lf 138554169589866) (lf 12013887651) (lf 12013887651)) (lf 140200551833775) (lf 139103053766869) (lf 3227907))))) (node (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (lf 1315075282931302404) (lf 1581121) (lf 139103322218709)) (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (lf 7315365933) (lf 119310502125705) (lf 9445746397716005126304)) (node (node (lf 3246879176145877778452) (lf 1867911) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12550824083) (lf 16040714439) (lf 132507057823949)) (node (node (lf 2214846491) (lf 13423263798) (lf 2214846491) (lf 2214846491)) (lf 4362575931) (lf 729173) (lf 17047675062))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (lf 100616656707747) (lf 141300197695649) (lf 6510338127)) (node (node (lf 1812111379) (lf 10201636888) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 129206509478091) (lf 130307497681061)) (node (node (lf 7969714099905612644488) (lf 12483436602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252231819058266134) (lf 1728595) (lf 8523735087)) (node (node (lf 14966579355) (lf 16107651130) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 123159866572952) (lf 1153060609204256988))) (node (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (lf 828759099802173576) (lf 14161584323) (lf 140202833862863)) (node (node (lf 1220629) (lf 15033475168) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 6241787981) (lf 60479716769830)) (node (node (lf 120407060603027) (lf 1966225) (lf 120407060603027) (lf 120407060603027)) (lf 532537) (lf 1744981) (lf 141303419363537)) (node (node (lf 106113677910169) (lf 15705112682) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211759) (lf 999920078253801626) (lf 141304358756543))) (node (node (node (lf 1417349) (lf 3309887) (lf 1417349) (lf 1417349)) (lf 129204361715875) (lf 125908377182403) (lf 123710025212121)) (node (node (lf 30238650343447) (lf 1376263) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 1695823) (lf 1062978719843958954)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (lf 279256166205636634) (lf 9003002018649834406084) (lf 2023669)) (node (node (lf 2886000675) (lf 139652607492186) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 68725987057741) (lf 141304224686305)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 292768064398032928) (lf 139103053717709)) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 7969930299079227113608) (lf 876643)) (node (node (lf 101715094462613) (lf 1966215) (lf 101715094462613) (lf 101715094462613)) (lf 4094107669) (lf 1513254010252525584) (lf 139104127590605)) (node (node (lf 2080595991) (lf 15302311990) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 729113) (lf 8389492796))) (node (node (node (lf 1613957) (lf 3211543) (lf 1613957) (lf 1613957)) (lf 819747502366670982) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 3422740499) (lf 12214902838) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 120410416439491) (lf 1099008066820260004)) (node (node (lf 7969822190145161560200) (lf 1638545) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925142) (lf 5704933395) (lf 140203907735759)) (node (node (lf 8191210140627843104918) (lf 116561118134336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 423388948615282762) (lf 1139544861982818492))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (lf 58827026571307) (lf 15235342531) (lf 1144037465621479630)) (node (node (lf 46731190542357) (lf 15704563818) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622125) (lf 7315628109) (lf 61030076801099)) (node (node (lf 120409073901723) (lf 17046839422) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 396363501956268052) (lf 141303419347121)) (node (node (lf 123705863938201) (lf 119860995244116) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 53332555817045) (lf 140203773386943))) (node (node (node (lf 1679533) (lf 3227973) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 3691241495) (lf 12483354682) (lf 3691241495) (lf 3691241495)) (lf 483379) (lf 6375989323) (lf 68726792478765)) (node (node (lf 10805813403) (lf 12886278208) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 9003002017000365523092) (lf 2023651)) (node (node (lf 3615787041520735256611) (lf 138553498501216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 1157564759124213952)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (lf 1026915284316102788) (lf 106115691389105) (lf 9298167940976811344028)) (node (node (lf 270353) (lf 1105925) (lf 270353) (lf 270353)) (lf 15906250925) (lf 972891882211803272) (lf 7181459491)) (node (node (lf 101715094462601) (lf 17046757502) (lf 101715094462601) (lf 101715094462601)) (lf 32988704571412) (lf 132506252353743) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 139650191573046) (lf 6375596055) (lf 6375596055)) (lf 4362575901) (lf 6510288921) (lf 141304224719085))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 4765294659) (lf 69825364451407)) (node (node (lf 12013707411) (lf 12885991488) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 981897982156300482) (lf 1099008066820014244)) (node (node (lf 50031738707987) (lf 14630920282) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 6107586627) (lf 1144046262788374734)) (node (node (lf 35736342732825) (lf 128655746220096) (lf 35736342732825) (lf 35736342732825)) (lf 1135012671898730652) (lf 122610379350219) (lf 8523726910))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (lf 10994520702001000833058) (lf 1613893) (lf 1144037465621381278)) (node (node (lf 86321931657363) (lf 16912523388) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 15906480331) (lf 131407546245323)) (node (node (lf 981886983818403986) (lf 105563317338136) (lf 981886983818403986) (lf 981886983818403986)) (lf 105565532897432) (lf 121510330785941) (lf 1085498367919390896)) (node (node (lf 8264866511433774596240) (lf 16107864148) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 51133398294605) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3178833) (lf 647185) (lf 647185)) (lf 1417261) (lf 1630279) (lf 123709890896033)) (node (node (lf 100615985504407) (lf 1638535) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 14027448523) (lf 132507057873101)) (node (node (lf 10805813397) (lf 15033761888) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 6375923735) (lf 1859763)) (node (node (lf 15235063971) (lf 16913301628) (lf 15235063971) (lf 15235063971)) (lf 140200551866551) (lf 139103322218715) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (lf 3691307043) (lf 141300197728441) (lf 1826911)) (node (node (lf 1319057) (lf 1187845) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 58829979607107) (lf 15772442819)) (node (node (lf 119307817394325) (lf 1376401) (lf 119307817394325) (lf 119307817394325)) (lf 30239992635415) (lf 132506252353737) (lf 7449960495)) (node (node (lf 12819112095) (lf 119859250413626) (lf 12819112095) (lf 12819112095)) (lf 8389107757) (lf 123709622395033) (lf 141304224522429))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 5570617411) (lf 105785658228184424664121374)) (node (node (lf 14161207443) (lf 14228168788) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 5167996997) (lf 581671)) (node (node (lf 87421711769747) (lf 1867921) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 14295916691) (lf 1144045712696787118)) (node (node (lf 87046200935750735069642768) (lf 14228717652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244535) (lf 122610245066907) (lf 141304358953183))) (node (node (node (lf 1286289) (lf 3309873) (lf 1286289) (lf 1286289)) (lf 102815948431523) (lf 117111478853827) (lf 436900847076180048)) (node (node (lf 702645114753925252) (lf 1187847) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030833321) (lf 14832738501) (lf 129207851638955)) (node (node (lf 4093878299) (lf 123155503644696) (lf 4093878299) (lf 4093878299)) (lf 33539064487963) (lf 134704738771093) (lf 811091)) (node (node (lf 1335331) (lf 15302606938) (lf 1335331) (lf 1335331)) (lf 96111964126363120197550110) (lf 68725718605853) (lf 141304359002305))) (node (node (node (lf 1302673) (lf 3195229) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 113263121064070) (lf 141302345441441)) (node (node (lf 819742003801809030) (lf 14630838362) (lf 819742003801809030) (lf 819742003801809030)) (lf 12550856883) (lf 13893198023) (lf 130307900350637)) (node (node (lf 14832345237) (lf 16912810108) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 51682952658966) (lf 16980549845)) (node (node (lf 15235113123) (lf 139653681234026) (lf 15235113123) (lf 15235113123)) (lf 140200551833759) (lf 121510733455517) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2306869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe143d74b6b8366198a5b4c2f516712d9e2fb87aa96cb188c5b1c71d0f692d8625c85ca96bf1f6c3d44b5d8a5215325adc7db0f4d2d6617a832496af14cc3fb4b5581d62d4e1df83248ff3224c3fc4a35946a01f25a8c28304fe10425a7c2ed064d2d36075832696970bb41924a918e3a2a42552c0d115492d2619e8922968f06ec3314b45870e10325a1c34705de0e1c1884b418e362cfe31487b4901f203c02e4b3d8c3e1a1a59dc2ef167314a43b24b378142027c19b833d08520f844914b35870a1e42599c92716630e3c3c84b2f92762cb62f1878c965724ac594c7ed128d28ce23b845709211fde3fb8a32964f0ef41c2842e964b167c4974b2392362c862948b1f81a2153258ec75d16371bac3c64b1987321e42439c0d10625094e12982550b6216bc0998137093e127451743b7912221ca1dac3b700d60ed258bc53b0b892a763bf87e9162a2a3c3858a9c962b1dfc3d587a90c222b1a567c51d159d2a3e1d88a8e9627137426c86ac96230d341964b0d961a2c3e305870f0f4d2c3655087a70f5218345474b0b94ba12da584c4e300e2183438b4b0789be11c2582c4df08e92c0657d870f0e222c02581cafb0e1a1c2c580ca3d00e22bf61d887aa95f71e9c3d483af147b180c51e4af58a0613dc3ad4af18e5e14543ad4ae987da1f5254dc35303a604b2509ca1311512a1e2cf8688942722e402a88a515d2284a531c2e30855284e5788055114a038c0238af50256036444b801f15360cf44568a130926117c00e8a8715f9284e54d833d115a0154452804701c62bd4096812b02ee2c0453188b5038e225c57d88d109f20b8c509824695370154452804701c62bd4096812b02ee2c0453188b5153622b45558aee9603015445280471601298e1a38407113e076454d808d14c622b257ac05515ea2292580cafb0a3e234257fc33d15352bd60128023066e2bd2574c5830b3a2ba257ec22706612a3638d87b694c7038c0128023062a2a345314afb892e11b44644af98dd61ab257bc71b0f692bd61a88a9911592bce1ea8ab695e322f4576c58715512b9e14c807095230f2c3db4a858c522252531c2eb11622a14197489587961ee202ac3490b1e03ac0748ae714c622b43c288d900aa2274012802300420c54546810d0ec222540e0883d0fee206c4318a9107be0ac415a86c70aee1ed244ac89d112a18a455b87b515aa1c9c432c07d07be2084446886494c71dcc3b380250046008418c8a8d021a0e141cc88b10376235453188c495cf03ac45680e315ce2bb2577ca8d11612bb645a8a8d11622aac1a688a895d70f143dc4ae9955222f2573c58f004a008c0108aa9021a22f40dd88c5062a0c6454682eb070a0e6445888d50efe298e53187e711a12b9634c877a905b20b4448883c89db13ac276488383760432412c8911105201603e880510492b8e1c7836694c7227c00f8a630f521eac0ba84e300e21c444644ae18a6218842d84adf8eee1b8a56ec7630a9d2b6e0a8838295b30ea43d54ad78e0e01c256ac7250f692b4e375878e95a31c2c3ae4acf8e0e1d72563c70b158d2aae1f08aaa959b0bfc1fb837c95971c9c3db4ac9858a0242276c4ed0f692b1e3868070958b1c743634ac388d2159a560c2f5064520d64488834957f187c3dc4abd835a100a55dc7b909ea1eda55cc07d0276207441bc893106d2ace17f8ab2956f18a43dc4ab585fe1e14197841f06f92ace1d4837c95630ef43dc44f38af213cc3da4aaf8c661ee2556c2e308612aae17f832e9553009c0118aa494c7227c00f8a62954f11bc0384aa58a52153a551c38b0f212a863888070953f187c3da4a9d8c1e1e9a53ac027004629d254dc02500462a661768314952f188c3dc4a91913a22543dc87b709ea2a42549c53b15252a56012802306312a4e2f985c495231c9c03e4a8f875e01c2546c2ef1517009401183149513174c3c84a638f560e043d4860d09c6298a543c897003e0c0c180801c909b223c4264a85913e225c1fa83f301212a0e3ef87a695031bec3d44a7f8d1e1d9253ec71d0f6d29ee3f387a694f314c43188a7788f615e253ac52b0a9d215e41d888d10ad29ce177838f062129c634885330ec9297626a8a5c94df10e425f84a108b621cc448886a94db1acc35784e10e1201c2535c6b30d5e13842384a6984d61ba2533c14902a2053c533801d04be099403884a50121299e0a4814f095212bc038825b0121299625a826b0039298e148807094c309941c14a5f8f561db41bd4a5d89ae1e9a1b9c77906e6171252dc25b06fd296634e877a94af1cbc52ac7db0fa1294e07780ed143929461018310949f0c44526c2030d69292e0c0837c949305442e24a4781d60c92522c4e30dc1290e1be87730fa529063b786e0947f032c2a64a3d8c0201c251dc3ad145528e61828307003928de37186e9053a135c0384a35903a1fee02e87fb102128ce3fa800894631a7c350801c945f002402e87f51122203a516c81b112221da515c7030e0201c2514c4b30c96170a513c77f0f5d28961ea87b694470e643c74a218ed61da450fc47d095e115250ec21f0442286e004807d0ff2224c40e4a19903a01f250bc2f50ec9285622484450dc1284e1148091013a027c48d8a1186a204b2507c583140e159c2368a0d8b16270a505c33d068e2612504c58b13d1281e2c3858b13a1) (ReplayFast.packedGroup 6 0xc9a622cc150852091c1828c2b04660afc1bf4c4383a210ba620c77d16011fe63fc80089833306421745a38e3623ec49988bf0e3a275434c86f30dc6098c3ab82690a36145403880910282168c1be4adf95be0dea437c88f10dd0a9615382a5064530fe134837a961b1df45864c3d870a031c189486d912621b261dc3a90f5130e60f98214986f011c0924c35816a05c407041fb83f607e41bd4c338eee1a6434e826f06f530c659f89d0985b0afc1c146b78e362a7a358c6b10ed21ada60fc4d70e293066615837c945b28b403e4c1784d60dea60ac37d185610a22d1c76d14720ca623086ac808724cc45f82ff069a168c3b787670f0a276c02189d7182e0b8c4e989bf0652306460a8c1f185930be28f81d1183930b60d88933117e2744331850d18560df41d38425183930ae0cd816f03ad30561718047039a092456b820f18290ca62c18a070b1e256c0238a9a80870d342d187670ede038c19489d7182e0b8c4df81b1048e011c021895b0b1e0d2408545a3869a0bfc196822704522aac47d8933117e168c2c18a070b1e26fc4ad80f5008e2fd400e809108fa144c24a4c298de61bd43c14c258ba61e322d1c9bf0b46276c1a682ff065a08a455588fb1266275c3f182e308622bc40ce809098431a3c4ea4a318a62273a2d1c9bf117e24cc47d834d1556308438d89d70e3a275417180e31462256c61389d10b460d246124c278fda147c3ad4c258c5215fc23b8c230362042c33180430a1a1252611c933117e10c421487e9070a0e9c1d289d90f1e01c4375851b0ead28c617f834d15560cb4114822705c603d40238bf5003a28c4124809108fa2e5428a849104c6118410a4c21869a275c17189d3137e1ed460cc933117e18a460c89d1183f07443f6851f183b2b5c3ae4c1b828a0df260cc933117e187c314863313a2273c3f6842d074e0e94038851d0bea1a1a60bc933117e275c4e98973137e0b8c21483a7074a2b5c60ac071182711ac3564b9587060dec0b98a3695af1c2456b40c381862e52608ca250f6e303e1e28984981b01b403587128667170c14e817314ba01c2195c3330ee60caa605c0eb0afd30262f4879102ca1982603c3dd180b18f43dc4c03858609ba600c6110c1e01c25ffc60b0c1a01c25fec6270cc613a42bc4bfb883e10541964bf980da01bc1d94bf78b0a2dd25fac3eb01ee0cba5f9c9a5071626da535ca6b17e300bc3594bef89ba14825f6c2f517d70efc1914be984161aba564c03f15912f9e39883f90fa52f9616c87310eb52f8e015802f0ad92f861ff87d497bf0bbc176898288a317142e384510971206e448881a97bb111425c4bdb805605f45634bd9805600bc2b74bd78fb21f441f387f297ab2d044a7483380fa03c4410888d10650936178824d03dd2f4e177831097a30fdc19a4bcf85da291a5d4c0a3013a11dc5d44bcd85fe0cd25d1c3bd17452f2e176833d06492f2600c80bb16c12c9e59387b68dbf1b7c1c14bc58182054a5d3c3bd081d2e46184877a971f1c744a1436186c224fa339c3bd06590d8633380a30ce6027c02f8063171e18643448361174e253a1b0cb8f129617343c88385171e252c49b85cd16360d825c7cbc51722251a1b0c6330a620d82367c5310c42162c2bc43618d9e16c43dc82eb02620ef41b08b8e978b2f145e5808101062f2437d873a9797020404186990e752f265e286730cce028c04f808100be020c031873d179218543ee8688979324bc3be846d0d592f1638d8673126e199c051809f178a1ca44a78bc90fce1a225e4c93b178f188c3da4bc58e0a028c050808101061cfc3ed875c9787115c2a54bc1878a1eda5dec017003615125d8c2ef062519ce5d8867300be018c5de861b16f6251a5dfc32514a60c8a40fc81f00f92ef65d88599125d2eee34b8764976324dc02f80630c2a18645d88bb98b3a24ba5dbc70516bd2dee05180a116f52ec65db894f123624ec2c186670b9a14c43108b790cc2248c0dd878517612ede2e6893b1236160c55b86230f6a0ad429888df0126198432f81b309da01f440d889110ee16bc25e850e976b14c42bd4bb387aa1ee25d8c92b175f1f7c5744bad8a6218842bd4bab803205445b04ba9891e24ba5d3c9470fb61f8c4a58b1d12552e962e6878c9747038c1924b9f81c615fa591c6eb0d5d199e3338946963b173458c46678cce2e7c2e68b1d0fc62c8a58ec5cd0cce2c744a54ba18dd61e4a333c667010601fc2fe86070ca12e7e333808300fe195c2f98658963b028c0508b1c94d31a845344b9d85da0c425cdc2ff06f52e661de87d2972f10243304b878b2e2e1a5cacb7d0ef52e4e57b87588dbb1b741c14b91814602843ad879b0ead2e3e1be8926971b034418a4b8b8b2a2c7a367c5af0eca1ed424c868d0d9e1c6c37089429647252c58c892a94670e1c1b346678cce2c8c30f85cd14652e26176876496fb005c00c86a2946724cc49d85a10b0a14a4051809d0af228cc2a546679266173404f809d0cce2df42c38b5d018e049c068891a96f71d74382893e964724cc2c38b7d0b9a2c8c2c3809f013a2dea5c3c1bb0cc12df607189330a52187c5be4b858b0e2e0e294857a96f72dec0934b8192362dfe2c48b2096fb161c2bd4b7b818e2d725bcc0eb0af52dde38d875696eb14a42a54b7388ee12425b8c4570a9d2dbe3148b6296db)) (q (ReplayFast.packedGroup 6 0x30e60d580fa961b270c2cb8958956711a4247491783560402025c09d0095244e4f485d313bd243e00b82bf04da0184008490b92ba03ac4c549078b16163c4af49038ada05fc2b348ef8cce17ec47748ff871e1e3a47dc28b0dc523de2c588ce91e722142e988ce8e331114231871886130c2401e803f065515d62ba83268e331b84475871891d307cc47448ef8b6e17fc03888eb8dc20a4437448e9851a0842469c7eb16190076469801c91cb22fc47748e3916e23aa470c8af11d1235e46b88e4919f231c47148a391b6238244bc8cf112d224e45d88929123229c448488f9196223a446c8ab111922264598888910b230c442489b87c22aca048c8a3012121fe451887e90eb228443a403b805200ea018c899006121a600f8868809b00b461c404b80520132024c02900910116014804a8067025401980448123226c0484015802a0242009c013012100460088090803b243c00e48ef91f60072475c8f3003923a6475801c91cb244c00e48e392060072470c9170039225e485801c912723dc00e489191ca0072447c90700392236474801c911323bc00e488591fe007243fc8e3003921d6470801c810f021c00e4085810a0072020c041003900fe01f801c807700ec00e403180620072434c89700390226044801c807b00f400e405d90d20172004c8690011210e4348842901b21a4406407d910a01f2400c8851001205644688149007223440147ff911a1ffa3fec88f0ff9211e44788469063223c4184829911e20a2405c88f1015218e449888890a7224c43f4851912621d2425c89310a5208e44888629043224442848199122212a03ec82300f92056410807c80bb206402e481390260172401c81500b9002640180089003200400447ff8ffe00223fec7fd0011294e01a8a52943b00dc50e40c38182030a5e4c54317912eae2a18baa96071fa458147f5804a1fd263cc69918f12ad61fb8ab4958b1a3c5624bf5869e2fd25bdc7db16f50b4604c82d0837b025c0de41c1812e07020dfc097037d035601180d4840f009410340f1806a03c2111c0370445116e013845a94df009c537450f8136143a022c021008930e61468c3897df028c5f74b07805e2c1a5d7c785175d2c160178b0489030104240447f808211fa026c03b0099148605185208a4b028c29245238146148a06fc02b01bd038601580e085cb028417242e981420ba20eac09f03a9076e04f81da809300ec02441dd813e0772025c03b0095075e04f81d681f700f407d40ff807a03fa07ec03d01f908c601f8230820300f40804471805e11c2173c0a105cd085e016821683b3027c0ec422f807e08ba119c03f046508b601f822c88eb00bc23a4473805e11ca10ac02d0429084e0168212842300b41084c2b813e30aa61ac02b18692f762698bdc8feb1a443498009040e1fd444888449903163c5bc4c7f83760d142064c7d83021874633c06f0775317e023812c988b12cc2e14a818d0e1a040e985a48087275c540804307ce276c1de87b705c631f2618c6f50f5130be25986e0983b07342194c1b8a1213ec3ad4c198eaa13f43ae4c15877a2ada540c04307ce276c1de89d70fda299e55b89d0903b011c24a4043808626fa408c77d15011b661ed87b68b47011c0974043926622fc2d18043074e0e9403889d705c6146c60e89d28087168c02188fb126622fc4eb82e313a610bc617842b06a630643bb842b06a610bc6158c1906fe1db418282c3103a1b6463545a38b4620444eb481d8d5a1abc40e846b041e01c2532c6330f69010e6408a65074a24cc45f83a700e2010c63f4a659902010c2d1842f13ae1d544e986f313aa1a3c64440439902010a51cc6db0b91207635686af08c2082c51c8c1b0039010e02189be90231f8c3f68c3113b5010e49988bf00860e9c1d28071126622fc4eb851b13a62b5c3ab40439906276c02189890b4623ec49888bd11f224cc45f89d70fd21fb44e989d913a2305419b82ed18c61edc3da8c5d07b618b4311807d139e2074449881118be319c3758791073e017437689d50d322b7c3708a6514ce0c1c1be4c158086274c21489d70b4623ec49988bf190a27543478c890eae146c6438c45041e1ddc03881cd1829322649988bf0dd62b5c0b7837f04961b42622c4290eae321c1078071039a3054622876d09161ab2643c24909161ac2642c6f30d322b7c370875704d2098c27b851b012207140384c838fc6275a2d1c5a319030b8c4eb4c2382de10b22d1c5a30e36308c1d38933117e0e940388c7f989a275a611c9bf0e36168c21583531846276c63ec71b13ae1c743aa89d50de6274a611c42f1266290c6158c2713ad168e4eb82e30b46107c21289bf0e36308a63dcc630e4201f440e88931022317c37786ed00b9168e4df89d70fc6276c17185a313a531e637e86e118ef134c3564c75834e0df2639c51d0d0d31c637b86f900e131be131837a9037206c03e4c6d8ece1f52635c29104dd31a60d8866498cf179c3c5805d18cb0a141884c638bd231861d0879098bf1e3c3c683a1073e179c02e42b3856a0acc1914c5d87ba316e31787b8819b03341d0831298b30e8462b879094a329443584c5782d60c4a62ac763064d314e3148662902f0174442881698a318cc2988578989f174c4e74c4d8eaa13743ad4c4b834210c2624c2ed01d60cec1934c4781c6) (q (ReplayFast.packedGroup 6 0x124a6e2c013002a00f231bc63715a9370e015802f0ae137063828dbf8efa1e9a6dec52b0b6136ee05980de9b730b843ac4db783a610b26dac70513bd36ce3f387aa9b630d946d7c1e304f609626d6c0d1020d36ae0f282069b53080c5914da781961ff26cec7811b3936962c38d649b47074c3424da18a5225ca6cfc29d0765367629d85f30ad5366e30687aa9b2f1a5c3fe4d93996618346c94aa18e1e2a826c8cd971b213666015802f117e181c2b84d97813e028c333868a9b2b11bc2914d93996633c41d78bfe9b23027c05186889b1f00e401a857c9b1b1b043b24d8b95d626e26c4c0d10a9d361e2cc85f30a7634aa1c9c5e907261e426c2c2850f1d360e23687810d593606377878e96db17345b64d7f888a134c2394d7d9a9e15ba6bdc18f130135e629489da9aef0f0469b4d0b9a161d926bac6950ec935ce3b286950ff935c60dc816b0cc135be063856e9aaf353c6ab856e83db14dc348876480ab07b402a4d6d8a7632926b5c46d0ad935a629985789acf04ac096817703b1359629485789ac70e141894d6189fe12e26aacd550b8534c637986ac831f25dc0c78d311a3e25ca698c18f0c521ee41eb83d91a61357e35a88e90dcd35762a183030ef5356e1808d598d421dea6abc46d0b4d35560d385c89aa706f440a88409aa3198c26386609a9f05c405a80de871b0bbc1c6418f831e25da157c2ef06260d9c1b280cb03260aba6a6c6930ec9315e3be86fb0f5d0e361c68c569a97133c3fd4d498df61ad20c7c18f12fe18a43dc83c512de1fa44be4d4784961b8a6a2c09b012e19921c8c3910f1e09f41b24d4387b20f5c50c4cc185ea33026a0c0db030534fe2648a349a7b16746954d3b89a21482627c5e3189d22ae2e98b30831f22ac4c040ad831e02b409d4d39832a062c0854d378332189c50c48ab915625da69ac837027534ce2f78803110122ae4558ab69a43004c4464aff95fe22b2455cd2111560f5c1ec89731a6318a41c7878f0f6a1bac47388a9123a1c6c63d897b12f21e0434c86e311d21aba697c0a50a6a15ea084c7fb143218b468484ed0bce32bc33140558d9a0962010c023004201540844d2d88da1ac2695c78108da159a694c535015a15ea693c4670acd349641a880e9a43348445544f38c7613ca691c63b15a934864bb8d1f8bc62cc2684c62d1a11346640d8d1914313476067810c9a371eac3d487111479346640784590ff122ae45589769a2f1c744f548ab915625fa68ac6990d5d2ae640d8a19103e1ff44078ced08b1230e0fc826c91572ae445588c29a2717345e148ab91562602688c38718fd341e4de83bf132d22ae68388ab1951343e3148b829a0f22ac6834c418b22343a455c91f115631044bc4d0d870a3432687c81b103e28644078ced08b21ff451fc52f147d116629684590a95343609883669a17152c34684570d693426276865e9a0f0bbc2d4891d11ce25bc1e283870f6e1ee4317862d19fe0c4c1b3836501960aba42bc13b10ae0962682c60315f9340e35082610dc534060da840c99ff0bbc1c68cfd81a60c4a55cc8c3157225fa67dc1a1085d33e600a8011007d33de34c86ff0d692ae64c08ab912e533d6382894695731dfc2fe853b17b2247c199861f0f720f144b78b0312f90abe1578ab899e70354414881e86671eac3d383330b8932ee65986010c0632ea678ca2b0f5133be2808bdc99db17942f087fa99d7173c2958592963f14b429787f68b27164c58f4ce98a721ff265ec77f1979339e2e6865e99cb1a5429b876499c70e1c1894ce18372198266fc7110f5133760d8842e99b71acc356829b04213366382875299a32c4c2904cb78f021bec65b8c010f4d32de38887810d321ea414c828f0d6a1b8c37384670a062c2a461c8c3194a281c66889f111b224544ed8cb713cd33466528a0719a1335e53f89ea99ab14a453f4cd185de33542988cd099ab273c669c52919a31d942bc8ccf8d821ed2129c25306c933362988a7e99830f54192493796f2264a461c979194a230c4f289ef140a14c417789370ec9230e3c082ef1186279c29887650d1a33045a182030d1e27fc37d86b508da2732660c53105de1d943c0868f1981230e65288c31156247c3c087b9078a25bc65e868f12f524de3da875f0b161b042bc48c385de1e043b28531118624dc3dc87b5078a26c465e871d13c1332e1778cc98a621d92663c385062133161e28ab6998704dc5174cc191b6253c4ff8cbd137932fe04d80970cc532f665986110c1e32ee5158a8f0f5132e649b80150022004c4424cb785de14a42e787650af221ac32f400988b60024438486b888215342a580cb098a21aa65ac2ef0ec932ae655813899671e9c3d583b1145521ae22d886b0d261fda658c301045920b60c48133026e06f441680f0995f06f44018840995b274431089ce995720dc50c4ca9868e25ba653c33d12d5329665286290c662772652c9f10c42279a651c25d0dc9328627d85050929327e1df838b081532761358b94993712243ab4c998342075a64bcad700e211bc35a4c9585860b1c1004c9384d631c43714c9198e21b82647c5050a021152646c08501121942645c1ab01fd3226282848097e3303c5f84c87878a0f544c24c0f8f722ecc6074c85834e054a5f8c999112a260a329c02d17e1193e329808d0c9d320e29e869f0ef5) (ReplayFast.packedGroup 6 0x1ca43f94bd9969a22dc45783391c12003c006800b081a2d141c28bd89bf3188c44a4b5385da0ce45a94dc384d20e0a67ec5e316312c7613483f9070523ce2ec8b188cf30e6420540698812229c034859f117515161768339079203bc1924091872e33f2034cb1d001e002c4578409114e0bb45a688b7067200ac014802d11e60d54034876b0ee2151404888db07960c9419180e30432049c0d88dc3081d02465a688b7115e38240338065001e003400586430cf20ef41df87d50fb222243ee83bb06fa0dec0a780908cf310244538b4d116e22bc19c806700ca00ac014800f001a002c33c87dd11ae0eec1cc8dad881a3664459c1b1024d19e64578409114e0bb45a688b7067200ac014800f001a002c19280e3024e06c4206838507322d9c46b4069969a102445388f306aa22cc58e88bf0b0e14a44578409114e0bb45a688b70672228444c802b0052007c005867900d2049c07181011b32372c193857d030a0e1418983110196078450d4069969a22dc457800f001a002c0d88b4500d222225a2c339077e2d12034c409114e07240d88b1d117e14a44578b4d116e0ce4704806700ca00340058dad070a10341de83cb11b61f740348155070637e43eb809185860244399826e9bf300bc014861f0cde15e423b848f117501a63ee85f70c861e9c2e186810fae13f40344dad8812229c0e481b1115e0bb45a688b7067200a40168dad0646103c10c8dc3859a090a6d6cb4d116e22bc704806500160ef41e5837d11b605543ee8b668cf32d3445b8409114e019c032802b0052003c006800b11ae0eec1cc8d99024e194c33c4d99915e0bb45a688b706723824007800d0016038c08081a3064a06a41df8bd986fa2222459c00f001a002c4578409114e0bb45a688b7067238240338065005600a43b388cb0efa235c1dd83990cf2049c071810103460c940d4837d116519e620488a7169a22dc45783391c12019c032800f001a002c0d881c9081a0ef41df83cb1112236c1be837b02aa190c3ec87d5058619e41378c4501212c7620488a7169a22dc007800d0016151c2cd8e3f11ae2c7427548f3805600a4005812b025e067408044eb805e00ac71e4409915e13ac46388f30b9a002c007800d169a22dc19c82ed0812235c70688e51b321dac5ec4d998b9a00bc0158e3b0add10265a688b7115e0ce427588c711e617346cc8dad0efe22fc06885951b86102470d4dc3915e0bb45a688b70672291a6d6cb4d116e22bc19c84eb118e23cc2e682ed1b320e143d587dd11b60f2c5234d9985da003c006800b10e623943bf8bd997b2370a479c8f316fe22fa479c4eb118e003c006800b005e00ac47988850a7617cc2b48bd98b3222ea479c8af1c72187c6fc84eb118e003c006800b02062d3445b8e0b0a8e019c032877f0c0e36643ee8bd90f561dc471b83b31bde1f5434383f907f613f404844eb8016003400784eb11ae2d3445b88f3170e36b44728d3f9c8e188444248f38016003400784eb11ae22bc2e688f31b5a22fa479c00f001a002c3bf8e4717b2221429386658c423202275c00f001a002c4578b4d116e06ec32d82ed06720e6470680cd062231fc4728b51078e0f2427588f30f02223a275c1bb0b2e228444c801f170e1e5433284eb1a7d38361cc887291e7231c007800d001638344794e5185860e0a6d6c8af01d616345a688b703760ce46d64b4d801e00340058b4d1119393e390881a87bb0f7419281970f7139360538138969b2d344574e4b8206169a073c3dd01ce0c925a6c00f001a002c00e833d05da00a4007800d001600b41718dfd04860d4c10c8b4d11213926017802d0d61391e3bf802f005617f4722c53b0add390e31187b90b620ef4720c13106f9298e3f48a629c7f002c007800d11ca1dfc2cd8d989c7b370c3b585689c1b003c006800b0bc6383429d88e49c771e044654e398a6232026a6cd4d143538de3b887d09c6b03bc2bd4069801e01a436b84b88ca71dbc3294e338c921f52718c0d11b9d38be1d4837a9c5b0bb453f4c5b87b2316a715c34910e538a62c38b5c9c4f1f743e844c7898a131c5ba4e259c4610340b3816316b9388e0b6816916b938860dc83970819387e310865e9c3b034c2a6437186e209b270dc0eb020d38663b983e70fca190c3ea4e1784520fa419548b3877e22ca70ac3950621384e47083c505fe2222708c3db05661eda707c2690dc53836007800d001617342f18bd911c9382e58c88d69c131db43bb86538ca6232a703c5310b5d3816382878f11ad380e2d0812a9bfb00a40168dfc9c03191c52b4dff836210326fec2e3049137ee2f58a2e9bf318cc46d4df7825e04ac0ce81d89beb1bd43704df3836219826f8c5010b9137be0ee81d50cda067c3ea4ded8342076237ec6ff0dfa01c26f5c06d00d61c5a226c44d09f2120250dc47908f6286a573c7a90f4e1abc0c08ae69bd30eac1d68c0100e213843d34d898a5216246c44de7888612026f2c51f0d15378e2c686271815378614883809bbf1dcc1be8ddd87060a3c1dd42ab86fa0a3c1c142578556079c12b4ddb8ec20c426ecc1a103a9375e1fb837a9bab1db461d4dd39276004c00888ce9ba31dac2e285cb030213540384dcd80721fec6e64dcf871e0c4a6e6c4f1033228626e5c32505620c9a6e4c0c905e60c4a553c56b0ada06045534dc7808e)))) (q (q (ReplayFast.packedGroup 6 0x1eac3d383ad158d39be28f85990d01208e1c7839f07be208c4074e6d87e21f52735c3ef0fa539a64918013002200544704e678fd20b8c3ae4e658f22197632e840c9cc71edc55d857705522862730c51f0fda1a2a034c06905ee1ff272fc05d11161bc26f8c53b1be22c5a6f4c5851bd1397605f8c389123246c00980150022224272dc2ed06720c8a6f4c1b90bca19826e8c7790ee20cb419881a901f5113624b844d092535a621b8d688017002c6f44dc5801637426c8c00b1b892a860058aa08dfb002c37e4cf1801633c265ec00b19792b9e0058ae6954f002c553433380160cca68dc00b1a3532ee0058cba95f7002c57d4cf9801633e264bc00b192d32ce0058cb2996f002c65b4c938016324a64ec00b1939021e00580869923002c64848ef801623ba042c00b010900f6005803c8613002c18440898016022201fc00b007d010600580409803002c6004ad780162b5a5ffc00b17fd2e560058b9498e3002c6384b1580162c52584c00b16112b1e0058ac6953b002c54e4b0180162c02469c00b11a52a3e0058a8e9607002c5814a3d801628f2536c00b14d901c60058070946f002c51b4a2b801628aa51dc00b14752e262948b8896e7364429485870146027c04e859f12360344590854f0b9a115c343861f16e615e272cca231255395e0c0817506fd056e0ad888e9c2705f406f4c8d89c211ca0adc00b0112056c37d870f097221fc5508e130ef21db472b8e59112611b42cc856f191a05c42e44e59801602240ad86fb0e1e12e443f8aa11c261de43b680850ad605c40be85c90f5632343ee86589caf002c709815b0e1e022437d84b9112e1de42e188850a6239561758a7e9ca7167406f4e138016056c43f8c010e22223a0adc15b003933162ce812686e3134c25b4253851e0dc20adc00b0eda02140448e5302b61ebc5ad82530cae1de42e28373097b05cc0a94253801621fc54e88e31146094c4678a971109094e1e58e1282b7002c72988cf10fe2a74471876d006221d443485cd180217f413b888504a62d7c451862311ee14c42d885af0f72342432f8661032212f41e6815b1469094e005887f1802394c4678a9d11c60eac4448253198a228a129c00b0112183c2fe84b70eee21fc600828f0dce225c1d58889070a1734729800b110a233c3b982eb006221d44348c8d0a62188445983bd04a509d613a829e9ca71db4724c60714f5391e146826c9c7f16442a64e3d82ee10ba71cc33d1739383657988889b27002c6c94e098fba1e9a3cac3990f2930f65138c3d0add38162be84f10af5364e3f58d929bfb002c01f803d05d60bb417788e111121e145e84d9987da35261a6832a9a7f1f6c3e94c698e861a1a5f1c77f0ef52f660718334969b14346344b3d839610c2574c1530b89232e29888ca94ef143424848db859a102a465c6330af5231e1fb87d2917f0f3c51a48b7873231fa459c7db0fa922be3c28ae8914f1cac370400b8016232a450c5290af9226634886930ff91e962e185090dc1194e399864b0fb115de0c5818d0f7113ae15d82e6827b0344014402f87ee1f6200fc6eb1445003e162822c801b068c07d400b801e0034005801f111900b63f1802e803f003c006800b005a238c00e801f069a37f2017c3ed0fa500b6007800b001a00b41cc88d7003a1c14724402d805e00b409e86eb0d6104f6007800b001a04f400e44098d32352209ec00f001a002c7028e4880d30be4297876480cf178c3c8406583622cf2015c5d90f2100a629585d90a99007e5a688b700d222bc00f88db150a231a00fc00b001e003453b888900d2231c20488a7169a38240338065005600a42c58653117e0ef400f88e509d6173409e8127036207640cd86611a7e0df209ec6530016003c006801f11ca13ac5a688bf077a019c03289171b320eec3cf87a50faa1dc45f1401f94ee194c45f88b3027a14a4005800f001a29dc4448b4d116e01a446388af0b160ce432988bf077a22cc2a28409114e0bb470488a1113201940158029003e038c0768321024e15dc0d881d903362ff4330837d14320e147068cec917f22bc0348409114e0bb45a688b7067201940158029064a038c5ec8126916722bc20488a705da2d3445b8339005600a41e382a51b96103c07188b28ca722bc5a688b706720bb432988bb878e08841914653969a22dc457833905da01a446388bb117e02442a28653064a0c8c0768d4d043e38e271dc3f906f538e6294858b1142226400f8c410c4e286c2bc4d4d872a0c4413fc27f0815194e03488bb169a22dc457833905da231c2c588bf0a52151453b88a11132007c09e80ed064215dc6a685788aef0ef42c588a11132187c2bb8d371c722dd444c801f0ca61a4c21d87f88ca71b1c38d87d90ece194a09ecb4d116e22bc19c82ed00d2231c2c580910a5215144508899003e0c9c5c1857d0c4234dc3138837027a02c471c8b75086e287271cc8a1003e197467683951c1b2d4418840b1819602c245dc4091176229a6d6c6210cc534fe69f83ba97b306c40ec819f03362f6253bc409114e003c006800b14ee23946d688bb8b3a22ea6d6cb4d00ce01941ae83b3116e0e1c45783bf0812229c19c802b005236b253bcb4d116e22bc19c838717a60efc56081e10a8a0bb40488069118e161429488a11132007c205827f054a31043138a769c17) (ReplayFast.packedGroup 6 0x2f56114832c979f05f41dd4b3787fa2b2256ec7330fa12b2639a87d294370b2439d494b80be004c00a801111ad251e0238248927f011c123486b858e027602f809c90471d7c43543a187320e8239cc33b179d1cde02f817100e1185e39b808f0e71184e309806d0c2d01a63b0806887430e84411493b8b2a2b72499c0391435063e3d8818e925f0bbc7184719812e354a224c4490e3124ae3508e7a924f0d3470b492385fe375a02ac27d00a9230e15f88c2923f1a94747425383fa094a48dc1f31c8d154624984f9092d0d1602f801300220054471400d81760032051c0d90189028602f8ac8813b004c67c409393b2343c502408384221ad202fc94700be252c049893b01460284041875d0eae1f6c5ea40618bca153202fc05f0dd6018449980931276178c58c809c813f0e641a28ea2813b027449980610106251a04ec91f125602744a58ed3128d0276049893b0b2224bc050809f013a017c2f186eb166e249c49182ed0aa2246c1a98249048e080c10c8315018e311c61b4551927e03445c685510406115c35849279662249c59a8eae966f024c49d85e31662249c59a8b369dab006c2404061925e24fc0308d829da7028c05080830fd21d72768c78108da15ba767c2f514fd3b361ea8ac09d97178c5fb4e9987322e7619c8b9c9cb30c143bd4bb986220c6417980d48193032418a4b498f0a0bfc1fb832c965f18a42bf413d802e037a041c93f0dd61c1402f894a810300640a9405f80be2cbc499407f85de29fa02fc0931276020403f805f010604f45d28c2519722ee406f8d4f016e1e3c47f8a23070a249c4958e9906fa187c1de83e716912ee6049813d127e1e04041808100fe2e9449d8c25197214ec5d1c56f08da21fe2d3856a827b247c72c893f1772247c765820b10fe036409e8203013e027409280f51246288c5d1892a9d97247c72c891f014202741244ec98376386a5dcc93f0f02119c29e8ba50ade159c00c805f1772037a72cc3531cb13b1e1e58e5a9d8b0bfc5724c7b8e4631ea761c58b17593b062ce856a9d7f09ac3714ebd844e0cb275dc01701c12d661df8b589d730bb46b74de388f6378a75bc40d08220a9c1684eb58e521f8c1f387d2965f024c5974eb387da2c42758c62d15a93abe050809f069a0f842144ba385da028404f809d1c720c541c280c708522e8c0924ead85020a1c2084eab8c5e3aa61e787b89a1f16146874e858dea1e9a049c093126624bc2cc8e849d4f059c2064e9f87320bb41894e9982a22c5a6b7cd6f06251c662338718964b1ee40ca857a8127024c5928e8499630e742f6879097030e6c3c7828108212c861978cb10655253e2c38b7486c316bc3c684990dd61b82049c09312361624051809f06c21a1c2e68b2086c32e044a7891b0b120d844a58e9916412e0604980a30142027c4a38b810d0e187c3da871b0eb52e062e68b80965707e41c14b298a821dea049c91b01260d2c59548df8ec211e4034489f8b120344086409381261f844a3409392361624594892b0a52253c74f88df12360d844a58b2912562e042f585ed0126227c3fd839b0f1e3a961428ea381a20c62750c45b0ffa02a42a74e9f81d218f42bd4a498a86292246fc8df0126348c50c8e93879a2b2a57cc78d08ae2be267ac38b0f1d0d861b087e7128d2ea625a85c286c324fc67a8360972700cc0864b7385da0c8a1b0cb9306c238243bf893316e624ba5c9c94f06c2028c04f86870c3e02845c98946971f006406f4b7b8d1e1b421b0c5f706c12d263dc894e96670d6c1974add869221cc0688adc80c3018449f444f889e1202333c2810815018e3ee87aa80c31a64030894b014602840408083128e2dec3828e9280c301841b086670b9a020c031893f0d321a6c34e887f17562cca4a1c15107010186051809f171e0184341893b0b1601844a18933127e1dd43b48e9f0acd250e5c7809f01460184341893b0bc6250c063854d12862e3c2a38775010201fc041852b197230d42e249439286246c5c7809f01460184341893b0ed21dd42b589330bc616445904943971e027c05180610d0624ec3b487750ad624cc2f18591013a049c07185290afa2ea45ba4061971e1dd43b4808100fe020c0318583127e1a6434d869d097221fc2e18cb900c2246c4a1893301b23a7c2b749438a621a644a185d90a9a29fc186802a827b027c04e8337024a03d45a4406180fe02040418775171e018c49f86990d3612e42e18cb90a621a7443f806104de250c2c187890eee1da402f813d126629fc74f856f016a0bb41778923124e0e0c1c083e107753a7e236892e9d3b0bbc6e74e978bba1e325c7ce97171e24fa74dc7770ede0d341974b8f929e187c3da8699171d3a5e74b892f127e028c04e869b0d4a3224248487990f2143a74cc08100fe020c2f185d91276190c65c4e97928e028c05087570f861d7274ac5d90f193a4e39f87569d2305442e44e8f88923232746c5d917153a2e1cc83129d13161c4504e87825e04b405981009d0b028c04e80831d0224ba741c50f0cc53a0624a8de7092d2ea622b8ba89cff0b8c3aa45758ec615d273ec331001e0cba73dc26b0dcd39e6182830711c139de3b786e29ceb1dcc1be838303020a3c0384ce989c6060403845378a6e33a2739ce710c1a2ffc5638cab87561ea22dac5b50b5e06440b08caa9ce3)) (q (ReplayFast.packedGroup 6 0x172a7f9c2e11f893fc62e58175034a054a7f7c77f0f4d31162a18c4500212ec65d889aa9fdb29247eb85c29fd700442808e918a863a427f4c587137d3f9e269844508e13f9614f8070914b00844524a3385de28ca7f1c2ef19a93f866bd89aa9fbf0bbc7eec3871c553f6e53e89b69fb3023c2004fd797ba11140444fd5867a0c4a7e9c9950e72259a7e8c33d132d3f3e47f89a69f9b02ec07d4fcb802200727e4c64b0b863f1e2a0854301113f163f487589f5b02d47d64fc385ea33527e0c5410a86021a7dfc39913693ef63dc8a049f771e3c1c789a29f730fe41fd80129f6f3e7c3dc4fb585920b043714fb38fda1d627d8c1ad034a171a7d7c3ff07fa004a7d6c17102a52b8e1778ae284631dec100878504613eae29489d69e971e141f68f4a9f532a3c3d74fa78a5226727cacf9513a53e9632585c69f471c744f94f198fc21a025cbcb971e313e86502862913dd3e7e501862913d93e7634789f29f371ebc3d383a90fe13e6611382009f2f18a44f44f958bc627a22c4c58912b616344e845898b0a16244af4f9394461e344d78f918bc626ca7c7c3ad00e13e362e68f8d002a004459888889f1b05d42e6806d1cea3e3445183e716320d127c6c06b0ee606040ba838104de01b473a83bd0b9a004400a876f0f1a1edc3dc86eb0e36187c37084b71f1a17e44674f8d80da1dc40a485c5182a39d27c5ca1d06453e264728e2b11213e1e03884ad19213e160d481a307053ba60d180bb0201366e036806f07712ea63f68ee887a715045d443d187a20f4c50c48d38fd6366c46948a38026228a7c1c2d71f030fa42184f7f947a0ebc30185f711360f840a7842b085e0d3c0eb4df18a7637c45ee85c89efb17f429d87811a3636fc37d8aa102e605f46f885c917ba15ba543c51f150d29ae1058a6a998704cc6614f7b99ea260a7bcc5d316313dde3f187d29eeb03dc1ad4f73834e0bfc1c18c75051e09ba7b8c30101093dbe41a813895072a0c3d583b1154134fe3988d3e9edb08a419a4f6b87fa0ffc00a4f6984520caa7b3c66b0cd2159a7b2c0f706553d8e2ca89589ec30e642064f5f86a2012c0934f5d87c20df27adca8f0f593d6615d87589147004400a88a29a3b06dc68e4f57908e204a7aac4b51e193d4e403803285cf091c122829305cd3d4639987d89e9f01c423785669e9b354c3c84f4b8fe61f42701c04b1c053d26025812c9df3191477c4f478e5a3bfe16c87569c9f1e0477f41ff8dca1b840ff826c8e471c8c7274f45869e2aaa5cbc58b0c52178c3c88b97156d352e6a585c49e8714ec58b8d4b8b86052425680708cf30e6433c840d14462c641408e6302ce352a637c3ab18dd018e303877f00c53d067a089570682254a7a0c34b068626126ecc68b1bb21a026e8cdd1044e00fa138c28f04e13cfe0e483ff01ee06ba79ec20b0d65099e13380129e77181c7044f398ee234fa79bc3c5152d3cd655087ae9e670e9c1d280708aab1dac3ba86b508de15543d78f31875a0eac0384f2f8f561e9c1d68aa09e5b0eac6004f2b8fb639c2739c7e71ce5199e143866684ff0a0c13f4f2982aa01c40d283ab04be0dea674c0d91d81017e02f8ce89ceb017c73a4e7380be39ca738c05f1ce1364e02f8d928017017c0054dc580be37126c8c05f1b212a8602f8aa08dfb017c37e4cf180be33c265ec05f19792b9e02f8ae6954f017c553433380be0cca68dc05f1a3532ee02f8cba95f7017c57d4c9780be325a659c05f196532de02f8cb69927017c6494c9d80be3272648c05f1921004e02f80128023017c008401580be0052600c05f18012b5e02f8ad697ff017c5ff4b9580be2e52638c05f18e12f6e02f8bda962b017c58a4b0980be2c22563c05f158d2a7602f8a9c9603017c58048d380be234a547c05f151d2c0e02f8b02947b017c51e4a6d80be29b2024c05f0091011602f804480e3017c0384a3780be28da515c05f145528ee02f8a3a9e4f14b42978a1c9e4b1bd43724f2380be17fc2fd80709e431f4c43583349e3f280c1e589b89e3b1dbc3b88efe9e371df463c4f198c5214a42c585e3167e318c3308b8b1a121ee42bb82b50e313c5e01589749e2b017c51586e29e27017c2a08071147a12a42e14f1180be0eb41d5836f00e228f425685c698d31d046344d2180be00546904c75835a31d2787c56b0ade1664239460580be181430480709e1b1b9c37082c304d93c2e02f8013002200544444f058dc23c143724f09877e3c1e1a08bbe9e0b1a84781c2c104d93c0602f870518262b9a77fc05f08da34ac35686b31206138c14d80709dfb13fc22584b69df7006c258826e9df3017c25680710bf2050c2e24ef7803203ea77ac17703a93bae0d68eea9de70ef455f4ef18fce1d4a777c76d02920e02776c05f0ed21e8451e82630dc5309e1718c269dd706942e24ee983a61a22773c5e3154539362d985af03263932772c6471dc71cbc3e84ee185c210ca76fc05f0eaa1d4c170851d17fe2a3c3d6423d80be08f40244edd89ee34ea76dc76d0ece06ac0d6832e8cdf017c33781d118e21d6276cc22916213b5e14c837a9da7135425c4e1f8b0a387a757c1a908013a8e3b58e8f8b96170c0ba81529cf7123422584809c8f01ac30e4e31963226d270bcb191371375e02f80111b21354e62789d10bb2277267cc4f709a21492623c4df0c39) (q (ReplayFast.packedGroup 6 0x32763508305193944961839124a2fb19e445fc3cd117d2dae02e87fb10f628642878b6a9e873c8c7a1517b8dee12b428d84690bf613928bcc0970132103a7c7d17318de3e3a8bbc8770a1d45d683d89310b2224e28b9c37d06f605248b651718c5227428b7c62d0c5e28643fd85e9073a1e428b6c26300e13a9e1ce8ea70f2145ae51e8d4aa2d313343c648bf996222fa711c5ed0b0e388c3c851678fda45960e98a86a2c70ea43d651618fce1eb28afc59f22bb066c0b781d4a2b7159c722859d1a9d095e12b86d4a2b317cc7374f639ec626fa8abc71d13494556046864508a1454e38285f70fce36fa8a8c0f50079453e37588fea29b05d42e5514b867a261a8a4c33d1311451e1c7914585de0d92526ca4d0629450e7998f5ca2833e84823513f874a0a441bd513da0321eda7aec2ff1eb944ee7918b16a26744cc4e54d2187f60fe40088d20a27312e4748513782920eea89ac455010d44ce4df85e313853fae7f58a48a2631cc416d82ca9a430fe41fd8d20895f12bc7e44ee38c963b8a897c72f0eb1403e3be900f1b7d44b61d58a3ca2570c141c182cb029e004a4a1c307128544a634e869b1125449e2a085c50b8605242548070a24b054452482ab06fa172c791900b0302135430e51238c3e411a890c76d0556448250fca1f0111433e1d281fb219d109634084250d0544863b68dc506f928865108088a21723a48858210a23f004c00a8011112544768058d4aa2371de41c14e7985fe39e2707c72d1c1d30fe7da8c3ea01717d48054ed79dae0842453c4b3114d44666a783829b030e7c6c05117873e1e4288ac2ab1e4512be2578088a22712bc00a4e4780de391a888c9db13e233f44de510f85da2e326dccdb900e1443614c83baa2170a641bf51098d361a7401e51078a8200540a785caa20b1f543b387a8a2071cc43eb50efa1de08b2643cc871a0d16ee3bc85bb055519de33b842ea2031ca450a4fd78b9643e415583071fad43fe14786e6a1fb3ccc1bf50ef857e43ba52dc3ab14b543ee7fe89ef13762e1c4b350f9860a097c1c150f7931a178c4c450bfa17e27aa87ac2db085d43ce3fb82fd1671406e80d89a2a1e343647954da79b4e0c4a877c2b9053d43b678f87b8a1d726d444a898ea1d308a416550e78c3e2d8c4e350e589f614243ac50e38f6a1c744db889513211e962a08d550f4a418400a46df8eee170436f4c17860a305a870c5c921bf0dd437350c3860a430a86ec2250595436e38e897aa1b31d9c69f50218e621f8c81050d785da38aa86ac5c30b8a134c0a48070a1a726441e589b6a1a300f401f8337067a0cac470400b8efe002a867c25f04013c7e78f8992a19b1fb454050cb935a2a444c350c9a16a275a863c68f0da9431612f8070a18709ac1c150c18c3e2d8a85fc5e313a942f67d187b49e33190c78c50bb8e523e1a39ec6e120c21cf285cc53b206a37c45ee90b7811a3eb285aca010bc627b2859d0af135142c61a78c99115d42be8428790a15b269c55189b8821f0cb40878334a157163c4ac50a993360f144d650a78b8e429c0a9502d8f6a40b43dc50a78a86170a852ca23133141fe2a1907ea14702ec01e4d079a0e26aa850c9a91342178c4ce5037a06e2f0459f89a0a08341043db509f81ba15aa3d2c4b30f49427613382009a9300f401f8d48a1370f1484cc6291341425e1a389bca12b21a443a803121270d1c33c5091852a0ee2847ca7f13f542362e285c90c962f72845c191027541fe3bc8771066a027483f803e954b2744552895e84b30dac1b382ad04b142260088147210f41340385085871e0e644cc50838c861f8483a90818e521f5a611c173184541fe3bc877104560cd283ec0ef126538f60be8e3ca0f732fc49c507991fe267283bc42b085e0d4c615507597ba411432587d6a0e726e41df8992a0cf419c4c450719f3a41be5ef8764a0db1cec3ec506b81da24ca834c0b30079419e1df89aea0cb2f7c59c50638f7e030a830c6e105861b9a82fc33d0692254a82ec56b0eda031282dcbb3134d416600890549fab3f544c750579faa264a82ac013111d414e4ec8aa512cd4146662812b06a60762827c08b0e79413639a825d0dc5412e0a680849ee30c0c7b84fcd9b921fd26c8cd9104520cb419a83511f9941263ec90450b85411e80c87b4a08b140c5ee5043933241061e58982a07f1ca43ed8b5b207b1d9c3e9503b8396398281cc6a104ce1b8a818c143029a40c40385037937a2cfc4d950358b8640bc2e4503380223482818cd030109408e4f59023156d40be0d38fac9b2300446c8809d066940b638e9022a057268c1e289b4a05335fc23984df0b85409e55b8a7d13d540964d483c51375408e4d283c5136d408616d8758a03f00440a9501d85de0e3c1b5501b877e26d280cc71d13f5405e19e898ea02b098c3734ff5835a3fd2809cb1911c5404639486e286f30de42e5500f947a0eac68d500d93422adc4d54ff18a82006425a8ff0a01717e4038500994022cc44d350078a522762802c9d514fa276a202c08d0809400e192900181d62552580c7df16013ffe2c7858712b522de45b8ff7935227bc4dd8d1112cd22de7fb89a1133222dc4aa4ff7871e3fda7fec9a3154626d27acc2c91eb1101604784049ff70c0418180889ff3162c4f74ff78f2227bc4dd8c7f12cd3fd604681a517ba) (ReplayFast.packedGroup 6 0x192c8a651ed8fb647b250fcfc7143d46063019180a173158c85c505d8a7e417283fc54120fd3d7e7af81289c3f173c70f4edf8fda3b7a710c3471c4102c629780b0954f1e045534c978f02325a760c5ff1d81328e0358ca29eb71fa47ad51df8e6a477a736c6491cd943c61fc90f09fe71c347f94ff19fe20f4a79fc6491e7d33a629f8ce891a71df44694f83869a3e0a759c7851d65028e29f80a29e3b1d9c78e4c938d42324a643c35d190d46963f491a4a4271f8c909524b8d3a492a692c6431a492c063be8b009df7023c77d4d1b8efa346a1b8c44506e1017e14e805e928f0d4c4a34d0187863402944c09701321042941c6fb25054a1e3159285836a19823ddc3cd0e4e1eea941c77d1a2949d63be9274914f1bcc453526d8d321bec356926d0d5d4a061c38b9ca4ff11dc53b49378b123eac4b28f9f126d49f626b8712a4f713fc24a5279852a49de3ae8c190a4149d6927870515cd307e3568c1f08a949ce26b86ac96af14d45ab527189be1ab2937c479158949b67f3926ba0c249a648d86e69bcf125424b8de70a0e3f643ec4b558ef607d4357433f85ea0cfc5aa4ae98ed6004400a8ea3248e01b426a8ae8a4cf00642a192470b9549961de8738a4c70b14119504f811a413a90ad21512cd49864ed8b7f12d1497e0428089010e2d82247c0410112123a92ec0131f95496e0f8803ea4b3271c38e89cca4af3e8c4fc525593aa1c744ed525385260a6421752518b0e275a927c70f0c0236fa915c7d10fae1d9c915524da45e4752825c3d320961712925c77d0e22083435a52499f5601fc4fd52478a0612e2922c77d15421ebc35a8ffb85320eca5e2cbc51ff6490e03684b894371f742fb8d25245e490c3b587710a862d9c3ea84bd248a286a921cd250bee1f7492152458a06171a921c5c30666140c3b38a1b0fa949064db8341132148fe4d0899913063b244aa523d933a3e9c2a64fd9811a3f6291dc78507fa1f6291ccc570b8a0a6491bc17300e1389e1a28b431e151b5e3b586d71c1134962fb87dd1c4e38dc3b3833290af3494056418788161034151818710ad48d64c689890b26254a919c345077e39a2918c5070a061154044522f811a022c39d522d8fca22ba915c5f3240139b63f28e6c985f1ccc6175229a0163be42e15227839e1a0a5e4c0bb1792172c26a85c4a44b17348045223841e33da69bc6910d261fe44998d370af1422681c9089010d48863c085ff1e461bf467b828d0dc523ae25988ea9e971e147a587d8a0b3005482c521f8022223a853c16f214d479e3c287d50592479a90eccb513513c2617a8f08a2b7067c0d4812c942f3eac50b8992948b12b45224b17a2b62c5a90dc3ef07e2252a90cc2dd0851485e4d489d916d2265290acb7f13b1484e39883ef0fad403e382900ea4230fec04291258a864492807c7db201d483e3848ad7029244ea453c699114d48360cd816f203d482e2528070a41313542e55207871e3c2a902c7290de647e2901c7e3215d480658b8e45034a3eb28ffcb171f5a39128fcc6991f6a1b8c48d86b4a29b12cc8fc914d145146fe25991bea3af1bd48eb51fd85821bd47928fb50b6e1da474251fb8fb61ca437a91d70fa147e663888a6a3ef0e2c67a83650dd6351a8fac3bd0fad00b63c2802ca0fb161c4ec42f985ee0be483e51f38026005444751158b7244528f8c019097142fe85f89fc805f1e1401751ef937627bc4ca8ec912cd47b652b878523d70234047872f08021f5a5b0d01f002a2d828f4c3fd0fa5479e1ff894aa3cb3e547fe51e383a21a1a8f0c35308613e360098f8ca3bf0fe464e8086966f1e1459b50a591fe42928eec53b0fa217143b38fad0add474e008801523a5475e3b391d7147a2d6a3d2c69f096a1e928edd01311ad4766857897ea3af01ac394876f0ece3c541478b5ea3a300448e851d3a3a6235a898c3ef226146164e59133230947561f8864d0fad474e4448aa311c5474646b888911c6233c55151cf87f63ee400a801111c947368c289ca9d8303747604bb193560e1c5d851cb831206fa8e4cfab0ec9471e81a8e44a38b1d8c0484a399456180c51d8a390f5520364068870977f0d041e48bbea3870d244aa51c1857e07e41195171a2e22d8a820ccb513413bbe0a880889d8314ec7604a398ed6052451c8eee982330448208998891f149424751bf91d63d0a6e8c5410a8637428dec6a1040146ee4aa89571546259a83bc3a907c641dc1be51b997b61e9a8dbc34d07c20caa8dac00505f6078c8d9c36506d60f0c09d51b198e2463a8d7c305070133ee0d68cfaa35b1db4777814923570b041be466f85b61cb433751a984b60dea870c5fd0efe2c5474287a7158e2f6c0b98df11c893d6e581876b0ed21bd44538f5b0f5a17246aa90e120c20ec480f4f5b8dea12b47ad51a78a5226228d2c70d075e1eb28d1c2030631468612586d49ba700546e94ca398e21cb4651519f9e660f8c217519d9e621eb28cdc131146546661c383470815465e17789a0a32b14d43b24ebd86023af28c9c38f1349464604484b89f773eec4fb518f8d42229c8c780129eab006c34f8f54a31f1cb481c518d966226828c5c20904c20a7a8c4c35303a610ca8c3c69f096a23aa8c2c99b154626b2467c8e50bc6233a8c1cb19135d460673881490ed617127bfca3d05c23dfa8bfc2631479))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3b987670ede2724321864b0a7633443a9870715ae052499e908c88c72724326864b08c61f8c5f3911e88c714ec95b8cef1be23a44231878108ce396444944638292272499186430c9a192c99f89cb08c614840388473261e0b543ab86eb144626d2231c46318ce4ce444752b793924c8c321864d0c9614ec4e287811cb239142b380c70b4e037409080d915ae1ab43bb869b25d6235c47192b717a2282c74f513580de319c89a53418c9601c438b81490eae1d4c2e487c709720e0c15b930ea26b192c32693390eda0fe48d5815122694cfe3989058a67b192c0a4817d0b9246ac98784b8a26b1db43b4837d06f6170489a826ea6770b7c124829b0ead4ce6182801304ca3ee41bd5337885a42442185335941628044dc82ed073235ba999c64d0c96447a6cfc7a70f5630346cf533185de0e1c1a38d6ea65f27bc4d48d1113754cb60a68ed2a6572ba48ff532993760cfc4ca53278fa20fbc3f953259ffa27da991c7db21c14c8647f89a0a63f429498ec9a9146626ea98dc79113ed44561fc9115010d3cae3bf8f2aa6330c140ad53178a421d5a7eac9f71f7e3f5289ccf230bf616e412d82d50a4244e41bf53158a7617f43bf856ea22b0c1c88a5211837625822acc53b00320c1c0a8921101fe29242ac80c481fb0fec0a780fca62714ec2b3856d0bf623bc06c869f091d4c46006833494b30c0452c530f8c96193400a51bf8a76192c39984b3237e172c34f8eeea61b004400a803aa61748cc785500397be400c4c153078a764c1a984c0d90ad94c1e81a856aa48714ec2dc88ef0ab21ddc34f80c5010d2e4620087cf034a172c76980190036114c5c840df8a7615bc81a80df08a6490a982ce1306fd423629d908d1c894af671e80dea55f053c1fd864d0116023495785410b8a114472392bca273017c3ab4c7d98ce31f489c5303947a31f2980c2bf15b54bfe0458085060e4a9a97ec9bb0796265297dcfab0af14be62e08454a54f4a9c1c152f7931e1ce44b052f5932e1ce44b452bf84c61be43714bab82a22eac524445198fa1144633c06d18cd482612f8380975748245d552ab930a265487b92be81fb03f40ee81aea1bf0bb44c747038c023cc451e86031456098c955437386e61de47c78701095a1ebc86f85c686e71dec8b583730e061eba979c9d313f23e5c6b252f1a4e6052455086ad0f5e4bbe2358f30a4e7171c22884d324e548c62818e590b9605449749230a5db13fc2465137860a44ac1bd8383052a44da5bdcb7b13f5497600a925ca5d71a6c34e8086a5d31a6c34e8088943f2fa450f52e78e2a4ae250fca1f08c2022256dc30715b54b9628b86410eb60b8420d900b0d0d4b8e12582ca9887310c56b52e18ee61dbc1348b94a5bf00341c152dd931e4b6e1e589b4a5b30a6c10a52d7a35201c288dd1272236171296ac7711cea1712969c29125720e02893ca4904ca096c893808685a70b4c8cf52d18d32098c37e86e6a59f49f435684d700e14b362bb840ca4fb1acc14d86aca20f441c0a7912521860212883c08b011a441a25ec7ab075e49f425e52cb81a20c5a51ac8cd1212250451a4b8d9192241449e8a3486770cec5c652c985b208a41234e598d3a39628d5d1ab07014b1e3ae8753057a0b92962c69b0d3a2392961c603158d35661828d58a52f085494b52c190f6143a95fcb191329136624a849309b2149295ec26f06fd3b4e2e58ed30b892f5617f83f317a92d2e3d784e51e610ce619c8b4aa577180c51e8aa1041e1aba95cc29d077528e651c912ca56f00f401f8330a5574aac80a52b588ca1ab2959c4b31f8e1722958c5cb02921872950cb1d00263ee495052af8c9a4842956c70718251c56036806b0e294aae2de837ea5533b8c4a54bd1813a00546eb8e691cf22f42953c2ab04dd2036019880d08b54a96326924f87f61f5268dcd1b249e3cc25becb7d1ab944b63d3912d0f514a8e1fd92a0a3bf487c9509059163b477c183815116394a860a790c32541487e1fc8fb907f6005490f52a1811619348839210a53f0fe41fd8344a20f12d488351df8e6a09a48ef869f096a1ba28e7c3f9239d2ca6259872b165229a4044529d8f721ed41de871b19394a6e1e583390cf12ca634f8b28a0d703bc8354af98bc62be47655299947a171294bc249048a0ae41194d318d3234c27c8ccf51f221e3294ac7ed05b61bcc3968754a1b3436458152938a8a396c2bc821f12653da61a88f68a3fb47f469f529192361b8a5f7c75b17de1d52564c3ef159112f62e480c309794a3e008801500262392946c6990de63ed2945cb4f0d8b1b142be51f985ba083c4a3481d8b3e147c40e50cf901e204c3fb88470196081c18b50b18de61f8439487d10fae1d4c370876723f2147c7f343c3878628ca568c51b15a1018606980609a6f1d7c69b5051808e41427dbc7b11f6d055e00b8156a07f196c0c74f01835a3c025e2cf71178932de37a903e81630bcc0584b0f9efa32da469c77d0fd6234c5878a8e9f170c9407780ed1f150abe27a82ae96d732fc5b54c1f8d36307a83bc7b121d941462ce9050a06f1ec481b4e638132398a411c03910453ca616b9076891f00ec2474aa58b122a920abcf2902ad3c863c28f209ee70c148674427884e42c2780c08b1ee52b9e3be8f008ce31df4573466f8ce219ba5e2c2ff1789488634c9220a29b) (ReplayFast.packedGroup 6 0x3e3e02484909ec301b42348e309e331db48d692d69ca703642ce85689c6314ec2b38e531c89220e4c689531106261269dc2b712351f0e1f787350fad1b7e37e904c806f1b7c01b853b0f8617cc5498a2907a6170c25689c90e521f847b987d10ede1d9c6688f8f0de6422478c4cd1a57e3d0a3e1c03713921ca47188cd10dbe14ec7b0808d1a761f643b78f730bfe3c8c2fd8c710a421f0c3714f7387a6170c2e284ad028631c48184d3b806e27243948e3119a23d8404686df23f614ec1de8ff107e2067c0d283ff0352171489d8d3b0b9a1be4681804b111a0d5445b80d9024933463c086990de6229c66886af0dc61d5c48d82d911d13d867b08037139238c429d8f73145245342e6876f24063b8a7b9c0370dbe27247b08e310e523dcc3b487670fb21f441de8ff10fc6404c00880131e160d146fe91f6a0273ed437590a49ee738c401b86df23f61ca47c785cd0bfe3c8c2fd8c711a063dcc29091d30fc61d4a7b9c0370e521b7c7b987d90ede41327c7c53b07a640a48ff4f738a763fc415d9029240217fc2fd8c71262d3d8601b86df139247ec4e54f19a5221aba69dc53b0b9644ec69d86f905be1d5a718c0370dbe1ca47a18d1500de1be495f85210eae1dbc16f8d210fb136be34c927c9a2b1ccc2598a69237d2d563c08d148dbf1b7c321864d0c962d544e44d598fbe32f25e8d08b06d522e65e887851cd11b7e01b864b0c8627249918a0d0c9a187c36f89cb223e1b242d482a1117224b44d689c313360d1c1c382ef214a340460491cd16860c4c2f382851a5e205c4018859107636bc09d901c99e71bac85289f6923f1b943e1c28b0ead1b7e326864b163a447a231c7bf0f861f1c3bf85fd0c9a14ec58e8feb1ab24c3c0ad8be31f1e1b7c38086e50b920dd43d74037806e247c29d84630be6170c54989c9242633cc718872f208a048699583f1024138c63f2853b0be6170c91587d725ca2f726d1c59b1b4533ce3f283e7029e0524841933e96ef1e143ec491f96ee14ec23180370be6170c54989c90fc2247c28e851709722f749158731222648340d286850faa166c3b38d7c96ef118c01b89c91526053c29d85f30b861f8448f851d0a2e12e488983f92205247e3f08a930be63c64343859b22b9238e1fb8cf2912714345bb403791c617f401b85fb1e46173444991cd0fc60b844e58b1b24ed224e47185fd244a00de23188e31e4617ec01b891f0bfa0f9c8928892923f0f9c3f182e10fae1f5439787730a4244fc3ae489393ea1e04894927d08ce224c1068f72806f238c48f85610bfa17ec79185cd08c614ec01b8e31077a0fdc63f920f08ce4d147b09013128705445d592670b9613dc3ab828b052a250a7b0c9bb132a235c39c8339060e05444b380e3014538c6231912518fe483c233934523b500de47185fd0a8e00dc47185fd13721fcc48f85611e46173423191250faa1dbc63f84671402224c3ca820d1645247e47185fd1e4617fc2e6891f08c631fc3c0920f24fa1ac434d910d041e0a344a1869d111933ce18d878505fe00bc15587310e5e053c5e84c7f9c62272a48fc8e30bfa173448f89b8806f0ef41fc83fb07ee26e45059343130e00dc4f68a0122f20e647b082ed06724974110831318fe058c0da80a509ce33ca48fcb191401238e4e4908d0a76118c2e285c32212238c3f188af1dd2247c85c8d7f17ba41d43c08af50ad6105c171841b0b4e012c092491f8fc614ec23185c5024206948ee872f265504863f193230a7617143eb87d50e5e1d9c906932b1c8a159c0a18d4f02424cda471d10911c614ec23185c31afe1e045ee84f709a6111482289c926461714098934b20920ef47ec8bc514b21dec257891f028e1d5c03882cd05be32a498e90af263f4c7c571878b081626629a5c76f0f0a4d2c505899b11fe36a4539534b937626544d483bf2639238e88488e313894d264dd933113514d1e5ef897f264a42943c592b6a213272429d84630b8a170c0a4814f268e44243f183e7267f1f5c3ea933f0ede1d9c96753478a7635fc7f690d50f022b5c9a2c69d041a1aba884c53b08c6170c84685c5029e444c0a48a4913924c8c4e2878115ae39142b392cf0d62031c6a781210ede1ddc88492e90d3a496c1988345129637f45058e8aa67f1cbc99f53439cb6261a89ccaa100e21ebc14c86aea11b118c84692130a76170c0478bdd011644e48ff93358f0227d289cc53b08c6170c0478bdd0b8a2eac0a491390f024bac967513988c6423490989f4a11b423439893230a76118c2e1808f1a762f7404585c5026244e48ff87670fb20ef415d93338eae1bac98f51398e62023c1fc8149224e1f643b9837b25720eec63382d5262d423684687f30a76118c2e1808f17ba022c4fa878123fe0fe43ea8785266a261a846c08f0a76118c2e18bdd0b8a1dfc98a8171016a27d455092eb0d59118e4e486430c9619345aa89c908c617349919333239a190c325873107f244e252cc78514b1118e4e486430c9a192c2318b55a11a447a231c9c908c64c8c321853b138a1e044718df108ce11bc326864b223e190c325852116aa1bac85289ca96ab1cc43a987570f7e0b54038814725d62d5404348e38f0214ec7228567206a169c06e80d9259e1a6c34e88892662238a95bca0b0625423639887e305b62fba239c7850669118e23189c50f92)) (q (ReplayFast.packedGroup 6 0x12e400d80c7016e4c8c08e82731ec237749a44f618e620ff475c4ddd94161e3c1c7923e823b02dc16c8d4f018e14ec1fc8acd267a0dfc1ab82eb057e440a01fc0b70e6214ec01f85ff1e460b546ee87e307de1d543e9805f0ece10ac2178c99024604742b64ddd816e00fc9918ddd1e9717349924eb386a2011c9644e6ba0a20d540944ddd816e00fc79185b90b9a4c8c1fc825b06fe12161c2931a807f02dc3988eb30ece00fc3f18e6a807f3acc3b68767090a157c05b9323076a1cc401b83fd0fa600fc61c8b3398162cca01fc53b0b3a15a481a80dd021e420c115803f0452123410984a90e9a43bc038455f816e4c8c01b855f20250136120804d0595157e29d859d0ad2031c81a90830926011c9a34485816e14ec01b8eb30abe15a42ce858307f21db439893230c3e12148d582ab18ce4d0428689e912c22d1c4da4485806e14ec2af85690b3a30e41fc8eb30eda1d9c326864b090a364459944858a7602dc3258eb30abe15a41fc873126461214043848784ca44dc1128978890b00dc2ce83570b8202dc3b487310a76006c22a8485090e25e499d92968abf3acc3b6855f1a9e384c8d5455f87f23acc3b680b7264603742af8ddd2355157e75983f90eda1d9c326864b0abe36444bc455f8abe25e2764d0df1fa9157e05b855f018e0fe43258037008e3a0428d8f19070a437c95b4eb3816e192c99180370a76159c7188f611c8a167403580c71c2605c42e484b90036114c75982731d921f8c16d83ef1c793b26398934920261e141fe877b05d63ae46549325214a1e2c1894eb985b243a2759ce45018e02dc398932307f246ac5668a4305d61f8c7ea4e3b8ece2b2205bce3b016d386e023897892d7011c740448f97be0c9c4b540b7806e123c05b4dcf8486091416e835691df193432586a100261cd44774daf8dd63eea6aec46d2025356e99489a8816f4cd405b4cf78f0a3572645cd152546004206fc59d261102de06f80b71e4636bc4fa4c498f0a356a55ac96718922652292c08d09663a3a231d3270fb110fe1ab8240816f00dc05b9335162d02de06f843f016e16dc2318f230bfe1e0434c92210dfa33dc39a926888c7192c05b85fb0a4a037c01b84630b3a2ad43b488ef0e6a4c3c80d446388c6192c05b85fb0a4a037c01b8e8b0e6a23bc3bb844f1f1e373c6458e1b09193a2e326864b20b1386e39a92430d4223ba55ac5fb01be00dc29d859d0ada036455a873511de1a8498940b7a66a02da6e7c229166e3acc3f949279fee1b7e50588ff200507d63b68769213902de21f84630c9a192c01b853b0ace167405b894b1e16224490382ef124d02de21f853b1c8a40d406f84ad096a118c326864b006e1cd405b876f0f7e1e143e689f503ea036c36f807083eb3914063853b0ace16747188e13010e05dc81c86eb1e7a0d642168bdf194e4d2447f8e8b133102de06f843f0a76391481a84b513ea1a643bd80b7010e07d43594c0b87fa3db22bacbdf141648fc6e791ee887f118c326864b01be2c74950930f1f9506ce29d85671c8a167406388911902302c70d8535087e15d423d81b31439118e06f85fd262a118c6ac89f50d3249140be8c5688c71dfc2318a389c7738ec01b40df806e037c71dcd8713e9037e01b80df091f11b44fa40df81be00dc4fa8781162e123c2fe92249bbf083c1204cf989fe112c7694c5fa45e06943ec4c1f86a6317a510ca21183e01c48c881430029307e03684a9010a054a58bc53b162d2e961fc91a8949b449c71d4a0f8ede1f52247c0df006e27d43c0846d183e17f4247803708da1e0429d87851e960bfc1fb877b24621cec89292ea891f037c4fa80370f0211b460f8f230a76283c2478ddf02a2172c67c92ec891f00dc4fa846d0f0214ec507856d018e037c60f85fb17562e943758993067a0bb4526869d0d36123a507c0df13ea00dc3c0846d183e17f47918a0f0ab300dc2ce80170ab1377e01b846d0f024ba493e4ba5806e037c4fa878108da307c5d28dde941f283c93e4ddf8bfa280260fc53b0b8a29240a48e30979b0fec0a782aa941f1a6c34e801c81bf037c2fe85cd141e402255ac64d0c964c3c009848e941f037c79189f50c9a192c92e83f904b62b6c791803708da1e04975927c8e2b259c640899486870d0c76440df93ea1e0401b846d1c8a14ec695859d0c96353c2e48cf9141e420c7be8ab5179a037c0598714924f0d246b747158e2a249c7c747159d7228041c789a681bf14ec3c0846d1a56167471880df0e2a360a55ac9f50f0214ec01b846d1c8a34ac2ce8d4f0b923df450790830c9a192c1fc8ddf183e0c1c05991ab070a3ae455a8f209d73264c82f8eb8983f1e04236908d04ca096c29d8c1f010d377e3f98dde9efb19343258037261e00447b084b89bbf1e0401b846d1c8a14ec695859d1a9e0fe484682c30fa6290c0be8dde941f14ec4fa8781006e11b45808a0f179b26e499889a6941f27d47be87bf0f8e1e0401b846d1c8a14ec695859d1a9e19343258e59141e4c3c0089319254d283e01b89f51efa1f1c3c0846d211a1efc5808e45018e14ec695859d141e0afc4f6896513720d240dd8e1b020e264c0718bcca207282c12082030629423656d853b0ace39142ce8d4f2609422e3c689f6a107112c64444c58996131432f50298cbe27ba80dcc890919404e4c7901b25ed) (q (ReplayFast.packedGroup 6 0x14ec86a8fed04be0c1405b803720920dec3b3829d052a326c2b540c18b3a386c24a40bd807e02dc991853b017a037c06087e302461cbc09085cd0bfe3c8c2fd82e116c20fc43ea876f0ece49f41128235920e27dc3c68791231a1bac1c2875d169a10ba112c1c7090a10ba090c0b70e5e0482091c0b70fc600dc29d91d523ba17fc79185fb05c22bc45b040c181be02f401f8037016e14ec06085ff1e4617ec091878115ae4d1493e86b10d360a4c92f820d0e5e14543ab420da65a2d820a6d1bb1ffa4cba091c0c10b9a037c07ec225016d030606f80b726460ed405e803f006e14ec2e185c5162e1d9c3b680c1001a03f4091872f265605340d287d5066a0cbc3a0874906b6089c11a82751441048e07e853b007e171401b80b701be170c58b8767018200343c0876d02624c8c05e87d9077a0ffc8898123203e145425284ff00e212440ebc04905be4cca091c06d00d637ac25c851509fe1d5c248823d05ca08ec19840fd806e14ec01f85c5016e037c2e18b170ece03043c09012818316742b480c11f5a06943ea87d90e8e39ea06fc0bd007e00dc05b80fd01be1f8c45783e70ab21f5c3ea872f0ece1dcc58b85ff1e460b841d28bcd085e4ce42158015261a075c0208123092503f605b80370a761e049078b170d62360c79185fb041e083434d89431119037e05e803f016e037c5be85ff1e46238c2ac82730e5e03f48f94273806e02dc01f8b7d1e46238c2ac80df0bf602f499186a304e5156605b9323006e14ec2ac8b3284e70d5c79185cd23e6145461c82df0eae1bac14d8241043209ca61cd31b1f7e25fa5bec0bd007e14ec2e185c51492053c5be850323e52f26137892296fb00dc01f8b170ece037c01787d9156b0ef497b4273956a1e544da40df817a00fc01b80b70a76167406f85fb166609cc0a783fb0d46172c73a87d519f21d1c2464b339756054406085ca84e700fc05b8037017a167406f8f2311c617fc99182728d47053c1fd8e750fb109ce2ce81d923e6145424b80471d920d5406381010251037e29d85c30b8a29240a791130182004c25c8041261a146c55940c18a2a4bb205ec0b7264600fc01b853b011e022c3989213017a17342ff8f23018248ec139801917923b4c7d6848701be2b5c358820f23b1121e0ec859d1cd509ce06080bd0bf617fc045808f007e14ec74784b908a609cc3c092ce84e702dc05e803f018217349098225a6464c9206fd1bb1ffa356a060c0b7017a3c8c2e6803f0e624c8c1fc87d90ede1d9c3b9927d090a2e9205ec03f016e484c398808b006e14ec2e28b170ece1e043ec83fd07f23eb42b4859d202500fe06f80b70c96193401f80110e6214ec06085ff1e4616e42b182d5017a1f8c1f787550fa6017c3b9842f085603140898c98817b00dc05b803f0c96193400880df0182005c00c91150b9a11b430f932321f603042ff8ded016e4c8c01f80170c9619340088019222a3c8c16a80df0ac2158c2e6803708da1cc430f853b0d4609cc05e877b0f7e1d6c2868a09090d047602382428183037c677803708d202dc325864d007e00443988df1023a051c03882d501821f8c1f7875b0fa612243b39306818302dc325864d007e004401b80df1be2051c991811d01760304677853b206a11b43988ded044a1d9c139855f89ae404a139c46900e20b542368cc5091633cc3ab4225816e192c326803f002200dc06f84691be2051c03882d5023a11b46778731260e1224831875a81bf14ec01b803f044a1e0406f8907016e192c32680110e62006400b861f264609cc2e685ff1e46445456b82d50eae1d5428687e3090f42bc8144273816e00dc3c087310032005c29d811d1c8a036c81a8ad709721ac4037851b1dfe0842112c0b70c96193401f80110e6200dc29d82250bfe3c8c16a82730fc60fbc3aa87d300be1d9c21780df193109ce01f8225002e192c32680110032445405b93231e95089605b864b0c9a00fc0088731003214ec08e82250fc60b6c1f787d3189a1d9c25c91c6844b192c01f864d0022047429d80371ca602dc3988019002e08943b3876d090e0ff426b800d0b9212e4037851b191209cc2488eb90091135e1fe8b32890f192c01f864d002204742af42258a7600dc01f8e5320261e145be411d803202dc991803702a23a4418383f906fa12e428d84d72042319a01fc64d0c9600dc01f846d20b200dc01f845f08da02dc9918731010e04742e68f230b720b5424393250fc61d54375908a84130b5411282090481121e1fc90f8823b02dc398803f19de00dc234846d264604743f182db07de1d6c3e9875509121d9c3b98717227e4c1a08ec03f006e117c043846d023a30e42439013190b1e141fe822b06020cd2243c0b70e6200dc236864b26460fe4243411d807e37c401b845f010e02dc236811d217232140b78e131d6625e2709c59d122e37760948cc5008e0d5208ec0370b3a02dc398864d0c964c8c1fc93390292099495c83bb1bda44dc16a822b044a1d5c1aa848b1d0d00fe326864b0c3e02dc01b853b007e4c3c6e9801311ee010498690590f021244286851b0972197c2e685c91c6205c4722403f8c9602dc01b853b007e1e049758e4f1b061acc956927d0b0616743758ad71e4639146a78e130b9212e400d821105b204743f183ef257904763258f230a761e047228d4f0b92) (ReplayFast.packedGroup 6 0x28c1ab824123b1028e07980a28223003401b80b7007e013405980fd26461ca479185ff18e2044468185cd23a5044628a84b3123d03f679180b70e5217fc6388d032646345466892a304c61dbc3bb809d261a1b943ec85bd1a420e0416f910d0485037e3fd8d76816714ec0068a29009a00fc05b87291ee64c8c4a58013188a0f4c05987e30fae0f9c4468f0b229e39fa059c53b001a28a4026803f016e1ca47b993231296171409880b31e162b8c1de8b77261502ce29d800d1452013401f80b70e523dcc991894b068a0d1c1cc8c4507a6004c6fe8dd70626031c18882030076027401b85c51e86334447181490ede121c3ec8dcf1a41013601f8037016e00348bd8729264614ec0458b1d242648ec02685cd0bfe3c8c63881d901be461c651825d05aa463c3b787770d3216f404387d9077a0ed414f82130166167406c80a30b46038c19b8bdf064a2654061cb31130502ce07f8907018a031c2ba404d806e013423680b70a7600fc2e2800d07a61ca491d9213163a022c047917b01661da43b3855b01be42243e887d900d6051c3a682c5010e379c0fa8217008e404a059c46d01160484809404d801a2c74045853b007e17147d683d3016e1ca491d9213011e00dc8bd9323018615bc3b4876721121f6437583bd124d00fe05b800d0e52187c325864d007e1f8c026930f0022374c0098c8910d221d447b80b30bfe3c8c63880bd85c21d52059c0b7009a1ca405b802d1cd200dc3f180b308da4162059c33d00264c3401b8493036616743b3889124ca1f4a026c0b70fc600dc8bd87290a760b6c1f78ac901661d6c3b385ff1c7a3914244856a807f003405b803f009a3c8c2db8ca2807f00dc01f846d1d15013605b9323017a0ed401b803f08da187c006917b0e52013405980fd01ba3b043b487670fa60aec160875b0dd214342e081830362282433189e881fb003401b804d166e02f46ae803e816731c403882d50ea9013605b9323017a0ed401b803f08be1934325800d22f61ca402687690aca037c05981db01fa060c04385c10203099c37440b3816e003401b917b009a1da406f806b0e5202cc01f8565264602f41da845f08da1934325861f0202463c3ab90890dc6021c10a850d0916060c48781b1048625dc2c58662820302dc006803722f601343b480df00d61ca4059803f0aca156c3e39323017a0ed4236853b0dd6040400b814701fa417410a85c901c6044408980f50db6092450582cb0432123a080c03708be02dc991864d0c961ca4043826721ba040206fcc71210d02ce3a782b70dc501363268037016e003401f845f0242076c99180bd076a037c3df87c708da1ca429d80b301fa021c3508c49009902ce01b80b7001a193401f845f024202f4236917b0e5214ec6388071231e326c82680870ad61ddc059855e824333a476091b1010d037e8bd874f05aa463c03880871d82076c07e40bd806e00fc236864b016e003499191de807f193432580b7001a1ca401f80bd0bfe3c8c47785b718e2328c372809d261a246c1458243206502f601f80b726461934325800d0e5214ec05e80df261e00444a580131e160d146fe93310ed21d9c3e983bd23ed037e05e80b7264600fc006872901862cdc06f83bd05763fdc3aa86eb0dbd037e39487d30ece34c480940bd807e02dc991864d0c960034394853b0f8e1efc05e930f013a00446eb894b00263c2c1a28dfd26621da43b691f7066a4c2a05ec7c7016e4c8c01f83b50c9a00dc006917b0e5202f406180df18e201c48c7825d209a0a7c34c82131d72404a06fc64d001a030c0ed80b70e5200dc8bd80bd0f7e1f1c991803f076a037c3b4876d0f0203f407d84d7009b0d5c48383b50aea031c0c185c10dd2418415f86eb009a0406852897e81fb051c6a040df801a030c01f80b70a7634c42b7903501b612d40438c492025030e05b80370a7616742b385690ed20374638904d217502f629d874f05aa0adc8c787a500e21b8c043876901b615ba01fc64d0c96187c01b80b7001a4c8c58e92a119164c3c6e98345261a23dc0208491092614342ce8b471121003601f8037016e4c8c29d80bd08da117c234800d24261f8c06180df0b86172c2e685ff1e4615841708af1203e48341068ff5010a10c43ea842f0ede1dcc138829904620d4c11a40df8fc641145ee851515e21d4c1708716818702dc3f19213006e11b429d83e70fae41d439785cb029e4162006c037017a11b401f80b7264614ec06f800d208a3d2c2e140c1808e3312006c0bd001a173406f803708da03f2006c0bd01be02dc991803708be11b401f853b0b8617145ee84ff026202340478515018200340808785178a41241de931d029a030c0358deb028e1d5c04482cd05ca089c1988337263d030e1de813108d211b403881530186156c0eb8494820300dc05e80df1ab9030601b803f0a7602f42e18bdd016e145427f846d0181037e01b80bd08be11b401f80b70a76037c82287310e5e172c5d5814f20a9037e01b80bd08d211b401f802f01be17fc79185630d4604042438ab5005e0d5c01b84690d463c8c2e6845f08da02dc991853b224a3f5c2de812123e614542858483267630e2090c357010e082461c4101805e02dc991853b1dd2040418392d31285037e01f802f006e02f423680b70a76170c2e28bdd09fe14540608d4f156a)))) (q (q (ReplayFast.packedGroup 6 0x4bc20a9c7310fb61f5a05bc389081609e41b1405b80b6178468c81e1168500de326864b006e004c98780111ba6003430f80b71296233c006928f00260044020803b0b0a14a42a5865f08ae29dc88f40b7806e192c3268013261e004443a88690062374c6eb809d001a4a3c30f815306361e1445c8f0b003a02dc1a283ed16061db419a40b785de16146f48347070e34047158313170a3594065847b106603c41e0882f1a9a02da0a9c00d0c961934947858500264c3c008887510d200c430f8b851aca11ec23c8153068a2c0482c4153801a4a3c2c28e69067a0bb47c580ef01da0f1c69b8b38807f00d4419403782a600dc104803f001a101c50382a10c3e08540a6803702a606cc1048735005a280210ac735005a27b2104c03f006e2c7400681530366281c30f8215080e0a84104814d8bc614a46048b5d1aca2e146c7865f0cc213a40a64209929223544d482091329085601f8037163a003450382a10c3e231449c898d1342082617a82058a521d943498d6520d62e1201fc00d13ae003401b8153036627644e883ef140e1cd430f87e305b600fa0d9c7df1c7632ea0a9c00d140e00dc58e82a10c3e081410b822502a626ec4d985e311e23594604847b03662d720a9c00d0c3e0a8401b8b1d140e081410b85a9042a0c6c11282090a5235948c28b8501c61ae41188ee706363f7c0a942318f0a25dc3b282eb181508264d090a1170e24944768d6508f62d745c29287041108962d4800d0c3e00dc58e821513a226bc4df89d312e61bcc7598f4712b614345a342158d92061c11282a10462359401c847b08f22aa48ba8214846326844768925135242846b2847b1d964a1c32f8805098a4b020c3c9af13b226744c4838b20ce0d0417a8ea707220d941b38ac103ce34a40c34217940e1fcc59b89d71aca00e423d8479042e08964d989991a3e26ea10bcaa922ea269c10acf09041b265487b8aa2840b00dc10691d70409083601b820d0d3227d2106c037163a1cd4326864b13ea3c6c37d877d250640e48268f550ce2080c7e08a3d010e1efc3bd8c5719ee0bac1c28a0b062108266978832840b1cd43ed91fc807f1d543ad86eb0a1a081201bc00d140e00dc1f782a10c3e00fc86c87310fc60b6c01687550eb61bac2868209041a27ac85f865e842710ac2188f33053a05e41dc420d8a52101c5548b851b1e35948ba820d040a263417c8a7e841b14a44f7899508f6197c3318b7901de179438c420993a22764102c78f0cc60e1466e403f801a281c0bb803f13f6432450081f58a5229fc5ae81ef861a1e420d9cb85029a198201fc61f006e00340bb8b011f3a2e14071803f0366075e50b89a6836700fc58087df07de1934325878502223c8483f886b057a1db41958afb1a0a109c25e805f085d00fe3ef83ef075200fc52f87ab058640f20bbc00d13ad054e4bf89671d6626520a6c189020a1c62091c38b181233d437786ed101e02cc3b2857905fa0bec09140b3906a1d8c29a8b5704aa46ca01bc00d016600dc503861f024203ce29480f313d6269468f89fc81e71a3c90e9041017b178c85740b3801a00dc0598a070e620a8430f87db01e614a408880bd119a25044db89a513222e141df80ed252504463c291e8817b003430f80b30e62281c01b87db01e614a43479041017a14a434780fd996a268a079c9d113a602f666c87050efa143467387a6806f003430f80b3140e0444090852905422aa46b28b851b1e45d40a980370bc63b2c32f8661098a13a42878189145900de0598111001a187c5038121155235942948d8f22ea054c5c280e308ee03cc15089fd13761a3c6f4847b08f227dc0bb8037132a03b40778a53017900de325814d07f200dc3c282ff190a03f419a8087057e118497c838282ef11e423d82f305e224cc3fb9287036a21dc2f08e8282a714a44f589b313de11e45118a7f1c461bbc37682f305e228ba090c8bd126223e44e889d5184226bc4ec8399068e1e3c37786ed1812200c40b880f1056217c09087650af20bcc178812388f21fda090c7630a6a0c4c06a81bb1d6d03ce0068121137e03cc4e591cd217e178c294868f208103ce09080b30e62192c3ed8bef05b20aec79c8d3f0ede1e1493a80f28243192c0598121029a003408889bf0246270a0a6c76f01fa4baa091c3f9006e192c23f89cb0bc63b2c57c879108ae44d41c28f18824300340598111226631fa088c3f9007e43c207ec019001a0fe40a883071a7e31f48d540f3801a274c4d18bdf06aa03cc4da8fdd12c103ce025800d0b4219343258e8703b205bc0bb806d02f6380c2e491f1122d02ce0068a070c3e27d44eb8fab13f626e43478cb51aca2e144d380e307f200dc05980f2817b02f44998a1904a202da059c3f913da23444a2800d13ae0a8417982f105da24cc4c992870f0a42d43be80b281e71a3c00691c881670bfc059877a817b11ec6f4854501da24cc50c81ef040a02de67687fb098e197a059d2eb26020cd2051c2cd25c5013692489a6807f28f42dc8a5a806f1de42df8a611f81003601b80b7001a190c3f09158801b02dc0068729016617fc7918c71007e1f8c05e403f81663c8c05b800d0e5217fc6388d03230e1734026803f006e45ec99180fd0222021481880a30fb20ef40cf83ff1d5e22dc2ce80d91bb9028e3b787730f0a1b8c119891b0516) (ReplayFast.packedGroup 6 0xdc8fd89f4816700dc026812101661f6434c86fb1e221b8c8bf8c5682431d9c3b88773147245ac3e08c6e816700dc02687d90fa2487c2598a691f8e3f248b5879b04c61b92026c0b3024200dc45787e3009a00344eb852913da28042f18e2913f607bc53f4121847a0134059800d02420b1413382fd13d6347c4d242f9928e07c411942c5806e00344ec8c21133a09d64e9800d13120bd43f19149071e23fc375876512e639fc3c88a730a4e173410185c3208a1ac2090ca0713ae099c09089ec847b003401b8a07009a02cc13883e7058a09d409087e30faa1f5c3b787670ee21cbc17d82f9047a1ab217dc00d17ba172c2e18149188d0be62f185291f3a38a40f78764824304844fd427587ce016c01b89ed0fc61f543eb87710e5e09d46e942c587ce016c01b8a010fc61f543eb87710e5e252c13ac14f25aa3b4c25485ca84e3010c4b94123867a264a090c5e30a521534011878d053e35144c982ed147e034c37686ef1672204c34a8d9681e7204c40787fd04ea03b46e540df82760daa059c04d01be02cc07940df809a02cc0068a070b5222f449888f913a227644ea89af133a308455185e70bd20d1c1c5878f02461bbc06f8e64816702cc3c2831b001a013402d8037005e0fdc17f87d50fe61cbc45c814f08a20482059c00d009a16a40598267036614a416290bf04e22692162c1b304ce1a3c162898516d22662162c2c521ee2a8c4c142c599fa0be20d9c99d20ce06ca090c14f07f60df2059c00d009a4aac0068a07009a02cc09082c5058226da162c2fb19fa0b144f542fb858227f2104c149241504860068037135e26241a0823b12e626fc10482fb077a27644d789d10732399409042fb8e5e003489287d9258a1d9c11e8a1e8413016c01b800d239e4a3c89292af029e4b14182912105560df498192728167275c4dc8a01216a2c62026c00d00b600dc02687df16022ebc059820916061d9c3e887d507e2295c57442099f3a075a059c7df07ce0ea43ea91050ece1dcc89f8a3d15b10136059805b006e01343c289fb1166295c1ff8faf1ed6004444b404d8166003401b878506aa295c02680b30f0a00dc1aa8a57001a016c17d8a0707ee2724104897c86ab1a3c006803700b60bec294878506aa0d8c45983ff196a3c2a1b1c78506af0af483643558f0a00bc1fb88b30e750bee3c289d71166295c1ff928e85cb0a3413740b380b600dc059899113f60bb417282fb13e50b9600689d5201e3e7459c40b385ca02cc17ec68f20c90bee8f687db0efa49d43b7877511662e443e842f99f862682172c05b006e0b944c987db23022b1c8968767254a295c73442e5941600dc347800d140e02cc162829f05fa26e44e4897d13ea0be41048d1b05ca1f1411082fa85fb1f6c8c0900f158e44b43b388b314ae487a172c2730a5208945548945139225f440f8209077a389416a821f0d7e15f418f82e485ab1b1c46f8322841327d402d803705aa1cec10442f98e361af417c82fb939225f410483bd1cb508264fa82d50fb21dbc10442f98fb646043e88ac70ece44b2172cd4d188102ce01b800d0b5222f447c89d1184226bc4eb898906820bb4172899d077e2b0465a83871c4235348cc822105a202cc42d42e58fb600348c08ac7225a1d9c4598a57239d09ce23d827285ab0b943be87d90a060b542e68a3d16ea16ec22b923085ab1df452485c725d20b52172c7710ede1df495d8a490b8a0b5650f814915410b164c682c18d1e2e2215ec3ff1f5e3dac7e5429f807200d4450427985f643ca13ac81b0fee03b470242738c4e3592128c9a5077e264210ac039006a3a220fac0e3179506ce45e893113b226744ea89af13120e2c17a83411d4e1e3c37686ef06ce215c192405b801a06cc50380370b5207d412882150e62484c91d805b017a02da138caa3136e3b3c4c240b78a5226844c689b305ea0efc59c8a7f0d1a47dc4f5405b8a520a844a488d5122227bc4d4899513760bd41a083bf17d60c941128e25043e03b44998d650c4e206c40a805b1076203c056c0ad016d08562d4800d006e281c0d981f504a2085413887350d32118c3b38a0115f227b2138c1f50469099e4fe868f242d094645e893111f227444ec899d13ae1cc4909923b135e419c4c4838b068239940c3868f0245085601b81f5001a06cc4fa9213042908ee00689d2842f0d0473241f5801a06cc0478037163a0fe40fa87310fb21dbc3b38771042e08ec11e86ad17ba137c958423d95ae1c1c0a492d48477023c88d85c302922f749674217806e484c00689b513ee3e5458c41f5842e06cc58e800d140e280485a81f513f5085e0d9803707f2449400689d913a64bac4eb8731242648ec3ec89af0ece085a118ca6d041e01c210bc217131108963158e34842f0e645118da91c7108568f289f68367085401b8153042e26e44d381b30461085601b8153042e26e41fc87df07521f543b98214842f00dc10b89f5044a08d64d38231801a4922112c08b011e1cd434c86fb1e3640e48268f5521123f0494c421787f22c74203808f006e27d410b82c315b64bac104c9c9041225f210bcd1b0efa0fe458e808f0fb21dbc3b88773175608543cf83ad0f3a0eac89390d51e261ad404381f12256082c17441538e621f6c0a98e370fa20aec3b3875525860cca10aca4d174a28f2104c77d2576)) (q (ReplayFast.packedGroup 6 0xa5c80586870b8617140b7920a84cf251448688d11f56264c2c38a7f0d1e0d0413c806908f20af42be888701de0c74402871f04cd0b06006928f058222e213cccb104da1e3c3c6839b0bd6204a136c6ed0dde204a133c5870a5201a416a8479063e15f211ac78507ee1f520ebc0370fc2075c4fd4209802a0044009889683af075c01b87e50fc226e20ebc1ef041202c401b87e1001a275c2c389a707163eac468890d128a1f9432d87b10b521e3c37686ef1962203c41281d7046a139c15e868f14fe11e413c42358f0a00dc321835683af269c4c981d720e60bd436683648413082401b87e113f5082610480370fc200349284209806e1f943f089b9006e1f8434788d1121a2514006865b03de1f9410484e713ae14a404680b10c861ec42d48b39196208d47f584af04ce077c58c89930bd600bc38d826d0dde204c407886f104a0af423c8ea0857b4bec2be81970c7d09b63c78b7b070a092c4914267806e1f84347800d1712275a11ac5cd1c2d082601b87e10162190c39d925d07f6053c13687d883df02c40f78235001a08241338785015a4aa45004209816207bc11a80370c86280414f894b0a2e3b8c397875b0ea61dc414b900b0b8608242e2429f806e190c1fd814f254a09b696a87710bea171211ac235047602c401b864304da286c700915320b109b611a80b11a36416401b864304761f542fb8d250a06170c7d2876b06de2d9a11ac0370c8608ec3ea85f71dd606947d8876b14ba45520a9c38719fe433a05bc0370c86349411d82c90fa902c601b8643016202dc3c283fd0fa902de0a9826d006e190c05880b713f61cc490987d717e60aec14f40b78b52003401b86430162054c3c4826d057a02dc9098234816f090439887d705761d543ad86eb0a3e02dc2948a7f05ea266a15ec9d7242606ca14fcad30ea909b605880370c860fe43eb82c30faa1dcc1bd83850e621e143b8800d04da3ccc2fa85c309a21094540859f13ae264c86b896484db02c40a980370c860fe43eb82c30faa1dcc1c1837b02e60e1439887890f1e1bac4fa910d01e5054e01b8643016209b40a9829f001a099a14fc08f23ce48ea0a9c0370c86054c50d426d816200dc32183f90faa1f5c3988a0104771dc43b380370c8617dc19940b1806e1f8411a80370c8608ec91d82c705860ff43c287dd0fca1f8417f8923066a0e0c1c280e3026205241dd8277140200344eb85870a5215f401c8aed016211e44fd8a7f0f22388c4a282f11bf509064fd868f03ad08ee01b87e11326003401b87e113ae0b044fd40f38ece1dbc35740798a52161c59c86910d2603cc03c8bbe83df00dc3f087dd140102de7bd89848167071c8f040ad8f0a19345f0405b8e620442026c7090ead00de059804d001a016c01b81ef015a1ccc10b86530fa202dc1f687f3114e08ec3ba8c2f0dd627dc83c8f9121421e544cc423b89661ccc00685251452172c723814718e23c1205bc037009a02cc0f780ad016e1ccc02d82170fa2194c20e841909660234006826d04761a644758c2f0dd21bac48d88c31e06090400b8ea30d66115c9908ecb12e508ee02680b303de02b401b80b700b61ccc10b86530fa2106420e826d0476268c68f89e884db016c39984b312fe27dc34c88eb0dd2246c4618240842f12cc3b7877111d61ba4292801704d902de3998fd90ca61f5c3b78771229a1fca056c00d03de02cc026805b006e02b43c280b707da08344eb8a01042e178c68f8a071e1648f4063829f16fe255214fc34f01ee071c0948b21186e168210bcdd3231a4c848cb85cd0f160f4c7158f7117ea257a0c3c13b03c60daa05bc03700b6013410b80ad801a00dc02d804d016607bc05680b7030e0a7c1f88f0b1a3e374a14fc00d009a02cc0f780ad030e00dc02d80b7041a27b42f18b31041a269a0c3c0372436083450040b7a51e0fc410689d6815b013400681ef01661b2450385a9030e02b405e80b70e5227b2056c9ef137626a44ca833d0159085e3c2800d03de02cc10b8ff11f5e0ffc8e842178fb2382c3ea420d8fc64202056c5291552083414f8273044a0bd41df8beb22f238941928221043e28640768837015a2ae20c3c9d113b2061c4ce8989135e419c1c5821683df013415e81ef0d321bec61742c584064a0215ec04d006e02cc006805b058a0af40f7877d0d321bec93686ad08d619c43e2800d175e1df434c928304060d5437d926d0d5a11ac3388cf708c2496c22b8785129e173462b91392472389c0a181790ef20bec0d7832d04163dd21aac99d168626ba17dc0850a8633dc3cc904a857b00dc02d878523f60af43ec42c5809a00dc8fd80b3001a281c0f78b010efa1a6437d92830d5a2f7c505820308ae275c5ba85cd198e315a11ec3bf22f1048618d878507ee194c88388b88167013401b812101661dbc3b887cb047a12cc1bc86e8816702cc0268037047a1ccc2598bd714d23f1c8a685cb0ed21ddc0a88b28847b04841fd80b300b6374c1fd894b001a473c1f38cfd253d0486026823d0ede1dc43b981210e6630bc514805f148a45ca090c23d016600dc892804d220e003402d801500260484883894b0ee61dc43b78b9504c6352c7c68a450c3908f60598037224a0134883805b0ca61f6400a801302431ca400e40b3806e013409080b303de1df468d86990f8a1c0c1b941ef809a) (q (ReplayFast.packedGroup 6 0x4c00a803b1bae0274448810906a60e1418883130406031c11f842102490c260208dd30aea228c00a8013002230546a4410980260054008810911ae004c008801511220d4c321861c821301046e98575114630542ba88a30082374c00a8013002235247348e0d061222441a980150026004401d809d06f6042413782dd051a08fa084c013002a00446a48e69061222441a985c1110a15d44518041080e00ec1bd917304c612ec25681090d324a5a084c2631ba6156400a80130022042414f8f4282130bb41ee8c6310ea21a401888e5119e2cb43c886eb073e1b84084871b0db10c2644883530022004c00a85c1110a01046e9857511461564203887510d200c43bb876d05d6190c6a483091cd2193455b83dd07b60a7c3148b3f029a1c6c63d88e524ba3344104464d802a004c00888d716060072325ca2b0f5d190e0208dd30aea305445145c18082374c2ba88a30ab2101c00a8013002200c43118a970f6a0ef415a8d491cd20bb41ee8bb3111202dc44883530b82235c1d4861d94c600722e0c6230ba616fe6318d090e3219822ddc5d3222d15d60208dd300260054008803b1bae02740068d99197239a492e82e3048e0d4c2ba45b78b9e38a22bac0b71121010600a8013002200741718575114602743f28013002a0044020803b0486447c28f84910eba1aac96c457580260054008888f223e15d465c86330f6a1c6c613925c8aeb005400980111b0e23942b282e30039159600a8013002200ec04e824704860cdc1a68353040639a488788908ac7018c303829d1c11158628c8ab28ab3004c00880150ab200722afc77f0c0e15aa2adc3470689156688f85830026005400880410076125428f88f68a4b1c145ad44d78b32181c69544d180d6098c78a44bd8fd230c2257c5730f79122e2998d748913276c2f18a04819f033c2a644878092125a242c05f03021a7c35a84df088a43fc03844838f02349a23fc00d131626c44f189e10e5200b2231c935001a253218fc52b00561e342a5828702d21334407805d11160c34231831f0ec9118e2a584cd147e0bf43fb445d8c5218844cb800d1315114687b8994884f14a44e844259af200341bc43d39a0e321c82143b58a3a4b1a1cdc98b079626c21bcc52914610dce4dd85d9135d0dbe1558bcf06f90d5e798835706f90ce678f89b90672264a1b1c30524110d5e183931886ab354c4f289ef0b9e2762199c7a90f4e0eac5ff431f8d2a1bc217ec2f117761bc217dc1ab053d0be63be80711542304a16acb3f114509d622e801508fa09d2160c353008e0be4123429f8ca2003432b4279839a168a10bc529042e153213ac5110921099e4f18bad13d909062e781d78c42075a10bcd530b9e2792050c08f01160b5c12380a1085103261a482f30191075e2c38bf70d9e197c22b927e82ef1e9c26e868a82a7101c857412191fe267a05bc5310cc902c63f38e6e815b17f4303899f0c46268203cc18b03120c9201bc587135d003605880370c860484006808f0e66054c10b87d0801b02c409080370c86003403c87c3015a1ca410687d123aa0f9c3b790b120b102b601b86430f86497473683f103961dc491481d724a603cc4fa4079816204840568079016d02b601b86430f0a2cdc05687d10e52497203cc0370c8605dc00680790e521f4471b87d70ede42c40f7922908020aec3ad823b8a3e27120f7c6f911f61d5203cc9d7128a243446889b9134e01e44c940b7806e190c0588121001a02dc0bb8a010e521f443b790b113ed05de05b80370c8605dc39487d11c6e1dbc95f911c83af0a5c14e842e816f00dc32191fb047602dc3ea925d006e17dc6928eeb0dae3ec2090c0b1006e1f843f287dd0242054c4d38a01137233d455186eb0b9a30bc3ba8a2883670d1c4dd415389661ccc01b864314d23f1c88e85cb230e3bba090c00d006e1f743f287e1016206cc09089a71402275c4dc834705de0e2c468890d128a1e3c59c86910d262a8c2f58311050a054a090c0370c862c7409041b3801a00dc3ee87e50fc202c40bb89a71402275c4a2890d11a2264c4dc8079a0e60bd41a0807882ef2c7495092a3002a3f2a058c0370c86075c0588177036607bc4fd4177806e190c0eb80b1036605dc0f7c72f25ca1f5a0bbc267036605dc34780370c8648b483241b384ce00dc32181d7016207bc00681b30f0a1f4477182410b9a42b2120c4fd0a06023401b86431f4a429c34341b3a3d60902058c1ef04ce075c0588037036608244d280ad04ea0fc40e591d50e7609e419b843105c625ea13cc209134a02b413a897b0412475439d83f1134a02b44c882f5001a275417180b3232621cc4b1427593220bd400689d51282242446689b724820efc03ccea715460e442f580788367099c05881d7036607bc0068279053e0bf4006899d251e49340068c21006e190c13a429f933226bc7e1898484f300dc321922d015a0d120d9c1ef04ce075c00680b1036602b47858fe3251d06ce0068789080e16a417e81b284cf099c0eb80b1053e082413c89fa857b115c4a7426784ce075c01b8643057a09e44dc83e71c321f543eb87710a0627d42e185f520163ccc89f837b051a03ca15ec1d701620a7c1604267816207bc00681d7006e190c11a829f0cb61ec42d482c109ce09e413389d684f300dc32185171dc61cbc3a9875b0ee2) (ReplayFast.packedGroup 6 0x14f4042876b0eea19362368f3c8c8718147a7461d92ca16544eb45d78f1e27922e0c1ab1d0d150e1f2837a8a830f9400840878a861504042c085010d022641e81c0810f022404380108b67169c2294575877a4bd22b8c78d140915a61e992f48acb050c2e4456391e6276a2adcf3307ca10ba2acc1d30b3e307a2a2c9db0bb2279a262c6870d0a147c2d244bf8ece3dda22cc7eb151e10b2229c5690ed615c221fc42d0862308c848411d823a10fa21dc5dd0f250e562cd855e868b26f400689b086471b2c2d743098f6a0ad43dc42b386a62ab2152c58b0cc1088642587f9026e096210dc0110c8e2b72104c333154218341d687aa83d71a6437d8dbf0d5a137c33841e187fe00420c9c7ab0c1a33c20b4c6e5146e1d642298517096d056e7ec87d30a121f52084c5670ad6138439b40918efe158a01dc5eb00631bb43c6401d898a152a00ac77d0df61a646af4011802240ca009c68f199500460ad809100820d1400e88a3002a004c0088dfd1a9a003465c80310a6200ec45c88891c4e0e1c51987650626029c3fa403b82b601041a28e5b043e08845e5801d1146005400980111bfa024482c803b11ca003465c855910ea21a4018854514f203b4499881b14a61b3c0848ce51ba6235c10487dd161d0246020855a807701041a2809106820074451800d197200ec2ed85d702b60054009801110ea21a46fe8e5b1a9a204c4238169062a07841034169803a228c0068cb90076176c00a8013002221a443a85d702b601041a28091068237f46a687fb10ba20fc5e585cf01a2472c20782a505a1024600e88a3001a32e4295815b00820d1400a8013002200c445c8889068e37f41c387651c4e0c4c6a680cb0fe900ee00e88a3001a32e4295815b00820d142ac80150026004443a8869006200ec04888b911120d1c6fe83870a9a034c3b2854b1c4e35342d7843b03ca12fc8674091803a228c00a8013002237f400e88a300820d141a0803b001a32e4295815b0ab20054009801110ea21a401880910a961d942d7843b0d26353425f81eb219d01a62958a7e80770074451800d197214ac0ad8041068a156400a8013002200ec6eb806911c222e444483471bfa0e1c715854d1122031c1a88dff024901a6009801500220074451800d197214ac0ad8041068a156443a8869068215342a5806911122d6417a8ac1032e02943b2843b0c622872034c55900820d141a0801d1146003465c852b0a9a056c1ae8169081a102c0b1818d00d209fc5ce4069803a228c0068cb90a5615642a58041068a0d040ad80150026004443a88690062086c0c9880f102620d440d8e4d054a10e4034421b803a228c0068631197105a61ae821b0ab20074451800d197214ac0208345068215340b4815b002a004c008887510d200c40f586310325086e02083950689064e295854b08b212fc2d98e4d014e064c41c88370ffa2864034821b064507ae2a681690a9621d44348031101e37f472d8a3f0eca07ac21d87f682b700744518013002a0044020834502b6222445c83c70792007445188b9002a004c0088dfd00820d141a3800d197214c42ac887510d200c43b286910d2629e450c87f901da4a2a0adc01d1146005400980111bfa01041a282b311ae0ef46eb809d24660e1c3c2832b066a0d440ad8f8885670074451800d197214c41de8041068a005400980110062375c04e82b311124c2c1c58cf506560cdc1a88e271bfa22441428fcd0ec90ace0208345003a228c45c83c7079201041a2801d114622e41a08559001a32e40098015002221d40188a79103604220dbc5b309861e32084c87510d22c646fe83991446177c2ee8311050a203a00ec041068a156400a8013002221d443480311bae0274084801d12960acc18483bd078a0f3c1e683cb11c20cac19b835111222c641cc8a231a463724267881b1432216c42883dd0842015c0db442190fa133c4078ea50bdd0f7629886330b6a15e421e84a2861300744a58041068a004c00a801121290b563d88786856729f400e894b00820d1400a8013002221d443480311bae02741de83cf079a0f2c470832b066e0d4444883991446348c37686ef1036203c42d81b7836e3ada00ec0150026004400e82d50212374c02083451bae0054009809d00220c2454682b2861323841de83c5111239e4739876706690ace0848dd300820d1453e82090dea0d1c15942d58212374c020834506820f2c53e820924ba1bd43db871b05670acc5578cb885671f9c2fb87ad0eaa0e1446d410980820d143148559002a004c00888750062375c04e88950f7223841de83cf079a0cac1a888911a4606ec40d80e79aa245dc3314041802a004c0088041067a0c2447040418082374c2ba88a3002a004c008887510d200c42e08885061239a4176810901ce2bcc44482b3074a0ea47998385129612ec18890d70f1e318c47286eb050a203c16a820918f61edc3da83db0c5a206a16acf230a7612b47a185c90c3e0dd43da871b0dc90ace08482b30082374c2ba82d4856715d445182b30e3a0822159c0411ba615d445183091cd20bb4159871b002a004400985c115e6222444280e710ea00ec4348031013a291c1de925d05c60f744a5872504861594631881b04062394188839f101e12ec88f917320b21ddc3798d8287bb2c0c7768f5a82130c2473482ed0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fe09f80848297052c04240d781ae021206cc0d9010905460a88084817302e404243038a7e021205ac0b5010905561818084817f02fc04240198032055200bc01702a903ee00b80fa937f256c4ae802b12cd0dce1b989b08dd3236c374494ba10a00aa4a1c5cf250924be1c39144924f0374304846d08a5247e0238a10922f279431089ee92230c1c572490f9b16269a484c17902de1aaa47dd2fd140923de4f789bb0376259a477c141218523ae4c3857b01d62562472c1cf0a45086e59b83ff0435164e2f185928e3f402c38f48e39f9e28020a3c147010923866d289d891bf05ec21748db8df61bcc50048cb8a52161c279487b8bd60e648be881b1d5a20f421081be860f0c14183416d8b3e05b44f646578f5e1ac4271c3852345131e0e9859f0d050a5e3b18e3e842f138c216842b02f60a5c03841bd8cb618844658f9e81cf27242ce8fab13ae162c2038103042e264c11280e7001a278c31085cf1c3e1b3c71482a5098e13a42878163037a210c43d40e78cb63e7c10b8993139216744eb858b1aca3eac112833d080e040c13984790cb63e7c5018945121a234417680611f160f6c40d871901cd085e2c589c90b3a275c10b80e302da3eac32d834f12fa195c5018f9f1aca2d8c4fd88db134e0ea4555889b0ece30d461b81b1039a0a942e6864a91b7333c65a4657869e0c6c0718fab13ae101c081800d0f0a2ebc4f18aab0c3e173c4d386570549085e32d8d0f04ce0034501416d939216742c5865b02da003410b416d8cb627242ce8a0113ae101c5018f9f029b162c184814c82cb05940b682a491af0cf417688cf873e31943c745238d0a1a2c3238522919700344f148b98f56184467848ab865e04b4095915b01ba076210bc9d713c628044f685d3128a2434468831f042d22a668b89f088bb11744c648a382fa3fea450c381235609ba388cf2f18021c4465540bb85fe0fdc11a87d30a1248bc39d8f210586248c1c183ad0176055244bc96713de164c4ec4891935e26cc2c989568ceb19d44f5488f8e661cd400846758cea2752446c69d14d519d64b18ceb13c10e8633a83a09113182c547488780de01ac30a91a4910b14c44c54169851e0a540b4487d962a181c8dc855e90eb0234045873e90e73804434805b03c121be4d883c5133d0316062808490d334fc3a488b290671f4c0d687d0905b0fc421741fd82ea395c1be81fd04dd03e617789aa807b03e401e42b9858e0ae43aa47cb924a23b403e47a583a61fb421940f580b61f2a070c2db07de10c2033c0e11952329c19b897d00ce25d407a896d1af61e141f68977115625fc5d78d3f1065195e41685b081eb019c4ba80e112ee32a465382ff07c2188429880f51c5e25fc2e987910b620e14098837e83ff038c5d640f5866e329c65483e101c225dc2c5806712ea195c0ff81f901e907fe6548ca707c2019c070833703fd195e15f80f483ff25dc4ba858b045a03d61958b4901c6232c4c0406781c20d244a88ca9194e0cdc0068d7b12da0f84033801701ea2b6c0ff832a80cf03844bb800d1302329c6548d7b12da0f84314897d10d2019c7ae81490cae1e944bd800d16c6260232bcad712f1019e43480e112ee00346548d7b12da0e1479983a912fe019c3c786eb0cae134c254808512f21e0434e86ac8caf1bac29d800d0b86355432b84fb09ca11bc4bc406780ce25ca434c0e1001a329c6548d7b12da25f42e6886912fe2cd465480e1001a35ec4b68ca712fa21a44bf898112ee239c43785fb172e25ca437cca9194e03840068d7b12da0f847ae814912fa17344bb8981066e18a42c5807105c237cc21446b989c6017c35c48698fd23dfa3d2cc170f4a434222cc74d0fa503861a4833d1952329c19b80e10fda25f20ffc2bf045903864be895103a6215c07081ff0b36181417084330862017c1f580110a2e439434441ff92a2074c07083a103fe25ca1d0c86f17fd07fe4a881d301c217344bf81ff085a0f84598896c83ff25440e988570742004428b80e100be07fc1de83ed082626045468fb283ff0e144bf895103a607fc21843a192a203840e983eb10d210b4218897f070a07fe14a900b1e2d03860e9885703fe0e8400883eb01ee10b419584590b3e166c025812502fa038400b822c88b3074c7308f48874325fc0e988a9123a145c34586870b36187c32086471b4225cc4ba89810bb216c42d787910f1a2abc18484c303220e820ffc1d310ae21a443780110a2e1a2c343859b0c8e14042848da113023bcc216845907521c2c4b681ff05de29fc4bd486f875e3b82434c1d307d61164305851d0e161a1c76d87a690af0b6c7c047cb8f0a22bc73687ca906700b439782fb164120be3039160900b1fac3d647cb8c8e00423e3c1ad053d1f1634e82108f7f2ffc70447bd8e222ffa3a4c6470e911e66917874d8a120a7a00aca5d09be00523a4c64900210c1e18380848e8f0d447b247418ea61d5428b83711a761b9239bc72b0e5a004238fcef91aa91c5e3bf8e7288131df42044703925e276a374c7750dbf1b8c28186e68db306b400846d7869a2aaa365c3f31b85100e06e81810ad506961c0837b034a100a35fc3fb07f2004235cc37d227e05d403840db81b6021219dc2ed06751aae13591ae8d471c9c1eb87b68ce31fb48f1466587e20fbc00846538fc21dc477246518a7e) (ReplayFast.packedGroup 6 0x24b242ac8551661226653f8a3490ab14a4177838f0bb223fc375885501960c5c101893d0d62161c5b8485585de1d9447f807500e6013c44c883910aa04ec02a901c91330bbc3b288dd113a22625a6c78108da16642b684530eea17345d086b4968f1fac65e4b35860e0e02186c30d052d2cce4cb8b8913b5250e06a8e4b0ad51896312894283d71df40f548b996663cb445c4a4f8eee0bac5274b338f4e28ec3d54b2d8efa3cba2b2c087030205f42b284b501892ca606c856c964b17f45134b21853205f4038433f92ca26e419f8992963b27842ec89d49607146423584969603246c047837095f71a6494186fb24d61ab41b8846b08c2023c48d8af095f30c1c3bd4af18dc61b9c28184b687e70dec1fa83f300212ba64d885d313752b761c58aa30b5a0daa56dc39f1b0a376a569caaf14052b063b687790acd2ae66a7836e868b188431483448f7b1df43d587bd0f512ace23386b4810701bc3878082955b1d24927801095271acc358869d0d362b5c38483a7010a2282523c5df102528de3e987d107f21d22088c7d102221d2231ac2ff25be3c822c9c95d01a2273a1cecc5d18f506260c4897881d314c431a80e90af5095e16687588313095c4fc800d13be062455689e8831327d44e2825713f200344ef8189136a1bac28f87e117ca164c3a48a8d11e6274a12bc979031226d47498f9d1192291c4f9893d1f461bbc53e8b6317820f3c1ce880f146e373441084ef04ae2b121cec9c513ea06244da8a47119227cc3778905127a3a4c5b1916f13d2147c30f839d19621e444e985cd0bbe166434189df15262acc8ae4ab5868e26d2559c9c513ea147c4f98047092e117c2348ab506a22acc06e80d900e2089c16f893e956b062449e8905136a232494d898e956727d44e2881d008e147c3d881890b46073c53e807125ba4cec75985070e7d2ab67ce88c9148e059211dc3cf259904ae06c812a831308ec0c489f91f2e42f20c4c23b13d23e744648a47001a277c0b2c6210ba61e44143858b0a6215ec0b282a51a8a1d942d88189015e203c1af8f6e95571fb41718a6c847708ec4bc4a8d8c0a39ba536c51f0eb908ee4fa823b14d929de2ef8c6094db27d417187ed0dd61d72535c74914bf0b6c398875494b7145c51e4a538fc22f9c526c7490fa129261c28e408e97072c3f6874b0a3a156a523c6ed13e5291638d8a64947b1f8c8974a398eaa306439f42f785ee2eea51bc9f30dde2e32517c59f1cc1288631e8b24943f0fa41f58010942f0b8403848ed8e921f5a433c623176520b641681a3002d20b685181a300311f2e0e5882c8c732ea481087488b270b7c3ae457784361f4a0a9c15313350f7e2bb81c0856b18e475441539442268c3c0899d1c46054c32d8a17134e287c4cc87ed0f023e9c4d5899d0f120f7c2c387b90f6a15e415a86c117110f7e0a98a1713561e2432d89a70f0226745178a1f13321fb47d38d230a3e1da4458892511da187c319863d133e1f2c40d8a1910ce45944aa8593171628a41ef85cd101e29f43db867104ee269438d8f86943f0d1c50f4a2f8e4e1edc1ed82b5079a1fb44cc415382a626ac50bc00d142e267a0a9c9a102a62a1451789a29463074c3f682b28f071e0c6148ef0945f18a43c0877d133a05344d44a179162249447689a30f021df44ce89a90b0e21ce2ec80288f8f14043e348338ca2393a0d4c1a901f510060e9834f086109764d289a70fba1c8c5ef800d199a267a0c9c785142d05a600686f50e461ca4439860d17fe182c12e816903250976391887317fe1ca437a87690ece1b8c434883304ba1002439c7290dea3a1465b87690ece3ed4419840090db17f43bf8fa90fe21e9a27ac4f50552206a3b0c3ed069a10aa020c2e30a3e309c3ae86f50e0a1c345638b090ce207442848cfb085e0b2402047238f0a21ca2c9d0010a52161c2be8a2910da164c2a7843708b5164e0688954819f17b406742b591961c8c4d48593080e249447688651c460ad2391c1950c7a2e1215ac3bd0b26054c18482ad056a187c319899f0e460cdc8e181d3085a10c421f82951b891c8e1848633133e187c15085470f06269c3b58767130626a451485290a8e164c0a9876d116224944768723102601744458a2f0b9a170c2e284990ec21b4c4d288a7002248345fa84c48ec31e2c17e86f10daa1d8434a8da6945f28a42c385290f2215343c68a3f061a0bf4378848b0ff928a62f59169129d1c8e3b582771b022694453871f8e3e004201dccb10076203c45f87230f6d287e3be8781145e26722c9c593133228a41a381530cb6287c517c9ab1162249447689a907322c648498a231962348c516802b079a21ea516c3cf180928a64d3815313061d9c02d87490faa1f441ff872f1e15054e0a98593933a1e044d1431f8c5e15dc33041539442054c4c14029863e00a20a9c9a10a8e3e9c2c989550b22178c0a98999145a28a44d54a2d869e1db43b3800d07da267c0ff832e945323b45cb4a219352287e3be89a283af011c0eb4a1b85e6032c18a4a178fba086c59b8a118e921f5209fc03d027e0312446c59b0ad60c0c06c42058b0e0812157ccff055d02ee00680ba8d97069c62f458d80362232139c58504e50d0e2c683428a7f052c97f40b18c0e02c2241c2ff0d950c0e29e848282ab14f4181414586020552042c1450109)) (q (ReplayFast.packedGroup 6 0x19c06a868d104e20d409d85a91512037c200c98d130a28c482f40df81be256c4d7835507af0b8c1e8c7ed0801037e1ae878101be1abc356820b08ce05140629151007a257c4b189570e6e1fb43a040ab85de0e3c18b879102d623fc5e988550a9202ac1e8827d07220dac0c885ad027620e441483d687a302ac2a4816b099e008c401882b07ad0156177838f062e1e440b5802317a601542a480ab07a20f5e1a480d487a30e3c3c888ff099e09ec42a82ef104e20ac41a880304fa0e444fc836b07b216b409d4055871e2f4c1a482ef0eca23fc0c486c9071e0c5c3c8816b099e008c13d8855120a27e472f827d07220dac05386930d221ffc400883b1056216402a83b9805603520b6c9f5071e2f4c1a48965067a264c5a189b905de0c5c3c487910b9a25f40638337077243240e989c902da168a1dcc78101be15ac2ce89c881bf1dd43b8877902aa082c3398f9880ab0f5c1ec805501bd0dce1c787910bbe23fc267885505de2b7213dc38f001a0acc13d82fd93c600ac4eb427b85de2124159822104f62a2c1c78791071a215447f84cf14e60a1402e888b0cb6151c699890d05fa1bc213dc3471371088642487e50566003442a838f05de0dcc1dc8a8b14e60c4c063843f0e9214dc45787c30ede1d9c3b8890d13c6264c0f685310eca07944fa82210e661f5c1de8a6b228e2b8c375827b0876330a110c9e30a6224341018011039629343c986eb050a1ad411083710dce092c1b2836b07a2330c318849b0b5d29362e685d90d0e1a144eb85991b2a15ba3e1c7e514be39b439980108a6f0acc1b989fa887f0acc1b989fb0542023c1c782ef10920dcc1dc8a8b0fca003442a8b370e6a1f0c564861f0ece1dc43c8843f0bb208144c5443f856600341c782ef11fe1e4437585cd149a0dc46b789d687731f9419b834900ce1e441dc874907de0b5c21881d312c62cdc82f43b98b9a0cf43f2800d115e417c4c58da3005645221b9c8490fca0acc3c4835d06e60cdc19e834912fa264c4b283ed03a6100421f842d1f060b7479f83b90e920044476818109fa1a1a1b9c00d0566278c48688d114e60bf642a838f11fe1e442ef853704d90ace424800d10aa0e3c17788ff0f221bac267837305661bbc59e8a8b14e60c4c1c6826d00ba222c5bd82fd16fa23f401588f896fb0bbc29b89cf0a92032c6b942fd8dde133c00182fd0a6e15244e74b7b909223fc3758373056624d459ec7e1066e019c1718a5b0eaa1cc400883f1167924d647f85470dde0e3c3c884cf0cb621541778a8b14e60e34699826d108e14dc34bc003040d14de2678855071e0bbc34b85370ec90dce1b98b7b071e1e4447f84cf10aa0bbc1a3876515160e3456d8a7f1cbd0dce5bd838f0f2223fc26786eb10921f84006885505de22d447889b10eca1a345be8697136e1b8c125837323ea0d921b9c2ef071e21243f088ff0dd62dec5be88550f22133c45a88f1001a26c43b28697136e29343c483730b9a191c3a48649172240e459b87d306e2055450587671add1a5e34b86ef12692e4634686eb077a451c7da86cd136d2df63948a7f136d2dee0068b7b0a6226c25bdc38f0f2223fc26788490cb621541778b7b068e2d0c5458313071a0a142a48d33102623e429b4b7b8a8e212432d838f0f2223fc267885505de0d1c5a18a8b071a0a142988d3296bb10ac6cd8212963b484c3978c690396004207ac7e101e9297e3e987d107de1d22088c78502210ace15989f310921f843948a6b14be23b2535c3bd07de451c3a4824b1cee1f42159c8490fc20e3c58e8a6b04062f4c5ae87e105660d240e9896296ef1a6480842b3867a0d24033899112c60fb41594b1d90921f840068855071e1e0444e80f5163a2784466899113aa1e4c19e852b19fe435c5398963050a074c72f84c30b5e271c30f8a8694d721243f08a6b07e20fbc00885170e5e1d4a5b3c4430a1529ae42487e114d6283c3574a6b90921f845354b61884a1d925aec6990e521b8c73f88e896b714041b886b48a430b8c3588c190eba11bc236852092870b8c1a682489093003442a838f0f120bbc47f87910dd617341aa891310922d6c46089dd18c62d7413689e310522d841898a7f018e1e042a385271ade02ac236894296c3003419e83470692019c4c58ae912ba0b8c1f68e7f183202cc3988cb896bb00341c7879112262d6c47f86eb001a278434c878906aa360c4e04b5b801a0e3c3c889130f120d5447f86eb05de2a2429887650d1a360c4e14add8a6e23743b2493599ca1b3449a45378b5a14dc0f1901c90930e3c3c888ff099e215417788491512177c48088c516b629cc142881313da397c3f189b314fe2b7412a853696b70e3c4248a89068e26cc3f189ec90931e24006838f0f222774424834716b62ba2424c00d10922d6e3f189e29093277463188c1071e1e4447f84cf10aa29cc142880f106a205c424878915d246d41034a4d8dca1b84125876f17320d9249accc306d523761428f571b5519ce12581f90ce60d9244ec7671cda1cdc5648a4c90ab014c027807500ee01440398b8d10aa24c41c782ef06ba227449a846311fe1e4437585cd11ba24e451a87810a7615ac2c18b31812e026c6294a358f02031c18b82030d5e1ac434c90b891bb2154498889d126a361c496489d8a6223fc17787650d1a1bac42a89311b06) (q (ReplayFast.packedGroup 6 0x24840c38099012e103c64f83bd079624944a687e117ce284211ec6511a55042e4a2891d044224642c7810a84430b8c13d40f381e624b416a894d08c62494298823d1252003418b892105ea1d9c53f8941127a2bec1108948847b0c5c490818704790b5618b82d480832aac020813b8e162a3a079c0f3077a0ccc09d8928866703cc18b83e70f0d09ee1a9893e81e70ccc13d80f283eb1f2435c8b1c81e724b418b8921030e247404c80970f0e1ec4207846312520e4c0798919008e167c0fa8a9a88770ea43b9876715b20f4635c87a88277061c8bc409b8276026a199c09b04f7160c03b807500e6014c02780510b0e24c44968f1d17190966042807081371d9c04d894d08c609641c98333129209ec49643338fba0cca13dc53100ee01d40398053009e01445c687670ede360c49886ad0bb22f0a12cc531062e2484176893d128a01dc03a807300a6013c02886f3113103ce18b8921030e09ea04dc097013603cc49c82590cc503ce18b8921079624a40c3807700ea01cc029804f00a20f444a4843b070a1e3c37582ed0622080c0798b8c88770c5c49083cb125210ec3f6894488770c5c49083cb1252247408583531b6d042e18b8921030e025404b810b12310f463b987670fd60ea419986b90f550c5e4a2807300ea014403b804f00a60f44494818725120c5c4a4838507721f9c3de8b8c8803147c3c14109852204221ecc3bd22f10ee649c858b07710f461ec83d1077224e21e8c3d907a2061c48e8095012e100448c892d021a031c06889310ca21e0423685990ad910061e8891d125a02860e9834d0b3e156402385a323f203dc581807102fa05fc05080110a26328426343d987a224742c1858b0b1e161c49c8919126224b449386510f0247e432143d180ee01d40398053009e01445c643b9997e0966310862908c5061e0c389390b1609621c9c939012e026c6d64259830e24e404b809b0cc60964310846284b3061c12c43918ba635120c3c187067a24820c3c187069224620c3c945066e0d1c494891d05c61fb40c3438f991215821c6c14508be2b021b9c623208d0dae4a4831787324a2213ec45f0acd09ee04a809702150966598893882c306243c6410b81d6042a09dc5871261037e8a880c4819b27c42c889da80ab000c4d5402580e21814561400384f603344c0827b019a04ec0128161212e000a012c13b04f6033402a802510aa0e3c17789f1151223fc3c88285099e200c41d80df04b200140f18bd082c309ec0668a0305c61fb40b0833706923f444b4818787ae05b450f416184f60334501838f00aa080c1778313139a031c171894712d203444ed8b4d13f104ee13d80cd14060e3c1778791072605841c689f106ce0d2484b8fd1077a0f5c4b440cd819a388c09d40cd871e03343c888ff0dd60bbc1ae813b0bd205841c685df06ce0d241a389b112ae26bc4d9859b030e40aa06fc055228e078c12c40cd819a101c02a8203071e0bbc3c880df027617a40b0838d06ce019c1de82e308020f444a389c2827723fc1c78791099e0154142802510aa0bbc40188131076211c34b831704b200140f1836506d60f6409d425980aa23fc142838f0f22133c42a80251026211c10340df91fe0e3c3c884cf019a0154012885505de243418b80df04b2151c71188dd239109664f689e306ba23fc1c786eb05de275c2cd89f5030f28d46ce40df8f1223fc1c7879100aa196c86486eb040627d469689c8819b01540128855071e0bbc06f890d12ca23fc3c88317069238ac0668dc9050a133c4018813030e34ca06fc38f01be096413e8a8912020c5a13ec38f0f2223fc2678055050a009442a82ef12ba27741a480cd1b92200c0c3881284b3037c0c782e3071e1e442e688ff0dd6015410185a906e61ac422b839104fa1e0412c85211a5a119c23786af008a1a741218249128637c420f8233028e0afc7f2427d91fe0e3c3c884cf00aa0a14012885505de27444ad827d18c60d246e4826d1006061e423883b040e316c0c343918bc624ec4af427d84fa256a1b9c8ff03121b244b0827d91fe0e3c3c884cf00aa0a14012885505de0d240668e5e84b31bcc5aa40df84fa0e3c3c4835d0f22037c1c6800281bf1fb419b905f01be019a001c2ef10aa0154012838f0f2223fc26788dd0eca0a1440b88590cb60c4c2a48d33062e16b400188f9126a096218bc05511fe0a141c78791099e009442a8373148d09f628b87ed00aa080c1c788ff0f221bac2e68c190ea60b843958509031219c413e86b100e211ac540427d8a2e1fb413e8c190d620b8423786050ce201c213ec70915ae18143384129824a04a42cf804a82db074c05587a481bf0b8c50f843116ba072c5558011008a4b22055c51718321d6c60d805f18d10156177838f062e008c5e9885511fe1e44267816b015601544018e5f107620ac1a487650d9a0d941b58191014e0ee409d405585de0e3c18b879102d623fc13e836b014e0e440c880df0bb204ec41b92cb0bc6151c1de86ef04ee01540b68bd3066e09ec42a87891686019c200843b12be258c4df8957114e374494a871e88770ef421f83d7137a23c421d443f8bc627c4480843b9a46350a200c067067a100206fc2ef071e0c5c47f827d06d6029c098839103220ef437780ab00aa1e440b586eb02da031c5e983370f122d0c19e83490eca) (ReplayFast.packedGroup 6 0x49c20dec1bd13d922fe0b9882c908b158442240d38196034c3fd486d87e202ca42aca9d1391183e54e860e905f1dfc42a427981ba09e2307cd59168e1dfc34c86fb25061ab42378467151e21b45788c57051a30021c7c79d0efe181c0be829d00e205dc26e84e10ace14f40aa813d0d0205f4038811b071d138e2ab80c70f02138a2abc781105d138e3ba85570d6a138c51341578c1e30042fe8f3102ae0d8a04ac46d1b061dd404a48a78312288a44fc7690eea15aa2d1c51b092d09e61a982788537000c4d0419f8b1625dc2c18a0d140e067c11e89e8833f162c5038907033e0d4c14d8a0d030e27a214dc58b1366173444f419f920e28340238a070b06168c0cf807108d2136c24b419f8b16067c506890723f227a20cfc583141a281c48385a3008e162c4d983471bee031c453829b025a07640cf82d713da22fc146829906fe465c67189a08537241c50680470b06281c2d18df7114e031c2c589b30b9a0a6c4f688bf85be092214dc3470b16281c101828d05360a6458c8ff9164a20b418a82eb0702465a453c58b136617345038c01113f2c647fc45a381ba05ec2d145518a2a125216bc19b034604b204ac7810129043e023835102560044114824705260b5c15d80711bee11a424b84db071a159c3b3810e8a2303dc48f412b808e0d4428880710aa2117c149822722a204aa149c2450526091a288c4690a22125a44ccca105f60a7c0d0812c8faf28b465885290b0e13cc58c87c914460f343eb488ba5c223b2415c8e91dad201634d869d0eea2b5c35280db010a15bc02f837c8f8f1f4c3e386e089f3023c045829e89272a3c40243018e161eb20cec19d065d017602e887083530c040d4444f88da124c24b84f9089e113472744a39056128a1dbc3b7077121ee4e08621138521ce3078c010f3e49e20c3c6111542061a434c7490d0d21967988a2690b30fdc9888acc90ab1e6c84f8a2a906b119c183482f88a615b4600924b02a920ae428855887fb01f442f82d083c30ff40f048298d3249ac35a481fa1c236d240dc6511da1205e17f801107ea4a9a2b2c8fb1f790aae0a7808b05560df495385650775205672c89110a7d204e13591bc901f417c1884803810e05442e446ed8dde1bb41dc443b8fbe0f9c21d48018aee14da3ffc5ad10751ff63078c01151e337a3fdc56107711fe6799842a809f013c46e47f7809e397a3fac04f195d00d601a804f10e50e7601a804f07391f5e027803510f513d6027803509e91f2e01a804f10c900a601a804f005100ee01a804f00751f26027803521250f76027803507b910860278420840b013c102426d809e09b23e1c04f1f1500fe027803e8f4b00d45ab4009806a00223c9c04f006a4a6a3c1c035009e3c1a3a5c035009e45f23a0c03516d51cae01a804f117d19e602780350cf11c7e0278f268e3300d45cb45b5806a013c2da46cd806a398a35cc04f12651a5e0278dcc8ce700d458f42af809e00d41574631809e34ca2dfc0350e3116b601a87fe8b0300d43fc4577806a1ff22b0c0350fed156601a804f143114de01a804f103d148602780351035126e01a804f102901f601a804f00f9118e0278802881f013c40b405d809e0172201c04f10250f6602787fa8773013c407436b806a1fd21a2c04f006a31ea199c04f14390cb61a289b2862f167c7c741a9866206a419642b98f0a1ca42bb427b9b4a2672070c7e301c1085601a83090b7d03ce4f185d913ad02660e98a2e8073166c3ee80910c0e018c3bf85670806002c1d9403581e6245404c88fd0a6200d401c890d11ea241413d82150e12363c2c086cf0b0e187c4808a8d11f109ee01c87e10d9e240210ac90511ce23d404c88fd042a23e4696846d0ca2083c3c085310072363c36785831202240c32141879a5a083c60040f3813223f42988035007203ca0afc04f0ba630943c885af0b620a1c261815f1cbd03ce319858081371dfc79d4099806a00e40068915013224042c58b2e813300d401c88f501323a2447c40999b0e241204ac69d0d362ca203bc587131101d60438147018901ce35689f480a709ac131814b028212ac0384051811602341f981a4809f0144029807300ea01dc02780951719025e1d484bc812b25140c3809b12520254382836a812b026c494809512621e041dc80f3062e061c04c809704f625345d382b884f7026c13d42b98fc20ae43a48a0f07b208ca04dc91d07721fb419983b9012a24c448e87ed05c62b3c04d894901e6086418b8921030e103c3758ad703a21e3c1c2842f077a2dca21fcb270f1d103e3f6891d05c603cc18b89211cfe30643ae871b10d61d2c512892481371c14547882e812b151c1dc891d01e6086418b8921030e025404b809b12520b8c3f68acf081e3b344928f332312227c48c440f877224742a3809b12521fb4199c94d021624b204dc0f304320c5c490818717da45e41998925077a026c16a894c87b307c43574393951e1ea21c8c77d1ce503ce079892c84f70ccc494410b8a3e2f943a48c2715560b8c397801103961f2c02f868681e7042c49480f304f624e41998463129a25140c38099012e103c1de858b127241ec1c8861f11662522199c3171242061c199427b92520c5c490818704f62534199c3cb22f109ee494894504f625240c383d910d10b563f08a5317ce1cbc556427b862e)))) (q (q (ReplayFast.packedGroup 6 0x18c04d8599071e157a051c2f507162fb464f83650432028a249cb6313c1120617f83f3083b22fc1c143f1818226c21f7c6b713ce1d2439889e287c703044cf42bba2da2bc2044c9e301121fb415d874307e227941f785cd083a0f8c343441d8112187c20e89e70e621d2220ecaf701110fc63a187450fda1c2c5638a8f0c1a07442178687059206b4284801087df2c6c15d43e38576074456b89de876f1ed44f342bb93822aac4ba42a78fda31cc249425985c62b3a09dc51f0ea5022604489e30276277c48a897482431edc1568120827704ec4f289e304b21474799867284b30e1412c86eb0276175a12cc9e30fda1d4a09dc8d313bd014e134826300a600442538efb04b1048636886d30d2a130427783b7094102260448279067a0d244f2898b12ea257450f89e30fd60b8c28b8fb302762462044c2a713ca02244f1851707ae19ca044c1210112278a090c7ed13c5022615d89e7054e279404483bd1f661bac3c685cd02421ee41f0861f13161a1c5e581d312150a9e15d89e701120ef415389e31f6624745638abf0ce10a9e15389e287af0f8c2a042bb81120fc41f7801113c61f9428b875a811302244f182bb0a2e1d440088edf07ca0e8633989e48113278c04482bb0e923bcc4f3408985c2106c20b841d080e1a2434383a10c0a27944e783d70006267c1f0808913150f5e1f38672861f262c4ae890b18aa32020e0c079038109e61a3833d069225d44ae830f131626c44e0859d04f20f5c28889e2821f167413c83d70a22011c087812b0a7a120426c45118b3a24921ebc1c70a210c3e1878347136225d419e898b069225744f183d707c219ce001899e861f273c3c483550f220c3c714463f8efa1f6c3828b5f1ce2137c798458b81da1ae21e4c3c90ab111ee3a487f288231a6441943fd917e0dea05dc7dd0f0a064c05d40c193c60d74060411d9672273a060c99f000627941c3834705de101c060861f02c6164c08e898b13ba0efc20888bb0c4e35341fe840a82c70d1c4cf82ef070e0c4c20389e710de18f4205840d1466058c36680a71a6904764cf800313ca1f9c30f8347080e164c0b4898b13c22d643478573196903064cf811d0006279457580c113cd04761c3898b077e0d042038b4317da102c1018219059a25d408e89c08183101c4cf87db11821e142c98723033e277431f87d30e521cbc3a689e105f6068434782ef068e0e1c59c858b139e11ec5a183131382031c6b8867312ba03044ba4673837634445a88d5107821d0231fc4070b26078427d87cf077a1f6c4cf8347070e102c166875a8b271e1445991ed03c1162e5a182030cb621244f285930b1615e41bc89c113be207c69645938cb61f6c42489e486430fdc3c282ff0e5e1d3417d81a70c7d041e0dd895c81130bb42c388cf1362250410f82191182279c4ba8c0705da26c471185470d7a1aec4f189c10f6e1d9411083210e3e19cc2c9895d020e3ac404449419182279c4ba82ed1c22301c711894115aa3ac427889dd158a277c4f189c10fda278417186f314d91e562f5894f099a1e524a4c9df001a27e20ccc1991709251627989418a4228a41dc493f86a6035c092493da306276249dc61f194a3c8c58b49398dce1b8c827850310d519363c0869d0c9924d63bf864a926705542b3856b08d2036c0384931863e34243e54215863e0852456c931130e1664442c9911326003444288ad132a1f6c49987650d1a2b9c4c748ad931a00344c5845d110a22b4191c5d30b5e127419149338fb62f7c1fcc3f916290c8e2e98c2506460592498c9310b3a261a498c9330b4e24cc4988699131d24c6006898d1316263c4988d82926716644c348358f0220d452749318dd61bec6128994904b0c0c2b5856701b20374237869d22710d863af868d06c102562ce809488b31e1422c88ae8f1712742d746e5a1ca47b21fccf2d1e5501761fd83f900221cbc37a882514ae017428087690f161b92412c6f50ede1d9c371878b86da1ea231fcf0116560cd202ec6f50e521f1c3e84001800e000402e45df8f1a1e446588287099a1fda2a2c5450bba176445e83d88a8b23044e785eb07b110461e480790819062e205818b0821013e4e785ed0bd623043b2804f0f1d0a9e28f89c08543177c29082a1099e1bbc2ec88c10bda118c420882501e61e2c627878906aa173401d85450c7e1f843a48b85098a10341538410898b06c48e581030989177e2ef85d90bda230437645df917a177c4e7489586820f2c32e8894925b1d9c16a49298c420a92209c3ef07e20044209805f1479195e3c0856f018e195a024c46d0b32147c2438497041e0122243c46d0b32147c302823d090d24960958eb3002124863c08d6a923f0d4c60e491d9fe62ffa48cc2e323111d3e214874f085924563f682e3188639fa486cb6312f5240655c856b120215b2482c20f1a59240626f861902ea292a018c5e7006123fe29a83328bbf177c37648fd856a18dc290432581a2258a052c0a506490ed603783b49047072407b812c80bb017422d45858b0a359455488231c3d23ee6368edb08b1064631187b906123ac42d881910f950576053815d0271052e0a5837c91f30ad418485589027089c40948f591ea06fa276c4ed0a4245da47ac49b108123c60f8822c91cf0fdc64e48dd81160fec95344458d36111435647078e0e) (ReplayFast.packedGroup 6 0x144430d411182222652299c59d089d13f6006801e89cf48444da439d873a2cfa172c1f305c913164d785cf1365130628484fd0d0512ae18386dd15f112763708a150956240c038449381fe031223fd2a7105a01ac0b98bc888e706041dd443b83f210740fd440fa53a411a1fccc250f1e0e644d943978c6e23e2152c49f093a1fea13ecc0104f9066e3bf88b882d71dfc61e41639aa219841dc816b072e0c4a083c77d176e18fc1c28a5081830f6443c401f8182278400f89de81830a9408389e4809f0e641a38b190f1e17a42f386ef0cf20f6475583cd0335007e060804f13ba2cfc15289e502c603043d8804f003e1fbc38d89e307e31bcc34c8d8307c71b8476e8752876f1a8475f439b8d720bcc8ca42a5809e03043d889df194a0a944cf80c1003e1ee43da8b63077a0e6c38d89e113c60bfc94e86f50d321b8c6fa805306fa02a678d8f30814b02a405242a5803e0fc20dac3c50cba2baa044c1b501121032060c2a513ca279c06083b6823b1a6c55940c18d92007c4d8804f0182267c08e82ed1316278c190c3f70f0a1f6c45983210fa50476347801f136203044cf89e3023a0f6e3ed83f8876f0a944f2801f1362013c060899f13ce278402e89e287171dfc45c879b07150e863d7838b95be098c60043338fa62974520405d8e521f6c37a833300ba1f4c79883ad0ede1d9c52e8c9086f34a2c3b243338e521f6c5af805d20790a96083816313c2007c4d889c114461bac15289de85eb0bcc2bb42a58d32360a083c01f13620e644ef8163068e013c4ee88c11632288c63185e70dd61bbc207885f13823adc04a810682c71e24027801f02c626c20cdc0970c5a156204bc3450f69007e04b804f003e279417a89e3061e329415289cf11820ef41f083d71316139c176833d1b4a11e43e140978666013c00f89e505ea278c18783a903360df41bd8379012e305c39b876900a637d21bcc04f13ba279c5b789e08667007c4f282f513c60a941bc83a90eda0bac25e8a7f13c1066e00f89e513c61fa417a83a90116066c1be837f0eda375418284bd18d5066e00f89e505ea278c3f483a9033610bc1718974861f1fa41d483e7087622cc3e9874d18ea33ec3a28dd485eb277c152801f13ca1df417a87df05420c3c4f086fb10222a3c52e84df10510c3e4cf82ef0d1e0de43b242f5854a007c4f2877d133e013c6bd89c115f6278c3f4870505c6221c73f8a3915a20b24547807111be1eb2158c77d0fbe1ff415042a5803e279454e89e285431df43ef8a82803f19cc00f89de84f30ac43e540d38dc23b743ab401f93c6034c4e7801f13821e044f3804f08da34c44f08ca516c501e61848930803f013c13c840713ba23040cf82a105da007c631833305ea0c3c08185cd0f1a1e44152865f073e01e426487f4866714d429986270c5615cc1998b4e861f007c29382a104f2034c4e782f51382167469589de85eb14d4299831b009e067c4ee88c112ba0c3c39c8de3043e08f619987a51ea634e200fc2a105da0c6c02789e3033e0f9c06989cf047a173453f89e1003e083475a87290c3e1dbc3b389c10af64afc485859d04f90a864f187e3080e013c4c5847f005a08d43648320847b013c4f183e70fc6034c4e7878d0f221bac1c2823d05d60bb44c5845918ea08d211eca7f0eca2784346801f0e521b8456f80531485034e150804f13ba178c11e85910a8e23043c8839f01a50a8602789dd0bc616443c684cd16e9034e1bc87650a9a1a4c34880d2847b0c343c8419587b62b2a0abc61102ad007e17a823d003e35644d881950d42006c1f1877f05410bd611e801f1ab226c43c481950182267c1358fb90dd2277a150caf90f8222e200fc9e50ce608f40ca86a104d63ee41f387331362007c371423d832a0ef44f3804f156e27720cac9df032a08f4150899f018226c410689e2854308f43c086a100360c1464e826b182e430c39a888f070a05cc7c286fd057611bc35a8203041623c471c8473131508f602789dd13ce08f44cf8b41193908f600189e50182183c4d84195832a305c86181a7033305cc00b41958332013c4cf823d0542000c0ca89e4854314248278654847b1c6c30f8729076d066664e83a1133e013c32781959ab20fc20c6c1a711b9058e1aa8b18811306540cc404f847a151c04489b113c6013c4c5816304f2124c4f387e10f0a0b5415c899f13c20e2c3c786ef19622a8c2a2885d1d6e278c0b180891362013c4c5823d1962151c24989e70f0a0b544cf8aa30fc20ae44f082790716161c3c786ef0a8a20fc2e6852905ea196c2628e05170a0634150449382c609e4044823d1362196c46087d684371e1410d87d482c72794027898b13c61f9c39189e70112058c249886e82c702244f1804f13161f9c39189e713621ee42498162894324b4739404f811226c44f180c1133e013c4f284938722277a027c08913620e641768341047a151c58c8e9f173a1524027423d938208f44f1427d82aa09f449943efa0d20fbc73e423d939e166428f89df08da125c4ba823d008e181402484018e1234b21f7c0d906b50bd64ba89c107de09e404489b105ea279c30f865b11821f5c4e7859913be104424943ef93ca27044f1808913620bd44f3861f15d6267c739871707220fbc5b1840113c10bd64e089e30fc21d2428f8be512e9028e1df80a28433)) (q (ReplayFast.packedGroup 6 0x129c05c81830575069e08b805d001a0d543d884250d321ca437986e10932068c00f418d8f621e04212818c8347187c2d7418d801a0d5400f893d112e23cc44841178e52003408b818d03461d9c3c0877d0fb21f441aa83bd0fc622da0d1c6990e521bcc3708113001a066637986990331063634c87290de61b84089800d031a06663578b011a6106360c680fb022e044c3798729001a1d9c3be87d90fa20d5494687e3123624f415e86b0831b1a6439486f30dc2044c76e8757056e246c35886af0f023f9a08bc6990e521bcc3708113001a140427c837112361ac2089c6f316ed03ee379809481e71f8415c402f803227d407d878505aa00641fb82ff001a066407981170226092c017872f002203dc48381a2805f03ec3c282d501c607f401740f38f0a0b54006801f031a1f8c07941998f0a0b540cc87310471066607d878505aa038c1fb82ff001a045c21d8b4903fa00bc11a872f0fc6004407b81a681f71e1417f83f7066a006407d822712f103ee0cc80190f0a0bfc1fb8335045a03ec4fa419980321e1417f83f7066a0b1c01784f905aa27d20c6c08b011e0fdc17f800d043a3c841618480822f4a9c08b83fc81f71e1436b82d50032003400f89f701e706241fc401987ee0bfc3c280f3066a00640fd8923057e08b407982ff07ee1e1419a801903f6248c15f8c6b04de01bc035828b01f60664172818d0dae1ac40ff846d1391066617f83f70f0a0cd411682310eea1a6c40a80110e5e00bc27d875681f7006449182ff07ee1e140798335057e0b940fd8c6b159a04c41978337031a003400f87b10f0203ec16a822d1aa60d4436b86b10b12115c21281b70cea2a941fc88a50d1e059207dc7810032248c17f83f70f0a03cc19a81fb057e09bc1728c6b031a43bc36b81fe80330bfc1fb878501e60cd400c81f9057e0dd49534019803203ec17f83f707061e14079832f066a1b2c97386d7083e3d140d58634803303ec17f83f7070605cc1c2878501e6063400c86d70776066448289c88333003417e401981f60bfc1fb838302e60e143c280f3066a063400681ab0d96066400c886b1e4220ac05a802f053e19a4335824d113e0bf2126c18d001a1abc3c082fc83570fdc17f800d011a023c0cc822c81f70bfc1fb838302e60e14079818d15ae06ac3c282d505fe0fdc19a80fb045a0b1c11cc4f9005d03ee3c282d505fe0fdc19a869d03e21abc3c080fa835705cc56b878505aa0e1417f83f7065e0cd400683510dae089c1dd80fb02aa1e0448285a7120103ee0068f4c81e70fdc17f800d01e610741bd40f381f60fdc17f8785001a045c161802f01e6294c27c40f38f0a0bfc00683f701f6045c161821d057e03cc1be8bfb070a2d24017861f04b6038c0c687b10fe619a433581ab06a20dbc72e8aa7084a3ffc2bd41ab801a0d6c8a8830305f903ce00682ff07ee03ec08b82c3005e13e407d800d105a05d4851813105fe0fdc08b82c3043a00bc30f818d0f0a007c3d882d50cd60c0c21280f30b61046634d876b088e1ad208bd2a704de01ac41640fb87ee0bfc006811304ca03ea089cf85033103ee12581170e9248b4017825f05fe00341fb843b169203ec07b8113023206ac00840fb8f0a092c08b82d50e9200bc91780fa83ff00340798e16822f0bfc1fb800d08762d240c681ff005e045c0d1c71b01c6003400f8bb5175a27ac0d185ab218d068e071800d0f220e141338acd0e5e068c00841178b06241c5038a0d022e113a0ffc0e303fb187c006801f033e2ed20c6c3f705fe1e14006801f031a07f40178239033209940fc8749066a27bc7fc81fe84730fdc17f878507fe0cd411c8c2d254d08e617f878507fe08e4605897e84731e1417f83f707fe0cbc0fe821d005e0634008874909f611ec1bd8173083e093456b823888f707f40178749031a004427d878505fe0fdc1ff821d18d608e21ffc3f705fe003423f80e303fa00bc30f818d07ee0bfc006808f09020afc12d8b4908f62284851882d02ea0ffc77b447b801a0fdc0478481057e096c0fe821d05fe1e145fd83bb03fa087400683f7011e120415f8b4904b6038c017861f02fa060423d915107ff046418183fe88f7038c72e84f90c3e19ac55383ff970a27620fec18d07ee0bfc0fe83ff08f63944953447b801a20b403581731806248a1ffc3f705fe1e1419a886b0e5e28020fec18d07ee0bfc3c2800d033207e40fe833483330dec0cc838283fb0bfc00683f708762d240c6825f058600443978509046a03ec1a7811902261fcc0d5c4c108e607f400b8acc831b0fdc17f8785001a0234045818d0356068c07b802f23ce205c1be843b16922fec91781a781ca0d6a0c6c3f705fe1e1419a818d005e3c040d38b2a831b1e1417f83f7066a063429f822712fd063604682ff003606348f3878507ee0cbc19a808b0e7608b43f1835101c9052e183814a86971b8c02986e084730cbc19a822d0dae08e43ab87f2849b1f4c23d87d8843b1e144634111833e2eb2074c7e111160b52072c96713760d2c2c788d5001a007c298811113de23dc48b8b870baa1744074857b17fa1b3c33180e508f203042878b5110ee14842b08693043a0932088c31b0fc2272c28f83ff02222f94397801087ff1f841ff87851c6514f639880108a23011c1a8800d0a3e167c3a488230d121a0424b817b09be) (q (ReplayFast.packedGroup 6 0x1e4452485b080eb0d1c6548a0b0692255c19b81131d6604541958075002200341fa81b30006266203ac337141632a41a3834912ae0454089804705260914196819f011a14546b3859d156a082c4d78529136615e423b849108ae11842358bf70a9e051403884c5018e01d400f411582263acc0cf80e301ee375c088c515065a2e0c088859d135d044e0238293048e0cb40cf82e709d6023c7b480e3170615fc4d784770b3a136202ec5cb003d003650583470692255c07b808d066e044c0068785003e01740f08531136e3954197411394160d1c1a4895719520cdc84b89ad021616744d789b50a8e1df44d98b6f136e1a64941802d0416044c3838c7908ca11ac269871b24da200c532801e82274a0c105802d0d321df438280f70462070c089926d0b423d7c798817f0f5d044e23080d7186d03ee3ed80fa82173acc023810b1366067c44c832d0222143428a8663002206c407b915b05ae06ba088c04712d612540468477173e359a085ceb3008e208c28f881d0fce004428385050ea6336499d86810dea2c2207dc2350b2503a675987e10a21039604a846d0b3a1e04328890315ad028e4ca90f70f1900b63be8d30805300a4051805d005a03a44bc800d06aa101c00f810b01f627bc4ec89cb03ae0392085c027129e22f207dca07006a274a074c0e900ba028c01680290e52003407d869f0dc21264085891313ed042e006801f1632245c70340fb805225e4006801f0052028c02e802d080e03ec0728113021503ee006801f0052028c02e802d080e067c0888531022627bc48b89cb175a03ec023859d01c61e140a283511155044e006891282230034051805d005a03a43948113008e167408a81170dc21da435080d90221045e08b84d30b45045e25b8efd0aa104563ba844d0dc211a425b84f724f504462ce8047001a007c2b5856d08d218640bd812701c62c6408841139632272a072c00d003e14c448b80e50e29042e4f48621170e2582079cf79131903a605186eb005a101c006801f07f2017401489f6805b00b402ec0a30e5201743ed86f501e63a145af810b075e03a4547410b8fb603cc74286f501460174394800d03020ecc14a828f0dca3c5434f8b0b1e4903ce37a87db01461ca43b487670f8e2952074c33309aa3c12016c029136a03cc074802901461ca401683e7041a187c006801f0a6203ee0cf8aff13ee244c6128c090b7616bc2618a790182197a079c029014627a2074c029014627a401489a3001a007c2988029001a007c4fb86210e52003400f85d30b620d84544835f0ec9028e01480e1136a1ca401487e1021603ec47680a3138a147c5f2897e81471ca401480fb01d2028c079872901f603a4159898281471f8447683410146268a085c0e10fc212840b440fb8e5200a407987e101c203ec35f8169138a147c3ad89f71346263c4da82cd0682327a07fc0470b3e3a0207dc0e10e521f840798029011a191c329851723d61f443b3877301f61a0434380ff021607542d28ef500da15bc7878d7f16cd042e39487e10c8e1f443b9876f01c203cc8f58653039e045408f8c9318e232441a584b1018903fe046859f01fe07548ae8ef512120314258847d0a1503ee39480e101e61f8432391eb0fa21dbc95f87730942145c329808d0052181407d817f02f605d40c086ab0216142c4e28a8708fa124a085c5170c8e1f8407080f323d6128439487d10ede4afc30280fb02ea1dcc0c083810db61d4a07dc729001a186c26a8c9081c31f84070872914be1f3407d9167077a00a407992f681f703ec07086650a2e1ca43f08a5f0f9a0f9c3b780f30f621d4c3ad81ef18e2105c20d86710d1218140bf8bdf194e160c21285a50252038c24786c50ec903ee07086650a2e1ca43f08a5f0f9a042c1718a5b18e21be40e886710d12104c30289190b49038601487e1113a364c3948a5f0ede03a40708daf0dc103863f0872911da083433780e105b610bc323861f113a297c3b880f3001a1ec41b880fb18e21bdc36d805f1c7a12dc898856f003608bc2128353021602e207dc2db0fc21d5205cd0ab11d500a601487e10d321ca437986e1001a1d4c28b837101724a343a480110fa20fec3b39204817300a43f087290de6044c34c86e1001a1f4c0748767033100a634c87290de61b8424c800d003e1ec408b805d031a02e43b38781084a0d5401481a30fb100a600683550f6210940cf801f07ee24f457f8029122e16ba05cc11700ba044c13487290de60edc0cf86990dc21264006801f01720fec00884b109ee1d4c3e08af90a4e05541aa85af122e32b453a8028817334c408b818d0172017408987290de60edc34c86e100a6003400f910106e2134c18382bb0a023d441be80d70ee20e1406280e301f61e44088c11113dd03ee08b818d017201740cf800d003e0d5407d887b1769063608987290de60edc34c86e100a600341f387e31cfe083425f910b16b502e608b805d033e1a6439486f30dc21264006801f0f621b2405c87851e82063421283550b5e229448b8cad065a177c2a5418d81721dcc3b887670e521bcc08b869900ba00346c183f10b4e1f0448040b98e521bcc08b83b70d324afc02e818d0172360c0aa85a7093a244205cc7290d321bcc370811700ba063408983b700a609a40068613034e1f641fd836d06ee00440ed8ae50962) (ReplayFast.packedGroup 6 0x9240f88e7f0eae1fa428d899508a201c493181cd08520e9c061408b84420b8c16382c080ef01dc6538a0b066e167c02381d3025e2a6c045898f013a091410590688117329c023859f066e282c0e9817f0a322a6c071812f08ee0a4c03880dd1d12452203bcca714160cdc0bf85130b3e074c04580771daa08ca03bcca7008e282c2cf833703a6022c09780c70466263c3268dc7229201dc8d38b708117011c045417fa0be329c0238a0b0b3e074c19b837902fe022e0458e8682ff011c2cf8a9b03a617042cf804703a604bc263817f0466263c3268eba86f3167c02381d3025e091c16e898f16061254122849700e2082c22180d683c3052400f40b588ca193405a818710360de46c18aa101b610d43c0846d0d66080c93e80c7089e194426b844d120e0c5445282eb05da0bc41798581101200cc0f0847b08ff1e145f1444d816a061c1bc878108da49f432884d7054211ea1bcc0b5030e206c32884d7089e19343c0876f0eee1a6c06d9069154236fc3d78379066e417c0068415065d0de63c080b5030e193440d869b01b62a843d7838508da1ac410180c7063102d6227865106f202d440d8d4f14064064823861f14ca0aea05ac65108fe393c328847f124219343bb869b016a1134302890505220a74375838111c511361bc846d0f02113223fc37908da1e042cc844d889a241423dca031276411a226c5cd0dd6280c3c6914086f313f42988465089e0de44c9802f13f6113453f437985da29fc4b180eb0b1e0de2232c44f08b30d244b2444f808e14ca226c2ef134d0ba64ca802f13510b2e1eb837c845711e42b0412588d61464272849904fa468417f8383029e0544008812504560ba4165444b9e620df21f4c24b07d101ee03d868f09e2079e2778ac50daa079c111444585b21d5221dc151057510863b58a7a883f08e41268070883b12542838e8088371fb428b85030ce236e212cc7ed04b10b0e16d82c30eb1105e11c824d142e1fb460c875d07ae19da209c51704ca1a1a200c37d0ef20aea1ffc7ed05c6072c567855a87fb112c6b043ef9a1a0aea121c7ed12320b8c73f804514720b1c121422d828a0fba02dca27114615ba01ec7850fc61ddc34d869d03ae016c116803d06690fee23082f907e7073449f43e9810e0232164c75d14721d5416482c306fe0dec0a487770eda2c4c11842958efa0a540a887af0d364ad4798404d8efa0e3c026814902a21a6c22286ad0462137c046404d8efa0aec02e82b304d6111425c924700e213dc16f804c87a32cb43d4826b1e610eee10687b514fa187c1de82bb06fa0ae4799438f8d3a2fa21bbc7810d36119c35643758e5629f21b4c2b306d10dc60aa8555003602fe0f8820b06b602fa1b6c20d0f02353c5d1436984d601c21b0c7e91baa0b8c7948a3886bf1fa48b143558f521e9c1358a8e86a30234817801e869733bc5ee90b705750cce2ce8ac286574a9c27c82ba83530e141b440bf835202fc19843238eca14c427e4049809204a456b80948093012420084868437086c59b8748862f0bac5ef83a907a104ae298832282170d248e1800312cd03a60068a0b19520d244ab89b9062e0cdc4d68047103a167c28f8e810a0e11f4644810b267603a44de832b066604ac3029226866700dc6b289ae8657255c28f859f008e125c319832b00e211ac4da432b839e093434141b78b3608340db431788ee20744d642098c4208220fec5e919c1026e0fe809a829b18a40a641d58f0207520e1c785038506de3bf81b6861f0edc1a5430580d64b4217ec5a90cb10b9e2d48614802f16a400b42d78b522ef2169c5a9096d0b362d4864e803f172400f42bb8b8a007a0a8c151003d051e0a3801e857317ec00f42b78bfe007a159c603003d0aae2de801e8287050c00f42958b72007a0a4c149003d053e0a7801e851717f400f427d8952007a135c601003d099e322801e84cb190400f424d8bf2007a125c5f7003d08e62fa801e846b17cc00f422f8966007a114c4a5003d087625a801e842f12b400f4087810e007a106c53b003d08262e7858483ff2a5421041fd871e018a0f7cd31152507867a0888283b7282497941d98efe2092077c0ef0b15075e1f6845883ab1ddc402412b8b3a04aa0e1c2ff10b105b63f6816c81071df404140cf8b2a033a0dbc7e710f905de305817683671df489c40258b3200920d8c76711f504fe0a2813e80a3150c02841ab862e12320d3c77d24d9009e3c086428013009c00441a387d23b620ccc77f04f90636250830e82f70c1440940bb894202ea0bac7e3115d05be17f83f282d31dfc724415780be085a094c59d124d049e3be871080831fac02041258d3a3cf2037c06f05a503ee5d780fa823f1df45db411d8f020472029c26b00a5045e1828156822b1df429241138fb61c8a088c77d041102762308dc6801b0d1c00689ac811b170c00f40758b8e007a006cca914160d1c1a48957066e01d4114800d01c603dc6eb819f022226e2006c347137200346548a0b00ea089c28a83470692255c023832d033e0cdc0468d670b3a26bc29489b31aca11dc248845717ee153c2e684c5018e0c2c00f81250eca07640b7868f256626da006c0751952282c114809d068e26e46548a0b00ea089c1a3832d136600340d9800302260fd44cc41138366282c001899905fe0aac00f8ae90a62))))) (q (q (q (ReplayFast.packedGroup 6 0x181c3bf85990ace117c2af80c7071a04a407480dd01b20094084893514561a8413088a312720802084c0270c0e16642af800b00a2031c0b8812881d312642af8d4f0c0e0aec30f890e80a3181c3bf85990ace117c234855f09ae0e3479880e9034a037406c830309020424028851304ca023434183fd02361252074c77f0ace117c23483571a9e0c0a013c027041a05dc01389cd041a18cc2078154804f27d430380e9004e056c0bbc4991405056e50189f502b61a643bf8607004e2c3c2438c57121e187c15d81730365056e01389cd094a44f2013c9f50c0e009c074c59b03b1009e3bf800b13ea181c0bb815b0df6315c1d58f31075a11bc01380e90add05de09386070efe131c62b8a2709b20524550415b89262732084c77f144e04240b74129937a425c5d84101a1522aba074c19b0c0e19fc33d866b0137289c1d68f310efe353c2ae8dbb09062d2c2538011011f0fd40d7406d868e03a201cc633081d002e303877f00da018c70487dd00162b1c0bc80390b32379201cc77f0c0e01b4704806300162f6c08a808f0efe181c704859b088e00e2047c06d00161c5c30381152025002e03687dd0efe181c704809100c613f404785990332086404d8453113e006c3b8846d08d2002c0ad80710e260b4c0bc86850c92223c080408f8efe181c0368e090fba018c0478a2b0df628ec38081790a46166c809408f80da1f743bf86071c12023c2cd812915421c3c4724129807205543bc859b0fba1dfc3038e09012213f43898d9f181a13740bb86810392191c3a480170d7e2982047c06d0c0e1f740478b2d067d023e0368063070a1f743bf86071c12024403b87131b3e303427084dd1bb222b41768e391ade080c3ba87710ef2055451b8def192a21a2036c60700da166c27b808f0fce147c34581cf158e3fba047ca0309ee01b42cd80770c0e04a4047829117be0f4c27d8607072a031c06e8d6312690a460d2847b041906960cd877f066620bc43241298b3601dc26b846d02522a84271408f80da166c303808f02e312641a5408f857e13dc036859b0c0e1dfc1ca83330ace0374798848108be1ebc148830701b20694028808f17ba05c227bc4f70e2e0f4c5ef806d00ee181c28189bd13560e1c4fc870508420c4c06383948a072abc0db44fb955e083227bc06d0b36181c4fa89cd03b20afe15f820c82e3023430f907680db181c3bf81710b3201b43f384d38a3e376434581791b650c0e798830709023784513406d82e2166403b806d0606135c23686fb09c50c0e4fc830300da05c42cc860709a613ae3bf83570ad611ee0aa863325390d5e6a7835702fa0eac09e819886af24d4355806b03310c0e03681710b32181c3bf820d0ace157c22f8d4f003e0aec117861f04ce00441818bf10ad10c0e2638307235501b60b885990c0e13ac23d84d708da0c0c0aa8453027a353c036833f057e15d41ab44eb8c0e1dfc10685670abe353c1b141718c0e05c43f3871707a64bd43dc861f155e1dfc106829c89a70f4c557417182e20afc4e6447b857e27e20b8c607041a134c0b88c570d321bec263856917e2304430f871b05761b8c0b9828f076505c610686070efe05c4263856917e2187c15d808d1a9e11ea0b8c4d3041a181c3bf87ab126a13ac2b48bf10c3e0aec0b8808c89d708340f081491afe3d9c15d44d389a613aa277c20d02fa05cc1b1856e89d727d4303877f0f56289c55084d902920cfa26cc20d05760d8c7b344d3867e131e10686070efe3cc42438a5d001635f400f44c193e20f144d044bf936e12de5b789b2896b0f14259d099205912a650183c5134d12964dc89cd078a266a1a5c77f041a0d2c2b543438686258a1b1c01f19de0aea12fc77f0949014612f836300a2005a252c4a5095112b68168aaf21360cb2254c7f10f5512965638a2686a32adc501434b8efe08341a8834b0acd12760988ae0893326e43198aeb134d124e80c8a64888f111c229433f867e269a15fc63320ed070e0e1892307ee07ec15f8c6a888f111c6464491842e007a247c7790ee2089c588448d81f23322243c20d090e353c00f82bb09a63d9a243c20d0ad615bc33584d301190f268d186b4878f0f1c1e444818e261dfc0388c010ad605f43d74171851608343bf864b18ae05c423dcd7f0add0a763d387ab053a023415d8a5d246d11de117808c88cb085c373446382921144649815088a3087434f86e08147028c5184411882202d2226c4430dbe0aaa221c7770d3e05441c042ab84c640541eb82ab21f910a611783d6874717942f083a308c62182202c69903a605fc1eb8405074a4862202c1d3083e0cf410b8f3301ae01c219ed061125600440438267011905fe1178305125605fa03bc33d00ed0be617c86e086f31b8495f82f9842e01c2163c20d0f020ddc1c7843a8117022c73f42c18fd6092c3d642a79196301c2ac42938f6a224c32f423385c62b1c3f4823281af05243558183010e035c10e801e84932b5c0e683a70e9d050e0a182ba848b1dac2c6808684670ec448f420b8fc60b8c73f8c190a7905fe20f8087025f08bc132808c82470e941d3802680ef01dc8a540c3842e0232051c7ed151e0ec41d48ac7111214742028f590db20a9a04ec3b105f101de091905f00ee329c80b80e5066e282c04e87050dd6028a04ec0e523f2022c110804705c6) (ReplayFast.packedGroup 6 0x3c048851f0fce3e740be824b030e40b45ef861f0eca149c0b8418782fa092c00780910a3e1f9c739876b02e2187c871417d8c66438a0b8c6810d0e457c15d416b849602d60a78267057502460038f9d1666001c03b89b521c602d480287b7012204968ab80e9022f0e1c15740b5a196434a048c00f00ee26d43db87b90e36187c5578e730ed61f9c12582bb02922b1c039c7ad070a3cc4205851d04ad00965c58968801f01b45018025093200944fa800f0df61df40038073070a26e44eb89a70952016e08b87b8804b27d400789c9012229140b8400f80b6124c4fd89f50222003c3be89c90496185c80c9047227a1a3c30f83bd004a01cc1d58f310a3211ac092822909c9003e4fa800f02d602d44de8177932e26ac1629282816b05ac1e989f5001e30445f8871b0c3e2abc34c86fb0dc61df41258073051e02d40f9928282e31a6437d877d09a22ffc35692ef18ad05ae00789f501223c7c569416993fe10944cb8ecf1355003e501800713f63eac691800e82b706fc756414581f22ce209ec5290f6e28845c48278825307a4111412784ca004208bc2af1781030629b8163167102fe2418010816b1a6437d8451015a021c0a382ba815b28ac17c40958496025410b821d1e6201c400580a982921aaa04aca6907d1024634c86fb0efa05fc1258073067a085c798407384961eba02dc9b9095244f4501403982923cd2012caa10f3a0524200400f937228b4468899306720bb40ca82f701da122c400400b810e10ea003c039000e003c00580251371003e00380390efe002c2368025001e004e37d869900e5003e01c800709fa003c005802513f6004c4d34025822a047c3828c01053234b2005c007001600e44e48115023e1c144394017a32e33344f5400f800e00e4012800f07b61bec34c846d0efe01ca007c039004a11b4003800b001a1dfc00b800f0ee21de40aa8555022e080c27187af0b3a0e141b88e391109003e00b800f0072001c1ed8025016a13f4005805b0b9a300413b819f0c4214c408d8a790cbe23444fd878b0181016e01c846d000e002c006877f0f5e05ac695856f075a0bb42ce88ad027a2e3c3c2822c802f003c01c800707b6009409384fd001600343bf879b0f3a067c02d87710ef205540ef8bad0d9e038c50980170251016e23684fd1a5615bc2ce80c7038622141768ccd0685009600383db1391003e00383db001627b2003c00b001a00e43bf800f137a00944cc82ef031e26b4003846d030e35bc196838518ae40b2012c00b001e26cc4de8039024e1fc438289ad1b061a645b789b6801f00e400581450e0a003c012846d1b060254696877500b617340c38fe11af602b44d08b8712a9016e3bf805a804b003c01289cd001600e40488f3713350246006919713420e1c18884ad04064a0a012c9cd0016003c145820d017e2bac4cd400f80720514382800b001a049c012809108da360c04a8d2d0ede1dd43bb869b0d3a195c60081870f3e0a341ad882b07020ef400790a3155e0cc497a4091804a051401c815b0c4205a44e6870514ca024438d80a882d3271c5b289cc82c70bc417a415b8016270a084cd4d05a1009601c81450e0a002c006877f0516083408487af070a3cc4237856f018e0c641e482030d361a7469680d900490516005803914061fc409389a7078a0d444f640d5826a0f0a01cc03901aa037601489f481ab00e406e800b001a13f42a3819f15de26d44f489a313e6188408d853105de2d0c1c38cb509160c4c0f28d2f0ac2209c06a81bb16a2058a094c9ed1372264c5d680ef05da22ea00bc4fd07ee0cd40fc81fb07060eb43658016823706e42ea892881bb00e41ed89f4807327e401c800b01ba001e1068d6d02aa1de43b8819f000e35ec3dc8bf1176a0ef41138bd881bb00e406e902b155d03760058039051602fc81587b8817f187c19690990576026e1e2919a807327e401c800b1ada0d74003c20d02aa077c3b88527033e13cc18487b90f6a28846288bb50ab2001c5098581015e363201cc03913f102463bf87b90f6a0ef438d83a0807302fc00589c50efe0b3453280391f46066c04887f101ba13ac37a87af1e620eb4234851b03ba026c2b74007800e10f42da40bf8016271408480bf21c60bfc558811a81bb1dfc2ce83330ad63cc406e825e82370424145877f02363cc41d68469066615bc6a7813d0655046e145825f02920df2084c28b0efe066c3f886f50f5e018c798410182a213e495340bf85161dfc30f82bb0292097c1d58f3108d224ea058c4c1136502461458c0107562994557871b077a0e2a031c217003e0146231814f0e6d00e65578a650f6643aa012c5a71a9e0d8c2b3400b8efe181c00580250226018c05d80911c121f740c98bf900e21c4c0be8179007201442cc846d0aad01460aa801b0ef21dd45fc87850a46166c2a980bf0d6500e63bf856f08ce1a940a2847e804b00940288039036e166c3f386070162147c34581cf03922b1c17e8509027501460128051007300e4382816881d318cc81640518fce181c3bf859909a500e601c820d01d2273201cc025007235fc02889f901d3009438b810080a31c5c303877f003e36cc0b481730e1a0eca01cc0250c0e1dfc2b786070efe36cc5ed8168804f03e453f89fe804b00941068177004a0554106803914050096005802700a2)) (q (ReplayFast.packedGroup 6 0x1bd403080730d321df44e8852b0112152c22b86ac8113003c34c877d00361bd400285cd18ae02243da87b90e3602c46fa8c771e6101ce36489e900e626bc262804c80e73cdc0b489d2809b188c295831f003a152c2d783090c6e10e4251402d801e045c030801b000a001c02689db13e2033429585cf0a96115c016404d80c20014003804d116a26bc4d984c5130a01cc2958623147e0bb45d9831f0eca057434986910ffd01360308005000e281c026852b028e3cdc0b44147931a0f2c1768ec70f6e1b0c3b2411780c200144fc90eb0c4627a2044c63300c3003c00d8005000e045c0bb80891af60182044c1af0d321df437a838f034e4a0c3568087255a49ac1078461046208bc15981470f5e06a4590813f053d0186003801b001e045c0bb81af000a00340cf877d0dea26ac4cc899d1342426404487bb133a01844588fa704f6007413984790ab214dc0b1928307b2080c70a4177800e006c007811703321a643be86f5000a06946bd838f034e4a0c3568087255a083c2308231028e06a430f8177137a2ecc4c24177800e006c00786f5022e066400281a51af64a0c3be838f010e083c0d386990d5a11849568231028e06a430f8c0f02ed069600283d32019066600d800f0dea06cc007801b0dea014479886ab010e06640d28abd04d2110c7da41a59e620df41bf876d04c606943d741998dea014479881a900ba098c10e8b34822f26d44fc801b001e06640d7902b156e045a02dc38700b5045e0db8199000a006c00781af13421ee45e0800d022d06de002800714cd06be37a8051035e06ce135821700c624ac04341af89060bfc79886ab06fa0e0404383f504c60044038822f056607820d4c0c3057606961598070833327e400786c9000a06641e989b513d230447558abb0e4e15644d1884b024906664da800f003606641e5898e83331bd43db87b90e36187c22883b700160acc135807106f23cc4131844281d30acc135916c803b178400e400f800a001c503800f000e03a40cc819b93b627fc295816a833303a40078005095905f64e889af1e6e2672074c0e9001e001c4ed800513e2173c29589ff137a23641ae8a7f0c4a05c631081458a5616bc0ae849f02c620e2074c35d001e03a40a28b65136e05a62e78623072e0ad441b815d8a5605720a2c00f000a03be4548a6481d3003c002800713a249545e3404d93a226bc6fc8988801f00140038a07000a003c4ff902301de0014007801b01d2271c026897a81df003c00289ff13d6434c55b400f8d1e03bc0b4814501de003c002801b01d22734026898081134a1c5b68088809b1c143be838f009a021c7808295053e1d3428a85010eae007c16f836881df03a400d8005096e03bc5b1861f009a18a44bb40ef896a29f2007c16901d2006c0028171137a265c4f8834105da22ec46c87050efa1e1c139817d001e06645c18da508f203bc4e6878303be0ef4043819b0ef61a6c0a892a706fa13e43cf800a83371ddc19483068333187c4c0804d8e0a1df4026838f010d05c60028171065a438a0b8d0e3152211720b4c00713b600148b840e981d227e20aec54d02ba36f2074c0e9217902be755876509da02bc33181bb007d04c65b189ea81d318a400289e8818709ac061401b800a1fc400d81eb13e9024637d877d0f4e20440c086990dc61b841478a5d00e101868e28060803727d40028a030fe202441b9800f0035024600289ec80e726bc2c889b2804f27b45b789fa8037280c0de890e801f1df459683d105662a82002c01b000a003c01389f8800b003c00d80050b0e03a2002c00f0036009c4da800f0122006c00280270d9201cc15a8e930c6e156442589a3078a049617783871b622d0a039c6f50fce092c74284210ed2054c1e28aeb1782187c38d8d470261001601389b500da049437a82ff01d21f9c03983bd18de2ffc3d68f3109763a4c15a86370ab2214453a835d0d92314453283dd0d8200141cd413184960aec3d68131035103a6013809b800e274a013c6f50fce05a200dc0070036276c00787e701d21c1404d852b0722009a0b5c0f914fd03a64fc801b801e1f9c00d870501360e44074409b849636fa00dc01b012b495c53240658a56176c70e401b9f3a001c032801b135e2cec4cc401b80ca003c3f3824b012a40b430f809b0ed6021c2108db300362b1c0b9817900ea104c25c409b853a0aec04d815280cb092c00780910fce39cc17f87670ed6049c0b587ad1e620ed44da838505fe14740b8806d0a3a01920b8ca6d02e21d4c16c82650e7d019603283bd21ce0aec04682291b2101963dc80650819049e739876b02d6092c56387a3029246ac09382ba831f1b9c1698299090901ce73987690dea1f9c3db871b257e2ffc03941878e3604ec92c409597f20c02048c00f0fce024437a809502d31df41c88699102236fc5fc8bff04960a3c14c86df0dce12141694095812202544fc800f17be0f4c3dc861f155e1bd43f3824b1d0a10843d683ef02a5025604a89f8824b39cc3b586f50fce092c031919c812b003c04886f51ce61db43b587e7012a0ef46378bff0f5a3cc40318125148a04ea092d2db130d025600780911ce61da43dc87b70c3e1c6c95f8aaf01290246007809100ee0e440038169001e02441c883d3000e40143dc8c11024a3f6a048c09113f105f65b489aa8123) (q (ReplayFast.packedGroup 6 0x3f1202cc1cb07d610c2026c9e9131e219c4d1403986aa1c34563836915f9009e1eb842e801f25f4007800513ea0a843be88d305621ec401384250072423c00287df03d500e600287df17be0f9c18b4027800a2ebc3c287df07da1f4c3cc80050fbe0d341f681b1175e1e143e98509166e223c65982fb0342055c1978e9b085a094c37384d5151d006e0008008801f280c01c89f5001e0134032801b004e1bec34c897d013a1df400286fb0d32026c1aa805906d20acc3cf922305ba462c7f38b07010e020202cc0050efa1bec1aa809b0d32315c54783af0762105410b80ad1e1a1cf4827874d091e11da00dc065009a00e408189f5001e001420389ed13ae264c2c88c5d032a01cc00d85cd037a342432f866109da01642df401b93da264c62e81030efa00142038f9b00362a8468481590b7e06f4330407380e6264a00dc99305da27b446880770efa0014203878906ba0ea47cd8aa1039a05240c180c720ae006c18a409b8df61df4002809b06d209ac0884065809a00e44fa820d051634f44e4404d801e27b43119047001e27b403289d70b9e1644364804c813b1df400291f9008e0e3c35683fb08c24542029cfab211d00e64be8107013a003c01c89f500a6009a04ec00f13da25944fa8ceb13ae03541b9405380a61a64002834d022a4a0c10783690139045637d80050efa0d5434c8045022a315c1b482b304d6488c1078fe708e20464040c6e10e7a413c284808100b904560028a8f075e108c2328217118649ac11f4107820e00e44fa800f00ca0a2c08a834b20322a7c145820d0efa355c15d4115851600141b6889a80cb01943118107208d019600789ec8073003c49b800f13ea27b406a8065016e08341459123007102de4b280b71325044634c82ab045e0c12083c0d513e9027604e8c5681ab1a6437d80051b062152061c4191bbd00e600283a90efa00e415d4053800a0ea41f0889b05fe305c6378e2f04d2014c06140cb8692258a061c14f029205440438011145601c434f86e10a12030a054c34912b5004e00283a90025029610e805c80370a0c1d14013814a004c04d87690ed61db461f806b18ea1d3400d84d1015901ae23b82bb029e004200dc09b0eda1dac00283a900d605240f081a9045e006a009c0a501361db43b580050f2e28ac794801303c208bc008409b800a0ea404d864b0152021a052c00507520acc1358a2b00e2098c16e918b0899026e00283a90f5e192c0f0821d045e1b6c18383d71c5d02464b2859713d901ce57989a680cb264c0de905a80c3274c5c4898e802700141d483e50f5a0df40a08a2a801f27d4003c8d3000b01840078005000e004c0c98a068027003c0038a070026001400787b1000e097421282ef0b0e29fc4ea4061801e001c503801300c21df400284fd0fba1ef45fc8091000a045c0074013801e001c5038061000a1f74088400f800a13f40038013005201cc0078985135e26dc1768068801f004c0398061000a047c08a81810b9a1c14014806d09fa1ec400380650cb60b9c57f8bf906ba003c312810705da264422e8144801f003c4ea407380c2001408f8115030200a427e800702260b9c1908bf880cb0014009802909fa01942958073013629fc4c8409b802601cc032800509fa14ac03081150b9a047c1c287050efa2e741018d0a80e701841768bdf07222632032c005002600a400389d513120bb43d88104802726e4002806500c21df427e811b0a56173c2a584570026001427e811b0a56423c002806509fa1d8c08d85cf0a96115c04d80610efa27ec37d80728137001403284fd0236189453a85cf05de05c2032c00500da01843be84fd000e01944d789b30a561f7408887bd13320e14177876514fe376c4db8203024901964f68005014a1e140c98133000a13f429587dd00c2044412e82ef0f7a0e140368e2b0eca019453a8311062603540f280cb01360ef41e087d50c3e1ae46b24133800a1f7403081110326097417787b1000e2754082c42514fd02964f681050149024637d8699012238243df8733051e063a082c00509fa14ac03087dd0f7a0e140888bdf00da1df4715876500ca0c4418981e50406032c3478105024b1bec2048d131c110416002806d15fe01843ee87bd070a13f40888bdf04ba094404d40a580c200143ee87bd070a13f40888bdf00da001c45e8989133a0c4c1df81eb06ca0d9c5a980a5168a275412a8133020a026a06ec52b04121d9204dc367026a0d94206840b037e0a8c41e88210ac23394092406180c2001c50389b5000a13f4030809b14ea14ac06e89e90b9e18944fa802901f627cc7ce861f196a051453f411b800e275a06ec00501ba001400387b1084a3e7405dd0df0ec901860028061032602ec12e82ef1f3a1ec40038b60822f1ec400384250113161c0164061800a03747ce80050f62001c21289f5094241ba016c9d51c5a262200dcc75053d003e4c48341117a109417b8621044a1b3c761811b15c2197c2d780ed09d2127c15285810b5a15641e3866704fe093c41d82cf05120e2409c4005800a001c503800500c2006c00786f5000e00b44ed89f10a56173c2a5845713f21df4039c6990d5900b60038005005a018400d800f0dea1b2403986990112188c54b87b5077a1c6c78d811702fa051e2e7804c822f0bfc187844a8113003c00380050036) (ReplayFast.packedGroup 6 0x1c00286c9004a26d4020865b13ee27e446480090a8e015e58c8a23099e000c3e48d23145a3a4c2ac852110a2214c431883d0de2015c75682850bde06fc064858f07b900964fc808b012a00144fb89f9008227140128978811701043f689f9001208d44bc89c5011639bc86089f280c3083400d80a70852007a020c00513ee27a403089b51ef200144fb80611f7e26d44f489f911920024106819f1f2e013c58c878f03fa2cfc02085e7036a225437587f7050a1c6c4d1898f1d5a0c641db845100360c1c27380c701bd018600289e913ee27e446480091f2e2cfc7d1871d0006268c3dc929d077a055403080a780c6006c79990fd06fa098c1838071043a0adc00f40698c4601a2020c00513ee27e492b89f303121ed4317804081470594612406385721bdc031409d8c3e017204dc407063624c42e684912285025e00282ef05da26a44ca821b005d022e2cc8c2720761cda01fc7ed0e6e1d4c3aa8517007d020e0028765196a0bb417440818006269a03ac9b3131a0f2c33c4073800a26ec4d4902505de0e1c5e08aeb233208ec15484f510b60422020c00513ee1e3c1cf878d0bd2179c4648041012e0d140908b8c80d330942e986eb052501960a5801080c314c40af405984ce050a028c1d1001d01363f6834f03a6166c42b84131046004201fc2db0021002600489f4807b178c18582968013274c0028009119227dc7ca8e230f2205843c6839f0d9228a43fb40098012274a01cc00521be0bbc01789a2801300244e2401b829231c40284009800a25e428f89f71192161c004859f008e20744b5841d092e13fc650847d184e2c1423a8003006a001c03a84e100a2268a004c0050a5227dc4b08349019e28a46c480090d221a4c00d4009800a27dc00189a312c236242c3852901a215342ec85cd14522e243b2898f05e20bcc0048435086e35a42be861f01c6002c11391b7000e26d40bd8203013d006e56d801a804f14a43b282f305e22e241cd803f1d1100963f68aab05c6309c3758c710e361cdc0e2843e802f14a451488cb14420f643a58559032a261200acaff0069004e001899c801f0e9c0134007800a26d445389f6800b0134003800f000a2a740078025000a1df43828013002a0a8408f8a8f075e137c35687c50d61005600b800f004a005400287e90efa1c1402c8039002601ca00bc00f004a005400287e90efa1c1402c801717be00e44e8806913d500960078005153a003c009803d09fa00e403080250dea00e43b68005075201441af80e90701018601e84fd13f2274c00b819f007a13f44f48aff13e6263c0ed8f970a522e0c1128061032a110417b80ed11962002020c62d0e421ed201ec00f002e0014298803d031a00a4838403d93f227a4298819f001e005c002804106ba0ea401e84bd0dea1db41af85cd1c8500f601e814713a900f657f8005080e274c31187b50e420c2454b85cf0a5616dc4988dbd0b5e0c7c17b80a7093e200200bc00f009a005c00a80050fd21df438280590072004c01e82b100ca27fc07c8ccc807b003c0268017002a00143f4877d0e0a016401c801300e60fb4150811f007a2a3c26f808305ae296200bc015000a1fa43be870500b2005c01c40158efa00143f4801310223a1400a8a8e80e7066c032d03f22ae2f1a02ccc3b0009013600989788083067c0098005080e35ec051899c804b35ec0a94013800a004c4698005001e004c3828e670efa1fa4171809b15a20e4a009c04d001e00140128013008214c402c808113f1016600280e113f1013600780250026044c032804d0a62003c4ff80ad02d501360028a9d00b100960078013004a01040268531000a01cc040c18d20e101ce00989f8809b00143f48a9d00521bd44ed89f10b9e498404589cc804b004c007800505c60d3402680410a6200947ce800f015a1232026c0050fd203ec1f68c4b03ad009600282e30fd22a7401480d513b627c439b85cf07d602cc01240419292004e00780050f6202040268041013a004c03985310c6602e2039ce730eda00141d481270581004e0398013001e02040028039153a01dc5ef80bb02a5027600287e9013902ee3d88f9d0eca469c2948cc107aa495425740a38c66173c557831f061205744988837054d0136026807380263e740408531017501360098f9d01021ec4002800f00722a740268005075200e43b6876b05c61fa41b08ac70f4207840a48af5059501365ef815301fa1d92009c005001e028c002800f153a1b24040819f00260134039804280270204002800f153a004c01c815301fa004c007803902a602040028a9d0dea0b8c3f489c515a2022c54787ad0b9a4bdc1ea923481fb109c57991a68103003c0028081014701044e24059800a1fa4171834d00b2010412580390ece1db40d180110a2e099486640818102003c07e8081001e02b405140fd8f62271401c876d000a1d9c0d1876b069a0b8c3f48ad114722a3c1198a630866287c6158c1b15ea017201cc0050fd200e2040c00f000a0d3417187e90dea035438d873701020fac1aa84310ece1db40ce40d58dea00143f48e7e815b00141a683a907c2298a040c00f00ca0202051cf9d0a6203f204ec1d30146246204dc0050fd21c1493b84db1b8102065e389e880e7051c4f44065800a364c3b687670dea0b8c3f4834d0346016439b80110a2e)))) (q (q (ReplayFast.packedGroup 6 0x236408c80cd1a3e2c644d589bd1c4604843c88287070a0c34027810513fd013e36487f70992133432f854b0c3e149c295805c8077007c0318073009e274405388c513660e645038b190f1e17ac2f680750f921e4c749823b077a024c45489eb02621a3c6c086ed00761a5c40c81e68127029c4e889b3163217642f685eb0b9a0e643c788c50d92006c3fb90c309062b6c142808700d6109c59c8a1b0c3e15e417886b8809f007c031801d940e013c38c80bb1d263ac407e811b01262a146b287b5003a1b04057404f816622f44d781331f26318c7588399009e3a4c75585e70a421fdc4138b81050a06ec5dc407380e6029c46280b10cf226ca039c013017a01ca009c0130165018e00f8007080e018c1ae8043140e2bb404e80a7084e388c51488cb006a02944c68085115227ac3478d8114fe04f4201926f02c5021634c86f3010902965108e23032a2e2456d8944810b0f84042409d803e018c02182e3080e001c04e80a5140e2bb436486f3028e031407e809301922adc184831d0409031600d85e30f220a4c1c2861f0d56021c02e409d803e018c0218a07080e001c04e80a5829a030a04ec3e10d921a643798147010b019400d871b2286430c3da8217010e0272032c01b21861b8c370837908a209a411783a700c9017600d805d043a08bc18382ca80c7101c00f806300f2281c177800301fa334c0594079933a053401240638536029a030c157008b1e1c06c401f803e260402280cf003e35ec003807912ee0184067806302aa35b494e40638f020fc438d872d0f6a1edc30f8623077a01ac031801b1cea02942554079818e001a022c01f1302007c6bd800712da01e40538045018501e600f8d7b00f2270c003896d008a01865b7897a808b1bcc022820d00c2018c08882b700e101e600f8977000e1e042368d31003e35ec0cf896d00f21e1c04290db14c902162368781041a396466d87770d3607bc0a888e904220e941c0407988da101c3c0831b05fe0f8403481ef010a07dc41540698c46174c03c8a96808b188c3798699152e1ed494e83bd0e364afc1878211023a325c18383a706f9007e02280070f0201a404a89f1137a000c1cc8b19144626ac2e685d30dd60b1c106838f06ee20d40a8801f0a020a7c17d81ad023e0312034c045019e001c034810101fa030c09280ef00e504060348045019e001c00180c702021e1c57f807501b2409c25f804f21a5036637980d906ee0c1a080c0cf0f020bfc0779027097e270c1de8b19144617342e986eb058e0e3c1bb810081df0bfc3c086990de634c406c86af07c60e3c1bb846f0ee2083c39b807101b604fa063d03709661c6c1f84069833e0114003878108da039469888a5097e030c3c9806908ba438a061c0fd16c60352034c78108da34c425f8003144612cc37582ff01ca11b406787811b06241449d87b50f721c6c1de8445024e30cc09a881a808b001c022809501fa2d8c06a86990de6360c045404585c6001c3c08045025e05743c3819f018e11bc233830701b2273403480ef15ae083406140d98f021bcc572838f02a9031e0cf804502ba001c09782e30f0234c44e680ef204e036410683bd0b4e031c0ea85670d360ae403440d986a61e04698819f0f0e04bc17180ef204e08341de8e5904920ddc03480d9057215ba061c14902bd01a61838f3305c60e3c93b806902a20e048d5837d2382030c137406980d2270a0afc2b706c5031e58680070f021ab435986eb04061e342e685b3018e353c54c8315131a264417580690e3a0eea0aec007008a1e0423680e51a62067c57f815d13e225a44ff899725ea1a3c0758de305da0c9c3b2848b043e14d411e415d800e011409787870f0211b4698864d05c603bc0ae87770d3607bc0a8820f0d4e24ec3dc87b5077a1c6c1be87570a363cca077c19f00d203ba0aec65108da1e046c186b30ef62b5c10182eb056e0c54063881a825f04bc0a2c003133504be3c0846d1a622bfc00189a11356260c1ce89a4808b0b8c20380070f020d34001812f07c20bfc0ab8159008a067c23686510c9a07bc107893b114a05144f889ff025602143b7869b17aa054495340858f02360c9568ad70292450a022c15902ae0f841a682e30f0201142d382472592250c0f882e502aa0574354846f08ce3ccc118808506fd05763c0856d12062b5c6dd8e9b0d59056617f83e1069a1e04124838f06ee05548a880d91d360314356808508de08c20abc7810d321bcc698838f06ee11bc11880852285051617f831b0f720c24098893100d217341b6832a825f000c3c089a11356266c2368d3122ae2cfa05fc20d046a02d400d812f017d050e1f08b9a828303846474005800a2382085c005021500be002802e8033001400c4139800a42ca09ac00508e504ce002893c824f001455c4125800a1592090c0050ae1047e002836e823700148034119800a122208bc005042504560028c668227001498e4109800a4852083c00520f903f60028fa081f700147e940f9800a414a076c005204903a60028d9a8127001404940e1800a112206fc00511a9035600289fc819f00143f740c9800a265205dc005137502e60028966816700144ec40ad800a2802053c00513dd02560028a04811700144e54041800a27da01cc00512fd009600289a8800f27d400380291f3a00e41914007804a) (q (ReplayFast.packedGroup 6 0x23f42ee883d02b60ee2002c01b001e00740038049000a02542b189bc800b012401b80df017602cc3198aaf1a4600143da83cd079e11e436080c0806f0124011865b11e6008c45e802b94ca1c7402b4023916a00dc01a89ae80370114007801d000e008c00d83ff1301006e4e680950092276c2ec9261012a01244ed85d90a3e459c00d82fd0a0a0af40d54023808a00740158023000e0ffc4b84023801e00ac022801d0072022c003802312e100e60158045003a001c4b887810fda096403082e31e6600fc30481d1233e00e201fc25915ae01c4107824280730b8c12c87ed0022016c28b8c1b0ce1008e021801b0bb214ac7b1854d004600d2015c01d008a00ac00380390fda0964555801b05c63ccc56b81d1086610bc1a683bd01f500ae00e8007008a003c01f801d07ca001c1ff81cb0fda012c0158e95070a1bac217813b05c221d460b814b04221184358404b809225ca01fc03f00921fb41388e950dd6061c532404580aa013c0258185001e011402880df017603b417781ed168624bc08986a30c6e078c09b880080a3000c022c04f001e0074022899a809f0074007800700a2000c045806f0006013c3798aab007101be02480030115016e56b82310d3228e2028c025116201444ce85870069014600380491335012e025808b028a012e007801d000e01240258095009e00fc02d404f804a0bbc028404b80aa00740038049009e173432d804b00e501ae53f80d48097012c58d8aaa809f0134027801d000e0124007865b00aa01cc02dc0ed155d013e00e80070092003c01f8099009e02544d5870312d1013e02782ef000601460598cd501a9013e8ab8a64808b001c0248033804a252c4ce401b8fda09647998918802f11ac2308f332286050c0a490c502a1003e0288045003a001c00b89db012a236400789bd073210943ca858716321e3c2e685ed003627fc34786ef04da29fc5c48831108e0bc4179816308f236942be819701e2081c04f401b8dd61b2434c817f067a383c3fb8217043a004413b866704ce01c41de88ef0015003e02d800f1301005e028835d008a007402780170036037c05d80b301aa348c3478b8916720bc41798e93145a1ae403e8ac5109e04a200dc65b006601ac1cc8aed1c46288c58c8e9304761e4c267801b0e3a36045b1826d06ea213403d401b8fee006c4658b81020623d2035c8b5006e26dc514868f0e3a348c59c82f105e6388c6c0813d077208ac56240338cb622f44d789d5004f0e645118b191b02348c7498a2d099e01f4318885f02ce3ada00dc9630fee0a1404f4017803a001c379805102fe1a647078011030a013c02280170176348c749849b0a422204403808b0176007400386f302fe00e408380b30cb601bc01980b9021203e468e84cb0be1005e364865b012601fc00b8027011d005e7118aed1fd21bcc0bf86991c1e0044133801b048a01ac15d8085083e09dc00b407f8d921bcc04986991c1e01fc013806a8127196c45e8057135d01ae379817f0022099c035408f9c4625bc4a888cb145a0e645118b191d2614840ff40278d92040c5768e2312de0e645118b191d2608ec26787f711962b6c01340858906004413381c901ee023a03fc51f0de605fc7a3801104ce01bc035c01b15da01fc3e48b19077a1734861808700d501fe4ab8d8916fe115c2e68d310ed601aa037c51f01fd013e003801d00a2016c007897100a2001c00e805b001e00e4003801d00a2016c007806f008a3ffc1ae840712e6013c4b98aed121a436c6d0897b0c7a18ec3db80a50a9e1a3c3e58a6f055a1b52037c7ed22ce074c04c826504ce107c037801080b71a64379801b02fe0f5c03290c30e6e021c05a82390222107a007c259001e3ccc1268ad7082d0146028805580aa0252028c04d008a0074028807f017602cc01280ed00b501fe32d8073800642144cc88b1133a28a409c8d2300b31e3c2f6874b050a0a045c0809f03163a4c47a4051800e016408d802500a201fc06a40518fda147c379803f14da072c13382e100a1016600380030fda3e9c458899d02a6161c052898300b2455c02587b704b20b8c555834d077a045a02cc7ed0a3e1a64379803f0d5e072c13383eb24a6014620f86868097000c4b64045803a001c02489cd009600740038051009225c411a820d016a1e04022805915ae052427782bb0c3e0994871801105fe46aa02cc235041a02d43c082c7071e0ddc30f826502a21ed400884d90e361112022c0bf0089014600e8007009201360a2808a8097001c00e8049011600740038059009601240a2404b8092012c3f68235041a1e0405a807300220b6c02883d715ae01343c38e59010a0d64218842b02463ccc33e866d08de139413e800a810b1e04446404d8fda01cc11a820d016a004416d8051009a0f8417f87ed0f022b5c042851d08de0b0c88c856e810b3ccc038825b02dd01ce11a820d0a2e0994338808d15ae08a420d4059803a08d4003804900b20514007c2e304b21fb479982c915ae0744209800e80b3096411a820d0f021a6401f8059046100fe379803e80c72c640a6813280bb1bb474b83b880770534021401f880e0c6c042852b0321007600f805d003a444404a401d807625dc00f801d00bb00ec4c0803b12ee00ec01c801f007625cc203814c809f03444a8403b803e00ec4ed809513e2) (ReplayFast.packedGroup 6 0x14056800512fa00140048021003a001446880090cb6101c00189a70036259400f804301a200d471184fd140600047d58b7f145236242e6800b08b62034438810d10860f7a005c43508f235a42be861f01c6002c11391b680030014468803509fa280c4b2899305da006419d8c07032a0bb471180d100462b5439284f100021d7c297852d0d8e087c42282068003388c0688b8b0a9e1d942f5800106d5008e24d85371082202c0e08b92803f0014003800913921664208401b800a007400189a7000e2344004801b008600d400f899305da014c1a981d3080a1bfc37e841f074e035a00fc005000e007c004401b800a001c004859b00350076002897d000a002400e802180ee0d244b2801f13e9007600280070042007492840218b06006c30e401f81422722004c009001d00563c28ec5005d002600289ed003e13f40048015000a02da00fc0051406002400a89ed20be00144838aff132625940de8eb105da03ac62e8b7914e223fc1934019873e1e3c142880e802b001400a89ed09fa00142e98791070a13f42e98081093a2b3200ac005001211640028a03000e0c6c0048005080e27b4048800300d2269c0de8fb7208e103c184814d1262021c04d89d70b9a0db2009c30500e10026002897d001201dc003801909fa005405380c905da004c00f80dd0085007e227808a802b00144f6801909fa007c0048077000e00140cf80150086039c00d401f8032004e00984fc80330014056800513da101c00c8005140600ec004800500ee001c00ec44f1391006e20889c8803300140568011800a0202004c353000a006427e878507da3af4009802f05fe2f547a28bf522a2223c008869f0fb212c437086eb003600240218e9511b5006e34f81550281004e00980a7004a0bbc298876501160104104844f0165004e00d81450536011c22782410025006e00189a2803300144f6800f003600640028a031392101c227803a803700640028a03080e0514227801a80330014501831b0206101c00489e9033e003c0018069134608347db8629167e411c2078309042a1c6c04d85cd029e054434f821d01c211540468505053d005e00289ec801f02b4002c00500da003c00b800501ea01da007c005001a003c002801700ce001403b83370fc60fb40d88029005e0b8c3b0843101d205e408b823100323264507401985c61f8c0ba886d21ca0a7a00bc017000a019c03680190fda0b8c03b8337003a096408583e10ff10076002834900ce01b44b080198fda0b8c0028077146224640e980ab143d005e0cf8005001a0d24007801712be25a44ac800500322dbc06540198c5200141a480b900ce0b8c34c86f31b0602a42f18292802f003c0028067001a01dc00c8017003e0074033804d0086270c38c808a803f001403b800d00ce003c00c80170b420cdc0108055000a0cdc03b800d00ce003c00b80190b42008400f808a80431bcc34c82e305fe0f84069873701ee071c5fa8747025a1d9c11b86ae803f003c0028077001a019c00c8020802f001403b800d00ce003c00c8017003e007604a89f113b6109400e89fe803f001403b800d001e005c061800500ce01dc759800d0442089c00791f9002e09bc0238019033e007c17f83e10086008c1bd92a71e66053c13a8150803f00140098003134226947d3801d807a29fa00bc0670032067c00b809513b600ac02a40178de61a6403382e3128e011c11091f90032067c01680a7016600741ae80170b9e007a00ec0b30d92089c4618147003900b6033801900ce067c01080430057005c011caed0069005e1f082ff0de61a6400b80651a621cdc3b38bf48043101c00d401d88ca49ac038821d22a20fca00dc00300f2268200cc15901ca0132007c00500ce0d240068077001227140878960800b00140148019000a13f4014800f003614c400e80150059007629880888037003c00e8005005213f4017801a801f003c00284fd003a001c02480290042271c01f82d50ee21dbc0118b191446173437589710f020e3c1bb86ad0d5e11bc101820f00e23a6406d88ad0ad5008e01b8984804300bc0a2401b800600ca007c01d000a00a4003800f0033008427e400f89fa00ac00d83f914ee00643778aff0046017417680310a72003c66b403185da33942b0853105ed008e0798984803b0014018801d09fa14c43f1809700710076018801d000a00a427e804b00460114298804f1c5a26247468952809f27547468962808b25c40e987e30a3e167c04c91670c72017c32387490cca43d2011c04b00620074002802909fa001c022804f007e008a027c2e314620d4c0b68664809700c4003804912e200c40038049003a001401484fd138e00fc022c25907ce0b541ff8f330ee6082c0fa8914807f2f7c6664031803a001401484fd0a6200c40648e2d01a900c600284fd005200ac00e8531006238b44c64039805201aa018c68f00622bfc051403785da3332015c19f13d623342e986210a62309460485bb0b5e130c3fb4023934a27541928e9c803b001401484fd003a008606a85310d1e020a00ec00501ea0014014802f09fa006e0018aef13422694007c62102550016007801d0cb6006c002808b00563fa40118b190bb200844ed402b939a26b42a3865b004200e48554021806e00840154039820600de1cc8a771632288c54a82b51d26))) (q (ReplayFast.packedGroup 3 0x23444dc89d70732348c51480591631002e00280ad0a8e000c32d8009000201b400288d100ae1c743da8633004d002600280011371000e007800514060004006800315fe01d431490ec8007003c00580051406003c000800d1f6e0ef4003800313da1e040028001167e18a480c89b9121e103c34c8a2305fe20ac5914003800a280c007800313da000400680070f0200147db83bd0c5226e4487840f16320bfc0aa81270b9a206c43f4003800a280c0078017001200040068005000e27b400080050006385a00bc001000a005c03185e313ad002e000800513da26e467e89d6801300144e440038b9a174c1068d3c8003) (q (ReplayFast.packedGroup 2 0x1c4c982ed11a200241cc8001141613f43c88c590bba288c46b8ccd0fed001e00280ad000e0024002800309fa23cc4eb4007800a02b4001800100da001c00882ff000200bc1fb878509fa1e04641801502aa239c60b90c30e6604540b982d30025000e0028a03000a02b4000806d0016000c32d80050002) (ReplayFast.packedGroup 0 0x140568003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2306869 : (runProg 6 (evenMask 217) (s2306869,get4 s2306869 0) p2306869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h51 h52 h58 h59 h60 h61 h64 h90 h107 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u116 := (R u52 Z2647 52)
  have u50 := (R u60 (R u52 (R u51 Z2649 51) 52) 60)
  have u56 := (R u60 (R u52 (R u51 Z2652 51) 52) 60)
  have u36 := (R u60 (R u52 (R u51 Z2655 51) 52) 60)
  have u20 := (R u60 (R u52 (R u51 Z2656 51) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2306869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,(R Z4163 u56 56),Z840,Z840⟩,Z1581,Z2363⟩,⟨⟨(R u71 Z302 71),Z3746,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1073 6),(R (R Z1798 u107 107) u115 115),Z2482⟩,⟨⟨(R Z526 u107 107),Z3963,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u121 Z1257 121),(R u71 Z1999 71),Z2787⟩,⟨⟨(R u70 Z679 70),(R Z4047 u20 20),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),(R (R (R u43 Z2196 43) u59 59) u171 171),(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u51 Z916 51),Z1627,(R u43 Z2383 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3901,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z569,Z3985,Z569,Z569⟩,Z1339,Z2059,Z2820⟩,⟨⟨(R u71 Z721 71),Z4082,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1500 26),(R (R Z2270 u107 107) u124 124),Z3201⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z999 u116 116),(R u1 Z1656 1),Z2410⟩,⟨⟨(R u65 Z411 65),Z3921,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1150 71),(R u6 Z1914 6),(R u51 Z2606 51)⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,(R u60 Z1382 60),(R u121 Z2107 121),Z2887⟩,⟨⟨Z763,(R Z4104 u36 36),Z763,Z763⟩,Z1536,Z2317,Z3244⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3602,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,Z1722,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z472 u90 90),Z3941,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1204,(R u70 Z1950 70),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z642 6),(R Z4025 u50 50),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1440,Z2160,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z795 1),Z4135,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,Z2340,Z3298⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z872,Z1590,Z2368⟩,⟨⟨(R u71 Z310 71),Z3811,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1079 u150 150),Z1836,Z2486⟩,⟨⟨(R Z551 u140 140),Z3969,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1263 u90 90),(R u71 Z2004 71),Z2792⟩,⟨⟨(R u7 Z691 7),Z4066,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1483,(R u43 Z2227 43),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z929,Z1634,(R u43 Z2388 43)⟩,⟨⟨(R u1 Z376 1),(R Z3905 u20 20),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1883,Z2577⟩,⟨⟨Z576,Z3989,Z576,Z576⟩,Z1368,(R u57 (R u43 Z2067 43) 57),Z2834⟩,⟨⟨(R u71 Z729 71),Z4088,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1511,Z2276,(R Z3206 u125 125)⟩⟩,⟨⟨⟨Z188,Z3495,Z188,Z188⟩,(R Z1003 u116 116),(R u65 Z1676 65),Z2418⟩,⟨⟨(R u26 Z424 26),(R Z3925 u50 50),(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1156 71),(R u6 Z1921 6),Z2700⟩,⟨⟨Z616,Z4011,Z616,Z616⟩,(R u60 (R u26 Z1391 26) 60),Z2124,Z2894⟩,⟨⟨Z772,(R (R Z4109 u36 36) u56 56),Z772,Z772⟩,Z1540,(R Z2327 u125 125),Z3254⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3613,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1045,Z1730,Z2464⟩,⟨⟨(R u43 Z481 43),(R Z3946 u20 20),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1215,(R u7 Z1965 7),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4031,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1452 u61 61) u157 157),Z2165,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z806 1),(R Z4140 u50 50),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,Z2345,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z892 u90 90),(R (R Z1613 u64 64) u160 160),Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3866,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),(R Z1848 u116 116),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z558,Z3975,Z558,Z558⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z2038,Z2797⟩,⟨⟨(R u7 Z700 7),Z4072,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R u60 Z2235 60),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3425,Z88,Z88⟩,(R Z949 u115 115),Z1638,(R u43 Z2393 43)⟩,⟨⟨(R Z391 u137 137),Z3911,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1127 7),Z1890,(R Z2590 u116 116)⟩,⟨⟨Z580,Z3993,Z580,Z580⟩,Z1372,(R u57 (R u43 Z2076 43) 57),Z2841⟩,⟨⟨Z739,Z4093,Z739,Z739⟩,Z1523,(R (R Z2299 u61 61) u173 173),Z3211⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3517,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1011,(R u65 Z1684 65),(R Z2430 u107 107)⟩,⟨⟨(R u26 Z437 26),(R Z3931 u56 56),(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1186 u20 20) u56 56),(R u70 Z1935 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z625,(R Z4015 u20 20),Z625,Z625⟩,Z1409,(R (R Z2143 u58 58) u170 170),Z2901⟩,⟨⟨Z781,Z4115,Z781,Z781⟩,Z1545,Z2331,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3641,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1054 u69 69),Z1741,Z2471⟩,⟨⟨Z495,Z3953,Z495,Z495⟩,(R u57 (R u26 Z1225 26) 57),(R u7 Z1976 7),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨(R u70 Z664 70),(R (R Z4036 u20 20) u36 36),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1459,Z2169,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z821 65),Z4146,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2353,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,Z898,Z1620,Z2379⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3897,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z1852,(R u121 Z2519 121)⟩,⟨⟨Z563,Z3979,Z563,Z563⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2048,Z2805⟩,⟨⟨(R u7 Z706 7),Z4077,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1494 26),Z2260,Z3196⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,(R u1 Z1647 1),Z2398⟩,⟨⟨(R u65 Z403 65),(R Z3915 u36 36),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1142 71),(R Z1901 u69 69),(R u52 (R u51 Z2597 51) 52)⟩,⟨⟨(R Z601 u5 5),Z3999,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1376 26),(R u57 Z2083 57),(R Z2854 u115 115)⟩,⟨⟨Z755,(R Z4098 u56 56),Z755,Z755⟩,(R Z1532 u90 90),Z2306,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1027 u5 5),Z1698,(R Z2434 u107 107)⟩,⟨⟨Z451,Z3937,Z451,Z451⟩,Z1196,(R u70 Z1944 70),Z2730⟩,⟨⟨Z633,(R Z4020 u36 36),Z633,Z633⟩,(R (R Z1425 u90 90) u124 124),Z2156,Z2909⟩,⟨⟨Z789,Z4121,Z789,Z789⟩,Z1550,Z2335,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3690,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1060 6),(R u51 (R u43 Z1760 43) 51),Z2477⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,(R u57 Z1232 57),(R u71 Z1991 71),Z2783⟩,⟨⟨(R u70 Z673 70),(R (R Z4041 u20 20) u50 50),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,(R (R (R u43 Z2191 43) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z830 65),(R Z4152 u50 50),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,Z2359,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,(R Z4164 u56 56),Z845,Z845⟩,Z1585,Z2365⟩,⟨⟨(R u71 Z303 71),Z3750,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1074 6),Z1829,Z2483⟩,⟨⟨Z527,Z3964,Z527,Z527⟩,(R u121 Z1258 121),(R u71 Z2000 71),Z2788⟩,⟨⟨Z682,Z4063,Z682,Z682⟩,(R Z1480 u125 125),Z2223,(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z919 u20 20),Z1628,Z2385⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3902,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1113 7),(R Z1875 u5 5),(R Z2537 u115 115)⟩,⟨⟨Z572,Z3986,Z572,Z572⟩,(R (R Z1344 u59 59) u155 155),Z2060,Z2821⟩,⟨⟨(R u71 Z723 71),(R Z4083 u50 50),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,(R (R Z2272 u107 107) u124 124),Z3202⟩⟩,⟨⟨⟨Z141,Z3475,Z141,Z141⟩,(R Z1000 u116 116),(R u65 Z1670 65),Z2411⟩,⟨⟨(R u65 Z412 65),Z3922,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1152 71),(R u6 Z1915 6),(R u51 Z2607 51)⟩,⟨⟨Z610,Z4006,Z610,Z610⟩,(R u60 Z1385 60),(R u121 Z2109 121),Z2888⟩,⟨⟨Z766,(R Z4105 u36 36),Z766,Z766⟩,Z1537,(R Z2323 u125 125),Z3245⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3606,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1039,Z1724,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,Z1207,(R u70 Z1951 70),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4027,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1449 u157 157),Z2161,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z798 1),(R Z4136 u56 56),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,Z2341,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,(R (R Z1609 u64 64) u160 160),Z2369⟩,⟨⟨(R u71 Z311 71),Z3817,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1838,Z2487⟩,⟨⟨(R Z552 u140 140),Z3970,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u26 Z1272 26),Z2005,Z2793⟩,⟨⟨(R u7 Z694 7),Z4068,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1485,(R u60 (R u43 Z2229 43) 60),Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z935,Z1635,(R u43 Z2389 43)⟩,⟨⟨(R u1 Z377 1),(R Z3906 u20 20),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),Z1884,Z2586⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,Z1369,(R u57 Z2070 57),Z2835⟩,⟨⟨(R u71 Z730 71),Z4089,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2278,(R Z3207 u125 125)⟩⟩,⟨⟨⟨Z189,Z3498,Z189,Z189⟩,Z1004,(R u65 Z1679 65),Z2422⟩,⟨⟨(R u26 Z431 26),(R Z3926 u50 50),(R u26 Z431 26),(R u26 Z431 26)⟩,Z1158,(R u6 Z1923 6),Z2706⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,(R u60 Z1394 60),(R (R Z2138 u58 58) u170 170),Z2895⟩,⟨⟨Z775,(R Z4111 u36 36),Z775,Z775⟩,Z1541,(R Z2328 u125 125),Z3255⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3632,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,Z1731,Z2467⟩,⟨⟨(R u43 Z484 43),Z3950,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1216,(R u7 Z1967 7),Z2753⟩,⟨⟨(R u6 Z651 6),(R Z4033 u20 20),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1453 u61 61) u157 157),Z2166,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z808 1),Z4142,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1566,Z2346,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z895 u90 90),Z1615,Z2376⟩,⟨⟨Z315,Z3868,Z315,Z315⟩,(R u70 Z1095 70),(R Z1849 u116 116),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z559,Z3976,Z559,Z559⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2042,Z2802⟩,⟨⟨(R u7 Z701 7),(R Z4073 u56 56),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2236,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z950 u115 115),Z1639,(R u43 Z2394 43)⟩,⟨⟨(R u65 Z396 65),Z3912,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1892,(R Z2591 u116 116)⟩,⟨⟨Z590,Z3994,Z590,Z590⟩,Z1373,(R u57 (R u43 Z2078 43) 57),Z2846⟩,⟨⟨Z746,Z4094,Z746,Z746⟩,(R Z1528 u90 90),(R (R Z2301 u61 61) u173 173),Z3231⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3519,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1013,(R u65 Z1685 65),(R Z2431 u107 107)⟩,⟨⟨(R u26 Z440 26),(R Z3932 u56 56),(R u26 Z440 26),(R u26 Z440 26)⟩,Z1191,(R u70 Z1938 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,Z2145,(R Z2906 u116 116)⟩,⟨⟨Z784,(R Z4116 u50 50),Z784,Z784⟩,Z1546,Z2332,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3661,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1055 u69 69),Z1742,Z2473⟩,⟨⟨Z501,Z3954,Z501,Z501⟩,(R u57 (R u26 Z1226 26) 57),(R u7 Z1977 7),Z2780⟩,⟨⟨(R u70 Z667 70),(R Z4037 u20 20),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,(R u43 Z2183 43),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z824 65),(R Z4148 u50 50),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1571,Z2356,(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,Z909,Z1621,Z2380⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3898,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z1854,(R u121 Z2522 121)⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,Z1322,Z2049,Z2806⟩,⟨⟨(R u71 Z714 71),(R Z4078 u36 36),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,Z2262,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z983,(R u1 Z1650 1),(R u43 Z2399 43)⟩,⟨⟨(R u65 Z405 65),(R Z3916 u36 36),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1905,(R u52 (R u51 Z2598 51) 52)⟩,⟨⟨(R Z602 u5 5),Z4000,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1378 26),(R u121 Z2096 121),(R Z2855 u115 115)⟩,⟨⟨Z758,Z4100,Z758,Z758⟩,(R Z1533 u90 90),Z2309,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1032,(R (R Z1716 u36 36) u50 50),Z2435⟩,⟨⟨Z454,Z3938,Z454,Z454⟩,Z1198,(R u70 Z1946 70),Z2736⟩,⟨⟨(R u6 Z635 6),Z4021,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1427 u90 90) u124 124),Z2157,(R Z2910 u116 116)⟩,⟨⟨Z790,Z4122,Z790,Z790⟩,Z1552,Z2336,Z3292⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3696,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1063 6),(R u51 (R u43 Z1763 43) 51),Z2478⟩,⟨⟨(R Z522 u107 107),Z3958,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1234 57),(R u71 Z1993 71),Z2784⟩,⟨⟨(R u70 Z674 70),(R Z4043 u20 20),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1476 u125 125),(R (R (R u43 Z2193 43) u59 59) u171 171),(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u65 Z832 65),(R Z4158 u56 56),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1576,Z2360,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z850 26),Z4167,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1586,Z2366⟩,⟨⟨(R u71 Z308 71),Z3756,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1076 6),Z1830,Z2484⟩,⟨⟨Z528,(R Z3965 u50 50),Z528,Z528⟩,(R u121 Z1260 121),(R u71 Z2002 71),Z2790⟩,⟨⟨Z686,Z4064,Z686,Z686⟩,Z1481,(R u43 Z2224 43),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z925,Z1629,Z2386⟩,⟨⟨(R u1 Z370 1),Z3903,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1880,Z2573⟩,⟨⟨Z574,Z3987,Z574,Z574⟩,(R (R Z1345 u59 59) u155 155),Z2061,(R u51 Z2823 51)⟩,⟨⟨(R u71 Z726 71),Z4085,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,(R (R Z2273 u107 107) u124 124),Z3203⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3488,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1001 u116 116),(R u65 Z1673 65),Z2412⟩,⟨⟨Z417,Z3923,Z417,Z417⟩,(R u71 Z1153 71),(R u6 Z1918 6),(R u51 Z2610 51)⟩,⟨⟨Z612,(R Z4007 u56 56),Z612,Z612⟩,(R u26 Z1387 26),(R Z2112 u107 107),Z2889⟩,⟨⟨Z768,(R (R Z4106 u36 36) u50 50),Z768,Z768⟩,Z1538,(R Z2325 u125 125),Z3246⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3610,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1041,Z1725,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u43 Z478 43),Z3944,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1210,Z1952,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z647 6),(R Z4028 u56 56),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1450 u61 61) u157 157),Z2163,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u1 Z802 1),Z4138,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,Z2342,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,(R (R Z1610 u64 64) u160 160),Z2371⟩,⟨⟨(R u71 Z312 71),Z3823,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),(R Z1846 u116 116),Z2488⟩,⟨⟨(R Z553 u140 140),(R Z3971 u56 56),(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1275 26),Z2011,Z2794⟩,⟨⟨(R u7 Z695 7),Z4069,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1487 26),(R u43 Z2230 43),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3422,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z947 u115 115),Z1636,Z2390⟩,⟨⟨(R u1 Z379 1),Z3909,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1886,(R Z2588 u116 116)⟩,⟨⟨Z578,(R Z3991 u36 36),Z578,Z578⟩,Z1370,(R u57 Z2072 57),Z2836⟩,⟨⟨(R u71 Z732 71),(R Z4090 u36 36),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2283,(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z190,Z3501,Z190,Z190⟩,Z1005,(R u65 Z1681 65),Z2424⟩,⟨⟨(R u26 Z433 26),Z3929,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1163,(R u6 Z1924 6),Z2707⟩,⟨⟨Z619,Z4013,Z619,Z619⟩,Z1406,(R (R Z2140 u58 58) u170 170),Z2899⟩,⟨⟨Z777,(R Z4112 u36 36),Z777,Z777⟩,Z1543,Z2329,Z3256⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3633,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1733,Z2468⟩,⟨⟨(R u43 Z490 43),Z3951,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 (R u26 Z1220 26) 57),(R u7 Z1968 7),Z2761⟩,⟨⟨(R u6 Z653 6),(R Z4034 u20 20),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,Z2167,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z811 1),(R Z4143 u56 56),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1567,Z2348,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z896 u90 90),Z1617,Z2377⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3895,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),(R Z1850 u116 116),(R u57 Z2505 57)⟩,⟨⟨Z560,Z3977,Z560,Z560⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2043,Z2803⟩,⟨⟨(R u7 Z703 7),Z4075,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1492 26),(R u60 Z2239 60),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z979,Z1640,(R u43 Z2395 43)⟩,⟨⟨(R u65 Z399 65),Z3913,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1895,Z2592⟩,⟨⟨Z596,Z3997,Z596,Z596⟩,Z1374,(R u57 (R u43 Z2080 43) 57),Z2847⟩,⟨⟨Z749,(R Z4095 u50 50),Z749,Z749⟩,(R Z1529 u90 90),(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3521,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1022,Z1687,Z2432⟩,⟨⟨Z443,Z3935,Z443,Z443⟩,Z1193,(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z4018,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1423 u90 90) u124 124),Z2148,(R Z2907 u116 116)⟩,⟨⟨Z786,Z4118,Z786,Z786⟩,Z1547,Z2333,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3663,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1056 u69 69),Z1744,Z2474⟩,⟨⟨Z503,(R Z3955 u36 36),Z503,Z503⟩,(R u57 Z1229 57),(R u7 Z1978 7),Z2781⟩,⟨⟨(R u70 Z668 70),(R Z4039 u20 20),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R u43 Z2185 43),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z826 65),(R (R Z4149 u50 50) u56 56),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1572,Z2357,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u51 Z911 51),Z1622,Z2381⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3899,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1860,(R u121 Z2523 121)⟩,⟨⟨Z565,(R Z3981 u20 20),Z565,Z565⟩,Z1334,Z2051,(R u51 Z2817 51)⟩,⟨⟨(R u71 Z717 71),Z4079,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,Z2264,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z994,(R u1 Z1653 1),(R u43 Z2401 43)⟩,⟨⟨(R u65 Z408 65),Z3917,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),(R u6 Z1909 6),(R u52 (R u51 Z2601 51) 52)⟩,⟨⟨(R Z604 u5 5),(R Z4001 u50 50),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u60 (R u26 Z1379 26) 60),(R u121 Z2098 121),(R Z2857 u115 115)⟩,⟨⟨Z760,Z4101,Z760,Z760⟩,Z1534,Z2311,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1034,Z1720,Z2439⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,Z1200,(R u70 Z1947 70),Z2739⟩,⟨⟨(R u6 Z638 6),Z4023,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2158,(R Z2911 u116 116)⟩,⟨⟨Z791,Z4132,Z791,Z791⟩,Z1553,Z2337,Z3293⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3742,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1067 6),Z1773,Z2479⟩,⟨⟨(R Z524 u107 107),Z3961,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1235 57),(R u71 Z1994 71),Z2785⟩,⟨⟨(R u70 Z676 70),(R (R Z4044 u20 20) u56 56),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),(R (R (R u43 Z2194 43) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z835 65),Z4160,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1578,Z2361,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z868 u20 20) u50 50),Z1587,Z2367⟩,⟨⟨(R u71 Z309 71),Z3757,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1077 6),Z1834,Z2485⟩,⟨⟨(R Z550 u140 140),(R Z3966 u50 50),(R Z550 u140 140),(R Z550 u140 140)⟩,(R u121 Z1261 121),(R u71 Z2003 71),Z2791⟩,⟨⟨(R u7 Z688 7),(R Z4065 u36 36),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1482 26),(R u60 (R u43 Z2226 43) 60),(R (R (R Z3050 u107 107) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3412,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z926,Z1632,(R u43 Z2387 43)⟩,⟨⟨(R u1 Z373 1),Z3904,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1881,Z2574⟩,⟨⟨Z575,Z3988,Z575,Z575⟩,(R (R Z1346 u59 59) u155 155),Z2064,(R u51 Z2824 51)⟩,⟨⟨(R u71 Z727 71),(R Z4086 u56 56),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,(R (R Z2274 u107 107) u124 124),(R Z3205 u125 125)⟩⟩,⟨⟨⟨Z187,Z3491,Z187,Z187⟩,(R Z1002 u116 116),(R u65 Z1675 65),Z2416⟩,⟨⟨Z421,Z3924,Z421,Z421⟩,(R u71 Z1155 71),(R u6 Z1920 6),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z613,(R Z4008 u56 56),Z613,Z613⟩,(R u60 (R u26 Z1388 26) 60),Z2117,Z2893⟩,⟨⟨Z771,(R Z4108 u36 36),Z771,Z771⟩,Z1539,(R Z2326 u125 125),Z3247⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3611,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1043,Z1727,Z2462⟩,⟨⟨Z480,(R Z3945 u20 20),Z480,Z480⟩,Z1213,Z1958,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z648 6),Z4030,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1451 u61 61) u157 157),Z2164,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z804 1),Z4139,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2343,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,Z884,(R (R Z1612 u64 64) u160 160),Z2372⟩,⟨⟨(R u71 Z313 71),Z3854,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),Z1847,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z556,(R Z3972 u56 56),Z556,Z556⟩,(R u26 Z1281 26),(R (R Z2034 u36 36) u56 56),Z2796⟩,⟨⟨(R u7 Z697 7),(R Z4070 u50 50),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1488 26),(R u60 (R u43 Z2233 43) 60),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3424,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z948 u115 115),Z1637,Z2392⟩,⟨⟨(R u1 Z382 1),Z3910,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1889,(R Z2589 u116 116)⟩,⟨⟨Z579,(R Z3992 u36 36),Z579,Z579⟩,Z1371,(R u57 Z2074 57),Z2840⟩,⟨⟨Z735,Z4091,Z735,Z735⟩,Z1522,(R (R Z2297 u61 61) u173 173),(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1008,(R u65 Z1682 65),(R Z2429 u107 107)⟩,⟨⟨Z434,Z3930,Z434,Z434⟩,Z1165,(R u6 Z1925 6),Z2712⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,Z1407,(R (R Z2141 u58 58) u170 170),Z2900⟩,⟨⟨Z778,Z4114,Z778,Z778⟩,Z1544,Z2330,Z3257⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3635,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),Z1736,Z2470⟩,⟨⟨(R u43 Z493 43),Z3952,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 (R u26 Z1223 26) 57),(R u7 Z1973 7),Z2762⟩,⟨⟨(R u70 Z661 70),(R Z4035 u20 20),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2168,(R u121 Z2936 121)⟩,⟨⟨(R Z814 u145 145),Z4145,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1569,Z2351,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z897 u90 90),Z1618,Z2378⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3896,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),(R Z1851 u116 116),(R u57 Z2506 57)⟩,⟨⟨Z561,Z3978,Z561,Z561⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2045,Z2804⟩,⟨⟨(R u7 Z704 7),Z4076,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1493 26),(R u60 Z2242 60),Z3195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z980,(R u1 Z1644 1),Z2396⟩,⟨⟨(R u65 Z402 65),Z3914,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1139 71),(R Z1900 u69 69),(R Z2593 u116 116)⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,Z1375,(R u57 Z2081 57),(R Z2853 u115 115)⟩,⟨⟨Z751,Z4097,Z751,Z751⟩,(R Z1530 u90 90),Z2304,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1025 u5 5),Z1693,(R Z2433 u107 107)⟩,⟨⟨Z448,Z3936,Z448,Z448⟩,Z1194,(R u70 Z1941 70),Z2729⟩,⟨⟨(R Z631 u69 69),Z4019,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1424 u90 90) u124 124),Z2150,(R Z2908 u116 116)⟩,⟨⟨Z787,(R Z4119 u56 56),Z787,Z787⟩,Z1549,Z2334,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3689,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1057,Z1746,Z2476⟩,⟨⟨Z506,(R Z3956 u36 36),Z506,Z506⟩,(R u57 Z1231 57),(R u71 Z1988 71),Z2782⟩,⟨⟨(R u70 Z670 70),(R Z4040 u20 20),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,(R u43 Z2188 43),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z828 65),(R Z4151 u50 50),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1573,Z2358,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3385,Z35,Z35⟩,(R u51 Z913 51),Z1626,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3900,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,Z1869,(R u121 Z2531 121)⟩,⟨⟨Z566,(R Z3982 u20 20),Z566,Z566⟩,Z1336,Z2054,(R u51 Z2819 51)⟩,⟨⟨(R u71 Z720 71),Z4081,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1499 26),Z2267,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,(R u1 Z1655 1),Z2406⟩,⟨⟨(R u65 Z409 65),Z3918,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1148 71),(R u6 Z1912 6),(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨Z607,(R Z4002 u50 50),Z607,Z607⟩,Z1381,(R u121 Z2100 121),(R Z2858 u115 115)⟩,⟨⟨Z761,(R Z4102 u36 36),Z761,Z761⟩,Z1535,Z2315,Z3243⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3550,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1035,Z1721,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z468 u90 90),Z3940,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1202,(R u70 Z1949 70),Z2745⟩,⟨⟨(R u6 Z641 6),Z4024,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1434,Z2159,(R u57 Z2926 57)⟩,⟨⟨Z792,(R Z4133 u50 50),Z792,Z792⟩,Z1555,Z2339,Z3294⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3743,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),(R (R Z1797 u107 107) u115 115),Z2480⟩,⟨⟨(R Z525 u107 107),Z3962,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u121 Z1255 121),(R u71 Z1997 71),Z2786⟩,⟨⟨(R u70 Z677 70),(R Z4046 u20 20),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R (R (R u43 Z2195 43) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z837 65),Z4161,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1579,Z2362,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2306869 ok2306869)
