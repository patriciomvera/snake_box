import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2476677 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 136354743648356) (lf 15503581351) (lf 15503581351)) (lf 14564237449) (lf 13134568224772871192612)) (node (node (lf 1187857) (lf 3490135) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 1712209) (lf 1630363545496207402)) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (lf 34638710399027) (lf 972895731106496662) (lf 679987)) (node (node (lf 10805829783) (lf 12482723857) (lf 10805829783) (lf 10805829783)) (lf 4094042145) (lf 9298154428528259072156) (lf 1153061708313116862))) (node (node (node (lf 73733) (lf 3457325) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 14430150867) (lf 7315693613)) (node (node (lf 50029859659795) (lf 12482723845) (lf 50029859659795) (lf 50029859659795)) (lf 105015911211163) (lf 51133398278219) (lf 140754200363224)) (node (node (lf 88521290514576) (lf 17046683665) (lf 88521290514576) (lf 88521290514576)) (lf 14161584323) (lf 69825364451359) (lf 3350935))) (node (node (node (lf 1630343) (lf 3408193) (lf 1630343) (lf 1630343)) (lf 95669055742114) (lf 13758980293) (lf 131407143297191)) (node (node (lf 10537312403) (lf 3506539) (lf 10537312403) (lf 10537312403)) (lf 12684927125) (lf 1531270608053633044) (lf 8523735143)) (node (node (lf 981886983952629915) (lf 17046683653) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107357) (lf 8191345281055680184474) (lf 208915598770236)) (node (node (lf 1017906985415508131) (lf 125355600674856) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14295802051) (lf 9371950412022486253726) (lf 3211535))) (node (node (node (lf 1679533) (lf 3342663) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 6375989323) (lf 8121032745)) (node (node (lf 14429659287) (lf 3408249) (lf 14429659287) (lf 14429659287)) (lf 3825541145) (lf 1761367) (lf 131407076245678)) (node (node (lf 12684894365) (lf 14630469639) (lf 12684894365) (lf 12684894365)) (lf 12819325103) (lf 8389369941) (lf 1153060608667254972)) (node (node (lf 15369347237) (lf 126458065109076) (lf 15369347237) (lf 15369347237)) (lf 14430101703) (lf 843875) (lf 3424537)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833174565) (lf 138553901154406) (lf 31338833174565) (lf 31338833174565)) (lf 1044949476048404616) (lf 128108474425509)) (node (node (lf 663569) (lf 3440987) (lf 663569) (lf 663569)) (lf 11879702695) (lf 114912791199888) (lf 1941613)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 34638576115755) (lf 136903762043093) (lf 1859795)) (node (node (lf 12819095707) (lf 14362001425) (lf 12819095707) (lf 12819095707)) (lf 1441185969645944864) (lf 6376087631) (lf 17249059068))) (node (node (node (lf 1122437) (lf 3162419) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (lf 401453) (lf 14698602707) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 14362001413) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1126003273486385306) (lf 12765570287955625000986) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 116558433779736) (lf 2617548835) (lf 2617548835)) (lf 15235342531) (lf 122610245099727) (lf 3514795))) (node (node (node (lf 11342651529) (lf 3522881) (lf 11342651529) (lf 11342651529)) (lf 1417261) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 14295474325) (lf 3441009) (lf 14295474325) (lf 14295474325)) (lf 12617810068) (lf 121510330785989) (lf 8523735087)) (node (node (lf 4093878299) (lf 1105937) (lf 4093878299) (lf 4093878299)) (lf 16980091053) (lf 9224371956382669815962) (lf 1711436585126035516)) (node (node (lf 55528357404707) (lf 139649252048936) (lf 55528357404707) (lf 55528357404707)) (lf 15369609413) (lf 6241787937) (lf 3326223))) (node (node (node (lf 647185) (lf 3293515) (lf 647185) (lf 647185)) (lf 15906250925) (lf 7449862223) (lf 16712016103)) (node (node (lf 7895918115861830975622) (lf 3506553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1405189058262794264) (lf 1540282755446358038) (lf 7449747505)) (node (node (lf 14832607389) (lf 15435874311) (lf 14832607389) (lf 14832607389)) (lf 140200551866527) (lf 68725718556749) (lf 210015244501054)) (node (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 127007486173379) (lf 811043) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 139654889193596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1663051) (lf 130307766132933)) (node (node (lf 1712273) (lf 3318163) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 5704933443) (lf 892973)) (node (node (lf 7969822186296669536392) (lf 139269) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455804051482) (lf 136903762043033) (lf 206716307046456)) (node (node (lf 14966841503) (lf 15301640209) (lf 14966841503) (lf 14966841503)) (lf 4765294659) (lf 8523604055) (lf 3187075))) (node (node (node (lf 1105927) (lf 3211577) (lf 1105927) (lf 1105927)) (lf 3959791659) (lf 7315497035) (lf 131407277777123)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 97318457376912) (lf 14698569875) (lf 138554371768492)) (node (node (lf 120407060603027) (lf 15301640197) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 138003676373211) (lf 16980598971)) (node (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (lf 1613893) (lf 140202699612319) (lf 3326217))) (node (node (node (lf 630801) (lf 3227973) (lf 630801) (lf 630801)) (lf 7315234859) (lf 15906611405) (lf 66527500755045)) (node (node (lf 47830836387863) (lf 3539313) (lf 47830836387863) (lf 47830836387863)) (lf 12416508055) (lf 121510599237781) (lf 8523735119)) (node (node (lf 4093878293) (lf 11274616839) (lf 4093878293) (lf 4093878293)) (lf 4228341807) (lf 8389369947) (lf 139105067180221)) (node (node (lf 11342749859) (lf 125356808634426) (lf 11342749859) (lf 11342749859)) (lf 1630279) (lf 1585318752055590944) (lf 3227925))) (node (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 16040730831) (lf 136904835899561)) (node (node (lf 18143619768329) (lf 3375485) (lf 18143619768329) (lf 18143619768329)) (lf 12416524441) (lf 119311441748119) (lf 1657385143260479568)) (node (node (lf 4228128799) (lf 16912449543) (lf 4228128799) (lf 4228128799)) (lf 4228358201) (lf 139103053766869) (lf 141304358985919)) (node (node (lf 11342766243) (lf 138552827412566) (lf 11342766243) (lf 11342766243)) (lf 14564253893) (lf 15504007363) (lf 3490077)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (lf 89464347826477860678565896) (lf 12175256455500821782594) (lf 1062977070778040516)) (node (node (lf 3422724115) (lf 3440993) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 5839151171) (lf 8389501005)) (node (node (lf 32437673631771) (lf 10200743941) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559979) (lf 16711884953) (lf 141303956185305)) (node (node (lf 2214830105) (lf 16643981329) (lf 2214830105) (lf 2214830105)) (lf 5033746499) (lf 52232909938767) (lf 3260675))) (node (node (node (lf 581639) (lf 3277117) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 6241755205) (lf 131407277777063)) (node (node (lf 10182728842672787832836) (lf 3359083) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1378133375235407890) (lf 46734814781461) (lf 909415)) (node (node (lf 120409073901723) (lf 16643981317) (lf 120409073901723) (lf 120409073901723)) (lf 8389107757) (lf 138003542139035) (lf 1144052860663316666)) (node (node (lf 15235063971) (lf 102265856147496) (lf 15235063971) (lf 15235063971)) (lf 11953868503918561476612) (lf 1004422578034032798) (lf 3260685))) (node (node (node (lf 1417361) (lf 3162439) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 5436465223) (lf 66527500754985)) (node (node (lf 10268893331) (lf 3473779) (lf 10268893331) (lf 10268893331)) (lf 12349390998) (lf 990910679573217428) (lf 140203773452495)) (node (node (lf 10537361557) (lf 14227767303) (lf 10537361557) (lf 10537361557)) (lf 8523341855) (lf 51133398294557) (lf 1153060609606910172)) (node (node (lf 15369281699) (lf 139650460008506) (lf 15369281699) (lf 15369281699)) (lf 12027736546106338197510) (lf 6913040483) (lf 3277079))) (node (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 14966972615) (lf 7449976931)) (node (node (lf 10330428900450345598996) (lf 3473789) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622825) (lf 122609976631447) (lf 1657385142991847472)) (node (node (lf 4228112407) (lf 10200743953) (lf 4228112407) (lf 4228112407)) (lf 4228325409) (lf 139103053717709) (lf 140203773386943)) (node (node (lf 15503532199) (lf 136354072559706) (lf 15503532199) (lf 15503532199)) (lf 14564253833) (lf 55531981545509) (lf 3522847))))) (node (node (node (node (node (lf 286739) (lf 3326245) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 138553766936676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15637979273) (lf 13134568226422339960868)) (node (node (lf 139273) (lf 3539287) (lf 139273) (lf 139273)) (lf 7449468967) (lf 663631) (lf 1630363545496010794)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 34638710399019) (lf 999917878962077846) (lf 203416228479026)) (node (node (lf 12819112095) (lf 12483436602) (lf 12819112095) (lf 12819112095)) (lf 11806195463340117327904) (lf 1135028616360984732) (lf 1148555359906676926))) (node (node (node (lf 172037) (lf 3522861) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 113263389532354) (lf 1892455)) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (lf 401455) (lf 14698586323) (lf 8389501005)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 1126004373065261226) (lf 52232909905995) (lf 140754200363192)) (node (node (lf 88521290481808) (lf 17046839422) (lf 88521290481808) (lf 88521290481808)) (lf 15235326147) (lf 69825364418639) (lf 3416479))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (lf 102266259734699) (lf 14832738507) (lf 1071984270166999238)) (node (node (lf 14295408787) (lf 3285391) (lf 14295408787) (lf 14295408787)) (lf 12617973924) (lf 1531274456545656852) (lf 7449927759)) (node (node (lf 1286173) (lf 17046741118) (lf 1286173) (lf 1286173)) (lf 16980091067) (lf 9224371956933029675162) (lf 208915598639164)) (node (node (lf 1351717) (lf 126455112319016) (lf 1351717) (lf 1351717)) (lf 15369543875) (lf 6376104017) (lf 3244303))) (node (node (node (lf 918828892453732484) (lf 3162443) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 7449731147) (lf 136904835916005)) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (lf 8120639529) (lf 52232641470535) (lf 139654017433774)) (node (node (lf 14832378013) (lf 14630838362) (lf 14832378013) (lf 14832378013)) (lf 12819325087) (lf 6241820701) (lf 2089087)) (node (node (lf 8412490009117514285188) (lf 136353669906516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15503843527) (lf 6913024067) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 139653412798566) (lf 31339370061863) (lf 31339370061863)) (lf 1044953874094915720) (lf 130307497681093)) (node (node (lf 1187977) (lf 3490139) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 1728595) (lf 893029)) (node (node (lf 119309428007061) (lf 3539327) (lf 119309428007061) (lf 119309428007061)) (lf 34638576115739) (lf 119311441764505) (lf 16779067602)) (node (node (lf 14966579355) (lf 14362484822) (lf 14966579355) (lf 14966579355)) (lf 1441185969377509408) (lf 8523604059) (lf 17249059064))) (node (node (node (lf 1220741) (lf 3227955) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 5436448843) (lf 108202919607636519910162470)) (node (node (lf 14161207443) (lf 3506533) (lf 14161207443) (lf 14161207443)) (lf 401449) (lf 14430134467) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 14362386518) (lf 87421711769747) (lf 87421711769747)) (lf 1126004372998013082) (lf 12765561280206010400794) (lf 1153058409375531192)) (node (node (lf 2885984291) (lf 117657945423896) (lf 2885984291) (lf 2885984291)) (lf 14161633475) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703019) (lf 15906513101) (lf 1071983720075411622)) (node (node (lf 7822122132367603810436) (lf 3457393) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442385556) (lf 121510330785941) (lf 8523735143)) (node (node (lf 2214830101) (lf 1187975) (lf 2214830101) (lf 2214830101)) (lf 16980091037) (lf 1810525) (lf 141304224768237)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (lf 15369674949) (lf 193520355475536) (lf 3424531))) (node (node (node (lf 9961593105864873607174) (lf 3342667) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 14027448523) (lf 136904835915945)) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (lf 1515689) (lf 1540278906820018198) (lf 7315726385)) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (lf 17114325167) (lf 68725718556701) (lf 1720444884026638398)) (node (node (lf 56628003266595) (lf 125358687682646) (lf 56628003266595) (lf 56628003266595)) (lf 127008023044291) (lf 15504023779) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (lf 89464347790445215167578120) (lf 6107537483) (lf 130307766132901)) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 5704933395) (lf 8389501029)) (node (node (lf 7969822190145161576584) (lf 1187845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455803985946) (lf 16711885013) (lf 25233924152)) (node (node (lf 2214846489) (lf 15302008932) (lf 2214846489) (lf 2214846489)) (lf 5033730115) (lf 6376054815) (lf 3195139))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (lf 32438747488291) (lf 5436448837) (lf 128108608643271)) (node (node (lf 46730922074131) (lf 3457383) (lf 46730922074131) (lf 46730922074131)) (lf 97318323159184) (lf 8043744303020015894674) (lf 130307430383788)) (node (node (lf 120409073885339) (lf 15301910628) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 122610379350171) (lf 17114816731)) (node (node (lf 3422904355) (lf 136349643374616) (lf 3422904355) (lf 3422904355)) (lf 46734412128323) (lf 140202699579599) (lf 3178765))) (node (node (node (lf 630829) (lf 3260741) (lf 630829) (lf 630829)) (lf 3288703013) (lf 8707854109071898132676) (lf 57731273498665)) (node (node (lf 47830836371475) (lf 3359091) (lf 47830836371475) (lf 47830836371475)) (lf 12819161239) (lf 119311307415701) (lf 8523735087)) (node (node (lf 6241361941) (lf 11275395112) (lf 6241361941) (lf 6241361941)) (lf 4228341791) (lf 6241869853) (lf 141304224653533)) (node (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 56630687883331) (lf 193520355377184) (lf 3277077))) (node (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 13893198023) (lf 15638241449)) (node (node (lf 31338296188951) (lf 3391869) (lf 31338296188951) (lf 31338296188951)) (lf 16711622825) (lf 122610110881991) (lf 1657385143260479536)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 4228358193) (lf 121510733455517) (lf 141304358887647)) (node (node (lf 127004935774371) (lf 139652339056726) (lf 127004935774371) (lf 127004935774371)) (lf 15637995717) (lf 15504007331) (lf 3359007)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (lf 128105521160359) (lf 120410416455883) (lf 1062977070778040484)) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 5839151123) (lf 8389500973)) (node (node (lf 50029859676187) (lf 10201636888) (lf 50029859676187) (lf 50029859676187)) (lf 105016045559963) (lf 1117012018962530456) (lf 141303956185273)) (node (node (lf 2214830105) (lf 16644186232) (lf 2214830105) (lf 2214830105)) (lf 5570617411) (lf 69825364451415) (lf 3285391))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 7315497029) (lf 128108608413863)) (node (node (lf 10182981046450943836164) (lf 3391851) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12685090981) (lf 51132995510293) (lf 1040495)) (node (node (lf 120409073868947) (lf 16644087928) (lf 120409073868947) (lf 120409073868947)) (lf 8389107741) (lf 122610245066907) (lf 2072701)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 11953940561512599404548) (lf 1144036915530088606) (lf 3293453))) (node (node (node (lf 1679505) (lf 3211591) (lf 1679505) (lf 1679505)) (lf 7315365933) (lf 6376005711) (lf 8121032805)) (node (node (lf 118207768879251) (lf 3506547) (lf 118207768879251) (lf 118207768879251)) (lf 104465954029718) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 12684861595) (lf 14228185172) (lf 12684861595) (lf 12684861595)) (lf 69823216705583) (lf 68725718605901) (lf 1153060609606910140)) (node (node (lf 11611218085) (lf 117661971955796) (lf 11611218085) (lf 11611218085)) (lf 13893165251) (lf 827491) (lf 3326231))) (node (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 16040714439) (lf 7449976907)) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16711622809) (lf 122609976533143) (lf 1657384043480219696)) (node (node (lf 6375596055) (lf 10201735192) (lf 6375596055) (lf 6375596055)) (lf 4228259873) (lf 139103053717661) (lf 1153061709118554334)) (node (node (lf 11745419427) (lf 138553095848026) (lf 11745419427) (lf 11745419427)) (lf 15637995657) (lf 13134568226422340206660) (lf 3178789))))) (node (node (node (node (node (lf 548883) (lf 3162407) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 139653278580836) (lf 1384489) (lf 1384489)) (lf 1044953874766020804) (lf 130307766132963)) (node (node (lf 270353) (lf 3359067) (lf 270353) (lf 270353)) (lf 7449600047) (lf 663629) (lf 1630362445313294378)) (node (node (lf 119307280507029) (lf 3441023) (lf 119307280507029) (lf 119307280507029)) (lf 34638710399003) (lf 999917328870719638) (lf 2056419)) (node (node (lf 14966595743) (lf 14227767313) (lf 14966595743) (lf 14966595743)) (lf 1441185969646010416) (lf 1826911) (lf 141304359002361))) (node (node (node (lf 303109) (lf 3440943) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 119860593524939) (lf 57731273252903)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 14295916739) (lf 8389500973)) (node (node (lf 50031738707987) (lf 14227767301) (lf 50031738707987) (lf 50031738707987)) (lf 1126004373065261210) (lf 52232909840411) (lf 140754200232120)) (node (node (lf 88521156264080) (lf 92369177608216) (lf 88521156264080) (lf 88521156264080)) (lf 13624729795) (lf 69825364418591) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 3473729) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102266125508770) (lf 15906480331) (lf 1071984270166999206)) (node (node (lf 10537345173) (lf 3375473) (lf 10537345173) (lf 10537345173)) (lf 12617973908) (lf 121510599237843) (lf 7449927727)) (node (node (lf 2214830107) (lf 139271) (lf 2214830107) (lf 2214830107)) (lf 139100906021037) (lf 9224371956933029609626) (lf 1711436585126035516)) (node (node (lf 24741763391523) (lf 136350717116456) (lf 24741763391523) (lf 24741763391523)) (lf 125907840311491) (lf 6376103969) (lf 3260687))) (node (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (lf 11879686309) (lf 6375989319) (lf 15638257893)) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (lf 8120639513) (lf 47834326425623) (lf 7449976913)) (node (node (lf 12684861589) (lf 15301640199) (lf 12684861589) (lf 12684861589)) (lf 17114325179) (lf 8389369933) (lf 210015244632158)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 15503909063) (lf 6913024035) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 138555109113976) (lf 26940786647049) (lf 26940786647049)) (lf 1044953874766020744) (lf 130307497681061)) (node (node (lf 1319057) (lf 3277149) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 5839167571) (lf 1024109)) (node (node (lf 6789122479188201341064) (lf 1105925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32439015923739) (lf 16711885015) (lf 2039929)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 1441184869865881632) (lf 6376087583) (lf 17249042680))) (node (node (node (lf 1351813) (lf 3277107) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 5167996997) (lf 13208337187768711561254)) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (lf 97318524526761) (lf 14430134419) (lf 139104127590573)) (node (node (lf 120407194837147) (lf 14630469637) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 12765570287405265141786) (lf 17114833147)) (node (node (lf 3422855203) (lf 119856968712216) (lf 3422855203) (lf 3422855203)) (lf 15235375299) (lf 122610245099679) (lf 3383707))) (node (node (node (lf 237585) (lf 3178821) (lf 237585) (lf 237585)) (lf 3020251173) (lf 14832738501) (lf 1908841)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 12819308711) (lf 117112149942421) (lf 7449927759)) (node (node (lf 4093911069) (lf 10200743943) (lf 4093911069) (lf 4093911069)) (lf 1135011022429847708) (lf 6241869909) (lf 141304224768221)) (node (node (lf 10773096719422698307588) (lf 117660227125306) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 125908377247941) (lf 1585318752055590944) (lf 3178773))) (node (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 14027448519) (lf 15638257833)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 1515673) (lf 1540282755446259734) (lf 7315529777)) (node (node (lf 2214846491) (lf 16643981319) (lf 2214846491) (lf 2214846491)) (lf 17114325151) (lf 105181121517887267174711324) (lf 1720444884026638398)) (node (node (lf 10846892702916925472774) (lf 126458199326806) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 127008023109831) (lf 15369789635) (lf 3244315)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (lf 89464347826474012186542088) (lf 6107553867) (lf 128108474179749)) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 50033618214979) (lf 7315693645)) (node (node (lf 7969822190145161560200) (lf 1089553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584825526706189451290) (lf 14564368537) (lf 206716307046456)) (node (node (lf 2214846489) (lf 15435874321) (lf 2214846489) (lf 2214846489)) (lf 5570601027) (lf 8523604047) (lf 3219847))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (lf 3959808043) (lf 6241787981) (lf 128108608643239)) (node (node (lf 46731190509587) (lf 3506535) (lf 46731190509587) (lf 46731190509587)) (lf 3959840803) (lf 1744981) (lf 138554371571884)) (node (node (lf 102815008776339) (lf 15435874309) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 121510733439131) (lf 17114816699)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 55531042021443) (lf 140202699579551) (lf 3195149))) (node (node (node (lf 9887797121271134814212) (lf 3293509) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094042157) (lf 1695823) (lf 8121032807)) (node (node (lf 10256524826167014998022) (lf 3391859) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12752191654) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 6241624093) (lf 12482723847) (lf 6241624093) (lf 6241624093)) (lf 8523341883) (lf 51133398294605) (lf 141304224653501)) (node (node (lf 11611185315) (lf 136351925076026) (lf 11611185315) (lf 11611185315)) (lf 56630687948871) (lf 193520221159456) (lf 3162391))) (node (node (node (lf 1433735) (lf 3490133) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 14966972619) (lf 16712016041)) (node (node (lf 31338296188949) (lf 3416479) (lf 31338296188949) (lf 31338296188949)) (lf 16711622809) (lf 122610110881943) (lf 13577299093589848621104)) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (lf 4228358177) (lf 139103053766861) (lf 141304358887615)) (node (node (lf 11745435815) (lf 125358956118106) (lf 11745435815) (lf 11745435815)) (lf 13356277897) (lf 1035953273856082082) (lf 3440927)))) (node (node (node (node (lf 873787397950718084) (lf 3326251) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222793) (lf 120410282221763) (lf 1044961022799544484)) (node (node (lf 3422740499) (lf 3490145) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 6107586627) (lf 8389501029)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 138001528627387) (lf 1794139) (lf 141303956054201)) (node (node (lf 270365) (lf 16912449553) (lf 270365) (lf 270365)) (lf 13356277955) (lf 52232909938719) (lf 3293443))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 7315628109) (lf 131407143526567)) (node (node (lf 10268876947) (lf 3441003) (lf 10268876947) (lf 10268876947)) (lf 12685090965) (lf 1531274456545771588) (lf 909391)) (node (node (lf 837756402579759250) (lf 16912449541) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658900734477227884572) (lf 122610245001371) (lf 68726792364093)) (node (node (lf 15235080355) (lf 117659019165736) (lf 15235080355) (lf 15235080355)) (lf 11953940565911115702276) (lf 1144036915530023070) (lf 3326221))) (node (node (node (lf 1417373) (lf 3227975) (lf 1417373) (lf 1417373)) (lf 90673421238059478307651620) (lf 7449747535) (lf 7047258153)) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (lf 12752044182) (lf 990909030104334484) (lf 139654017630414)) (node (node (lf 14832345243) (lf 14362001415) (lf 14832345243) (lf 14832345243)) (lf 69823216705567) (lf 68725718605853) (lf 1153060609606779068)) (node (node (lf 125905692598437) (lf 119860995244116) (lf 125905692598437) (lf 125905692598437)) (lf 14430036163) (lf 6778806339) (lf 3375385))) (node (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 16040845519) (lf 7315480619)) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614182553) (lf 999917878962176198) (lf 811091)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 4094107697) (lf 995415378645057692) (lf 1153061709118554302)) (node (node (lf 127005338427555) (lf 139652607492186) (lf 127005338427555) (lf 127005338427555)) (lf 15638077637) (lf 13134568226422340206628) (lf 3195173))))) (node (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 136354877866086) (lf 26940786663461) (lf 26940786663461)) (lf 972891882010476680) (lf 128108474425541)) (node (node (lf 401425) (lf 3391835) (lf 401425) (lf 401425)) (lf 91277957943850287122169894) (lf 14027448525) (lf 1630363544824922154)) (node (node (lf 101715094462601) (lf 3473791) (lf 101715094462601) (lf 101715094462601)) (lf 33539064487979) (lf 14564384981) (lf 2056403)) (node (node (lf 10671579287) (lf 14228267092) (lf 10671579287) (lf 10671579287)) (lf 1441185969646010400) (lf 6376087639) (lf 141304291885304))) (node (node (node (lf 565253) (lf 3457327) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 119860459299010) (lf 13208364209916567371846)) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (lf 3288703017) (lf 14295916691) (lf 68726792429645)) (node (node (lf 10404224882845128286226) (lf 14228168788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9224227824150619963546) (lf 12765570287955625001034) (lf 136904768684216)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 14161600707) (lf 105785658223678075989245982) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 3506497) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 102266259726498) (lf 14027432133) (lf 1044962122311188646)) (node (node (lf 14295441557) (lf 3408241) (lf 14295441557) (lf 14295441557)) (lf 12349374612) (lf 119311307530389) (lf 8523735119)) (node (node (lf 1946378261) (lf 1187847) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 9224362949183415074970) (lf 1711436585126035516)) (node (node (lf 55528088969251) (lf 138549740404776) (lf 55528088969251) (lf 55528088969251)) (lf 14295867589) (lf 6376005665) (lf 3293455))) (node (node (node (lf 385041) (lf 3244363) (lf 385041) (lf 385041)) (lf 12685025453) (lf 7449731143) (lf 128108608659625)) (node (node (lf 14429708439) (lf 3473785) (lf 14429708439) (lf 14429708439)) (lf 66524279021593) (lf 1540282755446358086) (lf 7449976881)) (node (node (lf 14832345237) (lf 15301927012) (lf 14832345237) (lf 14832345237)) (lf 140200551866543) (lf 8389369885) (lf 210015244632126)) (node (node (lf 56627600613411) (lf 139652204838996) (lf 56627600613411) (lf 56627600613411)) (lf 118211393151171) (lf 811075) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 139654620758136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1044953874766004360) (lf 125909316706469)) (node (node (lf 1450129) (lf 3277151) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 6107603027) (lf 893005)) (node (node (lf 7969714099905612644488) (lf 1089543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051498) (lf 14564384921) (lf 25233924200)) (node (node (lf 14966579351) (lf 14630920282) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 6376054863) (lf 3162371))) (node (node (node (lf 1613957) (lf 3309875) (lf 1613957) (lf 1613957)) (lf 32438747504683) (lf 6241755211) (lf 13208364209366475784230)) (node (node (lf 945840594210685075) (lf 3408231) (lf 945840594210685075) (lf 945840594210685075)) (lf 97318457409680) (lf 14698569923) (lf 138554371768524)) (node (node (lf 102814874558611) (lf 14630821978) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 122610379350227) (lf 16980599003)) (node (node (lf 2886000675) (lf 125354526933016) (lf 2886000675) (lf 2886000675)) (lf 8338874188302428700867) (lf 140202699612367) (lf 3227913))) (node (node (node (lf 368657) (lf 3195205) (lf 368657) (lf 368657)) (lf 4094009387) (lf 15906480325) (lf 7047274597)) (node (node (lf 47830433718291) (lf 3506545) (lf 47830433718291) (lf 47830433718291)) (lf 12819308695) (lf 121510599237829) (lf 7449927727)) (node (node (lf 6241394717) (lf 10201653272) (lf 6241394717) (lf 6241394717)) (lf 1564735) (lf 6241869901) (lf 141304224768189)) (node (node (lf 95119098552483) (lf 119859250413626) (lf 95119098552483) (lf 95119098552483)) (lf 8412670172895966150788) (lf 193520355475488) (lf 3195157))) (node (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 14966989007) (lf 16712016101)) (node (node (lf 31337759301653) (lf 3219847) (lf 31337759301653) (lf 31337759301653)) (lf 2039993) (lf 12617996332616565440534) (lf 7047094321)) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (lf 1144019321196232862) (lf 121510733455565) (lf 1720444884026638398)) (node (node (lf 10847144907794593103878) (lf 136353804124246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8486466157489704943750) (lf 15369789603) (lf 3440925)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (lf 89464347826477860678582280) (lf 6107521091) (lf 130307497435301)) (node (node (lf 1812111379) (lf 3408225) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 6107619411) (lf 7315693613)) (node (node (lf 1269787) (lf 1187973) (lf 1269787) (lf 1269787)) (lf 11584834533905444192282) (lf 136903762026649) (lf 206716307046456)) (node (node (lf 270367) (lf 15436226662) (lf 270367) (lf 270367)) (lf 6644342851) (lf 8523603999) (lf 3227907))) (node (node (node (lf 319495) (lf 3178813) (lf 319495) (lf 319495)) (lf 3959775267) (lf 7315529805) (lf 131407277777095)) (node (node (lf 46731190542357) (lf 3539303) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 51132995625029) (lf 1957999)) (node (node (lf 120407194820755) (lf 15436128358) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 121510733373595) (lf 16846119099)) (node (node (lf 11476967587) (lf 139648178307096) (lf 11476967587) (lf 11476967587)) (lf 55531042086981) (lf 1144036915530088654) (lf 3244301))) (node (node (node (lf 1286289) (lf 3342661) (lf 1286289) (lf 1286289)) (lf 7315267629) (lf 5436465227) (lf 7047274537)) (node (node (lf 10256777031044682629126) (lf 3424627) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12752191638) (lf 990910679573217476) (lf 69826438291503)) (node (node (lf 85837127663781805736280084) (lf 12483354682) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341871) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 125905692565667) (lf 138550948364346) (lf 125905692565667) (lf 125905692565667)) (lf 12027664488512300269574) (lf 1859683) (lf 3211543))) (node (node (node (lf 1695879) (lf 3539285) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 16040714443) (lf 1117020816129425576)) (node (node (lf 10330320810210796666888) (lf 3441021) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416524441) (lf 119311441649815) (lf 1657385143260282928)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 4228325425) (lf 139103053766813) (lf 141304358756543)) (node (node (lf 127005338443943) (lf 126458467762266) (lf 127005338443943) (lf 127005338443943)) (lf 15638143175) (lf 1876069) (lf 3490079)))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (lf 128105521225897) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 3422773267) (lf 3514795) (lf 3422773267) (lf 3422773267)) (lf 3288719405) (lf 6107586579) (lf 7315693645)) (node (node (lf 32437673615379) (lf 11275378728) (lf 32437673615379) (lf 32437673615379)) (lf 103916399583387) (lf 52233044189259) (lf 136904835801273)) (node (node (lf 270361) (lf 16912621692) (lf 270361) (lf 270361)) (lf 13624713411) (lf 69825364451407) (lf 3326211))) (node (node (node (lf 1368199) (lf 3375425) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 14027432139) (lf 127008828350631)) (node (node (lf 117108257235091) (lf 3457387) (lf 117108257235091) (lf 117108257235091)) (lf 12416491669) (lf 1531274456545771540) (lf 909359)) (node (node (lf 981871590655615122) (lf 16912523388) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107373) (lf 9224371956933029675210) (lf 208915598770268)) (node (node (lf 15235113123) (lf 119858042454056) (lf 15235113123) (lf 15235113123)) (lf 13758931139) (lf 1144036915261587614) (lf 3162383))) (node (node (node (lf 1679517) (lf 3260743) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 5302214727) (lf 66527500738601)) (node (node (lf 118208171548823) (lf 3375481) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 990910679573102740) (lf 139654017630382)) (node (node (lf 10805813397) (lf 14362402902) (lf 10805813397) (lf 10805813397)) (lf 11732696719070832476190) (lf 6241820749) (lf 1139548160517701820)) (node (node (lf 15369314469) (lf 125358553464916) (lf 15369314469) (lf 15369314469)) (lf 15503777987) (lf 6778806307) (lf 3408153))) (node (node (node (lf 927837191354318982) (lf 3473751) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 8781650092566125297862) (lf 1630363545496207434)) (node (node (lf 10330428900450345582600) (lf 3359103) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1531963) (lf 999917878962176150) (lf 811059)) (node (node (lf 86441664369572614550798358) (lf 11275477032) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094107681) (lf 1135028616763637916) (lf 1153061709118423230)) (node (node (lf 15503515811) (lf 126459138850916) (lf 15503515811) (lf 15503515811)) (lf 15638143173) (lf 13134550210374361710628) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2476677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x794175822097a3023c045867517992f3e3438681086210625e6c2f904552f2e0f2862897931a2c53b4bc78cda07e41124bc58f6601525dcc5850b162ee25e1c74317832b543894bbf8d1a2ef651a88e2977719b4173897e977314fc4c74abb957617ea5d7c4e709820f445d74a418f2229025dbc6930e7d2e1e5c3886e97672ecc4744bb591f62ece55e84be976319345d7c3b108112eb655c84bc975708c411b85290a4e04740928417082628fa3e0c0e10f811dae1aa876a90c723b44314ba9873e11041e74ba7836a0b441634ba58946150a5d1c1f904512e8622584470c312e7e0fe8646973b11341e74b9b93d6193c4f64b998bd618725cbc9f30a12279a5cac72d0e5e283c5c9c58b13f12e4625485490a7e14140548577027929162bb8a44971f0f8c3214acd8a162b325c6ca530e1d2e2e1a782d697131e8c44b85ce970f1e8c5c2c8e10e1d2e0e0f882d8970324145bfcb090e1d2df6344861896f7161c2e74b79956e238243ac8750e221ea44744b77809204425bacab709852dce45186c10f5a23fc3b74b7183ca0b625b7c87909cd2db639f8b6b955623c25b4c64d0cde19a458f4b5d85ea2d725b3c6890ded2d96337872696c72a3c2734b6191ca21f25afc90110f12d7628c872496b30bec59bc5190e4d2c7e49a8a9d126120ee3e288c310752c5e1998af98d1a1d0210ac21512720b9401180210e2623a43d487e516992b6e22d8b16945f0f94282491d804e008c56d47c980d61e843e447e387161ba42e94215819a28bc10a8b370fc62b941a78af9127a1e1448e4af995f224841998b1e95f30d3c1b2891d92822cc447f87ad10da2b9c57c4811968e1d923f1cac705c2247210ac0cd145e2d640cf8023004203fc3f187a7102208525adc4970b0e14a25acc19f0042008c07f87e10f4a210c3ee87ad11fe2b941a78387166225043c28365127a0ccc4904b578f5a23fc582c6bb0ec928be49480cd160a14345174b5590de23d444b4a2f9226243400f82e1123a2b9453e81f503e228bc28084ff08f2064403f4b05960a0d3c5a9c0cd15c92c16494850d16092d461e88504960b008c010819f01fe1f843d2884316092d3e1778726969b067c07f4b4b82760caa409c7ab10252d2636a8764901f23944074b479556228a5a2c19116870a541b74b418cea1c9a54ec027004a2a7259fc3cb0c312c7e57c8561163e2b9a59eca3310e12cee36085d90c4d2ce62ec862c966f0b7c1708ac312392cd62f0862896671764360864f0c51085653e82ef03ca08543914aff86ca2bfa598c5910ed12c161c582ab16092cbe36c877a965b17ac595c3e50c852ca60fc8abe964f2aac44a4b25852a01fa591c50d16392c863d28898963f21d43a187a911f52c7617787249637079453e4b198b2a174c58bc45d0ec9085601280210c9a19d410a4b1591ea2292589c71301fe2c464748b0f913e1f92558cab114552c36546876696171b2c3174b098f4a238a3f4c8ed0fd12c1e47188e510852c16563891c96070f942804b018a96150a57fc73506492bf636887668fd723bc3f54afb8d3a193c53b4af98a26249257bc59115eb1b2c3b24af38e262ab43b44af189ce119c3b24aef86860c92576c2c10c3d085610a891c95cf009c0118ae695d717844738a510c512ba61e6806295cf12342604ae585de0b5a571c3330e852b863d3881095bf19bc3904add8d5a018a56dc56109852b661f5850495af1c5c3a18ad591c22b4e47a88f295a315443d188f30e852b3e013802315052b362508500959719d455a4ac98e5e150a563c67515652b162c5876895372a6c4084ac38cea1c8a560c86f0f4623843894abf85d60b6255ec7a910e92aee2608ab9915223344394ab791ea21ba55ac50d0e4d2ace17c87269563237c3d688ff15112abe3b38aad91be2aae48088fe95531a744984aa78c4e2a9653d88de9547238c47288c8954316ac2824a9f8aa21d0a54ec5d90bfd2a6e46688e6953323fc3d68a9791be1c4a404c8dd101120ce3d68832952b0f945404a938a261c82548c3d509ce11a43134a8f90fa2a36472890495170f94323485d91ba2172544c6cb0ecd2a1e1e5861e950b125c2cc83d509cd2a0e24784c095031284283850094ff17ac332864694fb0bbc16c4a7b920222b253cc44d00c529de2ec85fc94b7110c52d4a758942142427f4a7384ea08e2538c86311da2132531c47b14c529be36d847b00fd29b62ed868b0d0129ae0f9866b0c8d29a62ed86930cfd299e4788a65920222e2531c29900fd29862f9801c94bf1114131806294b317b452c4a5d847e0caa52dc4450eb129662f7801c94af08ec1934a558bde1c2a529c8a511ea2382528c8cd116528e651c8008949f02c425f4a4d86d216d43c14a4b8276150a524c7a71151291e27484bf10f21eb44364a458aea018a3e0c50f0a011ed63e0879580aa1e543da4a438d7218a2520c78f001128fe00480550f1e23b43d94a3d8cb617f251dc3e509f90f6e1ed841f075d28e6035879311de1f0251bc7c100d528d639f8a338f4a23da518c3d10c5928be25584ad003928b60f98646945719543884a2983f2191a513c65b0e2128963268a2387961872510c1d1058d287e06384da943b19543874a1b8caa278250cc3cb09ad285e50a8a010c9e281a50ac65b0caa27fa509c02b014a056409e806d00c5) (q (ReplayFast.packedGroup 6 0x30ec289898701e2176c2fb805b00b21a2c2fe88a90f4e21cc619854b0ac2267c3968c3d8d661d6261dc64d0cba193c4bf89971873023c04582f317452ebe2898987134616445d78b04986f12c409e4baf891a024404588ff120a1eb43d2886d10fa2eba408c5db0d161aec40885fc97e72fcc4d147df8fbe25ec28c899b01e21f7c4bd810b011e022c616864d0cbe19444bf8ba3132d30b62ed870f11c21e8c4528c278d1617f23efc0b101e21a2c3ef899f184e30b44cd4c3585f21c8a616cc2d0a1a262c39f88f70f4a21c45e98c33891a12fa618c5db01e2267c617c5fd114e1e9447b873f185b15845e94c2b811e022c16f8ba2984f176c32d88b9971a17f23efc68b0fbe03c42ed85f71172309c4cd82e51853196c38b8a530bf9309602d80591849309e396805b00b21e14612c6b30eb5308e3828c2183fe192a60fc1ff0c8d3076289899a9173268c34580b101e23074398872f1306263c2ed8947122602042c586bb1172261c3b288ff0f5a228c2898a3d133522e6247854d097e21b43d6888511722eac5364c1d8fbe17dc02d805900ae3074359875f09a215f260ec9a30fbe03ac2fb807100de016c02c8057122e1acc35d875f033e152c26880cb002e006405380a50482108c1948549130616142e78b270ed5306e17287129833108c29f4c178846152260ac35515891f7e34587de98270d54608c19f070d2fd639687588fbf1f7c4cd80f10bb60b0415e8bf50bfa22943d188e105ca1c525fac08f0116193432f822b12fd1f7e5fa868b0fbd303e2fa870a9817242c1c387ab8f5621223efc32d0fbe03ac07885db011e022c607871d0e32302c47f87ad114617f432e897f058208aa607cc0f0e3e01bc4a58057122e144c33a86690196005c051820305b1303e15e8722981b1b2c3134c0b8f0a268c5f4c6bb0e8d1f7e058899f0d2608345e947478b221d92106c48d0ac20e0c25f40f181e21e8c3ef8841115e1f944cd8c0b04190e0e59e8746841b176c0e18be9041a14644bd420d92fe303405881c305c22fec06682c3065a0b5c1a7819f05c203fc1068382981b070c1634c0b8fca0bbc4cd4c078e6a1df2602ca3317d52fe6179897e97e71aec3b2859117e92fbe10386f297d3023c045822104560794326866b1486265a519ca33114d2f1e17782c28fcb03c43d188e10fc92d36328870e911b193438748298d9618a23f2c1c3011e022c3ea897f0e1e193411582df0e251f5632f870e81e32f1c4bf8be913362fe407882ed12f60cb432f82df0e2a238c3d288430f37067c24a456d83fe070224ac2ab071903c65f780f10a2a25ea078c1c305922fa44cd8bc712fe197c5fc82df0e2a23a43d487e501622d345e3897f17f21f545f4899b17de197c16f871511d21ea43f280b1180a033c06184c709a2238c3d288991086071c0e588f311aa229444385db0bee251c4898081041a03c45f9838b105212544cf8c070e061ecc296c4991481125625a89471226020439d8c0b0b9e174c0aa843500aa1ecc3dc87910f361e3c41c888d00120cf42b68495060a105c2964c0b80b601642c38591131e268c3998c098d661d7a414c34f128e244c040807100da016c02b830113060ae4414882d0f221e6c3d988370f3200241c78423180e267c19e873102aa0c942e7813f0b0a14fa603c5db0d260cec2fd873f08720152602c2df17f7067c07c4bf983860b0c5f78be913362f1c4bf865f03862fec4bd81c317f12fee06382c697df2fa44cd87d5178e25fc32f81c703962354452886f130e1a544c3848d09c2070c28d8bef097e02c45fbc2ed058d2fbe2ed848d128e244c04085610ac6267c02a87b30f221e3c1768bef05860ed41a1800913060adc38147d59316143c4798c05130e1f544cf8bf18d262f5e2b0873e8fab22945e3897f0396071c5f4898b17f630144c3897b1336197c437807100b6015c48b87d501620af406580190126029c05284230d2a251c489808117fa238c3d2889917e20ed4004878f0f221ecc02a8563033612fc247898f0e5e2f5c2a44bf18bb617ec5f886890a9615343af872f131d1f564528be913362f1c4bf865f0386072c4c58bfb180a261c34a897b05be251c489808117fa238c47487a50f52210c3f282c9065a2fdc1a180b3016e260c0cf8055070e0e343d98353041a1e4407e87d501ad3016283898a9807152c600c3b109b92ffe344875e97fb0b7c38b4bfb97f6143c4bd4bfb978e25fc5f4899b0cbe070c1618bf997da2fde1968bf28d2b176c34a83b70bf52fce173819f0e2e238c47487a50f52210c3f2838d041a03fa5f8c5db0bf6130c25e869517e52fa643781c317d20bbc5f88bf58a1a262a5f9c49117c92fc65e98bef891a13045f6c0b1058d2fae349874097d32f1c4bf81c7039621bc0e189471226020402b89170a1a262c2898519130e25ec1db83b5091a2f9425f856300aa1ecc3c8878f0012024c0658be785de0b1a5f2c9471226020405980b7147d2f8e19682c297c31e143ac4bdf87a210225e8c5db0d16196c2fd4bc797a2265c0e1808f01162f1a5eec34f05b91e4e477879297b70244045866d07ca10225ecc19d0f6b1ed40354bd78b0a173a40ec3d109d51e8640e84190f4221aa5eac25904a60e325e8c5db0d722f425e9c513130d2f4632781c3011e022c5e8899b0e1e237c3d688ad0c52) (ReplayFast.packedGroup 6 0x2c9c2e74b21833e173c590871698570b9c615897e913b227c44e4cc18b0e318a2c0c3650b011e8e3d188f3193d296652c89928f4b299c34045818b021cd4262806f00da016402b878306460c943d2813f002e09023d2c53502761e943854cb995aa1d22620c3df075d30ee34e85fa942b006409d8c168f4b01c40378a610dc1160602b805b0eae160c2bf84a30e6a13143c1870b0f1a01c403782ef05aa18f437044c58a9601b44a585850b021e9450a8c3b13360bbc66384c50eee2b9466480e9112e030c3d182c511e63302262cc3b13360bbc50a858119721e94038806f00da016402b8b1d09a213142dc82c5058e1ccc299834d0e160d940dc8c40999709041914cc7811a022c6634cc9811a022c2e7819f12f6331e28982fb195133160e185fc99871a343794cc1865a32e44cf854b0e853226644810e997f03342744c3b997e23cc3d188e10f4a16042c2854b18c61c4c4bd85151875316e02d80570afd30ee1728c5b12f603640638c3a997f32e44cf8cbd8a96327a65dc7a311e61cfa65cc7a50b0201c403685710b7132de038806d0b7d32d65138cb38d3a2ef2658ca7b11e132be47f8cad920223125abc73f16ae23c2655c0910116193432f840f0796264a654c0c70229329e5b58742994b1cfc651cb6b0ec93146048808b18a11e963d28a15942a267c4d185850a96328658287ad91fe1eb44788c9f8d1a1cfa64ec7890e49326e2e7874319332b4c44b4c91811a022c0708c6985ea044a50ac58100e201b42b885bc8f4b015c02d85ab0afe16042c2854b1922266c28387a5011a022c6318c688f4b16042a5858500ae016c2d5857f1922266c283872d0942024404582df0f4a193438888df0f5a22b450a8c991502101c07283cb0e16298433b4c998c9a0f441f28997192f1ae464ac5e10c4d28561788c6312f51e962a5858100ae016c2d5857f1922266c2c280910116141c207840d07620f2c1e883e51326265c50a8a270bb2237c47088e30f5a1e8c3d288ad114a226431385fb0dca172a649c6b90c4d32462848c58991f203c44c4c8d81860b22645c08d01160b7c172897b01c2142c0894acd81c22b32644c4d5080d321e1ba85ce990b0f442064c83833e25ea63ec1bf04812046632870a8b03016c02b8581102216ac2be4b2d864a260a408c58113461614038806f1022266c63e86e3160a23fc3d688df143a1c3c4cb864d165931f64d185810b0a20444cd89930cb631f43874811934616142868c79132e1b042f0876511fe24143d687a5118a22c4641864d0cde19d4314899312fe1a2c5f7881099070244045840d0e4e0f4417986270cae25fa640c6890bf531fe1f2899698fb2d5c46f4c7b932e31e6048808b18ef0f94334850d081931d617d8c5312f531ce33a897e98e32414637c8e5116131b6334872098d72b0425f4c6992f6319e0708112989b015c48b80e101ca032a623c05b00ae160a2c0c07100da16fc02d80570b02160a3c7cb8913251606626858100da01c42dc8533188e16142a5878e91a71eb4469870298cb005c00c85f48f5321ec47a88d48f1f1c2c4c5878f13361e143d485eb13262e245d7c2ef0e452e263268bae8f53261c4c5848d00e2252c3d485ed07de024404585190cde25ec204819f076212f45c4886e8f53261c4c5851918ca25ec38f8675033e25fc17082ab0b9e225c44e87a30f5221bc4238c33071a0cb46224c658122022c3c88c4f87520e8c20447918122022c038894b00b6245c1f783cf08111e3e4c3898b011e022c3c787130e1e0b7c171864d12fe08ac11481df03f2313a3c7c48d0122022c4a5891711be238447187ad0f461e9443c886f114a226427484e7186612f42e585cf019a02541e880b107620e44219819d015e10243268a61132e1e3c00e85ed13261f945e4478f928e244c04081a70bde00244c9878f0fca1e4453b87b38f661a5c02a4a619296245c2f88a608b830ec4203458180e201b402d80570a62160439685c098b7023404582df05ca044c4bd4c4f932e19444c94c47930e262c62d899b189e16142a5808d0116318c4bd8113021e0b7c0588c4698c70b940cf87130b9e2c8659088e298c30cb43a14c5f8cd2265a62ec2ab042d316e038806d00b6015c2df858318b31e1458e4c5790de1e8c62ac89718a7067c2e74c4f930e16142a5807100da016c02b85bf0b06314c4cd8785189d314e4c580cd148e02c46294c4f989e314c58e899a98a703344c5848d09d221e43d6886d11be12f41d88c3b003203644bd8091011601c44a5840f080e19341f78bbb0e293146326840e98770234045806d129630ec0744c4f819a262c0588a47891a291a626c05b00ae14bc2be4c4b96be237a624c3d1080d311e5608c32988b02c41624c4380da015c056813e988309041954c3f80da252c05580e898770bb408a4c31821e0b3c08a4c2f85561bca5fac9a301e22fd25d7c0f1175e268c5fac59110212ebe07885db175e267c3498c2e97e72f5c4c34bd3891a12f25d7c72d0e3201642fb805b0d661d645e9871f0e321f7c2fb807100de016c02c8057122e12d42be86690cea1b843bd82c70a5e078c454c1b90e151e9e07885db0bee016c02c8513130e30ec5d787190d661a2c2fe88a311521eb43d388ff10e62fcc619854b0ac22fd44cf4baf98762ebc61f8785133e1a4c6184c3f975e))) (q (ReplayFast.packedGroup 6 0xb72438c651091a16445a68ce111be0ec44808d2116dd16062c084f70e9a28d42b889870a9631644d1859110e22c1243ec6a10bf916062a584c509ee160451a874d0ae2348c4c34871891a0234045890511fe2394480887110fa225425f84e90b9e31d405880ed019a04344bd4d23891a265c03780710dc21ae468989a30b221d9448288ff11ca2404438887d112a13a42e7851912f6345e0768c329a271e146784a358b02265c35c8a34988f0aac37d4a358a9613dc2c08997133e311c68b84e11a4633d44c985d90d3a344c69083b1114f17ec51a88a69a2716044cb85d909ee311c68b84e11a46189c45788f511e6344a691c64d19e53486048808b1891347e32785fa9a27152c4cf8c471a2e1cfc34e8d1299eb144c67a4c858e7e2cf425e4b8991ca21c22c0c6690b011e3e55c85fa8b031e3c2c087208f371cdc38545818f1e2e244cf868d09ee152c39382df190a16044c183330e8a23cc47a884118720bd44bf879b12f532164cf868d134616445ab4b8989ee1d34048808b0ae2261c390848d0f0a268c35d859119091e3e27b878f0bd6264c5c48d170f4e2ebc3ab871d18892e263c785eb13262e2427b4d1d946617f268bc05700b6345a68cc8e5114d1e3e02d878f00ae345e289858298fb220444f89090ec91e3e27b874d0ae2261c3c7848d00de01c463e878513461b8c2c886bb0c861d941e88b6298fb13dc5d7878f8cc61e3a27bc98b09ee266c28684f713362c744c584c50e9a12a427f80e51a2e1cbc27e870b0ae231343ab8c7d059e0b123f0c8e50fc131f6036805700e2016c63e8d19064604f260ecc1d120d346668c870a9a370aac1c54d17931613dc4cd84c500ae016c2c1850914ea039468b89a30e9a1ccc4c584a9098a13dc4cd84fd00da015c038805b163a1604385813d1a330ea460b4d178ec6142468ac2ef1939344e67a899299631a7459d8cb10e7d33f62838cfc98fb01bc02c8c7c9a1f030c16244f789ee262a60eca510c4d13de60e850709ed296632d87e489ef152c262874d095230746238d0f132e287447088f5114a239c46688b311c62394421889909ee1cbc38544f7932e195448b894b09ee141407287e514b113de2eb899707a213dc316862703ca143c16c82dd12f60b7c1a7819f0baa3446374838a9a1f1d34623872f095213141f2850501ca29843854d0d8bd61c2a60ecc7f183a267c2a58d0b977e1c3a669c5d714c230344cb4c95869e1d9a60ec4c50e9a12a463f870f11ce233445984fd0e5e12a460e4c89803202a460b4c1d87a20f944cb870b0bae324a3a6c05700b615f464a8993183a263c048808d0116152c3a6899b0cb6342c4c584970b0e1c3c66988df12f6240443c84e709d20f440668c889a17131460e8d0b19fa265a685c4c5183a32544c9874d1336128427e83d11916196c2ec8a2b11ce23344598c92990b1d9448288e510fa32142734d0589ce189c528887e99e70244045894b00e2103420783c107dd33a61d8840e99072ab43b24c7b97021d9262dc58b0e22212647188e5120a2bd23a6cc5b183a13143a68849134601bc0388cf10e4219a43704c5f99de2112424c74d18b632544c98c1d131e13142a5858b10921c1c39887211306193462f86bb0d16176c4a3808112262c14482890311ca23d4458888711762cec34083d1175613f424b898a9093316c3a68c95183a152c4244c258d96265a546c7030eca2a3446b4849931e162c612832d0e4a0b7c17a82f312f625fc0cf82ab071a212442588a10b9d2cb64bf867508191d3662d8c95132630744c784c50eae1d343c289a30b162cb44c584a119d213f41e88c7b0c9e2cec6388768965b341462d898f0f0a268c2c5874d0eae30742a584971a16241448188ff11ca23d4480887d110e20fc2948117165a33cc048808d0116101c20684d50cea25fc155838b0e3604546414d0b931e34262c58b049a0b316c4c787851346162c64a8c1d1a0a0b7c048808d0116101c20684d50cea04544bf82e112f534164c983d11a0a265c32786c11676341e63887649a0b0b7c681c6690e4d3406663897a992b015c02d8c950afd33fe56a871099fb128451d4cfb869e0b5267cc90111fe33de35d876699eb19bc6754ced8c121c2a596c34f06aa2cb263fc0910116193432a8c7f0819325664a874d19da266c60e898f098a02440458057122e252c02d857d079633ac203864d0ce60f444bf82e319ea262c24b858709ce312c38b4cf5879612841ee84ff09b6028c52a801c99d30d3c036805706aa260c192813f188602a427f4c9599d230744c784c500ae016c2be8ceb0c9a32543328996992b33c44d186c1192933ce1e884e6992b0244045858b0eca241447288b10796101c1e88c9499db19bc6764cf18e5a1dea677c8cd119533b660e805700b615f4675c3cb0122022c2074ce9983a0244045806f00ae01c402d86e10afa0f2c332840e99cf0b7c672c11512f5338e03780710bd61b82670c70f16f212f266fc6650c31337625084fc99b717ac0ef86670c3933661aa87668967005c00d84b28fcb1a2c3f28cd78bb617f23e1c7c300d533565de870e999f0aac4bf4c1d931e015c02d857d0a2a30744bd84cf0a96141c4c584970b0e333c472889918a5334e47188e5113233462c38c52999f0244045887d11c6139c1e8888d08113336339897e9993) (q (ReplayFast.packedGroup 6 0x1c42480c64f138523d606188ef858e0b1413581e291db144c68148e58a262d9246ec19f05c20e3246dc1cb14ed23662e888cb0df5235e39b8a1491ab193c59d401d92560072466c92711a9230e49f88cc913f24ec46148919286227a445c91b1121221e49b888a910b24cc4434881923e2212434c92311012196497886890bf1cc4577483d922e219201dc91510bd00a6014803a8063243c018407f803e20f2025c029009501160418044808f020c023404580660112023c033008d005600a807e8027004c03f4011802201fa00ec95f003923564ad801c919b25cc00e48c392de007244fc977003922464a7801c911725ac00e488792ce0072442c953003922064ab801c90d3258c00e48659296007242fc949003901d603a801c80e701cc00e40418082007201fc03f003900ee01d801c806300c400e483d921a007203bc077003900f601e801c80ab20f402a4009907a0022401c83d10051f6e41e87da901b20f440647b1907a1ec2035c89100d51e76448879c90a7224443447b991861ee23cfc8c30f3d1e6646187989097230c42f48359186214a3fbc8dd0fed1e5e46e87968fff23743ff47d191ba1f423d7c8dd0f5d20be4778864902f23bc40b47fd91de1ff23e7c8ef0f9d20564768814900b23b4402481f91ca207a050c8e5014120b647a88d48fdf23d43f7482b91ea221a413c8f510691f1e48087c6904b2404442425d909609720bfc84b02fd1f9e42587e68f97227c3e54157913e055a411c89f1115208644f8880850f233414347f1919a1fc2381c8db0e05207e46b87028ff3236438142b9905a0ae23fbc82b05711fd641782b8850f209c14347f3904a0a1a12ec82304b91fc6410825c8fdf207c12e417f8ff205fa3e5c7f702fd1f1e3f9817e8f8b1fd40bf41578fe2055a3dec7ef02ad02863e580a080d71f1c03547b98f8a01aa02ac7bd00a91ede3db80548f3f1ee402a40098f3e00223cec79d00111e663cc80088f2f1e5c0044cb18c9e32c25c8c72f1721363e396870a991312c46444a1589622852694c5d91a512c2e2f08b0a8e530bf43944d6585fa35925cfc5f3173d29be0208a6e8177008c05d41cd804a073206bc03501ad035601a80d483db00dc0f641ef806e07ba1ebc03907ad0f6601c83d88777009c1dd43b9804e0ee2535c5f314d501160108044808f008402343bd804e0ef205cc023017136363378ab4992314446484c398cd630e25cec02f17390fbe02083ee949b1cd4526448981221222065c02b01950ac604782b08567023c15941a3811a068a025c03b0095069604681a494e7092c5394a638082298a074c03d01d10abe04782ae834302340d04203807e080a1e7c02f079d078e01681e298b3110462c4d239a4a348a5d4c02f1751362e65787669b1311ec37148bf919a22fa6c3c68d1af9361602481149b072a643a34d819732186c1e486b4917723d445d4d7f879218826bec71311e723cc4704d7b83160c923dfc7bf00d535e613182409aef165c3b447bb80aa22443dd4d758b36125c2734d738aa22772465c8cb119a226a41dc83b00d51e4e3c9800890ab224442a4d718aa2327a575caeb0e2135be4f086cb13cd214646e8850909f23bc42747298cea14643944d6d851e09026b5c25f048135a60dd832299971c142f78cca9acf1d1c65786f29acb012428c81129ac7154439f48f391ea23cc3a04d6184be0c8a6afc58b15e935762c58c7a9ab70f7427e4d578bfa1bcc31481c31aad35662d587829aaf0a740f282209aab12a43854b11962203f26a9c481080d35463388722995b1a746a648ad995a22b26a7c49713b9353637987411a972b4c4634d4987921862358c6890df51abe35780610d61351e056881090b323b442c4d4583f20b52458c8e5116218a26a1c65d185d35060ff82dc9a7f017c02e86b29a7b128c2b8875d174a34ee29f826f02b6296c0314d3987c6191a69bc8f71132159c3a1814d0b9d34d62d28768983f17cc60f4c1d8dfe30743b34b0d961a22c2699c293048134c62bd857900c534be2c785d308b2139a696c2f501c234bc08983fb1a5a1c92697c15f0342060c16b4d2d8a060b5c16c8777168934ae0c8836e9a5319443888aa50c59349e16382c302ca032a692c7330e6e2762691c9fd0e6a273a46ac8d50e052c9601f8b249a370db43bf4c7592de01fa1d5c5430a8a0eac21147bf91da1efa62cc39f084528d628989f88f531c0c3d484e691c700ac01784dc914b1e343bd48798fca267c2c0899b1326152c437887199661c3a437c65b13351f962c0899b132621c432d84c50b02266c3a6899709ee15c44c3848d09c21cbc048808b0a961c3c67087e511c2238c46f83b112f6146c47a88e51202101c207886f108621e41e886370cda12fc27584e712fe03b4077859113461e0c1a78d1a8fcb13dc3a68571130e12342c0899b01220234045854b0e1e338447088df076223d448088a510de21e425f80b10fca101c08783d114691f962c087e513352dbe03580d50f8a230c3ec48718a9613dc2c0874d0ae213144cd8871132622ce3288b4d11c223d445287e490e3264c4c3872f10e222cc4d14a35819a13aa459c5d90ca2188c24684e10122022c0368057129601c45a68ce111ce237c1d888cd120234844598879080e18b427583ef03ca033400c84af074a152409e88ff86ca) (ReplayFast.packedGroup 6 0x31bc46485c30de122b63608bef0ece22b41a787650c9e176434e8f131192231c68c8c6f16122b4c53b85fb153a2ccc39f874103ca10e40aa82591e1e1c3c4cc8f1585de0b52787c0391e1d3c4e3608bef0eca119401c8767115a05f432785d90d3a3b9437887c910c23c4c2fd8a4911f2170c39f4f1388ca0e442c883d697df1b0432785d90d3a241448189071a3231bc5698cef14ee17ec54e8b3317de1cfc3a08ee504b206a421c81551e231eec40081cc9e1f1e5478548ad8d82193c34e828104f22ccc45686f29e1b16cc36c87829e171194784c17d146d2ba626c84db02d22ba2521c5e114853c1e32f87109e0b0f1c75b4f038026005401e4f018b3e2d2277fc59f0ec93bf624785289df7196c4e04ef9891a13a477bcc4b0e253bd63468d4c9d5b3ab44704ef391e220942934ef1957a1c0a777cbd11ddb2d1c5824eeb876202c42604ee994921fe2773ccef0de13b9604480870df12b763558adc9dc734642fe4ee1807200d42754edf8bb63b7634585fa9db7155425e4ed98c4e1bf42734ed785c239aa76ac20907093b4e7328ecf178a3b462b286a30e7d3b3e2b383370e85345e5b08b891a2e38525f7cb330d3a2fbc53b4ecd8eca24144848ecb97122d8444e8c331cc23852764c2e1033e0e2a763c5e503ce18a2153c2a71d8b1a443794dd58cca3752761c7af0f6d3b061a8835314713afe242843b0de13af624784bc9d77179c3cb4153833a054c2e74eb987622f4275bc4a10a0e135a75ac4a30ae21362759c4a30ae22862758c51916c93abe4818ead95a62be2755c66f0c353aa625084a31b553a9e24c84e69d4b0a9c35286f29d4702246d14ea18a221c9a74fc0cd1c293a7624684e69d3719a45954d038a32340a634c0e10a2231a274cc35519ed28ee2868a3a9d2f209444a4e9588da1222749c9730a8d3a462898a189cff39fc29f4e8f8e761e1a746c48f15193a2e2468a8c9d1312c43854e838aa63a0a743c5db14013a161968bfe9d0704742944e6f8bd639ba740c6cb141139fe0c585469cfb31642a34e7b8ba610d42e74e7983f60b5273bc159014a04f4739c39f088239ca73acdf1131139ce03d84229ce337c44d64e6f8cca2caa736c6a911b539ae1aa8c109cd30b9c3894e67861e0c4c15b81289ccb0cd434d87409cc712a47144c1186663042730c0ed0b9d36c66d888f09ae715846b94e5f87962e6272ec4a109b5396e0b1811482eb1b044f0409b82ea026c0944e5982fa163c51b4e578bb2194c2ff4e5580262202729c013113d394641383109c9f1c4c4b64e4d91f6392e44e85ce9c93025424d84e89c8f1b443df4e458046008410a80fa9c870f2c26d4e418936026c2744e3f82e2173a578c5a315e138f623384e696c7168c5b18b489c77179c4694adb8b2a2b6a1d9c7bf076628da71cc72f0eba1d6c3568a449c6f17ac30d43b3978a0ecc3c94e35905e28da719c5df0bba1e4a66bc68919ad38c62c88e148923124424987929c5f143427f4e2d895214446f74adf8a322b7a715c48d13e538a60708b038a1e2c0a713c6cb140d38960ff83ed1c1d086604180870431388e08b85429c4309ec1418210872f0e5c4164e1f8f7e28dc5e28dff076e130a1d9c491076612f270ec0e11c37143c27f4adb95b6172a648c97b1922262a70cc50d081d385e24885e7103d385624684e89c27065c1c34e11891a207a707c015002200fa706c68108621a1a705c3cb09b9382634f84850de1381e62c84dc9c0b1b0466c4d3b8e5e1d743ac8d3b0a8534f623a8c5891c71cbc2b8875d0eb209bc25188e31a7a380c0b2806314b6151c05289729c07128c2b8851309b138063328b989bff158c2af879486b70d6c6fec6d30ecd37ee28687249bf312442498a409bef33f44fb4df5932a25a43da4df38d72350a6f8c4a10a1637be07084fe9bdb179c24e882c9bd707a40f38a389bd306546f3c7bf1099320e64187109bcb1adc5954de385560e126f0c0e105ad085e10c8217035207ba6efc8591099377615588dc9bb71eac4854a938cde2a4a6ecc7d10fd92a362f086cb1519375e2f586630c8537562f58b3e9ba70d741ad87b49b83072c19782a5046237026e8c0cd05ad373e0928a3e9b9b1f443db4dcb8a2631b26e4c089010a174a4c7c9eb0b0e27d2432c98f002a004400988649b8f17844ff4dc58776002442b4dc3904a29945d586809b831a5c3f84dbf8072117c1ec800910c136f62af83b7097936ee2f0882c9b731e5c4334db793ba161c4ed4db5946e1f3c05c4db3892e13a26d8caab1b5f0d543b44dab9b5636b62c5859113d136ae4f9858713f936a62a889f89b4f16cc2da80149b4b11bc23c840c9b47121424187b49b4327b435c86809b3f2b545f54d9d879a187a6cdc293052e07026ccc1fd0c95365e5f58a009b2b197c5904d93808200f42804d91988e269259dc47907dd20a62f0882892df25bc577c6931409285650589778d7219fa4b9c18b027925be4ad8a0492d71f7c4c949678bb630ea4b1ca0512bf0ccc5f5495b8bb617ea4abc0790b7d16ee016802b058d16de2dd807b0b6d254e03b80730b7d253e0c780e8929717c432149498cba198450049438e1606e4161493f925e15fc26b492f89b6059c26b492b894e1c2a493c0e505ad23d600b88f4924719141fb864a923f017c09e4917808200fc325490d8cc2)))) (q (q (ReplayFast.packedGroup 6 0x1d24808c1c317c54036805900d14a2241c582500f87460f3a806c0910116103c203863307a223544cb500b8e1201c402d85850b22262c27e8bb90752108a804c8b70d16264a5dcc7090e0a2ee2803c53f10c940164c18bf98276151a45bc8b7133e19bc39385eb132e1ae4048808b0ac2327c47b840d18de0f445fc90038bae195c31348b7963a19bc39385eb132e17b42c087050bae024404580710f0a268c179897f0cae0aac207840d0c160f441f7875f181a138419688b70f5623746485001811e022c0fc82f104513ffe046808b05da044a15cc79905713396672864d1ffb1c3c46f8ffb95562fa2672cffb19ca16444c98997128e024404580811226016c206840f07a20e741d883cf1ffa1c4c47088df162a2aac5af84e709da1bf424d8499019a1d943b4834f050a05e416e81f912fe197c2ff81c70f261b1c51b4ffd811a022c16f8c2b195225ea672cffb132e0244046808b0cca33ac206840f130e0f441d8848d1ffa21ec4108ab711d2130438980b105be30ac6724ffd891a16442734ffb8b222124270870f1e57188c048808b00e219347954ff9818e1362795c40d1e56103a7fbc3b11a413fd6035880b03d93fce1a183229fe31a2c33f4fef85b22f9c16b4fed8032032a7f3c2c7058605947f34feb85860d0619f834100c53fa62f782c70586186c30e8165089e3f9e13780629bfb09e46fe4fe58e7e1d0c351833717893b6653d8b5f1db13f8e17c82fb00953f8602584089fbf0aac4868aa30de53f6e2508fda9fbb17bc30f4fdb8a12135a7ecc45102d2018a7ebc3450eb53f563ae87610e0e13747e9c61705913f465e087431f9f17147b64fcd8ece2bf47aa827b146d3f2e01380250c053f26322864307be07fc0204fc7944e294c5e84fc58186032409f4f3b89463cec5d24fc38156253a7e0c97b00260054008888a9f7f12142af89329f7b06742b185ce9f770b5416c818d01d13cc62078f3108153ee616380a71a4d3ede15487b49f6b13743ef84d69d4f0e447534fb380de01b4038848b0946139c2c3886494f3238458a8a588017002c53c4f2d80163cb2781c00b1e052b760058adc95d3002c5744d3b801634ea71cc00b1c7138960058e249c1f002c7074075801601d24a9c00b12a501ce0058072807b002c01e4077801601da01fc00b007d364e0058d928083002c02049178016245a698c00b1a61349e0058d26948b002c5224a5f8016297a031c00b00c50c9e0b4815d064d3b9e77388e69f632e345e84faf91ce1c3a7d6c59b0ec93eae2ed8fa9922a1c3a157c267055d3e9e172819f1ed93e960ad813c9f47178440f4fa1879a13727c3c69d14ed3c260ae813e9c43116c7844b79858a0b2417c81e2926716442e5401f94ee236c00f491b83d2388431445bb81a213a40b980f88057072c00fc1c7147d003e5bc84c0801b039c16b400b8b76002c176891a8017067c2dd802b1f0e003c006800b05de227c00f893305d6220432f871711d61eac24a4f9f8d520ce43a04f9d830e03a27cdc59b16093cce24b858709cd20ee06682dc86bf20ec1af402d81a200b20bfc12306a605fa016c59d1c2900ae015802d1e653e6607382dc9f2f125c7cb4b71819a2dc27cbc59b09d13e5633484089f270a8c7514b8b819a2e2a7c8c365180d3e3e1ac87b49f1b166c3b44f8b892e161c2744f898ac22f4a7c1c48d09d53d560b881730ed1380623b842292770b4c282493785160aba00fc01f126e24ea5f3c295040524de015802d17cd00be5698840803f007c49b802d005e380200fc00f001a002c7c188811f0e3d54017802b005a0aac38888e711d633bc52887ab1f121a2430f85d70d721a4437c862903d23ccc00f838c9f13003c006800b1f0622047aa8f870e22239c67782ab1f093e1e16f85ba9f0b1ae43794f83805600b47c0c2eb058d3dfe33986209efb0a0413b83849ef71bb41c64f7986860b227bbc5570e8537366e680b89eeb123c2ab84be9ee70d9c1914f7184a60e1272ec50b1cb93dbe23286269edb1c4c58383869ed70a4c1954f698d3a1d227b3c6bb14d93d56017802d0c9a19647aa4f6588721cfa7b1c7131897312c2754f618946137241cc79f10713d7e2b4873e88c7118c7aec39308313d6e383877a9c7f164c71f4f598ac23d5e32d88709eab2e6449b4f538ac2327a7a0c0791e813d4652888e71455245646988de921f19cc30e401f922a243c00f819d032e368a7a7c5850f050d761ae8d76886b0e2c0a68384829f10cc21a8bd282973d341c3814f029630ca7a6c15502a230ca742ce8507093d2e36385950ec93d265bf88f6977b2ef43894f47833617527a2cdf90ff607322eec5dd0bbe29027a1c2ab0421060608a81110302068274ac40b1d2a103a7a0c07b0dc13cfe1db83b5147d3cf646988f09e7711d42a34f398d520ce43a44f3785f63cd606382c49e670cb41644f31874e11b41f74f2f87a60f5451c4f2d86920d2c0314a798eb61d641a4834b14f13cae1ce83ee9e530c94130832a9e4f1bc4792caa30e213c8e13e81af04713c861928329052235e278fc1df0c353c7615586610df13c6e32e85db0d7617ec78ccd431e2f2c544634f13867606641c64caf8ed632bc6a14ee98e6a0d941914cfb885a0ee2658cee90bf52fbe1b680e8953b079467d48ad8d3a176432786c117de1d9445686271962) (q (ReplayFast.packedGroup 6 0xb940cf8a51070e189c19683d10ebe182c2044bb980b601c42f6842317722c12628c5eb0bda01c427083ef187613143c8899b0122022c38788e1156e10241d883cb17a6261a61dc791133617ac4cb864d10921c3c4738a5111c22adc46485ef0bda20f404985f7017e267c2eb894712261ae43138bdb09ee1d341e98571130e2f4c3398ebf077625fc4268ec714812f6e6668705017e267c302875f065a175c32685eb132e1e444cd88490e1e239c52886b90c52079431388430bde17b441e8093128e02044898ec703d20aac171838d070a05c41a78f2f05ba03944c54bb187a2324a424cb090f22266c38784c58bd6265c3c88655133502fe3c8899b0122022c03880bf0a9613dc2708c3b17b6261c42485ed07de131447b8b8916122f4c5d8870e898b21242f785ed107a02fc262874d00b601c446b89830a962b8a424c0bf1876265c3c8899b0a9621244c94c3b8bd621e25edc0bf09ee1384038899717b6264c2f683ef0f22266c2a5809101160f2c204864d1a152f6e3c8899b017e152c424ccb3169903d609d8328817f02fc3c8899b01ea261c42489930cb61e444cd8b8d0e1202fc07a898709ae21244c983b10bae30ea424c709143103d642480b1017e03d43c8899b0e121c14037806d00e2016c5ed85eb0bda17bc4cb883d0846028c29f84ff10ca3cac5c38f7497b71e444cd80bf0ac2016c25a900f132631444384849817e1e444cd87090bae016c26c89870ac221244bd8bdb05be0b9c4bf82c5058e0cb40e181df1326403c628874311ee346463fc6930bf92f6e05f870909b2261c2b08bda909303d404680bf0e1213644c385610f22266c0458115021e0b7c06680d90e2623845698849131613f41d4883d0bde2edc4c948498f22266c38988e1156e12347b18ff717a502fe07a87090e0a01bc036807100b621242f685ef084620f429f8865200a262c63f897b1b9a261c05f8e0a9b9b25ec24b85ed0bde20f40498791133602044898557017a400c3898c6b11c22adc5698bd31eee1cfc21d8f4d0d363732801c08d01160b7c06c810c98ff21243c8899b011e022c801806d00de01c4382870901ea016c42485ed084614fc43285ef107a31fc4c383cb01861372802c06d00de01c4382870901ea016c42485ed084614fc432850f12f6401463f8507130d40163c8899b011e022c801c2df05ce25fc669c1df0ce608aa63fc55717b71e444cd8bbf977e1c4a53cc0a50a85212642489930f22266c2eb80f112d71a4c45c484993261e4443740f58f22266c2eb806d00e2016c07a896b14f2264c42480f10d2622e432f897f0b7e141c8078bda90931e444cd80f5134629e44c98585132e21245a64a798f22266c4d185850bd629e44cb8c258eca2f864828b09143929e62f58c2492d71e444cd80f5134633944c58585160a31fc5c040f597c203d245bc4d712d6137207ac79113361c24048808b01ea135c4c38561193e23dc584840f080e18cc50e899681eb01c402d80f509e6264c2f685ef084622da279c7911336196c53c870e81eb16143c8899b0122022c037806d00e23adc2d5850f09e6261c432897b081215843268cd313261a7439f88f711f62e24584889d1eea1c5c07a85ce99a715843c8899b0bd6265c65bcbbf14392f86037806d00e20ec45f085ab10ca154465b8507130e123c61e4cb78aa20ec43c8899b0bae31fc45389930c0e33ac4c38c27891e3382453c69d114d2f865f089930f22266c1d885d70cb61a745c685fa97c30e8c03885ef18b222de41e80930bd6265c4c585850e121c1403680710b7240143c8899b0bae251c04089130d721a3432a870f11c2237c56988bb1db23b4c34083d3046e29023c8c7090122022c0388581116e1e444c985eb0bda3a44286866f130e262c1f7848d08120ec43058c27196e2f844cf8c858ac230f25f0c70517c1309e6138791132617ac4cb866f0122022c2f68071116e14341f784090c161ae4671860f0762262c2c087091d22261c246851912f6016c2118705011e01bc036853f10ca153461e899f1a261d643af89a30e3a0cb43b2822b121625fc3d58ddc987b1a346424c27916e14344c5805b00e21e444c985ed08461604384870500de01b42c28587200d2fd65698b2d8aae1cfa3c8c5f7116e0244047808b00b61e44326864f0cba265c4bf8513201e102431f82f904511e466138b2d132e2fd44cf869d115a268c2fb88b70122022c02d8513201e30f43c883a9081130f645b8513130e158428c897b0e0a01bc038871f0e32404c62a85850dc21dea5fac5f70b021c1402c805b187a309c4c58b2d132e17dc45b80910116016c38c878513461644582890518de23541e88513201e1022596cc27131617dc45b85810e0a175c02c805b0be61acc4b58b79065a2fd45308a4911f22fac5964c278a1a22da596cbe1133d29860788c26916f160438488b7130e136459680c314c12cb68018993132e193c3848581116e261c26b83b1163a319434586b9165a268c3c2899f12ce2c544638d43158e25fa596c6b92006264c345864f0b020244045900b160a24144838c6f19de334c6a183d11659400e3848581116e3a444c348b7a012016c25a88b7201e264c58e85810122022c20784070c9a1c6c33a863307a225fc4cb900d13461e144cf8561202622bc35c9002a027175c58a8ad30bfa) (ReplayFast.packedGroup 6 0x1944672897f132e21e480081f912f6146c32382e50fbe0f441f8871309ba237c5af8fb2a00b310c8028c390cba25fa802cc430c9e265a679c64d011e022c679899b0cbe19444bf899705d62e8a679c64d19230bbc55a4c4399e60d544c18c4313361c3c4708ad311be2aac648901a994717643144c9180de01b403890050b2231ea621ccf306aa260c651834f017e310c4c3870b202624144848b61113a32445a9cb531c61404e05f870b00de01b40388747200b262c25490169923262c648819f2025328e037806d00e21cc439b899f10ca40142c58ca2988702fc037806d00e2310c250901b0e1623c439b8aab202f21947dbc58b0ec9310e05f898b0b221d944818ad3203201b438384a3094e1294621883d065606ec16a82dd05ea03a2680c4a310c933ce7db89970bb240344cd9017131616443b6890512162d8463787ab0c5207944c5901d130e144c679867512fe0aac7648d00a03b38c40668a7ca02f40344cd8fb7132e17642708c91033e1d9c4828903121231bc569889d0c5207948099017203702fc80cd0150e1640144cf50178ec601bc036836f1e294056398870aa02701bc03680710952128443289870b1615342e74fb79f6e25fc61c899b201b2abc387500b9c62262a804c6930bb62fac80885fca00f070c161500580de01b4038873710ca400e2a88bb69fef06d40f14fb78ece241458487d513361d9c48587ab05de0aac7648d0312f53ed67d8870a9b171aec6c58d429f6312c4257883c97772eec6154f7b8a3e19fa7b1c7691e8f05e42744f2b891a338271ec33b0ad61d0a6e6c2fb1a0533ae1518fb699cf1a9415486f299c7198c3914ccf895e1c2a666c3390d4a35f2659c0d10b4a13a2649c6a50e8209543794c8b88d238f2578cb5f15562bc2628c4b102761cdc2a14bf583b20b225bec3570dae1d9a514c3b10c3122ce482890317122b4c25e888f8e7e0ec45be4849817e1c2a3d8cbf511c11e4619987408c670ce41c2445b88b611a437844f3838629da262c667145105ce1d0870a8227198461740bf822602fc4cb805b098a212480780910116103c3198406822713142798992817f22cc05f410f9ef6174a078c2c70146349a05fc7911336212426289930ca21c3c47587ab11ce29440788c5100b6403c05f899f0fca1c142eb80910116101c1e884fb0c5a07940b9875f021e0b644bd832d05be067c5ee8386821f02340458113057a043a0b9c4c500b2016c35940f198a21c2427e83a902e603c2373c1950b9d05ce62887091bdd03c64bd8705017e267c26287e501e21e444cd8849130e1c24037806d00e2016c2118c630a7e153443240f1898a264c3c8899b0ca21c3c4738a5102e61ae42c28c51098a264c3c8899b0ca21c242eb862707a203c427e4173898a264c3c8899b0ca221244c3870f11d222744738a510b0a314427087090bae2ee445c83b7076a05cc316862907a211941eb84fd1966216a0b9c4c50bae1e444cd89930ca222e43448849130e2ee41da83b719161c3c47587ab11d2227458788e714a2238455b858518a2138438489470102244c373862707a211941eb84fd10c2217428787b112f605cc3e181eb03d2002402380b3033e03da0b9c705017e267c26287e50ebe0cb43c8899b02fa05cc17283868dcf0a0c447817d02e61c1405f899f098a1f94344875f065a1b9c1c4488f88d21adc38280bf133e13143f286890ebe0cb42c284e11092261c4a3808d0116020451b87b9111e32cc80589a30b4e1e0c247854d069e12fc3738c93070a02c46734cb38a1e25ec649c849130e13144c9808112261b943508dff1e8e1e52645c4c513261e444cd86510e1e238458a858518a21c240668a5909fd3146038862318761314424805b201e024404588b3080d30ee1d483ee984f095c1c248b3898a264c3c888b313352f6e16e821b05ad212626289930f22266c32d884907623ec25dcc70f14a617fa424c0bf133e13143f289930e123ed2305c5710e9913de048808b07961022262c05b00e217b421185eb0e121c14048808b00de01b427b854b109214fc4328bb9098a0fbc20483cb0a9a261a262c5eb132e02fc4cf8bb90d721314036806f00e21c14384805b0bda108c27b854b109214fc43287911336175c048808b0a9a261c645871111ce309c528875f0c4e182c5ef484989ee152c5ed85eb0bda01c442483ef09ee152c3c8805b084617bc41e87090e0a0244046808b00da102420683cb0b72146c2a380a501520bb408648498b0a13dc2a58849120a23243c8899b0bd6265c05f899f0e0a175c047808b00de01b40388bb9098a1ae458289a30b5621942a6898719161c444738a510c520794613875f0d1218343798225199d309e2eb84c50bd6265c3c8899b0d721c444738a510c52079427b854b10922324421832d184e25fc78e82ab0b920e32613c709011e022c11482250c1e0af426e4bb989ee152c5ed44f79092241461d8c5109ee2ee44d1898b098a1e444cd8091011601bc0368071192616142d58c6310ca25ec2878ceb081e261c1d88c26992731444c585eb132e1ae42628791133617bc2f6883d0e12175c64984fd09fe0f4406d862712f629444738c1a9927212448280bf133e17ac61d8c5109ee2ee44d18ce30e0a1e0c1a7898b132e1ae426288430f22266c2eb80910116143c387897b11ce))) (q (ReplayFast.packedGroup 6 0x15e2c08993017e015c2b0868914522f4a61cc01703b2349a615c0bf00de01b403888490b9e15842a6899f10ca1cbc7da48498b2221244d14c098162130a5ecc19717b12fce3468056979b1284385484980de01b4038858710ca1ccc7d88848977b16044c981d9018e137425384a51079251e1b282d4922710941d744f781c20bb416c40819a4e03c400b8fee80b323dc76588fa80af2fcc5de88f71612015c389899a80af2ef447e87ab11f62274478882511ee2d845c48bf309ee261c2b0873b0b02264c05f806f00da016402b80710102076417789131316123425f80b1058a0d3417f89470e163ec443285871f7a173c77e819f032e025c05c8dd9024d251e18e873515ca2f344d1491385de16046c6899281031d344bf8987017e251c040805900ae244c5e3832d069a3024385848b18560b1c17d897b033e237425f84bd0baa173c1c382a1054a02dc21987951c4130ae2c0899300ae0af40538eb1019530264c3831d0e6a268c1778ae5058e0334626900a97e713dc4c385610e7e0b7c2c08993011e022c47b8b0917e6266c171897f03be22341154bf385be16044c9874d12fe0b84758897a979b03347184bbd89ee2fca5a0c5611779284e17a8eb08e9b16044c98671011e022c3a649838b2a2d22487c0c705ee0b1a27bc58113260f2c2c0899309ee077c05f890e8e9b077c5e645c18e6a1c2a27bc581132602fc037806d00e2016c4bf874d0c9a260c4cb85c1133632ac1e584f707ca14541e883df131625ec2118e6911c2237c5698b5f0e7e3ecc2a5855109ba2194385806d00b201c402d87330e6e16fc5098540930716044c9865919ea266a3a6c5c11336260c3a68cd49307266c05f870b1682260c38788e115a61e425a0c06f00da01c439b8865167b154466a47df8cca19122e0c58119ea264a2c0c58112f6170466387de94b30bf45a047df8b8229642c0897b05f61c9c3ef8c729543292447c8bb68fbf17043ef89a315421e144cf89870ac21a2c59e8cbb118d2cf62e08a590b0225ec17d87270d16350c33486b9132d2a862e0858116ba25ea52cc58112f614642e0486f819a3e2a2e0c7df13462cf44cd886f15421c3c46f8b5f11c22adc58a872d0b0225ec05f806f00da01c4385848b0b820b1c05880c7130e130425f83b10a9a2194254898b0fca29647ff47e58122022c0668105189213aa2e0c7e515421f7c4d180bf0e5a1c2c245858112f6266c59e886f0e1e237c5af88e1162a023404582c1021a0334070898b09d60f442e047e58fca2a825f2c1b703c52ec61a1875e967b1604176897a907320e419e47e58fbe268c39685f70fca016402d8c089543267c349899b10de1c3c4708ad30f22260c3ef89a30e6a2edc05f874d0e1529862548aa091e723cc38748b5800a0ee243cc1f105a91e9e05485428c770bdc28a80c71b0916063d385811492239c31d8997169a2ec23d3c581149223e43ef89a3133e1a743c889830e6a02fc3858c9f0e9b01bc03680710ac2154468089868b0318ec4cb85d910f2267c34e864f0bf60ec47c387df1346251c040806f00da244c03885810e0e1cd4399898314c221943a686b909ae15444c3873f091e23dc47c88f11b862e2467788bf0b1a3dd437986f114da02dc12982351b45160605f870b0c76265c3278879133e1a747c385d90bf61e9c3c6858100e222d41d383ee916b18ec4cb864f10f2267c34e8f870bb217ec3d3878d0762070c075808f01162cf44bf82f904560884163871903ca029c690862d1a4e22d44109016967b067c075809101160aac1708b3d0e36102259ec2c3058e0cb4053838d1a4e210c2638b611a42405a2c0c5810762070c07580bf0122022c2868fdb081e1c6c38584ad1a4d1e9e31d8997167a1e9c4cd4b3d8c76265c2ec8879133e1a7432785fb1f0e070c561897f1cda071c17787250a1a144c4c5898705860edc1da8561065a2f946198b3d1ed121e643c8bb19762266a561c2f315852ec63ef89a30e5a1e1431d80eb017e0bbc58e870b0e462ec453e86751fde144c5ddc01718552ec62788c3e90f318ec4cb87a78c9e1764048808b0f4e1a2c2fd83b118711e9e31d8997169a239c528864f0bb22ec231dc7a7133621e4336897f05ce289c4708b150c76266c75c8c788c7721e431d8bba98f3266c048808b187329642034c2b836a349a45bc4ad095620f243cc7a7133602440458c2b144e238458a8a5919d22f423d3cc3910f21e9c05885f7177607fc17788ee8f4f17dc048808b00b631e4334898b0f4e33cc20748798bee21e45dd81ff03f21f7c4d185f7017e01b402b88b7107a129c47a892b01860b4439a8733028202ba45bc4a5078222da80ec7332037128c385501789423ecc4c54c198bbe06a42fe4bbba036266c5dd901b1336289c47088df11d62c545af87ab0b82306406682dd069e067c1c582ab157e25fa2e0c091011629642e08bd0983317dc43c87df134601bc036807100b60f441f283df131613b47c590170b0a219424587331831406e05f8c390cd225fc32282ab0cba1adc34586f311a21eac7649019869e3c5280bc3d107ca13ac4c54c2d8cb630b2809c8570771401636b87670502328a800cc710ed9329e653876699e710341ce83ce8fbf1aec3ef4ce584ae096c1c64c43887a10dc2ea47df8bee02fc621864d19e6262c802899b0cbe) (q (ReplayFast.packedGroup 6 0x309e12d8c269ee309647b84aad955a3362825c77d0efe0a4c23e8010a09341244e0865913fd4126328865f13853f662a689f880af015c7ec4fe380ae3f8a7f3c0571fcd3fae02b8fea9fc3015c7f04fe980ae3fa2005c05700153cb602b8f2c95bb015c56e4ae980ae2ba269dc0571a7538e602b8e3891c7015c4714e2580ae3892009c0570025004602b8010802b015c00a4da780ae369a696c0571a5934c602b8d30948b015c5224a6f80ae29ba52fc05714bd012e02b804a94c7015c531406380ae018a784c329064606247844915891a2454389504787c61922822c057017e004400a801300821922821c5d90ca217ea633c2f118cd410602b85730ade018a81fc4a5094e0b1c0e8803ca07b058479a503b8e5a1cbc4fe41198f6e04643e14c7f8bb631fa81cc5f30be2227a81bc5ed0bde227a81ac0571e5a1d6c819c26d0591394e02b80151ca531d602b85af0b6231d2818c77d17e60b72817c0571a621ad2816c05703be3c7c30e844f1fcd0d0602b8340a05709ac814c1690699409e137826d0595409602b86690812101428c804aa047015c2578063148a107429f4e5580ae005472a4c0d80ae0b643238c0d0c8940866a586f0a03f11dc80bc4a90a92298429f900b82ba3402800c73506ce0c8c14987829af706446bd4fff802e29f417780a311dd3fce3b68c7119453fc6360900116653ed64f58587132d3ece02b80130022005443447cf81aa02e43e787d69f63059c1624f9d80ae0f2c50c86190c3a24bc228826d00c5108623983a508413e1e3358644951719b45454f3d81ca0b72797c1d31b353c6e00c80e89e171b6c3c14d01830e3402781c13306513bae1f084fc9d970ccc7bb4eb994a233bc2ec86510d721a2c6168ca30de61a0460c827d055233bc5288d43194639b60e681ed100a1fea734cf23102a2f1210ec057043a012a09bc1371a8201ca710ccef0de5383e68b85ce9beb065c7514b6b845a1a023b7ccd916d61e4219bcaab19b109d641689030edd055e2b08bb711f222fc5368a6911e2209467788f71a3223ec34985db114e1a542fe86f10de60ed40d5824d090609d47518a37102e20bc248879314e6106409280b51d060cdc2e381569bd708043224dd99b621e426dfc5870b95368e14a836d017d366679e873e9b2b152429f815d0279361602e85829a431a744e84d01815204f267dc0570efe30343bd4cf580ae00447814ce98bb233a2679c5d91a3d33a6327862699a7079414e8222998f110c2114cbb9956152429f815d0892160a655c46b087e122263ccba90a9214fc0ae844d0b052dde0fa82d4834706840d1815f16ed31ce179832b0376080a626c2990dc1312602b8013002a00444614c3f8816103422383ce9857143427e4c0d831a298a5f9c297017d2ef607384fe817f015c05f4b8f807e00f416e4b259ae61cfa590c68b1e352b061718d948dbf015c0ac80628dbb1b7403e86de8057009401549a380723cba4cfc0371bd5266e49a8df4932f0b9459049938bb63fc246dc65311b5262e1cc8dbe930f1784606497f8ca639b24bdc0891c41244e01c8f0a916f17cc6cc48658e623fca424c39319f520f6205846d081d20ee02b80130022005444347e588f219a4321460b971e05e22c0c0a91f3905e602b8011002a004c48b410d80ae2c9205fc0131c1d02464f28a111c6227c2047c59302f23852045c48b0e15016e1d8862080af016c02b899b01160b8c4bf408b80b60b7c2c08993011e022c669408d958212f2038c5e10c59016e02d80571335016e54c805a80df0bbc5b2405b80ae016c037858113260f2c4cd80bf0c1601c430c861f0c9a19cc5de871712fe25ec47582ab033e1eac1c6832d0ebe1d84396878a80e316044c983cb0c163adc4c580bf17d2268c396870b1256129441e81d90c3a193433986650e2e25fc4cb88e7055633bc038405b80b601be5f9899e80b7015c4cd89870b02264c05f808d0c9a19cc332871712fe265c47088e711d60aac55b8cef0f5601c4086805b00de2124775861e80e31a247c2406f9316015c4cd864d0e2e23ac3d588df16be16044c986650ce625fc155806f0c2a0764101807105da3fbc3f2806c80e3262c4bd851b1d9234841a7883b09d501b616282d5065a0d3c1c2405b821a015c4cd897f0b02264c05f806f00da01c402d874d10ca153463584bd01620ec442481d9116e02441ee891290930b1c16482ed065a23744bd4091817e01bc03688b7107a080c385901501ca0b74396836e811b015c4cd89870b02264c05f8091011601bc0368071011a262c086874d10ca153438988e111ce2adc52884bd0762187420481df07a20f944bf89970cc2325a3a6c72f1aa9043605f806f00da01c4245848f0e161cbc432408d80ae266c4c3871311d2227446f8b5f11ce33bc4708ab7091a13842c08993017e0244045808d05da0bac4bd851b12fe067c207840d18560ec41e881d9097a139c30d85c30d121984623408d930e266c38988e1156e237c5af848d0b02264c048808d01161d3461f81d91092139c70a83d1019a1024775810c987f16044c980bf0c3a3bac163474d9336261c38988e9113a16044c9897b1872067c61540578b02264c67a866f0e9a0bbc4c3872312fe3634758898b12f6067c61c8c2b113222845c48b610f56015c4cf878513460aac7188b8b1d91) (ReplayFast.packedGroup 6 0x42d2879c68b140939f62518f3b1cf9381e2b884a31c721d6456e815b02ca3cec7038546887f2f4c25e848f13d10efe1df8409087e0eba878c2b70f2d43be15b88d28a1701b42858ff8a1db142c72e80c709b211346988f2d03b60b2a875c7810f061cb43c64e5d818e3972874cdf50715439e2f586670c89373e08e8dcea1cb0b8c6f1509387ca424a871cba9081143862da90e0952b33f454a85b50b6633d284ec64b213a2982870c5b3017d41ae2f5906aa1bf1a2c4f550dd8d1a27c286dc5eb0cca3e7286cc18b065635ec1308240a173080416e90b909f622da86bc03f05b9435619590d3851e0b72868c3c109ad3bae2838eeaa19f07d416e50cd86d60db400a50cb89ba041426b50c98cda411a860d0b30b6a4302863c36d01c60b72823c6d9208d43161f58040a187039c84450c1a16616cc00850b99f320b7479e9089213a42e401e4f9986da3e6285fcbf30c8d13162f584c4a17b11f467e50bb90ba1eda85cc3eb0c9542de54a80e5213942d60088015112142ce07284ad0a09369e2da80e706da01e46a086411b4e14142568072953f0cb454f4b6b96d60c8a858c2eb1a8942be1558d4ca15b0fac1f68011008142ae19682c4a15300540088013003938863468e209c4b08047128504a14f0cc47514bff8a962ffa852c661138535663998d58a10b198484290529c47152c7114ad1866630445688840a1470cb41654d5b99ea0dac0728bf303f61e0c01e87071ab542861758b76a13f0f3426b509d8be617c401e509b9a4e4266065909780ba078a84acad31ac5424e3368648a12308041b58f0b0e0a1912847c1d9058d423656a8ae2a1170dac16a50898db21b6c67a508783c23f9c30f4da79b4e12ac2825085960e1c5a723ca0b1392336c5024c8786ca1cd43c146d38da6391a625c48d18961c3a1bfc1f905b10de62c8856106f21d0c1bf871311be23a4555889d190e2cc21bfc59106e20dfc6648b3086f315842c888f711e223ec5848aab113a1c4c59883790b9d420e2ab852aa10312bc2588886a0ff142466e507d8cea144c559507b85d63f9a83ccfbb03e200fa83bc1c1058641d61308242a0e70dac838c20105a941560e9861c9a0f1b2c6838828a0a70aac764504f83a20b0a264c1d90c3d01b6827905511d61eac46f8aab11c22b4c250905313e601b44f884c9139a128c4f4898912ba24a4199835515c61e441c383850ab6157461387951f990cde19b88f0a0df0c1c34050618096101a829d05300da1c343c650538942413c03689f10992273419984a7094a007425189e90e0e1c2454f88f7161241844f690530e214186837877f0ef60a6436c9060a0df41bc2dc86d908f23082837c18f03223502830c36d00253ae61b5801299af098c3ad406d894213244e68cd713e601b483089eb0cb63ae4388906391be2aac74c4cd780da335c75cc4a120c5335e26484a100da1294253906113d6196c38888e111d61eac66b88bb162a239c00e8eb920dd335e25084a7094a007425187070e12070466b832d0592132c3af8263048601f403c8d9b052216e43c14cd78942129c66b8385055626f417582c7018e3eea66bc34f05aa0bac17689bd1bba26aa036c4a1094e129400e81d1137a075469881b520c227ac32d870705c6289c0e188e111d62c543d5806d19ae1d7a036c2ab05760b04036506f83fe27b2836c1d506920b22831c2df05ca0b1c06389aaa0c3128425384a5003a076451150598db61df2511ca2306920d2c82c4a238e0e0b2451184cb15ba1d7a57ec329031204fa543c3610025288e06482c88993128482a88e115a6128c4f484c913e2288c3448d62944b1e0c33286e09447129c25084a5003a2bf44f581d90e122a1a264d06109422bf44f5905511d61eac4738cef209e129c252801d09461c1c3849063099206d40e981d7137a34c433082ab14461d7c1968347070a23741a789ab06560b7406e813e94471a2430986f30d6e1ae432289ec8993128483187070e122894264868915ba288c1a386b70d720ca419189ed03120d9c835c6650c15132638387090c3e0f3426490698ebe419e1a3834500c541963ae8759068e2b72831c4a1094e129400e87070e1206dc11e81bb1a6241641a3875f0d12289451186b70d721f7c4f64a2389421c2437982ab137a19cc5114a258e122892830c4a120aa237c55589f31d522c1282ec4130f69416638480631b3b2b746ce4afd894241744f984a313d2416482a88df1556238445d8ad31312257449484a70e0e41844f88beb065a0ca41918189069e04fc3b38afd0ed2050c2d085db0d262edc369855b0a3e1efc342824f1789418625089f3094627a425384a5003a1c1c6d58ac50eca0d3c191832b068e04fc36581871a8227b282ec4a120b241744f8905f86ca219282ed05511c22b4c25084a3200627a282cd05511c22b4c25084a313d2416480189f0a0b308b482a88e1117629b4250905913e6128425384a5003a06ec11f83650d6e1c1c38487830d7227b4828885f031605e282cd05511be2aac35d9058a0b73f1416450598ec63aa43b250578bb62fac34987a4a0ab413c38950538c9a128425384a5003a1c2432c8651137a27ac0e98a22a0a31c1c38486d90f0611e4325504f85be128425384a5003a413c16c8fbb018e40fc826504f83e2413617189bc8c7727844e1863b1361))))) (q (q (q (ReplayFast.packedGroup 6 0x12c403b4bada26e151c00a80111892122c46688850ac22eb44b35177851645dc399818906dd247e00a8011123e0f3a8bbc73305162ea46958540a0d3280c2ed9068a2eb16148998769120a240c5848ad30e1e278c5008bf1141945ce7d2875ea2e328145e88a0ea2df1ddc3ac428b8516022c8b7513b814a44ea8b7cd2506d601e403e8ba90a7e16fc1ff8ba90a8e0fcc28080a9007a45b61d1870aa2d723e43c8512393c628344f7848d22453b763bb87869a4b12bc258807485170a2c399872f07fe34525dccedd1405258e4b184f50b7d2bbe39787331a4a2844577915314661e42145c3f30762100c38282950532192c33b872f0e660a2c1a78bb8a2d344cc5c0916097730bac11081c31771454e4b78a109153017c030834c811722a40458f3b150d3a4e38d89429153022c7498f3b00260f2c4544f3b832206248b448a99e760a4414a80791d26128c04580170762193462c916d07fe454c8b781c3115219d426c913b1cfa1cbc8ae85850ada0d3c3b48905120e346467785ff1406371c4e0868d185d258e1678c9c91533a4c03c829505220ffc8b78017011631648a9916d1e76128c1d8916b0c9a0d3c0e185850ada22a41a78963140945be251801722d61c140e051538946454c2a04ed79bb63b5a8b6c29907e622da8b5c4d9227639f28b3c68d0d16280a79dc08b1d713a4e0458e931e7617bc30a9167002604e40c8916998b215028b3c29522cb08fc0e0516386ce0da40094f3b9d26022c5d48f3b03222a1a8adca011642271279dc54102722a1a5dcc56d0c9a2ee2749c01b002e3cec38287090c0e0f3c5d4805f1d2614fa79dc08b22b6185462c8f3aa2c31da48afc7670d8244a28adc08b07e6006c1d883cf1752455c02f8f3b002e04f42a08eb922b6151c25485bea2bb27245088a051416276415586b9066632b28add15d00252ee65a38bb922b5457614c88b7069e45724b1c9630bfd2d1e5a38a0ea2bb15b43978585038619344b185ff13a2280c502868d1bb1258e39788a314922aac47c87691a4a258c508515b915228128acc8a314922aac47387690e22283a79dcf3b22af06440c485418a821c1c2a24f3b8026043414881c09d730db475c408b81163cec8aac07b00fa0dba8a9c4d92277056409e4f3ba276128c045807b002e1ccc79d813d02b2453e1ff84d8a27f2f44501513b811601f403d913b0bde185489f841b08ee11d4755914f06dd454650389c5141a3bd615586b91de9003e007870ea29f1ccc8a5914d9e5a1d7a8a5c733114945262f089e0a28f12a427e51459a0e278289fc08b00f601f489f836ea287273424689caa2830ffc1f984fca27f44ec30a808b00f6005c89b913d827a05640ad82c8a277022c03e807b0036005c1e78ba900be04f489b836ea27315844ef51378e6616bc2a251359402259c5064b479402281c5068a89168e259a899ca0f14221c3c529896ea263371c3b348a98ada22a46e38bb91c4d371e36589fe91531d9c4828d19161217fc3878a0086430b0c16482ed0195022e39b808b1b8e128c79d831b02660c8433a83c71152018a897c2f9209d449e17c82c2915322a4893512d942216444f8512b8b2227aa894c59113d9449e03e82b104e1371e045866f1b8d43fe6ed90529b8f022c1b2873700360ec432683cf1752111c1ff83f30cd243fc2d4856d1b8e2ec483451259a0e27fa834ca1113e2280c34585fb168e2fa26e3c73b1a2915b62ed8dc6843744944f9408b84360f2c10d85ef06ca1cdc1a783b10c9a15b42d4911301163ff22b6c21b0bde0d941a783b10c9a41a42b6879b09163ff68938a11141a3ff44f85127a206448c38788e111be2adc5558b31224b3e244f35123990a278a890c56119c143fe36e847e8adb17bc14ec7371aa9086e87f87371e760c8418d829d08e614f423b875f0ada086c33b456d8be615b40da864aa23f16444f7429d8e6e43fc79d831b0ebe04cc19084a306ca0ec429f8585078e018c14e910aa23b1c3c88dc8e111be2c54883caab160a25ba14ec68d0b0a0d3c326829d0386441c4b78603140244665c08768853b09c414e910712de1da488bc90719de1aec37951158be61c2a887cb470bf5441e4518a491556239c3878cf7141d43fe1b2873700360ec41e78ba900be0fcc887870921fe14ec23e9106a2271e2c3ac5107802e308433b9107065206dc88851078632074488950ff87620d945d4801b079e017c88784a909161c2439b864d20d2151487f83210d6e1b7431c81c10386441c506910d985a280a883c34f2206441c451910d15561d1c4f35107a20e16444b7510d91562af4886510f8e6e14fc2a385a906420c6c88786771152005c888511383e20702888c2c305920bdc065510f8b0a0d3c326856d03862ec48859107a2121a34883910d0dfa12344f788b913d544362b084bc8adb17cc2b6510b942228347778a02a213277c4f38eef13c5441e4368873155629243b4896ea20b27bc5e889eaa20732144ed50698e6e440420d9068a2031cdc2a2831b0ebd086e39b81d104363cec1e3832102663fac031821f04e1086e0e88737175231e42a2870906420b0c10d81c0a1ff14fc25183cf088e0fcc23f50fd80da286287dc8ad11093c0e1a08f02a1f306340c3832aa1ef19446518aa50e21292e2588a4aa1eb22ec45746cf83d21b3c31450b58026) (q (ReplayFast.packedGroup 6 0x46428c7ca010bb6463a8dfc5fb162a46f646386f29ffb058c7fe91bb874612bc3cd51b791c2164458a91049ffb022c0b18ffd0a9615c48db51b98bb627aa8dbc4a307961cdc1d8864d230b1c2c2eb919ca28f0d8c8a385a9002646128dac66d236715b48ce51ab8b56451a7fec08b02c619345ce860723562e741d8879b091612a41a78ffd236329141a291af8f1638e28d6c18d19e946ae1b28162a34b007444f8f2b1199258e3a389cc82c7058c04589630c0e46928d4c9e5091a27c28d3cc310b054696298852f0e15468e64f89e517a627c2642c0751909058e4b183c302c5465e4f38a8913c130c60b38c3082c7258c1e589630c2a181c045864d07fe3aac20183f30ce6058c8cb919f8e5e467a8d0c9cb228633828cfc78b0015465e226919702ce160a8cbc44d0b0630c60b482c882c73aac0b18577148a1ccc226854b07620db40d0870b096230c40658f2d210b0bb41614c31869e30c4245908520da227a842cce1137626a47d3c2e52109058e75591470e6611342a583b10b06059c0b19123069e30c4385848b19c23e9c4e5833313c9465644f88851eae230a728cae313a12dce1ff84fc92c7465c8ca81911ca2467c8ca81910116465c5b98571099e128c1f985a912c614028cfd1950b0a465c0458b730ae2152c1a783b10c9a459c885873f11ee23c468c8aab0ed2454a8cad19701162dcc2b884cf1a2a467c04583f316e6128c2679197228e15c426a854b069e0ec432683c122d246742eb836f00f606340c491950dc6308c0578916a33f022c5b983f3099e465c2b8854b076234543268295053246648ce519781162dcc2b8854b076219348cb81910ef216bc1f9810d23320dac00a80111892004c4538884a337312463a9159802a004c0089158a333175c325856ca32f1ccc5b984a30116466400c839f232d46665b984a30e6646540458571099e13542b9840307e6451c1b59199233619a40d08c310e1617d463281bd01d229f28ced18f170a46368b3918ca3371ccc38588a50db211dc6329196a2d745ac52489669f4f1c3c4708ad30e863e9c4da5199a32a31640089197a31615228cac07b031231642a4518f9402229c5064b73811611345d48b9d201e0064257918b16e61cbc2a4918f03220dbc0c8807d0e9a16fa8c8c9df1e5628028bac8ab14922af4473870f13c62f4c4f74b73811611348078b9d07e62ea42a5834f076219348c8919703222dcc00a91750b5219a48cc906896e716142a5834f0c9a466c33a866922ba15b48ca8bb916e62822590c9c3164227fa8cdc58522160a5414c854b069e193432591998d1a44c28cbc3b101162ea41f98b9d07fe46442a5864d233219d43349196a33312bc27e91910a9619348c9834f0c9a459c39f88f711e234645559153166244128cbd1951406284459089c6a32b459c1a791318ada44c28c9c9e513e23cac50651318e7e23dc4788d191556454c2fd9130a32300648c584af0e6615248c7c5af2199463658a8ad30e7e2ee28c5c15d031204f28a7c341059132160088e53002a23342d58c8500392c1e58390e4a243062403984b10a850c6e251914f0a850a2e5008a0f141a22b4503408b85160c6c39b808b22031d7c1a283470792018a045c28b0796022a5d6cc711511022e045828b175a0c6a80ec7371496462429f4f3b802211d45fc421b843628425d6c6070e6e0ec45d6870a97f31cdc2588bf8990b12348904aa58dc605e24a9caa514850c6e14583cb0636254c0458f3b06de349414a828b0c2a321479d8e5186de01f42df4c8589ee3214722c0f105b1321616783ff07e614024a9cf3b06360dbc03e8c5901163494145853f0e5e0f2c4a949199c8a246218dc28b0c0e4074145866f06352eb624584af0962230c64288cc86370c6c14586070e661ddc3ac808b07621934385848b095e12c446188cd2242227a4a9c31b0516022c1a7836f00fa0a5462c8541022e44ec4a980a905b22eb433782df0c2a0ec432682c9065a448c7fe87170e02450c72888e0975b0fcc282495386de0f0c03a431b8e660a2c30a860701160db438584b1231244f42a0428b8516128c8808737011639f409d91890a7e0c6c3af8f3b0c9a1cdc1b0836509462eb438583a312a614246c94bad87622eb41e08952975b16141a785a9021a33d45d682d8a31331641cf8076a30f0ffc75a4bad85be2eb28b4d169168d3bbe4e889cd13aa164477751858b5200540088d92a20344041458f3b01160dbc8c2807d0b7e0fcc1e08a8101ca01d276bced71b5d3cee03d8f3aa30b0a2c251807d00f231642a0914fa276453a8c1c0a901d146064e88fc713a945be17b82c4a2030a2c3998e7d031244ec251914e8517022c5d4828b0e6e45bc88091810eee1d7c18d9183095e151a8c1cba907fe460c25484b112a5460e39b85470276364c4a951818e6e1d628b7c28b01160d948b78737230212bc8b651818cd217d43cd84b12102230c87d8890a2ff00f47f7516f86ca0d3c8b7517d807a227c01f888505b20b7c7e3516f876219348ba916ea2ef0b8c72a516f8e6e2ea41d8864d149614fc25788c3113e4566442870f226b294c4b34bada2b2454c3b4890516121c4489a428b9752455c045828b22ee2eb41b78ba922ae45ec48f916f0a812eb65d491570c9a0dbc5d4917b0762247c5d6517b8b5e45e629f9137895e) (ReplayFast.packedGroup 6 0x1d6438c875f1e5a110487984a323a63ad2879d1e70e5e47848a3821b0ebe0d2c796844106921d6438d86070116193433a866915ca3c540668d0103ca3fdc2a0854723b60b1c2c2848b016215b487986bb228a2c144828b6118de18a471889eca1e70ec450289e721e62aea8cad19501d1255e03e8956a3d301d403b80731ddd479e303878904360ffc58e51d7915a27428cfc91f1fdd39de25191d31cee39f2755c07b2275181e8cf873304361e1447187590eb62e74522826b0c0e3aaa8cfd1e10436467c33a84a30e66475c26a91e585de0b1c38591e3837223ba8ebc3ff0946475a8cfc08b043647845ce83cf175219d4454873300c2478c03087330e1612c48cf81e3036a3c528f1c70923a60b240dc8b78a3c319bc10d51dfa34e27828eed0fb13e1469e2b08a08a33f017c454824585920b0c17d80ca8437469c8cf82450436469c2b88577148a185430391a186920aca31bd1ab0c6e35626d8cdb115c50cde4ea833715c542368d0908d0e1d469e10d82450796113430a91a6922f037467a42b38e661c2c25883208437245c159821aa3b737840405153a2a61da28e0c0bf19ea0b6a8a9c6cb2321086e48b82450116086c254864d07fe0fcc33286732282454c16f858523821aec6419150a3ab20a44e95169896245a28e2c0a90079086e48b8245076219341e586650ce6086a8a8d15113aa0ccc50651c193b2283c50889c90d1a0ccc1718d7ca36f275c2b089caa32b063c8ca51b5a23e283a8cec9d9162e28428cac1870a8138ae71589e68437086c891496399b2258a8c3c5911399461617582c284371c3c4708ab704361c3c46f8aab230a458417183551371461638b88df155645841aa89d713960de44e649178e66091448b875f07923cb28b4c2dd017e456c01f51038df2095c3784a25935237744dd4917848a022c5128916892b12544e14c85892a26f2512c5b100f201ec3998a24922f09141e5808b122e12a4258848b0762193489985850b5e448c642870f0026237c5af910322d227c2881c48b220645a627480cd22b707ec16e51338e6644763c6877ea237366c69250fb8ac2276a642c5af190a230a48bc2450e660986303870a848b09843979147048a12c4251891700e6444c03c807b0e5e2ea404585b10a8a1e0c0c38d410dc142d615589c0a0d30bac8e6491784c21cbc8a387590f160984397824509462ea48a384b1079e017c09e85450b0a1d641f984a909161c2404583b10b5e1dcc45b8677122e428463a49178cee193438788e111be2c545af910509d203345ed48b782f222dc48b424584c2451c397824500f6316473f491f814600f2122c261228e4704397824507fe472c1e78ba900be151c09e872f1a8d09161228261228e0ace3979112848b09848a391c10e5e022c2d78c590a8e474c8c383f3079e247c030866d0db60acc45b824504020a6a777c011189220ec00990fb216937660e781c084c30ec46ec82608a73459c29c4dd98952128c326831ba2ce0c6a6c9c6db03ee192a611d16707620c6e8918edf0e1e238458a913f12b644e2130c08b076219341308d931bb2308c1ff831a9ce7076c1614c239bb2308c1d8864d07fe0fcc3368eef19ba161473991529ddf19348b4913306aa3bba6ecc3cf1752017c3368dd9238e14fa6eccc230cda0ffc1e7805f07e62ea41d8864d1bb216148858e7322a644748914e73a2160b7c5778b4722361c426ecc5411a022f6a611c3b10c9a308c6c9c54b2369308e61183ff23ad308e8b383b10c9a0fcc1ff866d235615b429cd123233a1c3c4708b15177217ec89c426181160ec41ff91851b26098418d854b0c9a19dc88a919d232a175c495431b863639f48e484d885a311dc62c42618e0a364c1f983ff0cee098429884d90186308c31c847d05ba0b54371803d057e366a130cd9307e60ffc33b83b10c9a45048998dd90a9613548208539231e0b4435b863904c223bc16f8e731905098638281d50382098416442d18e0a192c61188f505a202ba739d1b70e21376626c8ff90192030c611863905ba34040748e730a81308e3828c23122d364e33b8b9d079e2ea402f91c50cee364c31c86b7079e2e741f983ff1bb211f437180790b7e1404834801701464752834c3b10b0a19348e682df15de320c8ad4dd980be2ea48e885409b272ea45ce83f307fe19dc8b383b10c9a476c8ee8017014a364c2a0913320d216146ec8eeea3bb1c141f9864b03fe245a8edc7050cee0fcc32583cf03fe475603081e311520b228c2c3ff01160ec4326873323aa475c2a59184a3b3175c38551d78e660c6c73e84d90b6244ea8eac6770e662e741e78ba900be471629f854712e602a48e24d938a02028c6c951d38a7e47242a351d19a020b728e7c2dd05aa0bb47e151cd85ae0b5401e81fb19e9472e3978e7d1d6a47260c5913aa38f151c6a38972a38b1c2c31a82dca3831cbc8e051c384020b728a9c5a90b5a14044938cf51cf2364a602cc0512cd2a865028a111542454a8e0c53f06362ea28cdc35513a146461aa89d2a2eb0d544eb4b4793aa0d545a351478ae22e72898c5af0b62466a7fec01102790c6e29f8e730635058e5db8e508117058c8dd8ffd0cde022c2268ffd07fe058c2a583b10c9a0fcc1e784a30ae219a41b2856d22ce0d3c8c6890306c2451c8b0913114213b7e8ba91051dbe))) (q (ReplayFast.packedGroup 6 0x22ec677888d140e2714506808b1d8e1a342f090690cfe1a043788a7308ae10ac1cc87a0873b007430f81d903c219345c78a0d0d1a0e742588260873b2834776889f1b0a3bb444f854b073a14dc39f83af11ee0f44637808a971f1aec3268b8f069e4032777d04109b93bb609d839d14952e3e0ec8eed095e12c45c74eed83b22d1c1ed81e11dda150c29f81330272018c20e807504820c8c15d91c09ddb19342a5870f11c2237c5698aab160a0a7464f912c9ca712bc6c2c5430a7e04cc20e806296e7152c208853e968f04ec5258f29064a152482081690886160a590c5ef15df17b410d90d687b70f6c03b4abd8022394a1e7d0b3079d22ae20f807687fb107c00a43f380c236121e7c21b0a090e762a4844306820c6e192832905220902130d0370e16187c25781d9113d086e2f685ef0079022e4c38a06803b0e7c33482610636152c1d8864d011615c400e9147095e0fcc1ff8aee81170e7c130831b0a96022c383873704360e743328b7307820ec432688aa8117098400e808b043612bc1e08c7881170c6c04583cf20820ff41e784a3073e098400e83b10a9204ec38583a30be645f21e7c01d063611341f982610a960ec432683cf07fe12bc27e88aba326463c8b38cd4873f0e7c18d844d003a0f3c25788ab0e5e2af2577c4fd1dbd22ae18d844d073e00741e784af04c222ac3998c7891570c6c00e88ab0cea0ec43268aef0a96459c2b6915d0d764634481876722ea466c8df837318092bbe1cf831b089a00741e784af04c21cdc63c48ab8c9a0ec400e839f16420c6c2a5844d079e12bc13091410e661cdc4558aee96430e7c00e831b089a0f3c257826118f12af6807870a915722ac5a34aa19e5a0c8229ccf2d0a7122ae84691928c6f1cdc29a8f288c0f01d4370452f868209121fec5371e5100761e1801c873f0ff4303839f04c20c6c1f9907f07fa1ccc045877f0e36410426a8573099e100c7948139034204548c182d687fb0ff439b852e87fb0ff4297c3c104350ff6130831b0a5e0fcc2b8904101161b7479483fd078204ec29b813923d211fc11e8eef064607ec133829a8a5f19bc1cfc31b0ae2152c1d8864d079646ca130c26106361134297839f0cde403c3a6858302ce05a4298c2ef058914be130831b0a6214bc31b8785001518de130831b0a960ec4326839f164219d433486370ada459c2fd88ab14922af447c91a28c0f0f04303452f863614c42978aa1148a45b418d85330a62022c7764aa19642098418d85850a960ec43268669154215b4582918d12053bb6794821a84c3442c2d58261076219341e1858522b21c3c7768a0ea2b3238446f8b1515562c148b8513585260a3c325510b86360e7c2a583b10c9a2c8476f4a57868a295a590c3c304c10e7e1e082618636022c10d844d0a6214bc1cf8261079d0e7e29985311e52410218dc08b003a006400d84af073e0c6c5908541203a0f0c33a913500f2442a8a9c2f5232944d609e913b1f4a01745bc4bcb9a86271a590d135003a0c6c045839f095e0ec41e186750cd215b42c2864d22a62bbc59086bb160a24146378bcb1e29454e8e991e4a217006c334910984063c52611c47d0dc50c6e00e839f095e0ec43268c230a7e1cbc1e183c122820c6a883c2eb0589308e00e839f095e006489a8c230e5e151c73f91729847007432691070b560f0c6115107803a16141d8864d0786459c88583c12212441c5eb5145a2a61d92776ca010d163bb2611c3c1184544d68dd801c9ddb2804776895aa20f23dc4788d19220d445e5068c05140143ce09c832aa0d3445c5824f598be645140fe80128f4b1a343d28af89d7701d403b807315493ad675d87c29be71aec508461591761a0200ec21b0e6e022c00e8615089a13548208d61868235848a7461587fe1854334801d0946136410d87370116032413083c70682018c191870b047a17d230ac3ff0c291e3e1e6914e8c2b086c39b8bb1003a128c045864d09b2032406186151a1a1cdc1d883c70682018c1918325047a08ec09c889f118601dc8ac4615803a128c26c80c30192086c39b8bb101160ec432683cb078e0d040318323047a227c44288c3110e44d45a6401d84361cdc04583b10c9a00742a5844d07fe2e741a0861507e619bc191832505920b0c618813b0a661b7c0658103047a140c8d2401d87fe007229cc2c902160b0a00ec21b01163ad45fc873717620ec432690f3079e0fcc02f85390cea19a43c791e9235600723c7c78f065a15b48b386370bf6292458a88f9118e2fac4e38df314111e3e19181b7048918de2b6916713fe280c4e091390d720aac8c691bc803b23344438885118600742ec869d0f1e3e2229cd0f307e6086c0458eb517f21cdc5d883b120d219b431b8f5923b6459c32691e10a7212a427e85a9231114e62ed8538a3c3280450189df13820b8c5a051db8be61cdc03d807902721b8c19581bb0c953d6644f88cd110a3d644614637a1e641a410d87371762022c32686371845462639b85f3002608fc195853b0e1541a6879821b0e6e2ec40458eb517f20ec432686770ada14e4254853f1cfe16a48344ef59422282c77a89c8a2cb1ae48575145a2ca004a879c21b01163ad45fc86150e6e0f241a0832502660c8275ac73708822ea41a0861506460c948a7813b0dbe08f48c4421b8436479c39791e1228e) (q (ReplayFast.packedGroup 6 0x202a8e3c80b011619dc32691c70f161aec39791d50eba0d0c38788df1556451466c918687df106c20e83eea38f202c3c5808b0cee12a439791d51a761d643ae8d3f06863cb452d91c6a3ab15d45228f2d2307076c8c250a385ee15d45228f2d1ce541e62448406990312a46f784f71bc216a42d6810c92d7152c7ab480b9016022c5028a111416176414586770c9a32044db82e512d6070c34e8d7d065a4612640c80b0116281450585d914220a2c33b864d05ee41e4387896b11c2070c58a8ab715a6320477789e71c56158425f8f690162428a83cc64d20f22e12813d027208141e634e8a0b0bb22c545698c811cba2f5c4f3439f894646cc0638eef073e41027fad18320813b4625784b120f131ee3b3882d050206c47fa480b81160a2c33b864d23aa202c4ff86c118f61b045018965132224c438788e111ce237c5698cef1556339c3b383571da245028edc5650e7d202e326880b1412476c387869d11c2237c5698aab1f3e1cfc3b28f4b0ed215942b386c906b2266a8edca09126a25a44ca870f0d3a23844738ad319de3e7c39f85c30aca1bc436491409017193438788ad0bb2081432688e111be2c545558c811dde26d4172880aa3ab022c14591d50ced202e360899d12e217644058764a3ab47544ff8a0913c2469c7ab51d58c9a4754498899112ca280c89c86c1143a238447388df15a633bc555873f19ce1d9c3b286a306ae45028eac64d0e1e239c46f8a5115562ccc0f286c10ece0d3c17582d482bf057c0b082c4a37f269c57189b4a37b22b44f251bb915a27c26f3cde7077121c62b08870a36714547fc439fa04e0e7a8d8cbc521df37e48778a40a35f0f4459c51a586a628da001c003056a06ac8d1c30f062a0d4c094429185220c9261bc01d08a5151629f8c370a89467e11d8322a327005c0654b7596ea23828c8c4a309ad463e0cf80b8a31b022404285d4a3131f24430839aa3070cfc739517d80ee108a8bdcae313a53c0e78180629f1f0d5c7c751778daa0f543134a3386c60d8455e497f92fe28cc7cf5173810a021c1c54e55802239528b6c4590c4d4566474889d11c22c540cf8c430baa10cc82151418b2a165c51b87950ace0cec3a1511f83d21b5c6515113887a17ea7b2cad3162a1a9c7b290428c6700e401b862c854b0a94319510b88761cfa640c64d076232041cf4e138f2a20e47098a3697cb097c5f24f8f9c7a3e3a710c4611eb9202e365871121ee238447388df14a22aac4c38a8908ca0d5c0be806b0f86202c42e81ed073606c44164bfd962a2b4c804439b88ca138c1cd83d696e722ec5698bb716e629a2045c67301162ff450586b90e5e2844346851d1a46193477a89c897fb022c39787370c9a2ff45038a0d13aa1b2c3398e21138942be06682d8a11b03941ee80409c4333641558e21120d421e030908697fb022c3398bfca0c741ec454918497fb19345fe4db985c60b944d24bfd8e5e1cdc28e870f0d76238447388df15a622ec5288aab160a33dc66c91751b7226e2045c67301150e760618f608117022c50586b9141e19344e482ab211a1a243798b7f1191022e5fe808b13aa1aec66c890719de19cc1ce864d138a0aac379868920c52ff61ce864d215e2414584908d0d56184c5fe8fe6a15f1aec045839d0c9a451467b858523221784846868915ba1aac309857706963f9c16482df02b2150438b841116422382846c39d20c746bc796857522250d1e66c89ca81170e740458add068e46ba734c8bf120d0e763398e69073a272450889d914161934346901b8d723bd2806c56b0ad22f12734c6731cd228341ce900ca01f033c4d1500d93aa27143468a070d82193477ac333215d3bbe28a8a1e9cd339a432690630e1d3bb606c803c9d4b187c16385ed0bde467a734c673073a275c32689b90e1e274c360864d0a3a238447388df15a622ec5288aab0ece1d946dcc9d30d8226048ea81e90bc21a344c38c9f0cfe244c5c78399085e20bc20c4d858bc6189a50fc4a3143d2e3e22d8465119231bc4c343f78a0a0fdc27f4b6d8946032477746118c220e7a1cec08b0c261814344864d053a19cc5b6805f088a11441ce89c5141e0aac88f9068873b2fe417f8b8f094614fc387858511be2aac5828a11073a27225c7c321065a3bd438788e111be2b4c5558741225a2c125b6c6b50682453c7f5805d04c60bb407a901b01952c8645d867e950f29445214a4b80ba3ca419f813b06412246455917a8117022c8d89112911b0d8c54345378272004a215cbb103c22912045c64d0116283c508842b0bda17bc4488b85141617843468ad31176327c50a854b08222fe2215c2ff141e0074326861f03be2724387839d94161ae42f0868d1282268447088e715a622ec6778a51193e2be450a86811d4a18a40aa842f1cd1022e326851d0d760e742eb85370b0a2c144828903120e31bc45d8cef111a24e44b68a07141a40dc0458d070d1a024c33f86810de2115c2158399083206bc6dc488d8b0a182435d864d19060b7c16386730bda17bc48f82df1fdd14de38486bb0a6e283481b868d168e292c1a7854b0f432db43b345378c1217bc2f687090a6e0b7c7f580611dda01dc03980750ce645da29bc6bb0c9a1c2438888df15561d9c1a78b4716410e7635d82ff003a193428e861f03be0e742c28b05120a240c4838c6f1612) (ReplayFast.packedGroup 6 0x22e22b86730115098671f8c4c848f14fc80585488117184c045864d22a1022e22b86730c26115c04586110e66098412386071c7e0fdc6448cbda06e1c2a303c7331e8248643038c4d17e61c2c65e90368c0f11ec23b84710a7e152483085771a0204f400b82ed1fdd091e309826108ae022c3088733231248241238e1123e2150c29f913b08d611cc38590610c122fda130c61308ae022c30887330e1212c4257889f1eb6181c875920b0486076413081c10d560b347f3460788ae184438484af0c2612c444f8f5b148a3d0490f4457a0ee19dc102861313aa022c326851d1e82115c8ea87090962181c80b84b109461c243998a452222073c88d81f11bb241d466b51d58c26022c28e864d13aa19dc102845714021a2c83b8f41140e1ccc8ea8ac90a7e44ec2088977117a346453b81c31f0141de33b808b20ee483a888ca450aee1d5c0e79110a41f022c30989d50a3a193433b820508ae1ccc90791d58a3a193430989d50cee08148ea8456a4530d3c87552238de6445e53288c488af28043458a070d7217645068791066632b447b88f9222e1e941548d1919de22fc11b8afb0de225dc21984571eba484e435880390060732708d20924162af2676ce1113dd203615186c51959184e40692130c2233b438486131e82181c7ad8a45243f41bc0ec911b0dc13d6e35681d70c3d184e67684a909461c24406808b242618443998f5b23a241dc9118add0c261aac3aa921f059215041d580c5195611cc8305223896212bc384875f0c3e076415d917ea3a329143a981e10c3d34ee35c922499db203404592130e6633b47a092231a762b2429f877508ee2fcc90f815b23a1489e1848914a44b30bc4dc5223901a15d45228ced1e82022c90987330e1607841a485ed0592380489d8548a43f1d7c56e8613243d48867b08b6d15ba2bb43af4ced901a33b4564808b24261ccc29f920924161c2c302875f1f4a004420d8f2ca43f0564164521d83be3e02676c80d0116484c3088673048f29143568733241633c4158875719da091a8c4c08b0e66462490f853f243a0fda90fc08b23121ccc2bb83f71a02152490ec733241603941fe8a55007948662b891f0a42719dc406808b242612c42518709243241dc7a08607202f074480b4607896212bc89b8606a0ef12c4257920b20ee00f401f8abea0ef0bac38481d103e241da90cca450aee076c1a49110a427486433b808b0e66484c29f8477189a4284370521b985a274290cc80d01161ccc909920ea42f27ac4c992158d7227b2909c67723aa2032908c3492305481e4ef920713c1483e56492091a8e3e9409e920d9a7e1d7a905c36b21d546268c48d58a4130db4875441f80f6006420f813d0a91481e35c8992a40b09ac901c15b00c5480631489fea22710e488951ef876a47ba8c5ca450eae460a899c2ed01d141be2588477226e15040ec913ca03f22a42115017a27a446c2a084770dc13a7e23d8477075e01da71fc73308f6407a406d201011620346269132997b0b74644c0a9191215242218542901b462c90086b7101a184404587330c9a01ec238847b08ee405c71f90610e1e238447388df14a22d7c65e893d133a28244eb89e5138e27c464b8b350bc212343678ec703ca20b415b89a305da164c74f82d8997b22ec56984770d6e32f42458c9f236e477c57c85e11b761a348374cbd8e6632f429f4e3f8c22193425191f10a92152c2b98117227604f426d80930a2a1c3c47088e711d22c245698a51113a32f449e899d1412271c4f889b5192e17843678ec71346164c71f80d1032a1f128c5c6731019418628d906092ef17844bb42478c3e091c138480d8f1a19dc102808b0e6619348c58a0914061c3c47088e7162a22ec677914b0d6e38248e38a030bb2294435b8ca30a3a11548b3913f1016306433f81ed101a3d728e3c77f0532471a900d14b0115462e326918b0e1e47fe4708ad32145462e045878d0e661dfc3bd8c4d09461ccc23b85490a7e351c8c551fd81ce33d28fdc9ff23be2eda5bfcb7f11792036406886aa3f31ccc1b48073168f12c45a351f793c2469c8bd51f582b60d328f9c4430a912e965d28f61031244ea8f8cba522763d82123c5ef048d118e58a8ad31176118a8f7c2b5236147b64ed8bf113e147ae0098015110947a635b8c8688c72edc4b38beb0d2631fc0138439065a055412c8323178a08b4431868108c61a1260bcffd002a305a8f3c36b0ef9471e1b68c48a31316ac0c683f6a147058c8db895f22712db602e8b6c9cdb27c48ee8ae31399036e06d803c9017294467786c5194609dc379408b9016022c5058677040a193435c8a050d16283c38788e7185a33bc52886f314860a8c15481a91cd931ee2b884a30e5e1d743ac83431e5a113c22291d31ec1202e0458677040a1934405899112ca27fc50086c10ada1c3c47088e711be2944555898714862bd45448f4b0b2e0a0463d4c0b98162a2263dd18918f53b4638084be9aaf22ec536480ba38e355c405872f011619dc32691d505d61e2c3ae875906863cb41a5844521460b1c8e984a91da1428e3448a070bb2070c0ed85fd00c6228c2228aab160a16148da84a90a7d355e045867700920bdc8e38a070d821764405864d0d16428c8f3834313aa336448289071a3231bc6778d56a3cf1cbc8f0c78b0eb9428e04586772146)))) (q (q (ReplayFast.packedGroup 6 0x29148c5872705860b140ea81051fdd3b5e70780910ea61d5c522872f01163b5c0f0861b0c421c2489382c30592012c38e8e390a9232ac62c8ef188e6103276bce0f0122022c64887570aee1cbc766c2ef1d261c2c1628c65019539ae28684ff211a13f2707c08b175d1cae3c28bae82531fa4094402f95c600bc7354091812212a4395808b0a1a1c8427f84fd07c20f743c48733048e322462c84230436313622286189603077c8c2452d893614b24b1c1d91fd1238e2c88e0e9167113430c481d9416082635d868d0edd02461048ecd1422275c8968daf120a2d8404880cd0e56022c1778a1315ca29f47498c391de22f9c58d8705205908261048ecd11c5204e40988d084131cac0458ecd041220748db914313b20bbc5098ef11d262c6c38288b2903b022c5ac808b0e563b3410482ef1d263bc458d8705187240b47f780cd103922ce4598962903b1584626819f15c623dc47888fb1dae2e245b08aab113a1c0425e89630baa0ec44f98481103a3f82104cb5913ce276c4e583551662242444e8591135208241778e93033e3bc481685cf0e0a2c0276bc8f711e22aac4b18e2b1f4531364d589b70ac23132766c72b0e660bbc7588ef11d262c6e58d85429d4b17b430c42fd85fa3ac259bc56d10591cae177808b0e4e1464395808b0e662ad47498ea51de22c6e2a483f3088640a47d885828e570bbc04587890e562c6c28688e296373b5c59b8b1b14052cde80b8f17166e22b42b0908713d626bc8958ecc966f022c59b4f17a37a277a471d1df11c53bc671c82c5058e22a49024ed781162ad2752c5431c720b1c16291e503b647d2749c4b1095e3eec8058d269c7302940ac80ca9b631c0452782c4989b16446d848e393a6282450591291b6108264f289e71376276c76b89a88117022c104872f07ee128c47185710e32136473b84d687ef022c33783f68a8b00642588e010a910fde1fb82090e5e022c3c2877f1a26313423b85450aea376479691850412022c1fb87851a261cbc3bf8c4d08ee15146ec8b5d05de02022a2c72f0f0a1dfc3ac8d3f0a8937663978575148a3cb4136875a87ef022c33783f68c2303947f744578e5e38e422b8f2c873f19c4308872f05de0e7c25884af22fe076461c908f1d4a031456e477b9de212f21fbc08b0cea1dec4ff8a0b13a6270c1fb91290d761a2c657477b811619d43bd4545a2ae151255dc26d05851dee0458209003e0fde04582ef04121cbc254874d1bb20fdc12381b9075a454200fc6b905de15b43268f171d2646244a08975134228144f989c91c56279c3bd868b0386350c8e682c3119202c47968d191712207c6198abb08520adc2b183b5003d46265ae851905de15b43268cd9120a240c4838b6118de22ec67786270c520f440f28a7d019a46244dd8e3113794626066864d055630bc37c8689090200742038101058a1d5c79684530822481c71892169d273c5c04081c31d253c5e4e689d913a226e42c882ab0d1641a2749ce931392270466c868b120a346453b4e938ef628148cd89af21fe33623bdc68b1a863c5c53b46058d1630ba104c08b0cde08221cfc67105de18143854209841228240458e932312274c33a89ff0d3a1ccc32689c31dea1e4435b88fd0ef61e0c3d5871b069e414c1cf89b09d27022c337808b0cea08244f091891d2627b42468a0913fe1a74045864d23be1cfc47b8d19171212fc0588c7f038647361778bf70101462604586750412274c5058a090d761a343268ef51385406e346901aa2bb1b0450850878d82281283cc8bb12ed407e0f082c6982f01cc03b8075182d38b6020807720f1082610484a301160bbc71686110ce22db430290872082018c7ed839d09ae145c1a682c303b23fbc01e841d2329181630486051d4938b604582ef0412128c68a87331d261c2c3578c65003a2db420f85f5037a06e453e8f15058e0db406380e8883f1ccc385841f075a43341238ae49a2b144c68a4209811619bc1044bad94fa2b940f2834f175a290a104c08b0cea38b450185d904123a4c50886c10952022c326850d22ce13f41e88ce9115e2c542fe81c31bb30bbc6ec4e2d84123a4c6518e2d140a1b047498a0522ce1dba749c08b0cea1ccc254808b0a1a0fdc27e824707c20f7467d871b22a2407c7495151923e23ba716c08b0cea022c3268e2d22b94086810873ea0373bd44dd4ca3a3ae2762104c08b0c9a406c4eb89e513e2123433a89c70d72459c50185d9133a25c449e82ab185e232446388d11a3231bc40f88bb0f562ee434a85fd19460adc34083b50412007c1848434a2230bbc75c8ae51e2a47340da80dd01012c6e508912d0d821d944828b6118de024459980cd1635406e3269167203624844c089cd1396450c4aa89d1236e1ae40ab873f0b2623dc47d8b61113a13a40b785cea037022c33a91670c9a444480d89c0a223022c8b3864d20330bbc83b9019137a485477a5077a03626ea830c01123d5405e80b8a04a03315840b188f71a322e2457d8bed1865405e4f38e2b0d3a158439f88f71a322e241778afb097e2fb60e18bec9c5b0bbc71647ada27227ac3d68be89daf164476b500b836a00fa4b1c6cb12c538b65fe88af120620a454481e520313766716808099af1b2c4f948759b8e2812309c41b0a89181e43a8c3284c31ccc3bd82610efd115e35585750eb1) (q (ReplayFast.packedGroup 6 0x42823fcc3f71afd072600f89d5101a2834410858507ee1fe417589c5142e280450389e30d721a2c0e48d431dbe233c1d8889d16a51fe600f873313aa27bc2c9858f0b0a285c50089e3091a281c4b689991272147435c868b03923b7c6da83b5138a2c6c6a187f911920adc637899f148507263458a070d7227bc2c9858f12da266449c85630b861bc446488c71a322e246378ced1176347c2fe8a43056e29b41da84bb04fa07226daca17140227bc4f1848d140e25b44cc851d1dbe0ed458d88730ff230cc6d880b106960d24163902303a217d4744889e96371a2c35c8a49117e202c71a91d49043007c4ea8a17140e14744f189ef127226644b68a01091a1ae480c868b1a0a27141ea83d305d6208415b82b514821e5c3e688671636158c2af8bc508320aa4911899296373b7c7ae8993117a23045c4889d18663ef48c785ce9043123438187f91042294470a8b711485203600f89e313aa1ccc4f78a0712da266449c873b240a158457185850b1e164c47b88fb07ee2e24676889d1f1230cc15b82b5016220345008b1b07622d4e17682eb1366146c025819f081e12042ea4b1b9b62258c80f88a9069a40a40ad8b1b226e0eaa406c333076a1e4c4068a36803f02442c2801f1cf227844f689d316a616142d785b1107609cc736899512d2469c504917b11ee23ec5c48b61113a30cc70a8fbd1c5e172c2e780950906067c6da4e798bc2007a736c78508ae15b2669c5e50bc6176437e83330ac21d0c47b88fb17122d8444e8f8915ce30cc7708e150b9602540a78dc4803f02442c2801f13c227b44e98cd316a7255c5058d2b1b5e24145b08b5299a727b44f089d301221ccc2d785b110760bbc1b590a11cf23c544e1829705561df43c291a714120ccc58b88f711fa2e243d58c3311ba02c44d88a1311dd007e0488585003e27348a189cb19a6255c4ec8d2b0d822b940668c7d1c61334e04885850e6616bc2d88fb306d63c545728297019a1df4274878510f6275c8db87a2803f02442c28cd31cda255c695801f13e60bbc78a8ae506aa36bc36081e5031e33d44828ff118de27ac314864d0cae2ebc4b189bd0f1244dc90f401f812239b44ab8d2b24420bbc78a8ae50406005c5d3894f020a2c743938789073e007a910ce6d0122255c69582f310f22b940c78cf5226e0334246858509d22d844828daf240a284490fc72f031e255c67a8475158635948c585810a8d483e0669209920a2d847184e6da41239b2905c36b2141482639987851586115c1778b5d01023a4c6ec870b23ca1d74632816501954066327868b0d7212346828c2f07a623244678d19103e227434a85fd056e3ef40154e6d812216c42d785851cda27c4624848d06d6428478a8ae5138e07940668657150f13a4543887e9cdb02442d785b1241242a4736833306d623f485087ab137a195c15588dd1356284c4f5869d2031482604885852409318655b8ad3105a31846d852058ac2123457188f711f62e245b0881f113a2b9c7c48c331dc23a9c15b82b51f7a173c520819f0f9a02e28ebc19f1c99334e0488cd312ae34ac8eb89df0cde0bbc5098f1515ca258c8f5c20303be03c28ebc9571a56279c1aa85851fe2079478a50778cde2eba669c0910e6616bc2d891d119a627943c2836b1e2a0a5c3be4cd3812216c42d791d119a6277c1998a130d720dac8508f15137628940f28657108631bc59a4cd386661a74327874111ee23e468c8c6f19de2bec0e190770d72330c59a82f90cea334a8eac9930d2a10628e8c011002a474283cc41120f1359628c80490cea36942df818f030a35928e8c013119946f622584888f5312641e987a89fcb39947f24d5b81ce356a6c5c68b1b153f7e1718fde9d2712a47494611802e18428bfd17f237946462b89190a1730dac85c50d983224362729c7371ca5473639b8b46a1231b6c84850ed85ee43b2841c48f2105384e8b98e12a34301748d0506f80f641ba7e6c0871f9934b628c8d2c9c5b00a471651cb8e6a22927efc65d1fbd2d8e1ea8b62901b193c406480b8c9e202a8dec72f24413d160128f44a323472c84650b98db642e286cc07921b140d60309034a313194480241eb8bca07aa8bfd1d108ad0f6e89b83daa23f194c88f4d6180c2358273bc4d51ced44860c89120a2d312bc8b446cf8bc21b3a876c4a121d936fe2a68dbe99030bb46404f038e6e3c0a448c73311210f3e38483ce94af1cc452b4f3b9e763142610c5f31841455e2508eea8fbf17ac3ef511b8ca21c52285c4e10a1540be228902e9e5f17bc79750238e5e408a7adc5ef1eb542362b891909c4310b471040f58e6e03d27e1c7092235381e3978e0697631cc45d84f5d885a3d7227cc4f91f85015e1378056a02f1e545e28a3703d6290270fcebf0775072670f87c303921e5a7b6c353032e3db27d8c085010e0e32717c5931c1f065c2e741eb8d8a07ac31443ef8d8628da048c09101162d62048ce0f01223ec41f784a9159238bc054821b0e990fbe7d88e0f0122022c39782ef1d262b2429f870b1c7232ac16382c503be183c79683ef1fc13fa63aa8d7f1e593eee71c8ac89f63383c048872f1f6212a4564853f1c720bbc8f282c70e9a07441d685f49f63383c048872f05de3a4c564853f0e1638e41d685f503720b1a76bc4450d65383e0488e0f01163b5c7d1c2fb0eae) (ReplayFast.packedGroup 6 0x15b43a48d1d150d47e62a4813b22061c2a8fbc47714aa152409d91031d3d47b61798b7695df2bbc4da4b4b8e6e2d2a8ddc3430eb946ae2f08680a31f195c6175169883a114a8b2c6370e1544462f685ef00e9440e2f685ef00ed42661ed83c300ed407e628823f0476394c03a4a4b8e6e473452580e922d13fce4e889d313b222b44eb4fa38d1a41a267dc42b0c32111403143f787ee27b2577c9b1115a26ba525ca5515de1c2a215c61d04da1862048c42b09520e7c2d58733012214348d584ff07c20f7467d878519763e8c67a83671ab247345f98d6d14aa31e45254a87a2ce2a1a525c50d14962b1c4a3804b0e3638627d1cf4114993c0e498896513221ed2766c4510d6935b6020803d0a09292e07082f5149637826b2d1f7141135462b08c53237d0a461488328919b17b42f788cc8ddf067c2e986ef0715111e206840b088e122267cc2fb1d4132068fd8a08873f10ac1cf86118f122c8a1cfc42b09521cbc67c850d19020bbc040839f0e9a18448f281b92131352e1ac8ea299031434640439f85de0e7c3934cf9885633a62868ac699af0bcc6a84cc78a92331c2a14c3f837a0b7261bc40b074630fa5bbc36116ed2f2e4e18bc98d16350a593c5d3164e2bd25d3c577148a2b740ee861a973712a480a4b8381c22e0a525c10d05b1292601e803f05b114be1a78ff288571c3400f851d0a5e276c4f6842b1ada2e6c4f585d91492459c90a91dd13e247b481088f711f2229c24284831a3233bc45f83b515f6350c673897714da10640d59212885714bc4f689f30856407c1fb4a4783be449a215c52f13da335c4f9870d003e10ac4f58b9b0d160d0c2f082ef0586070c2fe88a314ca33e4536834f045a2192297cd6d0ada1c3400f87370a3a14bc52491671496291c4f0898513be27944dd864f0d72350c463836508c52a1e4ff89c11406195c8b24a47949635b4386801f0a5e2924357873705de0d944a38ae5148e005c00d81bb036a06f45d391110e160cac7f580810b5e106c29a8105190e1c9c2388c36948f1c3400f852f06ca2b9406682ef128e07945258d6d149223bc10180b1014601e414b80e9190e04142c287270c9a291c8d3848d150d292e297870d003e0be4525836510f1292e297870d003e1cdc1b290a11792090412f8a4a97931c3400f836515ca1cdc195880d0b01292639b83430f0a1d6c3ae8d3f148a376413180f5048914be6b6852f22ce0acc5248bc91416281450889c90d722fc46a58d429793459c35d85910eca240c4838ad319de2f5c5e58a028a5f14bc386801f06861b746b6873705de250c16182c509163a4c0ea81b7036a29147818865065229f45d88445069e223429d80cd020a112c393847f0c9a0f44275887f16c229444828bc9192e282a5e4c6bb237644ac67491288a5f35b4386801f0e6e14bc3c48a4905de3fbc4778b5d01e216045f282c1065129263c48ac28a5f35b46b2870d003e440c63283430e6e14bc099824517ca21941a78bc903c609b45d8854b0eb6070c38491e51d9a02c47d1864d14912f264ef89e71b1626ea524cc3310da21cc5248cf914162f245024d659ada440c2fa870d003e0d0c39b82f9224e0b140ed8a450636394c6b28e38a2071c3400f8d6d2206463a8ddc6bb0ed914be18d832900c201745f2852ea31f1cdc177870b1fde12bc8a851038e1a007c1a1873705f2449c16281db0636203471c42b38566278287ac5b123f141e6344805aa047017c02e86b49adb1c3400f901f0e6e0bbc1b2894715ca408c2f685ef0436247c09d8d611ada0caa811c70d003e0bbc39b870b14263a4a80fc70d003e10ac7c4c78920ed3c5e1a08feb058a0784062806288570d0c39b82ef073e258c161842b15ba04cc7904ef1942626aa73cc54b070a0e2c19685c916ce1d7a47fc0bf19ea23fa736ce811421384679482409b6b1a2444c88430a9617243af832d021d36166ff85c3220535fe1e98d849a3f1bcc62f838c999f034c3cb4c738336173a5a9c6a11d452c6e6328e8894b31e14561488f85461bca406c51914b11fe632785d90c4e38241e983b88fdb0f6406a84ea8f8b0b5c63982dc87ef46ec4f542b39e2e279a0e4c561156e2b4c4478f88813719cc816401f803e275450381c90bc227bc50791b5140e278c24683551b5e240c4828b6109ce38c4484889d1f7a242c3d58b890a3a4814506809b045f1e2c22b409b87a6209c4f1848d12da266449c8a011b7a20b415b82b514821e5c5e287ed065e026c189824b045e0e240cb89a28393007c50385e1003e2754503896d133224e44f789e30a3a203450681c908ae1fe44e282b30b0a31d43bb827307ee0bb44d98657091a1ae43e28d0501a2033c1ea83d3146e268c41782371d8e43d45e743f792da266449c82d7019a1f12159c01f101a28340e487f9138a1ccc1fb8b1b05da012c176851b0e66281c1598b5305761d7c30686171e621c2a5a9c6b90cae115c7f4875f05921a2471c8c2f0a8241e446342b388ae1ccc2ba8577148a1d5c0f082b306420b2438480a50a8a15247088cab1de12c6e4b18fef1636036410d8ccf113d2c6e0408e930b02078452285428f8b1ae41558657091a341427483d310fe2d846778a51113230bc37c86cf1d8e3ef421b8691178a3a8c520819706a6047c3e247f988ae077c8c28f2d0eaa1fe463a88218eee))) (q (ReplayFast.packedGroup 6 0x3d848e982dd0e1607ec1d6803e96770e9459d5239887210cc2e552378bb6280a91ac78d14e948ae1b5922a9fc319dc7f052218b6216bc91088fea4671ae44ff52318f1a40c2917c5c1245b17c42f98074a443107c91083670e6648ae3c6877ca4432ec41b385ab09461abc8d9886510be160486947a98e7e28222f1c5e30f51487e17682d6a0bf0ccc34682e51af9297e39984a30ae214fc564813314be417a60bcc8d182d016e0f0805a83af17bc0eb861a94bf0c7c52f875ea4272d345299042a41b004c11f916306453e9617b902c92e7351c7d2920d12e547ee2f58c4d18b218648118cfaa3e7196c50151cd8be217cc0395179985e271a8b2c6db1149454e4c98a029dcf1a2c773870e82f316bc2d88178a28f030c7755135a0c22af46248b7f14d144062518d0ca17f28043498a0c883f107c84cc513088719a45a740298946110c84c83c10052010422350998946135c2b78e2d09120f7c2025059848e108c663805f1a013fd60fb86489dd7453c19f825f065139ae0cf89ae92970e944a54d5b8be21c2a5b2c36b238529d61b59058883f128c20f85ab0a1229d47758e6b1d72356c78a441f883e144c5b2866f07963f8c41e9098943f160416e441f943e107a632c36b0f052fbe2eb85e11d12221a20fc4a30e660bbc3858c6517de06f401f83ad217e07d41d18b6d21e6107c7fa853ea1e716bc2d88014a17f080c14b8be71fde253c3c14bef85de29f45f782d4a137346457d5027802200540144ff98cba229a50fc51709463fe406382fb204e145c17d8a1f003a1c9a84cc4a30a263a441e58f9d0ade30ec2448404a03b1ccc2d78b2ea02b07e41798c0d1a893cee62683a508812e7684d88ee83431a2430c916681eb1cdc14e80f506d204e40d0832b03763c520d0c13906d201e439b8d6c81eb0a740488b9d034203d42d788ff1c230bbc8394b9d86ca17cc6a081ff2112251c322871b180d06863cd829d01222e742d781a111fd2b7e17c8ade83431b6c03a83df1295057e0af81a081eb024439b829d186e005c258813b18a200442a486d90836344c07a4c3786ce3c2a5cec29d0e6e02443f287090be217ac020802900ee34745ce8409111b112424447e597361f945318f0b00291f9636c83e90c850a7639b8091053a1f942f9888d027206447ca41078bd61c241f2850d186e1404393810700952236048866901220a7444684791c21223604887e50bd617cc2f8829d202a01f4237847d00ee3cec5ce888ca02b40540868ebb0c91405680a90450c9201d41478b4aa02b308c1498b4b00e93e5603c8d6c9c230f942df4a8788f211f432147e5853a1cdc04887e5150e445429d8e1100f20644371866921e53846009823f06562a963348a62950f024433487e5053a02445d38aa500f2255c5438a6316964312552c0910e6e1f9414e8aa5027206446b6ce1106550a3614682890c892a1e14782930c891f96048829d08fa1f9246bc1ff1a711e6e33480908b0727246a18a0488871cdc09d879b18a103d61f98583048205a407a429d853a1cdc2218709012217cc2f88077027615242398477195617ac6288b9d0cd2223632481f92049110e2218091053a07fc5434443853a1cdc193d1370e150a7639b8d6d053a1c24221832702761e6e8f988d6853b0a74446879a9bc7378c4e4479b812219a4048879b1ed712bc2588b9a94c711040868a630c8935b60488669012235b42f585f30be20c9c2ba8b9d21313aee14c86e29adb024414e888d1ada1e6c2578eba9adb12c480a4b9b807e01043234a878cd234e231bc3e32049110e04887090be217cc2f58f94864f024438485f10be640743358d1c853b1cdc048829d0c6e12a47b58b9b239a31e4543911507e63aec86283af0886160c1939135048130ae00a80131ad92e6e04886371ed612a45cd83ed18552e6e2ba84a91736235c5434f6b8e6e12a4628870b150f17c42f98d6c8c6f1cdc0488a870c6e17c42f9807702762d1c6288f29148918de543807d00f60a7439b80910cd20f8c30584711ed618dc8e690bf003629ac5ce9024a17f44dc63c83da8c6f18dc7b5ca8701220f8c39b8c511f863dac03b4fc380fa01ec25783fd0a7d3dae0ff8c211a820b5423b9152950f0a7439b8091150e47347b587090be217cc7cacc79197601040148f949ed72a1c8e6873701223f0c3348ba707be3aec38590f30a6a3dac3714fc3950e47343c48737012219a43918ba707be3aec38590f30dc63f0c80f82bb06452e9e3238643052e1b8a45bd0bf116d2a1e14e8091174e2a1c2f885f3203a15d48a3848911ae0104812501d812217cc2f887090e6e314429f901d008232ac8124a878e6e2a1c0488c510cd21e6c2578ebb21e61b8c80f8864a1e71cdc32281fd037643cc82250998912235c02080290811347639b8c510a7e40740208029195610225d3ca4b01212b7e39383f90451292e1798d448883191c5f98642853b02442f5829d0122198c2f58441239a292c69c81ff2131292e04884410f122b7c8e686630bd6292c7e480790dc5110604886630bd61cdc220807b00fa34e462683e320d611c45d38637204a31441e4909920ce35a25d3c5eb174e07cc8bc4c4d88ee11cc3214a87a2ca2912220c0910cc617ac2208637948a18dc80a44418e6e0eac0998add220218621d5c541075611046264749a2ce) (q (ReplayFast.packedGroup 6 0x415201fc36b219d007600e803f083e128c399819507960f1c0cd82710e660f2c1e3819b083e128c45282d10e1614fc2b983da833739dc2b8819a832b007401f841f09461ccc5b682b1032a229438583db067e2c6c7a0856f1b2a0eb470043db883e1ccc45284a322ca1b642f8863d198e416416e81891ff906562518733032a022c5b684a30e6629541ed90410ade078421586210bda015c60b43db89461ccc2a1813d23e106560ca86650bd62954620892b17350cfe20f82b1003a00fc39991f1174a3d043c687808563007401f84a30e6615c45649219027a1ccc2518571073a48648e68d8e84e3229458d8f4105a236520eec1dd044508f633285eb0855087e45286d9157a0db488e421d88e60e94663413d9e8206243c1402980be1074039813c803b00fc00e83cb16da00a443441f783b23f72014c57115ba2ec200ec03f083e128c39991d9003a280401483b114be283410f853d0a96285c4534029883e0074500868b133225b449c87330946476401f84b50a3a297c506853d142e281c35c8b73115e231c37986f11c12120c410854b0ace170c2e4853f0a863adc208811713de25dc0fb8d7f148622f4460825504ee34643db8ea318321e5c06983730f95007639984a323b200fc20f821d07820f1c44586af22ce007410f9041099e13540148eeb229e285c09d81c303aa22e4442421f878e0f0420f84a30e66227c29f421d8e663bbc44586af07fa41042b78537043a0f6c09d9146843b0cfc36f823d03aa004c1388feb229e0ac410e84d1043e20f21edc73307fa410419f86df0a6e152c20f888b007e18c47778b9f07b601dc1d491cb08e2460c7f046df86ce467a1fec88b083e00fc3188a1709461ccc29f854302721c3c47088bb0dbe018419f888707fa227e70091ca910f1ccc80f8f728dbf128c39985430a7e10447b0839d22ce107c36f841b110e458c88e48879ca625dc443488b807e297a318c41f09461ccc61b85c10be617c444591cb21ea1b643189061189225ac68e488b894615c45d8853f073a11148be486990d20f2c20f84a30e6622941b2870b23ee1b845a3911090d31ccc88048218bb6327c45388f9117e1ea4534453d883e28342518733186e472c35b86d9157a04e42a185490a96104464f8a6714d114de399836902723ca2014c41f09461ccc61b91cb05a21b642a485370051118e39983ff86ca447211dc22d0d0507de33f8a6715f100fe20f84a30e66161401f83cb03ee3bbc4d9823b0a9641042b881e1141a1a343859037191a0cb40cf8e4d0e8908ee1e5841f09461ccc11d42ad8d1a23e445f897684770e7465e41f7807e0f2c2d885af0b0a128c39981f70a9641042b88eef03c208ec38582ad191a015c310864d0e1e23845698997237d0ab62f685ef0bd6444441d8cb7118508ee299856f20821ccc7759147067e0a4426885b10b5e43cc0098e2c83ef00fc1e584a30e66286428a839d03ee08ec38585ef0bda222c461905f10d108ee251803f0b5607dc50c851507960e744a785b10b5e107c399878d11fe0d9c81841f78b56128c50c851507960e744a78e0722fe1ddc2f785ed21ad065633291fa807f107c01f8c751402176c0ca83b10476152c8208571141a1abc453801d1ff2285c4e286db03ee076c1568b850c9108ee0ca8d3d078e0f041d8841f007e28043458c750e6639f453889d51cee066c5069235142e45aa0cdd14d07e21aca0cac41f007e31d41398a0112da24e42c28eef136608ec2a590410ae209245068bb711f622742e585cf03360654751423b9dde00fc20f85ab14021a2c63a84a30e660e7426b8f6107fe281c11d89d523a610446558b3b12ee3f8445f88f908c61e445064463883e31d44108c7a8477107c50386b9142e16ac777839d129e2db4500868b0bb631d44cc87330a3a0d9c6028a0d0d5e118c46386f1090208ec19583230a7a114c1a0423b847608fc0319169113d301620f8c7506ce434c43243ff8db640e41ff4b8587ea0892538ca010b6216bc3998bf90266227c031920d065a419c1358a0d1eb2285c602497386d60b720fdc78d180d00fe2d885af083e12d428e803f0d6e1dcc63d81fb20c2196c77391352262120c3d4c84914e23d720fdc41f0e6600fc3b98c7b0b6216bc25186db142e07ec1d883c1078e34f43d485470a9644fc5c247a99a8e01d438581b9227a0d0490641fb883e00fc36d8a170ada09cc3b98c7b22ce1adc2d58585096a3bbc38788e111ce23a45698cef14a222746e489730a961ea439f913f03f618cc4f88a03136a1fe42e783d51bd125ce2d5841f0e6600fc3b98c7b0b623bbc3bc85af073a253c918403f8b6216bc01f854b0ae225cc5cf513fa2ce2c54569873f227d464663189b4973f41847ab8c4892e700fc2b8841f0e6648aa1ffc201124507ee4738a51192d00fe2d885af0b56161425184b50e66488401f90f30022004c8548fb320c201fc018868b0cb6176c38788e111be23a458a88bb16be22742fd83b11d4e48e41dc884d10b23d848e984110d0a19fc4bb82370d7a14b41ec84e6807f16c42d7841f0e6600fc1ce80c3078e39f409880a900c607ec1f8d14d1e5a40ca01fc4a3236616c42d785ab083e1ccc4a7803f03f70dac918403fa44216c43999191007e0f0473e83ff07e201d45cf8972807f128c63d8777236648842d5894f0e66) (ReplayFast.packedGroup 6 0x3f2c34a917311be2d7c4738cef156e12340a588ff0f2a1afc6458a3691ff1a2c7738f930de5230e01c80351896257209cc03f0216321c1b286d911fe04e442f48858296384a434c2390d090e962f981f31a7105e64a48efb1389042e00e810b02f200fc399836b223905e60bc8885007e24ac4f784a900f201f43998c6506d61b6c5f9808b1e7a36544348cab18b20e9453f486980fa1ccc82c82d100e918264e589d714d218221b3c54b097d05e603e8079007e1ccc434836b18ca2fcc79e817906ce1ccc38788c3142d0d9e03e8079007e1ccc1b3886909520dac6328bf31e7a365462c8cab08221adc0bc808b11c2239c5288a710bc2195431383d114ff298407084092142012a538c8bb132627fc461d1111aa905e643484a906ce01e403e803f0e663c2c36d829502f241641f28a6090d324ac03c807d007e1ccc43489ed143a19544738a51148607941b588c286cf22141b34495943a2b5424a4a6991c2299e5698f5294bf27944ef91ff1699297689d854286cf1ccc01f8367223924ae01f892a94af270c4b9c45712d7077c7f491849257138403c807d0e6631941b58bf31187230416e84b1191120865738821146d230616a913305b9227e2c987c9146e215c70f8d851e55222e6178f1d0d223a8a442c367110a0a4c4324885807e2212443ccab21c522163998c6490d31ccc41ec36b1e1520860a585b1a2e633ac3ca832f070916be197879482f300642f8864b095e0e946ca403f82f216bc2d8803f100702fc67a8a7c8b57198c2f5844082f300fc63a81790b0a00742d785b123a216ac854883b143a237c5af8e9d1c2a23a444e88ff1f6643cc3998fbd104220ec50e88e714a219540098011007633d405f8bef10061b3c4084821803a16bc2d891d111fe3ecc00990f3002200ec01885ab215216142ec8cf5017e4064408cabf1ca905e601f81788ff300440098041017e3d5c53f906082f331d42d885af19ea1ccc0bc87730ef240c20bcd0f30b6216bc0088013017e23fc7d9801d23a216ac854803b00fe00c467a858502f241142eb85eb0c9a0b7416c90610e1e0d3c16f8c2d1f8e23a44758915076e0ed444e87ab056e0ad47de8f71147d1abe01a8b6e8c1328744e9453b8f22272a29bcf53141107f619988e111be2c24569882716be34dc3c8869b0d322f1429b882d09ce0adc15a81fc8a6f1fa4380849b0a5a08dc8d141fd87a6290201fc01d007e042e7088090807f16c42d5801d0e6607f401f801f06ce14dc085853b142d042e39981fd0b56007401f801f06ce14dc2d8810b0a771ccc38587f9206d042e2c28a07003a16ac4f789e3091a1ae42f08d0507a2007c1b386af15a62c54500868b17e233cc2fe8a0d0762042a01fc5ab03fa00742c287330a7600fc4f69215143a195447088e716122b4c6778a511486079424a84570eee428416a89bd05be0bb46178f1d135636d46314495a3ba327c4f8403f83fa00fc32a86612416270a01fc1fd0b0a1824246870f11be2d7c27480cd11d61eac474889d11ce2944570827306d60b5c16e803f05be0bb40f28a431362270c7de8c63033e034415582110abe34bc24a82591335200e1e986b9091a1c3c46f8b5f1dc2238455b8ae711ce33bc41682b7056a29044d187cd109a034405c8e1f001d1fe609d8b4b10be1e3482546098a7616ac0fe801d0b5e161439989e10d721fe41e88a1d11ce237c4758a5116be1eac52181e50c1213a406689728c130794245836b0e160b5416e90a104360bb4051851b00962894223832d0c120b223fcced911be287229dc5ab03fa00742c28a170e1e238447388e9162a33bc528889d1b9214ec4f6892913b648544f591051f7a325c7738e090d160ed424186f307ae0aa485d410b8386042a29dc1fd142e007438788df16be161429e8e15019a239c528853b13fe290c0f289728a7707f450b801d0b561c3c46f8b5f0b0a14f470a80cd1d3a0f444708b1517a20ec41b582d7007e0bb433b851b0096102a085c73306ce14dc2d7801d0686217c29d8f7910220b0c3af81330196042c08491bd080d14f638788e714a233bc4708b1513c2277c3458c2d17a21ae452187f9185e1bcc60c88570552200a0fec82103fa280429e865d107a27120fec6db0e6607f229ec01d104216ac3998a010d16176c4f189ef091a26644b6858504020dac8e7870b16ca428491680cd138a024c274887b16c22c5444c86950bfa17ec7de853c9043208436d87330cc2196c0fe89c1107b0dac858482190421b6c2d585850e661c3c474889d1b9221a441e8fbd03fa257438788e1162a27ac8828c2d0d2a0ed4100836b2162473c38589bd245a024c015483d904221a42c2870f11be2d7c41e8e1490d300742c285ab0db61ccc4ed89cb10d2277c0fec5eb0fbe07f4692870a90d32564492870f11d2227446f8b5f11c22c54311868b17a248e475383b9109a21a441ec36b107921a642c88df16be238445d84e909da14b41ec82370d7a117c341483d819a470a410c6db0e660d9c60385370f1a217c09d922e8d5f21ec4578e15148603340f282dc8c6319b47fa453d876a00aa29dca450a66295a29bc53b14ba3492267c79506a2396220fd0490e210ff62838bbc87b707e4823421d843a152219fc2411dd10b461b5915a856326bc4e090b511b909c602b903283371ccc74441958ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c01f8132820b0bac8c5889103a207c48c282af0445034e1b691d080b700ec00e810b007e1ccc28e82170116016c494895d13b648544f689cd143a195447088e711be23ac58a88bb19de29443d581391486034c22a810502de1e0c1a78973137a0aac78e86cf05c60c8621a90e8820b195409c85e112ba262449489eb220a1a2c61683b5231e30647a2810081a71b8411090a880b7007401d821700b61ccc01f810b0116034c190851d08aa28744708ab715ce23ac3d588e714a233bc45d8b1511be1954461848d007e022c39d87330bc21ae464b8a431dca04e46bf83d103ca0404082845702de25ac3c189b9244a0d3c17186cf0d1e2212082c01d0e66274490d8b1b0d162f4477381c3244a0ec424091851f022afc202834b020a032a080c8d3056e0ad476081008643007401d821700b61ccc01f810b0116034c32a853d08ae05bc3c1834f06420b8c4b589ba8643115c35c801d12b2249432a871711ce237c47488eb19de29445af87ab0272325c5218d7f03ca0c84193896b13760aac78e86cf086a3a8a193c593032e13a41c580cd05562afc4dd4101856e0ad43c98009100e21ac5e78235060e0402190c1e5003a261449284550e66122c24d84e309ca1c2c8818321133e26ec55f82eb03be03640784321913a065c7178e230f9505be22b801d0e66184c52285770aea1d5c0f08aa1059202942a24101a1ca07b2069c6e10f060db475c90cd0022409c020844714920bb428d405b807e022c08587330642016c3308a57142d016e22a801d13c2274c4b48995126a022c399851d0e1e238447388df11d62adc6778b5f0f560c9c2d8860502de04e402d86130f060d3c0a587950f3e216c3e980d3020233ac74240d38e1e237c5af848d0b26385474e80d301a20f6405c8391001d016e22b854b148a1d4c02d8f2a8c2711dc837853e82df1adc35f8783069e05ba302c45705be0b8c4b189c3210240b48c581df220629e4163416f91d61eac4708ab702de20822d8c4290abe12143478f2d1866311c0589107138505be47587ab032e34440b7432791762c542468969132a24d44ff8b3717a20adc15a83b50f2600243cb885b10d60f648ea8e9d0d7e164c3e143218dc220ec110c36d0f05085e01d810b007e0074099cc8706ca3d041a1886510be04cc09d88c1064206ec6b5414f83be0bdc161413985523b12080cee515ce1bcc378814f19d5011600880bf118100ee09c803b13de088400e89e313aa26644b68939007e188c0858733140204040bc89c50c0a2af422a86d9203a48a4050804505be0b844d9821706963cb43ab8612842f1b6439982c5017a0f8c81c8c21064d028634586bf046a30bc88b8a6c808b1a2c15580a1091a047c51b87c30f5e20242d88843108a2e244078dc1042e1e546ff8045016e30ca2d8c4350b611816155868b06da1e0c35b8c2f118e234445d87ab14da222c4d990530606237208fcdbd15721a52050c5db091a164c0cb838b1086211c68c889d0d2a17ec2fe8e2f1f7a0ed425d802b056e047c06980a0820342c41b6810082df23a444e88df16be164c70a816f0ba500ee01d82218bd6066c09c803f02161ccc68684af044244dc03987e4844317ac00e81ff03b207048d0824282d707e4873403b821600fc399803b05ca0b8c0b5836d05be04040bc8e5513821c3c80e8c2d11c2070c58a82c317a23cb43ab87550762106c243845282032ca40808cf482d70b7c3c186d9238242c416b80dd134900ee00e8139007e042c399851d0e26239c6778881007605ac1b687830d6e252411086050f4d222e06e921e8f4f1c4c47587ab22e6237c5af8a7f02d6238445d87a70cb63f1c773899314da120c7ae82351c691e9e1b6871311ce33bc85887a71382120c78e460586da05ac38988df16be29fc3c186b711ce33bc8588179111627ac30289bc91171c4c4738cef1dca0d4447587ab11d2227447088bb156e2b9c53889c11e3a0a9c44584831d4624547de85e7113d29fe01c80351f062572538c5db244e29b2110c71311ce33bc47088bb130a25644ef82210cb63f1c1a889931dce38241c984831bcd25264e8865b0d1642c49124881803a04e401f862302161ccc22a86d921d60d3c440822102021e9e0bc88c30e2623ac3d5917311c22c5446f88e70f4e24a44f591b9220a26f46168695076a0aac6e081c712911e9e38988eb0f56239c67788e1156e12340a587a7138242d48728fa707160cb419789af032e0bb416280b118d6157c73c86bf1e051e9e38988e1156e23ac3d5814b15ce45cc58a88df0bb630b47e38695122a3dc48f74101a03a00743998b29231604047e181d100ee44dc3d348ff83f24322110c71311d61eac4738cef124a25644ef865b0d1630b40e18f71020226ec1558fdf188e0e2c21a86bf1be9040659481f91f02461417580f102020abc11048818e2623ac3d5917311be2d7c4708ab71396450c4908955139a27448c0921b1b7a052c47f83b51ee201542c9886107b23a7201dc71311d61eac46f8b5f11c22adc47391d1215202fc0088cf5002a004c7d99061091a2b9c7708abf007622042ed8c2d1f8e23046de82ab1b82071c1da834f129310d48d8488b855619841a7835106021e0c1c686b7033a222a3f2c5eb0022004c33287e49257196c7d548ff8e2623ac3d58c2d1ee2238458a865b0d16) (q (ReplayFast.packedGroup 6 0x200c55e8b2f0e2a238458a85fd039623ac3d588e719de01fc01882ab1a86311c35f8ac906412cde91c84bc965f066c72a880305c62af258dc6b9231d02fe4018abd0336395400986590e1e23ac3d5862319ea02fc16e8fef069e0bb48298fc095ab1614631419b840a066a564ccf5017e2f7255cc803157a004c00a8011008202fc326865b0caa418441d85eb0c8d2a9e7cb859b18f92a96223847108192a864f38561142129e627d818f088129c65438441031e14020c1c0b7097d057e17d8c691bc2060c0af4a6f869e329a534c1df0c2e012c2074a61898a0fac0fc86670bd634e40b58f3d1736350479791fc94bf1b046124a5d889a0b2461884d50af9295e6c68fe31c3125ce65c870e929f1054366867e9293197c38a8a5318fd23564c6801d134105260ce81490719233602e857e8b5f0cc42d748c19422162c4fd48b3935e475c72848ab8be647349168077208922964f8855113d1028e47780a31739227e17789571a563c5457281ff22a200644a7489189360dfc2a1854709ea11d430948859c560074271c88509c6276a349c9f50d2627ea442c4e31a9d220662989aa90f708c412e484786661d12410c9d111aa274a3d9c69f0f6520460f080628ff307e454547ed88921c2474847e58aa631ca3e5c851000e0ee23d3c39107ad081e53b86f31832094c1038f108f473f644f147999ae627ec2a689e48eaf19ac39147559e6e031c3ab8f2d0e670f1c26f463797da1302211cc4d0845184e0c785448c0b0f7c1e184088b7f018c56e8d488b73278c7ec84e3097d16c64f289f113f615345bd45ab8bb222e22a2c5b9003a16fa29ec4510af913965218a06899f138c26784be89c7123c24689e8899f35cc2a689fa87ef0fdc4f943bf8e0e1c141ef83be89371c146a281f918190a8615083511d9112562f58cde822b032417d8517207a0452239c48f13f911ae33a82f92059118e1628feb019210d61368062880b1cbc73b43ff803a16a41f28ba687e7176c345910f1609087e0f0861a833733d405f8810826f199c78f410b99de1204623403f86ca1dfa014c6a31ebd007e0f287de803b007400f80910052198c2f5810b03363f2436c8137007e0db41ff41378bd6198c3058a6f0b5500fe00e801f0122087c014866323f617ac01f87330a7e15241f98ecd025a22cc0314029805200fc39981371a3504ce09989d0844319ac61a4137803e0074048866904421dd409b870907ff3dac156c1ff1e2904de1108775043e007c014801d01ea024401f873318f232ec03d82ad20b204dc66342ad8cd20f7c2f8901520490886014803f0441098680d89e4844730c412242218e660882014c2610446007c00e80f50122042c01f8733165e005400980290e122a92130c223043e007c00e8091021600fc39987750cd2182c822870907b631e465d8636805300446638d95002200a42114223803e007407a8091021600fc39987830db229bc00880150026409c3348b9b110e088a10fc03f0e66007c3c2877f06da087c00e801f012200fc3998785165e03d40858011017e004c81385ab0cd2221c32382238e12365210fc01d003e00fc39987850efe0244689836d14dd04ce6a189b8820b0ab47a941019b4e3e6200fc133007e007c0808e3f020a452a099c105026508764f28a1b1a15041601f801f0202041410e87330952295403d810b043e2e4486088aa843f007c1f08100843b12a43998c8708ee47e2082c01d0202007c01f807b0952042c399821d043e022c130822308e611ac5d48a61218203840828fe084472c6c6ca421f807e040400f801d0952042c3998365190e11dc23d853f14c24304522857701c2032c6b0421d8202007c08587331e1a0fb436c8a6121820b4c84e41fd81be386a0b7caa70e1d040601f801f021612a4080816f09521ccc0c68189043a29820b7c03f0216007c25481011ab21b848618da714c2350479e90c48203004461540d39cca40347f240458caa2cd201dd167142e335200fc03b007e0074399804501a60ffc00f40d3807e042c01d80450e66087a022c01d007607f4022849513d90116080816f007e07f404580d3003a00ec08584050e261c3c16f8045086a306c32c807b007e022c3998a1712c644dc385910304463fbc06c89a484470074399822303be0fcc8149184886b1154389848d003a24d44b491df1aca274c3d18c1b05c623dc478887b112e270c5c48e2f18662f4c058921d0ada27fc46983b5056e0ad4004879910c21f643f640458e260b7c21a896308ae011444582d523d60b5a22bc36d219a00445244435942e1c3a202c0d314d204060b7803f03fa034c01d810b0e6614744f8810113ad088e175902d243a1c2452e4101941217842468971127a267445286e1143a1ae432a845511c2239c46f88eb117629443d58b351afe04020fec0d30076042c01f8733044607f2193c5f311dd088e3c68b2f0efe43341b685610ff107f601d803f0e661e344528b2f238d034e01d816f003a00fc28e8925130a25644ed89e51396034c04589e12292088c2b2856714be07f4172821785c6085a0fec3330e2635f40fe869b099e3f42111cae311ee2c243898b4d05ca0b8c4ef8217935226ec0ef8fa517ee02f446640d3803a042c01f87330f1a2cbc069877e82df00ec099c03f08c5016e0ec8f6a8077016c00e810b0076) (ReplayFast.packedGroup 6 0x36606c821b02e601ca63cc34b15b92c1e583871698eb031417682c494bb29743af4c73803a15f2060c0c100e5087e356821e8ee31dfc3b8877c98d311f42a24c678b162c9a408c8110585314630283df091211c46eb4c4d8cde16fa625c479031e0042624c60f09b902ee07e80ff012a02ea5a2c2f51bc213dc5a280309857005c60f8d891f9130966028d0c982f19b41798c078f121c8a2c1c64f0d8645b4378445d8bee160c4e4845d0cba311a602c4ad095601ca5fcc2ef1d26343405f91e5113e3eea5f8c9c9017e27644db84b517e20bbc182872f1d261c2c686911523ca17c444f80a31c72331c8aa8ae4860b0aac0cf89fd1b56173c44b88a110561eac77e88dd060a414a5f8c4b5073e19a4552cdcd0a1a0f940258107154a190a4b5c54d13f90e7e561839f20fa279a1cfc2f9159602fc25a896b1b562b7c1cf496b85f22b2c4f9848d096a19d45fc8091141627f42a6880d136e067c4b585cf140a22643278b8917e212f25fcc0bf15bf373433a8b29216207e4078818d03b60dbc49b829915be19225f8c5d90f0a20641798b89091e12fc1da802717e225d440f80990f2e0ad405f89d897e32e2424784bf016226841db80271a322b1c28c89b7058e02dc0e1887d0f6d20662ec83b5004e31bc2478b330d82207c31987650362240c483882b117633bc77e8ee5013e1e5c40c868b20d229b45d58a72840f193c350820695772aec00a4bef8d823eb23b8c47d1e8215123a5c4b3222911d669f875a884f16d400844258b163292210c74b08420074048878688431d2c2228707084a1084213807b00fa11d400c801b04063fbc16a80e90ee213f4286878697db0bbc7f78079031a44225eec5eb1732186c2278fe694f315447798d62866f283419b8a0e8a03140453c84fc977b186c30c81e1079a018a5d4cd9b18461b8c23d84fc974b129c252807303b2397a5cfc5eb0cca2e425cdc26d03c52e465438440970b199c1fc4b79936e26b455389aa96e7196c4fa4b6f8e7e28425b6c8cb0ded2d96502858b13e92d2e7e5893087073dd42ab8382968f283c4f78aa713f12cee3228d390dc52cbe25884af00e50fe62f5902c80ef30b44fa407587f21922039c07300ee01d40084afd8aae279a564c9e30aae27e255ec59b13f52a561f28d931529223633b888d081d2ae600e89e884bf193412f8ab91f92182c55e836d01c62b9247fc9f50cba26fa459ca030cba271a12fcac911fe2b2455c864d0be222ac2f58abd04be17cc382801d208e0f8c57e8365059a23b4681872300961ddc3c288870f32459c23f8481116619744de89c7137626fc6b18c991b7d22ce501898f11652bf632687830efa2bf438e915105ad2bf63938fe31b492b2655c864d0be222ac2f58abd0e0a0044863836d01c618fc3be82d70e3a3f8c2234abd82f207e447f90c700212ae6326807d00f2424485c854491eb16cc2da83e50c620042265c65b13bd118e1768de087b7123c6cc43a79f1a2a3c7cb431b86d60db41ed801084bf03942f9825f1f320b741b590ad2181097e31f82012181068e41288f0830b01246f780e118ce06140d1419b8eca0a143b4412f86da004206ecd31099641b205fc343017e066c0978245017e005c06e83a71c720c6a097c245017e005c12f831b048a097c47a80dd0686291c02580bf025e029456e82c517621c6c38e857d08921134207431b86861cc4194831b00ba118a45bcb55097d118e03082630afa2ec21d3c245017e005c1a1873116f2018402e857d07e10e766c589bc84bf02fc47a8343094e030c64682c503c21c7469884d8848b02fc47a8785053a2af46288bf91a7a0e720cdc0c30a61057e24b8528817f03741a1825f176202fc0af819b058a34fc065419b82be02fc07a825f17620d0c17c819b1a7e09120cdcbe51a7e06220afc8f50686066c162871d02bd066e12f8bb10d5a0d0c05f80dd0e6238e418d82ef1871057e06e8343148e012c12f8bb111ea1cc41628f790e36076430b860d116e1c2c1d3840a817f097c5d888f5068602fc56e86ab0192118c7bc871d0c2e137a05fc0bf04be2ec428986b311ea0374227844b211a057c025819b0e36103a524c513211902fe12f8bb10686018405f425f91ea1e1406e83430e621d4c55e8f09149234c412f8bc69493088c0db825f116e2ae40b38a49058a17b438d817382e6186255cc8b70196018c1628b79089a1c6c75248f586861cc43ae8ab911ea007455ec57105392ae61a187310eb61d742288041002e29240318f21014a40d2524c05d02ce2de247ac3430e621d6c3ae845100823c241318d3100c6088c0b381b716f122de03b807500e6200a06ec34305f60b1406282c31e6a03d405e818904be06dc06e8be523da09020c4c3430e62062206ec34305f60b1405e80c51e6a03d416187311e2e291c0ec81e115ba29242f683c50c32198c7f780dd027e0c6a41dc9dd186627a2288c32905220fee0db8d6a83370d0c39882c3058a23d45f280c903132bf4432415f86861cc417c912f1ce60b1406180c91e4204fc03c81890482219205fc2ef08c501fe6d2844680830d0c398875b0eba2b74356815d1862076418d403199f214440af80e107f6140a00ac3490eb5004e34589de802300c483080bf107600540088013008217ac33288b68063066c72a8013002a004434585db1572))) (q (ReplayFast.packedGroup 6 0x25b44cc81892106049408e88ab046208d42c483b291571a0c34286bf0d7a3ad20c4ca0f0e5a283400e89f9127225b44cc84170826105429288ab0311235e20b8413082a0622455c415082e08c411a8a3719aa1e4c05a8f7491230824507801d0b1a27e21dfc209141e1cb4506868d003a27e43c0893912da26644f78497077e2b2439f88f711f223c445f8891140e1ae42f0821b12ee46ac40f8dc3082e08dc11a82b70b3a28e244fc2d720e2422483548918412283c3968a0d077e007456489e3113e27e44f784970c9a1c144488c3d07621254215861d0d6a112c28d8a689123227c1048a0f0e5a19348fd88ab141a1a341df801d15921cfc47b8b8913c627e43c082ff0e0e0bb44b18bdd11223bb40f082c523ea02ba455c7070e0a0f0c620489181623dd2104c64d1122193445582090e0a087c2df834b0e5e27e44e2878118ea12c44d94209941a08243c048ab8e0a1096175809a825700f409580ae877f19343838705113e3e741e58b3f0a2a10ac30e902f09ba077c0ec80c9057e012c0398063084a0efc503489f8c9a224650b817905d6126a3c0c9d50e6a1cc4506868d141e1aec39b829d13f11d263c2872d0ef918d6061870a851b18cc80b420780460a32029c053040d16d639d87488b07138c31a44af8e7612ba29bd07d15bd133e25a84ce89f71cec85144a78bb2160a212c6550849129632a8c88884315844b9413d831604f2050c65d0141098632d8ee6843717844a7413f826a3e52061c4a5027d01ce0618072825704ac0394135826a01ca072c0e500e502f605e8072827704ec03940ad815a01ca053c0a700e504fe2538072815702ac0394093812601ca00cc019027d005e00b813e81d3005c074410d93c2272c35c8260820b1d3461c84ad020a16d42d9810d113e0b5c493804b09ea13ec039821b0786101c65583ae843b0b847a141059122368c16b80e717e61e04256892704361c2c396801120e61d3461c8073113e079400e8d8d07ba0f0c1d787990822108430c864d020a1c3c10e88e111ce2b4c5288a430a6d04164f18a07020a283244fc1df03ea03c422b82d691231d3461c84ad00f601f41f083cf2166331c69381df04051d3623180e109ee0db41b5810d21c2140a256c4a1095a3014255874d05b20b5c168900b1d7243847dc850387c2143c281474d980a12840708c388e3f15347074719891e15542198ce08dc727ec2c389f08d5b067c4da463593e227a44ed8bb51ac512c61558ca4895f1e448db4477942245745578a1c884b195c04d89c4884724945c38ae6826304c4039440581820b121ffc66113910fd62468af0811b123404643eb8dfa1cfc1d5c4b70bf50e9616c81bd1fdd05360a681550b9d0c4e0638bf6853b1544212428d8a52149c0a38393147d091617a851908c60d9464e4225909a215c40a87bf14820154539858d0447127c7414181818e06020f9c5131939075e0ce85d2815341f405441d39a1e108a0cac313165502a6048866b186a00743c4805b80b629141a480a903b6449a054c245012219a4054410786921c7c38c8aba81970bbc88a8b9d0e1618d47ff40a98196012c122805b148a06541a481070122007414e872f01521c2c21191e5113e3ffc71c863f110e15220cac05b148a0914048872f0cc617ac35681d71ed61c2a096c663043d041e25784b104460754039405b80b6032e1228dcd012102a612280910cd212a451d810707fd016e12280910e5e016c06584b10032005c00e829d05de04b405180a90cd62244559412d803a2b9453e91211685032e02d824501221cbc2f58e8880b7091404884230e5e032c331812d15ba186c02d870a825b091404880cb0cc6108c20281d311ae091404884050196108c0ca804b00be122463b8245080a032c04881d30cc6108c397919503e60eac0968a631a8107ce20282450122108c06581d30cc600744ab8c2a83a7198c211872f00e63dac73f853f17222a1c1f58544832b091404886630e5e007466f81951ed639fc29f8a870a89065633181d3074a07cc53581951f0e0fd4371828d0449108e2f885f300e5032e12280910e5e1d340658423115611da3a6c05f1a7e4532211c24501221cbc211847780e612bc6ad44238e5e0914048801d0be611da202c24501220074211840500be107406580730e9a22ae17c8a208e9b007412280910846101420e80730be61cbc23bc74d17f1108e122879a880b10144a588ab0845101623b86e31c0201e49168f3a848b091452484051c0533e66788d310d5a3f5a577caef136d33d675c83ed184125ae4b589e699e702c490e4cf18e624192545c1f31515337e2f583e51bae29ac602831299ab105482e44579d72115a429c58b13b916be4fb848f13c1140668389ec88e70d544e740af815e01ca071c77d032233c201ec0e300790c5623989e68627143433483e5147611f4280418983120c4c18b832f06620ad415b8a3e83130d4c1a887c3146e16bc18a82b521e102961a187311ef20ca40528159031101ae23082391036214c03585a11c41331e039801120d60f0c74f47c187ba1f0265ec28f1ad932ee2cd8dae99733a644dc4cb786a20d4c19790a6994b0d5460a8ddb1d9108be00e822e99330db48354c8da1a60902644c64d0cae18840ef89c48a7b1d7429e875a88eb0d2c23a4c7da4122fa20b9c0c51cb5) (q (ReplayFast.packedGroup 6 0x29e4424884d1c5e1efa299c6b91411042635c86691415040e32d870e802b00742fb84b50762196c386832d13b214746918ba30a9629142ba878b002a1c3c81a8dd91fce098c47080b106522adc61985330a6a38e44f9853905ee04240818b030a0622325d1c01d0e1a0cb428e8d2323c12e7e35d8992973b19b45d14b9382661efc3698efe95d30b1c0f08ae9058916662cc859d0f8529765f78c711665167e363859f190515ee69883490af51c962f787248af734c40f082c91a6207842bd8add09aa2e723a9c73119f22e4c69885710ea6078452e82c9173b187c7ad872497271cc467c88d717622b74355878b0192453c6248d8e9723161c7308f8a970f1cd41954b718f321d0a06fcb030a1e037c5cf84fc96a7056447143ef8d8a0fba5a4c0ad181d2d0e14c91ac9657207c65888c90762354c37a4afb8e1623bc7dc80a7212e3fb256fc68d16352b262f880e49577125c2ce80d109d12ace17b8180955f3d243a14a9586b235da0c2c50f180a0612535c2f103090a0e31682830c4d29a61768f34884f16cc2134a638a962b5a52bcc2101ca0b4c2f8864a949316b42d4801092e70bc44b94a2d8e1228b4602497381c20dfa493c4f701c207fc6028b028b4b16947b1492191ee23c45848aab0e262e4c3b448e391c6061c00b48e3a38a061c00c472183aa0b2236ac5cb0b9e10dc5ec466396921b547b745a1981a0b52099c5a106b21da2096c1330cd21c84096866313ae348439f88fb113a238c4e782ef12e61c9a471c01d13b2249c33189d70e4204b4690873f11f6227447b81331b9a269c4e584050a1a238c4e64663924204cc334872105de1c9c391850d0f0a27344ec8973112a2aac7cd412d826617ac09681330cd22d3c09986691492276400e89cf13ae17ac49389cb0e4214344b989cd0392225a202c78918d904b65098663025a0bbc8168c4d12c6012c02f834b18a21012524c1330cc61d8c51fc789175d28ee17781ff05aa29f4511c18d01d11c8639089cb124f42640994721896a153449091b68267288c4e58091139e1534099866f144602444e789cb0bee28ec4d3819f08d227643908899112e2e245698a3f0a1a27342c3872b124d28fe03781328e43288c04889cf1476269c0cf846913b204cc33789730e421e144eb8a3f171223dc64f4a3f944602444e78a3b134e067c4e585cf0b0e27342ea8481026619bc24784bd0762295a234c58b199211a251dca130265288e099851300dd1fb6207840b08da46f424487ed167d260657a890516c231bc2768b7116152086816921d12c61c962f68072826704cc83e87248267274c4dc882102661c944a7c513163920864e98ca313ae2084490c05b139d20864ec858b13a61c944e88821134e41f44a7482193a2274c4ec858b0d821d944828c6f120e33bc484889d1446154c41083d10c9e38245b08725124226044aa880d13724894155911f1d8e2b3435086f9139a3a8c3db8f8b1afe333a511c9d313b21b043278e09124226044aa85cf0b96067c0ce81970906269c675880d0de626e4350911f1d451c964e58091139e1c944ec8a23134e15342c5819f0b9e225455591449033162c2a6848f0c9e2fbc4828b89103212f2511ca230e4a2d12511c72513b2274c04889cb139e27444908955139a166c28c82f5158e1c9c4dc864d228a1b041558905120e24246378cef113a447c91286f90e3e3ef45a94a218b0e155c02c90028e4b02444e789cb0e4a275c2ab89d313a234840b1864f11f223ec677889d12e62b1c69d49738a3214344d38cd113991c964e58091139e27444e987850c9e153434586b905de1c9439185190a1a19d44d389cd244a067c2c38e4b119d255e28b872688d3162c8a2437583f20b721afc46904f61efa099c9d10c9e081415586b906be275c69081331a9a23241968d1916122bec3ea81c3178e27521afc2ab040a1d8c32789211302255439d878513aa1f5417190f711ce23a447581e503d233bc58787ab244a1be470486a109060c841af834f06ea20e416a82dd02a20bb406680f9134d0d7e17182ab21ca0e340b8835e88871434221494f8d8226e432e82ab124225543b28905120e24244858c6f19de22743d5911f244a1be43f290530d42352a4a5d00311f233bc58d492793a2275c2478551097a0ec47ba8921130225543a1873f04b60544344843b00aa186442b85ef0bda0eec5098093000e354474b820691af288c0ec80c2915702dc635408d8e262384569856922160232448ce3d00522f147c786d30ecd1ed67b291890f6920ce1ac8d348fe31b243c0c3570ecd14962cb8f550b9d0efe178850f030908262f885f3123d0626382864d0412283c1df81890a4a1e0454a81788f031c1c382829e8a4b19343838705142e0a7e2838f9c83130efc1048a0f0e5a2834346801d13f21e0449c896d1332278c564848f0e7e23e447888bf104a06245d5829f140e1ae48d5429f93c6123c4128527082a104c20b8529024a048c4cc896d12722eac45f8a0d0d1a193438285250f2e373c3e18249066a0a7c35f87f114da070c6c08a008a4b26644b6893913c6123c32687050bd237946e141898412283c3968a0d0d1a0074564873f11e2209441988f9117e23dc5c489e313f21e0449c896d133222440c485e9046e1a1429288d6831322fc507801d13f21cb4506868d1272) (ReplayFast.packedGroup 6 0x4e4379839310923064112424d941e196c00a89d9014a27f4387854d091e23846708ab708ba12fa123c58d0e3d08be1eb845f08ca149a0d4c5df056a234a052c01513b21e2c50789a1128225d428e822f0e5e31ec50289e70cb61a2c2ed870f1172238447388df162a22ec528917108ba0934495848b110a098405281a90356071c5218a6d0d0a272450586b708220f943188a49048e28ba052c493076a25044ba80a51bf200243fd886b0921098624186bd04c112461da85db0d16283c32d851d134225d47ae91d5142a1a1435f8e63046228dc4db81cd06a63e9a126c3b50cb61c3c4738cef11c222ec55b868b0bb622e415a82b71da200242b1886b1e7e093409c86850d7a3d7222ec3b511d61eac4738cef0d16196c2ed88b9038626844a08975016212e449582b5056e0b241638793065a0b7c1758de3092211748d2449191d61eac58482a31efa0d4435f82350fe502963c984911c7500563c58a0f002a010450240158e6217dc32d834308ea1d6c3ae845100c609b413882631fd60294432832905be31ec1a787111f8e38e4475801505ee1eac6f140158e620bfc196801513ce15c43ae481b8bb61eec3db881b0f2e0e4c4c986850d7e08e248bd071122e0b5a4d2c7891646246c0188a3f0cd2269236bd11f0dae0d5c58648c196ca162c46088ad13ed26960488dab22ce0acc1fb879916ae280c4fd8819141106560ca83e5183e301248dcf8900b600c405f8a130cde1aec48d85eb0bda17bc5a782ef1fde1434066891f09c636ac5bc82c5228a0cb4482890b16c21eac2748ddd1379246e337821f189a0d2c5e3866f043e313402f8a130096076448d8c51169e0bbc5f68fef0a1a3c6a48dc66f043e0764626834b018214c23aac7552005211e2ec8653101e2d846378f331f160f4c067825f0056246a150c89911422d843d58f3315763e2c150900e8f3711242034755a13623da322c0c715d118fe05885308c17067c17080fc860b0bbc51d8afa82130c8c1b18361002100c608488f919de00f418289c900622f2450240318cde182c5d780310f11182e177805b08d719bc603430585f20c1430588e508d617ac048460b860a19c40188305073f1e2466b430585f22b2c05489fd073e2812018c03106090e7e4f9907d073e20344f38a11144226da2c1c2ef17f9042608489e7060a13cc084830514221a344f3803d140a400c5db89fd0a96128c05489c90cba144c26b83b11e32256a279c78915250c164f383050637145c3aa8b1c860b279c1828a0b136e0e7c4e482ab06362e5c50589c90cae00f4170819f169e19bc502868b0de6347c464832d1a3213cc5e3431b80b60e7c02589c913fa161c24b8513017e04b401e89b70cae178468283d105c2067c5a7866f140a1a2c3798d1f1656231c1838d56860b42644f3425f81a2033c51c41098212097c18d8031896a160c1cf8305140a282c4e48657007a00c2182c39f139212d44b58c91142626dc18281908b0712d44b5839f1b9a2fc218dcf531421097e7a98ba2821312d43cd866f140a1a2c25a803d164a284433a8108832302fc0964109896a28143268669006302fc09682ef139225ac18a89fd0bb61a2c4d0894112ea350c46488c51a32370c2fe85851b56070c0188080807b291442386bb02121adc01e89f304be06444f8425f807a291435d89f3003a27a442381090e761a342a88dcd021626ac4de82ef11da2c942c188fd01621eac298832d1bb900f64238bb50e7600f460b803d108e0424085c31b149500f65da88470d76042435b803d13921a3400e89bf0b0e15446e689a5033e173c44b8ad320062c944e08a8f0fbd01fe39a807d00f2151461b403d976a1cec0848a3f176a1cec42381090d6e3734025803d06ca0dac1b6801120d60f8c823825f22ce0b34476872309f6221c3bb88f9021611fa01ec8470d6e042403f87050c8619146f5860b07be07fc01e8ae480ff211c35b81091b9a012c3be878317f21c242f5807f0412479203fc2dd05ae18fc38e807e97f31adc3218deb18962b925daca45108e1aec08486b717462ed40c88dcd0d5a42645f7cdcd136a27943cc85b1113222845c487ab186602c4298832d1bba271c5ecc31b21612ed635d8ba3108e28441cf8dcd176a279c4b58bf0976b42644234ba3803a016c5084a8f8a26436c1e580c3036a2e620c8cd130e921e141b581910e46004416684790c91255e17a895694f317cc2f88073064d211e35d888d108e04243958532908f1ae435d888d003a29e44fb868d151e26c4522819f13da161c24b85cf112e2b4c41588470e8a14a44e9832d022e2bfa547c10916b129e62a886b913ed23d647a8cfc948b04246484833891e36ea31bc513169d14e64198a8f196506062f885f300e505fe58a8ab70c6e17fa084c6bb01c7042429c878516ba14e43c28ac301c5041e068817e81c7038c334866f2465038e29c86b71a261e1439691e7084e038c2fb866905de2c7428981070102078c7fb80e914f9045617d8517022a0602446c6b9141514e633791670cd214cc2b686bb0c9a1ae435e86bf141627fc00e89f70aa2400c45388f71a3231fc0e18669003a27dc33789ff200623f43d588fb113a19d44e182ef178e0b1c196853913da0aac46e89b1048b0914696453985de0b1c0588bc7065a00744fb855112d226542c38497041a)))) (q (q (ReplayFast.packedGroup 6 0xbac339882082df026c0b7921c830b2e0c0c2420f85ca25e4062897d00d2019c0328051009a013c10782190596262210cc219010a02242c885d31ff6225210cc20f018a25f4034806700ca0144042804d0112013c46a843f1312161c2e9889916c23e2c0668b29043110fe10782e512f203144be806900ce0194028804d009e0b2e27b81f9043328744cd420f85ca25e4042808911d222742e9918d0b0a086446a854d0b0e083a10cc085011223a444e85d311ce0b944bc80c512fa08642c88655131225cc4ca421999de1aec7724213921e0744061420f9cea26120cac6590e2103160ca899905c60194033804f00d2013402880c51336196404486b91e4a3c720cac03d032a267410789a10f0a23540328067009e01a40268051018a266c32b8ee5119e2274109894f1309084e04280890a9a1752107c06500ce013c034804d00a203144cd8195133a195c10287630d823b944628aab041e264448d85131d6634244c6420f80ca019c0278069009a0144062899b0d82195c77288c5155623246378b3303ca325478a419580ca019c0278069009a0144062899b0cae06544c4873b00ca019c0278069009a01444cd820f131a235400e8091115a13cc4c8420f810e021404485510b0e1a3446c419585de0194033804f00d2013402880c5133606544d088ad1b1a26420cac76311aa1544177806500ce013c034804d00a203144cd865701123634781869d007a4082062c195041e266406281c3009e0144032806700d20134781865f0595083e027805100ca019c034804d032a3c0c06281c3041e197404380890432203c464803d0d161bd2107c2df1a060b844bc4195887e031433285eb0386081404380830112084c4cc864703ca2a3c4c2891b032a284c3b1898912f223541708dbf191e083a109c6650bd6198404380830c8e190c0f286b70426204c772443f818a070c10283e50d6210fc4cc866105971c3c4738ae1059510fe4c28989010e0214044891b007a1d8c00e88d50a9a161c2e6889911362e24677843f07622d9c24a46b18cca03142f583cb1baa10ac81786b1133223b428982bf09bd1ac66ea8689018a070c04380890cc20b2c40788c90df50b2e1718218849b1e1448d40c5818a26641268979059623443d582e11f620cb45e342cb807a021c04486f71dca1a24345864d1c6e2642126c0c51b9a2662062c04f00a201940338069009a0934781865f018a267416587d512d623a41968b0f058602c4041808505be03fc1768978849b03144ce85eb049a2f7416f86b0849b021c044864d0d1a0932062c2e3059602c4027806900a2019c0268065010602140628f030faa23a44758b0f0f5603fc4bc9085065a3ec2062c5eb0162020c042871311d22c3c07f8979018a2b744b7c6650c350b2e165897905ce25bc4ce82c9065a0d241a58fb110862c2478387171322193450ac5eb0b7d25be165897905ce1c4c4708ad305920cb457c42cb85c61c4c47587ab1f620cb417682ca92d7367c38746b1810e0224330896b121a070c473861b19de1ac24b5c661121a2a6c10c446793f635d44f841e79d8e079c59c846707ad25064b6893914710e5e00e8960872b0e541cb488d8aba2b5a43dc3bb1bbe0f623fdcc051c511ebe27b8be71bc11e6e2a5871f99fe1cfa2e1cf2d05860b2416f80b116ea1c4a248c4830b12172a1ffc7e5019e0a321dec0c30a0e397475b84db125e012c039806307ba1e6a18ac851077509363878aa30df5040e30c842b0d6900565078015049a040c50283bd062a0f2c4f38aa116de23dc5c48b09097a1c4c3878a1d09160b7c171864d1416272424d8d0c862b28145088a0f062a238456987911ac627f4691873f0a962a847b084a30e4a1c2a1deca11141e0ec418a88e115a6358c4fe89a112821cfc55085610ace159477783bd136e215c1728ccd00a90c563898a1d05c6391a081c015049a2844507810311c22b4c6b189fd062a3d5c08188e9161e237c5af88e719de23845698a111542128c2b285670ac2152c1d8865b1342250477789b71d6e1374172819f13e602c47cf80ff0f6e1ebc42880470772311c2e18ea6862b2844507810311c22c5432d85f712dd093600a868d142105be4b185ed0179029646b857b018e137200fc7611faa032456e4015802a27643c58a0f128225d405289fd049a281422e89e712d60c542488f2d003e15f40a1816702de282c2f5871f07623f4c670813707fd1c7e5058a050e3e1a2424a416f8caa28742f086b919c2239c46f88d302de33bc15a82b707223afc6e2471f940a25044ba8a0b1c8e17ac332866105c60aac486861d11ce23a447581c319de22746178c47048e1afc751832f10f5007e7968a0508ba279c3b08689003e19543308e471392185c83d401f8e1e23844738ab719de2b8425f80b1058a0b2416f81c303be27241558b1b185e084450586b7003d1246502894112ea10a435583c9092a282c4468655143a17840b78ce111be234c1c882b5056e371222ec8d7079615ec26e872501922b745768760849b0294507865b049a2e342fb91710762279c507865b13fa1c3c13088e111ce237c474882b11762d7c44e845d0c4612444f98dab1e6648e4753863187b2377c1dc44919cba3adc67e89b70a962b5222eca5119de176c34589a1128225d4505888d142a2cd44058e0914da) (q (ReplayFast.packedGroup 6 0xece019804d07651d3e0198ea28def00cc0268e588deb00cc3ce400980660022358c0330f2519ae01987968c8f00cc52046338066013451b462b806601343e1460b809a00cc3df45d1806601343e444ef806601343dc44af809a1e7a220c04d0f7501560268054887f01343db4397809a1e5217ec04d17890b2e026899e857300cc0268baa830b270c45689c081f712bc39f409b80660ae2041c2d914460b52034cbe913b500e633089bc806f19844dd4035891e15346354033807225b4041895105c600dc01c896d006600d4036895d00d238a44b44035807225b4041895105c63bdc01a408380d225a40fc866d01060f8c1ef809b01f6253417889171dda17cc60640fb807210fa04dc06912d200e44b6837f05be0bc401b408380d225a433681f90c8e307c2f88b29007225b47768082806700e44b6803301070b2c4a64033810600cc4a8895900d225a446f8b5f12e629fa041c03312a2256401c896d00d225a44b988c30e26196c4b2806912d217ac16f809a806700e44b68083152e03ec01c896d0066197c4b2864d12b201a44b48b5f14fe0f9460f80de81f700e44b68083006f03ec4a6403392b200e44b688c3007225b4034896900660b9c493894c806700e44b6871111ce2b8401b803318b902261f285eb1cde199436c86471b4e1102041c03905c625b201cc18516be020c4ae8035806a00e42768f8b0b2202220c2c7dd00d225a43348033006a3734177894d0c1625440858c17017e14da044c39712e9020e034844312d101a6041808900d22c8c4ae4083887e25344b6806912ba020c16f82e3030a2542041c43f129a25b40418975006e00e469489650e26239c52882fd00d2257417884ad077d10fe4b682cb85ca03ee0198035033e2c44389408380d2257407d82cb180a0c140418950860b0bc45c142cb81f601a44ae850f010629ac4a8408385c6020a07dc0fb12a2253417380838cb200dc01c808281f7253460d88e9161e0b9401b8033006a00e469480fb19e62592044c2cb12e202244b6806912ba00dc019830512ca10fc27789510cb2317457088e7121913be034895d060a2594165897103be46143a784ef129a48740588089087e25b4019803501f62c3c4748c1a89df48741758b83180a02f4234c5ed0e1510fe4b682df05ca0b8c4a6895109ee43b4082878a860b02244b6803700720c12165c08912da00dc01c82cb060b1764328862d14a23eba165c73b011225b4034895d05960b944a6874d0f0d0b2e4b282cb12b202244b68469087e0c12234c0891d1d020e0418710887f00744b08557091e02244b6864d0cb225440ef871311c22adc56984bd20f21cfa165c0890e7601a44ae843f011225b401c80371a52259416588e714a2086417ec9510cb20bf221fc96d05ca25342318edd1be10c1638888e714a20bf62f086328597022472740838106239a044c2cb12ea02244b28037115a1b04599897114a202fc4838cd912a90b2e04489650bb201a44ae8037007200743c2896112e2193c80188f718de291431540c58cde3242044c2ef00d236344ae4085820a3912034c035007201a44b08497011202144ba80c50b0e13bc5b0889905961e144b885510c9e195c4b2895105fa314c4a642cb81120b2c3278964859703140448cd70cae2542062c96d0caa0222005c1df00161882044c06912c2125c01b80350072161c277887f14a201c2042c039006a16442768037010901a600e8975006e00e4034808590fe020e5288b0a80d300744ba8591006a00e4276406785de1c1c384830501463fba032c1f921620bac5948c0d04120b12028c64d0c32285a027c07b0211011e55e89f0804301340108ec3008d0136165808311aa10fc4c4806500ce013c034804d00a2266c04280890d622c9a041c469133a10fc4c48083133203144be80850112147435885510ba2226444b8b8915a641f44c28743099e0cb431f446988d2020c4cc80c520fa25f2234c9850106266405f82cb01222634062897d010a15342348a59134110fe062897d0106266417986f4859719ac21f8985018a25f433582cb010a022437a89890d62174c44c8b611c6203341bf46f5818a25f40418acb133119ae062897d01060bcc4cc45cd8cd6042a21fc08311da2662165c083133203144be866b0216268206fcc0507ca037a107c6550d723c9a07ec57b09ba0f3479682c8812b1c9426e408783be0b0a041c083041e0b2c0438085011223a4475889d0f56174c7d8838b065a0d3c5348463130a26246df85cc810703144be820f010602144bc8095132248740588b12812b25e4062897d05d6083c041806900ce01940288085009a013c37a87d71336446c32886f711c2239c4748989162a294458780ff01fa025421f47d7818a25f417581f921622ca43368c0d04120b1c0e18c2c8def083c062808300ce0144042804d223619442ec88e111ce23a458a8a51161e03fc05d80b10f9a1f4c1638805106a070c2ff83b9000e0f4c0f68b388deb25e410780c512fa020c034806700ca0144042804d009e0b2c47088e711d22c545288b0f113a03fc07e80b3019a2ca44cd8651087e26246e486b18b0e17362c888d4887f0194033804f00d2013402880c512fa0334594899b128a244427080d7157e1f5c3ec81e50ffa38cc4258b3907ae001c1c881cd0bfd0b2e10787128433) (ReplayFast.packedGroup 6 0x2b2c096847309c636ac66c8ff104ea240c48382b5056e33bc0bf80531071100683e879900b3016483e89dc841b12842848fdb125e15fa02cc059101a26b202cc05913f602fc17c820d04430884144c7850a6d083617c8289041a01644fd84e114b236aa106c9f700b227ec05f812d041a241456187851b5e00c2106c1c913ea0be41068289959627a2106cc6f16c22e2468c864f0bb224b42468bd3186638546de8a91076a02c405980b701a20b1c14681c310f9016625a81c913ea2b1c28689e909c6016410689f70bb20a246299205113204b41b28b61197e2b92144c64f0d3a067c49685930512226446488f70baa0a9c7b48f3906761d3a144c64f0d3a34645c48a771866070c0588f80841b19d45ec8059958e14344f481c913ea36ac34e80590e7d0726386866f1426083402581c9146a0f2c3f641c985de0722115c42b0c32103c5d086b4839308ac3378ab513d20a240188a13135a277483b87850f3208344df89fb0392327c42088f71bba2e241968c45099d08ae3378ab509c60a2401889dd20ee1e143cc820d137e27ec2eb85eb13ee318434688c7163508363378289006241dc3c289fb158e0be40ef907d0a1a021c4ee89e904560cb42008621058e1a24058820c855f1adc7a7428992361d8c7c4422b83be19c417c822704560a241578bc6923741dc48d867105f2077c7f48086923702fc239891b13d22cc448587ab137e414c50989ac92371d8c674891b094215ec74849718e9e311a143c07d00f215120b3c16706960b120d8c1b103660a1a4b6ce831d2e1f924b5c2350462230a4b4c84f0c65259642e862a92c3015442b495d81ca3fba236c07317da3c6a205c3cb0816103c2368c3b1e623e723bbc12f0eea1ddc23f46458a2e0bec322486390c60bf24acc7bf11890ffe55d83fe92ab34c408840dd81ba030a2d9c5b322ad233603088cc92a307447c0494d86ca287c57f494580e61362322c0c70c8a423c061439d873a27aa4a0c8131a3d245e1e38f2c92032db42e94111818e0bdc28a8049236640fc088465d8cba2402489c82f0c6524460d38072825f0dac09744c98e12132406148ed8af23c12435cc53135d20a66b4828f1af11e8e409838b06fb212c1c6425f846a08dc12f42778e1a27040bc8b06849f1c2c16b878305ba0bac31e8202845f21944e740018caa0004105c5e10d822e3c3b28905120631bc45d862708be25da000c65517c22c145bf8655045e09dc0be862b1012174443586330d8225dc8d5800111ee23e46378b0919de20a438886f3035e082c0f640018e821cfc0aa824f085e147c1cb8001083109de32a86c10ece2ac4481890715a633bc3a0837d0de508be2f086c104ee241c67b8dfd04fe08bc66142778d8233bc52886f304ee20a2378c5ed0bde02f234cc01106c635b230ad0490e3d16e628a84de8b6f365c506452f871e01ca18bc2d905ae079429742a78d8a223a14fc69b0d320bf2111c9ef236a161c00e89f8840f27e445d8a6d14022adc0c489390e621cb45ca89d5141e081c503829f09061214153868915ba1a040a185e70bd2088c154906884471f2411142a793f2375424a89e30f460ec475e429f972a1cb45078207140e22ec5368a0103121d94483890919de227437886891baa1e8c2e5422f8c2a231a111c2fd0f0e191c3b682b71206209c18b420783122bd44828c6f192e0f444838cef120622ec4158d070c461aec3b189f90e0e081c500828b0d162e7c5368e09094e41a420b81af0496088c14f84e109fa141c117429f8ec6188c103828b0e6227540c48d0715ea240c45d86bb140229b40d789f9173e105c345890518de241c67784a7101620ac49c870713de16dc24b82b90a9646cc3d1420783122bd44828c6f192e341c0f286bb0ec60a7c10389c5168e033455f420795ea241463786bb031227bc6bf85e122ee27e424b8909113a241c677890310562d845c487631d8e1b3c15385b711da278c3d185b917a63efc77e8e41040d23b657a8903105624e438385151432152c294852708261f244ea8731194228322dbc9ef127226cc12f8b46853f0f443b187070e0a138411783cb053e141c540867319ba063c2de846f080e2b34025422f95ea240c41589f91272278c3d18efd091e149c5468417013e06c4117800910c1088e2c289390e5e1cc44fc85b713aa13841eb885b0d62088c1cb4129833a065c09482fc91b319ac31548d58c8e0bf240dc60b05f90136026894087ff01341ff4033809a00cc40d4599806601342cc42a1809a0a8212fc033009a097a423c033009a211a36ac033009a1b52467c033009a2e4a1f7c033009a0fba112c033009a0892461c04d006633521afc04d00660d7a3dac04d00661ed2103c033009a081a448c033009a2242035c033009a01aa029c04d00a5212e0198cb68f6701343d948398066013479f4835809a3c42190c0330641034e02680d28d5f0134357452d806614b2146c04d051920860198dc4902700cc0268cea900b00cc87747dd806601347c747d7809a00cc8a047c9806601346e745dd80661772369c033009a1b4a08cc04d006604620abc04d0066055a3e1c04d10711efe019804d1b851eee0198fcc805700cc026802a8f7300cc4bd47b7809a244a3cfc04d1da51e7602689a28f2f01347874795806637e23c9c04d1bfd1e1e02680331ba5))) (q (ReplayFast.packedGroup 6 0x23c406288d281371f2404d40c5891e15847bb88f1104a14a404f852711f6227447b8b8911f2326c48e84bf097a124491c814502da0e4c0c888130f9a1fa4305864701da1afc1a881b08067014c2868033018a00742b084b5158e0bbc5a780810c9a070c31085b480670bd475080c5101a014c326801d00b2123c2b0803d0ada327c34688f711f223c48108d1919de22fc412848516d21bcc85a85fd114e094c61789c32356055c0d5858d0a520ae4090811b0065064624788f711e223ec5c48825113a12fc2948c531f7a025c05c4127960a00c2029c1270062022c0294127896a0bbc565873b134903be1d88c0881db025c0a38126815319e43b240538ac23282023ca6511a619fc34082b5082e104c11888d4805b0a8401689a519d20a84023802d01522692023c9f1008e00b40c88a11007a3eb2023c02d048a2844482890316c222ec23380470d8e117c8a94047848a280c15089e513e200b40c88905171213048d48a11008e03bc484889d120e33bc49e8053072e1a8401e8d43138e15342e787890e521ab2029c24514060a844f289f1005a06444828b89098246a4508804701de2d84233890719de346442d80ed00a60f641da879917a5014e508893d22ba014c52e44c1876e15545e940ef920620ac4828b890ab212fc0a3852881db27c40168191142224145b08f97019a242c3d58907008e0a848d489e5048a280c49e80ed099e26d2076c2fd171214e406788130c6617743648357103e06c441c84c101de03b41c544cf805a091450182f5099e373450444cf94224574327831688d73fb4607440b8da60bf2150c02d1a290916177846b005b0914648802d14260a8412284cf0a2641f4025840a899f00b450989f10542007437186ad13ca16c444c8b8916c20bbc2678e15187202c40668307a43a3fba016c2a11412280c2ec801d00b21d8c49e8307136a18dc28685130dc627c43cc89e5110a1ab4629889917122d8440f82ef099e36f470a802d150a36c405b80ef065a00f48b3864f128118de1228b4e860f09145ac42a19b9a091431b8245088627c4356801d17dd09163348a090cde280c2ec8675138e193400e805905560a8438d824513e2125c01e91671636232446388c511a2346463788bb0f56290c8d581e51e2a251c46985fd069e04b41838ed48a1306d4101424585421c6c3348a090cde280c2ec8675138e19348b38b1b1192234468c87ab0bfa070c5e382c7065a377412289b485432c8c3348b5d0a120a844eb83650ee10a863348b5d141227c44da801d00b2125c3568675138e19bc501893d129e16c444a81a9054114263348a0913e226d400e8059092e1b8c33a89c705c21ab4155866f14061764326893d0e6a00f48b3812d1a0a240458d896d07aa121446488c50352211a1b4c73500f20da46b644ab8bda12ac2e04265902e18ca115c40309bd022e04582650a12016401e868d0456263c6a185db118e2b4c45d8f7b0e7d08ae04586711ae61cec13285090c8a012c3aa864d0cae160c1e585130bd608aa3aac2650a12022c34682ab1b5600f43108d4c8ce30994284808b1b56327c47e87ab01c6284c4d586211bb9099604580590b0e0992308c15b11c5099604580590e7622943088265131e160c3468d6311ee23e45c488bf12ee148c0ef82f920fa276c52782c684cb18442c1808b00b209940e187548c430cb41998531025a0d9457f8b5315c9099604580590b0e18442c185d90bee081404580591b561cec2c2858d0b12099434e864f0eaa23e467788bf054e18ac3ff8bc71f02059431081cd03563682310c73b0492339c8f4834c8c23022c2e68daa8117022c39d801d0f11175e78d891e83e700740f9458381c627b2284c0e31379022e0458bae81c716442c38031003a0162045c0e31b5616140458dab01ea00c42c8873b0a1219a41fb45098e7613ca071c509003a01642c3812d0ec61934337867513d626f434e80e31de914262c284758e6a00fa045c66901150026004901288e71c2426c442b85e2101677682d882e7012417b811102e62aca132c9f113d60fdc8018ab8845325941eb42258d7225dc8d58e090de608944244227844e099411443298b1616146d68e7113b9072619c8ce51af901660e489f500b226fc0c88329080a27ec3c2872d055600f434586f311a211d43d5842b0a7a0cb446e8b5d135910ae20289fb03221e144a74405839227d434e832900b226fc01e8c2f0b06231a194c059039223fa190c68b13e9013e16282c317ca0ca40278e3902b2005c00c80bc832300c40e489f5064227ec45689f703222774200c51308090c860c889dd080202fc190440180b226fc170831b13590c860188473025a01644df82ab039223fc4fa892d080227dc36086d719b2241c4858cef0f56463c37c86a1064110060c8909913b906460c88611032200c405f8b45017e04b44d68059137e0d54829883f1556110c70289f6832336ac4f48031039227d40c889f7080222b44fd440193ee1b0402c89bf039227d432980bf05de4514907831683230bbc6e689ad0cd200c46d587230f1202fc02c89bf025a11cc87f8dae80b341f44ee8059032200c41798acb06fe27a40668c7c8323173402cc9f70802296420080310d8201644518aab19b2064202cc40100621b0483e89dd00b2158c0e489f50c9e176449682f9017e) (q (ReplayFast.packedGroup 6 0x237c036848b13fa3aa4202423b80b227e4036848b047627f4754840511be0da2202caab16be2bdc3b484e913ee0d3c0668d4084770df44708b1500b227e438484b511ae27d45b980770d1609845e881c304760fa601f89f68477239c52888e111761ae459a81e50f5208ec0e0437d80b227e43878a1d0a710da6389805913f20b8c17289bf042626b2190c15b002d0b360c58368829b259c4fa403f859a273c1b2805913f200fc085814d13f608cc38988df16be27a42c2832113ba1e6470a8c63019a487c4d64321859a273c1b290b1137e1d8c691805913f200fc0a689fb04661c4c4708ad3047a27d45f58949065a070c6bd905b15fd0b360a689fb00b227e4119871309d623820a6c72d007e042c14383e9029a0b344e782dd031e312c8448c210c9635b42f891c4859b05341f4805913f20b34396803f02160a1c4f485850c4642c48e7852d06420b5416e89bf1a1a238446f82ed019a312c309866113ea466458a8b5f135a3be427484ed08aa265c7e39113093218c20a6c05913f20b3401f8585125a07e44df840505da26b40cf814d0a5a0aac7d388e911d622743d5837d0ba5053620282ed135a067c0fc89bf03ca01644fc82cd0e7600fc2c2892d0a5a198415588e711d223ac570889d0f56087473d838d17aa05343e1440583fe07e41f4805913f20b34396803f021627a42c282d7019a3be44ee80c31b1e343453c43e980b227e4166803f069e04bc3bc8479184214b447388eb15c21eac30289ad05da0fa40f281f9137e439433082ab065a401c10843e987d21012166c03f00b227e416689bf03f20b942da89ad025e1de423c83e9184210aa166c05905c627e201fc05913f2115c0fc89bf05c6115c0fc89bf03ca00fc4e7805913f21984155852d11ce23ac1908ae10f5643ac108834f059a070c5f190e489d72b4c4fd8ae30f221e6411e869288af01644fc84eb05be08cc17182e50b6a41cc16c845713f626fc4d680e10db21cb41f4842b03a2445418984b289d700fc4e780590a5a0c8487584eb07d317c486683e90c9514b602c871313f113ae01f89cf00b224b447088df11d62b4c5af87ab064243ac1a78605135a13dc17689e905b2033477681a70be630841e884eb091614b46c7879f13f5181602c89f9033e414c1c389bf065a05ac310432191d61eac4738cef00b227e449686b70db21b6c09780112162222c4df89ad1e3a3e9c021c84b1bb900fe02c8735186e0d9401f8c870db2004402182dd030e2bfc1a1878c808701644fc8c870e6a30dc36c801106ca1adc0f281f903fe18e44df8d6d027e19840c382d705be1c5c4738cef15c230bc190805913f2198478e8c5d0902010c302463f80b227e43268655142a27da31bc34300b227e4310d1850bcb070c03b44c18186434426045dd95ea27da2ebc2ed10be38e47bc45b580b227e417190b1137d042608485b18c220caa2aac27f085d14e64fb823d16e510be34086830bce10bc23088630831149602c89f90cb2197c4fb823d13e90fd61fa85a501a5136624587c109c50b060e882c1018613621adcead1439034e1ad860b01a508ce02c89f904660b8c4df42338a7227d40ef805913f2149439d879905be461419682e5135a094c1198fa48a7301644fc85f716e601644fc852510e22772292c05913f205cc17289ac82e714540b9416f8ce605ba112c6110645054e4968153044914362fb873b0d25134e505801d13ed023638988df15e2023440d44cf980a141211ec6650bd6133c1e5823d167e134c56e8d3101921372269c66507962e640ec84cf047a17ac59f902f2046137467d8c4100e5133e3328ba485a70b4c60643af8cca17ac1f28c0501ce03941e18f3b075d1306061894488cf235c07e84d30e4a187a023c82d056e011a112c74f0ba5086e4bb821b082e0892052c3cd01490efe41989e2864f0b7c8168db885eb0e140b8838c854309e41c642538de20b1a122c32d0467193455741ef83de202421f42318826155429341b1877e0c14602419191d2227446f8aab0a4905b628390fc82af064c1ac8c0a819704cc780860a80cf28ec03380ca824319ac43340c58be617c405e832680df2e2c7cb40538b9622042408bdf1d3900ce0198dcd0066014c03780c5021742e421340c580a600cc037810b018a1e0c3828e9a82171b6436d80ed82020042062c12f010333d41f68c0514ae1412037c561193e158447d889d011622042e5848100a623dc019801d00b2123c5c484bd07622d8474e83d10cd2042c812403380a6007402c848f0ac200cc045812100de3d4c47b88f911e223ec5c48b61104a227425f85290b9e2204248809702da345c70a86af136226bc34e880a80df01bc040871d024200cc029801d00b212d461c80c51eee0cb41628a471fde2fb42eb40c58bee014c01981210116007402c848f0ac223dc47888fb1712209444e891d097e12f429385290b9e22040628097085a0e4c68b80ed104217944d84145945212f2040c2ef00a6048425a856115861c8c326866f0102046c0e185b48243146403740ed891e15847bb8c9b11ee23c447d8b89104a227448e84bf097a149c29484912472025c1c9816d0776208442687e90c1603b435f82330f4901be03780530237007431040c5865a022c2b08c531de218fc619406f80de15b4029801d00b200cc045848f1eee) (ReplayFast.packedGroup 6 0xc0f3870f11c22c5446f88eb0f5627f401f89f70b56070c5fb80b120860ed41db88e719de0a9c52884a70bb20bb455b81fd0e020ad415b8ed101b61ac42b182fd0c660aa417a41fd93fa00fc4fb85d905da01dc05d89dd00b227e400181e7084227ec81d870f11ce29444708915105a27a4245817f01c20e9438541e780b227e405c89fc800727f402c89f9000602e632883e880071a7c2ed89fd0176277403b805913f21c3c47088eb0f56000c05c84e309261c04413892d03ce0e1c61381290622273c1b2846283cf0d3c231414b833a158c1c686ed0ba902e600180bb00b227e44ee870f11d61eac46f8b5f11ce29444708ab700ee27f402c89f91b7a24b401f82ed13ee02e44f484f708c607941a7812f21ee0e1c1c28c2708aa065c0ce827b103502e601f89f700b227e46de892d152202e40a5834f05ae0b5406681e51c2a43dc2c286b721d5052e1c28c2702960bf43058f7d04f643da05cc197011e0e1a001c0bb00b227e44ee870f11d61eac474889d11be2d7c4738a5111c22adc03b80eb13fa24b416f823305c627ec4df803f13ee1764001817f097a12fc41683b51b6202641a181b1139e27a40d480db1c5e2a4435887cd0c6602e41a8819d0baa1bb41c4417f8916138c27b80e103ca07d48708a310a09000e4fe805913f200fc4fb85d9046627ec16f80bb13ba1c3c4708827162a237c344892d0a96158c5d889cf0f661fa406d84b70f2a000c2ff40db82fe06a40f3407780b227e405d89dd13fa0cb40a689fb207601dc17189bf007e46148b789f7038607440588651169a16ac05e88e10d12136455b83670ebd01de05d814d00b227e42fb80db03fa096403b41fd80b227e42fb89fb20760cb42a58b730ebe1a2405d89dd0abe158c38988e1162a237c49687c305fa07f40d485df075507f602c89f90e26237c4708b15125a176c2fd81e7876a201206dc0bb13ba01644fc871311c22adc0a689fb065a03ac4fe892d03fa079c2148dbd076e124c26180b90f9a1e540d389dd00b227e438988e1156e130c05884e309162c5426c80db0b8645bc58181c3137e395c4fb41fd91d222744708ab7065a277419881511f7a273c25f883b0b0a122c800850f03fa13f41f0801083cf02ec4ee805913f21c4c46f88e1029a0cb407589fd125a0da41da825b0f8610fc17e885d03ce12e40d488050bb20fa20f3c9dd00b227e438988e714a2238455b85f7125a12fc619883b09161e540d384d9017a036c8b78b03137e27dc82481e684b702ec4ee805913f21c4c4708ab7162a05344fd832d13fa0cbc12c825b06fa02c425f86fd18510df64e782490bee3de48b78be51fee26fc0f1822f11b606e48b189f70db20f8c3254369956e2c5425e84c30dfa124c05c87d3095e096412d8600829b35cc119805913f21c4c4708ad30a1a1cfa05dc05913f217dc11d837d13f608cc1b480bb137e3c1c32f88e1162a2b4c24c80c7099a0cb419989cf029a0b244fb81c303c6395c4668c00899b01644fc823b06fa27ec11980bb137e3c1c4708ad30bee1a4c3a0449980b227e411d837d13f608cc2fb89ad09321a4c6be449984760df44fd805913f208cc05d89bf1e0e23ac3d5819f039223845698b150cbe0da425a892d065a0ccc19d89cf029a27dc2ec8cb50aca1cf421f85ab0bf621440e182c90a5e0ee223cc0c722dd02ee11d837d017627ea0a6c9fd04760df44fd85f70b82327c0a68181180502ee1028233096a01644fc892d02e626b40cf871311c223a44758ad3161e1eac0e48c9f0ace159421f80210fa202ea1b4c5f700b227e45b985f704760df434989fb046601644fc89fd06d21c7c47088e90a962c545698b0f12b61e441d889cf1a46137422b80cd0e160d9461f423b8476030a1bec5db00b227e42fb8b7308f20b8c17289bf135a1334529837c88f301644fc85f713fa2dcc81d8a2711c2239c47488eb162a33bc587889d0f561c2c23c89cf09320bac26689ad033e13ac1618f81065a115c5c5838689d701644fc85f70bc9133618980c70386076c2ff8d311801126602c89f9125a26fc24189ad0626031c17691e289070aac0cf8fa71bba0cb442586fb17fe175223cc03f06863ba457f863717ca3de409e8fc488af02c40638bfb135910ae91c83b888330ec424a420f9e5235b4699828718c904862f0865514561ae410788e111ce121424188bb14a225dc3408c9714860e6420c81af02410a062f089fd0b2a1b2c3b38e0d0d0e261c59a82810732106441787b6880b152c26b879886d301644fc82330e210a8602c89f904661c4a11dc1a700b227e4496848b00da08ec4fd82330e26238446f88e915a622ec5af8b0f0856159c2b282a109d2139c2028741065a0ce417e843f102a1ffc22b879113ea2fd41b480b1018e08e44d684790b76182a23cc45f19161a0a22bcb15125a176c416809d0c8e0e444ad86010a4a07321b4c05913f208ec4fd82330e26238456984050e820cb41b488e719de1c245fa81d9099a1874326803f054e27da202c23b0d1a27ea150c71311c22b4c2c78593080a0a82215c05913f208ec4fd8233177d0a8638988eb0f56238445d85670aca17140e482fd102a182c150873d08560e2c1af8a73085d10ae142855485430a847e844059d9e0ccc57187911fa2159434d8351072e1bda1b4c05913f208ec4fd82330e26))))) (q (q (q (ReplayFast.packedGroup 6 0x273c02c89f905da01dc4df82e3009e3c5c05d89fb011e08ec53480c70a4a0f341968a6309b9023e02c89f9017627ec03b89bf05c6000c49689dd0f320de4389819113d2238446f88e911d6118c5698aab113a1eac1a78adb054a2242027c07705da00fc4e7808f0e620d0c534804e811f01dc4df805913f227d43ea88e115a62c5432f82ed201227ea03bc07703be27d405d8173011d02ee01f89cf00061d8c02c8731068631d4534878b0a7901de176803f139e01dc47b8b09054227ec049c343230901de48780770585023e0a689fa80ef00fc4e7832d06862dc44fd403f800601644fc803f05be0b8c17289bf135a023c03b805913f21c3c326809304a63e92049c05916e627e2047c05913f2077c03b8b730e1d01de3b188df155636bc0d88daa807f01dc02c89f9007e27ec0018355125a023c4ee871311c2237c47488eb03222adc4138aab113a1eac66c8daf012602ec4d682ed021e0674090842902960e14197840a82970d543dd83810fd60e5c1258e6682430bb47968c751021043e1c3838b0baa0cb4197833106be0b1417e80b10866130a05dc355125a02ea049c05913f2000c38988df1556336447587ab11d2227403b819106aa24b404980bb833e304c1c585d5065e0cc413d874e812727d4001876300b227e438988df155636bc6d5858506aa26b407084f701260bb454489f7017307fc4778c0515b202f2049c4f703ca038402c89f9060a2ca460289f716a234a2047c077007e27ec02c89f900060d543b184b50e26237c0c88aab1b5e2cc46d5808f13ea0ca43b1805913f2237c5558daf1b56161466c88eb0f560d54496819f18260e2c197833106be0bf48ac8df6811f01644fc857b02d901de02c89f900060d54579805913f201dc198832f0a960d543b1892d0b0a36ac2c885970b2a171438988e111be23ac58a8aab0f5633641c5827b06be18cc17e8793087a10e44ee808f13ea410c6fb408f80b205b44fc407786aa2a647e78dae807f000c1aa805913f208cc1998fd115e5000e02c89f9125a27f400189f500ee27ec119803f13ee0a8447088e711d223ac5698a51161e1eac0478ae31d9e1e443cc85650d12024c06387250192115c4d68bbd019a067c608864d03920d3c1a8835305fa0b7430585e103ca1b34314409380ee27ec00189f505422384569808f15c61e6411d854b1c15023e00189f500ee27ec4fe82a111c22b4c02c89f9139e348c1b28093135a023c3cc874318c60cb42c28ee915fe321c71c8d6117ea34ca047c9cf012626b44fe83651a46000c4fa807713f60a844708ad300b227e411d870b011e1c9426e8d610a961d0c631832d0b0a4004665409393fa0d9400189f500ee27ec15088e9161e2384569823302fe0bb4196834105ae1d0c066854b0f32115c11d8fa0811f1c94307878e80ef000c4fa8077139e02e4796808f012a02ec02c89f901b626b40cf82e501261c4a04ac7090af60f3404a40db8bde17ac3788eed05da0c1a049c05913f2277447587ab11d222744738a51000627d403b89cf017202ec04785ef012617ac4fb8f2d08520d241a5832d125a0e341c382790c7e0aa40908c97021e052c3cb408f800627d403b89cf01723cb4355832d207627f402c89f901b626b4172819f0a5a23ac3d583870e160d3c46b808f137e077c78f82eb01e22f6a06dc9fd000627d481d8077139e02e405d8f2d014a00fc176870b095a12cc05580bd060d02ee79686ab065a01644fc85ed078a187c30c81c303be0aec32689bf05c61c4447388eb15c21eac15590e5153a084205cc05913f227f481d80b9135a053c4df8661017627a402c89f9029e26fc1718a6905da31d44ee82c515ba02c43af854b0c0d02ee4fe903b01721d344d640b9811e2c044df408f80b227e417286610e2e23ac3d588e9113a239c677819f00b227e44968fa71bba0d3c42585d3055e3c7203bc00313ea27f402c89f906861d4c01f836515fe05fc4fb8e39135a195450e921d17ea3de447389bf03862b8410e81e505ba2534007c4ab2389000e00780bb00b227e400189ad1836238456989fb0f32327a007c0bb13ba01644fc8003135a306c47587ab11d2227458788e714a2067c17289fd125a003c19683431e5a0e341c389cf085209e41a78353007e27dc32885d91bba0aa44df82eb05ae0b5406681e501f218b40a980b70f2d003e4fe805913f202e434580bb13ba01644fc8003135a306c47587ab11d22c3c4738cef11c22c540cf82e5125a01dc0e18bd5059202c407c80cd001e17ec1db83b5011e122c271848d096e265c2c2845b02f628bc2d389f711260a9c2e8408f905a31ac0d6809d0ac600ac41a400f8dfa17e4007407780b230b44fc400380b227e405d89dd13fa01dc00181e70e1e108447088e711d627ec67787ab011e273c1a180db03fa0bdc4df805913f224b41558c2f188e43941c682f5050a0d3c0ce822f0e9e08b40e587ee83fb01644fc85f70bca0b0a0bfc2ed06ca31d457f88e305ad036e02c89f905be0b0c0e1803f0b5627da047c0770176277402c89f90006079c38788eb0f56237c5af88e714a233bc4708ab7162a27f4496803f13ee176482185ab094e0a9c1db83b503862fdc05880db05c626fc0d8817f13d220ec0d4882d0ac620d415b82a90d621bec31985c9011e0e2206dc92d00b227e405d89dd00ee) (q (ReplayFast.packedGroup 6 0x203417d8eb116ba005c0488003007a00cc01687850062162c5a2814d160a07944828a7d1e2a2d84066834f1c620e7201ec0530122000c02c82fb0a321c9c326880d1d622d7401e8017025a04344ef801313761e14018858b195d016e00e800280b3014c02c866f00b60bbc5d788e501220934033405b80b219bc02982f920fa2b0c04381df01223fa4033405980a601644d889ff126a15b400b812d05de016c83e8acb012227842d78583000615346298895007a1a2c3df405b80a627fc02989c3007a053c5e5405980a615b400b812d00b6000c04584b500661534247802d007a0bbc0718059024e028c0d38bbb1e2a020c1a7818d02d22ad41b7803104e6162c8a28275120a240c15b8c1d1a3220ac5b48efd0a4e048c1cc845f11b1038e1778033005a000c029801715862b2c3c28dab0062054c8a2405b80a60074048805b1a29022e029856d002e04b428e82ef01c605ec2898b1d169e19340c38785005a459c2a8811b0e8a23dc47888fd1a3220943d58b4b056217f42fd81c307620b1c5e380c911520d3449f820d0492122c061808b0a52149c0d38393085a1f220c3c03d05de1474029856d002e00c42c59145120a31bc314862703ca0f4453e8f1522aa06342de907f01d2061a0bdc0531352277c4dd803d0d16350c0a7cc5f029d038e177851d00a6005c096907d15862b2c4ef80670f0a276c6db80311ade2a9c4c083551fe203343128bac80cf005c096802d0f3200cc1998ae311fa1eac0338acb1449019e0198017025a2b8c47d889d1352067c04585ce80a7110c071870d00a6043c3c28dcb1b9a1c34029810f01c61e14396817b00cd0726340896b0cfd019e1778baf19c6019a029c05302f626f40718017025a1d8c1aa8dcd1356016c8298dab107e2aac01e876a82f7038c00b82f90441038e221802d0066014c84c89da80a7005c096909903ae014c016879900660ccc57188fd0f5637340e485cd1449014e84c8dcd03ae000c00b812d0cd2014c4d482ef175e1e140188537096226ea029c6691b9a005c0298fe300960a24391405383ae000c3348dcd0e1a014c395810e80a719a407184e102f600f402941d7803a016c0e4d099182e26920c3c8ef08da3fba08ac9570a2e005c08a80c7062614c4815822a82d30bbc3c28dfa829f0aac00b812d0e1a414c46e834f06aa0cb41998f15021e2f1c0168509052e1d2205fc2650471005e177801700b607cc05f40f580ba056c19f401781ea0d9439a80bf029e005c0b48749039234c423e82cd068a1b7c4014169802e053c07a83650e6a23340c381691e2a2b944718cbd170d061e1b28ee915fe05744718c8c829f03d439a8365017e005c31a814f030e03941d18fda830f030c0c391c50b020e8c86541878e6a083c5c3414f81ea0d94572401781ea1cd41b2814f030e0b741688d690f8a056c09e8016830f03d41b28f1502db1cd40dd8d690c222e1a0a7c0f506ca0ab207ac0f5029d05360938031007a2c148928501120e29746778bca824f19744ff8657138103d607a814d0e7600c4460800300621a3484a89030eca21d40018551176e23c45558126829b1cec27980be81eb1cec20080bf82da02fc0168033137603d40eb83650f32053404580f509c600cc39a80030d1a35c447c88f119de209458d852913c2045c03f81871ad90536019816d137603d4001868d1ae223e46778b1b0299075e05f80f5006200b4019879910a6075a0a6c14d13c1075e650803083931e1423a418781ea1d2a029c0530a9a22020bdc895155600f43b2416d817e00b4019816d13be1a7407a82f30f321cfc47b8b6118de05ec3c48757056505ee016803302da277c1b28a4b13c2176432782f306ca0b5c0668a4b13c2251c0f291ed01ea000c31486b7190e109c7c589da82db00b401980f500060bcc386816d0f321d0c47b8b6102f6043c1b28ce905ae21bc4ed417b8ec60e7a0b6c32d148d054e4828909113a00c42a6858b05e6203433a8ab50b9e220468b8819135d053e05f802c80a715347d6890512122e245b0889d17a60ec4029414d8cd233a4552414b825a2752027c725009d043e0188a0e81fb105c20988d4811f1afc44740778b96075c88982fc80b30b645dd8fee809f137407e83cd0c2e453201fc70b0be617c409f80e51c4a0b72001c05913f2013c4d682e5152e013c4d6819f00b227e41728003125a2aac54a807706ae00fc4fd871311c223a44758b0915a622743d58b190392182c04780bb9a6e39ec17e403f955601dc1a7804f007e273c42f814b021e16041a7803f139e217c11783430e62013c05d82dd05d635a41478203029a38e40c0823b0e1505363988d610481043e03b834f007e273c42f822f06861cc4001804f01760bac0878f79036e2f946028d0d0bb9043e1a187311c723f146bd810e82972aac03b834f007e273c42f822f06861cc4001804f0ec616146d580bb05d6052c0878f78829726fc6d5822d14ca29ec555805913f206dc5f28c051a1a27dc32c8280821f38e47e2823b07f902ee16282d71c72061c7e2407780062a5402789ad007e1da43b380bb00ee27ea05dc19f00b227e41728003125a1c4c7e8892111d223ac19c889d0f560e2c13d808f8fae310c8ed4077833e01644fc82e50e761c4c47488eb113a1eac1c5838706be095441b833d02aa1ba42ea404f807e) (ReplayFast.packedGroup 6 0x36e2f680da867f14742bf433d8a3a1ce219bc51d0b790cae28e857c8653147425941418a3a0502001c54700050c8629f8002863f150c001413b8276000a098c13100050c6e2b78002860b15cc00142fb8aee000a17cc53500050bd62b8800285e7107400142ef8aea000a166c5ad00050b1e2d48002855f106c00142ad965e000a152c4a900050a86251800285171cbc00142898e6e000a142c5f3175107f639781fc850311dc09f403b8e7600ea13dc6090295097e91b8bb8842b085412f41078b3a041a022c045027d05fe886813e803b00740bf4231891e08c213cc3910c6109d617687ae83e70d0c0f94027804e20e2139c025106909960308eea84b7009c41042558e1e04fa129c66d17b109362f58a7884971cd4906416f85ee05ba01cc039026909062f98a8a8477108c0a94239899604b209bc5eb026d08ce8f9813e845f286c096404980920892115c541000508963368224844f1524001422583f22e7411389371a89088e35d81091905088635d811b022a2bd47348a6c842317b42f780e4841f1954314420d8236056432b81be840f04fc52f8a08802f005c7134203802e0efa100c017044507f600b8206809b005c0264051802e01420fdc0171d0d07ce00b87528313005c0c441e7802e12920ebc017066d06fe00b84e48077005c01d4179802e05e20ddc017146506de00b8cec8347005c76f418d802e448a0c3c017051505ee00b918082db005c8754169802e2e520acc0171389054e00b8938829f005c3c5414d802e146a09fc017141904d600b89ee825b005c4f14127802e26ca08dc017140d045600b8a00821b005c33b4109802e285a080ca950336182a07ac48d0ac21d0c64d88f711e2067c0cb8b8916c22aac57884bf09d239240cd86ae81d30cec0ce8c9a81c736cc24b809d1c821c0c4118528815b39ac2ea409b941215448bd4087802e27144d982e1010d01e600b801d141a27546d4807903462b8a048c427180a24ec3c1408b9d4e00aa043c017141a275456889b2805b00b42854079802e007400189ef092e088c5068da90a4d016600b8c6f16121c442724019810e0d9439a801d00b201e404582dd05a20a3c100832306562d240ad80188117016403e83650e6a0074084828f052608fc4a38c8705be161404580e501c2301438584f5074602442028bbf2321024600b808700b2007439a807d06ca04240458293190e03842c28003141a42fc4d98da9212a3152045c059003a1cd403e836502120a4c08a40598e6a0d940568325065a016400e809101c606fc385822d02da021c045809b0d6e321c21391ce811700741b280590e6a02440b68947015a0c9419682df01c606fc385808b019a021c00182ed09f2321c074801101ce12cc0368d871406271c3ea88df16be3e2a074c017009601ec828847b08e203a433b84f1081902b600e836500b21cd404880e3036e238c02f8159229d026e00b8a0d20ae2802045c01706ca21e417884f9011502466b6810d0449016604383650e6a007416e805903f207c46b6813d169203d400c405986ca0b7439a80910e1606f4101863d00b1024600b836505ae0b7c16e81e5010e1cd400e80030122080c2b681bb1ad2026c195832d0316321c35b80ad1402281c4e285b70ca622c447b40ad8ada107c82488e111ce2b4c52886291ae22822048c01706ca1cd400e8d411ada030c056809104820c8c0ad8019059a022a048c36505ae1cd402e82ed1fda3582043c3650e6a024416e80871ad23ba457f828f1af20fec08082030bd6170430f83a101590406048836505d60b5a043c36501220b7439a808703760a3c18f8d6c810f0d9404882d7020209bc35a844f010e049c15d8b98810f005c1b281010d120cb404882d705be021c3a082eb11f2361c6778a0715be2712080c0910202046c093c36505ba18e402c411b802e02441b2810117b61cd419582dd003a04f404d820300fa48c2080c36501220b5c17583650e6a0cac04882dd0202046c093813d17e61514643412786ca024416e811b0e6a0cac6a085eb0402186400883c30269046e1b28735003a01ec03e809b04061b642f58a87190d04061b2873506560b7400e81010136046c03e8f0d0405040639a813d0202293208dc01706ca1cd49184115850e321a048c3650e6a007404885b10645024604883650e6a00740868293190e0a1c25580e4821b35b4120805d11c502461b28735003a038c11f809081c743e404d40a395fe38e45fa4091802e022c1b2818f084e31a402c4087810e019c7c84087810e0d9439a80910146038c6b68293170d038e00e88e300ba056c6998ee88147005c35b8a0d06ca0b7416b81e517e60b7c36c8a091ea20112048c08706ca1cd400e809101370c8c190832a8123005c0438293002211f4045c78d08e9021e00b873500f6022c0c78087190d022e1b2873505ba022c64390d9031606ec5c3408b802e0d9416b82df05ba079450687350d6e022c09f81f11a82271c504865915d5022e00b807b0e6a006c16680878f1a471a033c0170f19016600b81fa80a70b944db403d897a12fc05b883880670074001882b0a4e14a458a80310ada41244168b1f013e105c209809a8063005c49c89d5024a047407e402d9cba113423c890f21da0d048154015802e005200fc57b003d005e02c80170636045200bc05900a6))) (q (ReplayFast.packedGroup 6 0xd9442f42cb80b6027c0938701015a04540a9813504020ba4096828d0a9a314c058809911322e245b08c6f243a02445e98abb09ce056408d8ea707aa0b2c10642e9824e080417483238e5a235c2bd804f0e150ba602d819f027e154464d833305d1027e0568115013e04b406080a5814a0482080cc051bdd027e34481010d1a04fc04f854b0a9a0c1e145814f0eb1027e056868d027e0404087809f06461a44183436b854a3432191c7010dfe02b408a8429086e10c421d84bd10da2adc5558a65112e172c0b4858b054a343408d801715123364343834f029608b48338322860f04fc08786ff022a1a240a780a78082029c0a542e98032052a080c74d013f1c0405681150d1204d41008101027e0dac087805b0a9a027c5c48b61097e12f427480b1076203340fb82ed01220c1a04fc05b0a9a03ac38081531086222444c85290a4e091c04f867b0cfa105c20a839f029600c415a830b0122095c613804d0d62046c3f9883103d20ba21cfc34300390dae08080ad0ec604fc08a837d026a0dac3b1813f0dfe1a240a586910703053c053437d829e01021b5c437087a10ec4998b5517a50a7e348868f05f90406100813502a603a414f837d0296158439d801905da043c1b587470da204021bec6ff24090dae38086ff18c2240a17ccd0d08d22572166c41106410aee09d82f908d10ac61a1886510be38e416282c905d62f9214bc58b1d190a4e16682c700210a36247854d116e314a05cc2ed08c60a1427b80e11a5602e20c1c563030509de2c28201054a1c2c88a85f101ca28ba053c0a70e02054c1468f2d0eb2152c177858b04ed029e380815302d20a2c6d7854d014d0a3638081530eb61d840b4828b0a9609de6d780a7814e240a126c3212392000a0e8cd3d18b23aac18f4167868629a2095c19d032e206a056c5f7057500c60a582b50061029e41580a7082e149a053c82b105a3bf415a87c880bb0244021805b0212437c05380ad11ce237c474805d14a22d7c587889d05be24643458f331f16161c084856d246627fc4d78d7f0d221a3c1ea83fe815b1c3c15d40a785760424176870f00bb04242b6805b11ce237c5288b5f1f16033416c81e50d1648cc900404380261cb48b3401381220424009836b050a42848b3805d0d6e0a5c149908b10ca0b7c15d868b126226bc4e889c10e2e3e9c47388eb19de1eac0218f1c80bb459c1b590a10f06161414282bb1b720424344871711d223ac44e87ab00ba1d7c2a5868b10d50176196868b0561004e0489167084e016c02e86e108aa029c8ab868b02120aec38788e1162a2c7c474889d11ce294455b8013091e15b44ff89af0d221a3c64b8dbb0a9a091c7688ce1016e02641c8828c80bb109c3c1812f00ba029e070850280bb109c3c1812f0d1201740538f2d0696455c2138783025e02b48c98950815b109c602870b0bea0ea41d6848708fd029e175875f230a0b140b381d103b63014698846a80bb1e0c097834f057615b4084868900b604340258db922ae0f84009870f110e123c47488eb08fe3ea444e87ab0902121c613914d0a9631cc0568ce118d6050c02e8c310132078c0d380268123024439680a700f601f41be40a781221cb48b380910e0e1c14344812b0db60044332849507860f2430d81d9014d04ae04887050e0e04ac0d1c6650c8504ae09580110cca37aa095c6890cca12543ef83df0792186c0ff80a783c2029a060c68d027d029e03180c10255020609786d902160202048c2530d16029c126812f0db20d3c311838113820b8c7d389af018a024413b832d14d2068a1c0c0a7025e1b641b58c98849b04bc36c836d06d61a2c8358114814f029c12682bb8d160452126c0a701da0e04344839f049a17cc0ff911505aa473c06e8f0b0ebe2ec415d9075038109361c080a7073e03b4858805b0186363c2f880c5049a060416f90df092e05e438b88e9161e246447587ab113a237c5af88e719de238441580c30b0e3e2c06680af022e05e439d868b0d221a3c29489af13820ac42a984830f850e7e076839e8347004c3b188850346016a1cfc763110a42c4311805b0026068e2a6801302f21c3c474889d11be2d7c470882b156e068c25f90df0727161c5c88db31e662dec6df8ea7032e0352053c0a705da222c44f40a787021a240768d0d11ae016c194848b092a0f241d883a1229a3cb4053854b058a0b7c1c98127026a04b41008c5717a50e4e38988e1156e12f44d48cc113b50e2e7c589aa8703019c1c0877f0efa42c407691670db231a468686131116473c6a0804b0c721904061814d088d0e0653a812f06da0df636c906b22cd02ae04180ab05b102461b5812f07da33d4048864a818b17cc2f882ed1dda0dfc06240ed82163c343c18f0b01d9035622c849707b221843ed80d51c8214a21b7c3e5183e1fea118c54f04610026186841708260022186c8bb10561c0437f8685061a14aa03bc6c50d8619441f7860b109e10ac82186a10dca01da0f5c3d710b6218435881eb0ba1011e470804711bd0da63d8870e8463154c40940978bd2179c55b882b18662f4c1188efd012e096a1b3c42701ce039427e83e7002103162f580c486bf17cc0ff85a0852b1bcc21b86f8850b13dc14a846284bf0a1436e40e98ace03a20c9c23304bd041e0c98106868b01841f842d3859e0b4a000c68d0001) (q (ReplayFast.packedGroup 6 0x174c2408453082204d40b380cd1652046c09380830e1601cc145838f000e2a1410a86848223059c6c740a5814a049c1708159243a077c5808725019236747964017802e056417081270626031c534851504d63cb46988732802f0b7c07b810f242234c4088816703e6032403188ed026a020c039801705e60a2c12681fd829e46ea07bd2111a62094c084816703e6032403188ed242234c40b381f30162094c08d805b0222049c102813504023e2c0cf887f11062d8467787e711321f9473d80f700421ae409c41f3858a245c26e41678942030c109808383e2020a00bc4e1154e0e9c1a7835502961cc41a18167064a2194161858117ca2ca400b41cf82fa3d1a073c8ed0a0e128427f84fd07ba247c07381cf1e5a4612073c507094213fc27e83dd123e33f408488ed0b6607cc08a80070236056435c8c2f0556231c46888bb0f56031c79680e714da049c125905311ba0c0c0a541f399fa043428384a109fe13f41ee891f07a215b408488ed0b66122439680c71e5a250c02582df059e103c021878307621adc38888e111ce2c5452885fb0c4e27fa0f6c2f505421d8c2c2814f05161d643ae826f06420c7c52d920283d329c427e41e7800e043c08d801715ea178459a89870cc619fc8d5859704fa0e6411441d782a204fa0dbd04f00e505b62ab83da82af17ec30185df04b209ca0a8c48f0e1e15345d941479016086a0a1c5071d6e39741f28cfd0096101c224846f091104a646f8aab11ce33bc47088bb162a12d435d8767160a16140be8cfd2256176c34585fb173e29b422d884904fe25a208cc6570caa0562080c34f19ed03b62a8871e815b3504267409f8fba1d9a049c2ed1e2d00c647b89050125001e05681150062043c346813f0646001a017c50f01c2040428182d10dc204bc0b640078062043c056802f00b6027c08d85e10d221a3c07684e1025a1a2410188af0bc2123c40f88bd0e06208c469886d0a9a1ae40a9877b097e035c2c68589023200140038417072214ac343862f028e09f41d94119876204541dd884d10b20f5c0f38c9681af123c2938efd082e035a076c12d0a9a123c08d8153026a08040db877b0bc622244698efd10da12fc06bc3bb028e2582060c5271d2e173a054c2ed12c609d2040c08101d9027e0188091021d00c605681150d12027c2f5803103b225ba018c0ad013e1a2408a85eb006207844b74031815a00bc018812d013e03040a58119022a17ac0a9868d0d7604fc348868f01ae02a4612828b091e04a444b890309221db43c38665028616fa094c28b02a620ac15c81fc81531a2420c8135091a2f4c054886c82331d8c344854b0ac21534183813e818302b408a87630d1a0df409f40a9955602a446940a783f22cea04fc031005e02b408a8689014e027c0608763029e02fa04fc14b015a04540178031013e029c102811b0bc2005c096815319b20d5448289031216385c40f88270f56124c0a8830f062208d412882370d1e1ac433581290232201c1c4859503da1bac6834151865a2c02053c11b052e04b204fc11b006204b401780ad022a027c0a580a7052e0a94144870b14aa17b4108895d0276054418f82c7052606ec86a4151854a0a2452a870b0bda04ec10880af057a0a94144870b14aa0aec148869905260f841e740bf851233c43ad82ef20cd029e09a82011d15027e0178031025a005c056809f02b2045405382ed024e33641aa90fe814f046c05385e102a224146af8af504020a9405f4151836e207c24580bf94aa0be2053c1691d1a0a2a04fc2ff002e1d8c018812d027e15840eb408584fe02fa018c68d027e02b408a8763029e1172017c0ad013e049c018810f010a05640538151022a00bc1aa8156805f04540178157829607cc060402f85c20454017813f11ae43fc5448769023605a46864151814e027c093808502b200c408780ad022a05440a5835520a620fc5558a8902ad05460568115013e152c21e80a7024e02140ac82e100621c040a981f3027e1a6c39e85510ace0a2417e815102af08f408d4151821e067c605815706ae182c5b18135179a1c942838472814f04b4018810f0dfe02b408a86890d1a053c09f86910d1e029a09bcc570979035e100816918490216346808481271f745444085815a0454344813f010a077c46b857b230a119c84f8f2c810f04ec0574085813e04b4056813f0062043c093819f0dfe0454344813703be005c049814b06aa33648c2890b065a3cb43d583890852095c1c0405983e60d0c16282c31c721442018c05b013e02b408a80310b1a16240428059010e0c8c09f408780b61c0439d8551010d0166042805b006216242c682cb013e049c380812d0a9a016439d80878032021c0a582b7056a2b8c1a8830b009a23c420b88250a550166048811b00b615340ac82e109c2067c38081530d221a3c02c81e90c1613bc14f87d9016e12fc43b87e701f2027406b40598236056432b82e10e02054c1068059115e210c55b90531bba12fc18081510f850216165809f015a0454174811503be0bac04242e986460302018c2cb00621284056811505d2487434687251b1e04fa174c05b0d12128428383cb1d6e07dc497857b077a018419f403180b6027c093819f0e0202b408a812d051a153462980b1112e228441587ab243a3bf42938159022e0b8467280310032) (ReplayFast.packedGroup 6 0x22e47da89ae8043007c191801b058a0bac0bc82c903860174396804f002e1d743af834517361acc7fb81b90e2e113c38588e709be01b467780330ada22e4010403382f21c5c46f8b5f00b6248c3ba886f1a81006e00f8323003634c42bc80dd09aa134401940558bfa17ec0e6880110aa2124293849f093a1bd2019d1831b1e012c0c081768037007c191872d0eba1d7c073801f0e5a1d7c3448323009e005c0d280ab0ada042438b88e111ce2c5467780c90096043401085fb00360ec42638f3080432704919918f13fd006e344804f003e0c8c39681a5015615b408480170e2e238458a85fb076222e46c788e7021a012c46f8b5f00b6006c359844b0812313c1e880731e66069c4de81cb0041006e084871711ce33bc08688eb0f5623a444e8b0f11be2d7c47080b10492006c48880218ada042458a85fb169633bc45d882b00b612d40108055006627b490a918e8067016c24b8587006501566778147138500862a7855300aa215c42483b9242e0e44799401b80c20924025805b0036313c24084891b2201ec03e846f033e3c6c12785d501fe0d3c2a7855320a60082064c72d0ebe0694055875d05d648440db81110d663b5c1d4818f08961dda055c1810e16030c00d81ff01560afc0e0826304860a1c41e401f94d2032409182f51a62037400f850709b60f0416481d501ca2a0427f80af07c2062c19b401f824634c417a854b0192007c0278017230603dc38988e111be20ac555811701e5048e064801f029e1d743b087071a7e137416483c70869000e0018d3d063d0326064815f11da018c00f812309aa460c0258507029205de0868e948293141c25083e50286060433681e88247007c064815f11da018c28384a1009e005c0a484c10246075412f817707ca30820bbc0150b16088a0afc01f02be0bd4698857901ba13542689183009605da07bca05136e272407b8ac082ef013c00b801502f23a5438b810d11be0604555870b0e6203ca00fc14f003d057e0a4804f002e053c00a875d051603cc4828b090e2e19340bc806502110526398822882470a2c150824d03a2135a08bc73104ca358408b834f158a27cc0af80f78b0e162c4f940f39f36030674c89cc814b28149098a0a809f054c00b8007009e152c17a8d310af203742bd82490692460c5348159024e067c0bc82ab014a1cb46c780d1026a080424b85cf0182225c44d88a1105633bc3d58529011e414c0bb81491185034653491830096141c2d980810912043474a8c4f09aa1c842fa40a5800e013c69883490af6460c0bc815905560bd4087858b20d1025679688d70d560f3404a8aed09b9013e02780c714d203cc796404f800e054c00b8127033e029419683431e5a052c02788ed021e04d4100805b0646125c08a896d01ee05640bc80a11bba07b4422883f03de37043a7812301a21f1a07bc017024e02941a1804f021e0c8c02d8f2d0296001c1758253037e03da052c127033e001c0a98017014a016c39683230eba1d7c08a80e7026a080424b81a5029625b40de815902f202840f180b103da07bc8298843108a1f846e080f901a21d3a0f7c35310961d3c6ee8dc1108907b62e988cb188d078e05082ab02f21cb43ae875f01ce067c1a282c90d66078c0e18ff708520f1c0d384dd03da414c4218845101e33bc6e0821d163607ba0f6c34f239e1e0c35b8d1f109624020dec0a506461cb43ae875f01ce0804175921102ce094c16280f7036e1acc06681f0834b253477483651051039e39688ed0b662f3428386b3025e11cc260826304d2039c0de87730536109a052c007021e053c35d801f0eba04540fd873102d206240a5876b195e24140ac8d19198a4612027c14b065a1aec609883f15561dac2c581ec802f12d416f8017014a017c2bc82151b720694102816704361cb46c7804f04a207cc041818100e6063c1b68f1b05b207941728109135e18ec4a98b4c831f0b5c78d8f41031e1e0a128c8ed0149086e052825111da086a128c0a50af207f639881fc8453053c3ae421b85be005c10a8db9014a15e40b381f30496086402f81a5096a08a41a782d700be0334680821b051609341578613063d092e6a2837f030219b416942299b72081417289b7135626bc31d85910ca2446210dc2e5134e26ac4db8355074d08560528579041b031c079420385c62722079c3c70b71029600b82df1e5a29a416282c30192018c0ed8db8802f029416f8017019a03cc1898a6904d6080c7fb82d8840703cc534831304d62552079c2df024e0b840ac921101e63cb403180c9058903ce16f812705c205640b392111a6207cc16f812705c205640b392111a62029400b80cd165203cc0db88ed040207c43af87610e5a053a0f8c11b022a1114225810903e21cb46c7875d05ae0ea43bb41f18d720c5c08740f383e20f1c07941f18686052c16f812705c205640b380a5002e033459492111a621a243a88445049a06fe08d86b9021204542ec8127019a054c16c81e511da04d410080d1092e06fc4b688af11760722079c12705c205649088d3105be059c1a180a5002e0334594811b01e6080c38282d705b207c403983ad049a114c2408c67021e121c09742038686052c16f812705c205640528115002e0334594811b0bb2484469880f30222043c1aa88ed026a08045988905120624245b088bb113a)))) (q (q (ReplayFast.packedGroup 6 0x148409c8c1900a9002638788e1162a2f4446f82610bb6249402d892b03520adc004870f11be2d7c492805b0aa6153c02386b913c202044ed82791e65038600d801706860d9400e82b081bf023c123862a818300cc38740bf98a6049a05ec55f166d029e4e5858b06aa305488c89050c9a2c243898c1b042d027620b825a810b176c34b81cb0bf901f627b80e103ca46bc282404187ca30843fd402795ce24a200dc0150036010408d81170036010408d85e1002a1aec0038017022a0424105802709c201f44828903120e346463788bb19de256c2fe8c9723562f2409c81ab0f4e216c3fe81cc80fb005c00a801b0082009c35d8cf719b201f40a540278212045408d85e1000e04d41008af71a0e088483483f3120624240d782a9113a009a020c01500361aec042809d120e33bc02080bd000e30bc05381588083027448587ab121222744838cef120a2d8404285eb002a006c35d8007002e04b40a781350402123463e84e7019a0f4405f864d174e01040a580f922aa0d5437782d705da049a05fcc2f098a056204ec085002a006c35d8be9013a04d205ec1890219027605e814b0e620432042c623002a006c35d8007002e07ec08a8085120a240c4838b61117633bc33f86811792056404e82410ff22b24594409d825a054c09a8201091a31f4273882d013a06cc4c54027825a04d4100848d18fa3ef4416809d004d021600d80150d7602140a580bd8ed605a42c58276810b006c00a8be9026a0454398808502b201f46c5408587ca19b41208a2d0ff207e42f88649007e0394611836106e9006e042801b017a1954330800b138502f638788df1556239c528801b002a021435d814f19b2342414580bf228a03044e98585054a195464b83d1079e1c2a00dc08500360424387401b91be2aac47088bb002a006c0a48015010a006c27086bb11be2aac08488e1162a2c7c05e8d5d11be2aac4738a5119de23845828139152a1fc47a586330ba220bc3c9886101be27fc64b839b0f4e338206fc8bb162a051c5e840bd810a005c03e919680370054042810911be2aac4738cef0d761d9c5f4801b21be0ddc379401b8d76237c5558cd911ce294467788e111762c542b68109190604e45f4912b2252437c1078c190035021607b85eb017a0214389870f05be1934193896301bd057e332836e810b02f407b801511be2aac582858b0109056e35d8346817b03dc05e80c1120a2c2407c871282933d2c35d8cf7029233641a782e508c6269a07bc0bd01ba03dc4828b090e1e306c0bc865b12e626ba07bc0bd002a056c3878c1b01ee05e20adc15b05ca0b8c65c80f78d7603da0adc8e111763d2c0a4ca950fe218cc41786bb160a33dc66c858b233605ec0a3cf5d173d0376060890516121c3c60d81790042196c4d740c1802a2fa406040bd829e01040a7814701ba1cc400b8d3f068607f4228832b00c60a9413891150e1601ec2f880bc81bb053c020814f01ba051e39883430eb503760fe8d3f08a2037205fccf1017e0bec56e40dd83fa152c0a3801500c609b41319067002e0b244328fe701ba02c41a782df02f2181c1ce4147829e005400b89db17d22414584870f008208e2095c3b5004e19ac3e485590b323bf2091c2e30329045e00386c10016056408c8c2f118e231445d8aab23561d9c66c822d069e21940a54111872207aa086c66507ca307c61240f9821a043c00386bb029633644838cef001605641708c2f024e193406d80f8821b03fc0058db901b6048435583c900a2080c1718b811971002e339921d03be2c0421281651fd21c1456e800a81ff0b7c33285eb07f236e407cc21f0242017c2df40f799b200844d3407d802e0d3c03e40e78bb628f206ec3430e623de416182f700f5034630580c990261ecc37940ab891e0edc76d40a78bd6199c0b58a610532029a04ac55911550216145836a80fb118c158401b960a33dc35d845b02fa006a03dd1931c723c8203bc153000e1ae40e440718b9e172c24884850255018638988df16be139c1e988eb0f5623a444e88e1162a01dc0e781970fc5013e0ce855316f501262a79158807f1c2c2f9870b007e17c41b0836301ca42b4282402185e2012200fc2a102ca056c001c00309b9006e0428a6c802f006c7968579041a006c79688ed009e005c00d80211e5a15e404a80330e2e237c5af88e719de23844158b15003e016c02e806102e20dec735819f0df61bcc5e889ab0716171c2e486b91e6601b675380d480c3005c027801b1e5a15e404a802100b600cc38b801f11d22c3c48c834f11d61eac44e88df16be1cb4196838d00c201b46428d8f05d6094c43c818f0be9018624b81cf16f634bc118403382f2094c084401f809e006c1968f2d0af202542148017003d0086010801b1e5a0d0c02780170e26237c55588ed01e60052010c01b1e5a23b41e38579012a0d0c196804f002e0a2c15084dd01620af412682f300e6069c88a871311ce237c474802114a22aac587834f123200cc50289b713b227cc26983511eda067c32880f9019a033c16d879d03ca01c2019c355230e4512010c8df11d62aac3d583870042457c8a24021833e26da00fc8e911d62c3c3d58919070a0e1c15482a31cd60984095401b94d2007c191872d00b6013c00d805d05920b140e182eb02f200842a58d310af203746c791d901a2) (q (ReplayFast.packedGroup 6 0x325a0d2c019029506862c281a0815b0f943328c1f075e02b203bc59f00ee206a0d1cad31d9e0d74023400d86c600320d0cad311761cfc33f854b0599012e025812c810f1284144870b14aa17b41088073010d048e06f812315e9002600481d6833b002419e419780120cfa0cac00921b9064e0048206831f00247f9409b8012026a03cc00900f1040e0048102831b0024815418b801237ca0c3c0091cd905fe004853282fb0024577417b80120a020bbc0090d5905c60048aa082d700241fb4045801201120b4c009246d0576004827a829f00240bf414d801245e20a4c00923f5051e0048232828300240d0413f8012408a09ec009056504de0048c80826700248314123801244b2090c0091d01047e0048254823b00240c641178012061a089c0090325044600491b6820b00248ce40ff8012469a07ec00922e903e600488a881ef002445940f5801224f2073c009027d019e004806681cb00244da40e18012279206fc009141103660048a1081af00244f840d580120d32068c0091405032e00489c6816f00244eb40b580022812057c71119061c7c470851f1641028e35385650e3d0286354874104b217f204ec71111be2aac06582fd0676223204cc2fd01fa205443440978012459a038c68d00e1023e388808d91c22b4c6b8805a8103238446f8b1511762aac03fc0091406064c7b38b9f160a33dc13f84611c4205f448940778d46156c38f405f8266017a038cbc11ac5017e3698781119d016651388e115a6400a00cc0090031012e004810f027e080407a8134808f176433187b480731c4c46f8b5f15561694046402f854a3872015c2850a1213da00dc6611371005e5828b9f0b0a0b32009c54d091e12fc0a98201017a035a007c2ab000f001c7c2400b8a9a124425e85871e663a9c05e887a8013002400b801b0016004c03681590e5a020408d805b025a15342478153000e003c2f086b91636052c46488c700722e2445d85890b1a12fc340867f00ee08dc11a8417016a0132009c00b0036005c004812d0e5a0454040801301c2042400ec14b00b6046c24785d902a61ae408f801d033a0cc40158127050a109c017401d8a9a123c00e8897112a22ec3df858d039100762a6824709220072015c54d091e04740c180b717121ef200ec1c91026488a005c01d0056002408d8017025a080400d805b0a9a002c0ac848f02a6003c003814b0073178435c8959163500ae00d8009002e04b402d854d003a123c2f5812d0402002c332821f0b7e017c0908127029a012c09b83b11d2900760048017025a04d400d8201003a046c070814b000e045402d854d0bb2123c0a980330d72047c68287bf07aa225446282471f7a023c068401d801203840a5801b002e080439681fb04a60564048811500b604b42a6848f02a605e4050811f003a049c17680c50e160ca447780b1097e21cc55b8dc1112e01c200ec54d091e04dc1da854d091e0a344b68c53016600ac7718898801300e4023801b0012007400780390e5a016c4708ab700b2123c2a684bf097a02c41d88097180a1c2c2f68211015e04f40a0834b02ba0b24306875e80db0bac0ef810509ee391202cc8eb0f56239c5288cef003a00240078039002e24944f089cb045e1ae452181e509ee002c4d48a2513763e9c4258f1c803b00e400e80478036002439687130e1e0b7c3268963001636e47f781210d56036200ec0170036016c01c8763110a0074023800911c22adc2a684bf0162487425e802711d222744738a51001e091c02a89cd137a36ec32c82b70036026402d405591d2227446f8b5f0b0e3e2c0278b911c921f3a023c8e9113a237c5af88e110562adc4f6824700d9007601c8009002e278400e8123001626ea00ec01b0012005c02d89db0b0e003c4e5803913c245244928763110a238447388df11d220ac4168a5116be227474182b7056a3ccc00583d31376191c17186590d9e1e740cb8f6d1cf60152007c01b0e5a005c1a18365003a3ba457f80a300b2175c1fd9001051e0a1c00782dc8073006c00485f70e5a016c3b180170c460204048888500fe0274055803901fe1c4a01cc8e111ce237c4748ab7105633bc5af889d0a9a12fc25e80d5156e153425e882b048e01b44de8039188e1244023871901be37b418a406d8a9a12f403684be81ab15341c989cc80db161c7998f8b1b7e2e4403640ab85d62e1204ec01700361cb404080910012276c04e871305be0b8c5c289ba813b006c02d801711ce237c6778b5f1e660f4426289bb07a217ac08986b7034501fe00d872d0102005c1a18365003a01fc774805907f6175a04cc4910222325a04bcbf518f207da02ec48f0352124455b84bd076a12fc56780ab16be20ac123805d0bb2201441682b70d6218cc1f782830192013c0f5405d93da161c7998f8b1b7e2e4406a4055865e0bf2004c01b0e5a005c070805b00ba00244ef89d10a9a123c06088e1156e12f4023882d0ada02044f58587012d011e2a682b7061a0ad4209809c80130024060805b091e23842ed882d156e2b3c474889d11ce33bc45d8b1511be017402381a9056e1534123830d082e10543588633046a1afc34040478cb6039c130815101be06b404c87f68013017402d8763124a08e44e585db0e1e23844738b15105622ec6778a510012221404089e1240e1ae48c78a430a46) (ReplayFast.packedGroup 6 0xb5a00dc01f00b6002c16f802900ba00d406d8061009e155c032864d0036023c0488083066623dc1c18b8901620b1407c8ebd0762040a032c00b00ba018400f805b006a013c346836880c3015c014405d82de00a600f805b001600a401a805d009e155c0b188f71612030202ec00b0052007c04b803500b60b7c063831311de07547fb8d6309ee0b6447b904d019a2d847c54029803e016c12980330e1e238447388df11d22b4c6778a51113a06fc02e402791e6404445c401f8052007c00580651b720184013804f006a080c0af904d00fa19841998eaf197101f6246870f0476238446f8ad315562d7c1fa402980ca002c17189b8803f002c0328027009e00d4101808b011e1b0400f904d0e1e297c11d88e111ce237c2d18ad319de2aac0148111013d007e0058065003e00d2030c00b00ca080c6dc807d0172002c032820302f2009c0278035209a1c3c11d848d11c2237c5788ad315562d7c2d280d300c101f601a82e30309009e00580651b72015c00580651b72031c16f88ef001601946dc8a69062609ac06a8161031a031c01a82df0a2a32a426f840306be009a032c00b00fa02b4580921d02ca035413380ab007a019471c82df03be3ee4078813300a6109433981b70e0a0b5c0ee86bb069e45540fa876718b234ac481822702f62b4c0ae8ecb014d02b6005807d015242c45949155168607e484980dc80cb0864005807d00ca02a6172817c80fb00840b781730212063c00a870f06aa238447388df22322b4c5288aab0b0a01f48b0409b93760b9c4d4408f8caa4292030c00b05be018203ec01500160b7c6f0834f0ece2b1409b82a500fa421a046c0cb05ce0392045c2e31385013e17189ba80870b944d7403d85ca26c201ac2e3019500be1bc89ba804f002c6dc8057001636e45348313031a412401382a12365007e0058db905be06cc015828508c634ac0178551003e02a412282c2803f412400f40278e1e238447388df11d22c245698a511556227405d8a9f14d1007e38788e111ce237c4748b1515a62944555889d163e026c041801f035e1aa43538f01200a03ea00fc9d902e22b8a005c01f004e00f406b8035008608f4070805b0bee1c4c474889d11be2d7c24b862311c22adc005403d808600d4044801e806b009c05b8043003e034412980cb1e0e238446f88e916be227401a805b01ae125c58a825301ee032c04880d102d2256c41685fd056e161c0279239011500d6068825301963c1c4708ab7162a03dc02d80f502161d3467e80e501c2053c2a68035091e02cc04281c7007901fe1a78ac4803f010c00f802701b202ac065890d11be2aac07e8cf6803f01fc01380d1144e237c55588e101b202dc00f80e1091e22ec06881691ece33dc184882c80ff009c0688a2711be2aac47088bb162a01fc06c4083811a1cfa03ac689028900e65548b4a804f010c03a823d004e016c38988e115a6327c2ab8b171395009e0218075047a023c38988e111be2b4c5558c9f0106010c03a823d011e1c4c46f8aab11c22b4c0828ab7004e327c0ad856b007236bc2c2854b0cca17ac06480ad029208aa064c08f008601d411e871311be2aac4708ab7004e2b4c64f810502b615ac01c80c90e8102b634481410c360f241e181e103b204c4031408f808601d433285eb07ca39bc5d3915508fa02b201cc04300ea08f401c89d880eb01d4019808e81870bac3368d4516520b4c10490ab1af901d600f8bc109f500e64e589cd2286333401c401f8086007c03281790e22238446f8ad31556067408280c301e50196175866d049635147c081f900ca455475d8225031a01d4160401f8086007c0bc871111c22b4c082804302f204a200fc2eb0cda092c24d8f81058a076c0c6801f01a9032619a81550e26237c55588e111761aec5828cf7060610ba061d0b7179902362ab853a8107155c4f389cb1976276a030c9b913a2197c5fe405585d6020a024cead0e21010e090805b00aa023407a80df016e039432a871711c223a44758ab7113a1eac0bb804301c2123c2a68247030612442ea87190f45010e0468055016e039406f86550e2e23ac3d588e719de010c06f80490432032a024c0f51bba414c42586b91e39010e0468121016e015407280df0caa1c5c02d80d10092176425a88e9113a237c5af88e719de238458a80f50086035c24b8f8b0b0e3ccc0278a8507a62aec0d480cf00c2191c064404381a2037c32a805b0086410c53b817f0762070c0cb814c80ab048404680df0caa030c02d805701c2047c2a6800911d21d3444e80d7048e0152061c08d01be048451588e111ce237c4748cef14a2227402ecb5f01a2037c32a80b700b6030c070854d0e9a0172061c05b018e05cc176874d062623bc06b81b5215e3e2a046c121037a023451540578796031c28a8e4309be030c264805717e905162478144837f15440b1419785d6059c28382c31d6e24bc07c8196837b048402d8bc1013504860de80b701b204845568712837b06f45058a2b11c22b4c08241bd800220744e941b998b603620dbc1df1efd009e01389248347276c6b78d828203040423141118d82324a07dc1a301f604443eb86d4835f44e472840bb835e2c5458f8ad313a627644e889a7200a3d947cf8983152a067c3eb860b017506ce0158312835f2b4c58b40398fe200e20d3c0f50f2e))) (q (q (ReplayFast.packedGroup 6 0x64c0bd8c97008a178409c84650f6e205c4178f231c1a1a1c0d38399001a2f3a00fc005047a005c00480e505ca037c00f80170012039417280d9000a002c38b88df1556021c091401f8372005e0028009002e0b7c00f80170012014c000c009000200f200fcb851b71006e00582890bd6343415681d903fe070411f86651675005e00a871111be2aac67b86bb11ce33bc4708ad315f20dcc661400d891e0252002c00b0032002400280e501a2002c17f80d91836238447388df162a22ec6778aab0fe2053c0c581131ece2e7c5828139001900460cc8f4d071900360d5806a800b00b4004801b0e1e23845698005193e00442ab800c8023006c38788e115a6327c00288df1556239c67788bb0022005401787ad0d762f22008c00b05120a942a58015002e44e2006c09b00b2277a002c0050e1e2384569800d0012002c59490b100aa0d8c78d891f15f20cb4883400d800a002438788df1556002c1758b2921622ddc006834f00220fb452b868d0d6e1d9c02980c28037007c00d868d001236e4076401f8d1a001400f800900160bac59490b100aa0d8c78d8073058a0cb4479401f800a006c346800b05d62ca48588b77001a00441f68a57002a1adc14e401b8036002c34680050012000c6dc879a8037001400582a105120bac001870b03a60c6c1a0400385420a243859115030217c409d8002800b00b4346801f0012001400d8db90056185200dc0050ada1a3400f800900160bfc25a8db900421c5430a8d7d1172238447388df0ab6157419c8025162a22ec5288aab05fa10fc2fd885100be272450581c70d9e22d404c40058ada1a3400f8009000a36e438a861511e60ce447088e711be23a40aa8b1514a22d7c5878b1f004e006c4f389c9141626dc052888513e615a436784bb15220e5c2dd86328037009c002801f001236e438a88e1162a1a3430a913900361a540d14027803e1a3400280091b721c5446f8aab11c22c5430a800b051215b41528035222605c400dc01f001236e438a88e1162a2c7c46f8aab11ce2944584868d11e60ce430a856d003600c407f400580160a242b6868d003e002417f84b5054236e438a861511e6238446f8155162a2b4c5558b1f067200d42fd85fd222610fc2208851004e071c1dc80050fea0e5201ac56d0d1a27fc5028dc703422bd2015c04f15f9007e0058019003e0814004868d0ada00e4054802b0e22012438f8c2906760ce447088df0ad209cc58a8ad3035a0fac469401f805a007a013c71f0e82055425a80a102ae17f421f87cb04e5007e00f868d05d615b4387802711be27fc5028aab22562bd200fc01f005b0064005402b816a27fa00fc68d0ada007c01082eb004d00862b68009140a371c02180ae803f002c175800d16ee0a4c8ab80108013007c00481470056198401080ca8013007c0058009005a00d438888e719de053400c818a805b05bc176801f001600b400c80d900a2035c2cd805d01c200ec88c8035069e374477c405d803e0344004831302e6070c0b480351851014600f800b005a006406c82ed1bc20d3c01d80351562249c06f402d803e016c06c8081023d0026176801f001600b400c80d90012035c08f859b11be44645af806e8013007c005802d0032036404b805701c20bb46f08009006a1c4446f8aab00fd002690e80b1001100b600f809701b6002c1768289005a00d438888df15560174028801f01ae016c06c85910325017600f805b0202036201dc01f0016006406c81b101ae166c0c99119069e42c201cc9e10002279a015c02b021100b60b78096805705bc047402185ee2e1200fc01f00ce002c0158021124e00b400a802f0cc200e402e800b003e00ec0338927005a0054176870f11be2aac5628fb7069e1adc838906a80bb007c06282ed00160a2401c80519a1a0ab40ec81ff0586070418c82d48073002c00f80210056249c033802d002a00bc0bc870f11c2239c46f8b1515a633bc5558039012e23cc39f90fb02aa1644598819b06b20ce44b8403b86c6222a010c021003d00ae02b800b003e00ac5348341065a05e4557854b041900ae53480c52162084c18e870a80470a24150870a803f002c0338023005a00ac0b7808f002a007c017803b0e1e23844738ad319de017201dc0230016019c016802b01260f2406d8689007601445c0405d97ae05d4617403b8046002c033802d002a007c0348379032900b61b284751f22222c634402b802a007c011813d06f205aa00fca69065a007c02b81090aa22aba00fc01f0015008e0118551005a0bb43a68de1005600541a782c3065a1aec65340238046002c14482a500b900b60b78023801600b401d80190aa2042400a813d0b160544387911901d22abc0c88b3d00460d5c1b886a500ed00ee016805b027a158401d402d805a06ca02ec0db0e15013e82485570ab624944dd89df009e27844bf86d7013900c63318030808f26ec32f89de805f00bc4de401b8e1e238458a8b1f11be2aac4738a5115a626ec4ef804f13c22a5436b897f0146006c023401f8512031c15085152366136c182831b0782018c8a781d50276099200dc7d701d1002e005801b1b72017400f8b0101560cb41ad803c803f007c02ec01b00160b94072401f8d1a002c00d80430016006c00f85db1b720b7c129803d0ca2009a014c1670b6604bc43c90a106ce) (ReplayFast.packedGroup 5 0x2b4c45d842f193d000e00a8005000e000408786bb00060034858834f001604b459688f11556162c3b6400b800e0004001800d16520334007810f0d76002c5538134801b00040028009022a043c35d815902f20aac5e48d8b195a231c1ab835906720cec45d88c31325002e0038b29216200341f690bd14ad000e00a80070002003c1448011021e1aec0fd8003001500460038001001e000c0968289054a00440ac800d058e00fa008c0050002045408786bb1792299c463400f802a0014000814b021e1aec3b7400d800e00040dd90b0800f000400881a5000a0004008805b000e04b42ab80150e7e23e4677800d0236005c03681590232003a00bc001000a046c09a820119a64812003c00500020044006811b0432056408c82ab002a001c4638ad300321e440a540118002001408d810f0d820034008812d0ac2006c08c82eb1602005c1968a6f05ad006e00280010236043c360812d002a2f5c47b88f911e231bc45f8aab0e8e079a008c0050002046c08786c1001a086402b81590232049c155819f05c2005414e8d671a3e04d4199808702950036000800d02b20004002811700b6046c08a869d129500360028001022e016c08d81150bb21a740848551200623dc47c88fb16c231bc677889d054e003409a82010022129c7c58e2f01c603ac357400d800a000408a869d0212045c006812d0032007200bc1df043205bc07840158d1a0012001c2a10512008c88a8003030217c418d83050276099403140118002080405f400d85d6141c014400b8002043c025832d00020014096856117ae1e8447c834f117e2daa004c00102a50016073800180160024002864d000200340a386610bd6032c78f81df19b600542278327229e0ec4070834101621c4c09f88e100f62adc5418288801b0004002864d0012003400b85eb002236e438988e1156e2b4c00f805b0035007e2ab80750e7d006e00b801b00010046008800d006e001200bc00d000a00243468011008e36e45a04011802200340048db900e10046000800b000600340048db90a962efa006c00d0021005611e80008023000434680c3000a002432d8042801b02ac000c00b00320014000865501bd00060068005011e077c008822f002a1584000871317862d04470832d0d122adc16480ef036d004600680050432023a006c109000b002c00c80210012005c072801f01c2036407a8005001602ac065808d0e2a238447388df11d62adc6778aab0f561fc4155818b19ee2c1478e8139052a1ee41cb800d00220a241b580d68043005c06f800901ca007c07080d900160bfc1728c1b11c2239c46f88bb19de29445558b7d030e)) (q (ReplayFast.packedGroup 4 0x24005801502960aac199800f026a003411e812d0aae327c47d889d11e2209447b8b8911fa123c2fb811d040201e45ad80bd00260ae420b812504b6071412e400f8006001c044800d800600cc0018019002a00140008003000e00340a58ef504a60562006c0030066005400280030002002c08a800d025a07ec2ab88a7193e23dc68c8c7f0d2a23c441286bf02da003c09a80190006001c004800b000206b40a582b704a604ac0e58158801f002c002800300020054006812d0aae327c47b8d19022a31fc0fd816d035a229c1da88fb113a1afc35e86b7003200140008007001604b42ab814b056e010402681270b1a1b9a006c003000e003c00180190006001c000800b002a001400481150d6e003400888f71a3231fc0e1895b11fa1eac47c8cef026a1afc35e814b0626094c093815905c2041c04282ab188e18cc7898433072d00460008005000604544af81a4801b0004002800b03f6045400683b10aa2229a007c25302f10036001800711ea050a005c05b0007001400a8001000e043c35d800301560564005800d025a2cb447c88f119de2aac6178f9b0312043409a400d800e08f4001400b800e00040028009002a000c05581590bd6003c08786bb0512343415681d903fe0704116823f167619341558c2f1a9a3e8c46383390676) (ReplayFast.packedGroup 0 0xc00c8001000e00342f5842502b2001400380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476677 : (runProg 6 (evenMask 217) (s2476677,get4 s2476677 0) p2476677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h53 h56 h58 h59 h61 h64 h90 h91 h100 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2476677 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z942 91),Z4150,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u100 Z1840 100),(R Z2566 u58 58)⟩,⟨⟨Z315,Z3722,Z315,Z315⟩,(R u7 Z1127 7),Z2011,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z555,Z3881,Z555,Z555⟩,Z1429,(R Z2220 u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),Z3987,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1601 32),Z2380,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3531,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z391,Z3764,Z391,Z391⟩,(R u32 Z1168 32),(R u121 Z2093 121),(R u56 Z2766 56)⟩,⟨⟨Z593,Z3911,Z593,Z593⟩,Z1468,Z2281,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4013,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u65 Z1675 65),Z2398,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1053 u69 69) u117 117),(R u70 Z1938 70),Z2639⟩,⟨⟨(R u90 Z453 90),Z3808,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1312 90),(R (R Z2141 u44 44) u58 58),(R u56 Z2811 56)⟩,⟨⟨(R Z630 u69 69),Z3937,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1513 90),Z2324,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z840 u89 89),Z4041,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u100 Z1721 100),Z2434,Z3384⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3651,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R u7 Z1973 7),(R u56 Z2665 56)⟩,⟨⟨(R u91 Z510 91),Z3859,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u32 Z1392 32),Z2170,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u70 Z673 70),Z3961,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1571 91),(R u48 Z2341 48),(R Z3210 u122 122)⟩,⟨⟨(R u90 Z889 90),Z4117,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u100 Z1777 100),(R u57 (R u53 Z2499 53) 57),Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z953,Z4156,Z953,Z953⟩,(R u100 Z1848 100),Z2571⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3737,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1142 71),(R (R Z2061 u112 112) u120 120),Z2753⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,Z1439,Z2252,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z726 71),Z3995,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2384 48),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3553,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,Z1905,(R Z2616 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3780,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u56 (R u32 Z1178 32) 56),(R u121 Z2102 121),Z2771⟩,⟨⟨(R Z602 u5 5),Z3919,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1479 u89 89),(R Z2299 u61 61),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z795 1),Z4021,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1682 65),Z2419,Z3337⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3619,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1057,(R u70 Z1946 70),(R Z2645 u123 123)⟩,⟨⟨(R u90 Z466 90),Z3828,(R u90 Z466 90),(R u90 Z466 90)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2148,(R u56 Z2815 56)⟩,⟨⟨(R u6 Z641 6),Z3941,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1525 90),Z2328,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z852,Z4047,Z852,Z852⟩,(R u100 Z1731 100),(R u48 Z2450 48),Z3390⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3668,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1099 70),(R u7 Z1978 7),(R u100 Z2681 100)⟩,⟨⟨Z522,Z3863,Z522,Z522⟩,(R (R Z1399 u26 26) u27 27),(R (R Z2193 u44 44) u59 59),(R u56 Z2869 56)⟩,⟨⟨(R u70 Z679 70),Z3967,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1576,Z2346,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z905,Z4123,Z905,Z905⟩,Z1784,(R u57 (R u53 Z2506 53) 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z4167,Z973,Z973⟩,Z1852,Z2579⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3756,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),(R u57 Z2072 57),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z577,Z3899,Z577,Z577⟩,(R Z1451 u61 61),Z2259,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4001,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1644 1),(R u48 Z2388 48),Z3318⟩⟩,⟨⟨⟨Z88,Z3582,Z88,Z88⟩,(R u53 Z1013 53),(R u6 Z1915 6),Z2621⟩,⟨⟨Z421,Z3787,Z421,Z421⟩,(R (R Z1214 u96 96) u120 120),(R u121 Z2109 121),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z613,Z3925,Z613,Z613⟩,(R u32 Z1484 32),Z2305,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z806 1),Z4026,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1693,Z2424,Z3359⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3635,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1067 6),(R u70 Z1951 70),Z2649⟩,⟨⟨Z481,Z3832,Z481,Z481⟩,(R u91 Z1356 91),Z2156,(R u53 Z2820 53)⟩,⟨⟨(R u6 Z650 6),Z3945,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1536 32),(R u48 Z2332 48),Z3193⟩,⟨⟨(R u90 Z873 90),Z4083,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1746,(R (R u48 Z2459 48) u64 64),Z3415⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3710,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,(R u71 Z1994 71),Z2688⟩,⟨⟨Z532,Z3873,Z532,Z532⟩,(R u91 Z1409 91),Z2200,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3975,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1588 32),Z2361,Z3241⟩,⟨⟨(R u91 Z926 91),Z4130,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u100 Z1827 100),(R u121 Z2528 121),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,Z977,(R Z1874 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z376 1),Z3760,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1156 71),(R u57 Z2078 57),(R u53 Z2761 53)⟩,⟨⟨Z583,Z3903,Z583,Z583⟩,Z1456,(R u100 Z2269 100),Z3095⟩,⟨⟨(R u32 Z751 32),Z4009,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1653 1),Z2393,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3602,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),(R u6 Z1923 6),Z2627⟩,⟨⟨(R Z442 u26 26),Z3801,(R Z442 u26 26),(R Z442 u26 26)⟩,(R (R Z1237 u26 26) u27 27),Z2126,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z622,Z3933,Z622,Z622⟩,(R u32 Z1496 32),Z2312,(R Z3155 u117 117)⟩,⟨⟨(R u65 Z828 65),Z4034,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1715 u36 36),(R Z2430 u112 112),Z3376⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3642,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z2656⟩,⟨⟨(R u91 Z503 91),Z3839,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2166 u122 122),Z2849⟩,⟨⟨(R u70 Z664 70),Z3957,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1544 32),Z2336,(R Z3205 u122 122)⟩,⟨⟨(R u90 Z880 90),Z4089,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1769 u36 36),(R u57 Z2490 57),Z3427⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u71 Z2002 71),(R u53 Z2701 53)⟩,⟨⟨(R Z550 u44 44),Z3877,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u90 Z1416 90),Z2209,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3979,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1593 32),Z2372,Z3257⟩,⟨⟨(R u91 Z933 91),Z4137,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u100 Z1834 100),Z2551,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4151,Z947,Z947⟩,(R u100 Z1841 100),(R Z2567 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3724,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u56 (R u48 Z2019 48) 56),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,Z1430,(R Z2221 u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3988,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1608 32),(R Z2381 u112 112),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3534,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,(R (R Z1901 u69 69) u117 117),Z2594⟩,⟨⟨(R u65 Z396 65),Z3775,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 (R u32 Z1172 32) 56),(R u121 Z2096 121),(R u56 Z2767 56)⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,(R Z1476 u89 89),Z2287,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4014,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u65 Z1676 65),Z2399,Z3331⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,(R (R Z1054 u69 69) u117 117),(R u70 Z1940 70),(R Z2641 u123 123)⟩,⟨⟨(R u90 Z457 90),Z3823,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2143 u44 44) u58 58),(R u56 Z2812 56)⟩,⟨⟨Z633,Z3938,Z633,Z633⟩,(R u90 Z1514 90),Z2325,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4042,Z845,Z845⟩,(R u100 Z1722 100),(R u48 Z2437 48),Z3385⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3661,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R u7 Z1974 7),Z2675⟩,⟨⟨(R u91 Z512 91),Z3860,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u32 Z1393 32),Z2181,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u70 Z674 70),Z3962,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1572 91),(R u48 Z2342 48),Z3211⟩,⟨⟨Z894,Z4120,Z894,Z894⟩,(R u100 Z1778 100),(R u57 Z2502 57),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,Z4157,Z956,Z956⟩,(R u100 Z1849 100),Z2573⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3739,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),Z2064,(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,Z1440,Z2253,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3996,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2385 48),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3557,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,(R u6 Z1909 6),Z2617⟩,⟨⟨(R u65 Z409 65),Z3782,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u56 (R u32 Z1181 32) 56),(R u121 Z2104 121),Z2796⟩,⟨⟨Z607,Z3920,Z607,Z607⟩,(R Z1480 u89 89),(R Z2301 u61 61),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4022,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1684 65),Z2420,Z3339⟩⟩,⟨⟨⟨Z188,Z3620,Z188,Z188⟩,(R u6 Z1060 6),(R u70 Z1947 70),(R Z2646 u123 123)⟩,⟨⟨Z469,Z3829,Z469,Z469⟩,(R (R u90 Z1321 90) u122 122),Z2150,(R u53 Z2817 53)⟩,⟨⟨(R u6 Z644 6),Z3942,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1526 90),Z2329,Z3186⟩,⟨⟨Z858,Z4079,Z858,Z858⟩,(R u100 Z1733 100),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3405⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3670,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R u71 Z1988 71),Z2682⟩,⟨⟨Z527,Z3864,Z527,Z527⟩,(R u91 (R u90 Z1403 90) 91),(R (R Z2194 u44 44) u59 59),(R u56 Z2872 56)⟩,⟨⟨Z686,Z3968,Z686,Z686⟩,(R u91 Z1578 91),Z2348,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z911,Z4125,Z911,Z911⟩,Z1786,(R u121 Z2516 121),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,Z974,(R u53 Z1860 53),Z2580⟩,⟨⟨Z368,Z3757,Z368,Z368⟩,(R u71 Z1152 71),(R u57 Z2074 57),(R u53 Z2758 53)⟩,⟨⟨Z578,Z3900,Z578,Z578⟩,(R Z1452 u61 61),(R u100 Z2263 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4002,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1647 1),(R u48 Z2389 48),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1015,(R u6 Z1918 6),Z2623⟩,⟨⟨Z425,Z3789,Z425,Z425⟩,(R (R Z1215 u96 96) u120 120),Z2112,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z616,Z3926,Z616,Z616⟩,(R u32 Z1485 32),Z2306,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z809 1),Z4029,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1698,Z2425,Z3372⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3637,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),Z1952,Z2651⟩,⟨⟨Z487,Z3833,Z487,Z487⟩,(R u91 Z1365 91),Z2158,(R u53 Z2821 53)⟩,⟨⟨(R u6 Z651 6),Z3946,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1537 32),(R u48 Z2333 48),Z3198⟩,⟨⟨Z875,Z4084,Z875,Z875⟩,Z1760,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3417⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3712,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u71 Z1997 71),(R u100 Z2689 100)⟩,⟨⟨Z533,Z3874,Z533,Z533⟩,(R u91 Z1410 91),Z2201,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1589 32),Z2362,Z3245⟩,⟨⟨Z928,Z4131,Z928,Z928⟩,(R u100 Z1828 100),(R u121 Z2529 121),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,Z986,Z1880,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3761,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u57 Z2080 57),(R u53 Z2762 53)⟩,⟨⟨Z584,Z3904,Z584,Z584⟩,Z1457,(R Z2272 u112 112),Z3096⟩,⟨⟨(R u48 Z752 48),Z4010,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u1 Z1655 1),Z2394,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u6 Z1924 6),Z2630⟩,⟨⟨(R Z446 u26 26),Z3803,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u90 Z1306 90),Z2135,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z625,Z3934,Z625,Z625⟩,(R u32 Z1497 32),Z2315,Z3158⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1716 u36 36),(R Z2431 u112 112),Z3378⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3644,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1077 6),(R u7 Z1967 7),(R u56 Z2658 56)⟩,⟨⟨Z504,Z3840,Z504,Z504⟩,(R (R u91 Z1373 91) u123 123),(R Z2167 u122 122),Z2850⟩,⟨⟨(R u70 Z667 70),Z3958,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1549,Z2337,(R Z3206 u122 122)⟩,⟨⟨(R u90 Z882 90),Z4113,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u100 Z1773 100),(R u57 (R u53 Z2493 53) 57),Z3430⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3718,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R u71 Z2003 71),(R u53 Z2703 53)⟩,⟨⟨(R Z551 u44 44),Z3878,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u90 Z1417 90),Z2214,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3980,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1595 32),Z2374,(R Z3258 u123 123)⟩,⟨⟨(R u91 Z935 91),Z4138,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u100 Z1835 100),(R Z2562 u58 58),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z4152,Z951,Z951⟩,(R u100 Z1846 100),Z2568⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3733,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),(R u56 (R u48 Z2025 48) 56),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z557,Z3883,Z557,Z557⟩,Z1431,(R Z2222 u123 123),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z721 71),Z3993,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 Z1609 32) u64 64),Z2382,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3539,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,(R (R Z1902 u69 69) u117 117),Z2604⟩,⟨⟨(R u65 Z399 65),Z3776,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1174 32),(R u121 Z2098 121),(R u56 Z2768 56)⟩,⟨⟨Z599,Z3917,Z599,Z599⟩,(R Z1477 u89 89),Z2291,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4015,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u65 Z1679 65),Z2401,Z3333⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3617,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1055 u69 69) u117 117),(R u70 Z1941 70),(R Z2642 u123 123)⟩,⟨⟨(R u90 Z459 90),Z3826,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2144,(R u56 Z2813 56)⟩,⟨⟨(R u6 Z635 6),Z3939,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1516,Z2326,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z846,Z4045,Z846,Z846⟩,Z1725,(R u48 Z2439 48),Z3386⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3663,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1095 70),(R u7 Z1976 7),(R u100 Z2676 100)⟩,⟨⟨(R u91 Z516 91),Z3861,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u32 Z1394 32),Z2185,(R u56 Z2862 56)⟩,⟨⟨(R u70 Z676 70),Z3965,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1573 91),(R u48 Z2343 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z898,Z4121,Z898,Z898⟩,(R u100 Z1780 100),(R u57 Z2503 57),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z963,Z4165,Z963,Z963⟩,(R u100 Z1850 100),Z2574⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3746,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),(R u57 Z2067 57),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z574,Z3896,Z574,Z574⟩,Z1445,(R u100 Z2257 100),Z3052⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2386 48),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3559,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,(R u6 Z1912 6),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z412 65),Z3784,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1190,(R u121 Z2106 121),Z2797⟩,⟨⟨Z610,Z3921,Z610,Z610⟩,Z1481,(R Z2302 u61 61),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z800 1),Z4023,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1685 65),Z2421,Z3341⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3632,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1063 6),(R u70 Z1949 70),Z2647⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,(R u91 Z1353 91),Z2152,(R u53 Z2818 53)⟩,⟨⟨(R u6 Z647 6),Z3943,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1531 u96 96),(R u48 Z2330 48),Z3187⟩,⟨⟨(R Z866 u26 26),Z4080,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1736,(R u48 (R Z2457 u44 44) 48),Z3412⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3707,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R u71 Z1991 71),(R u100 Z2683 100)⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,(R u91 (R u90 Z1404 90) 91),(R (R Z2195 u44 44) u59 59),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z688 7),Z3973,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1579 91),Z2354,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z919 u27 27),Z4126,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1789,(R u121 Z2522 121),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,Z975,(R u53 Z1866 53),Z2583⟩,⟨⟨(R u1 Z370 1),Z3758,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),Z2075,(R u53 Z2759 53)⟩,⟨⟨Z579,Z3901,Z579,Z579⟩,(R Z1453 u61 61),(R u100 Z2264 100),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u48 Z746 48),Z4003,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u1 Z1649 1),(R u48 Z2390 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u53 Z1019 53),(R u6 Z1920 6),Z2624⟩,⟨⟨Z428,Z3791,Z428,Z428⟩,(R u57 Z1234 57),Z2117,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z618,Z3927,Z618,Z618⟩,Z1490,Z2309,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1701,Z2427,Z3373⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3639,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1071 6),Z1958,(R u56 Z2652 56)⟩,⟨⟨(R Z495 u27 27),Z3835,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2161,Z2823⟩,⟨⟨(R u6 Z653 6),Z3951,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1538 32),Z2334,Z3199⟩,⟨⟨(R u90 Z876 90),Z4087,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1763,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3422⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3713,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1113 7),(R u71 Z1999 71),(R u100 Z2693 100)⟩,⟨⟨Z539,Z3875,Z539,Z539⟩,(R u91 Z1411 91),Z2203,(R u56 Z2882 56)⟩,⟨⟨(R u7 Z697 7),Z3977,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1590 32),Z2363,Z3246⟩,⟨⟨(R u91 Z929 91),Z4133,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1829 100),(R Z2537 u117 117),Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3525,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z994,Z1883,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z382 1),Z3762,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1163,(R u57 Z2081 57),(R u56 Z2764 56)⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,Z1458,Z2276,Z3097⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4011,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u65 Z1670 65),Z2395,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,(R u6 Z1925 6),Z2633⟩,⟨⟨(R u90 Z450 90),Z3805,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1307 90),(R (R Z2138 u44 44) u58 58),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R Z627 u69 69),Z3935,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1506 u26 26),Z2317,Z3178⟩,⟨⟨(R u65 Z834 65),Z4038,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1719 u36 36),(R Z2432 u112 112),Z3380⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3645,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1079,(R u7 Z1968 7),(R u56 Z2660 56)⟩,⟨⟨(R u91 Z506 91),Z3854,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2168 u122 122),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u70 Z668 70),Z3959,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1550,Z2339,(R Z3207 u122 122)⟩,⟨⟨Z884,Z4114,Z884,Z884⟩,(R u100 Z1774 100),(R u57 Z2496 57),Z3432⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),(R u71 Z2004 71),(R u53 Z2710 53)⟩,⟨⟨(R Z552 u44 44),Z3879,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1421,(R Z2217 u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1598 32),(R Z2377 u112 112),(R Z3259 u123 123)⟩,⟨⟨Z937,Z4139,Z937,Z937⟩,(R u100 Z1837 100),(R Z2563 u58 58),Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z4155,Z952,Z952⟩,(R u100 Z1847 100),Z2570⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3735,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1132,(R u100 Z2038 100),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,Z1433,(R u100 Z2251 100),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z723 71),Z3994,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2383 48),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3540,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,(R (R Z1903 u69 69) u117 117),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z403 65),Z3778,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u56 Z1176 56),(R u121 Z2100 121),Z2770⟩,⟨⟨(R Z601 u5 5),Z3918,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1478,(R Z2297 u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,(R u65 Z1681 65),Z2408,Z3335⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3618,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1056 u69 69) u117 117),(R u70 Z1944 70),(R Z2644 u123 123)⟩,⟨⟨(R u90 Z463 90),Z3827,(R u90 Z463 90),(R u90 Z463 90)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2147,(R u56 Z2814 56)⟩,⟨⟨(R u6 Z638 6),Z3940,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,Z2327,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z849,Z4046,Z849,Z849⟩,(R u100 Z1730 100),(R u48 Z2444 48),Z3388⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3665,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1097 70),(R u7 Z1977 7),Z2677⟩,⟨⟨(R u91 Z519 91),Z3862,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1395,(R (R Z2191 u44 44) u59 59),(R u56 Z2863 56)⟩,⟨⟨(R u70 Z677 70),Z3966,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1575,(R u48 Z2345 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z902,Z4122,Z902,Z902⟩,Z1783,(R u57 (R u53 Z2505 53) 57),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z4166,Z972,Z972⟩,(R u100 Z1851 100),Z2577⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3754,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),(R u57 Z2070 57),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z575,Z3897,Z575,Z575⟩,(R Z1450 u61 61),(R u100 Z2258 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3998,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1640,(R u48 Z2387 48),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3560,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1006,(R u6 Z1914 6),(R Z2620 u59 59)⟩,⟨⟨(R Z417 u89 89),Z3786,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R Z1213 u96 96) u120 120),(R u121 Z2107 121),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z612,Z3922,Z612,Z612⟩,(R u32 Z1483 32),Z2303,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z804 1),Z4025,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1687,Z2422,Z3353⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3633,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1065 6),(R u70 Z1950 70),(R u56 Z2648 56)⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,(R u91 Z1354 91),Z2154,(R u53 Z2819 53)⟩,⟨⟨(R u6 Z648 6),Z3944,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1534,(R u48 Z2331 48),Z3188⟩,⟨⟨Z872,Z4081,Z872,Z872⟩,Z1744,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3413⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3708,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R u71 Z1993 71),(R u100 Z2687 100)⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,(R u91 (R u90 Z1405 90) 91),(R Z2196 u59 59),(R u56 Z2878 56)⟩,⟨⟨(R u7 Z691 7),Z3974,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1584 u96 96),Z2360,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z924 u27 27),Z4129,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1798,(R u121 Z2523 121),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,Z976,(R u53 Z1869 53),Z2586⟩,⟨⟨(R u1 Z373 1),Z3759,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),(R u57 Z2076 57),(R u53 Z2760 53)⟩,⟨⟨Z580,Z3902,Z580,Z580⟩,(R Z1454 u61 61),Z2265,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4004,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u1 Z1650 1),(R u48 Z2392 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3598,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u53 Z1022 53),(R u6 Z1921 6),Z2626⟩,⟨⟨Z434,Z3792,Z434,Z434⟩,(R u57 Z1235 57),Z2122,Z2806⟩,⟨⟨Z619,Z3928,Z619,Z619⟩,Z1491,Z2311,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z824 65),Z4031,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1710,(R Z2429 u112 112),Z3375⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3641,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1073 6),(R u7 Z1962 7),(R u56 Z2654 56)⟩,⟨⟨(R Z500 u27 27),Z3837,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2164 u122 122),Z2824⟩,⟨⟨Z656,Z3952,Z656,Z656⟩,(R u32 Z1543 32),Z2335,Z3200⟩,⟨⟨Z878,Z4088,Z878,Z878⟩,(R Z1768 u36 36),Z2488,Z3424⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3715,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),(R u71 Z2000 71),(R Z2695 u120 120)⟩,⟨⟨(R Z549 u44 44),Z3876,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u90 Z1415 90),Z2205,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1592 32),Z2365,Z3247⟩,⟨⟨Z931,Z4134,Z931,Z931⟩,(R u100 Z1833 100),Z2541,Z3465⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z35,Z35⟩,Z995,Z1889,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z385 1),Z3763,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u56 Z1167 56),(R u57 Z2083 57),(R u56 Z2765 56)⟩,⟨⟨Z592,Z3906,Z592,Z592⟩,Z1462,Z2278,Z3098⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4012,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u65 Z1673 65),Z2396,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,(R u70 Z1935 70),Z2636⟩,⟨⟨Z451,Z3806,Z451,Z451⟩,(R u90 Z1309 90),(R (R Z2140 u44 44) u58 58),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R Z628 u69 69),Z3936,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1512 90),Z2323,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4039,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u100 Z1720 100),(R Z2433 u112 112),Z3382⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3647,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R u7 Z1971 7),Z2662⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,Z1375,(R Z2169 u122 122),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u70 Z670 70),Z3960,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1560 u27 27),(R u48 Z2340 48),(R Z3209 u122 122)⟩,⟨⟨(R u90 Z886 90),Z4116,(R u90 Z886 90),(R u90 Z886 90)⟩,(R u100 Z1775 100),(R u57 Z2497 57),Z3433⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3721,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1124 7),Z2005,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R Z553 u44 44),Z3880,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1428,(R Z2219 u123 123),(R u57 Z2927 57)⟩,⟨⟨Z709,Z3982,Z709,Z709⟩,(R u32 Z1599 32),(R Z2379 u112 112),(R Z3260 u123 123)⟩,⟨⟨(R u91 Z939 91),Z4147,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u100 Z1839 100),(R Z2565 u58 58),Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476677 ok2476677)
