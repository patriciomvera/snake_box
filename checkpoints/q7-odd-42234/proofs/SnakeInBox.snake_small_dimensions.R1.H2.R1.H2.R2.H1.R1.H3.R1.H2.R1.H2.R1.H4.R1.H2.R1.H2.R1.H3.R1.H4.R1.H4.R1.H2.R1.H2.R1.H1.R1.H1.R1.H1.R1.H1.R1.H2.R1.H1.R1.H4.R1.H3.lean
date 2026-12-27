import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 3178861) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244527) (lf 139653412798566) (lf 35738356244527) (lf 35738356244527)) (lf 122609976533143)) (node (node (lf 1302663) (lf 17114783959) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 14630469637) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 112713432342723) (lf 16980353243)) (node (node (lf 5838659603) (lf 3416479) (lf 5838659603) (lf 5838659603)) (node (lf 7084346957107568115856) (lf 14228267092) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262138234951729288) (lf 6913024067)) (node (node (lf 14832345237) (lf 3547567) (lf 14832345237) (lf 14832345237)) (node (lf 8120705049) (lf 117660227125306) (lf 8120705049) (lf 8120705049)) (lf 62127843418185) (lf 136905372803303))) (node (node (node (lf 172037) (lf 132507192058031) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 3424627) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117039) (lf 136903762043033)) (node (node (lf 1204243) (lf 16980484317) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 1187847) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 52232909938767)) (node (node (lf 119307280507017) (lf 3211535) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170915) (lf 16912621692) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 14966579355) (lf 3457353) (lf 14966579355) (lf 14966579355)) (node (lf 103916399648923) (lf 131954281152576) (lf 103916399648923) (lf 103916399648923)) (lf 5704933395) (lf 9150666052579048063176))) (node (node (node (lf 1122313) (lf 1657386792662171728) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 3416479) (lf 3288670247) (lf 3288670247)) (lf 12953559217) (lf 12765570287955625001034)) (node (node (lf 14161240211) (lf 17114587327) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 14228185172) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 17114587343)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366241173668) (lf 138548666662936) (lf 103366241173668) (lf 103366241173668)) (lf 14832738507) (lf 1044961022799544484)) (node (node (lf 7084274890716363292816) (lf 3539285) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860077) (lf 125358553464916) (lf 68723570860077) (lf 68723570860077)) (lf 1744981) (lf 8781713157805590528170))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 10200743941) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 999920078253867162)) (node (node (lf 117108525670547) (lf 16980582593) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 16912539772) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614661) (lf 1827025)) (node (node (lf 1286173) (lf 3375413) (lf 1286173) (lf 1286173)) (node (lf 434201) (lf 102266661453876) (lf 434201) (lf 434201)) (lf 6375989319) (lf 135805324288199)) (node (node (lf 12013854883) (lf 3342687) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021021) (lf 126458467762266) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573217428) (lf 132507057873069)))) (node (node (node (node (lf 1204357) (lf 69826572574799) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 3162479) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823350956079) (lf 17047568510) (lf 69823350956079) (lf 69823350956079)) (lf 9076770979996205891734)) (node (node (lf 1695903) (lf 3080313) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 15435874309) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 121510733455517)) (node (node (lf 118207768879251) (lf 3547567) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827363070096) (lf 14630920282) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1486230763086635074) (lf 15772459235)) (node (node (lf 2214846491) (lf 3490115) (lf 2214846491) (lf 2214846491)) (node (lf 33539064487963) (lf 15704997946) (lf 33539064487963) (lf 33539064487963)) (lf 14027448525) (lf 136904835915945))) (node (node (node (lf 1220741) (lf 131407411994799) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 3252619) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299262110) (lf 136903762026697)) (node (node (lf 1812127763) (lf 2089087) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 10201653272) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 69825364451359)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 98966247473176) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436448843) (lf 1603336999258325028)) (node (node (lf 8191210140627843104918) (lf 3195211) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 116561655005256) (lf 105015911211163) (lf 105015911211163)) (lf 6107586627) (lf 9150666052579047833768))) (node (node (node (lf 6198790635083801870468) (lf 1657386792527724592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 3359103) (lf 97318121824393) (lf 97318121824393)) (lf 4765294659) (lf 12765570287405265141786)) (node (node (lf 29139004465171) (lf 1148553160883421374) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819243183) (lf 14630838362) (lf 12819243183) (lf 12819243183)) (lf 7896134315035445444742) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366241058964) (lf 105564391079976) (lf 103366241058964) (lf 103366241058964)) (lf 14832738501) (lf 61029808365639)) (node (node (lf 3422855203) (lf 3473751) (lf 3422855203) (lf 3422855203)) (node (lf 68723839311901) (lf 136353669906516) (lf 68723839311901) (lf 68723839311901)) (lf 1531274456545771588) (lf 1941613))) (node (node (node (lf 1679517) (lf 203416228479026) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 12080021509) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 1810525)) (node (node (lf 117110136316053) (lf 16712081601) (lf 117110136316053) (lf 117110136316053)) (node (lf 91880723694654925561987088) (lf 10201735192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614601) (lf 14832836769)) (node (node (lf 6241361947) (lf 3359031) (lf 6241361947) (lf 6241361947)) (node (lf 991297) (lf 117659824472116) (lf 991297) (lf 991297)) (lf 14027448519) (lf 131407143297191)) (node (node (lf 8338730055520019054755) (lf 3375461) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472877) (lf 138553095848026) (lf 139101174472877) (lf 139101174472877)) (lf 1761367) (lf 139104127639757)))) (node (node (node (node (lf 1335431) (lf 13503521126143398363182) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 3375473) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 138555109113976) (lf 8523341883) (lf 8523341883)) (lf 119311441764553)) (node (node (lf 139273) (lf 16712016089) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 16107044869) (lf 4094042157) (lf 4094042157)) (lf 125908377215173) (lf 16980353237)) (node (node (lf 963853893275631750) (lf 3227913) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187619) (lf 15436226662) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 15504007363)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051482) (lf 139650460008506) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14027432137) (lf 132506789388457))) (node (node (node (lf 73735) (lf 140203773452463) (lf 73735) (lf 73735)) (node (lf 783718705347707014) (lf 3449251) (lf 783718705347707014) (lf 783718705347707014)) (lf 1144019321196232862) (lf 14564270233)) (node (node (lf 10134659219) (lf 210015244501054) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 12080701492) (lf 3288719403) (lf 3288719403)) (lf 98531217785703672605851654) (lf 12913288357382577569822)) (node (node (lf 972865490711117960) (lf 3227925) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 29140480991253) (lf 116558433779736) (lf 29140480991253) (lf 29140480991253)) (lf 5436448837) (lf 128108474425509)) (node (node (lf 10805829789) (lf 3211601) (lf 10805829789) (lf 10805829789)) (node (lf 855787295844155546) (lf 126457259802696) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295916739) (lf 131407546245291))) (node (node (node (lf 368657) (lf 132507192074417) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 3473791) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 121510733439179)) (node (node (lf 46732801155093) (lf 17114833089) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 15436144742) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (node (lf 516119) (lf 119858042454056) (lf 516119) (lf 516119)) (lf 1695823) (lf 1612349146651181094)) (node (node (lf 6644097059) (lf 3440987) (lf 6644097059) (lf 6644097059)) (node (lf 106115557187765) (lf 125358687682646) (lf 106115557187765) (lf 106115557187765)) (lf 1531274456545656852) (lf 68727060930637))) (node (node (node (lf 385041) (lf 1859795) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 12885426181) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 68725718605901)) (node (node (lf 7822230220957683957892) (lf 3162371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 12080783412) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 1777873)) (node (node (lf 10805813403) (lf 3391803) (lf 10805813403) (lf 10805813403)) (node (lf 4362510377) (lf 15704948788) (lf 4362510377) (lf 4362510377)) (lf 14966972619) (lf 8781695141208057757862)) (node (node (lf 55528894308389) (lf 3506533) (lf 55528894308389) (lf 55528894308389)) (node (lf 7084401006900703232156) (lf 131956697071716) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1540282755446358038) (lf 139104127590605)))) (node (node (node (node (lf 1597603) (lf 132507192090831) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 3482023) (lf 56627600613411) (lf 56627600613411)) (lf 8523341855) (lf 16711885015)) (node (node (lf 1187977) (lf 208915598770268) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 16912449541) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 139103053717709)) (node (node (lf 1677910037) (lf 3260685) (lf 1677910037) (lf 1677910037)) (node (lf 417811) (lf 16107315312) (lf 417811) (lf 417811)) (lf 120410416439491) (lf 8634112179769926238370)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559987) (lf 119859653066816) (lf 105016045559987) (lf 105016045559987)) (lf 1728595) (lf 136905372803273))) (node (node (node (lf 1122439) (lf 9372026984762365821102) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 3187075) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12953575613) (lf 1794139)) (node (node (lf 10403111059) (lf 17114783983) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 12886007872) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 14967070879)) (node (node (lf 50029725442067) (lf 3162395) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464594523139899412) (lf 126454038577176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 128108474179749)) (node (node (lf 106113677893785) (lf 3391829) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 138551887888456) (lf 35738222026805) (lf 35738222026805)) (lf 14430134419) (lf 131407411765419))) (node (node (node (lf 630829) (lf 16175177905) (lf 630829) (lf 630829)) (node (lf 1044931881915957412) (lf 1089543) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 13356277955) (lf 122610245066907)) (node (node (lf 86321931657363) (lf 17114734785) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 16107233392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 14967087265)) (node (node (lf 120409073868947) (lf 3178801) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228177943) (lf 131952670539816) (lf 4228177943) (lf 4228177943)) (lf 7449747535) (lf 128108608643271)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 136353804124246) (lf 103916399665325) (lf 103916399665325)) (lf 119311307415701) (lf 13429734148748914294828))) (node (node (node (lf 9961593105864873607174) (lf 17114800375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 14227767301) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 12839352759550854397980)) (node (node (lf 2080579607) (lf 3227907) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 12886089792) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035209) (lf 1859683)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (node (lf 8120606761) (lf 139650057355316) (lf 8120606761) (lf 8120606761)) (lf 16040845519) (lf 132506789404901)) (node (node (lf 95119098552483) (lf 3424615) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298010295745849426076) (lf 15705358438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311441748167) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 548883) (lf 69826572574823) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 3244397) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356244511) (lf 16108044400) (lf 35738356244511) (lf 35738356244511)) (lf 9076798002144061571270)) (node (node (lf 1433735) (lf 16577781975) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 14630821978) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111478853827) (lf 14832853149)) (node (node (lf 5838725143) (lf 3449251) (lf 5838725143) (lf 5838725143)) (node (lf 8855234388183685070992) (lf 14362001425) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769480) (lf 6913024035)) (node (node (lf 14832607389) (lf 3359043) (lf 14832607389) (lf 14832607389)) (node (lf 8120508441) (lf 119859250413626) (lf 8120508441) (lf 8120508441)) (lf 12396576851988690042896) (lf 132506789404873))) (node (node (node (lf 303109) (lf 140203907735759) (lf 303109) (lf 303109)) (node (lf 6912532515) (lf 3473779) (lf 6912532515) (lf 6912532515)) (lf 140200686117023) (lf 14564368585)) (node (node (lf 1543675923) (lf 16980484285) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 1105937) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 69825364451415)) (node (node (lf 88520954912905) (lf 3244303) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 17046683665) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 59930162274341)) (node (node (lf 12819095703) (lf 3490121) (lf 12819095703) (lf 12819095703)) (node (lf 103916399583387) (lf 136352327729216) (lf 103916399583387) (lf 103916399583387)) (lf 6107619411) (lf 9150666052579048063144))) (node (node (node (lf 40134926082057) (lf 1657386792662171696) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670245) (lf 3441021) (lf 3288670245) (lf 3288670245)) (lf 12953559201) (lf 12765570287955625000986)) (node (node (lf 7748434236364146507923) (lf 140204310388927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122169894) (lf 14362001415) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486173379) (lf 17114587295)) (node (node (lf 10404224882845128286226) (lf 3277089) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366241173652) (lf 139648178307096) (lf 103366241173652) (lf 103366241173652)) (lf 15906480331) (lf 1062975421309026468)) (node (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (node (lf 68723570860061) (lf 126458065109076) (lf 68723570860061) (lf 68723570860061)) (lf 51132995625029) (lf 1071986469458493610))) (node (node (node (lf 1286277) (lf 811091) (lf 1286277) (lf 1286277)) (node (lf 32438747504683) (lf 10201636888) (lf 32438747504683) (lf 32438747504683)) (lf 14161600707) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 2072817) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 17046683655) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125765) (lf 1826977)) (node (node (lf 2214830107) (lf 3391797) (lf 2214830107) (lf 2214830107)) (node (lf 991285) (lf 105565196386356) (lf 991285) (lf 991285)) (lf 7449731143) (lf 135805324288167)) (node (node (lf 15235080355) (lf 3514795) (lf 15235080355) (lf 15235080355)) (node (lf 106115557138605) (lf 15705260122) (lf 106115557138605) (lf 106115557138605)) (lf 972894631594852500) (lf 139104127639781)))) (node (node (node (node (lf 1335429) (lf 69826572574767) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 3285391) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956063) (lf 136355548954736) (lf 69823350956063) (lf 69823350956063)) (lf 9076798002144061472918)) (node (node (lf 1695919) (lf 16712130793) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 15436128358) (lf 4094009387) (lf 4094009387)) (lf 125908377182403) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 15301640209) (lf 1466419) (lf 1466419)) (lf 1486237360290627659) (lf 15369789635)) (node (node (lf 2080595991) (lf 3178821) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 131953878499386) (lf 34638576115739) (lf 34638576115739)) (lf 14027448521) (lf 128108608430249))) (node (node (node (lf 1351813) (lf 140203773485263) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 3375481) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689390) (lf 119311307448473)) (node (node (lf 3422773267) (lf 69826438225983) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 11274616839) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 69825364418639)) (node (node (lf 972865490711134356) (lf 3358995) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1482805) (lf 102264782405656) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 1603340847750348836)) (node (node (lf 1318945) (lf 3244363) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 117661166649416) (lf 102816351084699) (lf 102816351084699)) (lf 6107586579) (lf 9150666052578913616040))) (node (node (node (lf 7379382255801213173892) (lf 16175194349) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 3383707) (lf 128104984289447) (lf 128104984289447)) (lf 5033730115) (lf 122610379350227)) (node (node (lf 46731190509587) (lf 17114833145) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040468655) (lf 15301640199) (lf 16040468655) (lf 16040468655)) (lf 8486430125394151096454) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3309861) (lf 120407194837147) (lf 120407194837147)) (node (lf 417831) (lf 109962437656616) (lf 417831) (lf 417831)) (lf 15906480325) (lf 61029808365607)) (node (node (lf 6644080675) (lf 3490135) (lf 6644080675) (lf 6644080675)) (node (lf 68723570810925) (lf 138552693194836) (lf 68723570810925) (lf 68723570810925)) (lf 1531274456545771540) (lf 68727060930661))) (node (node (node (lf 1679533) (lf 2023651) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 12080685108) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 2040001) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645356941328) (lf 11274616849) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128107668906183) (lf 1810641)) (node (node (lf 4093878293) (lf 3424567) (lf 4093878293) (lf 4093878293)) (node (lf 335897) (lf 119858847760436) (lf 335897) (lf 335897)) (lf 14966989007) (lf 135805189808295)) (node (node (lf 1351717) (lf 3391845) (lf 1351717) (lf 1351717)) (node (lf 139101174472861) (lf 139652607492186) (lf 139101174472861) (lf 139101174472861)) (lf 52232641470535) (lf 139104127639725)))) (node (node (node (node (lf 1597575) (lf 13503584176538181550126) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 3408241) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (lf 136903762043093)) (node (node (lf 270353) (lf 136905708339416) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 16107217008) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 14832803997)) (node (node (lf 963857191877664902) (lf 3178765) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3557187603) (lf 1916945) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 15504007331)) (node (node (lf 6375596055) (lf 3162439) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455803985946) (lf 109964048269376) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16174948557) (lf 136904835899593))) (node (node (node (lf 188423) (lf 9372026984762366017742) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 3473785) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 16711884953)) (node (node (lf 10403094675) (lf 1720444884026638398) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 12482723847) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 14967070935)) (node (node (lf 1269787) (lf 3277077) (lf 1269787) (lf 1269787)) (node (lf 4094074917) (lf 117657945423896) (lf 4094074917) (lf 4094074917)) (lf 6241787981) (lf 130307497681093)) (node (node (lf 106113677910169) (lf 3244369) (lf 106113677910169) (lf 106113677910169)) (node (lf 846779546229620890) (lf 15705112648) (lf 846779546229620890) (lf 846779546229620890)) (lf 14295916691) (lf 130307900137643))) (node (node (node (lf 630801) (lf 16175177961) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 3506559) (lf 128104447385737) (lf 128104447385737)) (lf 6644359235) (lf 121510733439131)) (node (node (lf 46732801187861) (lf 2089209) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 1916935) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 102815008776339) (lf 3244331) (lf 102815008776339) (lf 102815008776339)) (node (lf 319511) (lf 125355600674856) (lf 319511) (lf 319511)) (lf 5436465227) (lf 1612345298024710182)) (node (node (lf 3422904355) (lf 3490139) (lf 3422904355) (lf 3422904355)) (node (lf 106115557187757) (lf 126458199326806) (lf 106115557187757) (lf 106115557187757)) (lf 119311307530437) (lf 68727060930605))) (node (node (node (lf 647185) (lf 1859763) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 12885991488) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 68725718605853)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 12482723857) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906181) (lf 1777825)) (node (node (lf 10537361557) (lf 3440955) (lf 10537361557) (lf 10537361557)) (node (lf 4362510361) (lf 131953475846196) (lf 4362510361) (lf 4362510361)) (lf 16040714443) (lf 9076843046387410583718)) (node (node (lf 55528894341157) (lf 3539301) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697964) (lf 136354743648356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1540278906820018198) (lf 139104127590573)))) (node (node (node (node (lf 873787397950718084) (lf 132507192090799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 3506545) (lf 3154452519) (lf 3154452519)) (lf 106115691405487) (lf 14564384921)) (node (node (lf 1319057) (lf 208915598770236) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 16912523388) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 139103053717661)) (node (node (lf 10330320810210796666888) (lf 3293453) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959840803) (lf 16643981329) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 1876069)) (node (node (lf 12819112095) (lf 3375433) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 125357211287616) (lf 105016045559979) (lf 105016045559979)) (lf 5839167571) (lf 136905372803241))) (node (node (node (lf 1237127) (lf 9372026984762097385646) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 52233044189211)) (node (node (lf 12013723795) (lf 17114783935) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 13422362631) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 14967038159)) (node (node (lf 50031738724379) (lf 3195163) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995749) (lf 15704719384) (lf 103915996995749) (lf 103915996995749)) (lf 7315628109) (lf 130307497435301)) (node (node (lf 10805813401) (lf 3424597) (lf 10805813401) (lf 10805813401)) (node (lf 68723839311931) (lf 139651399532616) (lf 68723839311931) (lf 68723839311931)) (lf 14698569923) (lf 129207851638955))) (node (node (node (lf 9887797121271134814212) (lf 16175145169) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044928033423917192) (lf 1187845) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 2089153) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 16643981319) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 14967054545)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396149972701069334) (lf 136350717116456) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5302214727) (lf 135805726957799)) (node (node (lf 12013838499) (lf 3342685) (lf 12013838499) (lf 12013838499)) (node (lf 103916399665309) (lf 138552827412566) (lf 103916399665309) (lf 103916399665309)) (lf 121510330671253) (lf 13429788193594314162220))) (node (node (node (lf 1302673) (lf 16712130791) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 14228168788) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 12839492372788972978204)) (node (node (lf 47830836387863) (lf 3293443) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 13422362641) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 12684894365) (lf 3309885) (lf 12684894365) (lf 12684894365)) (node (lf 8120606745) (lf 105565599039546) (lf 8120606745) (lf 8120606745)) (lf 8781650092566125297862) (lf 136904835916005)) (node (node (lf 99517145063587) (lf 3457383) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808193998979228) (lf 131956831289446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122610110881991) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 548899) (lf 62129856897103) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 3309933) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823350956091) (lf 16644915320) (lf 69823350956091) (lf 69823350956091)) (lf 8191327264458147414166)) (node (node (lf 1695879) (lf 1144050661371723990) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 15301640197) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 121510733455565)) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497320592) (lf 14362484822) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443753096) (lf 13060754226330580041762)) (node (node (lf 8117414157133615939732) (lf 3391811) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (lf 12396716465226540220432) (lf 132506789404841))) (node (node (node (lf 565253) (lf 140203773485287) (lf 565253) (lf 565253)) (node (lf 6912598055) (lf 3506547) (lf 6912598055) (lf 6912598055)) (lf 140200551866543) (lf 16711885013)) (node (node (lf 1812111379) (lf 16980353213) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 1187975) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 52232909938719)) (node (node (lf 119307280490633) (lf 3260687) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824099) (lf 17046839422) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 1603340847750594628)) (node (node (lf 14966579351) (lf 3539273) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276715) (lf 138551351017536) (lf 105015911276715) (lf 105015911276715)) (lf 5839151171) (lf 8855486620552901755048))) (node (node (node (lf 79790579942186610048679940) (lf 13577312605488510795824) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 3473789) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305052832) (lf 12765570287955624935450)) (node (node (lf 1220629) (lf 140204310257855) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 14362402902) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3178789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517749035156) (lf 98967321215016) (lf 99517749035156) (lf 99517749035156)) (lf 14027432133) (lf 1062977070777794724)) (node (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 15705210964) (lf 68723839311925) (lf 68723839311925)) (lf 51132995624981) (lf 1062978719843958954))) (node (node (node (lf 1417349) (lf 811059) (lf 1417349) (lf 1417349)) (node (lf 32438747488291) (lf 11274616837) (lf 32438747488291) (lf 32438747488291)) (lf 15235342531) (lf 990912328639266970)) (node (node (lf 99516339658901) (lf 2072769) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 17046757502) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 14832836817)) (node (node (lf 1946378261) (lf 3424565) (lf 1946378261) (lf 1946378261)) (node (lf 532521) (lf 109963242962996) (lf 532521) (lf 532521)) (lf 7449862223) (lf 128108608413863)) (node (node (lf 12013887651) (lf 3228003) (lf 12013887651) (lf 12013887651)) (node (lf 106115557138589) (lf 131956025983066) (lf 106115557138589) (lf 106115557138589)) (lf 990909030104334484) (lf 130307900350669)))) (node (node (node (node (lf 1597573) (lf 69826438291535) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3309935) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 138554572243056) (lf 4228341807) (lf 4228341807)) (lf 9076798001593970114710)) (node (node (lf 927837191354318982) (lf 16712130777) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 1916933) (lf 7315234859) (lf 7315234859)) (lf 117111747322053) (lf 139103053766813)) (node (node (lf 118208171532435) (lf 3178761) (lf 118208171532435) (lf 118208171532435)) (node (lf 434227) (lf 15302008932) (lf 434227) (lf 434227)) (lf 113813212455107) (lf 15369789603)) (node (node (lf 4228112411) (lf 3195205) (lf 4228112411) (lf 4228112411)) (node (lf 94902964506261946789871642) (lf 136351925076026) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 132505178595529) (lf 136905372803301))) (node (node (node (lf 1613957) (lf 140203773485231) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 3408249) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689374) (lf 136903762026649)) (node (node (lf 5570256915) (lf 210015244632158) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 11275395112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 69825364418591)) (node (node (lf 972861642219094152) (lf 3473683) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33538661834789) (lf 105563317338136) (lf 33538661834789) (lf 33538661834789)) (lf 6241755211) (lf 130307766132963)) (node (node (lf 10625473221738958618640) (lf 3342667) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 855787295844221098) (lf 119860189937736) (lf 855787295844221098) (lf 855787295844221098)) (lf 14430150867) (lf 131407546245347))) (node (node (node (lf 7379454313395251101828) (lf 16175194345) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 3408255) (lf 128104447402121) (lf 128104447402121)) (lf 5570601027) (lf 122610379350219)) (node (node (lf 46732801122323) (lf 17114833137) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 15301927012) (lf 11745452199) (lf 11745452199)) (lf 8486466154191170060422) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3227943) (lf 102814874558611) (lf 102814874558611)) (node (lf 417815) (lf 116559507521576) (lf 417815) (lf 417815)) (lf 15906611405) (lf 56631493189671)) (node (node (lf 2886000675) (lf 3359067) (lf 2886000675) (lf 2886000675)) (node (lf 68723570810909) (lf 139652204838996) (lf 68723570810909) (lf 68723570810909)) (lf 1531270608053633044) (lf 62129722662989))) (node (node (node (lf 918828892453732484) (lf 2023635) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 12482723845) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 68725718605909)) (node (node (lf 6641530511650192507012) (lf 1974465) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 11275477032) (lf 97318524526761) (lf 97318524526761)) (lf 128106595147913) (lf 14832771233)) (node (node (lf 6241361941) (lf 3522871) (lf 6241361941) (lf 6241361941)) (node (lf 991273) (lf 125356405981236) (lf 991273) (lf 991273)) (lf 16040730831) (lf 9076870068535266394310)) (node (node (lf 55528894275619) (lf 3424613) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971885) (lf 126459138850916) (lf 139100905971885) (lf 139100905971885)) (lf 52232641470487) (lf 132507057823949)))) (node (node (node (node (lf 1335443) (lf 132507192090855) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 3441009) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705567) (lf 139654889193596) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764505)) (node (node (lf 401425) (lf 2072701) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 16643981317) (lf 7315234853) (lf 7315234853)) (lf 7822338331541218279556) (lf 16980353229)) (node (node (lf 963857191810515078) (lf 3195149) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483379) (lf 1917073) (lf 483379) (lf 483379)) (lf 129206375243971) (lf 15772442819)) (node (node (lf 6375858207) (lf 3211591) (lf 6375858207) (lf 6375858207)) (node (lf 11584825526706189451290) (lf 116561118134336) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16174948553) (lf 136904835899561))) (node (node (node (lf 319495) (lf 9372026984762366017710) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 3506553) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738356260913) (lf 136903761928345)) (node (node (lf 12013707411) (lf 1720444884026638398) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 12483354682) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 14967070927)) (node (node (lf 50029859676187) (lf 3211543) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074901) (lf 119856968712216) (lf 4094074901) (lf 4094074901)) (lf 7315529805) (lf 130307766132933)) (node (node (lf 10805829785) (lf 3342673) (lf 10805829785) (lf 10805829785)) (node (lf 855786745484361882) (lf 131954818023496) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698602707) (lf 131407411962059))) (node (node (node (lf 368669) (lf 132507057856689) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 3539327) (lf 128104984289417) (lf 128104984289417)) (lf 6644392003) (lf 121510733373595)) (node (node (lf 83417800140907063963435012) (lf 17114800321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 1917063) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 14967087313)) (node (node (lf 120407194820755) (lf 3309867) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228276263) (lf 126455112319016) (lf 4228276263) (lf 4228276263)) (lf 5436465223) (lf 1612349146650951718)) (node (node (lf 6644129827) (lf 3178845) (lf 6644129827) (lf 6644129827)) (node (lf 106115557187741) (lf 15705227350) (lf 106115557187741) (lf 106115557187741)) (lf 121510599237829) (lf 68726792429645))) (node (node (node (lf 385055) (lf 1728691) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 13422362629) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 12483436602) (lf 132503030849705) (lf 132503030849705)) (lf 119310502109321) (lf 1712289)) (node (node (lf 12684861595) (lf 3506491) (lf 12684861595) (lf 12684861595)) (node (lf 8120705077) (lf 136351522422836) (lf 8120705077) (lf 8120705077)) (lf 14966972615) (lf 9076870068535266164902)) (node (node (lf 88253503491431971867082756) (lf 3359079) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697948) (lf 138553766936676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1540282755446259734) (lf 9298240007368016167116)))) (node (node (node (node (lf 1089541) (lf 140203907735783) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 3359091) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 136903762043081)) (node (node (lf 1450129) (lf 208915598639164) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 17046683653) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 9298154428528259072156)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840787) (lf 16644186232) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 59930162520133)) (node (node (lf 10671579287) (lf 3408201) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 126456722931776) (lf 105016045559963) (lf 105016045559963)) (lf 6107603027) (lf 132506789159081))) (node (node (node (lf 1368199) (lf 1974385) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 3375485) (lf 26940786663461) (lf 26940786663461)) (lf 12953575601) (lf 51133398278171)) (node (node (lf 14161207443) (lf 17114718431) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 13422878792) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 17114587351)) (node (node (lf 32437673615379) (lf 3244315) (lf 32437673615379) (lf 32437673615379)) (node (lf 99517816152213) (lf 131951596797976) (lf 99517816152213) (lf 99517816152213)) (lf 14027432139) (lf 1062977070778040516)) (node (node (lf 12953329821) (lf 3473749) (lf 12953329821) (lf 12953329821)) (node (lf 33539064504349) (lf 117661971955796) (lf 33539064504349) (lf 33539064504349)) (lf 14698569875) (lf 1071986469458690250))) (node (node (node (lf 1286289) (lf 16175145137) (lf 1286289) (lf 1286289)) (node (lf 1044931881915957384) (lf 1089553) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14161584323) (lf 120410684874907)) (node (node (lf 117108257235091) (lf 16980582641) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 16644104312) (lf 35737416622121) (lf 35737416622121)) (lf 1477224663142154248) (lf 1827033)) (node (node (lf 981871590655615122) (lf 3309873) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 532533) (lf 138549740404776) (lf 532533) (lf 532533)) (lf 6375989323) (lf 131407277777095)) (node (node (lf 15235063971) (lf 3211615) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217476) (lf 132507057873125))) (node (node (node (lf 1433745) (lf 16712130775) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 14362001413) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 14832853205)) (node (node (lf 5838675991) (lf 3326211) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607917) (lf 13422960712) (lf 132504104607917) (lf 132504104607917)) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 14832378013) (lf 3350935) (lf 14832378013) (lf 14832378013)) (node (lf 4362412057) (lf 109963645616186) (lf 4362412057) (lf 4362412057)) (lf 1712209) (lf 128108608659657)) (node (node (lf 125905424130211) (lf 3506535) (lf 125905424130211) (lf 125905424130211)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (lf 119311441649815) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129856897071) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 3342701) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 16913350780) (lf 8523358271) (lf 8523358271)) (lf 9076798002144061571222)) (node (node (lf 1433759) (lf 2039929) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 15301910628) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 139103053766869)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497287824) (lf 14630469649) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 15504023779)) (node (node (lf 1302559) (lf 3457347) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (lf 114912858317001) (lf 136904835915977))) (node (node (node (lf 1122437) (lf 131407411994831) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 3539315) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 14564368537)) (node (node (lf 3422724115) (lf 139104060407996) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 10200743943) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 69825364451407)) (node (node (lf 720660063086346376) (lf 3293455) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 92369177608216) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 1603340847750594596)) (node (node (lf 14966841503) (lf 3162443) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276699) (lf 139650862661696) (lf 105015911276699) (lf 105015911276699)) (lf 5839151123) (lf 9150634525732254580904))) (node (node (node (lf 110512261243017) (lf 1657386792661942320) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 3539325) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 12765561280206010400794)) (node (node (lf 46730922074131) (lf 140203773386943) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 14630469639) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 140202699612375)) (node (node (lf 10404369013426501156891) (lf 3195173) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 846776247694688404) (lf 102265856147496) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906513101) (lf 1892455)) (node (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311917) (lf 131955623329876) (lf 68723839311917) (lf 68723839311917)) (lf 51132995510293) (lf 1071985919098699946))) (node (node (node (lf 1417373) (lf 679987) (lf 1417373) (lf 1417373)) (node (lf 1342097980676988962) (lf 11275378728) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14161633475) (lf 999919527894007962)) (node (node (lf 117108525703317) (lf 2040049) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 10200743953) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035271) (lf 1810649)) (node (node (lf 4093878299) (lf 3522869) (lf 4093878299) (lf 4093878299)) (node (lf 532505) (lf 116560312827956) (lf 532505) (lf 532505)) (lf 14027448523) (lf 135805726941383)) (node (node (lf 15235113123) (lf 3342691) (lf 15235113123) (lf 15235113123)) (node (lf 139101174472885) (lf 136354072559706) (lf 139101174472885) (lf 139101174472885)) (lf 990910679573102740) (lf 130307900350637)))) (node (node (node (node (lf 1204359) (lf 69826438291503) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 3342703) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 139654083887216) (lf 4228341791) (lf 4228341791)) (lf 14564384981)) (node (node (lf 1187857) (lf 136905775456473) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 1917061) (lf 3288703013) (lf 3288703013)) (lf 125907840344261) (lf 14832804045)) (node (node (lf 711652314142883974) (lf 3211529) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 15435874321) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 15772475619)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051498) (lf 138550948364346) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16174948559) (lf 132506789388489))) (node (node (node (lf 1105927) (lf 140203773452495) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 3424633) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287591070) (lf 16711885001)) (node (node (lf 82814444134824463330082835) (lf 210015244632126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 12080021511) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 12913148743045081579550)) (node (node (lf 972865490711134344) (lf 3522835) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33538661834773) (lf 109961363914776) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 128108474425541)) (node (node (lf 106113677910173) (lf 3178833) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844221082) (lf 125357748158536) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698586323) (lf 131407546245323))) (node (node (node (lf 237585) (lf 132507192074449) (lf 237585) (lf 237585)) (node (lf 97318121808009) (lf 3441023) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 122610379350171)) (node (node (lf 46731190542357) (lf 2089213) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 15435874311) (lf 12819226795) (lf 12819226795)) (lf 8486466157489772093574) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3162411) (lf 120407060603027) (lf 120407060603027)) (node (lf 516135) (lf 117659019165736) (lf 516135) (lf 516135)) (lf 8707854109071898132676) (lf 1612349146651181126)) (node (node (lf 3422871587) (lf 3391835) (lf 3422871587) (lf 3422871587)) (node (lf 95507501207548606221221916) (lf 119861129461846) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12544200348022960848916) (lf 62129722662957))) (node (node (node (lf 253969) (lf 2023603) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 12483338298) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 7822122132367603810436) (lf 1144052860462170304) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783085) (lf 12080021521) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013061) (lf 1810593)) (node (node (lf 6241624093) (lf 3359035) (lf 6241624093) (lf 6241624093)) (node (lf 991257) (lf 126455917625396) (lf 991257) (lf 991257)) (lf 13893198023) (lf 9076870068535266394278)) (node (node (lf 55528357437477) (lf 3457381) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971869) (lf 15705342052) (lf 139100905971869) (lf 139100905971869)) (lf 1540282755446358086) (lf 132507057823917)))) (node (node (node (node (lf 1597587) (lf 140203907735787) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3457393) (lf 1368103) (lf 1368103)) (lf 8523341871) (lf 14564384969)) (node (node (lf 663569) (lf 68726792364093) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 16644087928) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 16980353181)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 16107044881) (lf 417827) (lf 417827)) (lf 129207314784459) (lf 15772442787)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 117660629778496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8855378520966094717072) (lf 128108474212521))) (node (node (node (lf 581639) (lf 8855513644349823500462) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 3539321) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238779502624) (lf 9150562459341049888920)) (node (node (lf 14161191059) (lf 1720444884026638398) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 12885426183) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 17114587355)) (node (node (lf 32437539397651) (lf 3522841) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661720085) (lf 125354526933016) (lf 33538661720085) (lf 33538661720085)) (lf 6241755205) (lf 130307766132901)) (node (node (lf 12953329823) (lf 3375445) (lf 12953329823) (lf 12953329823)) (node (lf 1548349) (lf 136352864600136) (lf 1548349) (lf 1548349)) (lf 14430134467) (lf 131407411962027))) (node (node (node (lf 630813) (lf 16175177937) (lf 630813) (lf 630813)) (node (lf 792726454291169416) (lf 1105925) (lf 792726454291169416) (lf 792726454291169416)) (lf 97322144410151951708749891) (lf 122610245066955)) (node (node (lf 83418980732527781374738436) (lf 2089201) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 16107044871) (lf 16040583343) (lf 16040583343)) (lf 1477224663142154308) (lf 1827037)) (node (node (lf 120409073901723) (lf 3522863) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228276247) (lf 15704850472) (lf 4228276247) (lf 4228276247)) (lf 6376005711) (lf 13208364209366475784230)) (node (node (lf 11208532131) (lf 3195229) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 131955757547606) (lf 139101174472891) (lf 139101174472891)) (lf 121510599237781) (lf 68726792429613))) (node (node (node (lf 647199) (lf 135255098540210) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 13422862408) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607919) (lf 12885426193) (lf 132504104607919) (lf 132504104607919)) (lf 128106595131529) (lf 999920078052524192)) (node (node (lf 14832345243) (lf 3522875) (lf 14832345243) (lf 14832345243)) (node (lf 3557105689) (lf 138550545711156) (lf 3557105689) (lf 3557105689)) (lf 16040714439) (lf 9076870067985174806694)) (node (node (lf 88255274378863047984037892) (lf 3408231) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401632412) (lf 139653278580836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12617996332616565440534) (lf 9298240007368016167084)))) (node (node (node (node (lf 73733) (lf 132507192058063) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 3391859) (lf 6912548903) (lf 6912548903)) (lf 140200686117051) (lf 119311441666201)) (node (node (lf 1712273) (lf 1711436585126035516) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 17046741118) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 1826911)) (node (node (lf 84122774184073) (lf 3162383) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 16912449553) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 59930162520101)) (node (node (lf 12819095707) (lf 3424585) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648939) (lf 15705047104) (lf 103916399648939) (lf 103916399648939)) (lf 5704933443) (lf 136904835670185))) (node (node (node (lf 1630343) (lf 62129856946257) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 3391869) (lf 2751782949) (lf 2751782949)) (lf 12953575585) (lf 52232909905947)) (node (node (lf 12013756563) (lf 17114718399) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 14227767303) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 14967038111)) (node (node (lf 50031738740763) (lf 3277083) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 136349643374616) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 1062977070778040484)) (node (node (lf 12953329817) (lf 3490133) (lf 12953329817) (lf 12953329817)) (node (lf 68723570860085) (lf 119860995244116) (lf 68723570860085) (lf 68723570860085)) (lf 8043744303020015894674) (lf 1071986469458690218))) (node (node (node (lf 1417361) (lf 132506789224625) (lf 1417361) (lf 1417361)) (node (lf 1044931881915941000) (lf 1187973) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15235326147) (lf 999920078253867210)) (node (node (lf 99516339626131) (lf 2072825) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688745) (lf 16912449543) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142137864) (lf 14967054497)) (node (node (lf 981886983818403986) (lf 3326257) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 434217) (lf 139649252048936) (lf 434217) (lf 434217)) (lf 7449731147) (lf 131407277777063)) (node (node (lf 11476983971) (lf 3318163) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021037) (lf 125358956118106) (lf 139100906021037) (lf 139100906021037)) (lf 8117540287063797563540) (lf 132507057873101))) (node (node (node (lf 1695889) (lf 17114783975) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 14362386518) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681079912863791333380) (lf 14832853197)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607913) (lf 14227767313) (lf 132504104607913) (lf 132504104607913)) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 12684861589) (lf 3522881) (lf 12684861589) (lf 12684861589)) (node (lf 8120705065) (lf 116560715481146) (lf 8120705065) (lf 8120705065)) (lf 62127843434569) (lf 128108608659625)) (node (node (lf 99517413499043) (lf 3539303) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592315) (lf 138553901154406) (lf 4362592315) (lf 4362592315)) (lf 122609976631447) (lf 9298240007367613317292))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd622d853f09350fce1fa806707e5366e2d786609b3322746cbca3d1b2b242c5248c429b2702ec08743e987d60fa26c8c5470a8a1cf26c7c821045e1dba6c6c5490929361630c8bd09aeb18bc30c8baa9a8b152424d4ce98e0e1d02345c68d0d15329e0df812e8db3329c36c8d70995f0f9c1a14a61897a1db24dcc61519d11b666538d750db229f46c28a71194e35145308889145a24044dc8d0114f2189c6574d8586d2329a657cd4514c203d40748c23837e04aa36ccd4514c2186c6538d7501ea34845408d8514ea009400f86d914f232bc4db89b912162404524899d09b6127c305869f0d7a2a741a888b08db3351453080f514ae00740748c230db1362e24287409b1332144444d859b0a29a41b18ca69b0b329c6a28a611b0a29f46c4862b1b0136266538d8514fa3514530804701ea04b40748d819b0229e26c3c2f904bd36166538d4514c203d4023861f025e06fc1b48a709b0708a412d4d819afa34026bfc5cd1afb26e44808d7b945a22226bcca4f1aef240c44449a1943226826bac36314d135ce6668888920b26844828a33111135c61b68a649adf1f2439e4d6d8dc604ba6b5ccd114591b6609585e10db2181a6b4c407115d359e387876c994f2a54653835d1a85358e44c8cd7999628f2653ca9514d2335c43e888b1a86329c53e4cd7952a335c6a18d6311220d4c1b28a650f2a1e2468a8a85151229d437d84a9197e35643a94cd7952a335c6a14d659006336266bca7d152a358c44880f5069a0d9453287950f1234545428a8919ae29d26b1cd4514c2358631988929abf101c4584d5d996e17ba6adca31138d33ae52589c2994f356c6a28a61080e18cc449887b194e2a2453c8d01136e242c5248cea994f21bc52d801d01d2329c1a182a70689356e4698a9c9ab332a44f449ef93de22bc4828a509aaf16242a74d5589521d3a6a9c70910ed354610487910e121f7439f4d238aae348a6a7c279185221da6a6c31f07a20d026a2cd4506de2a52494c9e111ff01e447f89289a970efc1c84d4990e61efa690c5b51a41351e5448cbf150935161b38d4391d629c26a0c5070c8d34fe1ee88a69a7b05641da47ed8fda01b269dc80d115934e6524890b13d21ca266accd5194934de3e4889a997f00940118cbe9a6b124439e4d33985e26ea698c8031a5f1bec3a74d2d8df61d4a695c6fb10061d42694c4bf0ed9349e169808c98d331a45244d25893e1d3a691c5591159258e52089629a431acc3034d1f948227aa68ec87d1939346e40188ae9a331a3c68bc48d0bb9240e4818a2e927328e449c4d158f3e224a689c1a7085d34464588565115d343e367808c9a1b0c7c1d7493b947624ea685c7cb194534262f785631159341e40488ac9a0b242c52488b09a070f741d74d01804a008467d4cff84121e5c39f4cfd892601b267dc59b0b9933e61dd889c99ef1b1467ac51d0ccd33ce24385dc8fe71fcc0364ce39102338a678c69f115933be5168ced948228fa657c025004232ba675c8e7115e200c5484ce98b5a1822673c41f1889339648089f699af1bec66b4ce38b5a183c35e860699c31b243064cdd8b5e337266fc51f0ccd337633e866092cf24244b34cdb85fe097266cc90b149222ba1f4c3e900d926fe48389be99af0094011801f0e5227a44f5890b120228744ce886909b6166424f860899ab17344dec9ef143226f2669c99d19a329044dc4ccf90fa18644494ccd915e28ac665ca4b149133263e58a84998f32a45154cc5945e28c450a4cc38d8e1832660c4a70e9d32fe37d8728929b28a44a6496f921625ba65ec4bf1959268e48389a2997712b42f785650e9d32e645b8cb7938e32d65188a4e996712fc3b949979452265a658c4a909b532be2ce85cc995b16b4308860899571df43b94ca9949627d2653c86f10da17842f18343030615240364ca588f21ca2651c6fb0e4d328624985d9068e0f9464fc3e300d932762d686130c0d326e3a0873f0a961fbc0364c998e821cfc2a58494991f15dc6474c97906215dc0464c9584f21f1a649c22b0f121dca648c87b10ed323e16b808c991b05440ac8157191a006c136827300da143c0464c8d82a2055c289851900da09a40464c8b84e60ed2644c5430cc9321e43a83a10cc132164f58a411459320e0818101186d320650c89fa98ff03142e546d19102109c36888c898fb0ebc0d3866098f705643304c7994661c9463bc90513dd31d623c85c898e731a44e14c718a9a1ef2637c87f18db1c3c43b4c6b819a172a634c90b136d319e3a1873d0f2a0832632c5bd0b76006a345c68b00d9318e1f08c4898c30c94193801a98bf1efc3e382ab0a8601b262ec2d303d1316e4908c5980b623de47b891498af23c40034c558e2a147c3e24c538e2a1c5c00d4c51819a313e0698c4d800e016c4788a39122525a652589689897247c51c89ae98931fac3f4806c988f1474365865e988b0c7c1e883ae988710444574c418f9630fe1e2889a987b12fc3014c3b896a30e628c846a986f088c1128c35800e01e447a8a3b124130ce490807898632264617c903148530b622f845b0f7930ae1b48ba0985316dc2dc801a984f08ac3b94c2581c6178a611c8750b6216cc074801b184307ec1a24c1f81d2178a60ec2090e81306660b8c1906da0da41048b4898370d9c57c4c198682305e1b1836916c5) (ReplayFast.packedGroup 6 0x28f45258a491ad139fe3e58e7e937728c44dd4e83875621da740c05d1b5a19a43bd87810f0e2c3458c8afd1cca2c843e5867d1602166c73fc4790b9230c661889ba9c33210470c8a129cf328c44f64dad80ba1a046d64e359cf229426d6cdad1c6a2c7430c8b049ccf1eec3334dad8dae2c1471a8b1d10fa01742da8603164219a447388d311d62c645928af9080e0d745788dad115e29345208a3f113233e458a87cb15ea39545864dad963216d44018e75162213146d6490b8f96242c698499f9462267a71acb051cce38d458c4e7d81c60d0a4b6c98112d939ee5188a4f115d39e6640874e9987005c05c8cc29cef1eec1da4e75900639ce588870f162939c605f815a9ccf399c30d8dc89cdf220c00b84c5021e1832736c6fb0f96368a735c8010f7d399e02e86d71cce2c442da88830c06131458a870f06c636b45784e6988f217426d6ca5f154a36b443b4e679cca2c843348e67164a0da446d8af89ccf027404d8803111228b45178a41146228fc527889d115e0edc1fe8407088a2be2732c68100b9398e2228e6187fa22ba452c10f1b261a7605c83ae80bb017403088a50d3a271e46f88e5138d229634888a498a7314c43b4e5f8bde1d3c72ecc811391396e1948876996b1bec4018869115a32d45104e319a6237744584dd59bba22b2452c8a5161a1b9c58486d70cd22c847028b190f9622645218a3113f238c458e88d311d637545928af9160a16b443e86031126127c6988b110f122bb41be837115d238845784e31914a2c347028b19164219a4703c7cb1b4d381647688e7138d37b604f809d0f9238c44304dd58b462c84586805f00c2239c4698b190ffe2c943e586a3113228f452589cd14921904456850710023752480c22b0edd22966f686e7114a0174030869d164224043348e071c09396640087bc9c6b23b471a4e059c0a2c7272bc4390681381e2d688e711d621f47038af89c9b20044574e079632393457a8e071b3a2bc458a8e55863e354a703cb19147a292c52484071c0d39463bd876e9c9b101467c8a3d14962924703c8af10062c443bd8892920324046f6cb251baf234c46d89c79c6a2c72480cb09114a19a448083b7160a1a8c2d18b21113a290c51e8a311496271c52488b106a217c2480cb05114a2c8458486691bda2be44758b1d111228b44808dd69bdb2c1458486a31152168c4528b210cd2357c5268a41139e190c09984331c0d229645288e31631375e35185a3145a28bc5158a411462292c4e78a4f1bad22964678e51163a22844528e4d0dce2c2436b8669164a1a444728b0115f216744448d6b145a28bc515846d148228c452589cf149e375c3518b051ad2297c552807f00c2200c58a8b110e121efc44187430f7a07642908c29098a180a6ebcdd70c8622c4185813307fa0e2c6f64e519c9a394458a4e539432285a728c07d00be297c03f80610fc61c243df87bd0a42006422d846704f61cf4633831f1c9f222c43b4e4d9c9a237c58e4e4d91c6393c4508e4c9c9f01f403f87090e0e20da726cb090cd239345888691160216744728af91c9e11b46b5c8891ad61722727c73d0efe0dfc5764e4d91c601f403f8747119e20ea725c8810c05392619188769c8f16b43014e458e0e08243bf87409c8710144574e41895234ba71fc803095238f66ae88ac8b7f005400c85be9c771dfc39e4e3986b21d52491c92300f1369e6d388889c6f12a42f94cef99de222271ac36915f138ce3138dc89c63205458a4e2f889e1422716cd9310ed38ae00b8159198538a62228c189c2f21d428f8c550756199a480c9010f92385a713c73d0eba11aa712c7cb0e49388e1b48b1c9c43026c04c862d1c05387e44c87cb16193876334889c9c370efc44e490b93ea242c51e88989c33240470bca3f1131385640188ac9c2737743aa4e119082383e5248e0d94962842705cb1900fe01f43e487cb161a2c543bd87091c1320ec3de4e07964a01f403d8af9085e357c524890b147a22741db83c507762bc46868af49c0b026c04c836306de2bc457486151c0703a40984e0199ae22726ffc8991bfb335c4564dfb900637e66bc88ac992b1c5c64a4db9893e36e26fbc0e3068d37d66e688769be707c46514df18f6e0ed26f7c90b145622226f6c3af15e937ae40088ac9bd308f44214de78ef620ea6f2c7c90e49378e30e88929bc3087c3a84ddf843e21a43a88ce599ca287a4b5ca3112d537765278ddb946227e26ecca53137e17226ebc9cd143a29243208869115a141c37c88010f7a2c526eac80316222c546e9c70f0f79374606285ce9b9f1c2458a4dcd802a005c38c4dcb938a290450f4c738b3612a423c85ef18e617226e4c36f15d1371e1db889c920f241c4e585f09b8b33ac5154dc38b36370607e85f09b7f26dc07e890b138617c26dec2e7108536ee2cd85c89b7320043a74db78b7a056a6dac59b0b9536ce6c487269987148c333497f9102330a484c90912fd227e699889e985f30bc4f64db188ee1c926d7c5a511e536b61908323003536ae062834491eb28ec47a4c5b98b601e26d4c0fd0be533ee0688cfa9227244c02d4da7986228ba6d2c59b01a2172a6d1c4790e49315e18988f391e6315a6d0c4a90bdd367e44480d1146a26fc2e54d9d878a227267bc5b519ed283603c8811124e277c50648b3880a22ca4d3ca39134d)) (q (ReplayFast.packedGroup 6 0x3be640088ab1df13bee059817301e13be62fa849f0ee13bbe0ec82129dd32f04771cc8d1da53b760f081df075902f64758bc90ff202f47674ec59c1e210a4fdc0470c6a04ba34ec0fd166117fe65b8dc0817b17fc2f48ac113f602f44378ec508821a747714ec590d61e5c5608b0114f63be41ea83d300da123c39e87e517893b0e0238504817b27ec6468b670f2e17fc76e8ac10bd2224c31a8111064e02f47614d0f99ae226a4fdc5ff0bd22b0468784410d3a04540ce89fb10de0eba4fdcd0f08822b042ff85e90d3a04540ce8c4516ce04445e089fb1dd23b72687cbc113f617fc2f48d0f17863b1443d8eee9d8b27d45e48ac10bfe17a477d8bcb14f61f2c7628113033222242228a2d076e290451f889a9d8b011c31881bf026211140588ec49df70f5c77cc4450d3a066408a4eef95823ba45988111017231141b08b669dd318d44494ec785360eb2687c9f517821bec3a389fb0bfe17a456088eb1792343c0888113002a021c4448239146631dc7774de3904a23224fdc5ff0bd22b043c5879f0f3a2f0c5e38de3088209544fd8bcd1d8e1a744378ee3822a06741d749fb9792200c44488e513f61f2c5e54ec797922b04468869d179604543e58889034a27ec40088c89bc71e7c5e487f90f3e2f24687c1bf0fdd17fe5de85ff17861e2c7718a7b15822ef42ff8bc3097e1e2c77d888316023b1c1798ef91bc62f243068d0f179a3ba44008d671789343e45e8d0e9df7220c4388c2718513be676382f3177a17fc5e188830f1612fc77c8bc90ff22b045808a7b0c3e011c08585030a0202342a2856b093616dc3014ef78dc61112763ca7b16022b045de85ff17863bdc5988ec71df3220c3c58de29def220c3c584bf0c3e011c12f825d0a06075c1168c290c12180c085856b01193bd611187030ea1343e4408d0e9de7348430385b902b93b1e1b78bc88bff17fc763898a9de3145c32f4c4b989601e2777cbc104b207ac39387cb1dcd343e3688d0f11913bb643a8c291dd709e41d64ee98d3e37e2773c8e517953b9643686048bff17fc7674edf863e0eb22ffcbbd1dbe17fa771cc8d16ce3b8476e4edf991a2d9c76f836116613b8643e8de29dbf32345b387970c3e3b6476ec36317913b6643e8892991b08246a645ff9d8e17fc4c549f591da2f1a452c199088622924c5cbc90ff30dbc59847c1991a197a34ec3270d3917fe3a38bbd158229ec30f8047021217fc5e382ff0f3a097c12e81d7003608e425b82cd05aa140428183f508be215c3e08bc48bff2ef4084804702162f047638bc911b62f342698b0114f617fc43787f917960f5c1d683af13161f244538bc502ee09c4345815c9317200c76c47f9979a200c5e486fb0e8e2b0453c8abf0f96262c0df88af069e1fbc69582f3088227d41d681df047117fe5e088db177a3b1c5e48edd1796187c5608a7b0bfe1fe443a8c6118a712dc30147f987ae0424023861f02162b0453d83ad075e314c61485b504f2077c0ec815d04b61fe40dc813098a7042462945ff821217fc629831f1da53b765e68803008e2f243e58ed9911227ee37d8a2d1466290450c89eb142e27ec39388430ea207ac76c4edb8d8e232276cc2db1daf085c12b4ed58b6a21da769c36316cd3b1e5de899390fa3b1a4c5c8030df6293c5288ed1146228644c589ed13f2285c51c87251a6221044c984490aaa12ba768c8030df6293c5288a31143227b44fc8a170e4a34c44208531089211f2767c047037e18c40974ecd998e222275fcebf0e9d27d64fb89f51482292c4f58a110e4e210c0f582db04ad3b2e3e5889a9d931f2c75d4e0d9c1a27d2763c79f1bc53b161e883d501e13b0e6a98bc49d83168c5df4ebf90c617ca75eca2f1462293c4564ebb90863ae644d8df599da284a3fbc3b5075a05d462f47ef86c62d9c1e884448fdb1fbc3f647f58fea01ac3fb40c1818237d23fcc181114e214c3fc4eb79472264a75aca3113f21d42629cac114f6314c5e24c9d862a10441c847f980d2019c3fc442d8346069c64e442b885a021c2154eb3895222246e285f49d631064757c6ad11613ab67088c429d57219471a88ae9d531d5473dce7b13f11a6e34d869900d91a5634a869700d93a9e1a2834102fe03ba752cb8907762e7a64ccc99005a1d0250fca1f10d13a8e23c8bac9d4307f439f4e9f8b92334c26d4d27807a349a74ec59d18e93a6e2d686130bc13a660d1860c9d2f21e44408bd89d2b198433184670a453a4e37d8bf899cb12a44348ce50e9d3a4651c891e9bdb116c2914d598e9e35643924dcb90d2372c2f7405d962239945908e0b163a2c346d6805d0cd219f4580859b111235ac516847914822bf451f88990f962c643c18dec941328e45044def9bde270a4dec5c9137a1ca2747ce5d0bdd382e02e86811c153a3617388489d1719f402e4e898df63892740c21f0ea9382e02e867d16422c046d68e81162217a404f8099154a01fc33486e711a623ac4738b2515f22c647058afd1d122c3437d87cb1216226424f8a4309fa28c423689ed0e493a263c985050a0612142684e0b9d022c445928b19100636b42cd805d0cd212a44858b0d1d12292c4db8a3d0b9222646ce8cf908da2c543e48af115ea1c2439e8e0b063e222c32888769d13270c4fa8a490be61d541ac88ae9d0f18bc4494e819d0221ec37388929d0b) (ReplayFast.packedGroup 6 0x330a715c0131cdd363e2de8e2a91e3008c47849f58e1227d2681c31f1a05325e3898d8e992700fc64b410580660412175c09505d506b604981ac81af008406b42e9812a0ba20fac02303e907de01181f6844f00d411344af806e12ba259c037096512c601b84b088ff009423f447d804a11f22c1c0970b0501163898c92803f007c0224585812e161206ac02101a93bbe3c98ee09dd30a6c777442d90fa10b2716c09d1c5936360168d8c9a8b00b46a24d938076364a65ec8831979134601f84d0899300fc26444cd807e1332267c03f099d132e01f84ca893300b424c404d807201322cbc09f0b2d03b601480ec81df00a407740f1805203c2181c09d06050c0604e8300860f02741834309813a0c220e0c09b0381012601c8048809700e40254c8f807e323a087c03b021d044e01d8112822300ec0884237807a08da118c03d0461045601d8114892b00b424a40f3805203ca182c09d060908560158214846b00f411a4239807a08e2119c03d0465126e016849a892f00b424b449d805a1272109c02b0425083e015820e842300ac108420d80560832773c0291df537b629f8dec87eb00b41fa4ee38f2a224a478c6fb0e021c0c00381f711e228e44a24e2d85320c12632c7090fca1cfa4d9c06b07f5263e023812e817b23b45e388eb179226cc43680bd083e2f345608b010836107404683fd11ca2f2c4c78883177a3ba43e588891206290c5278899116219a434f86a3177e2f144f6c51d0cbd263e4728bcb178e23ac5e48bc31dc62f044c787cb13d930a61fe8d729493161c27e4a17898e1dda4fcce0f115d27b637d80bd083e2f3440183fd115e293c5288a31143227b44fc8a170e4a34c4517c4d5108126ce47688eb17923b8c5e380bd11d62f2420f8bcd07fa35cc4758bc9178223945e587cb10022f144448a2f146226cc38780bd083e2f344728bcb15822c0420d841d011a0ff45218a4f113222c4334869f185215bc26387c7177a0ea43518a4898531a7c3878ac114f61ddc1158c29177a1a8c5df851d18c930a65608a7b1852180c306861b1c593b4628e870f104e1ef2632cc650cbd29263318bbe936723ac5e48ee911da26ca51fc51d0af526ce5e186fb11d62f2405e841f179a0ff45e3880313662ea44728bcb0f9622bc5248a4f1e0621024d9cbc311d6134c773898f817a107c5e68bc710061bec5e48ac11602106c20e808d0aa20ff457f8a790f9622bc52488411da2293c526898f1462290451489ed147e26cc39288990a6e160a78cc4bf0c2e13ea78bc69f0ded3c5630b86029e27105c4574f11808e04c2694c8831a51259651889649e1f220c43b4f0d8d462efa783c2070e7d3a4613482d898c3121423549f58fca1ef429f873c93d706841d749c38fbe1f84036492184e20eb248fce9100f124562548ebe914b15243a147ef8a7e1d0a05ec0bd13e91f061e6889c817b23ac5e4843304762bfc55f88db179a1f045de8889145a28cc5178a41143228c451f8a17149e02f44728bcb1d62247a05ec8eb179202f45d487c1177a22245158a4b138628bc5188a4f1466286450b8a2d148228fc4f588db179a2bfc55f880b101223945e58eb100f2248451d891513ae1fbc16d8f1315fe29e444d8849113205bc2c0867900b61a8c2d18293079617bc5b384d5191a1cac5e047c19dce236c5e687c111d62f2463088a511062f0c3f782db14923c4c4214a49942a28445188a4b13f229244578363069e2d9c6958c8d17811fbe4758bc90fde23ac5e48445037e1fe2452c8eb17923c4c3e088db179a23ac6308bc9114a0b6c7864c6195822c0453d880110062f0c5e288830e1e1db43b784c7098a08b4115808d00361afc0db8153021a06a23e0cee711b62f344758bc915822c0453d8c6110da21bc7838bbd110a1dfc4448bc1145a28bc3e58a41146228fc527889b11320edc33483af075a3c3c456869f0d461f02787c8eb17921f2c05e8ba9111228b45208a3f113622640b783b7145e28c45278eb11466286450b8aff14f22afc405880900f2248451d891506de2cc40df844505b609444248d4d0b022d9c1e5805a9e0f318441e88eb179202f44418f069237016c4ef891a98c323ac46d8bcd179202f45d4843304762bfc55f8c61177a22245168a33145e290450c8a31147e285c5278eb11e1e247e45788ad082e1aac03c891f147225647888f138f963ba2788c89b10860a441744f0f911228bc5188a4f1d6228ac52589c31466286450b8a2d148228fc57f8abf1002202c4018809178601e45e2877f12421c3c5e08a3b0f96275c44d8899076e05bc1b78b31037e111416d824b10921ddc2c0849f0cf23c2635185a30bdd3bb6431872498c323ac46d8bcd18c22f2477682db1e121dfc5e087cb1e1b210c785cd7714293c264758bc9107a02f4783cee30f413c160c086f69ddb23ac5e488a5958222943f7c4430fdd229622286e30de606f40df81b7114a181c7798d4f90ea0eba630cac1160229ec400880317862f143878d4f1dda0bcc1258777098e13140468c610fee0ebc13c81530035353e5608b0114f60f5462f839f1a9d3bb677684450dc61bcc0df88a50c0d3c0e51889ed13f21c9426a8d309d733ae442047c18f822efa780c6fb178123d647a800691ef0ba402d88f712b535266a483ac9dff28a44c74efd876e0eb24c6ca3b1319))) (q (q (ReplayFast.packedGroup 6 0x16942f742e385c61f4c4215023940a1f62810cceb1335407e3bd8ed8a03b188476c501790f6405a80dc0f51f3540662cd85eea02f18d453b501588a612c2809c61d187929ee43d8a7aa0231014458500f814a0e5a806cf030cc93ffe7ff865ea0171f7439e500994ae1f12803ca570e7d401638b88768a5b190c2968648a007142432450018086136a7ffc1a10cc9250e48c89429ffb05cc05980ec9ff705cc2f24ff98efa34a27fbc7e3114d3fd63f187429fe709843df4ff184ce0e5a7f7c3c111360a341c74fed882a104c6194a4b8fae292a7f5c0e103093fa6578800f0026004450e4a8b951621da7f3c5ad0bc53f9666b88b09fc7062c05481449fc30ae41334fdf8cf223f44ec4fdd86c22c9a7edc01113c93f660088a249faf071c14482669fab30bc44d4fd38146169c2f84fd18e121d0a7e7c4df15f53f3624885dc9f97169c05485f09f93122c2ee4fc7927e05127e2c0d3067131ae2d08c6a9a131aac6844fc38ac617ba7e0c6ab1aba34ea7dfc87b0eed3ef65b9880316dd3eee23c84da9f731e0c6944fb78df632927dac6ff0dfa23d27d9c59f0b4223d27d8c1df04f53ebe2cd8bdc9f5b0e447d5c1330cc13ea606685cc9f4f3e6c5824fa588f21caa7d1cccb1df53e864018b9c9f3f2e6c7bd878d10062e827cec71704de1efa7cdc59b0be13e662cd89849f2f004c007803c9b2b36545154f95814a05127c7c7070fba3e3a7c9c7090fce1d0a7c8c7071f1f1de439f4f8d9a3e3e2e0f8872a9f1330344018bfe9f0f15c46f64f858e0630d27c1c66b1e953e064bb8a549eff200c6214f7d8b3e16844794f7b97361dec5ce45ab8b5623e27bcc7db00b6281a7bbcb0f159e316a7bac5a9139d3dce10e821918693dc630a85dc9edf1d0439e82a904193db617388469ed708c400c81d719313da665b88ac9ecf1e3439f4f658aee13227b1c7070ef621ec3b64f618b62122c2354f5f8e0e1cf27aec4150826316a7adca4f1eb30c544c24f5782823132584cb090026003c00889de9eab0c544e74f53861e273a7a4cf4902853d466658ee89e9f273c5264f4d949a3ba27a5c47b0b913d2649d8c329e8f26a42844f458b4617c27a1cf4306fe0dd45a24f4396920de45b14f4186da0d8c5a24f3f84d61f0a79ec56b0aea140a79dcf2108ca182279cc2790fed3cde5c48b9f07fe0e4279ac0eb07ca0d0a799c0fd0be93cc61b7836d164d1fb63f6806d09261d0a797c2d105aa07a2796c22f0eed3cae13c89c30f7d3ca64e187bc9e4f022c2b88f258f8e296413d4f238aea15c42354f21807e00ec3044f1f834a044a78ecee917113c6e2ba84d09df73ba477d4f038342056a77dcd5f16f52b165628c029dd310444584e6f805600a41a24e2d8e2e38ae190887695cb213442987bc95c316c438a887695bb069408a4ad98e221db256ac32110ee07741a04ad186860d24190820e809b02640264acd86ca2b261b38b26958b1f2c5f74ac181fa2cd255ec01903ca14843e34ab98e2a1c5c00d4ab58bc606042ee4ab1864616cc43b4aad88b6121c5494a83802a0c8c5414aa99c3622643e58b6c954b01a40ad4aa3805600a41a44a9b807e00f43bb4a938f7a29643ff4a8f8e86295e0ec8a5695171c243df873f03ca295a541c0e314ff0d141a182a7041d29ee3148a778f0e224a537c51f08d5297e3148a5d8f26224a52cc7bd053e1f1a52bc29b0419292e0f78ca2947716dc715401b9526006a51cca7f147528c653d8a38945329cc5184a27953628a2512ca97144d288e54f8a2494432a3c5114a1f94ee288250eca6b143d28665318a1c94172a2c50c49e7950e282a4f2ca6713cd278e53789e493bf2a0c4f1404590f601124ebca5f13bd25f652e89d68073009c01c402f94b200ba00ec01d12f929060158ee8811b0b14716404d804e0132024c0270091012e013804a803f0244018801e8027004c046401180220232007c00f0119006e56c801a94772b1400d4a399582006a518cab9003528a6570801a944f2b7400d4a2595ca006a511cad50035288655e801a943f2ac400d4a1d9552006a50ccad10035282e566801a93cf2ab400d49e5956a006a4f1cac90035277e552801a93af2a8c00d40838106006a040c081003500fe01f801a807b00f400d40398072006a017c02f003525f652b801a810b021400d403b8076006a02dc97d00b5001e4be800692bf25f44af407993be01e247dc9df11f52466505891891fb282c47e492f945224ba47cca2911f125265148948926328a44984911945224424e9ca3b13ad26a651d89a892a328ec4a849479476251a4a7ca39129d26165188984939f290450f492d948224b24e6ca41139d25c652089709307292c4c149279496249a492ca4b1249260652589cc8587260416140af930202ba4bbc98112ed24de4c089369257278c49549cb93c6274a4c4c9e31395115e50c845690d3289c4344987944a21a24c2ca2110d1260e50e886892af288c434470593ce1c12497c9e50e09115e4c38456925b261422b492b9312115a493c98308ad0b0e4ab82c2815f24bc0574925925602ba48ec92d015d01e649380789233249403c405b923a016a48bc91700b523f648c805a800f23f400348fb91f6001a47cc8f9000d32860168ca09ab31bec6ac4e278e22389a641c033190530de01a8c36818302fc0604cc38b7a) (ReplayFast.packedGroup 6 0x12ac2568c34a14b0fb41f7806ca147054433250a188b2134284fca431cf21c9284ec5a31309426e5d383ff1721425e43783af076a0a741fd5095875e0a741da5065948631026f4cba706ca2d7a6a1c1970ded28be104873e92f71f2c1738a4d14a233b4729897b109126366de8d1f142525ee3e5889b078e0f241dd889912f614cc03b85530aaa15642ab8fdf122636f42d18939142a284c6ad89cd0c92050c05485f692f7226c44c83c9078e14cc82b490b88f2167423ed0650e49112610487e70fca0d041a2817f00d90c4637f8311130910d61e587d711350d563e586fb1006350c457909506aa1d3c6ac890b13ee376c01285371a3e33b450a8ca31136418c421816f0526246c21a895d12f60ba46f98411079d0d564018d43115e22b437d87cb006e28bc2b08de9142a284c73c8ddb19da328c3928cbf1a562264224847d132a12bc2f5835488fb14dc0e2898d11ea11f42d0835586aa2612841c037210537a64018d43115a15845178037115e42540ca86fb0f96418c420891f135e37a43928c77148a226429985829bd3158429885829a87200c37d87cb149e29345288e791bb633b47298ca30e4a32fc6958de91132226c83188430526071429b82b302de316448d895b12960ba461f81f4945f200c37d87cb1a8622b45278a511cf2394c51787249a8712a4401909b10061f2c84e8843212e32fc4f48c77199628cc52288af1112226c21a8d431529427601b88030df61f2c50a8a13142239e46768ccb19461c9465f8899113622bc149847702de4254841cc592105426e37d87cb20c62c0c50a8a131cf233b43928e6d113211b457f86690b5a426630785dca12f00dc40186fb0f962104421858109aa1c944f48c7719962914457889911364254841816f0522316284ac8030f960af415a8d2b1c1a210a849c82f119142460ce810ea11b1c443898a20a1071584836c195186533f62f085e3030633f264fcf35193d40de3cb80470a0140c639b87390a9d3c964398f24a03f123481b50078022004c01d4fcf837e04c2593c6a71a752a2e26d8aba92ef025c0488fce88a71a8c5e843bd8b3a190a132c30f20da0efc1af8aeb14ca2aac5ac8411077a114c4bb888916b62a2c31986190c5e22c48308d11164e2d3c5a586ad0d46034403c826512aa290c51e896512de0ce47eb838e92ef0efc1878a2d1456240c6768ccb1c36412c45886750cee31644bb4453969a189c3128b2706f62d6a1decaab14ca2bac1df830f08a63d045ad8a8b116241844578d111002200c5ab8b55200e290c51e896512de0e3c1c8818f123201e4619893f12aa3f5c19c83bd019a0514351859d169e26147da901f16a5401e38783bf11361f243e58b530f7e1dec8034a8b8b82299457583bf061e293c526896519da25c470d889b20960e3c1c8866d0cea19dc3e487cb04c22d4447e891b16a640c45ab497792e6293c1c890611a22063c61944539556299457583bf061e2d348488b5b08a642345269061115e3444400880316ae2d544bb8a43147a25944b7838f0722063c48c8079126625547eb8339014a059406b837311d62d224bbc87b0e1e2aac5328aeb077e226c4bb87c90f962d445a985af0ef62a2a229cb4d1556299457583bf061e22c45278a4d12ca356c67689711c36226c825838f072219a40b487d10f963f7c47e891b122e18f40a08933129626140ea81f711f20ce422980c521063a6c08c85f5169d42465558a6515d64244458908d1af542461df830f149e29344b28ced12e2386c44d904b071e0e443e887cb02d223f448d8fdf1266252c31e898503aa07dc19c837b210538f640484a51c79423e0e581f699b3336451e508d877e0c3c67689711c36226c825897707221f44497c1691fbd09962cd83bf061e386c44d904b0cee19d43e588fd122e316449f8c3320c2293c5268d5b130a25c41c7839104ca05147f180030be612a449749778d521a9c1df830f1c36412c31d86710ce60e4462c897718662954830508b8f962102811c91b2045422633886731eb9421e51e89810c8142164bb8a46a107050409d80d6a0db41b41af88df16b942064df8986a0ff0d745a4507d8b362d3283dc5670b2d41e62728459092d41de83b8c32925316bc33e85e08d5f24a435750779f6a260a83ac4610ade1322827cddb1ab6413a839c371174141c61bb8b40a0df22b44018bf8a0db0d7c5ad8f4306be41ae4728b5ca0d326bc2c1506788da03142e6506598ee255a831c097012a211a830c4130fe7202c45747f18fe21fca82fc47509ad41767da89cea0b716b42f05059806e00cc2f950578b063f1602d89b4877b0c3c1de8fc49ff31c1c7fc50558a2e165a829c847076e0b6c22250518c4619f42d78fcc987b185c61e504f89521d3c43185eea09b0f0c44e504b878241263e9889a9bd334ac3e58de91945411e2368dbaa08b0f0444d4a0f941e204210cc70304321d42821c45b208314fc24b503f876e327281ec6611ffa179281dc267071d229638488a50e121d0c39f884d0f1e30b424a50398b3a1722812c4a1204940de2d686110bb940d637d8c00a06716bc34385e09287250c0d65031927e25543848c550f8a145c81381eb067203342e28145130a01d4817c1d504cd40b631a8a5ca05714fc332502985d22122813c73f0e861e4c24a4e35901a129c71a8d3aa04b)) (q (ReplayFast.packedGroup 6 0x1f2c8d551bb8e2e2c528dcc45f08da46cc58e88710df201846e78b0d2362125c8dd8b1923721e742798aed0bc222245168d1f0e5207c458a8af10e2e038c4eb51bba3662c7423686f90f96362439251b9813e027445e8860a36f33b48dac66d113146ce8d988e7163146ce6e78b0d1ce6237c4698b2106aa2c928d8c45f093539d673a88aca35f056433251ad88f246ae39291a998ee291444c51a788be125a8d2cb150e122c328d1cd1f1389468622f9152a33f168c7a7910ea33b19b4580519b8cc22c22161cccb1a0d086e20b880b05be086c16151998b623f226b7c46d1ade22623bac86b0ee9465e2f49192a32b027c04d8f16a327026c04c807b06de2ba48c8c12f026202c408a518f81d217828c6c503214214128c5c7e509121ef42bb846aa2c71dfc8b143eb87d63122820cc2d208146260c08d8d002e03ba8c3c2790f8945fe1a2834102fe45fa8c2c31f0682460e1ec83db00d94606190870d068a0d0439f874102fe152c8bfc2ab00d9317638b87af055231743fb517d884a09dc41688c910d61efa8bdc277075a0b5c3df47f38766196c3e242b5856a1fca8bcc899113a1f441e18912a2ef21bc1d783b503060a7403649cb9396294a8bac2d70862022441c51718b5a45c28b9c70d0e8545c630985dc8b5715340c1806c8b5316a42d5516f863e42b28b6c6bb0af53d263248641031a05a47a4516b8bca1cec1a35169845a1dba6d8c7d51b61459e33e905aa2cb0c8c387886f06422a6c18f8f250a86116c230876d0eee08c472291638f0a1ffa8b0c02500461caa8afd0ff062e23e285ac5af216a366a8aecae90022004c0078a1894c70c34531515b82fe03b28acc4f31b19455e1a280b71d4d327e1728c5a8013002464f50a580124292803c009200d1fc600487f0a15f002485744498012112267ec00919f93e5e0048f968fdb00243f64f2b80123caa79cc0091e71020e00480829e53002479440818012020201dc009007502160048084807b002401e4f2180123c8201fc009007d2a6e0048a9a9e77002479d469b80121a6a34ac0090d291fde00487f6938700244e14ea780123a9a1f4c00907d11a2e004868a9937002464d4c678012319a036c00900d9317e0048c5e989300246244c638012318a8aac18302ee0ec2655c86f10e632aa8a9c54b092d454635188aca29f0dec50c514d8a7e14828a5c2a3060945261ba8a1ca28f05d40ad51459af222c28a1cd791885450614d827aa273002489c513f88f235aa836c55720d944f646f8a2511ca0da4514513b8e1e21fc3bb51399002200c54d8a0aa26f1c3c89ac8830eed44ce0e68226a2631c3c40a8770925732ec255850b125544be2f985610be144b6758891ea2571c3c41490e0a253132c306512781f61a947cd51259ca636f2891c6e70cc1448635488b0a23f1aac69d511d86aa006a88dc66d1ad5445e2d19116a23311c437e8728a22f1a8c2f851159a461612889c90d003d44462058c5aa21f1a8c458510d8b3617ca885c65f221315e43de510790561b2c4645105909a2322119c2d50465440e17383c51d7544060db86f69feb1c247fa50ff863216844e750fd89be136c2aa858488df11bc6264a9f88f22a7c6d1402787ba0d1a004c027001143ee336889ca1f3167433685caa1ef0a246264fe78c2a3f9a87ac94903ed43ce2b0874ea1e3253411350ef85ae10ba876c277084a0ed2875c66d0d463f946ce44a58d5612942f750e98f12224a539c8b11a221aba013c02706ba29ca6dfc59d1b4a1a8c6df50c38f0e430a873c35f13c9439611887769c3b0edc70e50e38ade1dda824c53711313f3e05281429b970f2c8244dc58a6640a254bcdc50be529ae2d785e494c71bec6e54027804e0022014c6751131009e014802706c20d8c5318a9712f318cc7e742b7856e247a004c00914d50f3e47e8979079d39be366865e8013002473750d5930628aa858c3d107592a8e165830280c716742e5402d90121aac45a402b8a6214cc6dd400d82de05ac6da400b90de21d4016400980560034005800900c6289486a8363145229ac8588aa280570024006800b144e00ac4f1831f143a018c86cc3631449433e20c8c329c7b1aac71e402b805643645168ced11360edc1df90e2a17333bc44d402d8c36181a015c00d00160024867801b10e600b401590b8a1c72a8c53550cf91da433a870c2770f7d1c76676871d1131437e2e189cea1bb20547dc471d99a2273c38e85c8a1b70d8c50e50d9801a002c00480631112289286bc1a703420ec286ac00d0016002403190d386d22892868c2ff04bd433e006800b0012018c512836914e543367be894503e9432e46f8a26a1931bf437f88f2a18f096c12f82c7060943164018ebaa187430c00d4a9f90c61732543c6fd0dfe3132533c8910ded019609681b50229018e46f806500c6299c535831f154623ac1fb4a678012002c00688df144e21bc014802706c2298c469863302622a7c44981bf11ce29cc00d837114ce1e543c48a8721870d5450550c18d46357a72fc6fb1cbd42fe3b787770f0e132285ec7cb003542ee23d8473189942e63e487cb0e862a1a85bc983147942d62b88664a167067c21450b1801600241f383d70651416e307905aa15f1f9c3f2806ca15b03a41a150ab80d2019c3fe50a99cba1d4a810c4a9008636a481084dca14f) (ReplayFast.packedGroup 6 0x25fe2da897e95eb334468f8af49b5b00540784c1b8c5603a47884b25878e226a590c6ff038a1c9a58ec32507590af640788af057a2af258cc29318b52c561db8b1199de2272586c1eb1b652c1668f872496033d4451e4afd802e03b257ccddd11692bd677685c895e338044574ae988f635aa55ec6fb0ea127e610a81e893af0edc0f58340813f1f3c489409d880e1bec10f8e7b0ea1023e07e8a4f1ab63e6a03fc9f91b7901f610f8eb480f7118426540618c4e380a02ec05d011e2c0403e807b00fe018458e836715d238841ae8fe881370c7c43b40998b461a8c6d0406186d2017657c88eb163a236c59288ed163202640478b0100ba027c04d88891456332c5788b050c1e16b437b809d0d3e22b45888801162a3ba457a806110ed271e339867118b1018604c808f1602271c02e807f00c22af419385dd13ae2ab62458aac95e3023c5808af911d62c74719919695db20ec3df4aa1802a056a04cc08f1d162c02047c08f1836027c04d807d00f601fc2cd859d160a36b4584861b0d661bda047cc1b013218cc58e8889145a33446eb8b25183602643198b1d0c362c144e38b211c162be43188afd2396472433b91cd011e2c6252dc8b1032217c2047c889145634246658a2d19da347c550808f14b63ac48dc8c3318b2372c3e9904b15e2226c57a82931f4a2c34646836d15d9473e6e58c5aa393375c5928c1b0132186c5828e0b15f2473c35586ad2392375c5928c1b0c662c7430d8b052396271c5908aa1011e296c4448a2d145633b46658899113a0a5c00689132372247a8e7c9c71642306c04c863115fa186c5828dd7164a18cc58e91cb1542023c52d91cd1632222471e8a2d145633b46658ceb1132227445688b10be20a5c006880b0322316a8e6ce0b11da2be204cce0b15f2306c4e38b210136026403e807b00fe23ac58e91971b5a0274584866d1afa172c0628130a397271c5908675239622645218a3d137626044e38b210cea306c04f809b00fa01ec03f91cd160a36b430d86f70d3e1acc584859d0c8214ac2e451cd9c162be460d89c71642166c7118afd0c62465c4758b1ca397271c5908e0b15f21f448e4c8ed1631471e2cd8d6aa38b0f247d3c6771139388e33a84750b91382e7118dd7164a101c04d8c1b0c6602646eb8b251c16027c37b869f025e03d44588a4f149a356c7d389cd19da026c705809f183618cc37b869f1bae271c590843300fa01ec03f86b3085e2c2433690fb1b3a33e41de83b715e22bd40998d0c993f0b8464f51c38fa60b9442151c18c82226428387c90f7946fe38e847ea37b10142ff88b09b9310bc0ef83b498372ba46e48b1d11d6306a8ddc5bb10ed46e64058f12a36f0a4442440fb81f61ab42f851b38522210a7e1c5651f8534266758ccb1a1131ee2de8c7aa34b080c1a3519d9abe35be5278a4d137633b46b785c89a6734cc87c519599de43ea70ad1b714592c4644188811622385459251938776226a73ac5570aca2102739c51f0cbd39961ba8fe89c0b0ddc7f4409d813e026c37b86b32325017602e8e7280bf11e46cf405da3662c744448a2b1996027402e8b21119e238c02f4db9868a02c4753409d8d3e02748d98b1d0e8e0174590887110d601fc6dc8dcf0c06186c4728ae907022be26e7c465099536e604e805d1642399430b91948e47185c265409d80fe46cc58e809d16022c144448a2b19d6166c02e8b211cca21c403e807b0e4603d42f8869f162a1c5c6dc871513ae2c2405c86609b7301745909117119e2c92391d1b3163a0174590809b01320dbc1b18ae915e22c5409387170e2a036c89e409da3662c7402e8b211cca21c403e807b00fe027422f87230bc22c5438b89d701ba038c574837b1fd1367e4448c850e511c8e0308dcf1b72027603d807d00fe027458491b3163a21c402e8b211cca17742f28b150e1e2c444448a2b19d61c5c38a89d701ba2ba4311860f15fa2c1425485a31b51027602e8b211cca21c42f285dd162a1c5c38a89d701661b74330405f963239d4592405d9b9e46cc58e8e051b5a01748ce8b010cd2166c5888b0d00c235ac23c8afd2362027c04c85e900fe22245168ced162a1c5426884fd0c622ba46cf8af119a2172c06291bb10e6017c44e8899076e1c8c1a3809d041d01763a3870700b946767458e04a33705641d94e059b9e381458a4db98c46469a04ed1b3163a22245198c81145a347c37c809f013a02646858db3194a2c643e48db89c0b2c348d98b1d0e1e2c444448a33190228b46688d1f0e2a1c5c4eb887310e21be404f809d013246748cd8e05068a07ac6858db30e522c643e4846d0bca2c046528db995fa1e7427f8db910c13816702887100fa01ec03f80c50166038c3308b0121f22c228cdce0510e621c403e807b00fe2a0c53f8b01018a02cc87c919aa33b46cc58e870f0e2e01f403d805f00fe3fa4109919d06f22bb28cec09d013201f470fc23904ad381658a8e1f164a1c3c3848b11161a0d547028b189c3f387c44a88d700be01843fd87090ffd387e8dc8e1f11ae2c6270fd1b3163a21c48ce85dd1602387c03e807b00fe19b435b8b08a33b1a7c8d98b1d00fa01ec03f919d15fa1af45828889145633ac35b8b090b4636847394e1f99de2c543848e1ea33b46948d98b1d00fa01ec03f87cb111228b467688990d6e188c8ce8b08a357)))) (q (q (q (ReplayFast.packedGroup 6 0xe4497bc6691f554bd612e825b05420c12979c06d09261772978c06902f2165c37b52ef8e261c4401d52ed85420c0a975c62724ca1782974c20306894b9e1a2834314fe40c496952e5841645fc3a152e38976182a379c04d025a1bcc093524f8d72493a970c81b25bf0bd443052dd86460c8451152db858e0c0a82fc02b20bd2a5e2cd8a9711113b9607283428c173b9430552d98cda191a96bc08b011201b40ae851d25aa0c1c3fa82aca5ab217442982aca5a70f941f1806ca5a33a6c8b8817f0a9601b2966d2cd0cc14b3e2d78d9b259b197c0a8851700d94b2e43887c714b23ec2964c5bb0b7a282a963c87d0c26391a962c3df12414b0e1b7836916594b0659d8381173d31361cb839306360c741e183c118994afe0fe8740a57b05047da52bb83f60d027b2c76f1eca1dca844c2030e85271e5168a2b19da332c83089c72112202435388aca11310548259089123e45e24e3ca2b199641845168ced209622c468886a9123e30cc4e39178a57316b42d985b1147221d41b1836f06da2da45998b4f01d2308295bc27500214ad61b18b68a567077c13f808b1e5e4ac63bb876f0efa1322957c3d507a601b2956c8a725570f841ef806ca55321c464a87bf18c60aac2a187fea54f21b4438882f119215d43bb509390da1b0484952a589521a8c5d652a392e23272950c26d07594a7e1a28f40a53b206440d800ea5374a6c38a871713c94a6e3de87c505a220647ed4e8b90e221ac61e43eb81ba3a2a02ec05d07d5317602e8c5c8b5701742d5517780ba45da8bfc05d22fd461602e9184a30301748c050a580ba4292803c05d200d1fc602e87f0a15f0174857444980ba112267ec05d19f91fb602e87ec9e5701747954f3980ba3ce2794c05d1e51004602e8010801f0174007401380ba004a34dc05d0d351a5602e86948fef01743fb49c380ba270a1f4c05d07d11a2e02e868a994301746504c9380ba324a64dc05d1935012602e8048809701740254c8f80ba323a036c05d00d9317e02e8c5e989301746244c6380ba318a94cc297079d4a5e5f4910f18294a5602e8f3b001e004c008803f0ee14a4e02e86890d0a01b2948c8750b6216cc947c34503f600ea0bec0e902f605f485688750bc10026074800884270a9c109528d8e161c34512528b85520d1a7ecc05d00263f62944c871250f152c2a685e4a50b01741048a2f0e82152c8bf5283981e101c5d0528190d621b492a518380ba460a004c05d215a0d1400482a724ff060c1fb527d85560aa41a44ad181ca2b4293dc05d18921efa93cc6030c1a187c08752778a26197a7edc05d00263f6a93ac57324e716d4333897f0cbe49c60bb91fea4df49b430385ad0b7203ba936c0b1021d27ae0d389eaa4d721bc439877315b249a616a8230a4cf17842f28623092d499602e868f0d2601b2931cddd15792be64018af91a5549863428664a4bf01740078013227949763e287bd05a209ea92dc05d0022003c00989e2a4b31ef43e1871724af0b3c13d525580ba12447e6873d0e822ad42a682a900d943a643d90e8a4a715bc2308520a4a3006428d827ca49f017428b806d0d06052c330413790f61e243b740af98b223d40658137015d32ce3c58cb2a49b07f4797524b864e0c9450e5249906223228ffc19d23fd215e42b86f6a48f2dac28e8b70a48b1bec6d1524382f20702920c7790edd48fe23c84d6a47b1df43b7523b82a20eca91cc2710f7d48de02391909f9f191c320818f1f9d48d62cd831521a904360868080a467290c4dd8dbaa463068c061522f88220c541ad522d820e0202915c89919ae357a914c35516e50c0614c8300a44f11e48d552259c86335c8c952238456096a910c6190c05487e23c8d58a43b273c52688b6a437028447952198d5a22c40c885f6a42f017428f851702a205640368c5d010548568c98a0d99ae40422afcccb130222c445686410582157c50652138c66329a908c479241f12a46ac520d862a2d82905c5410a45482685b8898a40f0d7c5a35205834610a2901c6670cbe05dc0ad520197161f2c5c251ff8172056a8fecb7316ce2dbc7368b64a3f701740079006a3f31bec39251f781e204c2627c59f03da313a8fac17f07f547ce02e80110026003c51351f189a247be28085030a8a126a8d6c2c904b94686023825ea317011c12e4f9785aa3cee02e8f968a1b1c54286483590d63cea3bac05d02e601b23b8c7750ee120ce419808b1069457e432915ea30f1bec8d650a7806e429a132c32b04c922963ee88a49ee700d47b9450d8a1a462a556c45f15593dde5448f769e4f15e47934f3b90e23cea836c09720d93cb63898f2ca2771c5c8c3502f904a44ea146c28d205d3d863858f609f630b347d8407b8ade01ea399c733234145060ec9140a12302e4848508d8e1e42328f6c05d0022003c0098a0aa3d70174008800f002628a2530ca6123d30174007801300222a6a693c05d1a4d3e5e0088f96a3cf1a7c77451e583d611b43a251e3802a080c75351e1864a21da8efc88123bb16b443b51db99a236ea8eccded0cbd475e0eb8772a3ab316483651d381d20d128e8c4c9184d47361df889aa39708241a051c990fe21da8cbc23103c221da7a8c77b10f6224a776c59b1cfd3ad60ec820e9a4b349427e4e8b8c561782719c5d11c4303141a44e0b84f21efa6ebc3b72171) (ReplayFast.packedGroup 6 0x3e2c5c25383980e4e0c516897116e2352c5c4443b8876022c04484312793236c21453c7818a4f165e28d7f18094f0e096812f02f203c29e0cbc70b362f5a9dfc5b51c954ef65e293bb8b9a4ee62cd8bd4a76f0fa445353af9702166c5bf53a789e61394301536f8872229a96bc6cb0cc51e0634f93868877022c192843b26de42d41d487810e1a1ce43c8877926f51e069b785af087600641fe846d25ae1e643c084970a7e44ec9d3865f0d3e4ebc9dac1eb18124ec49d9ce93275339e49d453af8b5e197c34f913b216a0e7419293aea763293c45853af8f021e6c1fe8341275b30244588a4f1cf22fbc749872916e207c45ab52d788760ff446b92d70d3e15c489d9386a5af10ec9b790b5073a229c0a883a90b5e006400a865f0a1e147424b806d0f3a23b496b81ff26ed4ea63948beea74b3a4c9cccbef1b3e30129b7c43b00324dbc3cc878d09314dbe35a843b26de00643c784950a7e1de43c887390e1a0c9404593990cc54e264448bfca6df10ec00c83f522764e9c9c5801908760fd49d3846d09321e0c3ce938910e244ec74983fd0cc64dbc1d48801275207ac9d288af149e39e44818729275722245f953a9864a022c9bd53a78d96208c9b75389a276197c34f86cb27114e9660993a39b3e2fda9bac1f11b3d4da604580891a9a10ba21dc32501164da49ba90b50b5e0ea49cb843b0e1a1ce4921c79526f510ee192936926ea16bc9cb90b5073a229c921846d08761a7c2b8913b272b301c7498ac5180630249ca906e88770c949b493750b5e42d41ce81510752006400a865f0a1e15bc24b806d258e13cc27b879f0bc210ec0ee8e4ea7432d749cfc35f16ed4e765af835f16f110ee0458089055a0c1c21d8d4d232203b29cbc71319214dd69b493970f261ad49ba539b97f612a45da539987524dea9cbd3692486006424d83f50932151427287870d6a4e3a749ce9317dd4e5652793719cf24dc29c9c35516d94dee11b81e8a6d3490c192808926f61c3439c9369216a16bc248849307520e740a8887703d201b43b1934f055a4e4617c87a8a6d31ad49bd924326ea13cc27284f10efa4da49c7d13b106615ea9bad38f0e721c349218325003212549ba853f2276198c41983a90ebe07a29c7c7390e1a0c9404580190b6a21dc32f86611106143c1d4849503d21e5c11b537ba48600649bd90b5271e143c32d8567092e13cc9b4c6f7087e4da29c7d37b0b5e490c89d938b0cbd4e36665906f18114e2e34f938987fa4e1e60488b1270b293c4819383911230129bdc6b52486006424c849b09e615149bd86f7087e23ba9c0c6b50cbd4dfe4428876a6fb332c4588c08a6c3334459d8bd519f62f12921c32501160064365924310f24d8438687930e721dec3ca8877046e16bc0f48495075214fc33153618d964dec9218879083e0c9400a9361216a16bc1d4839d02a2197c43b850f03ba469c3cf92d6a6c30064365924309360fd424c854526de13cc3c39360a24b2e7c8928b56a6f74de428792aca6f3198c1ce88a6a4870c94921870d0e724de485a85af0922124c1d4839d02a247243d481e900da092c1565379a4861ce438686cb083e0c9404588bf117621dc2da937509e61394278877d0f2e123c37b857b046e14740f4839b04da01b40bc834726ef3d0c60253758e721c341928019092a14fc2a286630af60ea426693738eca07a29b8c72517dd490e3658019117e490c9b7c65f0b5e126c24c854509ca15ea921c41f0d96022400c850f0a3a159c1fa84970c4624a437b924301d24db6602936b96e20dd45cf53698a1e0c9400c801526ce19841d4839d02a2229c477888b0f261e7c43b81dd25ad4d9e2d7849b0f264ab4477536587c201b29b1c6b903361bda9b0c2d726121bdc0cd88bf002220cc28e913a89df13bc2a28494a27344e4401908d14154ce60418081010a3f6444a88a9107a20e426988010b5e19f44448a2b199622bc45683fd0d3e197c3dc88ef19ba19f42d7892902e64ce40ad8443037e0eb418f8ffca6bf220c304535d9086210444d88990b0205bc1488fdea6b714cc7ef535982a205fc1d953578026003c0c0818310de0d8c1a18a1ca23b44744f3535580da145c7945353863e1efc3ef89c32477460c91d5351834606741da534f85a610ba9a6c19d017204529a5cbff0cda2f8226bc4a90b36135c4d18986a69304c4771804c9ce716ec739440f881a103c619534784120d229a2c6090c0e15d46e753438d7e1aec985c0112615313e6528c6b0ba2313c2e44027863e009a9a0c5af216a37b4332533f9b7617242ce8bcea67b01b49698ee4a67707ec91153398dee17742a28596a66f152496953358f224a12990c62326414cce43b8321064600fa998c87306894c3e383822b261d4cbe383876d0eee1dfc118532d8e1e2094694532b83fa3262994c32306424c52993c20506914c9695c86158c2a463a7f3c0e91fcd4c8e383877f0edd3d5e09d8f56a6431c1c3be9254a63f0efc8e6931da10a0e4298dc6dd0dae177298cc2f304ad4c5e28f87bca62b131401f531380262882986d30926194c467cb8772a61f1dfc3b9530d834e15e416b930b801e004c51153098af2069c16b8010a60f20a441391faa60b252448b53038a3e4972980c2e71d754bfe0bd81c0a5fb004c007801114714bee94a91e90eb221c430652f999f2)) (q (ReplayFast.packedGroup 6 0x514433253bba8a6513c34f94230862022c6f6940107fa11b4a2392d30912020c1918345018a1acc5e28c091162293c4dd93baa8a7508c218940121855146a058345289f4f4c604544d861e4c7aa25c60d0c0618848485445a80a508c218808b1bda10eca00900d0e725114437866528160d14a24cb7106c63012a22c43b201a50149c59444a88f0d24a058664a88b508c21894010e5e430aa21c83923d1510629f845b092950fe444943d971a304c1328b74a80b4ed4806843b08421cbca1588bb280950ee9698346a80b508c86186cb28094ed69da842aa8732e345ba830f072150de07180e107e650d6156806ca8672e3c60a826516ed50c65c0826516d150be2549000a76b1adc9da542d86ca2d1aa15c5bb285316f45105427a75e2e046e08b2aa84b3a941c85423811237b49ea5421861e0ee41c853d396e209945c453b588764ed42dd85bd2802020421453b58cc2197c0cf8ded2747022c21450c390ee198432f80bf2829403621d90c30b5e4fd4806934102b2505432f93a3083650829d1d0c30b5e403421d934102b2505432f869f073a05441d493f507fa11b4a11842f21de4d3c164808308b2120c243845f00da0ab49d18fbf27694e8e0f5869f27464f4c3d5820526d94f4e36e878527a54e8e9d18c04a7a74f4c1085423884a4c4ea069312a8431ad4989541f8c263c82a0acded08b60212a08c5af282a198a8ecd385115d403680690c327ea10c4a0891d8a83b0d8c5bc53a58c4a4e92a0bc4e5270d5056a0585e0a74b4e942f054118dba4d04a058928a74b502c9a051d9a18616bc04591d8a70f116426453799466291444491931745403635b900ca5cf3a949ff500da1864d040cf940b0b5e197c29f845b2019430e97383f521864e1c21d937927aa1ad4a0250c3a70e4b9c1fa93d508760ff4a089415282e430c9d2941b8d6a004a872c78910f643929d2c69f08da4e9424c5419801e006a861c3f518f6197c2dd8499144e288c86189e6a82f10ec9739387282a0fd43cc84990b76117c33283a71c9d5056a0883f507fa1e0463d865f282716ec510541187ea4f54a069404a70f4b9c1fa843b07fa0b5c169841b084a5004332865f02b20e741d38083114e4e1a9d9cc17275b0d745d1538788be27e4236869f270e3efc60493ad11620d0452781eb2765503e7278780a80f0da45ca52e788764b9c1fa93d508620fd4a068aa5280d5036365865f281316ec2de8084a80f4b5ca024aa58026003c552849aa80b004c9b7c00f14414b9e973936f07ea10eca0353eda28e229a9e5c17523fd4b9e04383f50876500433293f10cbe1a7c1fe846d280a1adca0492e7274b1e1c9f652e7810e4fc427b869f05920b4c23692e70f464e940f58256a5cf021c9f8878b08da301c562940b05a60b5c4fc83fd25ce1ddc4378a7f181222c45278a4d1cf233b47a093cb16e9502e05993d0a5cf4fa41fa83fd08da1be44398711010602cc9738c091162293c73c87251e822fcaa04c3f5280f500432f86b7085550164769404a80702e4a019090a80b23042155403a7a204c2a00c5bb0b7a020a9ffcac511354ff66179192a7f70d5460553f18932127400b8aa4a7d313c42a2849ca70701a403583f693f3139422c8498887710ec4fc93f500224e0c9fd93f127d14fee386873927cd4fa69c1843b13f24fd4008842526820e7445385af1bda197c34f832508360ff423693e9272e4fdc9d6ce93275a1e6c6038ac5181222c45278a4d1cf233b4392889b27f32e6c1e28b6ca7ef222c56a53e9a70627e42d7843b1bda197c9fa8011084a4e2a9bed37d14554f4e2f080e927534b0c6025383887627e49fa8011059e0b5c9f4870d0e721efc9d48ded26824f4c0998175114e18946938011059e1c340f482d706420c2c3df93828bf717ec264538387fa4e0a9fac1a7033e366a9f9c2e717354ea62d7801527e54e8e74993a927454fce2f093d126814fa69f493f18e2e4f8a9f4c08713f216bc00c80152682056c9e88069201b4f3c24b49f98876006480689f90e1a1ce49eb93e70022055c0d386631bda145c13c84950f7e1df43c7883aa7cf0c9416993db84e607a29ebc425084e00424fcd00d064a10ec00c83fd08da126c1fa849900d644ec27293d7034e00446938273084a4f6c9f3879f0f324fbc69f93e913f14fbe34f93ed9d2630245f788b1149e39e439293eb958a301a9f3c1a7002210949f353e990e2229c1ce8664a7cf44ec9c553db8d3e1e1c9c353d7a2760c949bc86630cbe055c1d4887110da004469382d7084a07a479681eb274a1e646048bef180e2fe49ccc35518054d8e5af837f174d403600c801526c621c4397849b07ea01a4806865ea6c710ec9eb84f109e64e6439c87970f264f6c6f693e326c600429f2c37b16554f8e16b82cf0f7d4f6e9e993db034e004469382cf03d20c849f0cf4127bf2d6c1af8b74a7bb2d7c609837916f14f6e331814b0022349c16781e910ea197a9ccc43b27ae139400c846d09360fd49ea806927a60054008815b05ae1ef49ed866510da3cb49cc88eb08554ea645893a9149d4e6674981eb27314f6e00a815b0d6e198a9ecc31508f94f5e00c8499092a1c3439c80690a7e4f4e9e993d5834e067c33153d3802a0044693815b059e199443a81e8a7a305cc0ad53cf89e617829e6c30f1a954f2e56291cd168e) (ReplayFast.packedGroup 6 0x51d2a4fd433291e3024a188dbb1376290ca4a549d9a4e1ddaa4dd43d1812524ca188265238e2d9aa4cd2d30681525e0c08183068d522621d867d291151b6044946ca92b2dc470d8b88a9174b4c9a35489a86a1ce4397843b0a92363481387970f1e522ca44549396fe4ebc6b554898a9210aca44949525a60d0405a9492a9135224a4ad3d327b952261a2948929270c84510549183d2020aa47cb7f179a09945b3548b8d021524813866908da522c06294910b32236c6038ea5291d5246a38940b0cce37b404593c8a91f523c5e58d6b1821523e44e8a431376173c5e48b4d06fe2e52a45c5490d0601b4a458875291b4a7c602548ba8e24f24a38808b059e0b242108ded055a199c1f9815b017e0d12a44c3230689521e2bc8012a86b10ec36b843b0cfa50d2a37cbf317fa1beca375485a10a0e3aa41c3bf07762d8aa40c0c3010151fe7a18acd174551f65c28cf9173551ee9698342a8f340ac60354778c1647fc333536f802600449b7547588b622faa39d46f1af62b769f58adca8e302240cf8ded0ccd51be5f98c112356302aa36c08b086151ae5e091c717e527c64f88c77137e28cc4448bc91b762f627f2cfe518115156752889ca86b35142dd83f5002e22fe45f8666a83f301c9f5902b9d2640aa8b7cbcb17b6471c608502b9132379e9b88a4295bb33b4460c899180d22fe0bb819f02b510ee1fe843b15ba22fc815872f0e724f8c460848b0b5e4fd44628de728a60214a11878d0ef620ec3df83a51c9d379e46285af27c631ec9678d9b010a09c41ce83a70f7e0ab46a988510eb620ea462c5af1bce231c46287bf074a21da6f3c5af259e366c13883a70f7e230c6a948c195ba40ac39793e3117e10ec1fe916f1182069ca298de70f2612146824de79182069c45f8add20561cbc9f1916f08760ff4a2094350af2004c6f39422918345bc56e902b0e5e4f8c39c88bf08760ff47398c7b11824ed40428a230a2e5104813877d0f1e3f648f6801b261b200c6b9516fa0561cbc45f8add22de231c46294350f7e195c1d28d52a2df22fc213841f15ba40ac39793e30e7210ec7398c7b118202145148517204e0da47ec5041a3060d1a815c8bf28aa16bc82088a707be0f841ce902b00d94106a35945527ea22fc8b7904128a62b7421d83fd261a120c4f380851446289c98987990f0e006c1aa91eca627288c042869f26254c369fa94530d3e16bc1fe9043286a19944008579261a0ea400987c5143e508c37c886b0e1e47b445b8a4f1bb63554a0f92fca8d71adc8b75041a2de1a7ca2a85af117e2b7421d83fd05ae106c21282cf27c64104a1a887302b2145c82183b309e60fac1db91830bc2038403683df28c61e643cf93a1273a22c45268ced1136519c3e5946997360d745b65467974251961ae8b72a8c74b0ca30d3ad16e945bea2a93f50b5e22fc56e843b1ce631ec9678d9b0cbe020c4f3808504e20e7482188a723e6518451194630f7e1c3c8f6835500361e643ce8fd913ca4b54108916f07062862a31ca23010602141fe8801286e35cc7ec546188762b7445f8c7b1ce6107c514836911a62892a2cc8c310ed515645f8add08760ff41fa93d5235e23048209435118e15e4009869f09320214a2e94378f321e1c41d54358f7a1f0c43883a90cc9410616b8c2d0105230632f866310e20ea43e248bf918241049fa8add0e5e4f8c45f8430a847003c68248bfa0824fd456e88c10e5e10ec35b93e31b3627b40ad806724ae1efc45f84309bcf1e346f3504195ba230439793e3087641040d38f27002640343c981a7001e004c34f83fd0d6e5172820cadd11821cbc9f1843b1ce6403427984f10f2e1e4c9da89ed20814fee8528f4293db16f44f6800ea76b067c04085bd0cc141064f28a250dee10fc1bf8a28a01b51048068494954b05c437b48c1918210ec56e8aa527ea41042185313a28a3f62820c43b15ba2a949fa86b71e7f16bc32f86612086502c9e748c188762b7455293f50b5e11b416b82cf05924f8c79f8c2d20821be43878517010613cc27b83eb0bc2502c0718d9b0d3e2304989879f042223ac46f9436a62716bc2f09313276e10aa989c0e305920b4c1fe842b11da1e8c12b81eb26264e965f98c1318224fec5fe5313a626293c458941ca62739e4394925986de2cda552c3f527aa3cfc55294090cbe3c9c2bc91b100d64962552c3f5154a004c332849b10e24036035925c9e7f0b5c79f925895bb10ec80693a515ba122c9a0815914413416511869f28b12b7621d900d0e724e94a1a94230e5e0ff423693b50ef61e543c9804d288246bc989842f1a9a28842dd801328ae199434f86c515ba0e9c7738c091a0a21dc4cd888f025a4eea989d1af26254ed621d900d0e724e94a1a942307fa4ed4a2a945b0d3e514ca0a945d0b76004c244866507520e740a8936900da0ab417c945f9e823012a2eca25228a288aa2dcc7b2826515aa2cc8b11af22892a2bcc7b282a197aa2ad3b5284610baa1ac08b059e0b24a008ded235e1994041839d02a21224a1a5453801e15c48d75445944246be2de91aea76b1adc212942318f6505498953a5a8464ed42d793a528895146a0e8c12a85f2fe44018c02a80b4b4c6fbc3231bed4eee5d98b5717f22f54a178b3aa76b50149da9423201a1ce4397843b0862022ca008ded288a1e343ca93bb10de))) (q (q (ReplayFast.packedGroup 6 0x536424685e12a061474a8295090e2e1eeca3f94ff046a01b417882d8a9b33f9424d83f500d2197c33287bd0d3e04cc73891ff0df221ac38b860929f253cc9068efb149e29344c294d9275d542e6ee8e42a9fb1ae4a7e55098f7e541495b950704d653faa83c06d04f60384041550581d6038c0368f9d145227941bf8a24aa07197ca768664aa03410c3d388151ba553fe0078fdb1fb20de47f454fd8cc23cfc3ba80b329f73e7404050d3a1a628a2a7cc49b07ea01ac9c18665041e53dea058346a8ff01a424d85e101ce03aca3f520d861a4832a6ec8d729ba16bc2de8d45093612649f483f509e601a4a7494f58cc6350c0ad54f3982653c61b68b5ea9df4d0481994ed8342502aa75c80118124e1445654dda9ba235ca74c69f29c3538460454e786da2d5aa72d3b91afd538e60288891456332ca0f88b0a9c3301478ec8891456332c78e4a8388222e3a032c13115060192a6fc41117115376a4394db8cbe3c9c1fa54d992e2520c64e54d78cc61bdc0cb9410a9a7183c69054cb970a10145cd54b9a086125c2a4865ea93f2e3c2028ba4a83f2e242028b9ea7171a1c6a2502b801e056a7f2cc1106da2d72793c65f1e7e02246f648bb8d6e197a21dd4831e6d0e661fe843b0a9222ec1cc8f270b76116c22c845f271651c4a0f87390f1a1dec815883329463f94009842f07a61ad4333857b075215f415682db293e3022810cbfb176a2d645eb93c120422cf2a4fd42f115e2944729884718053f9633483fd29aa0edc1ce83df0cce1a7c6038fe51139507e21d867d11763c9c9c585bb28e2117c22d839908761524236849d0f321e7c3c385bb2056527c33494b9283d532635a857aa97323841ef842f29aa230c727549f87fa1a2c036815127de199a815c5bb299621e4a644f27873222ec21d8549104640aca4f872f0e721dec3ca90270b5e4a4c79394b0a93f10eca43c5490cfa126a815c43b0a920e64815872f0e72527aa2cc01114414e461939369864a2882793c425083e21e41838f2710ed40ae21d85490732208c45d866908da126c24b85db0d0e1e7c3c393692055379e7498de6a6d30c7c8c18342a0574fac81593a091870c7ca5c48238f1a1e6424b43999186208c2428739117616ec9c5947108be116c21d854928b21a0c0369487272230149b4888510ee0e9c1cc866729aa506a9b4c68300da1dfca6994d500264da47a054d5859e0b2415654d3a3063d029c8c6b30cce0ea41ce83a7055a21dc1648883272210baa43c5bb083e532c333839d074e0d049b6545990461ce445d88c308b610ec2a4868300da1b5c2dd866707520e7496a48239176230c9c5843b0cfa208a9c5c45f08b616ec3e293e3185a0ea433381a7290d208e21d8681104527c65e28bd5238e3012411c8bb118616eca38843b0a92127427993e91046117c22c845b0cd20ff423693eb27161a0c036945913e240ac56e8bff181a30545268d1a93e351642dd8667074e0e741d494d113e2106c009857b0eb621da4f8c42f05920ab40f593eb17de27c439554d19106180aa2cc5bb0cce0e9c212801328b215eaa67c7251a3e284c4218c02a99b4fac4f88bd50e4a51aa9c5d38b2997109436580129047208c33e843aa993199c1d38876a98f0d8c5b654c384e21f12411c43b0a92127445d88c308b61e742dd88230cce0ea462a94c2a98b15ec00954c391da530660294bf973e0dfc5ab48239176230c22d845927d2208c22f81a727164f8c61688190025208e212842700261b2c411857a918710ec33e88c29c4b2fdc6078e25182952f63c8879d092d51c60d39470a977220c43b8327064a3c82a5cc325042152de5bb8361168152d6365882b147d2c165168b0517dd4efe36393bea0830c7c82048c3887622ec2a48d451b1a1cbc39c877d0f2e1e3c461868300da52c49be54b384da2882a58d3e304e21efc3e294af8a3a20eaa36cced286b2dc46ce8b9e918710ec6a28d8d0f1e1e5c39c872f11761524212841f060e50d4341806d04e23c9c3df87c5118619446a954358a924df2a18d1c714614df68c2945e9e4f0e941cc82ac917710ec2a494350e5e1ce49be93e31e4e527c45d4f27803222fc79381a7002522ee45d937d286a1cbc9f1843b286216bc3288d8d0f7a1df43c7946d107550c621d867d0876456445d937d286a1cbc9f1866908da3634272877d0f2e1e3ca5484310346182c442947527ba523ca1e91c7286152b68e394aba8622f72a54c64d0f7a15e441d51598baa4562463c03904ad22ee9be94350e5e1ce421d8549118e22fc45d949f8cfa409a463c64d118e1ef245dd37d286a1cbc21d85490cd211b445f86830cfa01b46c6915909ee1e5c45d85990b7a19443e2826f146235ac51248bba7c622eca4f81a30336108c097947ea94f2e3470d8b74a94b33e45ca549fa7c64f2245dd3c9117651d245fc5bb117d51d643b8e2d0646020245fc0170a3e22faa1fcd8d22b213949df537da86a1ce421d85490cd211b4a3a81a726fa122ca1f94a50f1a1e5435986b50d061a04009806d059e0b24156949f25a610aaa52d475287e4e2aa51c68300d950fe35b9474a6fb10ec33e9475087650d439c872f0a923634813877d0f2e1e3c35b869f07fa528c9be943ea947192c359937f06420c8c51054a19796166c5ed548990de0c841918f20a8eb10eca4480170b76) (ReplayFast.packedGroup 6 0x20eaab0d547087603043cb848f2abf4b4caaecf412879556e0ba8e70aab31acc9e5554d86d22e9aaa3c43b11dd4f2e2da86612796182aa9dc5b5011254d43648660a9234e0435c95350cc14e0628e9380a8e71efc7cb94911075518e35c91008877233c21d52b3871e06340a24e6f97a6370459c4c199192547c33147b9967a4e6c6d4443b81821ce439783990876021c36694732566378c737886d10ea16bc2de88c90102236c3dc8c189fc30e547f083909833030439c849527060d0460c94608f731e5c247937b0f7209bc331814b00d939be1cc843b0d9a0304a3992b31cde198429f94f9117210ec36686611cde14fc1cc80c128e64acc0cb80890e5e51d4a9d84910b2e236c37b862728c554eeaa69440a5671b3404380890e721cbc6f6865f10da21d42d785b50b7a232404088370efa1d7c24a81e900d64acaa39c6cd01120e64882886d1cde198429f8ded102e53e221dc0c10e721cbc1cc95470b5e124c35b8d9b0876311c79b88db2a753cde007814f2a5e01b221dc6b7281604cca39886f11b63cdc21d5557878a2dea79bc347076e3cdaa9dd53b2aab3f64aa9c36923d510ee9068c05111228b44b88c0708762e22aa3c0c10e721cbc1cc86b72a8e21b42de88c911b653fcaa88663288215cc3cb91eb06ca3f6aaa8c15b00d205c424a954d89e613c437b55478d6e197c3309441281613cc27b84f10dee236c0b881c123fe04b2a7fc8751e5e5002a77c067029e020c13d54eb837204a29c5cb5b1e4f0d945d14d43a88240349d5801081833c9c9c580c10b5e16f424d849927d20fd403484f32a96350aa70d30503e9536e1ff8ba0a8ff35fc0b68d6aa1ab43544444f37980a22245168b89062a3cda9f9d3f316a53cde4b88f369a8703042d7849b00d601a41fa85bd10e23c9c9c58d430f7a1f14989925c9a873c9c06085af07ea4e2c2de849b00d2056c331869f0d6e53821f5d1e91e5a2a6a060cf27271603047ff904309e613c435c8d430cc10306793938b28fe0304a6d88a71e7e239436e86b51252540c0bf8517208601b485284f705460a9ca7587a329de5424a30914907d64b0aa77cf9704ad53ae793938b29b6229c0608f3f0dba24a4a818517214a1ad4a75954d29fd536eaa38f272716126c24c83f500d213cc27b865f0cca540c8ff869f0d6623943718129237b4b0c5c68c1317b22f245d18b3f0b3646f28a4d14914514d86058803a87e30c541ca40c19e4e4e2ca6d86b70d6a1acc6f686652a064d8424d83f100d203040ad53618dba53ba1f8c49b093201a4035878b1ce2056c00a88a711ca29fc1f840c1910a030288ecb7111124d845164f279e4e447443885af0b7a351424d849927d20fd4034806b09e61ef43e2925d2a9f4c4caa5c6b929e94c4e0ad92b70af2198a88ed487223a1ae4a5c866109e613c46a1511da8fe551caa59313274a1a7c236911caa0f4eac28b95090f7e09aca8353ab8f7a0b443e253139e4e551caa586b528fe521c9d594eb0f5613cc246954d001e004492d930b08224c4aaa6c70f105254243df826b2a0e1782aa5d4870cbe3cfc1fa554998862e12aa3d4870d6e52e432f866109e613c41fa86f7032e3cfa88ec889145a28ac88e8d1f19963894aa2d54310063ba45c555439dd22e1a88eca2d1456347c66588ad1c4940d6007911c9c4b2fdc81a8e24a23b47cc8f68011223a4c2aaa0c26b2a7e020a744cd891d1154fe11481e8aa7b0d8c5b94e89801e3a22a9dc82d2a7354240414e89a3e647b400889e71d12006aa9bc1f903d154d6043883b29f154ce043883aaa632e2c70d8b72aa5f20b413587beaa5b0554040552b8f964732a91c369173553ae3c58ed10e1e4eac821849729721ef493080691052068481554e9a9d2378e43f8de2a9d31c3c76886cd117a40bc43f87bf059a47a29d5c70f1da2351424d83f500d61f147ff92b724b93c9ea3f846d27d63c9c2d785bd1a8a126c24c93e907ea27e403484f329d21e2c74994f50d3e1adc9d554e98b7a21b443887a329ea1a7c35b86b90d6a510ca0094eb1e59523661791cca8f320c41168776a8e72324a8f865e9e4f51fc9f5846d291a3c9c3348549092e1e2ca3c4f27a8e6548ca748f26a9bf537c4575529840a0d02a93c6b31c8d54961aa8ba0aa4751cc24d849907ea01a43c5865f0cca3c0c06086b311094eae604942f115a293c73c89030e4a4eaaa8bc59b08f951ce23695170cd2152424b878b1d2651caa8bd5170d6e3c9aa46d47f0f5613cca4694872a433c9c9a094ed0bc1547e2b98deca91b351424d83f500d201ac32f86652a063ffc7818e71002a083ca46551d8d72546e35a8010aa3335e477455179a8a22ee1fa88baaa2b2e446098ba711120c541ff8a2d071b25c41c6547f91c651faa6ec40716f551fea6e947f2a2721c42d783f515c954465c88c1516f2543e1df8394aa1b27941b68a24a8ff23b4a3f55098e2e4adc3df547fa90e51faa82c71704de1f12a3fd47f297a1e7429f84992972540ca7ec6dd0bc153ee35c8d9aa9f3052c0aa94fb00d951fe46b94dd2a021e0c27284f709e651fca7c8fff07ea1ed42f086b90cc205cc05991ff032e182c097888528ea03b2a7cd47f29ba540427994f9091a53f42f054f987ea3ffaa3fd4dd28fe206c94e881929b33f6c7ec837f23d551fea6e95010f06235c27284f30732)) (q (ReplayFast.packedGroup 6 0x54be67c8cd71c854fee1f4827f01824feca8ac67d1b1952b64018e42a7f71524334873908da12443cb93fb0b6a23bc7a086b325a610ec9d3543f90de0d129fdd3fb29260da4a1c943f018a22245168a2b19a2332c2e88bcd17863dfc5e3543fa5a60d22a1ccb95238e2e5a9fdd4ad291d4f2e44e92a3a906555c5b05233a8aa301a819c3211fcb0c8c51243e984fe030439c872f073211b433e86b71b1a50fc27284f10f2e1e3c1f488db0cfa2f245ec8c11171a19a45d188f1a46633e21f4c5490d0601b41f486690d6e236c4788fe519de5152478d52f296a0c1c156826f1e8623c445c8f270b7a51d40074f2781025552478c8c9087721bc1a043e98cd20edc5888fe484ff0304478877f08760fa413f88a72ada23947938493214a4dda793c77f076e51046028b891bd222245158ccb173e404434f8663026622249518a2c9a870d945d348f187d2301421d83e904fe238cab143e9818209fc1f4877f11e22d6c4728f2691e30fa4060877f087609fc453956d0e5e229c1db88e511e2124c9fd48f19da251046a187bd0f8a1ae440082610cc604cca8a88891456332c6218b4706fe2dea1f4c0c1087609fc453956d076e1cbcab7823b0f224c4c2d78493221642941f484cb279655cc56d8b8d176e2ff46098c0b16ea2e8c5ec8803061e10142548e43149e29344b28d5b1bb625c46aa9439071e218c09986610d3e1b742fb90330152031419c828911e155d65b0837516f555ce45383e9214a305aab8d0111f4222b2ab7c8a72ada238c3d44f739ee61d4aab6c797091e1e3c85283e91e8650f2ab4c26507e3390c5b1427f81820fc413f94638f22539c6024f1d8c4e463a13fc27f07e210ec78e80c0a80b16d4359865e9e3b3c74a319404a88f0d8c5b8540591de1ce43978c09092616bc9e992d3280a1ad46f69446a80b124c2d794052ad23284861c86f0642430aab4d2d32822505419083409e3b518c6028c092ad21a7c78e55698e7255a4604849500d25104331940b1ce20d149e954638efe518aab5c5b509e2139427986b30dee182c0de91ff0cc155a6602877d2ac7496c604556186f62ceaaa8c889145654ee6659507a83e22baa6fcb8b04ca2dca50dc0b900751fb64d18a1a84ff0fc406087390e5e02246f687ed0f1e1de43c894df011237b4043849500d609fc11b950701020554a86c6b90cc5541e0f488751ffd33862da8ce0a9df21b47ff54e3970e10145ce47ed87e202246f6843b01820e643f694df8b5e3ffaa31cc09180a496ea1788891456332ca6f500d834a40328b3d4e318111fb60448ded010e1ce4397846d0fda1e5c24a806b0a8a09fc47786b9036e518c331813302aa06740408fff0b3221d42da81e90c6e092c1268127088a03141db8c09180a22246bf8a2d25462dfa806c19d0cc51fb60448ded0e7211b43f684950a8a23bc35c94630cc604cc0ce900d1ffd3ebe7d78bcca01b166443a85b50c6e30144448a2d12e230249e986f3068203141db8d7f193a2dfa3f6c4f309e2518c47746dfaa8a22b21f8c3f111da4034060872f0dbe10ec1f887910e721fb2806c0c10dbe124c55183f08fdb16bc885900d0f7e54248b387ed1b361b742f0950723d6496c20294228fdb53bc3f6826b2055459e2d7910b2a121efc9858a232a0e09ac2f086dd0fda053c6cd500d90364a74a6c4aa38d72366c42694f88dbf03041f8878f0e5e510457243f18876030439c872f07320fc436f877d0efe3b445518493201a459c3bf88ef0b5e557443794051c5a54328b3ced111de16bc43b875b2a125574a02943b01d6056c4f18a232aa2366a806c0c10e5e10ec1f886df0efe3b441cc877d1546124c2d786b91b3653e43ad94752ab92a8ea20900d1a861ef4a828aa311de06dc222497585c6316a36fc43b07e2030439c872f073254ec3d49313092616bc88588ef2ac625d46cd86b3110a21dc36f85af0d66221443b910b22ce0ca4a8480110596557c03681bd0889459e716956125b925d62d7910b2816459ca4585e1110a189c43b804b017e0ca40f0950900220b2c12b46df816a003c2f086df12e9559e07392eaaac716bca48510b8a3a442aaafc26b2a8f0bbc156553baa8e03043cb84f109e610ec39794632abe54ec359888510ee558cab2c3232ab9558eaae92dd064255864f1955188223412a9dd3810182124421d872f0cc254ecaa88885017e21daaafd54709e213cca3180c10f2e124421d87390e5e21d42de955f2a6a147435a95510cc5557e2de950caa77123ca9d85b509ca13cc39c872f0cc24e9c305886f017200eca9ad2b728e54d7695b81e8a21314748844fa19f422e824dfd535281525d69d5865b030a01b413582ed05590fc621d80c10e5e551c9ae877d0efe3b441f884932abd0fc61db846d288212546a187c500d2151435c8fff28c6098433185990b6a18dc09991ff0de603141f88b8d17920c541ca85cd137e25d21f8c8891afe28b45bf897107e14d76aa3843b01821cbcab0931309264b4c2d793812922132c9e5888510ee556c6cd935d016a53f29aed55b1b361a7c2d793810b820edc31c83292a122004ab18a9516362e345db8c111826302c45684111b3229345288ced12e2394c825935d287214ec49755638d3e22245158ccb115a50729e5c6b30c1e4f2a989d441092a40343de87c5275601a400a93130112) (ReplayFast.packedGroup 6 0x16649e248bba2764eac01e830504ad1e06060839907d24dfc24d849927d227e403587810f321e7c3c388ba92eb055c3668c18917746bc69f831f11a65434a7a913b1d2620cca64903504e60eb41db83d118120c24a178bf905b2085c3a8949113ee33b49ff4781a6fe12643c0849b00d6030469f839907d246bc18f8975117653a41e883ad2b02020c13e5581863e0f441d681d91a9953a63c188eea00f0c7c3898011045e09cc16c83b50eb6196443b48bba12622ea4bac0c107320fa4a86940509321e2c3c1849b0a4e27e48d78d3f08da3b44a74870f227644ac97e8a230f7a1f145128a3113ca00bc00e897d0036289c2cd880104c22224a3f8a33145628dc7298ccb1a12086c75889749d132894041808512570204744478188da03041cc83e91a7e46bc9bf849b0a4e5014a86878109321e7449588d7280a2fbc6048bc517aa166c7498c05178a2f544448a2d146628ac6cf947f1a3e32046658ceb1a12301c011872520b22c4c5fc87d71d6228d615e8c5a925718e489d929b144a28c450589e7005e00744be8a2714721bec8e388890b36367c33b8a2d146628ac51a81ef122e016c4e78c8119d626b4495915e8f0303041cc83e92a1a4dfc24c84f7093601ac0348d3f13f24fa48d7831f08da1e8c80394f5227607ec9f58833299240d4a728273045221c41d682d91a9a197c1db82db18121e04a178c071d764a0aa86c1572a1953969ed82292069401ea0291af1a7e0c7c35b865f0cc61bdc438859910da055c46d88c90382401ca7281fb2802503441b54e59d264fac400887129fe0d1418280c504ae085ca72872513d231dc6548a33157a4e22a72cbf329ca2f02803d4b5275644ec8038fd9146204b40628d7ea6ff03041cc83e9063e1cbc39c937f0f1a1dec3c9902700d61514ac08340a78f0e8c1398c1925ae4f1aac0cd4d235e0c7c46994052afa5604ac18664ab03501426688d3106653246a6831f2b0a1ae432c83b52b02085c9ed9587a80209f2ac2cd4d11a650148d7831f0cc6560e1d19581042e07a45105581981250bcabfcb9f17662fe45ea8ea989523aa29bfc7390e5e03041cc83e91a7e0c7c9bf8d4d28b23e42a0bc5b50e721cbca0b956c9f231ce47c888eea7b74f6c008556d90da0faca7f9442a9b34eaca6c5459a12647229e3c6cd0021424e43f91af0d6e424c3318de32492055ca2c537f81820c7c1cc83e92ada46bc39c88d70e5e11b4a028ae5278e1ad435c8a21002209cc1da865926fd4f1e32f8599278e0c7c1a24817902e4d52ab6c0c11a7e0e641f491af2a9e1ea4646956d11dd55f689d80852ae71ef49d5883aaadb03041cc83e90e720c7c1a0872f08da1adc32f86630b320e8c3e293c70689553e39c831f091e460c82083ad1a1a1dd4a59c27129650fa618f853f07ea460c39c83ad1a1a41040ac877504e209b4a0a40c18182237c1f4554b8b5e540c2f054f5810602140409034a9232ffc5fa8c0d16ba2e94a1fc80301394fee437943f054e0d0a989c35517090fa606093130b5e26fca43862512520fa43c3920687d303049898625125226fca4385af07d21e6490343e981824c4c3128929137e521c2d783e9240f410ca8143e9818223ac1f480c10f3e4feca489573240d52465af8b7906e22e9a9fdc0c12626189449480e30b5e26fca43848d07d2222c8279491270238b40419034a627030447594f5018226fc24c87870f3e1e64279849b00d601a41fa93e91a8a0fa423693fb241a4c4caa5948f280a1be443894ab0cbe166c34f8985149e3beaaa5ce090f7a49743e285bd2a9d4e366038c0327fe4e3451e54f5818226fc24c87870f3e1e64279849b00d601a41fa93e91a8a0fa41cc88eb270653d4ab681dd041d53d66a283f5093601ac0349383061255b410781d903ae00543e2954b29ea20cc35a82d920694c4e5fb8b91182a300460786fb0f960c54a028faf08f926fe4df88df018126fe989867d137d55ee13290c3968a0dac5944ea9880e3aa24dfc0c111d6430c989849301821e4c3ca877b0f1a1cbc1f489bf27f737a4ab98b88a09f16bca8193411bda0224a0549bf8b5e442c26589bf10fa184ca9349bf8c4a16bc88585e1137e366c34f93fb016a0ca40f287bf1002413aabccb5d2aef0d945d2504fa95637a477d8a4f2ae62df48278b86aae70994ab7cb4506ca2d8a9fdc5af1c9d430e06088eb262616bc060877b0f1a1cbc1f490c31c124feaa08c597011215aca08555b973e513e1b28b56a7f716bc39c93411ffe540ca27955b069138269d5910b1c11430e060872f0e724c4c2d7879527f637b404485710ace430cab785d9068955be2f0918f01d6070437b544f8b5e1cbc9a088772816223c2f053fb8b5e222c5588e2d27f54c4e06087930ef61e3439c872f07d2409c6c6931300d21e4ca208d8d0f2a1e3439c956f289e1e4ca20827f0f2a013439c956d068a540c2da85bd01de22442219191201a04baab7c0690f2a1e349c1944f2adb09fc1a05207a40e2d82ab1cb532a2b0d945cd53fb93ca0d9451443e991a6030213fc8750cca3ffc73840c184fe1a0413f80c107d21df4a8a43e984fe03041f4878f2a2928365068cf887d30fa413f91590a9219a406093fb2a2a2ff46098c0b100630445c6873908da12443cb8bc9287a54bc5d192d31886293c4dd8dbb06822f64aabc8752911))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5122849c5750af21dda7c6c32519171c4c9ed822f002125d613681e889df21bc19286f2842b03041f485af0b7a0854277849907ea1e7c4ba913b21ce28724bac4ef0b5e0fa410a8499060b1e7c18244ef8b5e085410d85bd10e203043c68793288213bc469957c89df08543ca83e9060b2dc41af8b5684371dec3c38498842b0fa410d82152a26512210ac0c1042a229c27785af04360fd42de8871060a1ef43e2957d117a4d9a182c4ef04361e8c06085af13f20fd49f485bd07d20e64510830510665434a648ec700222904128892b848e0b62182c8cf042b16bc10d83f50b7a03041f490930732030410d84ef060a16bc24d806b07d212643ce821500d227e41fa93e91d264ea42d784990f3a16f42368a25143a279c9ba89e4860b13bc2d7821b093213dc4fc83f527d216f443883e901820e643d1830529ea55f4419950d299240d476382730452094416c43058b5e0fd42de887108da0c1489d93ab296a24ac512430590da16bc24d806b00d225d4a148c8b1d8e022c46d83fb060a3b7412b4c8b90ea29041d688db07f513be2d7821b093601ac4fc83f527d212642de80c107d21e0c3c582151916229c2778f8d212744ec9e24f8daa1a16f443688710de655b435a93729917086c2d783e909321e2c3c183f50b7a0304236945f227622ee5128a1d13ce289c00d89e511121f2c7c68a2c8de7020c0428081288513be2d783f501820e64849421b8b7a16d42d7886d0b3221c4060839908da22ec27984952882149c64587790efe1bcc10d8a25146200bc00e897d144e28e454d801b13ca2004444947f146628ac7298ccb05c6244c8498a231a1246e4896421b99161bcc3bf8779018216bc45d84f32882543424a852709de1ce42de887507d20e64236913b254e505c35a9373075a098460285510b6a16bc2cc8889145a28cc5158a3719da26846658977180e2f145b88ad3151a2f546018b57181251fc758821b239d322e2de83e9278a03041f48739117613cc2d784ef2882543489d8c8b223b1e4447693769f23101c5ce4c8b8b5e5104060913b07d24dfa45dc5bd0b5e16641f4846d11761dfc3be804d19160fa445d86f30b5e1df424a854528821dfc3bc87390b7a16d4060839908da44ec953950d1f22505c35a86f7037e44749ef5373a71e21d443886630af60e8c9b9538f90ea21c43af857903d24d9e1d18662a54f21d4436887112ea4d9c76e92a727b51bce2d783e90b7a1df424a806901e21dfc2cc846d271e28945188a1d007635fc06886f314314e3e06088a70b5e1df424a854528821de439c85bd10ea21c41cc913b26ce5434a0b86b50cc60e8c0f487650ebe53229b3c87510da21c49e383b503d219643af88c891771ce42de83e911764d9c9c793c5a1b628929c7c0c10b5e510424a854500d601a42da84cd07d20e649c793a9a75223b41fd53a9aa1a21d44388edd27b62134a64538f8b5e5104060913b2a1a0fa424a854526ff16d426687a91d8e1ad49c788db26d94d9e2d788bb092a15142da84cd28821ce42de88710182238c467950d0f5255f441994c914423b1e43a887126fd22ee2d784f70b7a16641f4846d1176322e5128a31143a00ec6bf80d12786286245dc78f091e1e5c43a83e901820e6476388bb0d6a1ae432c8c8b002122ee278887501820e6437b9367088606f445d4ec790da1adc46488db1d8e44ec9bb4ec790ea547c32e878184f20ed21f4c0c107320c7c1f487810a92176c94991831d8e41023c0c0c107d216bc3c0831f0c4a24a407193a9211a32429d4c3e90f02189449480e301d60e6446985af1e3a03049d48d3f278a410ca5c8fff0d6a536447394f4a9b3012c69f831f2276004413983ad076e0cfc4738e4f0f4a301c9f581e304ae300c16d8c09285e3aea9e2c31f091a1e648c1806d254253d29d4c7390926461272cc31f07a242b23c0c3e90b5e1e0427980c10bb25364a5c869f20863ffc8d78f1d0d6a53a435b8e590f0a540447693a89cb31eac9e28a251446222475e8a21211a3962a74c3e90b5e03043c084f30bb2536418f860f1e3a410c8d794b90f4e3084a2cc69f28b1536639c8493208153066028b3b07062d5aa59c407173d4ce666590079abe2e7a45dd2a100d91e061f485af0bc2038c8c780c11a7e0e6445d8ea70f021e0c3c2904329723ffc8038a2514320e0c4f250078d6a21748034781873203041f48d3f1d4e16bc2f088bb01c61e0482187ab29723ffc35b86b5278a287c513801b14464ce4510908d0f794f1618f871303f608ac9ed4ea78b5e178445d80e3231e3a9c3c090430f4e012ca5c8fff280a1a7c35a93c528b3289450f8a19141628e407e8eb2a78b07ec008822905ea095a3c0c5af0bc2038c075831f091a1e02753c8bb01c603ac2d7831f0f4212348c1806d075a09c413694f50d6e515a45dc0e301d60c7c2498781a30601b4a5983ac87d303041cc83e90a9235146c691831a1a0564aa743e9873203041f4831f1a7e1e0427984990e5e1ce46a688bb0ef61de4a2c88ee91771e0427984990e7203041cc83e9235e0c7c45d8c198c663a9a45dc39901820fa43c084f30932125439c8d4d00d61cbc277846d11761e44a60950d235e353489d808529b122eea028637099a46bc6a6831f0f520d14062812511762884a868c19106653249bfc01104524f6a60cc6b70cbe) (ReplayFast.packedGroup 6 0x379e5cb8b951917370c596485182a21a7c4288c051bce322c8c14de7a6da4abc2408de690a30e644288c05063e0eb434f8e831917120424386b319153a0e03682692835214642e884d073221443ce86b5002622ec0368de7890e1a7c3598c0519172ecc6f7892b978a2fe45ea88bd8b36368245dc26912560ab2428c8bb00321e9c108848110a122ee39c848910a31ad4036801304d24b52411c36906da2d22182c5bb1ffe442c9d58012842b214410a80c107d211b445d88bd076e0c1432f866128ae5114643853f1bda0e8c9cb83df054e208c0458c8b29724fac3cf93a11bce4ffa645c72f24850c1642888df018222f410a88bb1f0e19941d0815110a20fa464588791cee0c126f5cdeb16e10c16182849700d623541fd4e778e5e21da645c0c1042a214445e88bb1f0e19941d083b7239e4e5c34f8c8b271a1cbc7274deb86c22cea645c8bb01820fa410a8851117a3e1c3328151104601ac47483fa917b22ec10a80c1073222f4a2b9445064a4a8245ecf871ffe473c19295009177214410a80c1073222f445d8c7b0cbe1984966937f190e055c1d182a7191621e446487b51c9d322e29f88230a3a03046f58717191654d26f5c53f104614740418e830f7e1cbc84b48bb90a2237c1cc80c1297a22ec45e885111a60e6406094bd042a37ac73b91af2ada425e38794f49cef37ac1cc80c1297a214410a83e90a7e15c432d8e7707ea410c95784f30f0e1784a39817f212e21da6f5c399018252f4428821507d21cbc3bd8793221655b4a2094730a7e196c1da8d53255e09c4447909702fe33f245ec851042a03041cc8eeb117a229c6f58c7b0cbe4b34041808504e235244698e83907650dc3bd90429bd721444698dea9ccb0eac3e24deb917a0e640608eeb10a208546f58e65235e1994a7a887b0e1e3a0c3e24e658cb6410c1d78787064e53d26f5c8bd073203047758851042a0fa4397877b2216382432d83af07620c9c13b808111d64dd245ec39901823bac45dc8510f1a03043cc9043235e1e6c4f283e906be2872428d0e71176085406083e90732214489694bd1bd622f4953846d2ada14fc95594bd2496399474448bd917644b46f583990182439c42894bd08da22f473b88a7235e3a2245ec8bb1bd6439c428821522164a6cab988bd0f794a6e87388bb225a37ac1cc80c110a252f4236865b114e0ebc1938e889bd70e6406090e710a252f41f48deb25360e6406090e710a252f4896821507d25162a5ed13b0cb61e02a2cd459254f4a9c73bc8730cb639daa2cd56d0a7e53f41fa529ba1ce03041f483991dd64a6c6f5d4bd0a7e4a9a40bc81726aa37ac9854eeb864a3baa94dc85121ce085406083e907324a6c32d83af064e23b4aa7512d90a2439c45d821507d203041cc872f0e72442c896879128b255b429f86b7249755b432d8781221651cc1da827104ee01b40bf93c52496514aa39c327073e2bb60418aeca8b3560435b90d9aae6196c1d7832721b144b639c872f10a2439c45d821501820fa41cc9473225a1e3ca2c9581864a09e476e81e8a8b34a6c29f865b28820ebc1d8832704e201b4359956728b14a6e8d78fff253628941bc8a1ca25b439ca3982150e5e442c42888bb01820fa41cc86b72ae6196c1d7878110de44b2a39c72f10a2439c10a80c107d20e64a39878f2ada14fc32d94410f0253f69b3956d0cb60ed4138806d02fe53f2ab6c66507461f12a39c72f10a2439c45d821507d203041cc87a9091e4aac88586b72ae6196ca398781864a1e02a39d12d10de0ed4138806d07aa23ba925c1a501853996366832702b243b4a294851a1ce22ec10a80c107d20e6463d865f0cc24b349bf853f0a3a09c47328851297a51cc1d6832521b34364925547384e2055c63d8c8707a60a9cab694730e2e53d2ab6c15722fa305c7ec48519cca0fa487380c1042a4b34138866102ae197c28e88bb07321e8cab683ad1a92230c42882acaadb31ec64383d3054e553c38b8f391e5e0042732c3e921ce030410a92cd04e231ec1cc872f0e7255b473283ad055a0c9417c8c171449399632f851d0cc2055c96682710f7e3e5c63d8c8707a65504a9b8a291cca3f62ab6c0c121ce085496682710e5e1efc39c865f0a3a22ecab682ad10a20b2c41d88db060d55b687380c1042a197c28e866102ae4b34138872f0f7e3e5c39c83e918f6321c1e989752a9f3d0c512551b84520b62a89d02519050f5e1eb936caa030eb4139951aa9d33024a6cd42f11595206a028884a88b197c330853f02a201b2a0bcccb18124f1ea1794b3115d473e7c39444917703041cc90e71da244ac8e7938f11760c9413c80112753055c1da538f8f061e14a8048bba1ce1c3c10a80c1073222ec9c7937322794e3e387886f0eb6229c96287bd07c214fc036537f842a030496683df114d22ee8e780c107d222ec3c59043254f46bc9e248bba1ce473c060870f042a0fa41cc846d0f5613cc45d912d10de1d6c95387bf0a7e0fd432d827100da17840bf83aea25b44b49b9c32710ed22ee63d88baa39f439c387821501820e648e783251e721d6c6a951cf842a439c060912b0efe3b441f48399239e4a9c29f865b26e621bc1d783b5053a01b41ea817f26ea0694a4053759fd20d748f553739aa64d9e193912ca54f46bc89651cf81820fa43bf8c7b225b3d0451250e787d2)) (q (ReplayFast.packedGroup 6 0x152483c866908da0bb42c788d711b61bb4a3742f1a98627c2176c2150a92214417b849b0b764e5434183f50cce005c24e84f3236241e4334846d05da056ca3b808905e22b94ab942f19d265334476885e85db08542a4885105ee46c41fa849b0b764e54341806d2986199c0ab849d27d241e41cc82f1274a1e8c419857b00260bb445d83d9255e305a178c0190f3a08d442682f085ef085434082f685fb21f430642f785fa234c10a8549272a214417b89bf0b76116c17e94590f2a005c39786690cce05dc0ad80892ae623ac6f48e5b980e5154a17953b14790bf610a868105f92c56208909a85fb0bdc4df845908b621449ca82150cd20bf493988db08da45bc478c6ed17922e345d188f117b1229646d885e87d322748b742fd85ee26fc22d85bb272a199c00b821502ee056c04380890a9201b4428848508b2006439c872f0cd211b417e87a92ae60a0c1f48c09180a45bca1794932a5e50e417c8b1505590bf617b89bf08b616ec9ca8017042a214422c80190e721cbc45282fc933f304c5c6952f17450bf6333817702b6021c2a4806d0cd211b414183e910be0bf415692d31cb5217e60286ed86d250e21f4c17723fe1b9c30542f787d2234c17b46e590ea194c84a42f787d21cbc4289395042a15241cc846d0dca13cc27284f1090a4efc37694b522fa19a4341806d2986195417b9095064e217a376c66913e11b961f4872f10a24e5410a85490cd211b4a2084950b761164333817700da530c4f8858f8dce4efa1f4c58f0e721cbc4289395042a15241cc846d07d21e543c99027288216ec22c866702ee055c03694c3230a1a040bb801701e220cc0268e91269a456495790e7002615ec2be86e50dda04a4222902105b6267c42393bba85e30224cfca15133e4eea9c2c31f06814566334911d980e50d4a0b8a3c9d2321f491043e990a24e5410a85490cd20e6423683e900da05440c1915522ee0ebc43a8325064e199ca0a851f0a3a09dc8ac8f2110bf020474843e987320854397858f10be1214a3983e90f2e517a748cfd9002250c497e485f873208549ca88510a92510424a858f0e5e530c41985bb297a055c748885f26d93a4622c8067270a004c375857a8b1f1e3410a85490b1e217e39c91848b1f214410a85490f1e51049ca84950b76199c0bb872f00da530c88e42f18b76199c0ab82f10b1e3a44009458f8b1e5322178c85f05e25312a74c20506893bde820831f05363bdaa39d4c304e2195428e82f7212a51cc1d854c1807e00ec30554bd8cce0bdc84a83272829520617e92af055951e63bd8787093951663c687990939506e14e87c4a7df4abc1d853958dae08529bfcb4b06ca2e4a9bec2d1059a44d29b8c12308894da623689f0a28f369c6034e5b910a396a428c67d04290bde192826d07690a069b48e76842b085400b85bb08b6117c17b88510502197a872d0e50f493c0e316918e90a3229c3328fff1c9e0e848a3428185ee234c9ca937f042a116c22f830505ee0e64a0d940f08b616ec236828110a21e7c3c388eb27dd2146043937c86133a4c9b84281a81e116c2dd8019002e1e543bd88eb10661994781806705020c2442852e799da4b9c60354378d8a1b24009541b8b76122c4489520a81f1ad435c8012a7db0d545f75395842a116c22f830505ee234c9bf869f08da23ac9f687950f124e529f6c5bb11a61acc22f846d27da1a7c9f7887b10ee0c7c9f8900718114fc69f58a4f1cf22fbc9c6d38d16e14fbe6048bf927de2fbca48835525054fb6242877b181250bc5fc8b57043e55fa9e9c2cb058e3efa9c6cf8b16ad4e1639c848921cf4abc873806ca6ff239c17b537da7e2199217bc21508b616ec17b865ea6730ad414891d4a5ab451ca7b43d790b61bda17bc21508b616ec00b83d705ee19947ff93eca25b30146bc94d8a2172f242cd8bd89257293c6ad892a85ef1adc10a845b0b7619941eb845f060a540c7ff839905ee442c89692a7980e4fac60292a1911228b494dcced22cf3a9444d512d802e3c0c0b89147225a1eac27984f72ad64a6a896c6b5225a004a885c21507ae116c22f830511da442a17bc01708b616ec3328f0302e23ffc8a38739090a0bdc8b3877f2a0630241a493d2a53730149a694eb1e61459e34f87a90d6a004c8b3912d85e6111217bc019002e116c2dd86651e06019c1408fff0d6a004c17b910b8d3e459a17bc7910ef20bdc4268851846a0b621ebc21508b6214469f845f060a0f5c885492b92562eca885c8a710a31adc4284e8390fe51e2461c3b70559214610a845b08be0c142dd86651ffe1a7c4288e83118630249c290069def460c1d648c3a2161ad4009845f0b760e6446183a107464abc24087ab10ee08b4179875b05b1230e0a8910b0d6a004c1cc88c300da12043d582f31ded230e896826921ce230c1d652439136473e6049339147944b617c8ef6a2171ce43bf848926f9439e13495469d07214410a845b08be0c1434f8e83274a35dc52794e89d07085422d845f060a214441985bb0cca05447ff8399090a12243d486b500da004c17688bb0742520473b4851842a116c22f83050b763ffc33288510f0a3a0c1d0944907a2439a741c8510f0a1e0c3bc815108be16ec00c839928be0c7c1d68e8300d6083c6a690e79812503c4119097880e2e8a741c06d093a0a6c82080e92981) (ReplayFast.packedGroup 6 0xc9c8ec8fd19fa2492e8c183aea3b34f8c0d38e80a1b71c24192913b04f2213c28b851d0f7e0804036883b02a24f8c3c04e619cc216ec2de8a249cc3217c7ec8a24937f110c38482f1018226fc18f87430416080c730885f22b21a7c88495730a2e193432d918322f627ac686945321b30ff4a2e4e618b7616f4964957d0036222428b865d100628ac8c18ccb1cc234324dfc4430e120bc44df91092ae6147c7e883fd27c6069c00894229fa34424ab9851f0cb6195c32685170f02492c86c49bf88861c2417889bf0b7616f4abe851d0cba3f4413c87810f7e4f8c41d4fd18b7616f486d49bf81820bc42218fd10e12217c7ec957d137e145c28e827904021efc966806d10764f8c8aa4fd9864e05643258c7b0cce52c49f185170a3a01b47ec800e937f030442f8085010620ec3df827122b1217e28f846b0f7a15dcab9484fa27609e40f4851d0f7e0b5441d444398120bc4221885f109e26fa614cd63115d26fe398870d10e2461403589bf13e1217e178884f088603043a182f1180a50bc614885ea25b4a4c2f249bf863e05644df8c7a90bf080ca15820904060c7c325820b225a198432f815110bd44b618f864b0cd226fc32a8889063e21dc3d48a2d19da2214603889d076e0eb413e80831a0b12dc235444385e2110c4278c0510e650bc4f88c290c95110e178942f109e110c1fe91d8909f1a7c8964443a8be03042218743040e21d44278c3ba2521982427c327064a21d40a8806d109e2882547c5bb0f1f198432f81510a2601b2221cc0528be1e3c22181fd151e0ed41d6815902a20edc03690db0b7630ec6034a8f84fa500443b864b151e1984333854122ed2a3e13e9401151d30ee289865f0cd22c42547c15100da09f4041884f8a26205e894865e8f1f517c06082070e85192e0ac8c7b212a44a22c7cc3b0109110e060874286f3110c37b42f181821e442c787091cb64384178930b0d721c2472d90e12616055c9ee831f0e86082c10193690b6a19846a986670a2e147c03691771fb2288a178c58f0e12438472d879101821e3c1bc8e8102ae069c364878105e20c7c68690950c950bc60d3874314ae0bc410643798f1e163c384879101820de418f87430416080c40b86c913d6192e1ed918326aa145c427854f110a192c43b48178d3e1c248708e5b0026003c68283fd111228ac665881702a20f6c68643798e12438472d8a8f18aa1f1432d8379034e1e049b383b486f300440078fe906f227923c7c58f0e12438472d879101821e3c740815727be0c7c3a1820b04064da42da924f0ccd3f660d192729d03003c7ec478f8b1e1c243c787910182439c3a1820b04060c7c9468e8126d34da42dd85bd01014da64428d529d031c248708e5b107a47b4009800f25fa25f44f28a1f005e12a44448a2d146628ac66889a1199633ac88f91590b3216bc90c8e8114622004407905f0f7a4d5447f91290cba0f6c4da911509ba010c8ae81bb01ca0612946c5b522b149ce0c080c2a2fb166c71b4ccd87fa2004666516f90023e72740ca3319023a02870c81b21c1456696691298cfe528a873c7911e81439603d860c9ee7004c8fd91289cb7147440c87bc8b1f30242c7878f0f223dcc602869f1cb62fe2810c67d0bb9396e4448a33145632046658ceb116234ec5898a8d17662f545ab902509523acc72d8da09ee71acc2c74e5b8322218c2d38f7299c3082c8204add8a32021251dc519002527c6385870d144126fe3338541230623c668683b3059e09f245dc8f912a5163e476858e914b186c0df83d68b1f163c63d8791018222949bb831f018222ec94688770e8616ec1018a2491771e44a5f48a598f621ac43687430cbe19840a893770416080c42fc06d0a262882428cc11174a0dd45bb472f854e0fea376c1591889163e3c8867f0d0601b4a2f84f3841646121ccc5b50cce05641368269007e130424d42f1854e0ec210ac70b0e1a00ea060c2ed018208542a4867d28f10a063c487870ef620e487240c187320bb49ca82f11bc621fc464951f105e1d7492482150cd2030414092730cfa11b44524281893635142d7866702ae4dba060c39905da4e541788de310fe2324a8f882f0eba492410a866908da0a04060927309162292140c77d0a92363c24d8d8d0b5e0a0224dc5bb0026055c33342f1842a1a041769395042a15241cc858f05e2030400b85bb08b6199c0bb815b00da065c24d8c55271e0a7414c844511dd126e2a490790b76116c333817723fe005c0ad885f0cd219f49b442f190a2163c10a854920f20bb49ca866908da0fd48d8849d093613cc2dd94d10d060bc4036458f842a19f417687790efe1df439c872f272a08542a48669073211b4a208495002e00642dd84590cce05dc036858f23fe056c0448087032e217c8b786ed18aa0a7414c844511e11bb641c949b180a1bb4997886f2931217e4418ce08b1f01b42dd86672986055c4f894d10c3628ea176c2150d020bb217bcbc3238e2f4a176c2ed11a6163c42882150a920bdc1769459093616ec00b91b107ea4e5433486670d06056c044957311d6396c604458f90a208542a482f705da516424d85bb27d246c41fa9079272a19a41cc846d0cce1a0c0ab806d298620cc2bd801304d220cc9f58e9318122b74a178bf913ee284c3a8821705b20b6ca67884317e10bb642882f7042a))) (q (q (ReplayFast.packedGroup 6 0x2cc1a3557f9eba413633b904ca19f3164867556da3060c7caa7c3af075a0544a80554799da4124888553b8fbe0304a7e42f7978611ec33a82f6aa6b0db41b488ed16912c963eb8b2494df1c545375521843a203c55e551f8a761c92a80c27100d953f63ef851729d719fc2a7504999da347c3ea904923f1533e01b80350ea5533637d8a2d1a3e17ac5158ccb1466320415e8cbf19da33444558195157a1d3c01a8561298b526c3574f13901e3c4aa5fc5170a9d51ae6768cd117822b2c5858a85293619d4a35853911313e9e1e68fa6a96b28b468f8de5294f16bc31190209bcb11b46f282ec9d4f16bc311867d0bba120c7534eb585363ad2888d1c52221526e3568c3318b2365633b800d113917ae23d87d50e4911462b085eb08a212ba66cc54b05d91a360cb817103810bc666c88e50d1a304c66c938f174e526c38487e305e21d0c6ca94a386ea2de2a4dc68d181151de0718a6a9b2b526ca53468d99b24e3c6ca868d28ee1c243f191d90e86528c5fe8c0b171a200ca5a879703fa081c5db8a2524ba1a2c2de85171fee4edc0368ba302fe05d47218a6b0cc2293c5e4869f0d66356c45e8bd8a96b2d6c47287e317463f44a4d837116e9528e9c78cd928ee1f8c38487430d1a528c10481fd040e49743458517276e305aa51d38f19b251dc3f187090e861a3447294a2a94f082c3458ff6a9471f8c7e88f4329370a9c3f187090406429428b925c87e30fc45b05477a8ee3012a49cc43171551de6ca868d24b5353e1b78b288fe3022435c8e948d1b336417887f107c21a340a88d950fc630146bc93771a9e5362a2ccb9f180636f45ab4d4f8d3e0ff46a786609b2b238c66ccd9519b2304c9c7954d28b23024384945104121d0c22487e5215e21d496e948b0a3e0604a8154599b2a53ca980c6770cea244a302c5b50d66185c30250e78e12147c42f8e731f13199c0bb90ae9c3f0eec9804d959b2a2ff48738c0b100633645c68c1116362a549c784111886293c5268a511bb633b44b88e531dea3e2411d8797176e51641048c050e121d0c3e490af1d5a210c0b0858105b6412c8c9889b12360edc4ae934705d2112407282af0642012c70f5459971a30446058b1b152a30145ba94a720961c248e693cd286214ec3e4816904c21efc3e2891b0a3a255441d82af04cd3e266ca8bfd21ce302c4018cd9171a310c5278ddb1dea29447298a4d19da25ac6088b1b15b62a543d48c0516b609949c584d3043e0b8c5ba922f0ea21d5407a870106d6127c59f8f8917b212b40818101214e23d447982df136245e442188470a76160a7c4d38f0b6a187ca2c860910de51ca224c2090e1211243a14d9599b2439c7c48797282a365444454738e6e1f948bf54598e121d0ca2c820b0406147492e546381ca0d22a2cc5b50e1247643a195732912082c28b933c9b2b3654a0b880306da2d52a0bc36d16b14c36380874e983f16bc60f4f899f123364873938f0c721ea4104925b0e121d0c3e49459282e2ffc6068a832619505e1048f930e121d0c44487e50f9228b45158ced199622648c98669282e21d42245417988655147d0869f282e522aa2ccab315e62df45c38b8b100622245198a2b1ca632046658ceb108222bc45691b90afe106471c86aea8a7183427586069f13439ca298cd928b248343848889082228ac66588af1f7a3e24a2fca2d19da240c1df91cd28bb1f24735545999b251561b18b609c7312a471c8914a8a73364873925aa86b0d8c5b250e7a8c61f74384879119b24e3c87387430416080c92e85170a3e01b4a1a8b5b144a16f4191814f01be21dc0618885021250e61b58b3ea86b4e3c87394630fba1c243a1820b19b2080c3c8925d0a3e50d4442836d13ca16f4724512d8b5e44b2a1ad25d0a3e145c03685b506da2794191814f01be030c0848f30a25b03ac89653df829e1982873c79121ce4f7aa15c8ff136a50aa735c973149e0e3c45782611cd550c61df830f071d50ae26d84dd0a62161245bc6ad116d508e2d7867d1e39505e3ba8660a82b0db45a3538f8e6a0bb2939c3bf1b3133661788737271e1f9485787e724e6336286cc3b30f664362939c151063e460ca4b83b327ba1ecc34f90d899b30bc49c790af0fce1f949398cd8a81b0d745bc50d7880e2e9266cc1510f9250345fe8c0b182630445ba88032252336495793dd0d3e43643d9851d27de435c20d8e8099b3304c5d1909719b230faa06c151182e4abc89493dd0d3e43643d9851d0a3e4fbc1d990d707fa106c1929422a1b346bc33288750b760ecc1d7827921b14f76966866310ea1ecc1d95395916222b494188031f214e3ea24927305e21cdc6a688eea5cb01ac9725377a85e22ba9b6c3d326d30a7c1d653678c4e03b29aac61b1b254a365268ced180e2dc461f8b9ea4e7214c1785097a12e304a8cdd2931b35436e0a883fa95bb2b74a064fd986da3f6a221cbb909522f6a178c0c105e23f6438487430886436c8ec919b0d163fdc1f0806d0a2e46bcabe519b8e120a9ca5894731fed436e3848791109a295c3df4fd985e21a0469f88e526d93f4634088a69cc30c941da82d902ae00424dfc3272335110e69f820b0d150bc606082f108861c2486d8e61137e476451183270b7a05647ec91092ae6145c7e893e3034e4c2a8ecc5bb10bd398673091092ae6145c32d851f144a) (ReplayFast.packedGroup 6 0x8ec41e88a503a62a6456f8bff17722f2c5c786fb00be22245168a2b1a3e333414a8a0b06560c3c0f6890d13063df429d8a010fb5282e4448a2d1a3e282c6664f7990ce168486681c5038e2af4455880f072e0e3c48c81671f8d282e5e58bb917fe1bec02f8295163e2a6441e86390b265604036853b02c23de2452c5af2526466c32f85170eea29aa0e9c88907d2280ca9a879d03a62bd4060869f0b2644a4036916f02c228ac6658a33190228b434f93df114a1c5c811814b0cc216d4505830f1b3f1044a2f4a0b99da334468f8b6f16ca2d9c5778a69155e367c5b448a58d3e28745059149114a453a9efca2b199628cc6408a2d19da18e45bf8b6114da2acc5798b8713c610d482482bd2046244ca6681871a22247a0e9ca0307d2074ca9a50238e2e396c8118010a60751fc48d4e2183d6388257ac0190e2a4c0a0e9c32b01821a7c3ce823b0b2644a40368e7315ea074c8b7c5bd27bd074e34f91291ce603042c9806d0f3a074c505884d0e2e396c19081fb0f3a54240d883d7207f18dc0728344941728ac6658a33190228b46768cd11a3e28c4505802f143e25f400e8a391b3f11e437d9049057a1aac6cf91f9052a526a0e9c161225239cc5158ccb145a25c467685b5280a4e04330924f026623b481f840523260eec5928e430faa0e4c1c888010576074c133950912aa25f400e891aa07f28a48f590239036542257ac1611456332c5198c81145a33b46688d1f0d3e18e45be8b7f14da2acc5798b8708f21bec82482bd1b3e47e414a94cd123634444a5949b03ea2e040e185b527be278a501c3e90d3e0bc4a9a8a0317ea2e145858a85050a20f45518bc1111228b45158ced19962bd45b68e1b239a3e9c33a902295eb2e1457a8e7311da2e6ca528e4322de279a57ac66911da51f2501c3e90d3e0bc45018aa38b5e01ac33e8cdd1ce62a8ca05926694070fa434f9535140640fc6778af4a07f0a143ce823b107a2a6456f8bff17722f2c5c786fb00be22245168a2b1a3e332c666903f121a2ddc29d830f03da1f6c4c1929d9efa280281fcb8f1ce623b45d294a51c8645bc5134af594060fa4a9a888929020bec033869f0f3a28b45158d1f12e253f4a9b85bd0cc2197c9c0813323fe0554815807b253a09ac3df86f910d6183457a920d13064ebc81f955f03d61ca42e18ed295eb0fcc156824715e954de34f8e7305f623b41f981f9229153f673982fb00ce4f2c44e83b703f256742de86610cbe4e048ff815500f6003c94e826b2abe1efc90681eb0df221ac4c1860d275e386c5b2805f16cd07e60fc826f0559520647688891456332c5198c81040a1a7c73982fb294a520438b826f06423e74a9b8801042e22bc55e94e2a94b08142de8661270202cc0aa800f253a09ac99887be95eb10ac16c4a03850a0fa4a9a879d047620f433494a5121a33bcad1490d95322b7c5ff8bb917962ddc37d847900be22246b581ed145a28cc2d0859f11f23df46688af51342280c48685d10fb60344a7e55a38cd223b49e5559d93c6386c50e54a599de5292acdc7150a3e2962accd4c12912531606d8344a94b18e4a9a823b0f3a0fa4142832b2b02081417d8dc7298a0ab438a826b1cb65294009558195322b7c58f8bff17722f2c5c786fb08f2017c44491c71ad628b4519886712e2320486681c5038e2af44558565101e0e5c0c786aea98b081417d82850d3e18e46e382ad04de09aca4085bd2b02199c28e800f294b061c47694c5294a2222a62cb8719f22e72a52d4c5294a2dfaa62d5991466320437d94cf1456332c15e8a2d1a3e32fc4d08cd111321f5423c8977298a5334688559996fa33e45c9558186465602a40c039007a095a1f4c69f05e254d43ce83e90f921f844e192cf02a222245168d1f19da49146668bf4a48b1f2444c889b0cd20edc9ee4ccd97fe2ee49228bca87d30bc41f495350d3e0304444885d199a2db2918c517227533365158ccb145a33b45fa959f0b2648c4894806d18f64b340a88ccd13cd48c6acf8271246252043348c7b0cc24e044f381572b3152066ce889d17360edca4089bf03f2279a42ec69f0182164c42e88ed2b350fa6a9a83e90b5e1a7cacf867d19ba4e0463d92cd02ae216cacc8a1d11da5672918c87510e21efc3e288010cba22bc1fe83b48c970c9c3259231001d568691d85170f89567e38a851f1cb6438424d523b863e48ec0364ccd90e209e43c08ccd0f7d566638b90e1002154ee4388651298553f600f853509bd164e2c994fc90b70f6417d959887d31a7ca9a879d10b6213442e88ed2a76566c1f491291ce631ec96688710f7e09e48a443e98d3e09c47ce8c550f7e1f0c435887110e60fa463d9148ab3b0dd451443e980f61a7c33486e70caa180c1d983b7111228b4676889d07d22ee423c8bcaab370c7cab691832b3201b489481511ce60ecc13c82cf276a10baaccc271040a0ab286cc31f23064362acbc30d13094c5e79c8a250e2a4c5aacac159064e192c67b83b50d9209dc0074f398e2e0c9479c5593864e192aac8c4092221563e40684ad0e9d54d6a9a88ed271501f603e8a4e985f292c6178b24a59f4a4c9674d058e2a147c68253cfa52616bc89680eb279d5636896806cab17366c739947714d653e49e84fdb801e3f6aac4c5550e9d4d96aa792c526c9561685288a6ab0734ec7ae88b0ab03)) (q (ReplayFast.packedGroup 6 0x533c45887d712ce55fc5b0456394ea2aec57d8b7d17522d944448a2d145633b48248ccb1f8e3e9cac14559961e2a245d88bed17862ffc5b78889145a28cc5158d1f19a233b44d08ccb086a3e9c45688b1058227cc4898a091022158c2ac923e93e736c44318e22924f1e744938baf17ea2f044448a2d145633b46658ceb115a22c440083fd1e7222f45e8959513ce1c5428f8a591e521ef43e3815104ee50dc92249278f3a08ec41e86fb124e2a6456f8b1f17722f2c1f48b7708f2017c0f981ed121a14ec3ed8a01140a3df498149278df61e744448a2d146628ac4d08c8119960af469d88b1124e533c4f980bd16ce0dd45ca49f39a3e32fc8248ced19a21bec23c805f1b4625dc14a954712ce23b45b149679f4e07b44898f7d13060cc42e6492797522d9457d8abb14ea33b482484351f4e433a0e9c0d303a6249c4448a2b199622c4476949e924f074c06982f112ce249c4448a2b199622c447694e292cf22245158ccb116223b4a654927924e074c06995350f3a07144f9806d02c235e437d8e35115a22c440788ed12ce2dfc8088b9492cf1bec23c805f1112008c5168a331a3e41244d08c811b4625dca6787d71eba259a4f9cd79050a1bec71a88ad1162203c476896720222e5455b8af714e222245168ced209255fa4b3cb7f14da2acc5798b7b1112551c516492783a6034ca9a85938f3a2df46bc901111da2e4a0e9c0d3111228ac66588b107fa55b40e2c7df0182164a069c1d3180a074c608869f2a6a034c2d781c516ea259c5c6830f124e4a4c8cd8e730cbe04cc28b851d00da052c0a78e81144a206c17a82752a36408c1fe87c9263d249e178869f124d259e5ba869f259e1f8417d959f1dae0f4c9d941c581a616bc34f95350f3a0bc40e292931ce6197ca5c85172b190716a9a869f01a6071417889278fc22a8a42ec2251579071642d92ce81a7074c60882f117e62ff437d95350f3a2edc5e4847910ba07145ba80d3086a1f5c84f40d3952a2b6c58d8b8d061e1bec4938a431cf226ec4c28db1194a16842cf81ed11f2245c33b80d31cd1249e5c6830f077e11e437d889d0cea249c39489e913e6260c4b385c50671249e58d8fa7152a244c4a78939061e0efc23c86fb15b618e449381ed136e3df44c289731fc2063c7d48144838b214c0e9953510ba1a7c0e28a0b95ea03048948a0a838b074c42e8c11050a0cac5c695350f3a2edc1788bf3179211e45fe86fb16362b6c54a869f047618e40e18a43147a39e44dd8ddb12de36c465281c50b92261433b831b29c10716866859f038a071c55e88ab0aca31340c78f7883870a141958b8d0f3a2edc5e4847916362a5411d8ccd1ce623b45d194a52326471451287d51236070c7ce894b100207d469c8e4290bb074c5e48c110d3e21744298c4f207f567c89492cd18f621c45128279109b21343df4c4fab3e2dd4a9a879d176e0bc45f9847917fa1bec58d8adb152a0a1417d8ed707a62e8c81f8d9d148639e44dd8db1189d40feacf866918f628944268f9c90bb214c42e953490b71f8442d4ed784e226fc0fc8a249417164c0368a0b22de2892493c4790df63e9c0f689131efa269c4c1831311e6128c493855d0a1533363348cf907af23b45d141d385e2074c5f783d703a60bc4a9a8ccd111136262d785dc999b3a4c5168d1f1bca3b5c6669293225a01b453580e91b120bfc9604fc78fae41126c4d4770b5e1a7c3ce8d8903f649dc5104ed78f3a28b468f8de505f633341028d889c67464c5cf4d8997662fe45198c810b5e508c33e804b0bba183c5ea84a91dae34b2666cb7106ea17464768b9e87af074c17883d717dd0fa66c48ccc87af0bc40e995350f3a18e47e383e91112301c749823b107a28b45198bc51a3e33b44d085d1145a347c5e28e931766017c6d181eb052a0f5a1f4c1d305e23a4ca9a879d047620f44448c07145a28cc68f8ced13422f141f485d18ba22ecc5b88da3086a38ca1f4cbc5065628b41f48677145a347c2f5869f225231ec5158ccb146632046768cd10c722c4c5698a8d17f22ecc15e805f1b460a5448b94cd129234440fa949b03862f5451085b50f1d0fa6676889d17660edc02f81eb07d13f1e41e8fc7180e0a14749823b107a40fc4448a2d14662dc467685d1134238cc8e68b88a07f0a1431c820511120f5e1958e93047628b41eb8bc5145a347c81f8da3176540fe33b8a2d1a3e17ac5158ccb146632044b8889716262a345fc8bb31712244c48b94cd057a32944a789491fae07d418d838e87af33b46688dc707ad3f1e60382851d2608ec31c8a03111228b45198d1f19da17444d08b711c66226c39391610e4a05bc1968537139e170c57f8fde9c671f545898a8d17662f1423c867706f631646cfc90f1362007c87e45d19a3e3344676889d17662f145b88ca508f20cdc2e84a03840a01ac8c243e999a20f5e5d98bc508f238ca0e9c85307d21a7c1788a0315ea074c1eb85af252640fc8cd43d787d20bc40e98b8517ea280c060869f178222245168a2b19da3f1c5b6830f1c360dec3348b370b2601b40dd83d70c362f442cd89830df2367a7e3c1d307d2280c57a869f2a6a0bc47e3503f8cbe145c036814b029e408c4f34fc78182164c894806d141645bc4f34a0b8f3a07ec19090230362052c1eb86610b6a40fa0e9ca0301820fa434f95350f3a) (ReplayFast.packedGroup 6 0x1abc330818723da30dc6dbc36f167130de17981bf008e04c4222841b28150af606982f1274a0af461b8889181a200c75e4c3781a60bc49d287a11b6e30da734c6f709e2529a61bc0d305e24e9461b88889c3b08a498c4c3781a60af46068c4f05e24e943d18a2d146628ac6408ccb1a6234ac61b836316ed276e02d89db0cf530de2b089270d3e30344018b1f15321bec70e85630d5a12ac61b4e358c6238d261bd0ff186d38d60df8047026213f4072857d0b22211c03682db05d938762da8c43171e1e3c6a642bd81a60bc49d287a1057a36de6db88889c371234a534dcd8c4619f42d78a052932529c3c7956a9b6f1beca5a42bd81a60bc49d287a1057a222437d8a2d1456347c6658ceb1bca22b4a6c88b107fa333449383550df6158c9e08f9b069a273a666c8010b6a3414aa28f392b2a53d215ec0d305e24e9444480d3124e0d5458b86fb189e0bc49d287a10f4618e45168a331456347c6688ced2092320466589691806379415e8db7199a54f26dbca2b199628b467686fb115e074ca664ccd86aa2b5c5488b170df620044068ccd0ac6074ca4d4ccd8d3e2b5c58b86390bd216d430b8a051a0a1abc0c38193199a34e61b78b3c999b185c0df8047194e04c40849361157207ec6668b8b27a248bc67b821726b9333664a851d29c9314e13c81e8989f034c4774aa396de0dd45ce4a7597420dd45b94a0b981a2e94a568b8e82f305e40bd8342940b21bc629948894032cac59694ad167925de10285b51a0a5224acc917f002a1c5ca828f9d2a8252ba4bacb2b165a33e45a0496782a203ba3c7c20503f644a43c78c7b29e9249e5e383551795158e5eb835517b5034e06989670f3a2eec2b1869f182630043598bdd12ea2f34493941c92eb37bc45e496781a653ca496c62b231d249ea11890d86de2d0a2b1c8ed0ac520463ef92308fb7083c0ee81d92b41158e47185628f4f11cc2e189cf063a0c6c479456381a62e9c6098c150fb6290c2b183b710221e9c1f9889d113619a43e480c114d603a4452c381168521361928974902320444298c091ce631ec51182790e2e2132408ce1d1829158e3ed8a4301a630545d382f10ac62e448c987c918121e9c0608aa311491e9e17880d317ee30545d387db14862e448c987d70faa0eec4b98c010df6304c5718a9d164618e45e691c51226245c49c894910221e9c5dd823b08f2017c4448a2d14563344486896703e92436000831b038e0e3c1ca8403028920463ce93628ac7034c3ed8a430ac6302463d8e73144609e41928eeb0766067c0a889c32045158e60a8ba70cd2302467c856317211f6e06986ed9aee304a2b1c6832252270c2b182712b3e206440d89bf2616288c0ab85d1864a0eca2b1c2712b3e3e744df8a228ab30b3c1d743d78cbe36dc3314359818a36d2176c20504ad07166e6937283872bfc23c897681a7238c0e18c0505e254d43ce80d3038607145f78bf91d262ecc71a8bd509523acc4448a2d146628ac68f89a1190233ac65f85632a2634b20e2c1c301a654d43ce82f1038a0bc417641d38fae36cc149889a838b2fbc6038bf91af23a4c45688b11a76203c5898ad3151a2ecc5e28889145a347c6d187d72a8e17420e1d5350f3a07145db8bfd05e2070c1768bd90952034c5f986fb1c6a2c6c54a81d3149e356c6ed8d2d204a320c2fa41d3916223b484b41c585e2071406995350f3a070c5d78bed16162a141768bd109523acc4448a33145632046658ceb1a763684812886319061d4a0e2cd7903a6034c45883d703860bc4a9a879d11120bb4aa18a83146632044d08a2d1a3e071445888ad10021bec65f94cf0ac634ec6f285590dda28045c084a91d660d6469646ed9dd22d822acc67d0b5e177453580eb13861b74ac542ed8cfa5014821855883a70f5c0e180d305e254d40e281d305d9156633e85af21310bb63ce85af0cfa0bb46c4860f0c4e22245158ceb0ab2164e5b7837b167115661b185588ac7025c0488b03095213722accb69165212a479942ed85da410c85189c283a7216c0e943d781a654d42c995350386034c1eb879d28690fa6957954e87af216c0e281d3a52655b491d806d075244b486c82ec8387034c17895350f3a18e40e98a9515b62c6c5fe8bf3176e30445e486fb1c6a070c5ba83d7138a293445688b110020fa47748b8c87d30ff45e48bb7117a2f64aca8853262d0f5e23c86fb1a3e33b465285eb086a3e9c0f68913122e269c7be850b139e0c4c47c84a31259070e6088bc907d22e347a68bc90df62e343ce8bb708f2347c67687250f920f5c5278d5b117a2f6435981c314150f5e80883d687d330443ce8bb707d2271452688ad116220041fe956d0fbe4c5c45e959517b10fa642d879d176e1bec71a84791a3e33b465285eb0e4a0a543e483e9149e356c45e8bd90d6640fa1f4cb1b15b62a5445688b11002203c1fe9111262e1bb45d141d381a60bc4a9a879d047620f40e98559124e0fa4a8c8b8487d3156437d856315322b7c5dc8bcb07d22e3c5bb805f052a0c3c44481ed121a28b429d89cf253a1f6a2b1c6fb0ac638d44088abf15fe29e45bf8b671112280618783bf145a28ac676896312e241246658e1b1f8e22c47f68f5d12a205b40b4833903da3f82408c6fb1c6a11e402f8889004628b45198a2b1a3e33446769049134232046658da312ee)))) (q (q (q (ReplayFast.packedGroup 6 0x139453a80c119b24edc3d38889145a28ac48189711996229c9558a011cd6200c1bd83f09cd739ac5b94e35a7ca2d8270dc271137d349616681df04712a8e0ac808494eb02c44728a75180a13949b58a7589ca02c417880d30f4229d45fe8c0b16ea2e8c551863111461a0440186fb01821e9ca5392ab17922e341878e43149e376c4c28d310b36127caac8bd8954729d45d180d318162ff440182f10f421e8c02380b10d0218c455187c918921fac70d8b8d1c86293c5288e791bb6394c6924e1b837605449ee81850d6a1ae406c8e8104ee0ecc43a83250cca147c0414aa39fa202c253aca7509ca386c17880d30f4229d471a8cd909ca02c406087a725562a8c44488031456332c621945494eb13940698a749d4f145c9554e6b97420edc3d392ab171630dc202830f2ae20e44438869f1f5538d666c84e50162034c53a88a71c371f2455182f101a61e8431887a3008e386c4444e2581ce24a270dc803145a28cc68f8e5319023496420857d0df6200c6f28d249b9b31244534cd98d0202c261bc40507720c3c73544e5816223942728c0509ca2e8c70d8bfd01a6302c40186fb01620bc43d087a30d02313c034806719b256149e78b8d0f92390c5278e791bca1c9c61b81eb1b99386e17880d30f421e8c27280b1180a2c366668c4e89cb02c447284e528464b0a272c0b10d020bc406988891456332c272942f161a0f74a834b0da85e3a4c4448a2b1996229c3e48db303d64e14a8344e585e2139406987a30f4202c458688891456332c5168d1f0d02313c03495850f9233646e681eb03f6328ca7192c911621a7c7398661029e44f26e6d1bd0d3e39cc6e28323064244f26e2c3ef0681336634080692b0a0fbc033831f02a24d9491d93dd059e09e435a86b924bd2c366668c4f1d262c348528cd9214a164402386310d0213f46c488a30a9d3626287851309a12c3634088a70f922c34a178341063e5542627c6811892030462788a6999b18c407281bb1e21313e34090a511461e9e2c894be8c0b229c1a180e51891139605882f101a61e843d185b50d021acc33087a72846529c27290910c091e9e340940507ea1e9c9614c378b6a185c3598a050d021984a028d050a2e4294ac287eb18921dd40a7834703f653023d3c7a712cd25de102806c92cf0da45cf47a78b6a185c3598a050d021984a028517214a25dc3ba83428f1f296496742f7a4fa4a4a058c0d305e24e9444480d30162303c1788bf7182a1f2c60086fb153a2c8c31c8a2d1a3e389468582f7016230541788bf71802034c6078a2d1a3e342c71287cb0df62b8c54e8b230c720cac627843319da226c44c829302de14dc15e8fde865b33b444d91c5139e0f1c48b81c9129207d217bcb7903e633b444d8899079a0cb429b90df1fbd0af6676889b11320a4c33b83cf0f4e244a0e9c61f1fce074c241948883a73f9c4969337215902c606982f1274a074c5f88bed100637e40e982f101a61e8c3d093a5189e0af45f68bf10f1e2db417b8bf5100635e45e88889115e0ff43188047037e04c409780b10d3e259c2d7867d1c36039c03682f9088a1984957819d2815259e5b68a2d19da372c5198e530d561a7c078946b0d060ad437b857d108d1e3e0e982f101a61e8c3d093a5189e0af45e88bed17e2200c3c788891456332c45783fd12ce3a9caa4496797da2fc49d28bd1166e22245158a3319021ab45e0859b1006332c45783fd16162a14aa480fd1dea46e41e88d0d152e429c0998319018e24923c7d423037e18c40238bc1026204bc444859b018a03d45198a2b1afe2a5c7298ccb08da127c45784fd1c6a0ff42c8824b25a6111215ecbed17e2200c6fc82bd298d0bde1bd8b36857b1acc6e68d7917da2fc440188af07fa0af4aa486b30b6a0f443c78d0d2b26259c1a442bd915e06541fe86170bd22b2c5858639037e011c0979549021646e41e88d0d0d5e30dc2a891fa83a7313c06982f1274a1e843d182bd17f62ffc3e58dc5199a0bdc4448b6f17fe2fec3e58a89161e18e45168a2b19da332c6758899113610d48e688ad20de22c433483b702de2e1c400880b10120ff479c8ebd1672074c2e086231fbe149caa78d89064e120c9e24ebd837e18c40238131025e11149b082f3281e39ca17bc2f101a64e9444482f101a61e8c62782bd0f424e945ff8bfb0f9637146668bd3145a28ac6768ccb19d6226444d88ad116205bc405880907fa3af459c81d31d4e550a0e9cbd315122b3c5878bc305ee3e6c0c880f71eee30cc7da81d29d7b508c0df8631008e2f0c80d812e999b3b5c3598bff17f6373466688889d6719a452886f71ca615f44204ccd945a28ac6768ccb113222b483788b10cd20ff4a0283f5199937165ff8bfb0866134c11d86391d6622245e986ad0d561f2c5448acf161e28b45198a2b19da394c6658899113605bc75e880b123e25644ea8f4d0b8219e402c8dc49e9b2f4c3558b0f159e1ab454487cb1466394c5158ccb145a33b444c889b1d7a202c48f89af19a22f0c17b949b1e67160c8db4eb39d6622226e6ce1b1b993ace5ff8bfb0f962a245678b0f145a28cc5158ced1ca6332c44c889b1d663af276bc36316dd3af60b78843108222bc14882b50a664752759cbff17f61f2c5168ced11360edc44c86691466394c73a86170b6a17a434f8acf161e18e4a17880b2702) (ReplayFast.packedGroup 6 0x290c44e92f727990e360588c3b105a0af438482f1071a1ea4275938f1cd239ac2dd85bd01023f643a182031e853f6685787af0d0644427a1c8db1e8539ae8728f9304163d02734c00f1fb130ee15e838d18761c249c780871db61cdc85787e70d06052c8728e730cc621d42de87b326f6020261dc0b1057a1c24178838d0f5213ac9c78e6910da21bc61d8737215e1a0c330940b253d30ee38487430f7a1efc76d85170a3e0a6c4638c3a9cd302c415e8709071a4e3c46488db204a39a43418f431cd621d4a394e6b9ce621dc33080bf1c5a434a275c82b0a3a3bc489484ea887b199ca82952c871b0af43cb8709271e02c47b991291ce60e342658e6b219e2ffc5dc8bdb111212a45198c8121b210f4400882d0eaa47cc10b90e510ea16f451381fd03d21ec43a150e5a252493c32f50d9a25239cc436865f0cc2145c927806d029e236c86c443d887a3d32867c0b1057a1c249c78f73225239cc1c690cf10ea16f4872882d21fa02040fe8743215e1ebc888c14b0cc543f61b184491fd14396867887510da02c415e938f1ee644a4739838d087a23248129473182d433e05882bd271e3dcc8948e73071a197c3308517249e502c036814f02ea236c86c90cf105a5552867c8c9204a433c86fc73706914366384886f2aaa020c0fe92b72a7d433e4448a2d19da40943e490ce9cd744a42da8881280a18349df924f26aa21da4f6c61b021d0e36384938f0112022c41593810a3a39ac76d89ed10ea1f1c33188c90f921cdc46d826102660ff496a90d9171e22245bb8ba5061e28b41dc838ca1b322245168ced219f3364aba501b8aee49d279bc70108fd330e25b9278918702e466186670a821982398c87110e61cc4333865f281619a444e83b7068e5252396c207111228b46768f37113a1cb44614f898a3e39cc7c48af49ee7081c7c94e6b90da02240458c471db639ac8574f3f82660e5a79bc8990f921d0c10494949db71c2480d48c7aa123cdc041443d9192108c210843d204a349c008800f0e6e231a2bdc8811db615ec79f842128a63dca778c51d14b139a685790249183147454942bd857a02c4196c8db1e990af605888db05e20cb415e93eb25410cb65fd8bed173a2e1c3e58cef23250af605888db1cd20bc43d087a3065a2224400823b0c720af45198c810c2e4efc24f8d2f2a450cb605888db05e21e843d1832d10d621b443792c3182e33342728341040a44a4778806c89cb317c14e83f6857b548c5168a33190233b468f82bc865b02c446d8e6911820bc43d1823b119213941968888997f4644276c19b034604ba196ca2d14663204a918ced1a3e18e415ec6fb197e42f4a67832d1e2a1f2c68591f92326473429b8af7057a2e52196cced217a2e2c5bd8c410df633b468f8b8b15e64804685889b065a47e2272c2f10f421e8c05885b5274e185c6828f3f28a64efc69391fb09da0b249618c1709ca07ec12b50cda8fa42f644c889d24021f2c1dd8ba0a133003c00890bd13cd3d560fd83489e2b4f047aa4c718a2e31c2734c2f10f4219f466e86231e2a065c7344f158cfa313a552c2f9088915ee2108f3f23f513ae2c580890af64b5c1eb84eb154925d62da888109763c52460d09912ea3a4c7d482f112ea4fac3d080b10b6a2204a2984bb0c06187c4448a2d212233b44608660a1330bc44ba87f50182022458693eb0cd2451a460c6691181177ea0585de92eb02c446d80b10a3a20ac178808912ea4264549886b2746232284cc0690a9a0f5a4bac2f121321474058882b011602243d087bd0f8621ac43888730e2e450413d829d188e199c03386690dd647fca0588db29921b9c3779453068e13b40948889145a33446768975219a54c45548e34a19b2f2c5ed8da516ed426605885af0cfa311a837c4272b26020272dc7091cb540ae0cb8171205541162a08666a07f21c439894f70cc1366e6cd8a6b033e502a812c70927c6406e3df91410e851e3e28e878e9fe7270c72d4fd191023b6a7d5c3bb19da25c48c9838f0f923fca7d4cbc517aa222491a8b88865b14dc149816f079e3f7c2e1832c9ef3005c2914f4d86d22e9279fc6c70346067c75e86669daf22245168ced24653af6440945321c939ae0bb86670a3a00449ab4e67884a3ce40414cd9a906226a627cf3f161b16bc330940b0bc929d61388a00860b1c5428f830494df21c40ac8e67137d28063df88730769257e033912c914b21bc1a147a78b7629ba2c9c6cd276914c6084803a89cb1b1c30f94c10212514a178c8d70161034e6408e53100e2af41598842816302c447280571812015c5d38c13294602c417880d30f42015c6098ba70f462c344524375aa0629aa02bc05705e2034c3d187a101622fcc5f784e516da23941ba8b9a89cb313c4728ccd07e32e6c1c08b3680af02c402b84e511ca518202bc4e500ae29d42c9405785e2034c3d187a109a613941f887c90f4e2dc46018889285e08ec51985311ca6320402a8057108621046988d2b056615542c189b512be0da417447a781a60bc43d080b109ca29d41f887c91892058450084d319b22224298c803145a28cc68f8e53190232fc65191f920c6210469881f30a621e9a66cc37b1679280659488e507022d8a3d3c55520ad0fc61f88a7509ca55845b843f194ea13942c980c105e2034c3d08cd90f4e0bc406987a10162)) (q (ReplayFast.packedGroup 6 0x376c4b889130eaa0adc1c7512d85062d4c47595148b0b0a0c46985849c1b0b947644cd597162f5c9e0939b167a36a478a89c48b0b0a0c706879f0df639d486c8cd51e7e2f5c6078ad7162e2f1c9e08bb5273611e47e08f15062a27144fb8a4d08fa135c72092190faa16144078c4a9e7f1f2c1aa8bcd177644b45d34cd59cea43641418e0d0f3e1bec66a87cb06aa2f347d78bbb08f24f6266ac6fb181e2f1c9e08bb508f23cfc66a8411062a45241db8871219d4526034806b0a2e19fc87283d69c1b0a0c46991489bc336f47068de0a2930a0c73a88eb228d436686c8b90a28f37a41aa89ec80fb01f44564f598f963d62896d3fd1cd944461b28ba0a1fb0d945ca50d9a6262e2a869d39917dd433e23e898528b941f61b58b3880cb03a43168064a07f21f4309872ca06703a4316918f27f64a4a80dcb4b17260dc45b24fa9969e2e5c1b88b689f330d945bd4f79969e0d945cb4f3fa5a6335273ac8e70505388634180f09b8b0dac5994cd588f23354185898313d226dc6528e210b99335623c8343068203140f58cd49a0b075c01e4af5a0fa2d3a4abc21f245d0bc666882f11b7521a600b810e8f6b10445bf42f185e217323d1c87d0c321cb62da8d210c0601ec226457b972a0d945a644f9862a1bec2cd895710d211f4640847b08e61d3c3a88ef5095a089464180af18650bc60b689da85070a0c1788c04889b197c9388666887b081c15642f1887a4e3c14180b105e223445d1844d06ca2d6a226c7090fc61d0c7b981fd0d162bd4512925d0b7a145c3da42f185e202c446d857a85e310f49c7844d0e120a0c2dd85bd144a07f43a190af02c21f243cb8bb70b6a2f642d78bc90b322e345fe82f1016222a431c88db095230446058b1b15b62a545d193792326394c52189bb1ab6388c6d085f3032639d435889dd13c2316447f880723851136226843d271e0a0c058872d105620b474084f91ce6198432f81550296145c512806d04023e4a396c2831746304421e8709171a02c427c8e73188e198432f81330a2e22ec3e4872c89f310f49c784f90af70a0c9c544f99ee644a221ec43d089b236c058443d85063014141857b05e21e843d180b1105a113421e887110ea16ec2de8a251a0a51840fd8dc518920d0406095852296145ca5f87c509f2077c12b4d058d1619443f59504887b1134141857b016220b44158e8117462ff45f986fb05e21e845c68f3f117238b47bc86870d1622845e4843d0182147c6828c55062a0ffc3338f4304c204cc4b983969ef339cca9686609e7f0a0ca30444d85062e8c5fe8bf30df60bc45c68c0b18221f2c8c983bb148628f479f8e7912de342c22687248af70a0c2bd8c048e5b53e44638e808af71cb41418bfd17e61bec1788c0b016230443e5857b0b32236c5c68c1117463d668c98f591485395e438865118e22a4a2bdc28317e60bc46058c110f962e34058857b0cc204cc4bac8bb11b62e8a45dc3150776464c1ff931c8af70a0c5f982f1181630443e58b8d17fa02c4334889928de290c51e8e7912de342c0f5857b117625d46388a9325a6147c819834092eb21ac4398e57119122ee6088bf317fa302c73c8d0b171a1bec5d183bb1e7e113656d8a95062a0ffc1c8838f130a071c7eb844d015a22ea2bdcc1117e62ff41788c0b0f9619a444c8a4308da1bec3d080b116ea0c3ca538bc91e8625d42bd93ac9e873e645ec4f3f85c2201c7644ebd84161d0a6a5cb8b168e36f45bd4c3b8ae6148a4f6cba106ca2d6241bc089002e14640ad86668f6b3fdc3308731854e05d4036428385061cb646780b08a6f098479f443da8ea1ed421e438d8a6e547a141c283071a539a275d3830a450af61878ced12e2525497b8d4a85070af41c6938f05e20a0c73584eb10d621b44378731288d13ae1c68c0705e20e341418e6b057a4e3c275887110ea16f4a2382090e5a4b54a7f86630ae620da275c2bd271e0bc41c682831cd61e5c275887713da511c104832106461d0c74a8837099e0b44165808308d6144c3fd80671ce230ec3304e958aee15cc235808493db02c4178838d050639ac2758877057a1e5c4f64e6b8112021c41b44eb871a0af43cb80b1050627c473586f9271e13ac7d44e6ba036230c6e7860c85070e3460382bd071a4e3c141886b10da21bca2382090e5a1d0c32f854322fd1cc610487430e5a197c2a186610e623de496a473184121d0c396865f0cc2143ca0587fb05560d1a396d2e5225113ae33e8b0c85070af41c6938f0162232446d8e6b0e623af40cf828310ea16ec2de8b89010207f43a187c909d61cb49ea85431d291cb689482ab068113ae6bb8a4319b10a0e0cf8087057a4e3c1fe838d10ee19845c48669225213ac10383210e860a0c152872c9d7b0af405888db1cd61cc41c68d271d7a21d47a182cf280207f40f44f438b760044a144ebd857a1e5c05888db1cd61cc49c783fd071a0bc443b8429059e0b244f684cf171213ac104832106461d0c041846b0a261fec0338e7118763a524f6c9ed0d061b9c73893bf00f6199a4f6c65f0cc201ec75e80bf13da4efa398c2bd07fa0e34438870b0e1a2e242758731033e4ed4333867f0a451cc6385887307fa0c5439885230cfe4e0c81f473190e21cc43338a3d026625bca124e6b8162236c734c089274530ee334872c89d735dc5b8948312e6) (ReplayFast.packedGroup 6 0x2e541b38b30925f3fbc49783909bef249c5e04de5a02233567a98a4c8e63313c1a1834527061cc263fc2a700d9313e059817301dd2a1e185886718fe0d0a447c6fb08f20a0a3d1c3e503022292278cb451b7a2d8a141d0810b91086610c88df050508661418219111e39d410c82830cfa18948de84f1208603042a5941129ad13de1af8b5485fb0d745ce42198506234c10c8bc305fa2dbc73a821918022e1c14184f717da1e5413244f784322ffc5c38e7517f62c3c5678a8905061f2c8e68a431cf226ec132879f17621e8c23c8fa517a61c940f9859b1dda388c2e68677019a2a1a17ec21917f239d410c8283189e4e3c3c9879511160bf45aa84f712ae41f2627c2190506313c3cf8cd50f462f4a66ac21917862fb41418e75170e2ffc627879f176211e45fd87cb062a30045878acf1512166c23e8e3d0dfa1bfc66a8b9d244a22ec90a91931016063c5218923137623e405285cc99ab23ac1414c4f96aa23ac275c365173908668db8218856f0d7c7ee421984320a0c15b87930f45086614182b7271e46f414182b70f2a13ac73a943309d60a0c15b87950f2639d4475857b1bd24914a558803043209945a38b7d16f6087c75442198b362d845bc8fbd168a2d8c5b28a69155e2bbca41925f080a4894a9784a9149e293475587d30fa219dc6ad8ddb130a25c448b85f304321c041c880a911f113763f684dc856f0a0c15b8cd509e319f4a5384f114ce33740cb8c4e9a3727dc68f8de52379335615b82830b5e19f48de8c4f20863ffa50ccb6906be2d3a2c2c35d17350ade8db82b68a6b0d745ca44d796b241cc5b9435386a60d549dd8bcd243e2eea1a9cc0f178e2ed4a17921e856f0a0c2c2879f1bee13ac73a82830c7214d468d920d06a6135c15b435394322f045d78bf717a247642cd835294331bec1aa87cb179a2eec7d7847908f9135e5eb8bc717e22ed437d847919aa135c0df857d14cd14d643e85b50cc2197c03d944a856f436429a8f3f17822ebc5fb8bd10b3612a471f8e3d0d5a0ada29ad0d917ae303c5488b17178e4f045f88bb517422dcc37d8479080a0c3c7a9847d1432135c52687d70a6a19dc7e29114a4bf200cab45245a9be303a91aca99163e30345fa8bb917b647f41784df78b0a18e473a84eb0cd20a0c3cf87a311d637dc8ec86fb23fa436479f9283143147f660688031829478e37d90d91e7e33528eccbf110062fda6fbcdf721b24f2c51e8ccb23c6310c79f8c0ea07f18cc377812a9c570224a994df795322c7c6068bf517962ee41788bda9a372a6458f8c0d17ea2f2c5dc8c1517b6200c1784a19a1b24f2c5218a3d1cf2332c46a830f130a4f0468d8fae91ab47f45b648918a9a1ffa2c2ce7509d60a0c4758de929be4e841aa956289d70a0c2c284eb111f4e3c8de48378e1a38aa27bd38f215e224446a44eba36e0a0c27585851cea48d4141879f0b5e39d427b90432972030432f84870ffe176c93e44f785061e7c81f85af1cea257c27b883729ea1c5c1908e2d03f64aec44785dd0d0a4a4c969917f2a825414a5784e4906f51dc19180e329d24a4a27bc7a7106e133a275c585050639d43d291d909d648d443c85af1c5a46f4060848d090613dc3ff82ab055201946fb89e506d628628ecd1d90b0948d63fa9219818246f28f1d54917ed476673a87a523b2030424684830ffe0aac1548df729ea0c848bf51d9850646f62d7867d1db718942ee4585a36e16124b6c011283116164b682830b0a1e5476d512d8ace439e29e85969db723acaad4ead86d62cea4b6c2830b0a1e543c9938f1cea0bf4448896d11aa2d74857836b12ae2d0217ec70910fa16d439690e728ea21dc31093331b260bf24b6ce750b0a4e3c44888d50fce44a4739896d25ba51ca4b6c2830f261e54448938f11aa42bc4ab896d10061f9c89487c91db62df49128ead172615f40de8a669db7200c3c989570f2a3b6c5c093af168e2cac254821f1b52397672e87549db7200c3c989570f2a4894756857d14ce06f4724cb4906d62cb24ffc32123c525b65ac836b1679255e31980e503764d22448c2830e121e543c9804d271e21b4437888f21ce4b94a3987430406497428e8517112201b4043808302f2037c0a791910226030a46ac7090e864764105820324ba147444894011c92020a448c83b1db516162c2889111aa0a0a448c89117ea39d4606858509d630544018b8f0b6a0a0c43e87a516ba1874a29860301ea127c69789ff12da255a448c58509d644b4141889111ab1e7c3d148919cea48645f744eb850621f4275879f11221cb2275c5b5050621f473a87a50c3a514c7258a05089a12ec25b887711aa46f438b84eb27ed44b6141912d0f3e1e8c2c2523388f22eea896ce750b0a44b490cc7a50b6a0a0c43e861d0c0612dc50294531c5a46f69b08a7e8b0b0a0c2c28bcb17b6234c8de51d591d655da8decbf51cea303458f8a99050618e460a880305e22ee43cf91bc85e3166c23c8e41241e27dc3e787cd05e146f673a8c15050645be47594908b0b16148db916f17dd46de4698282a2df161473a912da73230222c2c2830b0a2f04469912ca29f0d9c59b512d97a2166c73a8bf105062fdc401912d0f3e2ebc1a9c4a92a92293c6ad8ddb0be60d4c3aa42b790062e145858acb150a2e6ca6583bb244a390ca978eab0fa61f445278a4d0cee))) (q (q (ReplayFast.packedGroup 6 0x28342029215202214ec5268ced12e224ba4b0cda5168524f666a95708e93003c0098011143d0ca600b801906511ac615e8bfd26f623b46058b8d0c7223946088bd91792166c58d8a9511b63eb4609456585f2081c8d040d181a233ec8f283388aaf1a0c85744018e061c0437d859b127a1f4c172904b1486291451e8d5b1ca625bc3a485f30bde155c20088032449155e2b28557108910060c986b113ba278449d88ff1fc61004a1047498e92470a49ec3b9061e24f433a93851f9625842028d64927b0ee4187859b1b3a290c51e89bb1ab625bc63588f9127a254c7f08fe3028a063c2f84fcb87720c3c2cd938511fa244c4b08965127e253c479896f19d6290c7f08fe31f9644bc9b553859226245c4798949019a0ce41b881f6a6f70af49d6536b8772226c67c853b061e4dac0c7840328414dae35889dd13c2316447f84011fdd4d963e781f319454bee6088fa317e53cfe2088f3ea2f3412c8bc44ef864e13ba96cc88325f52b461f28ad098bb0c9462e52d18b3a4b627d9c5ab25a102be7d980ae8c97056432548c58e122312161c6ab05853f062568fc0a0fb1b9c83e44ef90e613ba478c31f11e14d8e0ce9402a06b004c81a52fba3f64bea954c27925514bc60c092f0a69340b49a452178f66485a568c06715a1317613c8c5c84431c0c1105099802642627ecc6b91fb1163ea04858e9def01ac77b504f8bb6413a9aec1a727694d5e43e944aa6ab0c949ed526b803249aa502c875140938963138e2483a716b40e94e67905a399a176c2f905d94d0e187950ea66f183ca9348bf917e39ca992c32125754b4615592d0987b220c61e523d8e0e48f298fc5e926494936386924ca4c316bc930524990fe4922659c88319653cae38b8f2a962b0e1458a4fc588663f1298ec32b276517ee2ba85fa8d7b1af49a152e986424ba2928c08b24a146262ed9188a29b116c8a645ab855616aa110c80704421d4298bc8051865396e3ee8e5aa62702947f04fa38e121f8c39e8fa30e7d0af646f82bc9f0310147218f8128414c0e43885bb19314bde5a192e586ce2e9a96ec56f0a051a7634e8bbc857b086466782bca5af110412f52c9a302082412f825b05e608e2960c5430e794a86598836b169936be2d38daea303080c8c0508184124a143a0848525b90af647582bc9f5b200c20888af149a25c46768a4f077e366433b8675210113465bc836116850af62688219057a2e947d6929d86ce0d945a08b5d0c6643de8a38892a0130d945ae4fad857a2e941ae8b769f1343dc80442bd89a20af410c8fad16f62e247c4942c9f5b086426882bd11a6239c7d68b9d17422e545388af7156e2e5c5d38fa10b360c546218a4f14a225ac6ed89851ca61be43808703173e3e245a4821f245e1d540818101095212b485388f51ade0b7c4d886750b06211a7d6c21909a20af446988e7253a3e246f48fad253f0d945aa4fad959a18cc449886d062a10447d6880313d93eb61dd8fac9f131c247c492850c5e21bc68a514790d6451a94ecbc5277249e6604942f1c86489452787c9062a2614aad86f9145d486e1b98b42857b239c46984d1057a486c5bd922186ba2d8290dc6392906486c5ce8ba1172a29c457b8b9716c62e9c7d0859b0822310c6cc8a4f149a19dc33a8ced12e242066e590812399486e910921b24ed48861ae8b6ea4371c24906821923c6166c1ae8b7314d22abc5778b7910060d9472192252a5e2d1452787c90fa21f4c3348677130a1cfc73989130e021c0c0fe921b14393eb6721952f149a19a44b88fac857b2e245cf88e711a62dc410c92210c66224c43693bb1812101472182bd1499402638487dd0e7a1cfca209008a4ef0d745b45275a44249c6596836116c53f167548fc4a4bf0d9c595522186ce2cea8f1c35d16cd3e263848f88a28f21bc94250f78e121f7439e873f2882081c0fe925ca19f080c64c4f8984124a145178c9910ea1f9c7c44fa3a88234c69d591410f89282e7d18a3c924f39a446444d189a2249c47588d30b6a21f4910849f17ea2ffc5c788e7174a305460691fd2a1634c2493c8eb09a22f2c5ed859b17fe2fd437d8b8f11a630544738f5b14151346268887d0c32086444944d191d6249c2688bd10b362fb45c28b9b0776239c5f88b0b150a18e44698bf723b2532c45792252a5e293c52687d10fa619dc4b8908191fa246c49f89551e7f25ac18a8c9d130a0e3c7f1828d044a48ba268c8e709a22e1c46990d889a3249c47384d11e7e2a245678b0f17f62e745e98bb10f96166c23c8eed232619dc33a8a431cf226ec7d287250b9a219437e86ff232628f44b783bb07fe22ec1c780a521ed3cfe37d84d1124e239c10c88d31e7e478c92f8c0f1742536c5da863307760c5423c8893180621ac86744d1843213448a38b9d0c5e0d948408b54a28f134431788e70432234c8a39081808e41f44fd8892a0fb1bac840850493f721b432f866107ea4d34317804713f61bd428244d189a241f292fd3c106aa3eba268c8e709a2158c4698bdc89a31bec317892711ce086492f8893043221b443787310cc2199c37583f509f611842b784d0a4bf166c9068985148633643e591b797420d9c59e492791ce2f0c5e0892711a62f3288ac199038142062818459290d41f65ce8367167141ce7548fdd96c63f161b38b289d530d741b08b2c9ceb) (ReplayFast.packedGroup 6 0x199a9dfc0db020e030a9ddc81b04ee4d4a8ddce6700224f5c8dd53b98f3e4bd22d0c5a117854edea488c14a76b145c8c14c898ffe2244644506f8d9a41ba9d6c06927594ece39f87410a9646129d6c0670ff54e9e384831f0406314a9d1c0670416326a9ccd18300da05444785385a35e288a9bdc7090fca145c9d595731c1252a4286866702b255f29b5c79525094c3618f9183230a0d0c10580e500d94bee384831f040609e442787e7253b1f9491d52798e86030439f427da12a09f291bc4ab2619486e23684daa3cb05441da4df383ae08e24c6c98d1be50b861708842a1db109c8dd4e679cce0c9c0ac90eca377055c3c080870d9a40ec83750f7884a109c8f550a18c6a345281dc51f0935399e41682771cce1c54811c51f0f8d3fbe45888ad07fa3f2e4008f389ea71c548dd48bd861a4822459c51f04f202023c6c56317a116866fb8bcc8b3f23ac15e86b70d72167c5c393af16fe2e44473869f17022dec5c58803115a293c6ad88bd16fa18bc6e08b2b0dc64644023942c8b3f0af435b86b50d3e22cc2cf88df0b422e746008bff141a485433487c911ce2fe438483052ae6145c8138209253d16867a988e7057a1a7c2d086b72ae229344b88ced10ca1ad435c8b151f96408c5818a7d172e2f6c97e8cf923260eec8e28fef055e19d43c6838ea0471a7c35b9571149e356c43186b5117a408c87b903b253a2e9281dcb150d3e55c4526897119da293c6ad896b10ca3fbc850903aa1ef1e4c3ca937ea0771c0c3808a71156e2bdc5d0903b020223cc47c91790cea19dc48b503b90c640ea850c97119da219443186f90d3e33e48c983bb1f5619a43e4839110760c14ab9873f0266195c28b820b040601b404180df0646030c07a903b8bee1d34917502397662e7c603879324f13d4e15e869f0b423f2c7a98b9717b648541b287c917aa2d3c384900b8f2a28ba7e5ce750af618cc3ca90f68b430af435b85a10df230246f487951bca28bc9429081009642bc43789568b430af435b8bcd17ba1a7c2d04a878c5e29722d0cc091bd21c2418a8795210216822cfc59f173a2a1c46f8bfe950f2f0c5f682bd0d6e30045e9859b0d721ad48f68b0f15122b3c34f8a0d242a19a433a86770f921f2c3eb891317f62fe48118305010602848648a868b3f237c15e86b70b3e2f745e888e70ac53cfe1b28b4e8b3f0af435b8fcb0d3e18e42cd859f10ca1bec5cd8bf517ee2c2c54283bb141a485420290110cea19dc5278a4d19da25c47f789131272253c79f459f9f96166c15e86b70d3e239c2cf4f59aa4a2e6a2cfc59f039a2e9c60a8f5917ed3f9685b889a9f97237c15e86b7179a239c6fb48b3857a1adc35a86b90d3e29a45778b6f16ce2d8c7f48b79055e10147e588650e06237c4738b7716e63ef41dd8a0d242a22cc3e986750cee29344898971129e40ea7e5c2bd0d6e2de45b4869f16ce3d4e2cd81cc9e2b08243cb874123024a142428fe49bcb08248c08dc784be096c1638238986f1c248054a87970e3d6caa146b18642020a2cfcc0f272a3c5452643b999a233b44e78dc7150d07367ad8ee881a3073491740578c721ac42008bc917b22a5458d8bfd171a166c35b8c1300ae239460888ed1f5a302a02bc4010d621adc6098057171a0c3c5e48bd90b362ff434f8ba30772167c37c86fb0e021c0c5f98c051bca225434088e30fc64bec1828f1b0dba1b841328c370a0626ec4b2804701a22cfa6f2cc13174610141dc830f15b62c6c54a8c11242a2834808853b0cee293c526896519da25c47f793848b3f304c6f28ba288031ac434f86b70b3e21942008b870df61c0438188eb11be2e3c5c88b7f15e629b45598b7b11ce2e2c40188ad149e29344b28ced078a30fc8e28d9d1b9614ec9c2440191d61002497c6fb10c624bc5e84aa9837e18cc8c8440191be1002497cbf11c7e2eba200c8650d6e1ad435c869f0c7224bc2008a89161e47b46008b9d17fe0abca718a0d242a22c433a8677149a33b44b88fef28621e3648d89550519100631c869f0d6e24bc43186f90d6a0cac37d8aa90f1a1004ab882651f96293c3ca8d5b1ea62f6c7c4c8bd17713d4eab88a4d19da0cac66c87c90e7a5104ab98c0317aa33ee71f8bb2880324bc5ee8ae3181e2a745918ba7182a2eec45e8401138a33b48e2478d99f63f2c3c68f89283e2f547a98bb29f97532c5e88baf1ea722c46b2ccb7117933ee5fb8c090f1a3e22554c6390d3e1adc497832b07e6219437c86b50d7218bc47389e12ae209945278a4d0f3e259467689710dc61b5c3708aa919f62e941b99237168133ee19583bf19b21f2439e873f091e428424281eb040e07f4281833900da00e4062814f03092aa638187010df621941958bf529962e6c5858acb150a2fc455483bf1f4e3fbc33a938493bb1b8c8c8459f8d621adc34f859f17862f4c5c38c010b363d4c52688eb20222e722cfc6b10d6e1a7c2cf93af17220cac4738b8b100622b4527920d1309167e46f859e927b22f45d945a18b36261c4e78989149a22f44ee459f8d621adc34f88eb061e18e4497893d16062f7453e8ac3172e2f6c5068405077219d433b9011149e29344b2898519da25c42d0859f0b8a3fbc1c78339122e071c47c4cd5a4362e9a49ec59b11ce24f44f0c35d174d27765c99011177524be1878b9515fe29e45e68bcb0772)) (q (ReplayFast.packedGroup 6 0x16ac32a87c4909f31ec32f9381259a3a540088c5d22f60a9c4275009899a21bc436886b01de237c804935d002e0564ac98c7b0cce10bc33f808b0a454d7646f80ef099a21ac436886f20124d742c4801910d6080c4458c98a6bb237c26680ef10d621b4437900909e64d7451044f38cd219fc89484f322394d76436886b28ae2a3c44580f2a013402421793e30fce4562804d37b2b26553cab687ef14de1e040a890af0e5e409a537ca1d06ba28a23f7c51f1ce644a42d594c2899b03bc46f8639099a168437487ef27d630245009377149e2ecc5f7847906111fbe31c85a10dd21fbc43888750b7616f4a7a827914de43bc21787c7255219742ac4a6f8b7a16ec43887811e723bac32e8801076e55f43e49009113628f466588af14033e44941840714011fbe31c85a10dd2401474a832718f621dc3348a6f278a1fba91ac7cb230d3a56a7a87150a3e39cc33f849d15261e9c74a84cea01330045ee8bbb24222fda7acc8af149e293473c8ced11aa30fc576cf59173928061aa8b9a899b03bc2669129201210bc5008871280208049f34a01899a19fc50080ef201210bc0458d8f0cd2237c5765009899a44a43348a0111be564c3728aed9e4228843858877063e4472266ca0101de31ec5768871099a504c21793e7040616265cf835d16e1133657685bb099a21d463d8a01106603bc46f8a212012054432e9235075a09b4139806d00221624a6452358b7621c41db923507f61cbc9ed806b204d48d61019303271e45cc3e48c09180e48d444d50098cc642541da944104e6076400891730a1e1fea576ca011e42515c33081510cbe31ec077811514421c2c28c8513151e21dc2cb80f3063e1e545338ee7009a0704319812c94031c245768683225242bca9d94c304e252c4790851d0caa147c5009593010620ea576c70918f639cc576900902a21974857957ca0132bb443a937b1ce6125438480ef11be198c28e859718ce0ff49a790ef085e09dc9f194010ab207a485781fd02f61bdc319900898cf1c243c0956d212a0ed43d98c6695db39cc63d8709270219849668f211aa60eac3f38aec81df237c31c815701de21ac436886f0cc2199c334867f225245dca20888b01e6168437492c127d6302491a8898a58352c413885ab076503ce3a082a90e7903be46f81570c7203bc2d086e901e62b147498c09285e48d49ff8899076e19a463d950d0cc21fc4289859910ea02041d783b303b20ff41a088af149e39e44c2830d11a948d651e8ccb278d4156a178d689caf055ca3e950c81e703bc04480871076237c53a8f7320aa47dc72b867f0d0644a4802827129ea26fc325918301e547de53a815718f64f54330935d116621d495483b2a0ab237c7b98a750c7203bc2d086e90112021c41d86331b3a19a472b9129200a09c4a7a89bf0c96036c3f7c3b70fdd36760cd808927aa415437b47ef8b421fbc5cb8b9317423bb45cd47ef913a290c73c835d11a91ba691a8bfe81df237c0ab808923ee1fbc6ce86e907fa066ca388de91c9250bc4578a4d19da301c07793d50fe24b0429e8a66a8e3055c0448795258219fc8948207260651c2374c1572b2604440d486e92a1a19843f894410a2621d42a18081076a07648b94d9d91be47dc04480871076055c9bd8a75092a36747b983fd201202042de903b864e354a804ce491bd21c24192827925f61efc1d987c9076e402444d8a3d199622bc1ae8fbc9ee729d40ab95930f0202026ceca750e121e5464c8f7303fa44a463d808094eb021c044903a8fdf237c8fb8157011229d4a3b8de9285e1fbc1fe819b1c9222bc5268ced180e03bca3e93d481df19a433f86832252367444e8d8f01de2dc41db831f04160d1a3f7c1572b2627c408881a90362520443a85bb076a4254040912900da0764a8685430fdd52063778660a8ef055c044879525821bbc33f91291b1e081c0889303035251c633394710a461c2c3a052c182ae543433087f1288221c49604a758112021c41d815726f651dc0d8819b215e29d403651f78c6606d4a3b8ee3009a13b431981b502ae564c0d489f123ee21d484a9129201a51f637b853d0fe147de3198ee3009a198443b8683063e47daa3bc089010e20ec0ab870926f6165c37b8683225242bc13894b1140151be60787cb17ed48a65b78b7916ee48a45b6546d80d2019c3ff546b85aa1f1aa30cbb308f22f12a2fca8d15a62c4c62d545d950a2b2c5858c5aa8ab00fc01d860ca8a708e412e5357843e2d227dbcbff1f6e2fd28f0c79b20393c8638691e08ab315641d942158c0e180c08484b7042a4784790446988d211949ab53b5a76a1f0a9abc5b526ae199aa10d46d149940161929004a7fb16d4301860727fa12eca1053fb8b6a180c303807b27f5512e1b28b52a86f1e7c80e54298f2a3792a12cf3b25e95086848920b8cce482c330541f8a02117c8f7541997f202745ab541186ba0d945a2540382fe03ca45ad4b311694ff62da86030c0e11849fdd0910ccd4fde2da860300f6197a9f2ce0127294f7e165825ca7b70aac1fd53d9855632229e8c54b09394f3e3848e09279619929ddc51d281219929bdd3bb26f54f2e0a890aea6f71c243f2851726f65024ab953bb8fca48c29a9c31911f122d6a1788b490230c7c38b827927764d4c40c801102ae0ecc4089182a78b05644388a6f276a) (ReplayFast.packedGroup 6 0x44a49ee83b709a21fbe44d8a3d199622bc37acfbd06ba3e82346c6b9296244a446a459f8c5e011c276842f01160c1a1d1cc0927d650bc1d18557915e29345288ced1ca6226c9fc84cd078a13c45b944cdaa4a2e721d1cbff17ea30345d28b77131a2d72088c3a3022212d646f84b51f8a2e9a25ad4b7109e0d845b9939316dd0446088808701160e8c07788df0b420c1c9db939d14021e342cd84cd0d3e12d42cf44cda76e2804a3394690f960d546878b9d078a2dba25ac2772b2612d477583ad29ea21cc28f8e731c2e1f1c33487c9100230a225ad59304ee12d433f91290b5631743728c55099912d6ac98e73190e020c8a587171e5e3ce2183c62f0f3e011c8c686f5232104461d180ef0aae237c088879f046e4edc9ce884f14020c1c1b38b9e822303bc2ab88df074618bc3f78833022240d435a858b2b2612d4a7a83250fe20ebc1d6868d04da44a437b47f1a7d63a4c1db92ff0dee19a43f88faf182a22f45bc47f1a85e52dc5008af0896b162c25a8a3b2991044631780890d72055cac9811103521bbc37a86630fe237b46c447ef91be0e8c1fd90350d6a1474ac987ef29ea3bac3c089dd22751fbe35a80ef0c5e1c5473987ef0cfe553c43788928aaf0e8c07788df0b42155c11b93b7273a28043c6859b060e167e74993eb285e4ddc5278a5128ce2614729830d09e10c1e18383fb206a1ad4ac9859f064a3bac13c8717229607a22cfc58b0d6a53d410884b50e2a39cc51f87ef0cd244a44008271055a163e45787c91ac5155e317879f008e41f444992f513f6547411c44cda00a020a1d1c0ef0c5e1e4c46f83a30aae0124266808b010e1fdc8c686eb0dc231ec8d144cd8aae0e8c46f80ef0f26133411b8f890b3e1ad4ac98b1c899b0e8c26645578746237c07787930b1e021c089855710be16f419381590186500c2ac485f90be1c2c386808290bf021c045885f010608a40fe935490bf18e4242873d01e61f248948a8f0ff61a7c29384d1272a301c5278a4d1ab633b444d889902de217c53c8aff172a0f1c7ef485f90be30fc5b48dc31651217e6458b968aaf09dc8bb94010aae34f404145578e12147c242885f0aae4f3a8bbc325249a3ce22c7c0ef0746237c3c984cd1f12167c35a959323ca163c8bb81fd275a41c43a08edd091e213403651e58e161c3404251779d42163a838d3ad27b5163e2c7848501093e263c9862f0d72055cac9811103521bbc37a87f12a1a123c6c4cd8909f513361fd859f0d6a13321fdc6b91ee50e8e46f80ef0f2618bc7c4907122ee022c3fb91a3002e0c9c0ac8559212a0ed41fd80692252148c1d151a393e2468c1928273075a0ed48a5815127b61cfa3fbc08b0e1209dc3fb82d523ca468c69ec3271a7947968f28eeaa3473dbc24280828fef09dc38487f7064e468a8f2c32522964d528d1c2770e123ce43e38f6f08b6020a8bbc2370f2618bc46f907126ea1ad4ac98b1d099b14742668683116a44a258ec9f12346479458e8485091e1cec8bb8084963b1d047b78a571639479639e873f090a295c9c883aca347468c3a0873d275a1cba8d1c485091e4e44042914b0e7e45de42687faa297295c8f2872ea0e31ae40ab8f73036a564c72b89f122521b94a5e80f29f131e4c31780471f12021c8c886e32b2604549e14f89a5ea08e40fe8edd2296097a077c8e701dd0e8e13983a32b0e199277ed183073a16ac2a18662927b0c7c49e83ac9c0b0edc687cd0f116129be437886b04ee1fda4eec15127b524f675a8340925f0aa48c2492b959a392246ac15718f654343f88661116621c43df47f396ee41c45ae46e9a2ba38147ed464f80323dba326c3651fb5167e8f5836722b903be44380ef080113ce5c28b8717222e2c1aa8b8e880310042cf40ef91d603bc35c86b50d3e18e43f986690c9e1a0427990350b421ba449793e511aa0edc18f855889e71fcc340912901de1a0c32684f3116b1c2413890af0f891fce077869f12561fcc60488df0f1a24f445a47f3925603bc35c86b50d3e18e446f90350b4209dc374892f11aa0c7c4ee886b14de460c91d918505521fca537c31f00d6145cad087c70f9243bc77e8a6e93bb03bc34f892b11be18e42d086e9125e23543c6859b272a293c6ad8dc1109e18cc18f86b91ea6126437086e3112646443d28253068246141db94bf0f9229ba497cc0117ba3ebc5dd8c0f17ee36848d18e6c91ab16849ca878d149e29342cd8e7919da23541868985125e2e745f68c4117f524f65278d5b127924ae077869f13ba30244959394927b2f1449e8bf898cf0d745cf49dd93ba21bc436886b11be03bc35c869f26f64f3ca20865b18ce10bc9f185590f920edc8c18a6f19f750345d34a6fa72a293c5268d5b19da226c5ed8bcb1f122ffa4eec0ef0d721a7c4ee8a6f178a3024a6c8a4f1ab6300c5ea859b19f639ba537d37b14de0c7c97d956d1aa6500421749dd81de1ae43198ee3009a2772537d1771aa640149e783270a3e29ba8bbc5bb0b7a196432b8a6f192a43bc3c040ef91d603ba869c04b04bd4026079873d0a8601b274ac1bf0c6604aa3c6c78d17a5213e59c8b3d06aa2cda266ce7318f61c24abe93cb0cc503be46f863901de133480485a10dd2213c60490d317f1213e437886d10d6213c33f912904e23174877842f29624b0490b8a9298bb21bc435954f22ee)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x155a171cc390223237c1c2810f10f613bc3c4877b0f0e04442dd85bd0b6a2a6c00d8a27003a25f45118a3113ce28e44f28a1f10021f2c23c8eed0cee19d437483fd115e293c5268a511cf233b47298f8b113636f417183ce8dd316ec2de808113ca279ca0085b510ea013453a8a2907d22aa403586e9041e353253ac7cb22060b9c7f48ec9076e24f2088c10f09de1dec3c488df10f604448ac87ef00ce29d464780f118ba322c41493071d2a1ba2647cc7b1c36003c2d5912a9917317440088291fd247cc8f580131fb64264881801a98bb2a6c28f8a9294eb29d404083271c9d13be46f810f10f626fc088915918ba24bcac984ef11661f9c28f801310522a4a62ec10f10f626fc53a9373010127c60ac89f118f526ce03489b2963b147458e4c39864a4e5c0874b1d904e325251fc08b011210ba4fdc26d076527c68228d8e93bb16ec2de86f2937f16ec2de88b2925f11946938c8f0edd192e2ac864a91ab0b5c41c48c388f22eaa459c03d007e1dca42fc65f0cc2055c2328461007d1fc62618c388fdf0c7c64846f5864a4e5a346c013002251522cfcfa5176513beac98f732256004c008803f09dd15de3b9876d05aa20e22abcf3910520042277d31107d5133625c926a896b1dbc11781df27524a52234c87b1f7e0fac0ef93a888cb1dcc7cb876c857b1e2443d84c9008a0af2200c77b0e0e21ec9d982030de50d4e38384c906a632621fdc5730ade1db21d1c76f0aee1dca1ccc4ef10ed0d4e6828772857b132401e8772821f234c08742a38f3e462a10ac11107d1079e4008af0838b13349fc411180d619fc966410f91d6012435982bd10fa16d430c86071d22237c473810f063e21dc2328111097634540e293b7096a0c7c43b8e2d278a53d20e2c8771aa6230c4f841118d660af418f85b51d22186443e93f700f619fc8948667230605641a081ff007d043e02486b3057a237c43e85b50c32181c74881112452085425d84b706a620cc0e2803f064a21dc0f381e326a20a8c1fe810f286e0e8a151c3251cc20eb41da82a321b50d4e2da900529ea04247544307981e39b45fb421580921acc15e88df0b6a3a4424f811110fa18649fb8669042a4fac603830718020d4c5fb43079402235210ac0490d660af42da8e9100f6199c0ac887d0c324fdc894839911be04442d0849f200a53d42348c550f8e1f244008215060e30045dd921f17ed0c1e5008f58842b2ee45ff921f17e904462da86b31d22186443e8f210222085425b93fd207600fa088c5b510fa1acc46f8e910c324fdc03d86690d0644a445a911c8093221c20088eb009103be4278b408093239c088830700920fec07788df180e12d66048bef285e506426640ef81de0444183804907f6155c3e48c0907fa12d22abc7930d1a21ac54344b5a6ee2944729942f28b10fee46f84b507f6155c49787fe8aaf19fc28b950d235e43bc2178c95059e53d438a87c687f712d418f83fb0e2e1c54a7a8159278a1ad435c903521de0b3c9da8558896b1c249bd83fb0fce44a491d82770f66543421743fba7c652c41fd95a1085e44a42de88b32a1901261838111063e012449e83b707ba460c1ec93b7096a2fbc9ff8a3d1996302482a84cc896b19fc9db8517235e12d43e485571802303c5d38bf716be1bec6f088011e72288c7398f5314de503a2abca010aae226c34f8a3d151e332ca7a8fcb115d12d628b91af24620c14a7a4049860e0444077862f0f26237c25a8a8710d61a3437a8591091e1414024859f18111bd618f918326d21fea346c73f0e7a080c105848f2731167e543886d10d61e4c98680690cfe123c804873d0cbe1f2434f8c03285e22b48928a50896b4decab6430782220c7c077862f0f3e3454435886d26d6237c2d0830707fa167c25a8c0718123a4c436878d109e4ddc2cd8a4f149a356c67683b91b824ffc334869f076e198462788a4896b0c7c1fd84b505ae0b2416982cf04b21f1c10285170ffd12d621780890d72055c41d91f7258243921fdd3e3296210bc89486b925990c1e088831f01de18bc68a886b26d6237c2d084b5060e302431788df063e3454435936b0fea4fac5009377149a33b49ff8899076e19a41a08d0d264a08140ac94f5273212042c885130a9d0c1e18f862f1a2a21ac9b5879f11be168425a886d2ada0fec035867f0b22145c96693812ae6199434f9035060e1f242a58c4f14de13ec4528801093e0edc2ab8c0117ba3ebc72f8bf68aaf280468744b591be301c31788df17b6166c60a8d1510da55b41fd806b0cfe4b349c0869f060e4e542ff8b40822303bc08884b50b3e1a3446f87f7273a0ff43f786f50aad1fbea3484cd0f96519225ac4b50d1b044446f87f10fee33ec2c4870907fa1a3416b82cf27c61f1c3e490af0a3e05443f788bc8d1b4dec38483fd085e022435c815710761a343e487e722524f743f7c3b70fdd1fdea088ba48fe3237c077879302220ff4317859f296e1fc426888d50cd226342178113059e1fdc42f832702b226fca0180c2931b1ae40cd8e5691ab50849bb47f182220ff446f80ef0b3e52dc38487f105ae0b3c9f187c70f921f9c857851f225205443fb86610d3e22f41db8d0f09a122f62ac89bf064a020a3fbc087011650040fe8ec68fe34dec384811107fa237c077859f296e10bc04486b902ae20ec34687c90fce) (ReplayFast.packedGroup 6 0x1b3646984b5119e236c95346cb86da2d4a25ac87f096a1c3c4128e670d961e3c6f1842723d11b2e43f86cb0d9a47a225ac8d70969162638887f1002512d643f85af0d6e12d43838f210cfa21fc2d78877063e0c9ca2b866114d617740a89366896b12d446987ab0d6e12642d7867d19ba197c63d8157211a28ec43f8a210b1208ac41790e2896b1adc24c887f0b5e19f466e865f18f6055c51d84b507f61c4c56e44b590fe12d45104aa983661112547c22d264529d62268523241601a48ff4a39845a1dc2514c0e32119288e18f904107b20a6c1d94a1f9192067c9058667143b118456c49f189921db2493c82f124d27963168ee293bb16bc365882b0a3a1e3c333871515451f6e733906f143a3fa40ac87da931b50947cb93de92c339a42148d27235924f606e85e285ef18b42d7918f01d20bdc3168c1f10bf030444948178c5234523f9d0430f861cce82187330f8d1f6e3658cf48e5f0c8c64846f3905245a2374c4c908c91b9643d9012857b0af45ea465b87f611842324269821e09a406046598dba43a2329c8290f8d194601f803d010622cc3b8870f1071162600c8011099220c479645859e7600fc8178a20896b1c4c192801127ae20c425a4499884a492213ec8d30437043c088821b0e221c4c387849902ae069c13e449991ce23ac08886b5021e086c439908d02b2003c2ac8111021e086c383870f0d3e0edc46f93eb093109f60438081064e09f2277cc970021134670088ac893708c4849421b91d6239c10d42738aea15e43b6421b91be086a134c54b28f1086e10d8111021e21ec13488750b7616d432c849b04e6021c0d383b50f02077c41c90be84e721ec0088273076a24bc16b878709923cb224dc2690b7a16ec10d810f10f650044df86f31536289c040801b0f121dec3c38801085e1ba2134c10f0dea043c134877b0f121fbc10d811110f6126c268912b105209dc3e3865b0a3e4f6445e44d18d72503c00791eb1fd247a48f98fdb0036200484c91028937044408782690f0e1dec3c487ef0d3e2dc460391cf27fe4fe49f58c3f172a2e9c26890068933490c6034401913222743e593f884fb09f41da43998c663b8a163c2cb058e1dba140c2cd05a21dba134c111021e21ec36e889284370444087887b0116424c2ba85790eda1e248cb808b011221d4a0486591b910446475810f02221c3c438821b13e2423210dc10f02221c4c38880890116021421795928223239c475839904d2006408781110502022c04488df08021e243bd821b0fea126424d84ef230610bc49e44ef8a1e355a268d3eb149a4fc46768479187e2e4a24dc10f02220a042c44499a25210bc3724401873209a41928019002a043c08882810116022446f887b07460fec0eb81df085e0ed476e865309321004838873e89331fd423484990b12355c8c1446990f63a1a1cccc3904d10d4e2638e9084d3043c08894090502237c43d82690ef61fd406087f1073109a6087811128121fbc045808910f60e8c1fd865f0cce19fc89481591dce021413484c308d608c443d8115207e3a1c025849d040e1cfc152825e85c72f344b08bdc85032c7428e88271de2502440b411191ce0442108c2710fc21efa088c8eb05c616d410883250032044408783530f0e132414084691f1a021c0ab88390766077c7df4469864a075c0ec849b1f7d0a0617185b50422006408783530f0e13240888325002a0a047c68087107211a42c49183183219fc4c64281876e043c1a9878711be04443bd93eb03d6301c140889a893723541d6435385c6043c43d85b50422006408885771d0e1322171cc3904210a065218e79178a167c5f742118222043c43d89dd042109a698a8e908423237c087887b022227c437982e30f121dec3f782110fea4fac3c3849b09a2301c13481570756510c140866906a62262140ca8f0cbe0ab423093d284d321ec4f886f30f121dec3f7821111be1fd4333866108c244a4140826929aa0ec224dc8df021e1fbc088877b27d61e1c3c483b709a2126c64344d19922043a24dc66909a10b8e08888df021e21ec4df85770fde27c498a803f10be116423084b90cd21a0c894849b0cce03c427780f311d6237c3fa810f10f61dbc165912904d21a0c33489bf0fde0b8c1568211269a40fc025825c85c7043c43d876f10021fbc1db872f05c60b2c12c44ef84d21fbc163822d1ede4fac3fa8211055a0edc268cc07113a0d4e5218e7917de51849c642e3a7d62f1460384d125062f5475d93f3057b3bb45d94111821e21ec088801500320b8c3c386f50b6a132415e801110520faa15ec10f02220b8c37a85b50f0e1dec3c488df09de09e41928019002a055c20e83b3076e4aa4400875f057a07a477e83d90fb50b8e08788df022213bc13c832510f60b8c2da892f083a055c1d983b713ca20041a985851dfa48c48c14585821e21ec4978019002a3a1c15e44d18b0a2de42688b6c8b0b16142688ba706e22d7a268c8af149a519c6768eca857b066c0d183fd021e0af402684d10c663674710812889a31fcc26888af149a519c676889b0f962db41b08b3686a7043c43d84ef125e066c2da8019002a0d4c7ec862f22761cfc39e865103ae1bdc270877293cb09e4192887b09de24bc0ab83b3033616d400c8c950eda1dbc95486510992075c674862f0aaf138437b44ef9ee6)) (q (ReplayFast.packedGroup 6 0x33ac8258c4700521c0438188f302022a5c057912f081d017e46b88db18561d3415888db03120cb435b8de3117e16d48a480b9187a1254412836916f62bdc5ca8a7117260c544448a2d19da25c4623904b129e017c3e487cb204a2e6a02fcb7b01722e5435b8de3117e0ff443f8cd9113219a43308133033e42cc1cb8d27055e099c7eb902f03aa017c6978b9a865b233c19642b181721d3446d88cf03121adc6f183fd1e9a1c3c3a388a90c720da45cb8b7b172a305c411836d111228ac4b482b10f921f2c5cd82bf8efe28ba158c59b062a29c457b888926f228b45158e5319da25c46758c47209600a444d893914120f0c62c895b057e210c17482b30562250a15fc3151f86204c15d82bf12870e5c7f1835a8313399c876955282c706240b189428e9b33ec602440f8e9a103c1ad4b0d8d6e2c32014c7d1005134be383933299f7236c4b34cf586d22e5a661c4610991325e5e58bc71c0e2f02463c7070ef21db2346c00f0d1909ee28e886b10da3bc43e388c7002a09ea623d04b260245e2206c3151dea48dc6d78c4711e60894206810106b52176403885c9927077c1184c8f9be64682645c1450729321e3898a7e98bb00dc019910d1585311e48f88f3020244ba61cc03700662a5c5614027818a009a60fc4791afd30665db847917e52c7600b8cc2961b33b44b883bb25f12c16383924095bb0c5438e4a3b95e6316a51cc94703e9289638392b093bb13243bb49278ef61c1c2324585801e00442c248b99dda2e4a42cd19316fd214e3c58a388173235c05c482f810e022c43f8de30e1e24ba0adc859058a1efa091c14f1fd502e635b80b919ba188c09180b31251048e09185af0d6e19f432f851711a602e482888cf19ba04cc7398c47105e508c933815b21da020471688b911b653e43e4892682b7056c740940b2ada107caa9482f82461adc66e80b920a2233c2d7867d188e39cc0ad88d3105e11b442993f51bc6233c2d781230cfa311c87680b911b6234c8288c1713b9214e79d8011007e40bc744415b810e20b40ad80830e2e214a50fcb5d0f962d624eecc0b17e630443e58b75171a2fcc6088bfd291a47e24bac5ab251523365fa8d2f17fd231e044851d2405056e0438e6702b5231698e8c1716e9214e034806715261ffc28f95388adf1e5c95f41c186c6353a091c0b90b5e19f435b862319ba4144467865f0fea20bc6f680c10112162c2b786f70a06236c0b881c1024624a2417d4a70171207619183428fb739ac0cf88c88f1f080c8b946c78e0e4722358c4611e3512d625c846a82ab1c4438980828173235c33e80b90d6e1b1c10c86b1096a234c2d787db02aa1e3a3edc4b50d6e16bc36391490cfa311c46986b1119e304466e81331ce62e34740882d0f1e1c2446387c912e91e3e46986b10d6e233c6088cdd0266302c3638b8d17e61f2c4ba41559ce6197c33085170296055403690af04022892363c6b1096a234c73386c70da343b474046b191ae12d435b867d1ce6337405c85af0da21e3c3ed8219103a19f43ed85af096a1adc32f85171ce6311c66e8b0d105e20b4358482f8b5e12d433e8c470d6e39cc469800f0022236c79346b18e12231c857873b029e1ac496a47db896a16bc35b865f0a2e4b3cab687e711891e3e36884b50d6e19f47398cdd017216bc3ed82190f1e207687281550fce0804040478f8d6e1f6c25a85af0cfa311c66e940b1252189c3c7882d105d1e3e2d786b70cfa197c3ed8cdd281624a431386d1119e12d462385171ce61e3c40e882f9fd20dec8ae481d911228b46768709118e1f2446d8cd91c691e3e5a088db11991b462d784b50cfa311c35b865f0a2e165c66e86d1032e1bdc46d862725851b462d786b7096a19f432f8517188e1b443c7956d083e0da487b46d18d6e16bc33e87db0da212d23edc4b50d6e19f473985af188e46ec1b187da8f1f16bc368ce7329722c32366c20b1f251b1e415851d192a27722efc5af207912d646d88d312ce301224cc2fb040a097a100c70d04021cfa05fcb05111102e605f80b909321b1c25a867d1bc61c3c43f85af188e19846cd819f0fe224ba25ac0b9017e1b1c6f18499117e21fc2d794b90cfa534c66e860f0346177a24cc8250e1e1b1c24c878f0da24b6205cc0bf0d8e21fc2d794d319ba4cdc05c819d098e1314649803f14ea4f5c7e840bf8b5e02fc33e86b719ba311c7398de3033e1324693902e817f12d443f85af0d6e02fc366881d0cfa233c417865e903b2074429482f8e0e0fec6f6873d275a4022366c0bf0d6e12d443f88d30b5e19f466e88cf0cbe04cc8218d9b2492232446b88db100220bc9f592e7161a40ac5098a2d02aa1b344448c0b16b636f45d146cd8cfa1b3428985970dee189c493d2c318222e3445d8ba290a72364429887f1192249c50f8711125d287e43f88c90852249c16984c90ee1214e43f8089143d1b3607691d1010103b63888713010102fe33e86cd0fe221fc2d7870710ee1dfc3bc86b7096a234c32f8661017e366c5868a6b0bba23240a5880110a60204289806d119e236c31380ed04161d0c3e48a3b181630445ad8b8d1c3e2e8a51dc889145a28cc6768e5322ce28866068b5d1b7a2e92466c3671749214e00c81db1876150c3a147f18e6a0302366c6b7096a21fc46986cd119a441442980c11b3619a446c8ed71809) (ReplayFast.packedGroup 6 0x27e64a18ec0937f168c560497f974a19b45ca496da12a47d41d7452f913222742978167253124f662194dd115d24b619289fa91f754a403648338c5a16cc49e472da13a2faa376c72d0dd9027e3e6809e8e5b239c2698121179a2fdc4dd8e7916462b8c54e8c0f0e5a30544f987cb0e4a1cac43186ff0dfa07cc62885cc8e5b23944f046cf83ae3d92253c4a3094e30d211ecca310862c84147823d29c1161e43a85b71a0a0d02292c6bb25c5148e86487d889cf36f47078c4289030fec291445f9f6251aa210c87310ea11aa083c631020d074e4448cc71a5904760238c8f04b9041e0838047194d041e472811d03a6139c0858109020e1cb43cf89610c6223ec0ae8047084214942c382f305a6095c17681fb00da00ec2408515096e117c2354587a3f610c425d83d1063e0ecc138827900da00ec2408a488a4b042c08485b7007607ec70e8d4d0861108621091fb09761b3c4968a050b6e10e495d803a83a70474318872d020e139c3cb81d3021604243ce80470fea149401d858703f64fa44fc83f51c3a47ec46d883322d924b63678e4a8a4b18c447d84e703a6041c396879f12c21e5c0238019096e16dc22f852509fa1204969806d040a0bb4a6a823891f70394409c1b91e2114969f4846b0a7a159c292445f89ce16dc25b810b0c62011c435887308be2c7427e856b1a4e0bb42c8933c823b139c08581090c62011c4098587096e13f42c88631023a3c440dc86d0823b039408e88c88b0f555c01d81fb1c3a47ec25d84fd0b0e5262409c4e7021604240838631008e204c08e81b911f647ec3688481007607ec70e48fb811623ec00c848104720bb403648fbaaae4a3a409c4e703a61cb43cb89f9021618c40238f1101ca2324240936103f638748fd86bb11f5139e31884e7183603a494881b30bc624b408a85491025139e318804709ce06fc8c84961808202c2273c72d0f3e1e5c3ce81070c6203d402381a303663c4407288c900d6258424f84e712da1a5446d85a1274a2a5c35b496d834a1bda4b0c1a3119225849b084810b2213f24b0c1a3119206943cb801911f5250e2ce859b179d23ee2c884fd1a8a1bda396c1070c62011c3968089021606cc9648c1b11f600648f848fb8c621cb40d98f1101ca042c0838047011246346e382050b2201b2396c6310e5a06fc788472d820e18c402380e901b6039408e878d26c21cb428084b702291e3600c81fb2302360c0088115097647ba396d36109024b4c03682f90f19041e31880470f164cec45f810723f612f439685030a0203a406d93610ada1214a0f8d290229041e3c58047267618c408381a30366020478884b901ca140c280854511934b4c552806c917f08b4179825c905f09143b94813864651ea3c6d4530e9b022c04382f304ba349c222472d808e3c44281850103721514368d2d3264e01b235bc78d17b91a36383877d0e79164e3c98629250105f6075862d02fa04c227cc59d17d5113608492ef262a44d2196c60702161a32158d0e9021d086618f8343230a03ac154806c83c321ec383877b074628920e5c1e110de21d443983a30ede20a43d78fff002106263838f0e82432f349198bf6817330645e4405f9c3e2d5a020c8d30d6e1d340208089011620ac0c4827b27922322020c0b900be2f2435b88d711b6233c6058ba3182211345c683bb008221ac437887f11023a5c5fe82192716015c2cd8b75062a4a145f986fb0f963f92020c05f11b62e8c3a680411d0204840e582b102160b261b38b3e8397235c02f88cf089a304446d812127161adc10c80411d022e345d180b917921d345ec805716ea072c46488bf216648140cd8367167e0b24330859310e221d40fd8341068a05fc27242c997b2233c60888db174619a43738cf90256290c06289bb1b69072e0c383bb181620041648bf31c1a072a164cfd90e1228ba0e5cbfd18162c6c56d8a9517e61f2c27c41218082113446d874d0d6e378c8599205024216d48918d208243017c22688db17461d34412836516b6010435b8de3216622fc3878e8106ce2cfc090876f04560d744df8a9b16ea0c8c9df412180be2f643a688cf089a1adc6f188bf1822235c60580b917921e2c3bf8bb709922fcc776902f0cd208ac2c9404180be233c2268b8d062a236c5d183ff182202e43a686b7010e20b4464832d1a4e0b244ce836516b6072c10c804105620d9c4b08b3f008e0484396404197fa2e8c5e48bd900ae0d9c5ba8b3f04b225841048041008e30646588bb68397017c467844d171a236c5d18c110e9a02e418a83ff105a0d945ad86b7119222fc0438d27055e0eec5e48adb152a1c3c4178e8326464f8c3c58bf318321f2426488bb113616d40998a43147a198473c89bb12de19a43958725071e072c43186fd1fae173c4aa80a511f5113602f874d1cce1b42214c20b0e7d017e3a686b711b6017c044808b1056062413d8429220d103e2c58ec2865b2c344388faa8313147441586b7192a50248ac86672b362a8a057c01312d9017e46d88d70e9a017c61580b90d6e236c4678189043202bc2da82b1089a147c1b4832d23f620b47e88d2705920db45a48c172586097412c810903f600e2196c10b25850ac644086b71a4225fc30b86e71ce6132a057cf4d06d22e5c5bd8af7172a2adc5388b9d0b360c544448a2d145628dc67689cf12d2))) (q (q (ReplayFast.packedGroup 6 0x22c414822d1b1222443ff854b0bca21b42d885ad13b9362693e870f00ba1fa434d8caf114a21d43bb90790bc910fe0db800f104e2a6c624805d087e32bc0b88f551a1a0c8c89e851b1e492a6e3bf878524fa1c3c44887ff22ca152c1a285e503f621b42d985b11535358e29e87bc9abb052c3324cf781d61792410cbc90cda2f9a40fc821103e003a678c6a317d122de7f688b71865336e67b851d0d8a16d432f8177104e1c3c7688a591fe631244484cab95de3ac455785511cb62dcc8dc891f0a3a29a44138ed10f9242bc44c866919b62d9c6238b61192a32aa66dd0b50b5e054432f91e716c132aea04851d02a21ad43334c4b9d62168c351910f222e25f46b18c32860730442688c1285330a641814b198c463f32058c631008e02c2348c0e90c4e1a42584c59d241128c68878cb7222d289e3518d5d221d279e07283f68f1b12dc3c6474b862a25a4917874b044616a44c149e3808e1e5c104928523023794674886f0646121445949df8082277c3df87bd24ae01ac92949df80821f943f3925324ae1f1a1bad29306e925f645682c1116120d64a888f502823f823a4c7971a691af62a585dc8ca3384449e458588f22cba1f5c73b0bcd08562ee85e10a961dd20c8c181068503de18f815d0ab210bc68640af863e16dc43b88350e2a042c0ae88f0807f13b4217403981ee23d2017cd3b101a15843aa400f801e3f6c326836d1d0100763bf87070ee5004e2d186a31e9238bc2f7400f8c9a3a04aa980af003a4bf401c87490c9a3a040098011001e20f401791ed110600fc454888922721944515877f1996279c67888830c9a3a040098011001e5304a2a860f0b3216d451888e5161211e488d91f2807f00bc2c291ec805f1934740801d25fa004c008800f007e1af4017403f803a4bf43268e81002600440078dfb0d3e00bea60861b005d00e63268e810022004c007803f007247ec79d86170c1620d434f86bd196647b40588dfb003502c62ca879d0a05007600e88db261500be1b7915c803b004c008800f144e02c426988a90c9a3a040088013001e00fc79d8895111228ac665801d03221e2c3b88801115a1ab4355802f11da20e2017c0130022003c4f3864d1d0222245158ccb1466394c01f897d005e3cec693801b2132381c42088430a66160c15a8c4a832300e4a7a82ff0f3a097200ec64d1d0222245158ccb26de064400e911f23d90076058864d1d0206448f6801d16121a8c6fd80af91da02ba00ed1ed0f2e193474088891466394c5168ced09a622a40098011001e25f400e9051146236bc16d82ff05f2006c41d88030052211c4fa88430b0601b43e989b102c231620c8c70901621e5c3268e81111228ac66580110026003c01f8f3b03223624655877313be200443688af115a310c1fe869f042a278a058c0110026003c01f8f3b0e9202c40c889df19b628b45198a2b1a3e33b47298ccb11ca47cc1f5869f0d5a1aac58c877f0e0e1dc43b9880110da21bc4578c4307fa278c10a936e963333b46688d1f0022004c007803f1e762c64693936e963310cc11d864d1d02426444d80130022003c4f3801b1c0e05bc4be802f237230cc48f89d312b22c6433c80590b0240a258cc64d1d02426444d80130022003c4f3801b1c0e05bc2cd8e231631349e3c291309633004c008800f13ce25f400e802f003642648dc889b16323e921f5c64d1d02332c00780110026277c01f897d003a00bc79d88ad1162200416083fd26de42343b883eb0f0a1dfc437801b13ce42647748eb10586381c44d89e3186605bc1f489d30a4e19e462c82931f49336e32688891d01064635185a30c9a3a040088013001e00fc4be801d005e3cec4448a2d1456332c6758d09221e22b488b819110020b043b88c330efe358c4f340b18e92193474091ed01622c246f7809881631d248f6864d1d0222a40098011001e00e479d80b1111228cc5158c81199633ac6938cdb015d349e88f84a912fa007401788031bf6245491b86ad1a4d36be0098011001e00e479d825c8b0b1614985464d8022003c00990cb11d647ac44a864d11a623ac47380130022003c01c94250f2a1e24a7a4d9d9d1e1d526cdd1170d463da26c7c5a30d4638fa2c2c0130b09297e2c98a5e8d231a442f04d898efa1dc26b1c10106ae41726abc06704e249ea6a7c7e72471289e4728a26897715d425d93fa9a7b178c2a48e9a9a5b185c25f860a9a4f040464187550ea6201c7c24cfb8c4e3f223c6c61f008e042c084878d007d13be504903917d100ee085810909de00ea300c8830c0206942324cc7a4d21dca503c86f10da03ac8b5499190de492a3ecc5ab03061c542a4845b283601b2291c5b1091617942d58742865f0c149c240a7960e0104591400399da33442ce90fb1132172414b816b0a72244c47e805b1266264450387d9000603541978523139d000e00180a7237d1f66668859d0b9214e423c87d88abb000c05292d1077a15742844cb18fe246f2653c6251251328e0ef831f085e3b741da83db02b9323e8ed89c493e3287407683fb13e103b638980ed02aa021494a4c5190e216ec2de88b304563d9260dccb720312c763519018962b3ebc0208942961b19b45f149f987660eb40cf90ee928727e44a18bbc9547293449e4a49a1362c54a6e4a37a1f21734504cbb908f22fd24fdc4071731) (ReplayFast.packedGroup 6 0xf601e81af018a00b408388e5088e42bc9e8870f0f921314231846104a20aa419e889118de095c636887b0f8e09347ff950304ee1622126c1eb0ed6250c12c824d017909664a1876b0ec209344bc42578e1e1d9c43b4251807a130c2308463098a06bc4728447215e041c01687c908760944400882510521d743b4800f04b609640d9812505f2224c3ff88910a8e3ffc78b89430bde1d844568a4f149a240c676889911122082128c43b007a06bc38782510ede095c1a04423849a207212bc4610986006438788e5063e1f1c52c8f2511f6175c179937084a300f42308019045a0d0418f8f24849b26fc4448d7f145a334487c882e807b06bc06d802d020e239422390af27a21c3c12688270bfe10ec3bb822b007a146c2108340849b06bc06d80c5005a041c4728447215e4f4438787c904a217fc21d876d0eee1e24116822b049a00f412b800f09da1e9c1fe841d0846186c4a1881d0ec210fc4bccaff157e29e45e38bc9177e2dfc4e38888887f250c40e89bf111235fc21f866d105f3a8c5ef481d98222f2c5048d7e8bff0aa40fd82470ffe0204436854308d509460d780db005a041c4728447215e4f4438787c910021ebc4128829001e0944436886f08d60d040fd808084a31c3c128834110ea1084a3a42518366036c083870f03d607ec19e808110ee3d4c2cc8251088a0ff447585ff0ed50946128882e8d3710741d645fd904e20a400741af837e239422386d10a860d240f590af24fa2244452802d020e4f4438787c90d360bcc1288245049e1dbc3b983a3024e04c440088250f62127c00780f5201a17f40d1819d076225e44a1876b0bfe1d843da89bf11122a5c61c81ae8d37207434d42478eda091c3bb49bf98162fcc4108e7f176d1a6e2228f55020e1a6c1a148fba4ae0b3c459c41d001d1dae6088bb917ea2f2c4448c851f491a6e04083fd0e1e0c7c13f842124ae4c543e3894310022094475869b0bfe2fa460a86a317b517fe3b085ff115d1a6e2f7869b0ec3304c5f58bcd0242446a34dc8ad0bff30a45278d77104117be6088df91829111e034806707ca03949a387fe84af08b41258aa9001d08662de85bb010106de0d38e9881071c1c942402d91ca00b202ec5a3144d00b602e80850a96153410c8e450a861f2404183b707a206dc11581fb0e260d148e981e9088e1fd43d8802d10da1dbc3c5804b0882095a016c13718de540c43b88830059111e3c282ff04b1086607185b30bc906de04183d1076e0174042854b1c8a15342a180810e2216c425a846b0d364c54074833f009606dc10c878521a108663e487f518de540c01641b78f124b5a016c5ff111228b45158ced199633ac44d8a99163e2b7c6068bf517d22f6c60a8a83005a312a041c05d010a152c2a183430682038c0fd80810e2216c423581b70ec221da040c081010506de02e87110b62324402e85b1010a152c72290ad0a861c4425a854d0686038c1a081fb08d64c5402588bf0986003c47687f518de061c24f844703d6149c3e488770ed61d9ca77825d0f8e0b6c8a0841d1a1a04cc0db890d182506de0db8b1b15b6302c5db8b3f17ce2f6407e86a30b46445c6cd8e3d138a202c47f89cd135a400a0dbc889146628ac7298ccb19d606dc10c85ef108645445f245ef91563be44df85ee836f28ac66581b717a2443c5ef41b79b66218c0db821986de2cca0dbcceb1996443c56085f2835f2c0c53e8a9b17b5021679a92d311f50176439886f06420c8c02e88b3035e2394042848b0a9642ac36880e9067a0862042c8e500ba06bc4378323064221cc45988751c8a1fd417f80850a86153425a85e501d20cf4869408591ca01740d78e450fea42ac4378323064221cc45986d100da03a424c804b0972212c3b6405d810a23943c5877f0a96125c3c287f522c62ab402e875f01d2012c17640858efe1e2c3c28323064221bc43a8873036e01ac2a1854d0bca03a419e804b11ca1fd42eb842128ea020e0428083001d175e3bf87850fea1d943ae825705e645920dbc77f0f0a06dc47287f4836f4b4c3c4878b0f0a0c8c18f832110de1f2402e80eb01d23124036804b05f20bb410b822d0eca00f43d384210a36003c2eb88db10ea1774307831f061606dc22283fd0bfe22245158ccb12d227745618b0314fa2f6c5ee8a9b97022f5c4e38bce93bb27745a180fd06b527768878ac1245e2e0a2ffcc13167e2f9c5c68bd90d46168c2ff8ee88baf19a42eb81b711b611141fe81a71c8e10fc4448c1117ce2e345ec8c130e6722643518b00887f28b45158ced1996226494b8bda835f017419e832110de21d40758c4901d2038c38788b3043206bc03682f904be012c25c84b50f5e1db210cc54b090601b40258d86835f21bc38786f310ea01ac2a1916508d612d43b4804b04b50176387843f04321a6c43786f300ba4a1c0d7469b868651ec2d5854b0bc9086643688750b6616c41a281fb116506be93e948b28f61ffc40a916480bb10fc93e870f0fc6312402e87e90d3632bc1a488a51eaa086443a8323227a45042f2848308b21ccc3b98827048a3e5c0d78185033e111221fd27d13ba10fc54d88d1189201743f4869b0692061410c8251088a067c2184a9b93ba1dfc3c2927d0e1e22443ff8a9b0a96209c3ad85e5001e2ac443a85b1068a07ec04049dd8efe1e2c3c2927d0e1e)) (q (ReplayFast.packedGroup 6 0x1dd2500c8e701d907162d7903305ed03b607688df0fea486463380ed0c4a329c8de867d112621bc827934101660714a9493252732121c04041c581da46f433e934111be3a2402088eb194e18949f585af24523ff46038ded0cbe1a7c6048a01038a343a6f6d0431bda159c02392dc98cf237c3fa80ed237a0304653867d0b5e413c9a081570166319ca11833f1406460ca22848d090e1ad402580811b06003a633c8df00823a244758c6724513b263128ed89d1303b473ec62521d134a67ea872a98a321cc73e908c98772d8c2038b78966318b487440ed81da043c50ec63321d11b963728d289073332c49e473196620dcc5b340ed81da23ac93a40ed8e62043c874887b0f12239c36e862f0dce18640258c512676020432f80410a2603b2398c10f21d2010410d88df0b7a0c8c36e86e711d61cc4330448190e605561908e8881db055450e80ed0901196e2628ad882ab15cc41c8c3b010e055432d42d385a608da376c87510e21bb226bc8eb09ad1bb60f48737142d135e74c86ed09ae4784a334ead86ba2e8226bc6ed11ce135a6f9c10b0d7e182a376c8df1be6312c2db85ad0dda55bc62585b70b5a3ab4376c83d0e8e3a8c46992291d9230545dd8ba70dda41945fb4ec9907a1d1c763c35d1d2d37ce74c8ec31be62dbc47582fc9d8723ac760d56f1d5b0d7c83f4ea9947e31b2022cc4b008a17e48744ea38f2a3a3a74cc8eb20e53a5e5768ba481df03bc5a14e958fa60f1c862490b8df6242a416cc4b256e31b2415c82b105a003a747c70d26552bfe3ca901d15fe50a2659c22b19653a261919315198d3a1e25490a91b413a0e5f0859d17853a065ef859d178139b65a8859d1699399e2d18e669cd72f742d18bea8f6b1ed45e64e6986e22d52724c35f16912b265648ea916512b261b58ac91c91399e5a8836b166939867568b5686130c245274e5f818602020f1c7710eda078c11844f989f22f3272dcbd30d462f82229c45317bd1b9630e8787097e1b942bc85ee944f15342d58a268b0b16145984cc7998e1db2706c3211c19154e2a990569c97012c47582a58e0e082415f825f054a392a72bcf391895392e10490c69a5f13146974e2f80321c348674e219396190270fc73d091201b2361c32106460202360c6c10d8538763198f509c3721ac437936a9c2f21f4625809a9c1b0c7c191925d08b60202700c7090fba3d9a6fcc7951bca3b8c3a084f5009537ce3c4901c88cf0064233925c8d871b0c0074dc98ef6402245ec8bd0ab20794193c32701011dce00c87131ec9174e0fe87410ba6224a327c3a30ee63d949c3864e9037206440d800e9b83493c7ff4db5989606226d7d087113136ae40295891081362637d86ff044d361e59e8bd71a6703f45184cdf915e2bc4526866d19da2f947658bde99b72dac5b18b7916d22d9c351866d245532161ae8b9898f70d745d24c79863e0eca637c30d0e59285e43886c58f7e15cc3e244bb904e285a07bc6c509760c7c07b834298db21c42db85b518af1efc3e385430a4103de18f855904ee0eb48488425010e02cc0b98c4f01ee1acc68e46c5863e0d041a18eb5075a0ecc0cf800f10fa02cc0b98c4f02ba184c362926e897721f418f8d4d07a23ad41a183ad0d360ecc20d800f016605cc627909102ba16b4309860919b612ea625c5b90b6e02020c1c0e703061782560c62d01d204b2251d1f90f9a14220e7c1cf0df619ac337823d2176128c394423da6ca1f3c11e44a3839e0c34a7041c9a1d2167423c823b107a1c6c47588d311be2e9460a8a99163e2b7c5ff88030df635a45278e791bb626143928729119a07243e787cd09462b04337809f18ae5382560c985061611e438d8ac1245239e44dd8729184b173c0f58daa96032ed45dc8baf06aa2ec257fc99300952b0673c89bb130a329419885ce95530ecc1d6819f085d2a6e4019150944f0ebc9b6817700d9277631285d70bc23f2441ac0e101010a268308d1107220e3c0c78289106a30ca4dfce7318f602020e2c3c50389267e69991b488df167487c85c91c46033c063846e931b16ec66f45d184f217424bcc80f082622ba481c7011ee923ee97a8087131915be2d985b1010221c4248856e913f267c608482f801e08bc95b882905b1207635f91008ed71c4c1178f2f0edd1d8638884c50c03534435d85ee8bff125c61280808bdf4d7c30094d08baf4994979458983321bda261c73f0e7a082c249806c893703ac232c6930bc1118e24d800e887f0aa4107442384e61192041c77f01050e5643a915684a3524c607424d91d600f4969854307a216ac1db802d020e239422390af0f92094413f824c84b34584542424d8f92093412c8423072a226ca818a430b3226ec48185cd111202e2211cc1117ea282440e888910c631e212cc7c9049a03141ca8c1117722fd44448a2d1a3e09621cac7c9049a226c5218e79120622245f98bb704b33e9412bc1eb068909461e892d30a4e0edc083832b04760944010824d04ae22245168a331a3e33b44b88e5311362c7c56f8c0d17722fd45f48a09171e368c7d2859d28fe219437e86ff29c20a24147838f072a210c424813f02820b042bf8c3484af30445f3859d137d09461db810704a209342ce8be721722fa2128c423103a42e45e4424d979242e45e541afa1f219b444f403d835e036c01e93250101) (ReplayFast.packedGroup 6 0x16bc9c090af1c4a414406180190e12493c3d987af002208bc06f85dd12be177c30785fb144a1dc4437873703d1037e38487f10e76072c0f440c38fce44a408890af0e12037c2d790511c4a4e040898081029e03843328cdd14d6416c92787f10dd23c7c43780c2822716bc28f848b06e9037e05a87e722520444857870901be02042dd8e730a3e503c34f86b32a06199422f882902ea05c408987a70fe21dc2089c1110fce1c2428f865324ae010424f811303c2304c5c68bc917b2306c77441e1858a437c140886f1c51044e08887e70e12147c329925700821f8c3e4832902260b1471441138a1a304206fc7e7225216f49c090af029e02d433287af0fc61f7408887e50f921c2406f91630fba0104088955d064651ca06fc14f225216f433086b9001e0104359869f03c221bc1f980df0186044c0dd933d250a061452483b7104630446878c1287e7005c1f98771045a55721f9c49f09920fcc5bb836318210fce2ab83f30a1a4064a0e8c171e82356c45f8a4f008e3ba471a450d96ea304c2868b8c87e72dfc5b38bcd0f6a0fca2abcb6917ba2e04286c41107e70efc68741e1801e01042de8877151e559205ac7e72252044485787e30e12078400a85bd029e19844ee810f10f61cbc43b80b511d61b8c1f9818483c31f9c894870903c202042dd8e730a3e503c4ee810f10f61dec140865283c31f9428681e10642080c8bf450d8fce44a408890af0fca1c243ba814b194e043c43d877b039621dc32e8621104e4b2c1d141e18fce44a485787090a1a21b42d785b5021e1dec31a86630a3a1ebc4f88e511ec6078431781d7002233a40d885568c6b1ae435a86570c4319342e1d2b70ca514363f39129215e19943309381249e1ebc359800f03c2043c7128e9883c3006411781e082231f9c85781510b86044413e85af2526389465389dd01c2456c2e841118b860104a2881110d721ad485781510fce44a400786210a3e1f9445e92af0b861f8c34f850d10a118862ff94010cc917fe3c09309192914363e4851f0f660c9c1da83b307fa3812088d0af02a214342e880410fc61f743f3919b02221f9495788ee8a1b42bc0a8898d064e1f9c4df850d010216ac0c085bd0c95170e85781510fce1f948c185ff0ba21ecc2e18667131a16f404045c3a15e05443f291830ba20c7c2ac89eb001e50242e193bb0f46354a2ffc709253a56822e1c709008244243f28a3f2ad914364df94090a3a199c0bb815900da143404045b98b363422193c325064d161e0df86310ded0b76007882714c106b643188990b861c92084d30f265d02be24f848708d5006e31988df035a006c0878be505ba2ed45fd8109138a02bc5eb809911a6303a057c0af2039042666881ad0036043c5f28bc7181a19b42ce8117162e2b5c5488108815f234c47580ae8213000c2e540af981e06b400d810f17ca2f1c606866d05ba2ed45fd8ba11d5a2dcc941819917ae21f46018109272a4f945068a4d076e2e2c4e6831f077a0d0c772813301b631e42e88271015e0202084c1ad05ba2ed400d8bc7021e2f94606866d17424a0c6018bfb181e06645eb887d1d5a2dcc58b8ad715221a7c35386a903be181c07a81091572026c5c5952f0b0e203c491458799f254bc3a58a3c83bf21c443a85b71896077c265860b0216003c4168f2f03f6080c3d241df9896077c43a858704de076413c834513ce0d022c3c87510e21bb40f481fb0f49077e04580890b72312c2db8875021e08dc68281df1946161c7519383076e337c8bf8a17285d06663518d65221d060e400920e8037006c0becee716e5006e31682dd01d201940cc817d0bc621d42d88c21003505f616e8065033203a4316818310ea21bc190918f112602042a4817d06921f64601417d840a094c0be806c830703a431691d3215a3084102808108ba121c0c1806c833318b400a8017064616cc41994c5231e08242a485fe80cb03a4316804d02fa380c56081990c6a188408a80650646124c8568c7f068918862d686208c6b2b043168e03033220cc7f3811485ef410c55691530f790b7647589ed0f3e011c5d08635035a0bdc5f282dd1dc6379452f8eef10f22dcc5e38bd7181e4a0c76e42dd85ee2f944f680471dae2e840d68bfb17e21bec16e8ead16e6264c8508bd710d621bc43c8c0f2506467c351831524564f9486c87c9158a0edc8bd93250abf08e49dc42f7974206b417b42dd974206b416e8be505ef043ca11946485bb3b5c4f68669174218d43368bc7214221b48c794648437021c55441ad94fe26dc66588d3181e3b2c5eb8747022e2c5c56b88eb0c66237c5d08c0d05ee2f1c9e08d091c3a43a45ac81ad04362f94351866d221e102c2af41ad9376290c5d08bf1164a47144e08909136e332c58b8ad715222e2c85e84050776404433a86ad1226316448f894105ba06b421b42f78c6623aca338b3114fe26dc67588d3181e3b2c5eb887b202e0bdc074804d17ca3be40964a7f9d963b9c5b990170c663874874804d00ca3b9c5b990170c6643a40268e1d17e22ed47658bc7278211e42e680c5026204b40da8115002a0c8c53f4ef981ea445a773c8eb1d593b768758ed69db3101c8754ed791be3032768c10925dd1886310918f0dde380a765c62121d22d64744c8eb222137b6846875902124d7a633c5af252617742f09341091a)))) (q (q (q (ReplayFast.packedGroup 6 0x374a071c5b101e102060718080829b0534040415382a6020206cc0d90101037606e808081b7036c040415982b2020205dc0bb010102de05b808081e316cc04040b381660202050c0a10101005e00b80f082bb005c0ae4015802a057a273c01502b9045600a811489c72d443368b4c899325fc5cc445fa15e285a1f9cc1523fa09ec45743eb8b3a19ac23a8d6a82f300443f187dd0f92030c19483eb11a605e45bb88eb18f505e61f9801b11d6336c4f0817910060d745cc8b9712fe1a8c6ff43f391d6078466d853519aa05e440183f3165a2e645cb897f1b7d0fce7428c3e87d70b743ca8cce86eb0c9c6a9432986521f9c857956701863a62194c2dd0f2a21b438485b30b62174c040417b990a2daa0b8c17b02e21742191c01b16790b7e06290f885bb23ac0618ec0850345442548e1284f7435c60a41e180362dcc59e83731741076e5cc859d1729075e73785f11b4203f459740c391a6030a0e5c69313b906c63848203274e3ce49f382368247080c0f440e195622b8404040c391d61c24061831f26d61f949869183002242bc3f187dd0f92038470b8123039637a44fd81b103a31a8c2038b968363072c941817910064e545278a4d14a2356c6768e531bce36f40d841cb81be072c5668ba6839705e440188af149a29446768e53036236f45108b99236a2e520d8cb5d169a46d45a8417997fe2e745e1934b1cb648aa06fc0df181d048e07586930c4a0fac82040e1863e1c2413c82031dd64f9c55440c381c2030c85780eb0d2618942f387351125038606187e3002242bc3ee87c90e1223ac52481790f261e546f4957901c204444ab81230cda39d20bcc1b1112655e43198178836308241cc8df88323303460a8bdb17fe2fa46c78bb882f329246f492a101c219b49a5812397ca2d445c18b991006139a088d34b178503866148fa113da200c94f40c3a15e21bc06185ab0321030e437886d002242bc3f287e30fba1f248bf873b19ee21bc0bc8e1b11d621f45248de92af2038434f81110afa030c089c87d0036037a088c88d0ded038643e886f0dbe343c5278a4d076e356c6768ee5284e464c6f340c381862e1c72d92151739037e6c38be48187200c3284057982a47f46b940398de60b72008c7e3008204443f390af0fba1f2489480b50186004402b85af20a238940899381024606c40e5800f055e037c5ba8c1115b6304c54a8b1b171a2ff45ec8bb7167e473440184a9148628f46ad8ddb19960b0c91b87551aaa245445b81d10071037e3f3912900ae16bc05a90af0222030c08990511c4a012c4b080df010203842f2873b1b8e3cc206fc7e72252015c2d793810396003c0d890af016a030c8288e2512c2037c0ed81d681bf015c2d7870901be21da0ebc04b1b063d020e5d1291b8106c63f3811100ae044c2d78011016a030c0208709036202044428836836301044428ab0824716bc3e48c0d18162e2c4448a2d19da464c8e6889b17422dcc1db81bd140e048c41b808080af02d43f187dd215e015c605953d06da2d641b4836f1742111c59e4057802202d402080c312c21f8c3ee8111215e05843e487090362304456d8c13152a2c6c5c68bc917fa2f6402b880316ea48945d181d716b6078410e81cb115a29345288ced1ca6412c420859b1f8235bc33a9056843b418416f8ec483c32f642cd80411826200c56d84a91c7e072c830821d1c25075e2238f15009637920d8c011016a010406189610fc6044485781610fce1f9438481d7170e2f0c5ff8c0117a64e245448b0f159e28b45158ced199616e40d841d7a2521f240f081d718722afa0f0c041172230544448a2d19da464c8e68ba716f20db45af8209291642043a093032882540a0ebc80319de075c8a18b8e83af200c0b087c91136075c5368af316fe22240148a33145637ec7298ccb1082210c99c88ae83af1f2444c88032096075c2998f0b1081075e40181610f9207846c081d703cb3c2c83141e1900605843e48a7d1606075e62c8889146628ac7298ccb10824184456906d115d072e58d8a950082304c35686ab123e365c62341b1a0c200a48258f771eba3aba008c7e7225242bc2da94050d660044330851f029f053c04040df802202d402080c31109004605a80c30fce44a40888041215e1f8c3ee87090b6a50143599381249e1ecc330801102ea05c447780df10de06c40e582032ab9072e0f482d325b611120d8c1fd2a7d037e2da86b30cc2006406f90910c364fdc30186f709d24d8a06fc6070e461832061c7dd008202d408887090186072c28e87b30f5e037c00881b10b6a220c41b8a8f2ab906c6008822f00320104512886f03d2080c0fe955c81bf072c3d7851d01be030c00c80b50fce44a40888041215e1f943f187dd0e1206c435c924f10da21d42da8a250456075c0f08c9919d21db427084e30ded07863be85970dee23bc31b933d2ab9072e06f80c3002a1f8c3ee8041016a1f9c8948111215e05843e48709280a072c0f087c704c245047d881e5050202242a886b50cc609ec09992d50eee4c8c24f9433287a523c9228889295630e45168a2b152e33b44b88ccb19d61b6444d80292032064c9069511237232ac13283cb14750a0600c801129de28920f0c0c3104e3f6400841cb84ea194a06fc0c30fce44a485787090b5e4e0406f8d5d0b86004206fc7e72252) (ReplayFast.packedGroup 6 0x178c30c85ad0936237c469887d11d649bc0448657036203bc97283671d2d06c62d684c50d86393a05dc5ad00fe41e422c868f0a8a1b0c05d86bb0cae393a05dc6190b5a126c4758d1d222a299a03fc61910fa2bcc80e807f0b5a463c7f380e90dde1b5c347934920f24b1a03fcaf3203a186443e88df11d6006c469807f0e363b8c70e8957009a043c05d8735149237a4aad81790e1206c455c81db0406082c39c853100da1454235849f0392200c94f8f9e839355e449e8a4f149a376c6768a6b0eaa07241dd935683b723ac579861910fa237c03f8ee31c3a255c08780bb11a629246f495792ab605e40ed870903620d043a186c3288230b422c93ab1d221aec41d41db876e0fdc1058f93053a51043e1880103932bc42718365099106c643a85b71896080c1a09383204d02ee70e887d0c323b8c469955b063e21f43848d531896080c13c81b11e5e117c41d407f95e6237c47588d3017607240ed8c0700fe30220edd01d0c32234c0ef8829104e1d746f9800e80ff0724579901d0f12237c05d88eb0036558c2bd87cb11a609f40ed84e3099219b44fd8be303be200403f41db8f9609f418f8899148639e44dd87ef1726076c23c8c251f491fbe469840718522004a2781df8e1e1fbc62582791d523ce20e4c0bb04fa2bcc18f901d0c32237c475801b11a61e942d0890b1d2e2c0420381c903be2fb48ec8cdf076e2fbc99283431896036c38a8e4e83bf101c13e901d10fa006c1aa84790f960444614922b235650bc34f86f903be026a485cc1517ee30040908beb0df60a2633691aa8177237c00d88d30e6a02ec08785a1062a0a2460a8bf7177630045f587cb12150a2639a88d30176237c80e87a5062a168408788eb00363a5c580840503920eec5b98cdf10062fb45678a89161e2f84535811108f21f2c37f86fd147a170c6948ccb12de0a220e4c8df0c322fd40e48be896e710141dd8cdf10062fb408892268177186480e88eb11a61e246f480bb10e237b205dcaf3203a1e24026861910fa237c39a88eb00362dcc5cd8b9316922e943e58b89174a290c52788991dd219a4264869f173e16d46908e731daa38b405d4b89972a11e473c89bb12d63e94392823f10c648bc07a8d21025a13246e84b738f12237c39a801b0bd20d945a98b4b14ca2bac5558b5d169a287c53688bb08f248549128a43031e20244058e7918661abc95e872495e7237c6678ac111d6234c76087892452278456088d3199e23ac76087891d8e48a2574c70f29752b160bf83b0958321f430c8ee31d852ae66b686069563201c98b4a7f876e0efc1d6873494db1f2c8c94a6b97c22f0c4938b9c94c333b471949278cda33e23dcc7b917ad08be3278a610116021c11786e9124e11647b74a619ed6193a237c66d08dd031e73c89bb0e4a173406390c894b709945b14a539b7a28ee7079150800719b40014a358a92469a3e0c6730f8128961b78b3a93e327c460288e7158927c64f8896694433a2c7dc4929910624a24f8c8ed158927b62ce84792235279e35d86bf001d277644189bf0c11270644189bf26be180c0858ed1084526fe4418871184e312a01dc4c5098e220c01d49938d5a296a4c6c365173d257e4af819d09cd257e50d819d02b925065e291b517c51b564368eda89c31b542ee84e1270d24a630784c70c05241e489809f03e61caa45ecd3b101a43ca45bc77f12c1223631385e68f471aa420588b08e6b1cd43d18789168e23ac7cc47a391d61e8c39a887b1ac121462b79254906f405c0324833a4ca179a3f8c73f0986082c10181ca8e5f38b404040ff91d62dec39a80ff16fe1894874942c8c43151431046df8c5a2bf2234c3b7086d03fe39a80ff0f0e11a207fc8eb0e6a1cbc07f861910f61b7c46f8b8f0cda2e0c2da86b306a6534426286570d863b5236fc7350e5e186443d88df02be2e3c361866d17122e0c3878ed481ff1cd439788e70cd203fc87487890c661b7446f804b1c962e3c99d866d170603b410c870f1ce61b0c64840ff96fa2dec39a8b4701fe38743f840ff968e2e042e093af16f6239c5c58a6d15e62acc5c2847911be234c5c78b910cee19d49008e3d0dbe31dc72987230e4a352c62c8913101630cc86486ad0db203fc4838a528dbf29145288b250dbd1fc61be8b2a8fb71aac68347b5897e16d435994d08e6b23ac5bd873524bd1e9e6d28c6915351cd64758b7b0e6a50b23d1d25f16f51dd638580808ec316bc49491bd0cfa481a3a5cd3124f11cee31688928e6b1cd45c18b8711a61cec46f8b8e8e77239c31988950e762dfc3368b8b172243644018ee31492386c9518af08e77239c5c78b7b11a643644f28e1b24411cd60e2872f96c223ac1ae8b7a838b0714087438d871a2ba2391c7cf03de3e92376c59d0c8619042ae814300ee1422371d04914691b7e3498c5b0db3102c757469390161024457400399a2000c87c46578eb2373a328d0af0985192e8e69085286111fe23f85ce8c6f00b451746018c2e180231ac1a5260d18862cb85690d76391a2fdc4d50b91177e07188768ba71bec743423d80b208f22e1c8a927c9075e2f481d68b7b1bec6d5432f80820cba2ddc6fb1bc116ce0208e088aaf038c4ee450d83421f6a0e5c0e3039513a600c8ea285970064747415b8596056a091c3210245057e2db87608093010402440f1904a)) (q (ReplayFast.packedGroup 6 0x35b215cc3bf061e0e449a182b91fad35b662d89ce9acb0b8c46d931c9ac319a482d88209abb2f1c3e58bc08db72f043368bde89c31b6c2704c3595b62a5461a4cd58c7a16a40e3934285c7234c1714c5b852a4c1438f42e385c6316c5fb8ced239a1f2c1ae8c0f11d22e9a171c2e30082316c6ae863311d63352171cc5b1aba234c6688beb0c4a18643198bcd0cda0b8a6aecd5d1126316c3ca88d31841357662d887913c1316e47588e71a7618941ae8ced077e0cac5d091cd113a1f2c3e48669173e2e6c8cc870904ca1e54771873f10da41cc0fe8c5a9aab01d40a24d4b86c2035a69dc8eb1a760d746768d4b2a56239c5d04d4b821e21ec3a38ced070a2e6c7bd8707239a1f245cf82690e7e34c454394409a770d7469d8d4391d62e6269dc35d1a7623ac5ca4d3b99da0efc87d4ab98e1e2ae2683c8d3164534163e58cc499fb0d8c58d88eb19ef0d7457b471f8e3e423a3f7cae1010117562ed85d50fdd337e10c945b1f0e19921f4c41b2756145c1f44cc59112331442440f38e7a03cc3fd4cab8efa25822b0c4af0ab61584320431b8dfe0c6c4c14c1b91fa245c49f88f908963f3a585c67d02ae53ea544c0190e2e15ca153c2a702fe01b2505c21902b219947538a6a8aa7282c86640df81be405c475892a8a572e5c60d8de68a5322b40e888ae85cf114c59b8dc317a104d65d283671681037e47582dd09a630840878e970b4214a406f852b115a293c5268a511bb633b44e68e530aa62a6456f8b1f16ba2fd45f48bff119a0b9c6de8409108e1f343e785550b0626bc4d8891f18b219bc09a83bc8aa747140148ccf16162f7c5f68a8527e63a043368e95108e154c320452b8b422bcc4018e8326962f845448b0f159e2fb43e5852b199d037e2d08c211d2e043c00d8be5181a19b450687351956010c06f80f7076e170a06fc10f0036037a655cc2117f62d6404e8bf08a530b7461088eb1d2e14a4191cb5906fa0c8a204d521101e102473d45eb8faa46a42f5452985ba168461088eb1d2e043c2698cdf19ee4d2c5aa8be115122c3c5678bed0d521a9c3e58ccf1486291451e89bb1ca626046de8e8d1016247c61989af0b0611ec29492d11d0632aa67bc2dd184223ac74b83552895337e16e916f1841337635b84531cb61a8c66bc35517d1333e1aa87cb2696226265bc8990a5736bc51e89810c861f2c44c8a3d1996290c4dd88ad116225f4404818d186626a4655852b08e61422655d1ab0b9e02947da42dd91d60b72651ccd723690b7616e892a83a307444fd40dfa506037a648c591091e1412647cf0d17790b7646f8793151a1c24647901705ba043c39f873d091e121498685731a624504045914c991f405c46f8a8d0e121e4c16e810f0e7e1cf452b848f090a15ca642c32710ed1b963c385ad0dc9133626686c298ff03a485685e3091a460a63ec48b06e931ee07487ee98d33d445fb4c5b81ba17820c1c46d0e3630245dd886b10f60bdc0c18c00987311b438d8bbb04ee1fcc4008829241e3002613c19f09cd309618f80e104f2317c2e84c2196be23ac6a149e191d627822b9c7bf0f8a15cc2904c1b8d462e6260bcf2f10752e2633686a309a128ee51d8846961b15640074a8d961a1704546902d10f6043c5f14b0d94be2f12546cc0901da301c475866d173e52cc57883c516e240b470d955a94c3022c9c34a35991e4062377cbab17b62ef473f8bd0857b02041a140ff8b5a184c74d8a350bc503b65c48043980650bc43d8043112618cc46f8c07285e010c07f8bc51bd61bbc5ab90e90c5e18647258bef01da2c3415e499d8db232dc07d46ef91d630845cf40ffa85e21ec377804391be305c3bd80ff00822fbc9f587f518361e246018c0717662d5c604880b101248645e2827d08f21cd40218b3b00fe2f5415e86750cee23ac5cf8ea5242a34a435681ef28bd010e13e8735176611e40208c0916ae2c4c5468ad3008625045ea85b50d663a4424f84db133a23ac530494188f23bb42cd86750cee25045218e79018e1c8c48949418b36311c825891f018e3d7435693b081ff23ac07f413981fa445a07fcc170ef61e2460d88d317de4fac6018c0716ae2f8c5cf8c0906e220244058b7102722264536889b128203fc1db831f215a30861be8b3a8273300c4698c091766290c5228a3d1cf2356c7298ccb13023a342c08c210e4a1cac0f781390ce61e8ca2f41398dfa218c5898a8d15a61e8ca2f88ff186626b47da85090272191a610c8d318122ecc23c84d5178a3c2405d8bd498371e1c60bd42f1713234c6044b738c4a48644494af3a3fa2ffa434c6190b6e21f474886090d7e21a2134c77b1ebd055643e870f1daa1b0c0aa851f098a09a42104ab9902a1efa535ca6b0ab219843328571001d29ae0ab8c7c94cf022c114935492af21d42ee47ef8a46082c67e85e30686122c3614523868a148c1a447a586f6035e06b800126251a9635086a512451dd654d8ddd1a551d7628486408eb312a45c946ef8c4a224a291c8730a461b0a32bc70d0ee9125e43986c309161d0a22fc71310ed0fde3368e7e853b239c3d240bb817623ac03f907283bf0d5473441db8eb213140e4c6c310ed06c62d6861910fa3a4430486bf24da21a424b85e2817718642d6807f10fa02ec74886090d7e1b5c936905a8177186443e88930c3216b403f80bb2636) (ReplayFast.packedGroup 6 0x7da26cc5e918b9112e56385a31bde4162220c31726a510a62258f4686af013c6758f9b0202332c2dc88b112fa0d5c83b421397a236a459b41e584f209c40a981490a2a01b20e2c4c90cda070e1b38b348307101c13d88b91735046e9298a92814f06cc916898e812f33c45ed40958e1e1db44608cc31525024e220825d04be08ac10940918802132462086da80e714a413e893c80e31da447d406f8e82116464c40538cea3d2a028c183102e2c02027c051009e014c037807100e6079458d80951eee208458f86a5160e029c087809115f6414436a81c281231a9458381e51636025408791bd08da329c06281c508522c0c037807100a201cc02780531eee02440498097095213644d2893701fa046a36ac1e511ce2c6a352c1c508522c0c0f28b1b11a62c8c07e8a31080e1a920e2cae703ca2c6c68381c503ca2c6c36a88e7162d07160f28b1b11d602540f28b1b160e071467b8aee8dab10a4581806f00e20144039804f00a6025436a8f768853079458d887d00de01c40288073009e014c04a8f7708522bac46988df11ce18645918b1f162e3b8c1aa945c838751741aa8b16812b079458d842915d633f457788e7162e21ec3c4889310422c7c04a807300e201bc029804f012e0144319862f1c9651743e581c30fda2122410c1e511be2c6a3d2c79704120d044398d8b0d851d260a6806c8e3f21b431392eb0c6b039c2eb424d8e5a1c7a0f2c36306de0da45778ae715ee23b40f288db164507962148aeb162e01cc038806f00a6013c02881e510062c4c58788e5049a1c3c58f82bf0c6a5172396d1d303f6038a38fc0e923a6081497546d59006025404b8a3a8d4b23ac57b463d8906177231ac095012e34122e2c7dd157110a62e2842883872bec31281c28b8b23ac1b28af68aaf18942f1453b8906178a27cc70f098a1ddc30186350c1110a61b68b1a856b0ad4174441397d23c245ed43778e1210a2197c6c301090c3e38790dc85c70044644827107650ae6311886d1a310ac603692651a2d0a360fb945084af0ccc44d4183830618bc68a8c2083ef23ac5d3835d1842060c4758ba70c5e2de468a886d10de07dc24d8257040a474c1b38b4284af4994036848d0da907de61081830f3e18bc5bc88e721d2300468a8e1b17ee303c46f8c150f961bec7708bdd10de2a745718b23179a0ac40fb8beb0a7619b465489832356226442e8319062e11ec2398a4511f2394c4d586a50b7a14246d741839842060c3ca88e718121c244f08b792016030c70e8e4a83ef308427c8b150c320ac20c1c377184228740c1810f179a239c46f890b181d060e61081f711ce303c14688df182a095c435887d10f6222c5ee8c0103962fdc0c187cb05c62de20e5c73d0e7e124c0fe8207039601b212bc625112623ac5d388df182a07dc4738c0f18421e543c48bf70176300437d87cb17ba0b8c5bc830f14860ae473c872d1686342c18580e904ad0c3e4738c0f0f963024610889b14da0edc5c89325063e2b8415e42b991d64b920c1c87b18022fdc37d88e7181e2eec43e8bdd095207dc735886d0c4a308446f8c150f960cbc0c183150bba2e445019264851b0ae45dd81f7051a1c6c05d8bdd1cd60c3c5bc8413180114ee4f48a3d0e4e275c44d4413851a1bec254871b0f921894610832f062a2e4446f8a0311221ffc2a585e701d20dde47592f6865f260c23e898713d211b44c487271b5207ac5a180e923a621d42f1430f851a30043e482e38df6237c4758c15174e30fc6378a42857318948748c20851b18945fb8c0918d205e20fbc1f717ee0a3405a8c08851b308433e828d031a3022146c1fd040e155a0fbd1bd0b5e19f43128c210e36280482193812a963ffca02864d17ba30e43e4913b065d05a62d78e730cbe1b0c28b8084828b147c19341278c2e1ed2056c2e3015a4c7208cc6270c36442a056c36305c602b44768c0a81af049c0958631009902b66b282e319fa25c44b18ced077e0c3c8e6889d1b961f2429d87cb015a17040a286390ce605a419c8021018a316447e891b1266255406b837b02320ddc56d8c13180a2fcc5ad87090e9235845db8bd90b4638f47f68a3082d305144b88ced077e372c44e91cd0a7633f433980231236255415c863d12960c3c4e7835f0e3d05160b48144831b1c2493c4145870a0cac67682e31aca20f48e687c90f960efc44e80ad0b8214ec6e58cfd12e2258c1878a9517ce30145f9943d0e1222dc39f81eb067205b447e891b126625546a540ad99da33f4171818d152a35945e48c47129e24e47d38c130f4a0efc44e91cd12e2258c187835f015a0ce42e280cd028a273c1468390831b1e940b4cced239a1f2c6e583bf113a25c4209835f015a05a49a182b9038e43d44a940ad804633b48e687cb077e227429d8dcb19fa25c418788fd1236316c49f894b12aa273c0fb82b9015a071c959414599da3e9c1df889d239a25c418785c5019a273c0a2818d1041104e67683bf1aca22748e6853b1b9633f44b88963061e0cac19c837b004205b447e891b127e24cc4aa80d70b8a03344e78821283a0a362098415051a322a410d431279a355414647a599da0efc171889d239a14ec6e58cfd12e2258c187863921f619cc4108a79157e23f448d8917126625541af8cd50f4a0ce266acced077e227433991cd0a7633f44b8830f19aa))) (q (q (ReplayFast.packedGroup 6 0x124585800f04ee239c65388df10f221bc43583050b664f8c8bd83e90f7e145c4b682a7182e02ca05ac8e710f621f4271886d270201248de8ca710f207dc437886b016a32c424981cb031a1fc452b82a70f7e20ec8bd873504ca23acab741df83be3ab2275c87d10f601243148c6700d621b42ee85e12682120c82780b3230609b40ff84ea89f7377472044eb90f221bc4358aa927ce3b7a271c67d00910dc65b68b9b06e22d4a26dc4eb16a911fe1e8869a889744ec2a08a8885b3215416c443fa4ca416a1f3c31517190e0e6098b8d17fa2fcc37d81cc86e71f1c2b88c568617395c04d40398f161c3c01c427f8d8609fa162c1b3021604aa14cc95f0c11083e06d8531025507760ee80db0e16083a13fc0db0685074e162829881e7013c68080f282d3006492e41279dbe0b1422240f3801a4a62019c36d006500de02780310cda16743e58cb6806b1b0c43a862b01e500ce0198631024e00dc47688e50069049e361887501e703a429d4035820e2d44318811708662d3401a88db16bd00d618f8b470656134c0798b5d0b3a19b401a40f38d3e1a8c5028b4e806b00d477440378d860c7c1858107110e508c47288ed16ba2d64079803700d219fc289827e81e703cc5a94037890a00da079cb4d00822d7c318871b06aa2d543da8af5111228b4093871c806f21cc655873d002203ca01ac04f16ba2d645328a4f149a26ec67689cd113a226401486430c820a5c0b38a1f0a5e245c0e6814112623bfc22a80d508fd00ce0838033006a00dc0e9837316ba32bc1a08ad1018a07fc4448a2d19a205a43458dcd16ad05a6083816886e7074c01b803306e635ea1bdd11706a2443a1b9c37b0e26041c5a98b4d022e33b41b981271c0e22645ac89f121ba204457a8add168d049e018804f022e2d4c1b9804116be33b444a8b4d14ca134c33b8675024e23b45a78af516b2287c444889b146628ac7298ccb19d616e44c991b911fe30cc4da8f3318b10dee0838b53022e2d544448a2d06e601045af835511da2d621b9c04f00622d345328b5109c6381c00141d3806a0d0c06d80c5020e00dc01a803306823ad421f81d318aa2d5a0e9cd7d02d32d445a690f920d500de083803500662d3444383410686080c10580c501ca036c99e8889145a334401b941503a605a44b0873716a239b487c85cb16ba19a469f4169890a1c2c0b4873c83a71214385877d0972364427d812509fd00de1c28b570e161f9428a8d30806b00cc01a92d3020e0f9c5ae83b7110e33bc01b4169a15e2d5a01bc48f113622743e4866909c61a3465581bf0b2218c4a7586f709f61acc3584035820e0f9c5ae83b716a622245168ced113623b450f4033820e18ac0748e59215a0d14969848d0bc6179c438854d0a8234c45ab403186e62b6c2258ab7006200cc1b6836f1556041c553403186e62b6c0e98acf0062112c55b80350fda2abc016876880671fb4557403195760dcc56d844b156e00d40188033006e17545618889146628ac4d08ceb09b617cc2fa846d0b32168c34f8ac70cfa1a943138aa706f62abc1c18aab02d22b4a1bdc37306f62b6a352d021006917561b98adb157600d42d6860f0baa241441045d58daa00d41b98adb0d4a2b7c2d687ed155e112c55b81d3159e19a4347926525a631442ea8e071595175610585d50e85208601a8031006e486c2ee47ed86e60d8c56d46d595ae112c4768ab68d4b112c4728ab688970dcc36a403586e62b6c01a836f154d00d6225837315b600d41b48ab6806b2afc51989a103a62b3c3f68aab145633ac62e84d915761a94565896900691a9601880371f75112e1b986a4806b1fb4555844b15c60dcc56d8035006648bc1b18ab3191a2aba3f6c37306da2b6a225c37315b6112c3b4c36d1555112e1b98adb08960d8c5574753897e1e2c4df8c3c89b31e2c25f861f1381112e26c8ac303a62b3c225878b265a2b4a225cabf0ea60104563859d006200dc55d844b1d3d1d4e0208ac70cda233c56f44d980822b1c55f837315b617a462e89c519a20dbc1b4836306da2a9c55b8aaf1556041c55d844b1b7619b44688ade8897074c567846d08f2391456543738896074c5678373157621ec31790171a2a2b321b9c4d9154e0dcc0e98acf11d62adc5988aab09a60dc40328aae89b30dcc0e98acf11d6189455b90e90ed10dce3a98ac3006200dc55f837309b22b2a1b9c1d3159e0dcc70e8aa686e7134c0e98acf022e012c3f6877b11ce23ac55b837d06e62aac1528aae8fdb2b2c3a98ac3157e00c401b84d988f2136c4cd8ceb09b11da61be8aaa8ea723ac30c8ab70ea60d94555475383a643a456741d383a62b6c3a987ed11b61da23f6c75311da2b5a3a9c1d3156e1b561b48ada8d4b222456d41d38daa234c57181d315960d5446f8ade83a7074c55588eb06ca2ada0e9c1d315861d1c3528aff155d1a961ae844b91d62ada0e9c1d3158e168c01a8033006e112c56d86a50bee2724640875511a62b8c40186d591ce2b5a225c44b03a71b5456d8033006e1d4c55d81d3152e2afa3a9c035006600dc4448a3314563204675875310c638da0e9c6d515b600d401b905103a62b2a3b4cae3006a00dc4018ecd0ea91b560208ae30e8e00d40188037021e16bc31291bd0cfa11b44738ad710061d544fe89a311be2b7c1aa8acb1f9a2a2a352c6a311a6) (ReplayFast.packedGroup 6 0x24473887903ee0b743c9887d009221ec435852b02f21cf424784850ae6349404682a320e514ae6038bd521d62dc20bdc111001221e40fb887b173a3e4447388df10f207dc43d887d17a601245f08bc302f62ce400d910f149a33b4437886b17fe333c8758bed16de4dac16e417b90fa012443d887903ee2f846998bd2822321f4024887903ee21ec088817b17a62f847c88d33167105ee088892b022221f4024800910f207dc11d817b0e6214ac2038593177e174e34e8a308b2721e40fb840700920d9c2c9429588f2329414a87248a57250c2958a7117322e4c5ca8b9b138a272435184a908f21bec2e98d1f19a226846398a630e4a1ca4111905f0cde0a5614a884c8e630444437886b26d649c4435886f26d605ec0888009009221e40fb840711be52dc3988367165243ac59a4593966a0664597417b847621f4024800910f207dc437886b172e2eac2c9817b17a1164e5e78b97177a29f44a184790df6164c46e8bdb0cda0d748c385c90bd6223c4de87d713760c5c52191c51099164e37d8b97080e2f3c5de8a7d12862f5c40188af149e29345288e791376376c4c290ff1ca64cfc178c1cf1a55044643e887910f6239c08882f111be1ada178c87d02222e5c47c886f10d605ee9b59276822323e4473801b10f207dc088880300920024437886b02f62e545df8ba9080e12a4755859326d6478a0bdc8f911ce21e40fb887d0092002443d886f10d605ec5c98bad080e0bc49b588df16ca43ac17e42f191be2c020bdc8f911ce006c43c8111009221f446884a911ce006c43c81f7100621f40248009128621ec0bd88fb112a0bc43518cb916390bc654082f117bd23ee4668e3e82f721e40fb804910de21ac9b5819902f5044647c887d0092002443c81f710f621bc4358bd317c22ec45e18b9d1f22443c52789bb02222fb49b588df16de43ac5ff4111978611e46dd88df022123e6004804910f207dc43e887b11ce136a47ac00314991d66153818c89b7006c26d880311ea101c3ac48f592862e5c5cc8b4917261a8c10f84a91b391d6679f83650eb123460fb840713f62e5c6c78b928eb32d445a581991699164e8cf81991e010bf65ff8bdb04f62fa45dc8199179500264738008856f0adc86141d797fe2fd45f48b770df6168cacb400990f207dc43d88eb03ae237c74b82fd11d621e446f887b03ee075c74b886d00123c0c2c9400991d621e446f887b03ee075c74b85930d1e1894437886d049a019463f80088b270d9c0774529a2f62aa217ec35d2451075e46f88eb009221e40fb887d10f621bc43581d70f2a4dac0e587c902f203b4946852883af23ac43e8f790b2621ec4758879009207dc43e88f92ade0bf40eb801b100614a45278ddb0eb2087c83f475986ba1d643aa41d78b2621ec43c804903ee21f447a88d103ad23e6475859311ef019449548d1843e234247acb4f16a22d545ac8d8f169523ce5aa835516a5234673386a3254a2f9459a8da9100639720ebc59310f207dc43e887b03ae200c74441d7843e22b45278d5b1bb61d4443181d71b89233635b86a319ba2f92220cbff012e2bcc2218dd5119900c6018844086af00c41ab404f809e30d2460c031009e306a063c031018d22e6027935a800700c40278002916f013c483488b8062013c539485d809e00c44a048558062013c55846e3809e00c4371423d809e08f20e7c031009e073a04fc04f013d129e018804f094d11be018804f08dd004e0278031002514be027852e82c700c40278162909b013ca70440d8062013c206483b809e311a410c04f11ed20460278fac8fe300c40278c9e85e3013c17847ed809e276a1e7c04f079d1abe02780310d5d1ed6018804f2b211da6027803128551cde027803118991c76018804f1ead1b5601890c88d63013c01889c68d4b013c94c45a9806216a2346c03122bd1a2e018906c8beb013c85345d5809e420a2d9c04f12f515c60188f7c8a7700c47da44ff809e3f7a003c031000d13ae01888f489c700c447c43e9806223ca184c031009e30ca171c031009e248a153c04f0062247a14fc031009e23fa100c031009e246203cc031009e01e20ffc04f11f9016e027805a83d3013c48b41df809e31620c6c04f122502d60278c82809321f443d804910f221bc436886b09c6329c8de8625016a4d048278157031a1f2410a82ab05520a7c1d681df233223ac059934f03d1077e8de846d03ee2804169884d02b2516ca07869f08360c24803418d90fa21ec02491bd09c602d49a08625194e486447581df11ce06320efc17310da46642eb82010165063605a80ed10fa21ec02491bd08da138c46f887903ee1adc50093eb1d2e301c5f781df17f248a41aa920f09d62ed205ac87b11be21e40fb88e7016a06340ff922911d63b1a0ffc87d10f6012431291bd10de21b424d81ff0a9625dc8bf41ff90fa21ec024862510da126c47384e32702329c46f887910de21ac18285b311d6020428b81fb264a461460b84e4831b239c43d887d09c621b49c080490c4a46f4653887910de21ac0c6849b054e0c142d980810a2e01b40ff8c171f390a9e2a5806d05560aa421d418d816a239c43d887d09c621b49c08049237a329c46f887903ee21bc435922904ca1cd4585800f04ee4d640c6854b00da0aac171954f242e0b5c549418d90f621f4271886d2702)) (q (ReplayFast.packedGroup 6 0x4d60c8862f0012345204bc8eb11a6305404b8135174a234c6af8c14847b054c1d74135974a30344698c15149e29446ad8e53082608f44048555026a3db45ae4135832200248508134847b0bf45fa806517962f6c4698125149e26ec1f994a1182a025c1a68d5b0826127c5288e531cf22e94606819109a62a6417881df0f9e0b9411e8bff0f0e13bc2588eb7135e1cec2c188448e7700244008d6701d913be73c806517960bf42778bf485e30bf45fa806517962f6c4698125149e26ec1f994a1182a025c1a68d5b082629447298e79181a0644269899505e21f3c11e84b109df11cc37e8724847b303460a8a9923fa08f43ba43f388f619ac6dd434d949a273452789bb0cde172c0b2864285e32f6c4698125182a293c6ad911700ca528417e8bf51532063408086d5069a261214ecfd30da906464918633032247548748b5c83230a7447388eb03210a7611d82fd00120a74449419180ca2f2c469810f024a167417e8bf517fe1bec60a8a99181a2bcc1f98a4f149a294473c89bb1bb6261487f8e5305e213ba032c8e711d606440328b41126e2d720c8c62521d223ac4698c1505fa0644a4844438b06016c4da444189a601420c8c8d308820bf422180bb0321110660388d3182a0bf42208b01088646f42418ca70b5e002439793a08887002440b444185fa2fd45ff88d315e6134c05d91bd088611b46ac91bd0c4a00243e4885e80cb0bf45fa806516622ffc37d88d30e761e6c579800921422ee460a807f17b6110468d8e4080cb23ac499873b05fa234c60a87f700ca1e64a484933906e4e8217ec8eb05fa387409a42fd980e234c4758c15128224cc4a5810f05f9252e0bc800916e624cc47388d303222506473861900123b8c499807f16822d74475893786fa2e92499c009205a248e4758134923f14843e142cd859a324a190c321234921e66fa889c89eb254418442a584121e240048893054a33a443c84f50185246e8c988bb148618fc4c243d780d231c428b83d725963ffa13dd23f107e368a0a2c5af0d0e37340a890a3028a09ea48cc5811041204e073881292273c8c00744c190e2178225ec4bd0b1a140a0cec197033a04ba150c25b0542097210ec80b04390496475812482e70c7c1a183411d6a31e410d8c4f02e6139c0ae80da824b2e640928912838b2024184412591be23ac5f4812509822efc48c81c489bb007c26e4125824a2f7c469862503ee239c46f891b17c91cee004873a8983239c2608bbf024a2f7c5f288d30c4a237c0fb891b97d20d548748be09233239c5f288d303ee18cc0928bdf21d2237c66b8be08983130446f8be8898300242608bad0c5e3452260c4c111ce2f92274d263115d1306260812517be18647768bce898304945ef88e721d22f9491a8be08387118426041258386350a061c0090f2a13a41048ee3123e012c0928e1d068a4cc41a486c320161d04155848901861fea0e1c1c31225245e0ef868a838710cc48b81c309d20d745b582091236012c48c891f84121e541528dc6923700241cc49199c022f8a0e1c00913ca070a48bc009150d244e1b28b5089831304ab9490b88420c9a483c31f21612416a1c8b5a825306d491681288d9f1c1c367873e91ff1124249808484673ec43e1875f046523f6004831f04f2177a47dc62d11b9223e44785088e9700443a546518e12194222fc32108bd076e44181da91f302042f048d18e1e234246ec0e918f64ba407148d1904e1f1a374c08b010e1ba225ac71109691cb643a872c911f26a4184487d81d20824291487b90da038c3b9c22b0ee521e610490e91c8a1764291465781d6195c75e806c900f21c484480e28f270a9c834473181ce0612394c1a51b251a761cb828b07211a363618ca08b87056466f459381da30122afc70b0e1a036a297c1fb1a9913268c18558895b05bc27f44a393e222621e2c5af09160dd49a042e1900e0b82173c3e713050b764a682e2854714c4303427b8b5e29aa0ebc2031a9905ee27182e282272da42d18b6a822355ec39a404993a2290c52786430c823ba4297400991d6002443c81f710de21ac088817b00922e5446f835d16ce239c06f936b1bed012608988df10f207dc0248b9902f60444004886f10d62fa41ae8b6b11ce2f9406f835526d62f7a089c1110012012443c81f710fa21ec437886b02260ff420381d114922e5c46f827b0992075c5b18dbf165a239c7d08e970b8637fc3c982dd151a0edc53f87c9008e45ec69292f48227237c43c81f710fa044c5cb86a314e205ec08880490012250c43d886b174a13240eb8b63061a239c0f08fa11d2e170c6ff921d0f260b741e683cb0f921f4438187010e7a1cfc0c683e9090a07f405041d78222002443c81f710f621bc43588e71d2e4dac06f411390f207dc0bd81110c5e0024024887d10f621bc43588df03ae239c06f936b05461adc4668113153619b41aa8a4f0aa648ac2e18d5b0f924fac1db82e7264a45ec023855e85472fd437d8a9903ee025c5ed8943181a0fcc57980df287e2be4718919f149e293452881350f3e011c24f84ab095a0c6473c89cd1ca6140434681cf0c8211b44d584a283af237c43c817b009221f443d82a3078a2f6c0eb88e7149e0fca1e2c2a311be05ec024887903ee21ec33683c51006239c08943c583ee2bc41e2852b91ce48a2151c8df0222) (ReplayFast.packedGroup 6 0x642010c073018e00843878bef0122186406f8073004203dc09285c104fa1cd438780c71402234c0fb88e7008627c437c88eb00bd024606f8073004203dc09285c104fa1cd438780c71402234c0fb88e7008627c437c88eb02c6044402fc0911cf21c9423c8bb500be2e4a048ca43149e464c5c98a7117422e5c5968b4920c2166c04841118e221c3c4388009022234843598a7481ef234c0fb88e700e600843878043018e27c48da8a3d1996454407b8b3711d63614874813681ef167433688d303ee031c03980210e1e27c48da8a43137617244738043147a332c8a884791aea23ac09a402182aa234c47380c7112a170408781250cda16740fb80df1602213c03986f9148628f44dd89851302008451b80f71c46172418a8319062e033c5f888eb17da23045cd82e51d29055646981f711ce031c06f88950b82043c092859d002219b403986f907722934439800921f6128c1db87170e2a0d0c0628c4f26c228dc4db8983062a1cd468683fd221e1adc30c81e0818f01cc38388eb045d01ce4758072818719b42e08943018646d43e58bb517ae11e46ec91508187290c51e89bb19964cfc8a888c280e7239c00880df0b82234c0fb8009018601cc30c807f018e0494087827d1a421acc2da90e90e6a53440aa84c500861b0c0b18173149e310a0b9c9f10022037c2e08e790b3e07ac6dc416393e22e6c02f8bf0818f037c473807300fe1864061889511a607dc2ce80c71486291451e89bb1ca6332c09a8baf17362fc459b8a371c46033c09b90e917da476459387a30d26470ca2e413797360df45a941358cda167447380df026a2e4c73f8ba0826b037c47388d303ee167433680f721d204d4597837d169504d63368e9c81ef225463a8b00818f19b400880df11ce01cc03f80c3001243ec25190cd076e026c07b93251895023e651910e80e7030c2e0823700e6045c319803f021e43a42e088d304fa1cd45248f7900220cac06f81f72ac6166c3e5808f172629c45a484791dda38f410e86770cea031c1e0818d054e3ac43568134818f343c69486ad03de1d62047c7cb062a166c1dd8a6d242a489445d8a43147a291c35586ad1016058c73c896f06362424153838f06ca10dc9bf8945050e07d47d2403f8c66234c4738895007e1adc5cb90e91e7d00fe092866d001218cc008889311a6239c06f889503ee1a8c2a9803f149a060c887403f863e19b42e08ced139a43ec1de83b7026605cc1a085591a1a094c01f4073846e234c06180df112a17040fb8073024a250c33686ef0d46060c4588a31149e03f44dd8b370b0a4cfa039c8d30186239c2e081f704fa1cd403989f1008648945cf40738b8209f439a80df046e234c06181f7026e2e6c5968b9314e22e5c3e5808f08f2166c71e869f05aa01cc5278a4d018e33b441d42d581862e6c06f8b930f962e5c53885c104fa1cd408788e7112a234c0fb88011016025442e8b48826f170413e8735062a234c524810f046e030c47380df112a07dc16a88011f562934458869f125602560048789026e0f5c04a42d591a607dc91287cb229d08de473801b236d030e06f822f0022170444a88e701863874495422f912a004406f85c111ce030c46981f7021e08bc03f84da845f225406f88e700221704061892a83c321c49a2417d802e14c2088c6bb06a500464758010812338f442e401191ce044400880df112a170446981f703c241cc319807f02fa09f4092809105aa28f466590e9119a4e520bec0df00220444839807f0c6622542e088d303ee1cd41788d3b149a43a477d810f11990446839801116da234c2e088e703c21f2c0fb8c3b16c6037c5b28a69022e01fc5b48cdb0b363bb471e827d0cee19d439a92a319b2489490a88bb148e202c356816312121fc421b40118012004430c8ee3002218647a880df0022135c46981f711ce01fc0888e610012239c469870902f232140e188688023239c0088125045e05f450c422f91a607dc00488eb073208da0bec01101be1704117817d01be0134092866d11a607dc1af84f710061e9c6c78d9b05fa406c07a921286bf2d946c78b6e85fb2ccc5978d8f167108be383877b001208ba008c8e70b8209f4475873501be004446981f701da2a8c2e08d3b16e1037e004862f14ba037a11bcfdd046e2ccc76c8b2c846f19b41ae8dbf172d037e47388950b82234c31780df001208dc53b9228846f234c317823700123454178c73504ca07da11bc8eb0c5e002468a88d3112a1704473862f01be2b2446981f7112a170411b88e70c5e037c13e812500360b56336859d0802290c4dd80211f520dc4169c6a3006d037e0048d1501bd08de47388950b820bc4469835f046e48a4a1b82fc846f1e7c47582f10c5e002425f84d913ba1d4c0af89bf21221b8435d86bf064e21dc78c800f236226cc2ac4235846a08dc16982d51e710d7e1af87871dc10d7e44a85c105e2234c91481f71dce0d7c47942fd86c203ba178c62f11a6002468a88e701bd008601280210b9d0a964c083bc853b239c1524011821e1c1c0084165814a05940a1419181da37f4251408f811e3ba209ac59b0f96293c5268e791376356c67687250b9a0a7441d401184fa00443a5944104d1025e46f806591ce064404b861d0012345403288d303222d7406f939e812f019404b827d11a6064409a80df2865))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25b209bc171026e067e2a685410f8504de07f817122aa3ce4071813711c24abc1d68d490c4a0c9c4e18aad0bc505c607f8f3901c600242f085e50c5231f43f9413781fe3ce4071800900da04dc642927b04222ab42ab413781fe01b477b88730e1e1c2496288d307b503fe0048137074e0ea40cf8ae102e2038c0ac80b30bbe05346a980ff06fa0dcc15488cb18921a6451f891e855303fc16782a886e713042f286290fe50aa607f8137075200241d38ae102e2038c0ac80b3029a067c1be85df0e1e354c1ce842506e61f0c944806d05520d1c1ed43738a4245342a085e481ff002409b83a702e2177c38786f915c2056409280e31aa6286c059839d07fa2384182841f068603fc47481f7245215bc35b40ff8c26149407f4171801204dc1d38ae10752401438b85af184e01a42b983a511c20c140b8884b104e05e4a364171801240141d285af026e309c1d3830502ee05c438b8ae1075232541b985670c6d0e9609b83a9001240142d783a715c21c5c0cf837d18ae0b3e4698a3e826f002409b83a5200a1c5c13c85d1085a0b3c544913b0aa64f8c50b853d2612003c0cd8636859f0e942e88439074a174463182cf27b605c44d98137085a09e438b801911a628fc2908c570bfe0df442586371c5651b411b8596885b09e42d5844a874b0024475852b15c21c541d2851b085a0df43e3845b08c245c436b92c68a37237c004852b15c20e9438a88eb01c60ff4032851b0f8e1f14400837d0f92212c044819b034e109c0fb8625185219a42ee8483090e165c31b464d8d462da228dc065001214ac570871511d6038c167813707fa116c28d842503ee18944ab8ab50cd2044e28381250c7a2da408986a31c42443a31ec507007e0d744738dc917362e845cb87cb0b461a8c6d74425884e1094326452b91be234c475800901c632143878375059e0f6e29580648737184c69e42cf80120c7c57082cf07a20d0c2e880b70e5d0b3e09b88df00120ff4167887101c623f42e883b723060f6c612880126120df40cd842703ee22bc5268ced0736112c89d853d0c6f189437b439b9a6e0192167c009063e2b84802809b0e5e397c0d182cf06fa18dc1cd83428c6f31e43e1928923050df641590ee859f1eec63c91830a8214fc2f24137801201042d78b0b200a0df42178137059e31e48c1851724c10df62d783052776147434292930cce4abc138837d076621cc7784137801216bc802813700ca010433e86650a3e0dd4642870f0a5700fc295405fa7b6017a132c71704c9187647386e5017513c68a88a4d14a233b47298c3f09e1162601f8b668adf0c348cf455f8e6a2e322aac1f71825154e38b8e0a8a23218c3908d7e89ef220c3b644ef883e378a257c7510eaa1c0425744db87a20c7c1a144d784f2285a246ceeb0f0206840ba84e688a709c434a44378afe20144204413a652180a200c1eb06910fee3c98cc487e712a41ebc2a722261da20b9c0e30c7a05ca1e2c0e30c7a058a16ac29f141d049609282d517310ee63708860873301ac034862724ca1bdc29e85d72276038a1bec2d7034e15e400741e584ee09c40f2800f0a2249443a443538a8e358a182c41b11650a1e3ea81de824b049414340d7818a035a143c8e517d104960928be706a60c141438bbf05aa2e640928be706de2cd41afc0e9049a21d497583e3264d0c960718cf302c50a1e0928be706d22e6414388ed17c90a1e0928be706de2cd41828369173200cc5d68889145a347c1928bdf08f21f2c143872a864b20f40928be706d22e641b78b35037e0c14019836d16a20c942e088950412031c1af8be11c8a1dfc15f914700de111c857854b0eda232446d917486bf0c940928be706d22e644448b831456332c7bf88db17d50cde83082a710750c96182812517ce0d7c19b8bdf191a0c9219bc30506be04945f38369066e2e645d688ed11122f9451687cb050e347c7d2437183be367a1afc12517ce0d4e1b68b50866f04945f3836906de2e640838b3486531bec45e86e2864b0da45cc4305824a2f9c1b18b6a85fb095c39342f18412031c4f1416b82d60f3a172c7970e12214216ac12506d22f9a143c7cb1a3e33b466881eb11362a7c1db80c5066e0d245b54265864a314a129ccb3097e312c3064237a642297c2b7877d27c21244071820319d108be0fe877f2445072e1328b44832320544304183834a16220b9c0e30bba1784246883500d9058e07188f8826f1a1c09b832714150556383863710fa4b0a0a2c6c301c104de343814511460c1209ac70f0135044667689cd238103de15383c70319037e1048a2f250a1d043e4854b10ea1b0ca4584850916116c0628c4f2312199447288eb01ee037c4c540f796820dbc60840df933e2f9c1b78b34818f157c998409180f2257203fc0e50abe326a01fc35d007e392202fc2791dd626cc544403f86ba00fc46981f7112a239c74b805f173d01ce469905503ed017e3ca83290e12072a021c625001219f48de85af078a46647908158807f004429a402187f6330a008c0df0b82239c039802111d6006c03f80c700221c3c087803e8023234c0fb88e700860044010807310e6170402f8091021e2804061c7130e22036c64340918042037c473807f11a607dc061812480bf27c446981f711ce010c06f802100fe23ac2e08b9b244a1cd413e86db08a6) (ReplayFast.packedGroup 6 0xb245d140c18012231205dc0091209025e298860c812b0c9c11e40738f7e07943de40658d82378a02fc009180901460048ba71f4235cc5d1400991d60022020c041024901163618a05096e1ca46564043867a1fba01fd4d10e524d7a00dc8730185004618a8c9d071e0754271871d04c60b8a004c0970022225446981f700361cd4443803f172a10141dd804500a22d9c00488e7053a43a432c8bc71782186431787cb244a343c4008593191e1c3c04a4009812e004446981f7021e2f0c09280090c3218bc5de80431751002604b8011112a234c00488e71dc61682028c097002200fc29a4045807e025c008857a807f239c01f40438952017201fc03f0086189404b889511a6002487488171dc602ec35b4043807e189400d8009102e3b8c3b0801b0e6a025c44a88d303ee1894004803f1dc643a474b8817024a10148878a4d19da293c6ad88951602017404c939b14da2fb201fc03f00361cd446981f7008623dc52d4043807e234c0fb801b0e6a0d9447b81ca807f025c44a88d303ee297c53d8e9706460d94479401b91d6030402288e700ca017c38d801b008600fc00480ed01fe234c46f80730d6e13ec02840ff807e017c38d80ff11be4faa07fc03f01da300c032803f00be16ec5ab4065803600fc5fc405f812e004401f8bc5007e2fbc312803f00123b8ca274031806207a2021c05f007e2d5c4c688e90086225404b4043808600fc032801b11a607dc07f93ed17f103fe01f8c0280bf011400d804311be002446988e7088202ea021c045008623ec56040438c26010c2d6848b0bc62ad4385800901362bf2021c5ad00123c842d6804326c2184c2f18327001239dc76440438c2616b400d80091a3a18242ba84cb09224c6a00dc05f01fe006c3e480430e0e01143bd8009046e09a42458113064e4772089c7070d9e193c37482308087006c01f89f1012d006e0218707008a017c07f801b11ce29ec05d4043808a18947a8804501fe017c30e801b856e00fc02f80ff11a6025c47381f70086049407688eb003603042788bd4818300fc5cf4043808a239c00488df11a600fc2d7867d237a010c37a945b0b861fd435a871108b203042bb40ff808a23ac02f88371255017e73e8045808a004404b4045978a00fe475803f008a017c04b801104fa04945ca8f5111a607dc203809700221864089405f812e004401f805f008a05e43848097002200fc05e900b0b11011604b801111be234c01f804511ce1682022c097002200fc07f80bd172a478c04b8011007e02f446981f7172a101c13e8125001204d48748045022718cc2e98bbc81ff025c008803f00bf2d3447590fc807f03fc01f80e30f0216bc775817509ce065c216848d0c4a237c37b88eb00be460c2a3853d2275017e3c08eeb02ea017a01fc11301fe0024802814d007e0c9c1ba8c850166054c38787b710560eb408d88df24ca0f4c77b83da82370024802814d007e04dc642403f829a03fc0048ae10e2a0eac01f87c508b6046c8aa8ffa823705340048ae107561c5401f87c508b60c7c312819f0bc500fe0a6800915c20eac08d8113100203fc3e4817122aa312401f88eb00ca19a44698ca703ee37fc0e88c28807f03fc0a6800915c20eac0b89155063e00fa0b8c00915c20c7c0b886250bc200fe01f8afc82e305341d580ff0c4a05c20a6c009022603fc1678ae1063e05343d883b1055616ac63181b1090e122c42587fe836317942ee817f0dbd053600480ff02260b3c570814d0362155c243829900d906c600480ff02260b3c0a68ae1063e067e57e800915c200fe00488df11a618b418f803f28220d744738b311dc648a201fc8eb012e0c7c5b1803f166239220a6c00901fe044c1678ae1063e05340738e9882e715e42b686f6829b1894232411b822603fc00485ad200a046c0b9814d059d05ce2d68613156a019c034848309161164ab381b0823705cc00485ad200a044c07f811b00da0e6c0cf82a9059f0c9c6f88c848553046c036848724ca45c20cfc0b315c21c5428a8e64823705cc00485ad200a184c07f8271033e177474d811b053321cc193845b2985067e00480ff0b5a184c0b9819f212a21cc19394c308c2085636b8602833f002407f85ad0c2605cc0cf83d307be0f64802811307422b846a98ae902a620ac1ed419f84e20eb41d88873064e530c62a8461053105ce00485ad200a184c08980ff0f5a1ec43d78fb30bbe32141d88171138642bc0b9890b096e02ea0b9c483017505c603391550429058e2a686bc8227044c0b1832710e603fc79c827101c605c43de8c2d0a2a01b43128ab482e3058c193817108b203fc79c80e3033e3b6a0b8c1130f66058c19388731ec210842418097112a239c17b4163801203fc79c811304e2038c57085df1aa605c41d7819f0c4a058c2ee8173234e237c47589b2833f044c138926482e3044c1389265001203fc79c85df15c204de05986250981044e07f8f390012044c09b887320460c9a09bcae102b20ed2089c0ff1e72002409b811302372b8405983b48227044c09b80ff1e72038c439831f064e1f1c22d85dd0c5a2bf47fe8ac4822704dc09280ff001219a48aa85db033e01b40b882ab1892270c85783ad07620194439831f12be3ff446987c7023623ac4dc81f70c7a30ec08941719e7235243df918325564abc43987150166)) (q (ReplayFast.packedGroup 6 0x42bc0b082cb111209cc5168fbd19da1dfc44c91b50cd2162428e811d07390b2e02387970b1618c47888f3d1e0909ce4448a2d146628ac6768e531996226c014884323720a4441041198232093e8578008823b0b2c10c41198182065c1b08179037e1b3c0fb828d01121f241ba806900ce047416d88e50ff6074438485690362093c8c886270c6204641d381cb0da605343bf882704e608bc1a886b50d46445c08889c48da708dc6c788110aee162428e86da849f0b6c0238255049e0924369814d1006431442183bf1422157c665826515361ad2369c709104e0e8c3b8871f00dd15a6060837511ca07440cb836102f206fc186828d0aa2186c35d8569029a200c36983fd0822105c20c855f255e3bac35a8c4b0bae0e9c2ce91b50cda290c90489bb0e061c04635804e8da722bc6148a510cd2394c37b857d108915a63bf84c71381047606088e5018201a40cb836102f206fc14686d700ce058418686cf03ee08dc3e48375047610cc3fd81d1023a1e5c8b181cb029a200c4578a4f149a29444b58ddb19da394c6e588431082160441082250eaa0d6c24f84a901ea06c430d86bb0c1504760608069032e0d840bc81bf051a1b5c0b0823701160dd411d84330dbe06c4139811d029a072c40184a9115e293c5268a511bb633b472987551b96210c4208225123109ce0d8870900ce065c1b081790ad21624139808f0e3e067a2b4c82703621c240cb836102f20dd42b486270c620e9c04786d28ad3209c0d8870900ce03040cb836102f206fc04483752322011c2b48a4d221e1b4e2bb851d0da61af22b4c8270182065c1b08179037e0dd467680ad1132157c33486f70ace15a464a81090d6a1c7c04783a68dbf186c35d86df104e109236fc1bf029a200c4578eb318511b6e1cd81510abd1b5e1fe8411088a4abc2af46d390da0e72367c7dd00111b2603686c182a2177a35ec0210ee6296410c8681073910963bf861b084a220c991822b18960a8a35cc6270bad1ad634082190d67147434dc58907391a6695786270d32124c07181fd0e85175e2eb80e7087d1a661e983d50bad1a2630d815e8d0f220c4f384c1065919be28b839c8bb7239406045038f9642e20cec10b036613b40ce85b1035105f66d6817c89fb14743de41818fc60022053c631037e011c26c822b0972029c8c840178c62011c2c3850309fa06042ed8797002e3512332c56d0aca2c62152c1c10cca065a09dc66f02760a942e446618ae61982031c66900c615ca342c1590bbd17e635f85f90ded05b60b687ec8d07006438884c5189611aa340c56f0aee01b233fc1570b5e0ebc43a85de8cfb15cc69f466788de05e2332c36102f1198e09985de8cc308641ce465f844648ba32ec70d1d41196e385848b0e791966383877f1e0d19562d68f708ca719a42e441898ad60622152c2a5136d193e1ce94ed024918f638994ba8c7312ac2398a348c6f21fc22580648c671df438384bf23ae36d2317c7970e8918b646d80c0822319b42ce81108c57385444446299dd60252312c59d216e43ea30ec3690c330d9411e401b8e0e006a309c1bb0aee1bda175cb97172a166c86a42b5856a0baa0e1c4c5038518462ce8a36808b184402241558efe0552039c55300e513e644184f8890321bc2404109951e0422260c6bb09811236441848c8c13019c45a45ff8c721b4a00ac6390029139e31c84e682bb18e40ae45bf8c7216fa290c6390a41049633281248bbf198409245d3aa5a04920acc1590249053e0a781248a33146409245c38d0a04922ddc689024916de32a81248297052c092415182a204920abc157024916d632e81248a27144c09245b18d9204922d7c6b90249162635a81248af71acc09245778d0604922b9c681024915be33f81248adb19f4092451d8a3a0492287c50f0249147e28f81248a2f145c0924219843204922b5c5b5024915962d781248abb19b4376405780ae07420e1c7150385155e336855c808b00d4022434d8b3a0d32270c56b09c114f638489de8a6b325c0cf452ba80e067a292d523023503fe07f82368563188c158451b910634ba214c539085113e62db84f884371a6c10d446790e2119a011c0231099103e318840e89f701ac51144f78c56204a278c5ad10f512f63c184bc88ff0c7c23f44cb810e299a260c5ad125112ee4398e0c891b1c3c25d44658f2e159222dc5b119f5112e38786f288831c3c32941e584f2079221ccc2b03ed0dde3f3837682471c34091442d8e2632ca212c8830cb510866c08236857f1c1c15f43e7a56a06c21edc96700bd0eaea1a81ca8753531c08d43a79da6067a1d2d4150abd0e862429036873b197c092439b8cc604921c1c66702490df638784f680130024a24437580124f82173c00905cd0dce00483e6809f0024027411980120462191c00907050c0e004889e859f002418140b9801202e2164c00918310ade0048f14855300247a1429d8012425a14cc009263909f600493a484d300249c54263801223ba11ec00916b508de0048a94846300245d141f78012302a0e8c0091821072e0048bb6836300245ec419f80122f220cbc00916e905e60048b3e82e30024442415380121ea20a6c00917f904de00487a0823700245f9411380121eaa087c1fb2a7d03fe0128a79238e29f2010c0210ed903b63ce80470c624632061c0092586) (ReplayFast.packedGroup 6 0x1bdc2f3800f0d3e0bcc11688b109f20ff441780dc849f218c39291ab18ee19a4522881d2a56226c007855f076e0bcc1828444848b032430d80c1037e218c2cc8087025604740fb83a9074e02e42ce91ab0af619a437b839d0ace15a20b1c0c90c5a0a34043812b023a065c1d4837502c60302117c24f001d058e0fb81bf0c3623940e8827d045e067c2d684c1048a058a127d2b7088109163e4828500d60be415584450dae0c142af80ad077e54aca26864b149a343c52191b91a22063c18884f504cd08be0e581f703a209f473f88830cd219b42b5857b0c061bdc2638568844f040c080804e83db15fc4048e110fb50326060811d0c5a0a3421983750476021c1d48197025606c447281cb061a07dc11b87c903a21fd413e83550e1e07041178ccb12d233ac75887db23720a9c171830912b22534064833303da07cc44d8227056a290c75d8245130a16942d3804e848b218c29d810106b622ac2f840c983ee1f6c1538959061207440e582370f920324694872b07960f3468f82b503be284c2c0884881930a9c4ea81d103961f2423680b9059211dc23880c900aa19e412240c9854e08dc0c683cd1136290c73c89650e4e0ce437f8237054e013c064818c848b1f240e888991486259414283cb11220ce4062888c845f27a451e84351132226c199872b1f4a11dc25641c183a20c340fb8237034e19c433981c113d228f421a889b031a0ccc117872702021b52117c1df1b36202c4048309083228c20e0cccb19d60dea0d3c6a30b4607440fb88991bfe48246d78a3d1002202c40486fd0a0e332c5498eb10a4e223a0b1c1630ffd04ae06088db06ea047404380c111ca04ac13e41819a3e33b417e411d810e03041ba83630c5a04742ed92290257136402381bf0c623b3c8c884ed034a04ac2d58aa5112104ae3c586f70126164455287fe81b305442e881850432036428f8124823b176c1b18a6906ea18b45bc80872a7a0ea43e4823b018210cc5bb811d0256189c70383a70cee09ca095c0c106ea021c1b1862d16f22ddc0df811d025635e445688af18861a7c1fe8b610dee151c3ff92af154904ae3e486690b56224461483fd154904761d588892a7a0dd41b1862d16f2202c5bb8a69010e0ea43e4823b018210cc5168a331456347c6768e531996226444d816f022a21243e483630c5a2de4a9e8b77010e28b4676889b076e22643348d1f1012200406083a9037e48a43fa870f28da15f408c828520960a4c0368b611f4a150c2a583a70f8e3254313827701c6179c4ab86f701ba27ac48941198a6615f40b786691456332c0df8b7716f229a421981ff079e27642088ee90d6219e434f81a70ded04561488821056a36c423b895b0dfe28e439540e78522226a043c3750182021c0e083630c5a2de408a812b0fba42bc3f38fbd0efe046407384f709e24baa08cc375010e0d8c3168b79022a04ac3ee8fbd0efe54f440487e316ee070485787e514d204643e483a7030218c44448a2d1456186c6768ccb16d222648da8eb10cd2047419b8b610dba1b020d3cb7714d22de44449145145a28ac30d8ced19962da4356833683030d8c5bb83750c5a03040e081b92a7a29a45bc81830b2e060444483fd060a45145b0869f0d62184a0c1c0471e22263c117936109720e820c0c36316ee0dd406081c10372165c4448a2d19da226c8da83b70c2611142d782f3001d04aea238086822b00240c083a7010e070408c837501821f743f290af0fce06e427b80e70b2e189c9328115030604aa0c0c08706c629a41ba862d16f21f2411d80c1086600243ee90af0fc654f40b0827316ed05fe30f80470da61b6c098800f02fa05fc3a640878d9e021a0bac56b0bbd021e0c081d10c5a07dc146819706c205e408c87c906ea03040df8087001e0bcc0d38a4d048a11141fe8175215e017a122c0c10f92065c0c0862d03a20d840bc81bf0232021c007837505e6069c52681f7051a0aac122855f07f210440ba424581820f5412741a799da02b444d855f076e106c2224175916222bc34f8801100605343bf8425151e22fc11681b110da011c3b886a320ea15dc1ce4087832e0d840bc80c1037e06040e8862d03ee0a3418681190f920dd411d8187034e021c1db889b148628f44b58ccb00121f9485792af02ea157c208864b116241847bf8d110d3e0b8c0d4894d01ea44cc1ad4087849e03040cb836102f206fc1ba81190c5a0a340fb818103a2069c22280870f924eb41d78a4d048a186c4f386db25e20b12122c1b1048a310c8a8855f0aee19fa1d7c19706c205e406081bf19da02b444c855f0cd2052433f8731236a0e9a122c161030e08dc401880b101205341848245149a33b40568dcb1132157c0ef86690ce219fa122c77f100206c438486df082222ac2af81491fde0ebc04a886f15b24c8c25c9387048a1d0236fc8b1221e1a7c2bb814b0bbe06140d48219023e08ba0d3c187061a1f241fe8305034e157c05683bf239a51343258a4d1a1e290c4578d1120c23dfc4b2805f10020804184814d215e24fc4a8842502c23f5c0d883390d463e5236dc10b0da7187c4c7458b90622a3a2b4c5470b2d04663168089018204640e081bf0ad2093c08ac62700ce039c21f92eb02560454071456981820dd408c836311ca2ddc0e081bf051a1b3ca9e8a690f9208ec21983a70012))) (q (q (ReplayFast.packedGroup 6 0x127c2fd860b136e26ec07a8ccb12d2290c1ad91b91b961f042ea40018e3605343bf800083fb005c0cb81d124e6157c0e2c2a50182021c1ba8105848a002203ac017032e074414682a5018207dc043807506e900060a681d124e6157c1868237048a44ac03b8105115a0b3c6ff8a4f149a0f2c1e687d1139a07fc02d893f000101de0fe822b04c900064d6814d020a02a40d885a30c82190c4c284550a121c1403b8001028502a630d89e70151041634f86a30362186c054cc4b0d12220c1514075a4e6157c0df8237022e08ec2198e1900be1f2c08d8245049201d40548a4d14a233b47299053113902a68dc88ad0d521a9c0e240759c32017c3e5811b0e1249cc2af87d30fa20c3411b843307fa0c144578af10aa2293c5268a51079a25ac6ed89cd1ca6077c0ff81e900b6211c49a893f135a2084159807506b61b1413c81050f7a209c0a68221120616a427185090152191a082c50724a202840a181050c8e17b4322424985f20f4c138843c848b1c240df81f9060a09141e98aa4848b06fc34082070a2e4abc06c806c840f4eac89d800f043216bc1ce41f98a3a182489d86b4838b38643e987d100f20c244ae81df05d20f3443c884682fb44ac38785530f7a147428f8517060a003c95780948233202c0e2402f8e1e209c27e401786c604645b0802f02fa0edc1ba862d054a03040df88ed03f20e9c3138207088a0bcc00b83e725721a1a00bc0c106ea0a940be83b711da07e41d381bf06c618b4017811916c2005c1038aa524ca11141798b79111228ac6658ceb06f619fc00785e90c4e02240b9919104aa09242788771093e41d42ba8f090739081e5bc83fd060a13045b491450d3e1a8c2b2856d248e0e720fcc2a5018206fc00b836302322d841ba862d0bb62ddc017817d076e021c11d84332a7a22245168ced03f20f9c30d82070f962dc41d4912b01921dfc182800f02be18a2103d1b5113215ac2bd866929a20e7437b84c721cd07e65bc8889145a33b40148cd116c20edc534800d01e60f3c13991b5050a20045b886810e1e0364053c32d0f79005e1b1811916c20dd42ed8b77005e05f41db82a50182011c3c584d911da54f40df86311d9e060c788836123224d341d481a507621f2c520825b0456029c91680170a02117437584830bbe18ac1d34119848a54f40fc83a702fa0d8c2ed8b7707860f041ba862d16f229a4152823b018210cc1038675112e22241398a33101620247298821023221221b0c04709b20d563188cbe830706fc3188182840f0914a9e81f9074e05f41b185db16ee0f0c1e083750c5a2de4208802f14d20a944449145145a28ac703869f19da332c1d48029115e46e40ef8801055610941f341f9862a0dd41b1862d16f21044017817d076e021c15280c11af222bc774880116e21a7c38781f916d235dc88789730aca15b42ef85370f7d07e631385ad09b2220c260842529a2181c16284c5021614c417981f9256e49943e190430ca900be1b1862d16f22dbc122953d1f7a00bc1d48889146628ac6408ccb06aa34aa017c37506c618b45bc82451f7a2dbc15280c1040e00bc036836109ee0eac4448a33145632046658ceb115e38e41f392b90d710d861b185db16ee0304103802f00da05843168b79048a54f47de8b6f02fa29a421983a7111228b45198a2b19da394c66580291efe1a948d983ce805f002438483630c5a2de4122953d1f7a2dbc0be83b714d222245198a2b1902332c77a8f7f1e2622b44578b6107fa0d3c20c8eeb0ea21d5401782e30e02127c27180a1091214542358c4b0c9a0862103c37506c618b45bc82451f7a05f41db808701820be410382ad001209c48a18b6086ab0d3c457432d8a2e01b20bec0c111da05f41d48363018254f4472850316ed0bf60c783091116050431f853b13090b164f3832c82fb0b141ba83630c5a2de40be87910efe3ef20bec17d058a0d8c1ba862d16f2021c152865b0cba038c06e82451f7a196497542c582fa0a9431380c1037e22245158ccb1466394c1ba83630c5a2de40438c4316c223945bb88ad115e0b1434f83fd0dee23b42be953d16e2211c84582db075211141cc92ae858b18b45bc926505f219a49328d9915e22d841fe83d3088905f61b1817d0bb62dda0bec3630c5a2de4122953d074e29a458886750cee05f45b4859b111228b45158d0919da332c44d91b91d621f4c3ac417d874e2c443368669054a03040df861b0af61bdc2be888902fa0e9c58886770cea0dd41b1862d16f20914a9e8a69047603042198a2d146628ac6768e531996226c8dc87cb0fa60ea4410877f1f7a211a0bec3a7162219dc33686750cd20a940608363037e0dd43168b79112a0914a9e8a69111228b45158ced1996226c5b891b90fa6077c15583e70c3615ac2bd817d0dee0e7428b907a8557332c2dc8eb1061105f60df86311e223b3c31684d902fa05fc165922884af198c64e424f8e4a1cac37f82930045021e1528087048b23b406041639106270401d8606823b347c08e412b949e293473c811d99da095c39540c98d76131c24694d10456312a043c0c111ca058c43180c90c5a0a34043812b023a07dc0cb83a90f920dd406081d10fea09f40c08a4d037e186c12284c10ad2093c23682ab0b5622442a6856d154a0be436b83051162157c31f944c8557130430d81bf103a) (ReplayFast.packedGroup 6 0x33020d2c8d52939068e24184b4834314741ce418380323cac64a80690a41060636192bb010105fe43987170e2a0af20becd310c9e0d220bac8752576038a0a3c5170f8904ae104849711fd0476092839d034239c206cc66d161102de0398c44815b0f44017912b060a003c0ab8d0c812705440438f2b02b1021e28f87150f79005e20b880f044a13a2004c7131201000606088ed002e000431685548003002400b85db03a20a941ba8001008e021c06080ad0d3e036433480930f2e1c2469a83a70cda09140df86311d9e04ac9b181750361024e06c8669015a1a7c00b85db03a207dc45482a506ea0004023808701820ea413e87cb0f16136438781b10d4606fc3188ecf06c21bdc7889191269a024c2c885df154a19fc4368467016e01b42af822b075e10443b78a4d1c990366056869f002e176c0e881f7115200040cb8237054a0dd411d80c101b20ea413e87cb09b222640d88a3d0d461aac35681bf0c623b3c6658f1101ea4d348dc80c506120b8c4a6811d033e15b42b285de823b24ec44c8a4312d625944dd8a3d061a166c90485cf0a7636243908925245e0ce40b3814681b302b42ed8001002e021c152837501821e5c3848d35074e060c38d81d103ee134c0cb8237029a200c939855f01b21c243cb8d3508ca011c0df8631192209140368a9b059605fc0d840d9861a293c5268ddb19da372c7d38029113a06340f483351d6e3bfc0be845110c615c41118756815b005c2ed81d103ee22a40008197061a08dc04382a506ea030406c84d90c3e09f40a682e510060e9c4568a4f149a26ec67680ad1b963e9c014818d1272269c08e417d9376261479b85ce823b157c4e682450b3a19b4481855d0b95036600b85db03a207dc45482a506ea000402380c1036206fc3188ecf2322068c0d2811d0cd21bdc2c8812b075209f43e5878b01262a9403684f7075e0e9c526866d1dd203642af412b80020a9431880170bb607440fb8197046e021c1ba80c103060b940a683a70b3619b440882450abd047600082a50c620dd402380c1037e464400b85db03a207dc4548197010e04743e5811b03060b94384814d1c560e9c4019273115a157c52681110489047600b81b10bb607440fb8001032e0c3404382a506ea030444c8dff147a20044018ccb029a3ba40c1870f0abe0ea40d3817c8003176c0004105805e145c92e8125073a0684117407584e2530c18285b727dd01563838e3a80433bd4010870109c5008677a87510e9e089425340018c5a005c0e881f7032e0c3411b8087054a0dd4060828d037e000440085931006202c404814d00aa0ea43e5802100ea04142f4861b019204742af8411015a0efca95944d149a343c17e8a42823b186c2a9912b18960b12082c07503a21c3c0fb87cb0f7a06c483a81c10eee05f428b824b0f7e157c36b82610c9501d60e881f70f961c3c44187bf0362098403a402183a21c3c0fb87cb0f7a01543df82610042220c0d88075838205f403a40218e1e112c010876f045602a206ec61b058901d62af84110c950156387877f0f7a01d4a2080550cb2499203ac70f0e79015631384f10bc2196431a4001800219a415280c1037e0a3400b81d1039607dc0cb808706ea015403a83cb1b961f4c51e8eb9199615f44568c430d3e157c37b8627074e19b408240758cd20a9406081bf051a005c0e88197061a08dc0438375047610cc03a8a4f149a29444b580ad1ca6157c095811d1082211c02f87d105b6208438482450492105c159866d06b6067c07a862708b61a6438f8c23088a321406e84d7060904ae00b81d1032e0a3403a8a4d015a157c33482a5018206fc04383750afa0714336819f0c4e116c37b832700be1c24124869922f61c7c4f589e7190a17fc07181730aa501d633482a5018206fc00b81d1046e021c1ba91b9115a22bc621869f07fa157c09580750afa024437b81df0c4e19dc1d340758d3e0ff40958237022e08ec219811d00e904ae33481bf0a4e19d433892af033e2a9438f845b0aca3c84342411d8ce6091402f4075904217540ef8847121e137202ac001054a03040df828d002e07440e581f7032e0c3411b808706ea08ec21983a904fa1f2c02a8eb910820cd419983cb079a28545098a111ca639e408e818119963e9488c847710c61bfc45688af095a07a431d8351123a138a02ac1d10f9619a40e582370afa15fc2c0805500ea0f341df81df0abe0244527812b1ab602e416484d500be189c45c912b0dee3c244f381b0812346e4456868b115d01d644d8ebb147a332c8dc88af056a1064048405583a21f2c1e58dcb03e628f46948ccb017222b43138f1680030a3400b81d1039607dc0cb830d046e0a941ba823b018210cc03a857f0b0200041d487cb113230a45218a45082e106473c89651ca601e4153884312ba0ba402a828507960a3c45b833908da02e406286271065000600b81f7051a07f42c0857f03a2065c1868237010e0a941ba80c1044222b41678a4f149a017c1e583cd1bb6273400081e900b63bd448189ad0b521d72110c01703ee0a340fe85810afe15f40cb81d124e6157c15280c1037e08dc04383750d3e1a8c35481b10c361bdc004824924ca0e9c0008255044227dc6408ced14a2372c3e091b9122e22ba12ac34f044a30a457883090fa60f340ef42218b3a1a7c2c0830d0eaa)) (q (ReplayFast.packedGroup 6 0x8c411b83db002a053440180fb032e05b42b9856b0af6177c0998f810abe032409d416d8df6200c2ce88af149e294473c89bb1bb626147298ca5157a0c4c19881f1039e173a09dc5730ad60a9419d857b0bbe068428f83df04e2055c0078159064e0eb416b950881f7004c08d8015029a1bec0fb8555100600440f9819f05920f6c07d88af149e39e48fc87c900aa16741b9898481f70c7c1ee80c90cfa34fc10d86950dce09c463c852910d61c5450d81e08193200c3e489ef23f100560098231002a092a051c88310ea104a00ac0a30022004c08d81f3033e0b240fb83db027603ec2af85550e1e07cc0cf823106e610ac0b688a72b0a0fbc1f681c51106030c30d80c9038220a44f3800f058a06d40858c4b002a06a20e0c8830e1e1efc13683531f621b0c3bb8877105a06d42fc416d8b3a19a434a85c9050626dc37f86fd199626044578d110d261e8c400804f14b205046a0413b87b600440f98c490fd24f441f781c511061c3c09d86c3098a1a0c3d78247041904ee441870f10ee312c0fd917e81f715cc2b582a50af6015411785df0a3e053c62440a387b60044000805d91061c3c18f83dd01360bcc625827913f10046009829d03e6004c0cf81cb0362166c08d82c903ee155411b88950022053440181991c8248444fb87cf0f9a33446dd816d0b9900460f98013033e072c0d8859b02360b240fb8555046208dc1ed80fb0abe38f40ec910f03fa1a8c02e8a4f0276128473c89bb0b9a0b940518011032e0c440e040118abe06c40cf81fd0b36443c52789bb0b9a028c0628dbb0cd2046c1728e7900ba128413d88a7076e443c52689710abe08dc1b9919f0206004213dc7c9114610047d241d980260f6c2aa82550ae607cc0e581f7033e0b2408d81b101f6157c387823103b20edc45190a507de0fb40178517028e029c9d582611002003c72185af149a0e6c4b88133072507662b981f3039607dc0cf82c9023606c407d82b31b9a1f240e2823b0b3638f4118837308fa07644f48fa503d60836a3180c283b31bf437f855f199625a436c869305c6089c4a68d89245d03ee2cd823701f6065c0ca910f0d460174527834d094239e44dd8d5b062217341728fd303830fa445b41958e1e15cc186830b0b5e16246ab80a7001e0f840a882770ab21f1c28f832681f7166c18f83dd01f6443c5278e79137636ec2e68669018a229c146834681f70f7418f8573061a37342d7858902a22c32066c6c30f1e36d202ac573054a145cac240218df63904254827a802755341ed83691726070402a8a4907b60da45c981c103f207cc5ca88891456332c00988ad0d4e01540ca859d0fc628cc6408a71082e0b8c07d8f91004207642368d6b1afe19a40668d3f16c5076638487e31fea1cf40a98209018103ee1ed8369172607044448a2b199607e40099151172e03ec060401383e62e540fc859d070a01541fe8ba1111228ac6758ccb145a2734405820d172e264c00940558e121f8c0f988891456332c45788b110023e8434f87bd0f7e51047fa829b03b21a541998ff7221e01545cb41c197360ad45248b9b056a07cc5ca8ba108f222245158ccb146632047298a2d19a2347c538841708320cd4456869f069e0704172859d0d4e51fc153818d013e210c1478fa483831a7c357830d03823e421a7d1511c820c345ce43358832105c5d081f3172a29c44008fa1101222ac38782a71aae0ba45cb888306760bcc172859d16c651fc45b42e98b360d5a15acba1111228ac6658a2d12e2334415a88af10160cd45bd88b11a2207cc5ca847914e20c5417482e50b3a1aa489f947f054e18ec34e818c85d30c544588b970ae6222c152818f06c6147c1c88b6301860edc1744335911228ac66588af056a2e5c4008fa10e1e220c17982c386c62d8a15ac1f3172a11e45d08889145633ac6658a2d12e2347c538859b0586443c60f947f115e22c44c98fa11016046434f82a712a20c3404f82b516f5009e0138d3e841b1c243f188011e721efc6ab8695066a3fda009c1f90e121f8c1fe88011006202408c8f390f7a01cc6ab89a92882340c34a8ff50e7a3fdc10692ab0efe149c1368bd30142004a19dc6950af615ac15285df0a2e0544036430b9052209c18583398b5e003a02acdb500aa0cec10643359a7e0e7c6da83631f790cce38487e3010e029c10c832d829e177a186c5730e1e0c2c6ab8206861720a4413800f02ae0e6c28b87af25590bce04d830b189628fc13c8c6c85d31b0c30242cf813e0b3a172c59d1f050b3e2c187f110910b2e23c913f09be51fc2c0867a814f312405342bd8a760462103c573040e145c28f92ab00da0a140a885d0812b09e404a4207992a19820fcc7090fc607e42b982b3040e145c95542b59f4a368c7eb8865201e14ea159c573114d0a962bd8573054715ac1ce428d8f9207ac7d2421b914e1a5434b821a81f70c7c1ee8db504060d02031c0fb02f1009e34a80630416009a142c2190d09068e28f81a284e7220ca688607098a18f4298426d8e2a14543de40938126055c40d42658f0a08ac3b8425b8bca410c09242558462092e1ae819683e707cc000424986ce05e2122c38b0c9108be441845e843709b4496821b09cd089628c869a84470c9403642218b5a18520fec405146107ce06181c50e5a1a420e2c61d104608c20e0c6fb100a) (ReplayFast.packedGroup 6 0x499411143cd8b86407a195c32b00010f2e1e98920877f1f442c08e1880ab15bc3f2805480eb15ec38483b900d618243f3851f0a3a0c1403a43b98ad615ec34083a10d910ed628f839c8763077c08c40e78fa6039c42143af8a3e3d8203ac3d300ea3bac14243ab900646e404843a980561acc00743a78d5a105445843a18ad619ba1cfc997095d02460ef882101210e6625b8c60872705e469981b08717328c456417b828205ea076c59501d90dee2dd806c86eb16ec2e1806c86c71c5429041a7831e1902008c011034d0d8600884f286bb004457942f780220bda077c01101dd015e008805686af004474b430380220c0a1a9c01116010d460088446869f00444bf434d802218421a5c01114110cee00894a0866b004435b4333802214d2198c0111f6d0c9e008927e862700442d043118022158a186c01109c909f6008827c86170044541430180222a62131c01104c5074600881d085eb00445d242f380222d02174c01117950b960088c0c85af00445ff42d180223052167c01117710b260088bda858b00443fe42c380221ffa160c01117e90ad600887f4856700445ae42a580222e3a143c7d7050d0a6e38b84ca85331f5c44d82930e4d0a3e354841911610a3620891208507219c18e89930bea0a7c1848f09135a13ac285845684f721fc3c58039084e18da048c091108d09562d684c1097e17ba129c2f50771056e38788150f7e1e0c2ca886102b60c02125c51f0f8d091e6758ccb0b46443c8a88993094a0b0416a424586120464691908a84370464421420d861e017a103c6750bd503fe33680ff03f9024e0a889c3012507f60fe88888153220c40a87850896002405441fd800628b20fcc57b0ad6181a0f9c39d0a3e0a120f8c51f0d0503262bd80c883c3004460341d98236067c05c9516837306e40728130839f122c0a7410d8e1e04343c584bf110616c421141c18b5a28a478741b59efe36da086c56b085a1c3c44182530072424408681a98a3e0e0a0d0c1a10bbe055c007408d8f1602320d1c2e3164243c20cbd091070500fe262803e832b15940d1404590de01120b2c53b0e490046472801081e342449b084fb11e10336384887f104a03c415f87bf059a40bc91e84612882033483a4011919e00420b0c81502c103ee2ce8cd101f505864418b0482771b0c06d834481f727342e58165077903066808a7c8023238c008407180024a140e2402b82ae16bc2ef40138056110a008c0130022000406182f1038901562c8848f0275004e060811b03e6067c0fb85550462004c1ed80110002030c30e80fb09b231240a6805500e2200c37d859d06e63d3c49e40c180220f6c0098369174e2e6c06081f3172a030c4118ccd09b231245ce8fa100aa01c437d859d16f63d6c49e415f8d4e156c3204071863e0f7469f8071068102d62b5857b0c05029e25f9136811b12fc1be4013802655342aa4071840a1a52009c3db002207cc00980b50462067c0d8855f0b36029c7218a4f023608c40f983730002030c30e898501f618c402386f90df631240a6878b011a1efc3e283f50a021b14038408d811a097412f82051f61029e05a81b1023607dc00983db002220044018809101605340538a4f0e1e0a640cb896b03e6067c2cd855f04620dcc061861d01f62614023878b24f61bfc37e808d044e097410b922e814f0f6c0fb8803029a1c3c40082310abe1014008910f0ae60a640cb80a701f7030c666861c816b004c05a8889107228aa05ac80100260f6c00884d303e60da45ca8ba1172e2dec7d0859b1006202440588890e1e28ac6658ceb13260a7c4cc80b50ae6030441180c3199a029a05ac889145633ac6658a2d139a2e5c5ca859b0d46443c784901509620bac2278244814f3124053806b2b09018e0cf81b10b36018a009c15f04aa004c0f9815f033e06c42cd811b03ee08c41ed80fb1ad21a8c5278ddb016a0534695834b196902d61ee831f04621c3c05a88a10351004e0af825500220f6c0af81b1100207dc401814d032a1c3c6ab869502da29447298a4d139a293c6ad89bb0d4607cc0cf859b023608c411b838509a60c7c1ee8dcd02c2004c893860502f106a630282488027202c4048119054e24ec009847b0cd614b40b285ce82db0a74887415f87b60da45cd8b97111228ac665815f22a203ec161415f83e62e544448a2b19d6332c2cd8a711f420654351899305d104ee28b854e81f70f742b9867d01f637343d8815118f103ee1ee831f0ae619f46e687eb02a2081c2ac89eb0b12003a064c56b18790176239817a802b12fc30b8753085a1e2c35f89e702be2774429832714360b4487783b4802726bc1674011802608c41258015002607dc2aa814d100608c4064855f1c8629344b88a4f1376101400881f307b63e8c0a9805d03621f8c0cf8055041216747fa846d288203ec3298ff681f71f8c38487c504c2157c1db8373071d032600983db0462004438487e3049602d618f83dd1a7e114c294405d83ee053440181cb033e08dc2cd8d8f095207e42af8e3d080a390c7558a4f19ca356c6ed87010be6009e05a8754802b0f6c00881f3002608c400a802700ba095200ac3db0022004c11881f3053a067c0d88555002a009e7d1877f0c3100563f181f9221e293c4dd802700010046009829d0022004c08d81f3033e0b240fb85550396)))) (q (q (q (ReplayFast.packedGroup 6 0x2ed412893c117ae20344c983f2827700145c38b8b17022df44018e39115d043e0028023012e302406fc00524b5025e000861b0412031c0df809700d61f943a185450a92122425d86f70276279c13a810e812f0004969809710ea472a04bc00104124b4c8e5946308761b0c857806d1192070caaf81b70861002e00082090af615ac14192d32916472c21d8ad5012e002a059c001041200cc3cb87a505e627fc1ca87f901be0edc969870b2662123c05980c5039e1f242a185ab035e0492011c001058a08ec002836101520c4c08382eb00ae008c0c9405780ae0b420c9c889145a347c6a38ced209a0a540c98306852b0cac4448a2d19da347c5fd8bed005211e43e58265849e42e20c9c32b111209945158ccb18863ba42088a2d19da41344b48d1f12f2476444586fb2092064c32f829485d70d4c5dd42c5800a0acc48680a90256496a159c35f0001017637d805c80470cac2cd8889146632045168ced19a2347c5158d9504d630045fb8c0f1a161bec02982990636008a135cd1f1a8e332c67685b9074e0cdc5fd841517e10996336859d0d6244fc5f841f180021acc28e85770ade09941c141e798022fdc5dd8021181d064600080e90e5a053e000802d0e1e041404286d10b760472077c001005a0654082832e81cb12740f8819081530dbc077405785ae0c2c02b40058002001447688230152020c15f8e4510de1b0c22c884b021102a600088ed000a2924aa680a91046030c17a878503ce04a41b7814f11124514516869f19da0fbc017870f0f92270c44d80e5076e205445286bc83cf0004126862701d21cb478e886f0d864bac2f18669264e11641db81e715b102a6000882301861e1417a88830c361a2405486c301060fbc5268efb127a1a7c400816382c60024625412980021e14666812913860b12123c69f1a1d08561b682b28377128c521896b245d053e0028747107a22245168a2b19a203040018246800b0004476882314925534002814f08460da45bd8b9d17361bec18a82ea829f0004061882300ff093439680e90c4e1b0c78e92eb0bc64c9c3ec83da800b000417a80c31046186c00287910412031c51793a300fe0d2464d87c9076e0c9c0dd814f1a1d00161b480011046030c17a82150c3608ec1b7883d16f629c45ce8b9b172a1bec444831503fa001486a8a2d145602c43ce8d1f19da332c3c681ad173e07e43e4886b04d50856000861b049a1cb498f8fe710de1b0c22c821485eb0da417a44239aa20f6a0e3c69f0c2500165c9832b111228ac6658a33190228b44b88ced19a2347c5bd8b9b172a1bec65289f31f8e41341948295082200140e39145031e1cda02ec05d21a90bce1b782f28673162419c441986de2caa20acfc70651025e2b5851f00f6025a0bbc383073a05dc79444138b1a20644304045808a0002200c08300010f96000877f01bd0f561ea889887bb2704104806e839306fc2bd861b03921bdc896839a876b00042bb933d037221d436186dd0769065e00090af07ca1c1c3bf803d01bd062600088830ad615ec0c4851b07ba1b0c306851f032d0f7600088830ad6146c30d80b4819b033400041bd80021e3c39e8743100e1b3493285e50bba020432b851503790dee000862711b909be00085e50bc21ce4245868c837b1bc4818412380021c1c2618565020a193c1bd806d0a3e06f4137872f0ec6048a1bdc0010aca1b3432b837b0bc905863bc83dd102a17147c78c371f6245040b08a610ee10fe611d817d865627c45f78bc5176627cc0be43ef93e24a6a1f6ca6d17810d1e5be8b7f13da2e12186ccc904b1088e441870f23b9088600085ad0c1e126c11184c1110608842ee804b0c422074007822d2631091e5d48bcd048e2ef217dd20105f5098e020826285f70cac44c889b02de2e2c5be8b7f170a00a40bec479049d047600086c30a3e05f41f2811c84cb313c36841c98c3606fc9b1812e832300042b5870f110607220a7c69f10ad052e00080870d861ef428b87bf029601b4186826f01660d1a0a5c087029654240a7402f902a1e1438786bd10da00bc3de87bf010e41d41328d27045a3ec400782fb0ba6064437585de87cf2b44000410d89b204321f0c78b097e10b4625860084ab188c12a43df800208640fd8394820b1594387806b0b8604121eec0010e0e4e8a162c0010b2a18c41788047093214142a582c487ab0d3c3368858825300042ca87830c62011c058933b097a12e41ea80db02510f5640f92df001d07be0f783ce87a733fc0004169a4ba1cf429f8168875f2a440fe8bc6865b4cd4000432180660002135c57b0ad617a449e8efb1a22200440780870f7e1ef435785170a3a061c00792b704d61a04196806c863b2154206400b8af615ac32783830aee313c8ff800a825f06fc30d812e850715bc034828282fb000428f817c85071c2418e8517050642bcab9428381121624550839a839f0004104862e8183030453c41bd8002124c245873905050616000856d0aca06f41f280eb030a179419081ce871b00042b685650e1238b43598145099e0eba18ec06b0e1242bc28b925c82d351040b4849482570004104852301d642bc09542838d860204a1d40e79006039a01ac0350499017618d86fb1902563c18e8993071a25e402e8282878b000431183c482d70cac87d816b21f1088e000820503f6) (ReplayFast.packedGroup 6 0x51fc062834903d60cc47d291190e8e1f3c04f91b903be024475b82ab101220fc259923e803b00041688107059e0b0400e813705ae0d7400f8e41062100d646d8034807b3344676816a806b00044768107000a396405e8433022e00d41d7866d0b3a00141c288891c0e35ac5168a85175e11d46688ced02d61f4c8da4035800223b408380051cb202f411d8889145a347c6688ced006a128c9ff867702f900d6000810711da001472c8889145633ac6658a33190226847298a2d19da334468f80bd047610cc08b801d026e0bac6a3801f066a166c0f38d091b2a264c711829509523c4c1eb80e70755007e00083d1063e186c2bd83b900ce0f2c138820505f24c9c20e83b30876097c08f8ef2803b00041e8803d0159001600e80c3003a208c00e82f50002007c43e8209006a000400280410cda2c4444483b7145a0d2466882de806b0074a03401f803a208c08b801d05ea00d400f8051000203a4396824d0c4e01fc97585e10bc61b0c3ec932680ff00741ed4035803a0bd40028041003e10e429287cb006a33bc1ea4035806a0002028c01d111228b4676800500820ebc1a390cd069e249c1f640239ad600940fe401f91ae001200ec8db0009004e00090b913ae36ca002c013000a208a00dcba106fe2d62002c013018600040098a492a9a0bd400d801f000a082417880830e0e1dfc15f8e4500de21d443787c92882042400e8801045a24f46148a4d0cd233b41ea833907390016444801305ea001421c85250f96007c5168ced07aa098a00fc001002601fa00dc013149200141b480508027007c79880010026008c00f8005074a53c410a80330166505c0878889145a28ac06f8cd119da332c825904d0052418400d80c103be0db41558b4e803700040df801b009a186c0e481b9033a15bc051411586da2d2a087c36d1699037ea0b82151ae21ac2051c00111064b4c036820b068221d424080a303b61aec4f3937d05de111415690af034902ce000801f000a00cc026821529e2045c009802301be054c045836d0275022e00081bf06ee4604384861b0372083c8578e1e80c315bc2c4850f0735004e00f8f310002001400f80230866045c1d294f1042a00cc009836d022901761d3833680270004002801f0066044c026821529e20e94009801b037e186c2408689110604bc098820f01ea042c02e8001001e24bc163876b067e111202ec8830226022c26383a303c6085c2fe81730cd206ea010c8270a3a2962009c0010046007c00283610626004c01994f1042a0d4c1b6819280270c4c44484210b3628b45198a2b1a3e334467689a1190233ac02e82d118022d7c5fb8c0f209a008468586fb14961f2c1218cbb0026331202ec889145633ac6658a33190228b468f859b00c20b0402e82d680c333b4826826a8047007c798801f0642013400081bf00c1007e21980050476008c059801f121a0bcc3fc84191a72048492c8889021e1f2c7038a2d146628ac26990b90cee19d468f8e5319960f0412c90611042077c4218cc5136220242c141218e0e0f92087c32b1a721fe4179925911121f2c7038a2d217219dc33a8d1f049e0dbc2c2401f800202cc011823b0866001408b8107037e0554087812111120a94168830b05820ba417282cf06760b245198a2b228a16e44d08ccb0d461ab462191b902320b8c4e98911003e0b2a087c001000a041c01180b3037e05540878301054a0b4418582c105d20d2c17282cf062a22248a28a2d145625c466581e123723444072859d051a0fac89f947f054e18ec0c68397051632720aac001020e1c1c200877f057e3914104806f10de065c1a8854b021245d44644121865600144448a2d1a3e334467682fb022a2f745fb8b15179a2eec0908c0f1b2a1f2c7118264822b0cac4448a2d19a203045158ccb146626844b88ced1a3e055482590610d620454014904d03be104477482ab11162eac5e8818f08f21f2c1278c9c822b0cac44486b11456332c8308a2d19da412c68f833317522f043e590b90786045445c8cc482ab2ed45f88bc708f227cc7e3904d06e1043e00081070166008c30d810f0e0e1dfc1ee410f80020cac08380b3047600140878b9117ee2f340908c0f0f96222485c8e07145a0f0c33a8d1f049d043e0008005020e02cc011823b111228b468f8cd119da0bec087830d0d6203945e293ff209a05f2087c0010166041c0028889145a347c11d8ced05f6334408b802315222f1c001904d01ca0fe49ff40e58af6000408380e50ade0e82059c0010656008c11d8433000a17040168155056624341799259083234e43e580b3111228b45198a2b1c0e42e468f8e53199619a41db83c3078245848308c5102ea1ac427f88b90a4e21240428115023a2eca01fc001056616b4307822124ca1a3c1f19529007e0cba059c00105660bcc0028d390046055492c87cb19de015e0008899113619a41db83c51eaa00640c04023800a015c011890d111228ac6658419036a34e202bc00500ad008e08b8005058a008c059823b021e22245168a33145633446768c8112d233ac060813b18022e445ee8b15179a2eec6078d9522fa388c41d904b03be040c18e413b800a22245168cd1018228ac6758ccb14663204676813b035e2fec5e98bc31076418475887db054d06be0028889146632045158ccb19d604ec4d089791efe)) (q (ReplayFast.packedGroup 6 0x1f24006801f0036030a00fc00d001e030a00dc9f1000a0a8c12182ad02e2010a007c5ad000a003405f809105fe0a8c04282ad02fe060487084870a2a11ac11c84b700962b9412e400d80460034007801b059618aca03401b85960da400d87d1001a01840078005070a0d3c5cb8b95162235f4079401b801a003c00f8005017e03fc126801a806721fc05f870f104a154c070400d8066031c00280bf080208ec0288041001e09cc13182b72a9a0b0421088890b3642e45168a2b19a233b46658ceb0b720034014899301ee0b042cd800f111228ac6758ccb132628b467680292172334400685b91a3e00141c28b9b036e093c8dc829108f20fea160c061001e33d215bc051001e501a139c0c7000a02fc200800f059e098e00f800f0871031e01980c7000a02fc12682d704c6001405f824d00c2003c00f804104e60cd41898421056e5532131c005017e031c13142b7801e007c4448a2d19da00a406390b919a200345158ceb1996166c57685b9132603de34980f684e7001405f80c700c2003c00f8c0f17422a445fd8bd7111242e45168a3314560edc1e383c91902332c16086d906522fc207fc01f022e0eba063c03301fe1f240308005017e0a5403482b704ca031c0d28743018a11b424494411112036c516913b19a24ef207fc033001e007c00280bf049a35741398041059e018408b80fe84e7007c007946f06d22bb2030c00f104601840028273017e098e6eb82c080c3003c4118005001e007c13987c904c6018405f806905820adc13280c7034a0edc3a184892882036c89d9195178909ce168827305960b5e6d3800f0cda14aa168c2cb04e6007c0078117075e0b3e3e5952284e7186c002857b0ad609cc007801f00820da41ab954c8597001405f824d0065096e0e983750aca096a164c0bf0aca21da059c557016506e689d80da800306e400040f181e200020e0c1c10001093e195824e82eb05d400042c78f1e0002056c0ad000102de05b800082ff05fc000422f845e00020c0c181000105160a2800081c30384000404380860002162cd5100010b068e58000818f031c00042bf864a000215bc2f100010ace3978000855b136c0004135826a0002155cc1d00010a9672a800080930cac02442a38a5e000214ac87d0001075e0eb800085271b34000428ba64e000213fc907000109ae3d2800081e70cac0794265a61a000212cc27f000109461978000849b0934000420f841e0002121cd4d0001089623f800084430ddc00042178e5a000210ac4cd0001082e67380008413120400042058ca20002040c0810001036e06d800084071b0c00041fd98a200020fdce2f000107d663c8000805b00b400041ef857e0002042c0850001079e5018000820f041c00041e3932200020f0ca07000107763c680008137026c00041db92ea00020e9c4fb0001073e15b800083934e9c00041c3940a00020ddcccd000106de19583ce836b0bb400041b3889200020d7cef7000106b6a4b8000834b0d14000419d9cb200020c9d48b000105f678e800082e74104000416fa67600020b5d2e90001058e969800082ab4cf4000413b93fe000209bd183000104c68c28000824f3cd40004121991a000208fcd0d00010456722800081d703ac00040e981d20002087c33d0001039e1a0800081bf0cac0fa40d586920002060c343000102fe18f800081670cac06a409f87b20002048c3d10001020e105800080ff080c000406984120002033c1fb0001007e46b801e80c3000430d80e91fce16b42eb849319c1007e0008005063e007c01980010412031c1964051800215b42b28f1c803f007c019c00f10450076000831f003900c63e4815b13e10076049801d0065007e00f8023801e0bd200fc001003e20f408b8005063e09340288001000a0c7c126883d022e22245158ccb00620184336802280c300043c28005063e09340078b95080e357c88788af0d3e2ef4400861b1106058a028ca9d03fa2f32018c00f022e22245168d1f1a8e000ca0340238b3a008a00fc005003e01440f0401f803e0004002805113e20c7c126823b111228b468f8ced04b2128c5e28bef065619d485c816f049e06b42cf84730b8e1444149803121a90146000831f10b6024c00e86810067086409283a90a2e132200fc005003e27c401940358af60a8a019c1291d261e7402386310b2a141423680be803f00043ce80470932333403681290772024c03080ec803b000404982790ba21c5c8c187df028d003e0008005063e0f4400e930d03ae472c1a1806901b6003c02088d919ce107c0ae89070366074c222400f8002003c002801d063e0f448e58214801f0004002831f07a200741a180c523964c34035834103ba075c06d8e5911da003c0df8889145a28ac6688ccb21f22f345e2800100d200141e8831f068242bc8bd826d25da2004731400f8002001418f83d1003a0d0c0eb80db261a08640df856f005608941828127001d007600e8215003a1b2c00088ed003a00140198e59021e22245168d1f006a007c08a4035861a2a4200fc0350cee007a01ace07282d007e1958cd11a3e27cc23c8433000a0e14a0b87cb21723e940f7824e803b236c00080051cb202f40838035059e0d2c47682e505820c0411d83d108660b444448a2d146628ac68f8cd11ca626846408ccb03c200742ce83eb069a) (ReplayFast.packedGroup 6 0x1e740448b8922a20e2c1db83c70792293c52687c90faa07fc15489cd25c224fc1de81330156047c0a18187085d0226002809b023623b400b81b10aaa01ec3518099033e19b42d18035070a08c40a686fb10022034407808902f2267431c8201053e24fc4d680fb040e2934284910f1b5e1f5c06740898136001400b81b10aaa01ec351814d023602640cf866d18e6072c3ce88ed0462031c01a80bf01da02c402381bb0c620a74044840f08b2270c7958d5f2322104c06d8a5503560b6c060890908d10266002801700f600d4476814d00be00142aa8231023604b411e809d000a046c0d885550d46168c118880101c202643349265013e1f8413881f51a9204cc1fe86431396443a070c0bf01d2038c932868f03b6084413880e1035d038e0be80e31e7228fc0c1412d817e09340614099800a026c04c8b250362168c406880f024e226444e83c90259049e04d80af0ce619c40ef8126813300140d886a3148628f46ad8ccb1fde0f1404c81ca824f00140bc81b10b46049a096c005013602bc0bc81b1050e049e4ce8308824b2c9c4068a4f149a376c4e6815f0e9d033e057809b081619b42ce87b50612290c51e82871376260406785cf0852190200bc017022f23b4061401791da005c0e2407b80f600d2070c7c3147e0d8a00bc005006a02fc4768231029a155411d824d00f6038435486a7002e045c02f4017800a026c0cf811b0df6072c05c801705c60c244a48125213e46d2092c0af01361f5c14391c50792290c3128e79062e037c6524117817e093430d85950f3a02c402381bb0a0a077425b89c307ea06e409640e1815e026c002819f022e20f447a8d5e80f700140704035806a019e47681c4806b23b40618005013602bc092819f0aaa23b4118855f080a0eec0a6811b0df600d40d8859b06e60b9c19182a9147a1ab43558973149e464c8e2838f127a0a1c15d8308806b001404d8125033e23b4118855f018e0eec0a6811b0df615542f4861b06e618942b5857b024e005c09c80350cd20c0c67c880d147a1abc4b7818f193900d6002809b0af615ac30d855f04621acc01a85df00f6147c09980b50c1614c445d886b0216019c3e4881b029504e6002809b0462157c1dd8efb141a2934334897104ad049e2ca879d0162011c282845907ea35141ce412591da031c07fc0c301ef03a410b824d0c4e05f497582030bc61f6414540f386d608f2078c36b02f1038600e805e818f001402f40bd800a026c057811b209a3f1c0c640af800a08da04dc00503a100f605f8559023e344c2ef403382e20a92011c0bf0d8e038c03f80330fca00f4857400f9102312c04d400d8e1202fc0488eeb01c242bc51381e0800b003c0118005001a04847984077817e01a40f780770fca42bc10c813702a206b41528559012501d638480bf00ea0ee404f827113f2353a056c0bf0432072413c8235045202b40908137155102b638487e5028d010e09b80bf008501862e185130739010e08f83ad02a2540201ec0eb02e5003e006800f05e5008604f827114b216dc0fa401f8e1e006c05f801f015a0ea4513868100420c12007c00d0186236c006800f1e61007e048821904f2174477585b511a20c12007c00f0045004e38780bf00ce08ac629400f801a003c00f8889145a33b40028433017a004c1ef8a25000a006c05687c9113219a41d4401f807a02bc00f8043001a22245158ceb16762f5409c8c08803f003c0068005018616b405f8091054602140fe80c10102121c262846b0a82007a021c00d1e62003c057804300c20ad400280230aca02fc04882a3010a0ab40fe85c3057e06042ec85130a9e11ac270839c80871594002800d1106010c11782c9197a0f34388813701e102be0068f31000a003c00692c301531c3c05f80910546021401682ad02ea038434782bf0302176428a826d0ece11aa04ac02d0159024e0d081251a26145c0f1406191da008a021c5ad110602fc16481c1045e1c440ac825a807b0034798401d81260074340809f04e207d2007c00d001e3cc2012c091044a107404a400f8046003c0028433017a00f474989f1000a0e1444490b9145a347c6768d47094619dc33a8024807b001400d800d001e02f421980bf00260f7c1d483390d0207c418283ca802722245168ced0cda004c44c4025836e0a645f7401b883609dc13f40138b3a19b4002838511122c446b58a2d052e009429c803c801f008c007801b1d26001405f8012801f001405f808501220ab40c0848702ea049c007871515c2145423581710082082c0ae80890572133a007c005001e008c44080bf23be010404882a311b2049c105817f0e3214340ae400f801e0034054401380262fba007c00f00470034961400f80360034002824303d6003c7498db324b1007e30782be801f001405f80850fbe003a00dc9f1001a006c3e5801f17a222245158ccb19d6008c1f88bd10082168c002800d017e0244042820b083e0ab413f817502fe060410981e5015d008e3e58bed107a27c4002946f153637ec2b2869f0ada0ea40f980670535007e00d883d13e2003400f80a8803727c4006801b11ae2cf400f8889145633ac01183811741008e0208bd70b46003400280bf0122079c093817505621ee200fc005001a02fc2d691df11021c54159843f19c642440e9401b8036003469c401b93e2))) (q (q (ReplayFast.packedGroup 6 0x1c02f87090f92053401881cb0076067c034874308da510403380410cda1f143de8261100201cc89d800f036212a481c8a35136e1a846548ceb1d7e48dc0134073800a026c00582310abe0dcc1dd83ff290a33e2033c005002e02bc04d80070f92017c38480690e8611b43e887d3029a00c40e5803b033e002c1188555053a200c4578a4f149a26ec6ed8ced139a3bd48e2818d03d2269c2b8893100ce19b423780b30b9d019e0018005007600c400387c900be1c24034874328821ef4ab98e2b0af200c401d9441000e01a4033839d073621d4056940b0349019e00b8005029a1554401800b0cd2152409883028063001402f8005001609a404d8005000e1c2401d819f0f2e0f4c15587c908da121403080410cda00c2030c0170136001400387090076067c0058231029a155414e880318524894336855f015a01d40b88c84800f000c05780050136005c0a6811b04fa1f2c37d80410076067c33680d92356226418c831708e611ec5218a45147a001c6ed8e5301a626044d685bd009e142404d866d0b3a069c968403b800a017c00581c5001603fa017c0050136005c08d819f01720a2200ec7090122107c775800e8017236c002805f0006005c002800b029a00740e58555100609f401d823d043e00bc14081b0805f000c002827d003a05340e5800b0076054c017823c8077005c001809b015e00142aa8803024204ac2af819f1efe10443368a4f033236644dd8ddb03620f0477a80970ccd002e002805f000600140a6801d04fa1554005823d02a6088410f8061036205c4340838d033e07ec01d821900360ea2030c0050006002c11e801d02a600be0268003000a09f41b5808b02f1002e001809b002e02bc002814d003a072c2aa880304fa0484095855f033e0dcc7bf8a4f149a356c6ed8ced1dea00a441d904d209615c40f489cf0e02138c00581b102022452005c09b015e005c002800304fa04842aa801d0256067c1b9814d0abe3dfc5268803149e376c77a8ced107615c41418193209600a482681e9139e1c04271856b001615ec09d8c4f0352028200ec00500be000c002809b002e00bc0a68555100609f4219870900c2067c3368067047a01cc0d886a322a20e2c03e84d1149a1f4c3e88703139a0072039c0170006001404d814d04fa1c24033823d043e00bc030819f0cda134c2aa88030bd201cc8da838b1852290c35386a9082e376c1cf82e280e7026c00280030bd2053413e870900ce08f40178061033e19b42ce84d30aaa01cc07880910e12075c1328259189614541cc4073800a005c04d80af0fa21f4c10f88030abe0dcc7bf8d991bbe293c52683c30e02376c4e681df0eaa26542b04067800a073a030c7090922188c0de8293215e499407585e6805f001402f8003000a053413e802f036219940cf855500aa058c135823d02e2087c01d80ad054900ee0028017013602bc401855f06e63dfc2088a4f149a25ac6ad8ddb19da0d6c41d8103081900be002805f0136005c002802f0af61554401807500aa157c0b18f7f082209ac5288c29047a394c334884106d615f42c38178805f00142bd861703861f2402f870900aa0f4c0b1823d06d6039c0bc808302a9007600b80af100616741de8167036e0e1c38e83890e02487200bc003000a07da001c8d7000a026c47682310006005c3bc870700ce067c2aa801d0362166c017866d0d464672017c00500be00bc00b8061000500be002805f11da000c00b87dd058a056a00ec005013623b42aa801700061de43838067033e220c03d829d011216743368d6f115e200458288c700de01a416685c500bd000e46b8005013602bc4768231003a019c0cf883d0aaa0a7401781b1218228c452680fd000500be04d800511da0a742aa823100ce067c00e866d002e00ec915889918521a7c5218801144226ec017403b8136001400b888311da0a742aa823100ce067c00e866d0e8e20f43e4805f0e1e2054187803b01721a9c3549039136e26ec6658a43115e33e444e82d50abe0edc157855300e6312c08f8a3f01ba030a01dc0050136067c6af8111149900c66189038805f02e481c401d822e001402088ed046200ec018829d018e0714002809b008206c42aa80170e8e20f400e855f06e60eec01787c91176464c90a9225031e28f435582d512de0aec1c7402f803a005c40a8785005e094c19c4031813600144768017025200c402f80050136005c09486310b2a08c40208555003a056c2af89c3038e485201dc00511da005c441856b0c3602d40fc84c7098a042c01d853101ba1d9402f8017103e010400e9509256e10ac16c4089800a017c00b856b0af6220c387881502ee147c101887680f70014106801680c300740b0403d800a0a742b2855500c2056401e4061813615941db81371a1e1a7c030828480cf0014033817911da0d9c118406780ce001407b805e802f235c00b405b81360eec201813f072100d611e837b01e1005e002805f11da005c16281c4802f001404d80af0aaa053408d86fb11da08c400b81b100f6168c3518099033e19b401a823d185e102410381250112293c5268d5b19da27348da91c5077a1904143805b061226b40c58509095617da044c005218206c201ac09b015e001447682310132046c00b81b10aaa01ec351819f0cda031c0a68c730396165401a83850df6) (ReplayFast.packedGroup 6 0x46c3e5800f236a28f44c08ccb1486157c004823d0bd20dcc2088ee918860874688869f05fa200461e92d1014e141c965400f800a026c057801709a6002c0cf855f0aaa046c3e58009047a003c0d8859b043a0dcc2088011149e2934528896b130a33b44b88e530dfa1bfc01480bd209a3f1c4a783e903be099c0808397245e04f4120821a8023026c0578005002e002408d87cb047a08742cd8eb10fb60a9c19b8027135e291451e8e7912d62614729831b0dfa089c9178241047e2124395847b0b05003e06480068017005c04d80050016002400781cb0abe155408d87cb047a00440d886a30b4607b410e8ee9039a293c37e86ff1ab6089c7a24011800600240078113000e00241048222801f001c00b8003000a026c057800b0abe155408d87cb001208f438783730822087400781b10d460044887919f1a1e19cc3388a4d0dfa1bfc1e0818d12e21c744a78ff0801f001c38788830b5a011443b400b800a002c0288178801700140798009800e1c3c005887f104a003c3bf81150b1627d4084800900ca116429e827b028a1252007c09b002e001408d800b0082003c0cf859d0cda008400380050016209443f878b011a00e400982310c6e0d9c0cd8179008e0d52009c8db0015003e002800b11b603dc12482308017000c00380050136003c005877f03de01a46328197215e004c03b8173018a03ac4cf819e8027000c04d8005000e002c0f78197053a08c4034877f0aaa003c387855f002600540cf9225011e20040d8837d07c201ba00ac003000a001c00581ef032e08c414a82488027000c00380050136002c0f781970462157c1dd8373053a1dfc2aa800f0e1e226c9128a3d100225bc1c782610496080c038400b800a005c057809b0aaa003c11d811b001600ac0cf859d0cda46d45218a45147a39e44dd8e53199626048dc828f0026072c05c8fa5005e09142e786ff128e26a40b280df00b2155a009c09b000a001c2aa800b001e00ac0cf91b5147a332c009802d0462430400a81b0805b026c0038005001e46d45218d5b0e1e041c0bc83e103621a8c6e1402b800e00142aa800b002602fc11181b101ee02a40bc829d1a65004e0028017015e026c005811b0aaa003c2af8013033e167433691b5148628f4665896f06e6104439991b918863ba418d828f1a22046417e8951193a0e5c1e08266804339fc0e54013800e000c002855f0016046c2aa800f06e610440108231002603dc01f83928043026c00b80af244a22ec90a813f02820af448d4013800a001c3c5800b0aaa1c3c00982550361004e04d800f221e293467680568017001c002809b02361554007823b0056072c005802d033e02e400f829d002630a401988ae8027001c002801304321c3c4008031036215ec1dc802103e500c60038005002e026c009811b003e08c410c800f04763bb402986690cea19dc73c81f3049e091a016c005000e026c0058013043215540078135012a0a7401688010bfa20a461481570cd2024a016c007001602540098219001e1c3c2b6803d075209dc125400b802e001404d802b0aaa003c2af8373005a067c05c803b1016202400580310462485445d818f0d5d00ee002809b0822046c007823b1852310c019c6750cee293c5268e7919da093c44d4031800e001400b809b0396046c0cf80b9001e202c404800b036215ec0728179006239e44dd8fa50e4a07ac4318e7f0b9a19a406283a102c60352018c005002e026c05784110236003c11d89731486293c01480bd209a3f1c44d83371dd2253c12780f9031e27a41cb896901a2099a005c017000a002c404880b033e046c007823b0b36076401386fd0dfe39e44b58d5b044e17c491786ad034500b604d80050abe003c2b2802d0462485445d869f026615b42ef402d800e15940c8802d029e012c08280eb010a0944036810f010e0be40da875f04bd00ae04d8007000a1554007810d036200c414e80330026086401d819f008630a44578669149e07cc6ad869f0b5e370c2fe802b02f1010e002855500620a740198801018600ae003800500260864118878b0aaa011c0158a3d1996357c34f863103e615bc3408043054213b49a7402b8136001c023801304321e2c00788990cd200ac1d4803914de08b48d64053813602bc00b8a43149e471459280291d620ec201dc007032a02040ac803d03a60dd2019c017013600140038003006208c43c5811b001e1c3c2af837314da0eec9128a3d100225bc1b3838f02f2098402381bb0f8e092c62f87bf02de145c06d828b058500c6003801f000a001c005809b021a06c4083817901fa134c08d823b0abe03bc1b9819f0b3600c46218a4f149a26ec6ad898519da44bc2f990151d6e014c05e4031802e00140d8819f0b3605e407e811b10162024013896b1ab62614917806305ba3622013c017013602bc5218a4f00b9003e00b809b000e00143e487cb03de046a005c747000f002c06381c5013600140138041006202fc007803b033e19b444c8a431376001c81c846d036500c600b8005013602bc0a680310396003c00582310076067c3368899148a394c1708437147a25bc2ce855f06e601cc17388bb00b60754380817a804f005c04d8005001e00ec0cf8007001608c40a68555053a01844018c29244a0064336855f00ea0864019400f8016071404d8005015e)) (q (ReplayFast.packedGroup 5 0x1a8c2d1800d033e19b402489bb06b20302006c005000e003c00181b10002002c387819d02f203f45188d9b07fa200400680b6801f001c00f80008007001c00080bf0016075c6da40018012071446d8009038a001404d85550abe1044004800f0022067c00a89bb1ab6005c0df80010362445c87c80f501ad0006002855f0aaa003c00884110026005c004804d0016186c00090af0005005e00280090175005600b809b015e290c5278d11051a0cda001c005000e000c007855f0aaa00442088013002a0024026800b0e1e186c0df812f0002042c2fe80a30042006403f82c70406039c6c694410a8a0de43e1827513cd0086003806b021617f4004820f089a14541194015813600140038883001208f40e5804d033e19b4005870f03f61cf4663846d093e022c0bc900119a640e2009c0050136001c0cf866d0b3a002c387877d002606c46b7910e8027001c04d800900161df410a870f11063fe431988010b1e1cfa008c0050016002401a400f800e005c00285550abe002c004823d031206c400781cb009a00440cf859b1c7a009c4dd836b02f2004c3f290af0fce0ed2009c005033e166c005801304320b1c833816a802700140038013033e002c38780150406047428f80870cd2411c7134015800e002c38788770eb61ef428b944105260552009c007001607ec110870f02d10046003800b0aca15b40c290af040a048c137400f800a001c0058009047a1df402a8221042a0554078400b800a002c004823d11b60d94118400b800a026c00b811b0026072c0078015000e001400b809b0006003c00981cb001602fc2aa811b0f96002411e870f044606c435181ed002208c414e8a532456343c400880b0cd20f1c17b812701d2223200ac19f0b3a0fda009c009038a005c057809b000a001c009819f001e002c2aa811b0012024401b869f0d4606c461e8d2d189600642e8802521220f9c2734013815e005c04d8005000e003c269800b017e155408d8009047a170411181b1002208c42d9816c802300140058009047a0674078400f80120714003801f00170014057809b002e155408d87cb001208f42af800b033e003c0e580b90022167433691b5005e290c51e88650dfa1bfc01b821d1cf226ec4b786a70d521c8c7d285cf054e01e402780a5019606344aa83bf1fae22ac1cb4011800a002c0078555002206c404d8017000a157c004811b0f9608f410e81cb03da067c1b9802703b239e44b586fd0dfe3e94113823f245d004600180070012044c38788830ad6082443b400f800a005c057809b0016067c2aa811b001e004416981b08023005c00280af0136001c2aa800b033e) (q (ReplayFast.packedGroup 1 0x401180cd215e02fc363887f00820024387801b003a082c27785bf0292118a001c005001215540e280af0136001400080bf0866024400181b1001e) (ReplayFast.packedGroup 0 0xc700120714003800b0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3810,Z878,Z878⟩,⟨Z1536,Z4157,Z1536,Z1536⟩,Z2214⟩,⟨⟨(R u71 Z308 71),(R u121 Z3037 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z3921,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1720,(R u112 Z2358 112)⟩,⟨⟨(R u27 Z490 27),Z3331,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1210,Z3994,Z1210,Z1210⟩,Z1849,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z677 70),Z3620,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u28 Z1394 28),Z4080,(R u28 Z1394 28),(R u28 Z1394 28)⟩,Z2023,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2839,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3837,Z911,Z911⟩,Z1569,Z2259⟩,⟨⟨Z368,(R u128 Z3198 128),Z368,Z368⟩,⟨(R u70 Z1095 70),Z3940,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,Z2393⟩,⟨⟨Z562,Z3384,Z562,Z562⟩,⟨(R u121 Z1251 121),Z4012,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),Z2551⟩,⟨⟨(R u71 Z727 71),Z3656,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1460,Z4098,Z1460,Z1460⟩,(R u57 Z2074 57),Z2694⟩⟩,⟨⟨⟨Z141,(R (R Z2880 u52 52) u64 64),Z141,Z141⟩,⟨(R u28 Z956 28),Z3875,(R u28 Z956 28),(R u28 Z956 28)⟩,(R u128 Z1628 128),(R Z2297 u61 61)⟩,⟨⟨(R u65 Z412 65),(R u128 Z3247 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1130 7),Z3958,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,(R u112 Z2416 112)⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,⟨(R (R Z1317 u92 92) u122 122),Z4030,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u70 Z1940 70),(R Z2591 u122 122)⟩,⟨⟨Z786,Z3715,Z786,Z786⟩,⟨Z1490,Z4116,Z1490,Z1490⟩,Z2117,Z2749⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3903,Z1004,Z1004⟩,(R u65 Z1679 65),(R Z2325 u125 125)⟩,⟨⟨Z454,(R u128 Z3303 128),Z454,Z454⟩,⟨Z1172,Z3976,Z1172,Z1172⟩,Z1826,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z633,Z3563,Z633,Z633⟩,⟨(R u28 (R u27 Z1378 27) 28),Z4049,(R u28 (R u27 Z1378 27) 28),(R u28 (R u27 Z1378 27) 28)⟩,(R u7 Z1976 7),Z2628⟩,⟨⟨(R u65 Z832 65),Z3757,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1517,Z4134,Z1517,Z1517⟩,(R Z2166 u122 122),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2814,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z3818,Z886,Z886⟩,⟨Z1543,(R Z4161 u53 53),Z1543,Z1543⟩,Z2220⟩,⟨⟨(R u71 Z312 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3927,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2362⟩,⟨⟨Z504,Z3339,Z504,Z504⟩,⟨Z1215,Z3998,Z1215,Z1215⟩,(R (R Z1875 u5 5) u53 53),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z688 7),Z3629,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1434,(R Z4085 u53 53),Z1434,Z1434⟩,(R u112 Z2039 112),Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2845,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3854,Z925,Z925⟩,(R Z1581 u91 91),Z2263⟩,⟨⟨(R u1 Z379 1),Z3211,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z3944,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2398⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,⟨(R Z1263 u91 91),Z4016,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1909 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z735,Z3663,Z735,Z735⟩,⟨Z1468,Z4102,Z1468,Z1468⟩,(R u57 Z2081 57),Z2698⟩⟩,⟨⟨⟨Z188,(R (R Z2885 u52 52) u64 64),Z188,Z188⟩,⟨Z983,Z3880,Z983,Z983⟩,(R u1 Z1644 1),(R Z2302 u61 61)⟩,⟨⟨Z427,(R Z3263 u125 125),Z427,Z427⟩,⟨(R u71 Z1144 71),Z3962,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1794,Z2421⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,⟨(R (R Z1321 u92 92) u122 122),Z4035,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u70 Z1949 70),Z2606⟩,⟨⟨(R u1 Z800 1),Z3721,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1497,Z4120,Z1497,Z1497⟩,(R (R Z2138 u44 44) u58 58),Z2753⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3907,Z1032,Z1032⟩,(R u65 Z1685 65),Z2329⟩,⟨⟨Z463,(R u128 Z3308 128),Z463,Z463⟩,⟨Z1184,Z3980,Z1184,Z1184⟩,Z1832,(R u112 Z2474 112)⟩,⟨⟨(R u6 Z642 6),Z3572,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u28 (R u27 Z1382 27) 28),Z4053,(R u28 (R u27 Z1382 27) 28),(R u28 (R u27 Z1382 27) 28)⟩,(R u71 Z1991 71),Z2639⟩,⟨⟨Z840,Z3775,Z840,Z840⟩,⟨Z1522,Z4138,Z1522,Z1522⟩,Z2170,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2829 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3826,Z895,Z895⟩,⟨(R u27 Z1547 27),Z4165,(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2251⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3095 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z3931,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1733,(R u112 Z2367 112)⟩,⟨⟨(R Z524 u91 91),Z3353,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1225 57),Z4004,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1451 u61 61),Z4089,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u112 Z2048 112),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2850,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z945 u91 91),Z3861,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1586 u91 91),(R u112 Z2267 112)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z3948,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1769,(R Z2406 u48 48)⟩,⟨⟨(R Z579 u92 92),Z3415,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨Z1277,Z4021,Z1277,Z1277⟩,(R u6 Z1918 6),Z2571⟩,⟨⟨(R u112 Z769 112),Z3690,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1478 u125 125),Z4107,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2098 121),Z2730⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2892,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z3884,Z990,Z990⟩,(R u1 Z1655 1),Z2307⟩,⟨⟨Z437,(R u128 Z3294 128),Z437,Z437⟩,⟨(R u71 Z1152 71),Z3968,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,Z2427⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,⟨(R u28 (R u27 Z1328 27) 28),Z4039,(R u28 (R u27 Z1328 27) 28),(R u28 (R u27 Z1328 27) 28)⟩,Z1958,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u1 Z808 1),Z3737,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1508,Z4125,Z1508,Z1508⟩,(R (R Z2143 u44 44) u58 58),Z2767⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2942 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3913,Z1039,Z1039⟩,Z1696,Z2337⟩,⟨⟨Z472,Z3317,Z472,Z472⟩,⟨Z1193,Z3984,Z1193,Z1193⟩,Z1837,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u70 Z661 70),Z3591,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u28 Z1386 28),(R Z4058 u53 53),(R u28 Z1386 28),(R u28 Z1386 28)⟩,(R u71 Z1999 71),Z2643⟩,⟨⟨Z860,Z3782,Z860,Z860⟩,⟨Z1528,Z4149,Z1528,Z1528⟩,(R (R Z2193 u44 44) u59 59),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3830,Z902,Z902⟩,(R u27 Z1553 27),(R u112 Z2255 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z3935,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,Z2372⟩,⟨⟨(R u28 Z530 28),Z3376,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4008,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1889,Z2537⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1455,Z4093,Z1455,Z1455⟩,Z2064,Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2856,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u91 91),Z3866,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u128 Z1617 128),Z2276⟩,⟨⟨(R u65 Z405 65),(R u128 Z3242 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z3954,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,(R u112 Z2412 112)⟩,⟨⟨Z587,Z3441,Z587,Z587⟩,⟨(R Z1294 u58 58),Z4026,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),Z2583⟩,⟨⟨Z777,Z3708,Z777,Z777⟩,⟨Z1482,Z4111,Z1482,Z1482⟩,(R u121 Z2106 121),Z2742⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z2900 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z999 u92 92),Z3897,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u65 Z1670 65),Z2315⟩,⟨⟨Z448,(R u128 Z3299 128),Z448,Z448⟩,⟨Z1158,Z3972,Z1158,Z1158⟩,(R Z1821 u44 44),(R u112 Z2465 112)⟩,⟨⟨Z625,Z3545,Z625,Z625⟩,⟨(R u27 Z1339 27),Z4044,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1968 7),Z2623⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1512,Z4129,Z1512,Z1512⟩,Z2158,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z3026 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z3917,Z1048,Z1048⟩,Z1707,(R Z2351 u48 48)⟩,⟨⟨(R u27 Z480 27),Z3321,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1200,Z3990,Z1200,Z1200⟩,Z1844,Z2488⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u28 Z1390 28),Z4062,(R u28 Z1390 28),(R u28 Z1390 28)⟩,(R u71 Z2004 71),Z2674⟩,⟨⟨Z872,Z3787,Z872,Z872⟩,⟨Z1532,(R Z4153 u53 53),Z1532,Z1532⟩,Z2198,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3813,Z880,Z880⟩,⟨Z1537,(R Z4158 u53 53),Z1537,Z1537⟩,Z2217⟩,⟨⟨(R u71 Z309 71),(R u121 Z3039 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z3922,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1721,(R u112 Z2359 112)⟩,⟨⟨(R u27 Z493 27),Z3333,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1212,Z3995,Z1212,Z1212⟩,Z1850,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z679 70),Z3621,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u28 Z1395 28),Z4081,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2033 u48 48),Z2679⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2840,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z913 27),Z3839,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1570,(R u112 Z2260 112)⟩,⟨⟨(R u1 Z370 1),(R u128 Z3199 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z3941,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2394⟩,⟨⟨Z564,Z3385,Z564,Z564⟩,⟨(R u121 Z1252 121),Z4013,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),Z2560⟩,⟨⟨(R u71 Z729 71),Z3658,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1462,Z4099,Z1462,Z1462⟩,(R u57 Z2076 57),Z2695⟩⟩,⟨⟨⟨Z161,(R (R Z2881 u52 52) u64 64),Z161,Z161⟩,⟨(R u28 Z962 28),Z3876,(R u28 Z962 28),(R u28 Z962 28)⟩,(R u128 Z1629 128),(R Z2299 u61 61)⟩,⟨⟨Z417,Z3255,Z417,Z417⟩,⟨Z1132,Z3959,Z1132,Z1132⟩,Z1784,(R u112 Z2418 112)⟩,⟨⟨(R Z601 u5 5),Z3472,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1318 u92 92) u122 122),Z4031,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u70 Z1941 70),(R Z2592 u122 122)⟩,⟨⟨Z792,Z3716,Z792,Z792⟩,⟨Z1491,Z4117,Z1491,Z1491⟩,Z2122,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2926 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1006,Z3904,Z1006,Z1006⟩,(R u65 Z1681 65),(R Z2326 u125 125)⟩,⟨⟨Z457,(R u128 (R u112 Z3304 112) 128),Z457,Z457⟩,⟨Z1176,Z3977,Z1176,Z1176⟩,Z1827,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u6 Z635 6),Z3564,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u28 (R u27 Z1379 27) 28),Z4050,(R u28 (R u27 Z1379 27) 28),(R u28 (R u27 Z1379 27) 28)⟩,(R u7 Z1977 7),Z2629⟩,⟨⟨(R u65 Z834 65),Z3763,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1518,(R Z4135 u53 53),Z1518,Z1518⟩,(R Z2167 u122 122),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2815,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3823,Z889,Z889⟩,⟨Z1544,Z4162,Z1544,Z1544⟩,Z2221⟩,⟨⟨(R u71 Z313 71),(R u128 Z3083 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z3928,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1727,Z2363⟩,⟨⟨Z507,Z3341,Z507,Z507⟩,⟨Z1216,Z4001,Z1216,Z1216⟩,(R (R Z1876 u5 5) u53 53),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z697 7),Z3632,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1440,Z4086,Z1440,Z1440⟩,(R u112 Z2042 112),Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2846,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3858,Z928,Z928⟩,(R Z1582 u91 91),Z2264⟩,⟨⟨(R u1 Z385 1),Z3231,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z3945,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2399⟩,⟨⟨(R Z576 u92 92),Z3401,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1269,Z4018,Z1269,Z1269⟩,(R u6 Z1912 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z739,Z3665,Z739,Z739⟩,⟨Z1471,Z4103,Z1471,Z1471⟩,(R u57 Z2083 57),Z2699⟩⟩,⟨⟨⟨Z189,(R u128 Z2887 128),Z189,Z189⟩,⟨Z984,Z3881,Z984,Z984⟩,(R u1 Z1647 1),Z2303⟩,⟨⟨Z428,(R u128 Z3291 128),Z428,Z428⟩,⟨(R u71 Z1146 71),Z3965,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1795,Z2422⟩,⟨⟨Z610,Z3495,Z610,Z610⟩,⟨(R u28 (R u27 Z1324 27) 28),Z4036,(R u28 (R u27 Z1324 27) 28),(R u28 (R u27 Z1324 27) 28)⟩,(R u70 Z1950 70),Z2607⟩,⟨⟨(R u1 Z802 1),Z3722,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1499,Z4121,Z1499,Z1499⟩,(R (R Z2140 u44 44) u58 58),Z2764⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2936 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3908,Z1034,Z1034⟩,Z1687,Z2334⟩,⟨⟨Z466,(R u128 (R u112 Z3309 112) 128),Z466,Z466⟩,⟨Z1189,Z3981,Z1189,Z1189⟩,Z1833,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u6 Z650 6),Z3575,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u28 (R u27 Z1383 27) 28),Z4054,(R u28 (R u27 Z1383 27) 28),(R u28 (R u27 Z1383 27) 28)⟩,(R u71 Z1993 71),Z2640⟩,⟨⟨Z845,Z3776,Z845,Z845⟩,⟨Z1523,Z4139,Z1523,Z1523⟩,Z2181,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2832 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3827,Z896,Z896⟩,⟨Z1549,Z4166,Z1549,Z1549⟩,Z2252⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3102 u92 92) u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z3932,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R u112 Z2368 112)⟩,⟨⟨(R Z525 u91 91),Z3372,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1226 57),(R Z4005 u53 53),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z704 7),Z3642,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1452 u61 61),Z4090,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u112 Z2051 112),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2853,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3862,Z947,Z947⟩,Z1587,(R u112 Z2268 112)⟩,⟨⟨(R u65 Z399 65),(R (R Z3235 u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z3951,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,(R u112 Z2409 112)⟩,⟨⟨Z580,Z3417,Z580,Z580⟩,⟨(R u28 Z1280 28),Z4022,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u6 Z1920 6),Z2573⟩,⟨⟨Z771,Z3691,Z771,Z771⟩,⟨(R Z1479 u125 125),(R Z4108 u53 53),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2100 121),Z2736⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z2896 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,Z3885,Z993,Z993⟩,(R u1 Z1656 1),Z2309⟩,⟨⟨Z440,(R u128 (R u112 Z3296 112) 128),Z440,Z440⟩,⟨(R u71 Z1153 71),(R Z3969 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2434⟩,⟨⟨Z618,Z3521,Z618,Z618⟩,⟨(R u28 (R u27 Z1330 27) 28),Z4041,(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,(R u7 Z1962 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z809 1),Z3739,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1509,Z4126,Z1509,Z1509⟩,Z2145,Z2768⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2943 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3914,Z1041,Z1041⟩,Z1701,Z2339⟩,⟨⟨Z473,Z3318,Z473,Z473⟩,⟨Z1194,Z3987,Z1194,Z1194⟩,Z1839,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u70 Z664 70),Z3593,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u28 Z1387 28),Z4059,(R u28 Z1387 28),(R u28 Z1387 28)⟩,(R u71 Z2000 71),Z2644⟩,⟨⟨Z863,Z3783,Z863,Z863⟩,⟨Z1529,Z4150,Z1529,Z1529⟩,(R (R Z2194 u44 44) u59 59),Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2836,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z903 27),Z3831,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1562,(R u112 Z2256 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3936,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2374⟩,⟨⟨(R Z549 u44 44),Z3378,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1234 57),Z4009,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,Z2541⟩,⟨⟨(R u71 Z720 71),Z3652,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,Z4095,Z1456,Z1456⟩,(R u57 Z2067 57),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2857,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3868,Z951,Z951⟩,Z1621,Z2280⟩,⟨⟨(R u65 Z408 65),(R u128 Z3244 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),Z3955,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,(R u112 Z2413 112)⟩,⟨⟨Z590,Z3443,Z590,Z590⟩,⟨Z1300,(R Z4027 u53 53),Z1300,Z1300⟩,(R u6 Z1925 6),Z2586⟩,⟨⟨(R u112 Z778 112),Z3710,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1485,Z4112,Z1485,Z1485⟩,(R u121 Z2107 121),Z2745⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z2902 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1001 u92 92),Z3900,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨Z450,(R u128 (R u112 Z3300 112) 128),Z450,Z450⟩,⟨Z1163,Z3973,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2466 112)⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4045,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1971 7),Z2625⟩,⟨⟨(R u65 Z826 65),Z3749,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1513,Z4130,Z1513,Z1513⟩,Z2161,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z3027 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3918,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R Z2353 u48 48)⟩,⟨⟨Z481,Z3325,Z481,Z481⟩,⟨Z1202,Z3991,Z1202,Z1202⟩,Z1846,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z673 70),Z3603,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u28 Z1391 28),Z4077,(R u28 Z1391 28),(R u28 Z1391 28)⟩,Z2005,Z2675⟩,⟨⟨Z873,Z3789,Z873,Z873⟩,⟨Z1533,Z4154,Z1533,Z1533⟩,Z2201,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2812,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3816,Z882,Z882⟩,⟨Z1538,(R Z4159 u53 53),Z1538,Z1538⟩,Z2218⟩,⟨⟨(R u71 Z310 71),(R Z3050 u91 91),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3925,Z1057,Z1057⟩,Z1722,Z2360⟩,⟨⟨Z496,Z3335,Z496,Z496⟩,⟨Z1213,Z3996,Z1213,Z1213⟩,Z1851,(R Z2511 u53 53)⟩,⟨⟨Z682,Z3623,Z682,Z682⟩,⟨Z1428,Z4083,Z1428,Z1428⟩,(R Z2035 u48 48),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2843,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z916 27),Z3840,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1575,(R u112 Z2261 112)⟩,⟨⟨(R u1 Z373 1),(R u128 Z3200 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z3942,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,Z2395⟩,⟨⟨Z568,Z3386,Z568,Z568⟩,⟨(R u121 Z1260 121),Z4014,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z730 71),Z3660,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1465,Z4100,Z1465,Z1465⟩,(R u57 Z2078 57),Z2696⟩⟩,⟨⟨⟨Z162,(R Z2883 u64 64),Z162,Z162⟩,⟨Z978,Z3877,Z978,Z978⟩,(R Z1634 u92 92),(R Z2300 u61 61)⟩,⟨⟨Z421,Z3256,Z421,Z421⟩,⟨(R u71 Z1139 71),Z3960,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,Z2419⟩,⟨⟨(R Z602 u5 5),Z3488,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1319 u92 92) u122 122),Z4032,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,(R u70 Z1944 70),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1494,(R Z4118 u53 53),Z1494,Z1494⟩,Z2124,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2927 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1015,Z3905,Z1015,Z1015⟩,(R u65 Z1682 65),(R Z2327 u125 125)⟩,⟨⟨Z459,(R u128 (R u112 Z3306 112) 128),Z459,Z459⟩,⟨Z1178,Z3978,Z1178,Z1178⟩,Z1828,(R u112 Z2472 112)⟩,⟨⟨(R u6 Z638 6),Z3566,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u28 (R u27 Z1380 27) 28),Z4051,(R u28 (R u27 Z1380 27) 28),(R u28 (R u27 Z1380 27) 28)⟩,(R u7 Z1978 7),Z2630⟩,⟨⟨(R u65 Z835 65),Z3769,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1519,Z4136,Z1519,Z1519⟩,(R Z2168 u122 122),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3824,Z892,Z892⟩,⟨(R u27 Z1545 27),Z4163,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2222⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3084 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),(R Z3929 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1730,Z2365⟩,⟨⟨Z513,Z3351,Z513,Z513⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4002,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1879,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z700 7),Z3633,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1449,Z4087,Z1449,Z1449⟩,Z2043,Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2847,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z931,Z3859,Z931,Z931⟩,(R Z1583 u91 91),Z2265⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z3946,Z1105,Z1105⟩,Z1763,Z2401⟩,⟨⟨(R Z577 u92 92),Z3407,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1274,Z4019,Z1274,Z1274⟩,(R u6 Z1914 6),Z2568⟩,⟨⟨(R Z761 u48 48),Z3670,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R Z1476 u125 125),Z4104,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2093 121),Z2727⟩⟩,⟨⟨⟨Z190,(R u128 Z2890 128),Z190,Z190⟩,⟨Z987,Z3882,Z987,Z987⟩,(R u1 Z1649 1),Z2304⟩,⟨⟨Z431,(R u128 Z3292 128),Z431,Z431⟩,⟨(R u71 Z1148 71),Z3966,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1796,Z2424⟩,⟨⟨Z612,Z3501,Z612,Z612⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4037,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,(R u70 Z1951 70),Z2610⟩,⟨⟨(R u1 Z804 1),Z3733,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1500,Z4122,Z1500,Z1500⟩,(R (R Z2141 u44 44) u58 58),Z2765⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2937 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3911,Z1035,Z1035⟩,Z1693,Z2335⟩,⟨⟨Z468,(R u128 (R u112 Z3310 112) 128),Z468,Z468⟩,⟨Z1190,Z3982,Z1190,Z1190⟩,Z1835,(R u112 Z2476 112)⟩,⟨⟨(R u6 Z651 6),Z3579,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u28 (R u27 Z1384 27) 28),Z4056,(R u28 (R u27 Z1384 27) 28),(R u28 (R u27 Z1384 27) 28)⟩,(R u71 Z1994 71),Z2641⟩,⟨⟨Z854,Z3778,Z854,Z854⟩,⟨Z1525,Z4147,Z1525,Z1525⟩,Z2183,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3828,Z897,Z897⟩,⟨Z1550,Z4167,Z1550,Z1550⟩,Z2253⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3158,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z3933,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1741,(R u112 Z2369 112)⟩,⟨⟨(R Z526 u91 91),Z3373,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4006 u53 53),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1884,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z706 7),Z3644,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1453 u61 61),Z4091,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u112 Z2054 112),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z948 u91 91),Z3863,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1589,Z2269⟩,⟨⟨(R u65 Z402 65),(R (R Z3236 u59 59) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z3952,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,(R u112 Z2410 112)⟩,⟨⟨Z584,Z3424,Z584,Z584⟩,⟨(R u28 Z1281 28),Z4023,(R u28 Z1281 28),(R u28 Z1281 28)⟩,(R u6 Z1921 6),Z2579⟩,⟨⟨(R u112 Z772 112),Z3696,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R Z1480 u125 125),Z4109,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2102 121),Z2738⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2898,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z3886,Z996,Z996⟩,(R u1 Z1659 1),Z2311⟩,⟨⟨Z442,(R u128 Z3297 128),Z442,Z442⟩,⟨(R u71 Z1155 71),(R Z3970 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,(R u112 Z2463 112)⟩,⟨⟨Z619,Z3524,Z619,Z619⟩,⟨(R u27 Z1333 27),Z4042,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1965 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z811 1),Z3742,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1510,(R Z4127 u53 53),Z1510,Z1510⟩,Z2154,Z2770⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2944 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z3915,Z1043,Z1043⟩,Z1704,Z2346⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨Z1196,Z3988,Z1196,Z1196⟩,Z1840,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u70 Z667 70),Z3595,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u28 Z1388 28),Z4060,(R u28 Z1388 28),(R u28 Z1388 28)⟩,(R u71 Z2002 71),Z2645⟩,⟨⟨Z866,Z3784,Z866,Z866⟩,⟨Z1530,Z4151,Z1530,Z1530⟩,(R (R Z2195 u44 44) u59 59),Z2800⟩⟩⟩,⟨⟨⟨⟨Z35,Z2837,Z35,Z35⟩,⟨Z905,Z3833,Z905,Z905⟩,Z1563,Z2257⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z3937,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,Z2380⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨(R u57 Z1235 57),Z4010,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,Z2547⟩,⟨⟨(R u71 Z723 71),Z3653,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1457,Z4096,Z1457,Z1457⟩,(R u57 Z2070 57),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3873,Z952,Z952⟩,(R u128 Z1622 128),Z2283⟩,⟨⟨(R u65 Z409 65),(R u128 Z3245 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1127 7),Z3956,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,(R u112 Z2414 112)⟩,⟨⟨Z592,Z3445,Z592,Z592⟩,⟨Z1303,Z4028,Z1303,Z1303⟩,(R u70 Z1935 70),(R Z2588 u122 122)⟩,⟨⟨(R u112 Z781 112),Z3712,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1487,Z4113,Z1487,Z1487⟩,(R u121 Z2109 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z2903 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1002 u92 92),Z3901,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u65 Z1675 65),Z2320⟩,⟨⟨Z451,(R u128 Z3301 128),Z451,Z451⟩,⟨Z1168,Z3974,Z1168,Z1168⟩,(R (R Z1824 u44 44) u52 52),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R Z628 u69 69),Z3550,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u28 (R u27 Z1376 27) 28),Z4046,(R u28 (R u27 Z1376 27) 28),(R u28 (R u27 Z1376 27) 28)⟩,(R u7 Z1973 7),Z2626⟩,⟨⟨(R u65 Z828 65),Z3752,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1514,Z4131,Z1514,Z1514⟩,(R Z2164 u122 122),Z2780⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z3028 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3919,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,(R u112 Z2356 112)⟩,⟨⟨(R u27 Z484 27),Z3327,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1204,Z3992,Z1204,Z1204⟩,Z1847,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3613,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u28 Z1392 28),Z4078,(R u28 Z1392 28),(R u28 Z1392 28)⟩,Z2011,Z2676⟩,⟨⟨Z875,Z3791,Z875,Z875⟩,⟨Z1534,Z4155,Z1534,Z1534⟩,Z2205,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3817,Z884,Z884⟩,⟨(R u27 Z1541 27),(R Z4160 u53 53),(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2219⟩,⟨⟨(R u71 Z311 71),Z3052,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3926,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,Z2361⟩,⟨⟨Z501,Z3337,Z501,Z501⟩,⟨Z1214,Z3997,Z1214,Z1214⟩,Z1852,(R u121 Z2516 121)⟩,⟨⟨Z686,Z3627,Z686,Z686⟩,⟨Z1431,Z4084,Z1431,Z1431⟩,Z2038,Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2844,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z3841,Z921,Z921⟩,Z1576,(R u112 Z2262 112)⟩,⟨⟨(R u1 Z376 1),(R (R Z3209 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z3943,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2396⟩,⟨⟨(R Z574 u92 92),Z3388,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u121 Z1261 121),Z4015,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3661,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1466,Z4101,Z1466,Z1466⟩,(R u57 Z2080 57),Z2697⟩⟩,⟨⟨⟨Z187,(R (R Z2884 u52 52) u64 64),Z187,Z187⟩,⟨Z981,Z3879,Z981,Z981⟩,Z1640,(R Z2301 u61 61)⟩,⟨⟨Z425,Z3257,Z425,Z425⟩,⟨(R u71 Z1142 71),Z3961,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2420⟩,⟨⟨(R Z604 u5 5),Z3489,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1320 u122 122),Z4034,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1947 70),Z2594⟩,⟨⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1496,Z4119,Z1496,Z1496⟩,Z2135,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2928 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3906,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1684 65),(R Z2328 u125 125)⟩,⟨⟨Z460,(R u128 (R u112 Z3307 112) 128),Z460,Z460⟩,⟨Z1181,Z3979,Z1181,Z1181⟩,Z1831,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R u6 Z641 6),Z3570,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u28 (R u27 Z1381 27) 28),Z4052,(R u28 (R u27 Z1381 27) 28),(R u28 (R u27 Z1381 27) 28)⟩,(R u71 Z1988 71),Z2637⟩,⟨⟨(R u65 Z837 65),Z3774,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1520,Z4137,Z1520,Z1520⟩,(R Z2169 u122 122),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3825,Z894,Z894⟩,⟨(R u27 Z1546 27),Z4164,(R u27 Z1546 27),(R u27 Z1546 27)⟩,(R u112 Z2250 112)⟩,⟨⟨Z315,Z3086,Z315,Z315⟩,⟨(R u6 Z1069 6),(R Z3930 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1731,(R u112 Z2366 112)⟩,⟨⟨(R Z521 u91 91),Z3352,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1223 57),Z4003,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1450 u61 61),Z4088,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u112 Z2045 112),Z2685⟩⟩,⟨⟨⟨Z88,Z2849,Z88,Z88⟩,⟨Z937,Z3860,Z937,Z937⟩,(R Z1585 u91 91),(R u112 Z2266 112)⟩,⟨⟨Z391,(R (R (R Z3233 u59 59) u61 61) u64 64),Z391,Z391⟩,⟨Z1110,Z3947,Z1110,Z1110⟩,Z1768,(R Z2404 u48 48)⟩,⟨⟨(R Z578 u92 92),Z3410,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨Z1275,Z4020,Z1275,Z1275⟩,(R u6 Z1915 6),Z2570⟩,⟨⟨Z768,Z3689,Z768,Z768⟩,⟨(R Z1477 u125 125),Z4106,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2096 121),Z2729⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2891,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z989,Z3883,Z989,Z989⟩,(R u1 Z1653 1),Z2306⟩,⟨⟨Z434,(R u128 (R u112 Z3293 112) 128),Z434,Z434⟩,⟨(R u71 Z1150 71),Z3967,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1797,Z2425⟩,⟨⟨Z613,Z3517,Z613,Z613⟩,⟨(R u28 (R u27 Z1327 27) 28),Z4038,(R u28 (R u27 Z1327 27) 28),(R u28 (R u27 Z1327 27) 28)⟩,Z1952,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u1 Z806 1),Z3735,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1502,Z4123,Z1502,Z1502⟩,(R Z2142 u58 58),Z2766⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2938 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3912,Z1037,Z1037⟩,Z1695,Z2336⟩,⟨⟨Z469,(R u128 Z3312 128),Z469,Z469⟩,⟨Z1191,Z3983,Z1191,Z1191⟩,Z1836,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u6 Z653 6),Z3589,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u28 (R u27 Z1385 27) 28),Z4057,(R u28 (R u27 Z1385 27) 28),(R u28 (R u27 Z1385 27) 28)⟩,(R u71 Z1997 71),Z2642⟩,⟨⟨Z858,Z3780,Z858,Z858⟩,⟨Z1526,(R Z4148 u53 53),Z1526,Z1526⟩,(R (R Z2191 u44 44) u59 59),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2834,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3829,Z898,Z898⟩,(R u27 Z1552 27),(R u112 Z2254 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3178,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z3934,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,(R u112 Z2371 112)⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4007,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1886,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1454 u61 61),Z4092,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2060,Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2855,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u91 91),Z3864,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1611 u64 64),Z2273⟩,⟨⟨(R u65 Z403 65),(R (R Z3237 u59 59) u61 61),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),Z3953,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,(R u112 Z2411 112)⟩,⟨⟨Z586,Z3439,Z586,Z586⟩,⟨Z1286,Z4025,Z1286,Z1286⟩,(R u6 Z1923 6),Z2580⟩,⟨⟨(R u112 Z775 112),Z3707,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1481,Z4110,Z1481,Z1481⟩,(R u121 Z2104 121),Z2739⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z2899 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z998 u92 92),Z3896,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1661,Z2313⟩,⟨⟨Z443,(R u128 (R u112 Z3298 112) 128),Z443,Z443⟩,⟨(R u71 Z1156 71),Z3971,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1820 u44 44) u52 52),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z622,Z3543,Z622,Z622⟩,⟨(R u27 Z1334 27),(R Z4043 u53 53),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u7 Z1967 7),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3743,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1511,Z4128,Z1511,Z1511⟩,Z2156,Z2771⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z3916,Z1045,Z1045⟩,Z1705,Z2348⟩,⟨⟨Z478,Z3320,Z478,Z478⟩,⟨Z1198,Z3989,Z1198,Z1198⟩,Z1841,(R u112 Z2483 112)⟩,⟨⟨(R u70 Z668 70),Z3596,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u28 Z1389 28),Z4061,(R u28 Z1389 28),(R u28 Z1389 28)⟩,(R u71 Z2003 71),Z2646⟩,⟨⟨Z868,Z3786,Z868,Z868⟩,⟨Z1531,Z4152,Z1531,Z1531⟩,(R Z2196 u59 59),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2838,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z907 27),Z3835,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1564,Z2258⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z3938,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2382⟩,⟨⟨Z555,Z3382,Z555,Z555⟩,⟨(R u121 Z1249 121),Z4011,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,Z2548⟩,⟨⟨(R u71 Z726 71),Z3654,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1459,(R Z4097 u53 53),Z1459,Z1459⟩,(R u57 Z2072 57),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z953 28),Z3874,(R u28 Z953 28),(R u28 Z953 28)⟩,(R u128 Z1623 128),Z2289⟩,⟨⟨(R u65 Z411 65),(R u128 Z3246 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1129 7),Z3957,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,(R u112 Z2415 112)⟩,⟨⟨Z596,Z3446,Z596,Z596⟩,⟨Z1312,Z4029,Z1312,Z1312⟩,(R u70 Z1938 70),(R Z2589 u122 122)⟩,⟨⟨(R u112 Z784 112),Z3713,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1488,Z4114,Z1488,Z1488⟩,Z2112,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2904,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1003 u92 92),Z3902,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u65 Z1676 65),(R Z2323 u125 125)⟩,⟨⟨Z453,(R u128 (R u112 Z3302 112) 128),Z453,Z453⟩,⟨Z1170,Z3975,Z1170,Z1170⟩,(R (R Z1825 u44 44) u52 52),(R u112 Z2468 112)⟩,⟨⟨(R Z631 u69 69),Z3551,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u28 (R u27 Z1377 27) 28),Z4047,(R u28 (R u27 Z1377 27) 28),(R u28 (R u27 Z1377 27) 28)⟩,(R u7 Z1974 7),Z2627⟩,⟨⟨(R u65 Z830 65),Z3756,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1516,Z4133,Z1516,Z1516⟩,Z2165,Z2782⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z3036 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3920,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1716,(R u112 Z2357 112)⟩,⟨⟨Z487,Z3328,Z487,Z487⟩,⟨Z1207,Z3993,Z1207,Z1207⟩,Z1848,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3619,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u28 Z1393 28),Z4079,(R u28 Z1393 28),(R u28 Z1393 28)⟩,Z2017,Z2677⟩,⟨⟨Z876,Z3792,Z876,Z876⟩,⟨(R u27 Z1535 27),Z4156,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2209,Z2805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
