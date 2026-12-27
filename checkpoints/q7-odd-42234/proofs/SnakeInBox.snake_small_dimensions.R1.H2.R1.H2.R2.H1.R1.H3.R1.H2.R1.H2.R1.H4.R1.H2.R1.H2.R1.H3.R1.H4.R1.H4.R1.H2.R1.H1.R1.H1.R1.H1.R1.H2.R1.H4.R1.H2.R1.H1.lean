import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2464240 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13429734148748914294828) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 12885991488) (lf 2617548835) (lf 2617548835)) (lf 103366643761306) (lf 6107619411)) (node (node (lf 647199) (lf 8892402629997261095088) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 12886089792) (lf 22542605918217) (lf 22542605918217)) (lf 9371806279240076607646) (lf 549490837693284426)) (node (node (lf 118209782161559) (lf 1157564758855909600) (lf 118209782161559) (lf 118209782161559)) (node (lf 15906349229) (lf 125356540198966) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 53332622835744)) (node (node (lf 4093911069) (lf 3309873) (lf 4093911069) (lf 4093911069)) (lf 34638307680279) (lf 1679437) (lf 1071984270166769830))) (node (node (node (lf 1089541) (lf 69826438291503) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 16644087928) (lf 55528357404707) (lf 55528357404707)) (lf 106115557138605) (lf 423386749323591702)) (node (node (lf 401425) (lf 17249018089) (lf 401425) (lf 401425)) (node (lf 97318121824393) (lf 16644186232) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744817) (lf 123160135155868)) (node (node (lf 2066179465188917542920) (lf 3211529) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 11745452199) (lf 117660629778496) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 141302345474209)) (node (node (lf 2214846487) (lf 3342661) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 1695823) (lf 62129454227497))) (node (node (node (lf 1368199) (lf 17114718415) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 12483354682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956063) (lf 53332287348809)) (node (node (lf 10134659219) (lf 999484) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 7969714099905612644488) (lf 3195157) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 91882494582086001678942224) (lf 119861129461846) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 16040714443) (lf 136904835915945))) (node (node (node (lf 630829) (lf 132507192107217) (lf 630829) (lf 630829)) (node (lf 100616656707747) (lf 16107233392) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 123709622509769)) (node (node (lf 1237015) (lf 140754603065566) (lf 1237015) (lf 1237015)) (node (lf 7315234859) (lf 12886376512) (lf 7315234859) (lf 7315234859)) (lf 5167980613) (lf 122610245099727)) (node (node (lf 120407194837147) (lf 3326241) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 88521357631641) (lf 1106053) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405299277976) (lf 114912858317001) (lf 16040960171)))) (node (node (node (node (lf 548899) (lf 15906676941) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 14362386518) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 6107586579)) (node (node (lf 1433745) (lf 1007715) (lf 1433745) (lf 1433745)) (node (lf 31339370061861) (lf 14362484822) (lf 31339370061861) (lf 31339370061861)) (lf 35738222010401) (lf 122610379350219)) (node (node (lf 118209782210711) (lf 1157561459784024256) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719399) (lf 139650191573046) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 123710025212113)) (node (node (lf 10537361557) (lf 3178809) (lf 10537361557) (lf 10537361557)) (lf 279253966913945622) (lf 7315497029) (lf 1908841))) (node (node (node (lf 565253) (lf 16175194343) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 1187847) (lf 95119098552483) (lf 95119098552483)) (lf 864795044787617948) (lf 119311441649815)) (node (node (lf 1450129) (lf 16712016057) (lf 1450129) (lf 1450129)) (node (lf 128104984289445) (lf 12080840728) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 53332690034775)) (node (node (lf 3246879176145877762056) (lf 3195149) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (lf 8486430125394151096454) (lf 8302034753247350751392)) (node (node (lf 4228112411) (lf 3260743) (lf 4228112411) (lf 4228112411)) (lf 31339772715033) (lf 5302214727) (lf 66528037642313))) (node (node (node (lf 79790579942186610048679940) (lf 9372026984762097385646) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 13422878792) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 48934106505241)) (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 11745468587) (lf 105564391079976) (lf 11745468587) (lf 11745468587)) (lf 5033746499) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161560200) (lf 3162391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849709) (lf 131955757547606) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3309933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 8781650092566125297862) (lf 132506789388457))) (node (node (node (lf 1679505) (lf 141303419363537) (lf 1679505) (lf 1679505)) (node (lf 127005875314855) (lf 17046757502) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 119311441666201)) (node (node (lf 47830836387863) (lf 1153061708313116862) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009381) (lf 15033860192) (lf 4094009381) (lf 4094009381)) (lf 97926681079912863791333380) (lf 140202699612319)) (node (node (lf 102815008776339) (lf 3309861) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 1486237360290627659) (lf 61029808365607)) (node (node (lf 123705863954585) (lf 1187973) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487963) (lf 123709085556937) (lf 15973843114)))) (node (node (node (node (lf 1597573) (lf 1080994217999302828) (lf 1597573) (lf 1597573)) (node (lf 3615787041520735256611) (lf 15033475168) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4362575917) (lf 48384015106068)) (node (node (lf 1695879) (lf 811059) (lf 1695879) (lf 1695879)) (node (lf 3837174991453258285064) (lf 15033573472) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666468384) (lf 122060556427466)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (lf 98531217821735768159698950) (lf 141302345490641)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (lf 105015777091735) (lf 15906480331) (lf 57731273498665))) (node (node (node (lf 1613957) (lf 140203907735783) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244535) (lf 118761685827734)) (node (node (lf 1812111379) (lf 1007707) (lf 1812111379) (lf 1812111379)) (node (lf 128105521225897) (lf 109961363914776) (lf 128105521225897) (lf 128105521225897)) (lf 141300197630113) (lf 53332690001999)) (node (node (lf 119307280507029) (lf 3326221) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737416622121) (lf 117661166649416) (lf 35737416622121) (lf 35737416622121)) (lf 1646665) (lf 9445746396616225063072)) (node (node (lf 6375858207) (lf 3342667) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 7449731143) (lf 132506789404901))) (node (node (node (lf 6198790635083801870468) (lf 62129856716849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540153895) (lf 14630838362) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 6510288921)) (node (node (lf 10182728842672787832836) (lf 69827176546398) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 32437673615379) (lf 3162395) (lf 32437673615379) (lf 32437673615379)) (node (lf 106114751766697) (lf 125358956118106) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 486445941139210276)) (node (node (lf 53330676293663) (lf 3285391) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184565) (lf 62128917192783) (lf 132506789159081))) (node (node (node (lf 1417373) (lf 141303419347153) (lf 1417373) (lf 1417373)) (node (lf 127005875364007) (lf 11275477032) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 136904298930329)) (node (node (lf 84022336846697872777953286) (lf 141304358969537) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11611234469) (lf 16644472952) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 837756402579759250) (lf 3309863) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 120410282221763) (lf 495453140528414758)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 4501275802401721630746) (lf 8265082710607389065360) (lf 1941613)))) (node (node (node (node (lf 1335443) (lf 62129856897071) (lf 1335443) (lf 1335443)) (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187757) (lf 52232641470487)) (node (node (lf 927837191354318982) (lf 2039989) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716168335525) (lf 15436226662) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 18143619768329) (lf 3293443) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 141302345474265)) (node (node (lf 14832607389) (lf 3350935) (lf 14832607389) (lf 14832607389)) (lf 104465954168982) (lf 14832738501) (lf 66527500754985))) (node (node (node (lf 319495) (lf 140203907735727) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 1474695) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 6510288983)) (node (node (lf 3422740499) (lf 8255135803) (lf 3422740499) (lf 3422740499)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 119307817394325) (lf 3260687) (lf 119307817394325) (lf 119307817394325)) (node (lf 62125695672361) (lf 126457259802696) (lf 62125695672361) (lf 62125695672361)) (lf 3837319128084159971336) (lf 6913024067)) (node (node (lf 12819112095) (lf 3342673) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 14966989007) (lf 136905372803303))) (node (node (node (lf 368657) (lf 508967238012370992) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 15301927012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405487) (lf 66526963769417)) (node (node (lf 99516339658901) (lf 141304358887647) (lf 99516339658901) (lf 99516339658901)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 4899512387) (lf 140202833862871)) (node (node (lf 10404368998033204142098) (lf 3178785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084346957107568115856) (lf 139652607492186) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 15638241445)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (lf 136902151184537) (lf 62128917192777) (lf 9150634525732254580904))) (node (node (node (lf 253969) (lf 141303419314353) (lf 253969) (lf 253969)) (node (lf 8486322024707362447494) (lf 12215001142) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548590) (lf 1117012018962432152)) (node (node (lf 100615582834835) (lf 141303956250849) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685025453) (lf 109963377180726) (lf 12685025453) (lf 12685025453)) (lf 1026932878448541828) (lf 53332690018385)) (node (node (lf 2214830107) (lf 3309867) (lf 2214830107) (lf 2214830107)) (lf 1499191) (lf 13893198019) (lf 128108608413863)) (node (node (lf 8265006124671624773776) (lf 12214902838) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911211163) (lf 712787) (lf 7584194637))))) (node (node (node (node (node (lf 548869) (lf 16175177957) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 13422362629) (lf 2885984291) (lf 2885984291)) (lf 104466155389082) (lf 5839151171)) (node (node (lf 647215) (lf 9445818464107209818288) (lf 647215) (lf 647215)) (node (lf 26940786663433) (lf 13422362641) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 549490837693284378)) (node (node (lf 100615985488019) (lf 1157564758855909568) (lf 100615985488019) (lf 100615985488019)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 436900846807679008)) (node (node (lf 4093878293) (lf 3162419) (lf 4093878293) (lf 4093878293)) (lf 30239992635415) (lf 7315497035) (lf 127558852591782))) (node (node (node (lf 73733) (lf 13503521126143398363182) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 17046683653) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 396364601467912214)) (node (node (lf 663569) (lf 17249018073) (lf 663569) (lf 663569)) (node (lf 128104984289447) (lf 17046683665) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 121510666272924)) (node (node (lf 3246879176145877778452) (lf 3227913) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12819226795) (lf 119859653066816) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 123709622460577)) (node (node (lf 4228128799) (lf 3162439) (lf 4228128799) (lf 4228128799)) (lf 35737953558569) (lf 5436465223) (lf 66527500738633))) (node (node (node (lf 1630343) (lf 17114718383) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 12885426183) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 34638576148527) (lf 66526963769431)) (node (node (lf 10403094675) (lf 8188166204) (lf 10403094675) (lf 10403094675)) (node (lf 1342097980676988962) (lf 12080971816) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 7969822190145161576596) (lf 3227925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 91882494649641645491191824) (lf 123159664394326) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311039013063) (lf 55531981545509)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 14966972615) (lf 128108608430249))) (node (node (node (lf 9887797121271134814212) (lf 141303419363561) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 16643981319) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117047) (lf 136904298930391)) (node (node (lf 30238247673875) (lf 140754603065534) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288703013) (lf 13423247432) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 102814874558611) (lf 3178789) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691405347) (lf 139653010145376) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 1892455)) (node (node (lf 106113677910173) (lf 139269) (lf 106113677910173) (lf 106113677910173)) (lf 1531963) (lf 123709085573321) (lf 15906463915)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906676909) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 14630469637) (lf 3422871587) (lf 3422871587)) (lf 4362575931) (lf 5570600981)) (node (node (lf 1695889) (lf 1007699) (lf 1695889) (lf 1695889)) (node (lf 26940786647049) (lf 14630469649) (lf 26940786647049) (lf 26940786647049)) (lf 35738221944865) (lf 122610379350171)) (node (node (lf 6715326495144419672198) (lf 3162371) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 12684861595) (lf 3211577) (lf 12684861595) (lf 12684861595)) (lf 252231819058266134) (lf 14027432139) (lf 62129454243941))) (node (node (node (lf 1122437) (lf 17114734831) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 851282596235411612) (lf 122609976533143)) (node (node (lf 1712273) (lf 16711884985) (lf 1712273) (lf 1712273)) (node (lf 128105521160357) (lf 100065759117336) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 88520954929301) (lf 3244301) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 131954281152576) (lf 16040583343) (lf 16040583343)) (lf 8486466154191170060422) (lf 9445746397716005191840)) (node (node (lf 6375596059) (lf 3342663) (lf 6375596059) (lf 6375596059)) (lf 66524279136297) (lf 6375989323) (lf 66528037642281))) (node (node (node (lf 79791760533807327459983364) (lf 1974385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613411) (lf 14362001415) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 66526426882073)) (node (node (lf 1677893651) (lf 69827243663423) (lf 1677893651) (lf 1677893651)) (node (lf 102815948431523) (lf 109962437656616) (lf 102815948431523) (lf 102815948431523)) (lf 5570617411) (lf 105785658228184424664121374)) (node (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 136353804124246) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125705) (lf 486445941139456068)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 1712209) (lf 128108474212521))) (node (node (node (lf 1286277) (lf 141303419347177) (lf 1286277) (lf 1286277)) (node (lf 100617059360931) (lf 10200743953) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 136903762043033)) (node (node (lf 47832447000599) (lf 140203706269886) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315234853) (lf 15302295652) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 140202699579599)) (node (node (lf 120407194820755) (lf 3326245) (lf 120407194820755) (lf 120407194820755)) (node (lf 11289668611578869858322) (lf 139653278580836) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 113813212455107) (lf 56631493189671)) (node (node (lf 123708011454623) (lf 10200743941) (lf 123708011454623) (lf 123708011454623)) (lf 4501284810151336230954) (lf 132505178579145) (lf 130857723052202)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 15301640197) (lf 11208532131) (lf 11208532131)) (lf 4362575901) (lf 5503483924)) (node (node (lf 1433759) (lf 679987) (lf 1433759) (lf 1433759)) (node (lf 3837174995301750325256) (lf 15301640209) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064398032928) (lf 122060556427418)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 4228243495) (lf 123157785346106) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 123710025113761)) (node (node (lf 14832378013) (lf 3162431) (lf 14832378013) (lf 14832378013)) (lf 101717107859607) (lf 14027432133) (lf 66528037642343))) (node (node (node (lf 1105927) (lf 132507192058063) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244527) (lf 999917878962077846)) (node (node (lf 3422724115) (lf 1007675) (lf 3422724115) (lf 3422724115)) (node (lf 128104984289417) (lf 117657945423896) (lf 128104984289417) (lf 128104984289417)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 88520954929289) (lf 3162383) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695688745) (lf 119860189937736) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453701) (lf 6913040483)) (node (node (lf 3468267126628559306774) (lf 3178833) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023577) (lf 7449862223) (lf 136904835916005))) (node (node (node (lf 7379382255801213173892) (lf 62129722695761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003266595) (lf 15033171975) (lf 56628003266595) (lf 56628003266595)) (lf 96114251527134608856825886) (lf 8120901705)) (node (node (lf 86321931657363) (lf 69827176546366) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452195) (lf 125355600674856) (lf 11745452195) (lf 11745452195)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 50031738740763) (lf 3195163) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 126458467762266) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 15906709733)) (node (node (lf 35736342732825) (lf 3309935) (lf 35736342732825) (lf 35736342732825)) (lf 101716973658265) (lf 53331750395977) (lf 136904835670185))) (node (node (node (lf 1679517) (lf 141303419347121) (lf 1679517) (lf 1679517)) (node (lf 6715398561535624495238) (lf 1474577) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 136903761928345)) (node (node (lf 84023517438318590189256710) (lf 141304358904033) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992683) (lf 17047126142) (lf 12684992683) (lf 12684992683)) (lf 918844288368394372) (lf 9371954918370892693662)) (node (node (lf 981871590655615122) (lf 3326247) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058213) (lf 136355548954736) (lf 12685058213) (lf 12685058213)) (lf 13758980291) (lf 468430992672604198)) (node (node (lf 123708011454617) (lf 1474565) (lf 123708011454617) (lf 123708011454617)) (lf 4501284809600976371738) (lf 8855378520966094717072) (lf 7584194661)))) (node (node (node (node (lf 1597587) (lf 69826572574799) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 47834326425623)) (node (node (lf 1187857) (lf 1876149) (lf 1187857) (lf 1187857)) (node (lf 92919941079177) (lf 16107044881) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 123709890977997)) (node (node (lf 48930482233367) (lf 3326211) (lf 48930482233367) (lf 48930482233367)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 123709890961569)) (node (node (lf 8117414157133615939732) (lf 3178821) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101167352037526) (lf 15906480325) (lf 57731273269289))) (node (node (node (lf 581639) (lf 17114718439) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 5973401673)) (node (node (lf 5570224147) (lf 8255283261) (lf 5570224147) (lf 5570224147)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 52232909938767)) (node (node (lf 119307280490633) (lf 3293455) (lf 119307280490633) (lf 119307280490633)) (node (lf 62126769446957) (lf 131954818023496) (lf 62126769446957) (lf 62126769446957)) (lf 3837319128084159954952) (lf 6913024035)) (node (node (lf 14966595743) (lf 3162463) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 16040730831) (lf 132506789404873))) (node (node (node (lf 630801) (lf 508966138500743216) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 15435874311) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 53332287234073)) (node (node (lf 702645114753925252) (lf 141304358887615) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 123710025162911)) (node (node (lf 10404369013426366930962) (lf 3211553) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8855234388183685070992) (lf 125359358771296) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 15906676901)) (node (node (lf 87045020344130017658339344) (lf 3219847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433594024) (lf 101553310987325458780586000) (lf 9150666052579047833768))) (node (node (node (lf 385041) (lf 141303419117745) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 12482723857) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548574) (lf 9150593986187843141784)) (node (node (lf 118207768879251) (lf 141303956250817) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906250925) (lf 117659958689846) (lf 15906250925) (lf 15906250925)) (lf 1026932878649892996) (lf 53332689952801)) (node (node (lf 1946378261) (lf 3178801) (lf 1946378261) (lf 1946378261)) (lf 34638441930791) (lf 14698537163) (lf 131407143297191)) (node (node (lf 8265006124671624741008) (lf 12482723845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466222637226) (lf 745555) (lf 7584194605))))) (node (node (node (node (node (lf 286739) (lf 16175177933) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 13422862408) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 5839151123)) (node (node (lf 9961593105864873607174) (lf 9445818464106941382832) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128487) (lf 13422960712) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 549490837693218842)) (node (node (lf 118208171532435) (lf 1157564758855778496) (lf 118208171532435) (lf 118208171532435)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 53332220182560)) (node (node (lf 270233571774644244) (lf 3227955) (lf 270233571774644244) (lf 270233571774644244)) (lf 34638307581975) (lf 5436448837) (lf 1071984270166769830))) (node (node (node (lf 172037) (lf 13503584177088541343790) (lf 172037) (lf 172037)) (node (lf 10773096719422698307588) (lf 17046741118) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 864795044787683500) (lf 423386749323493398)) (node (node (lf 1187977) (lf 17249018041) (lf 1187977) (lf 1187977)) (node (lf 128105521160359) (lf 17046839422) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 123160135041180)) (node (node (lf 3246879172297385738248) (lf 3293449) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 141302345441441)) (node (node (lf 6375612447) (lf 3211591) (lf 6375612447) (lf 6375612447)) (lf 35737953558553) (lf 6376005711) (lf 66527500738601))) (node (node (node (lf 1122313) (lf 140203773452495) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 12886007872) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 53332287348761)) (node (node (lf 10403111059) (lf 8188166204) (lf 10403111059) (lf 10403111059)) (node (lf 1342104577880981547) (lf 100066832859176) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 5570601027) (lf 69825364418639)) (node (node (lf 7969822186296669536392) (lf 3277077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 91882494649641645356941328) (lf 125358687682646) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128107132035271) (lf 59930430971973)) (node (node (lf 14966579351) (lf 3178861) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 16040714439) (lf 136905372803301))) (node (node (node (lf 1286289) (lf 132507192074449) (lf 1286289) (lf 1286289)) (node (lf 100617059377319) (lf 16644104312) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 123709622509721)) (node (node (lf 47830433718291) (lf 140754602934462) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094042157) (lf 14362771542) (lf 4094042157) (lf 4094042157)) (lf 6778593349) (lf 122610245099679)) (node (node (lf 120407060603027) (lf 3195173) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405331) (lf 126459138850916) (lf 3691405331) (lf 3691405331)) (lf 50032947060803) (lf 61029942616135)) (node (node (lf 123705863954589) (lf 1187845) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399027) (lf 132505178595529) (lf 16040681643)))) (node (node (node (node (lf 1204357) (lf 132507057823949) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 14630821978) (lf 6644097059) (lf 6644097059)) (lf 4094124077) (lf 5906251844)) (node (node (lf 1302663) (lf 1007667) (lf 1302663) (lf 1302663)) (node (lf 57727649128457) (lf 14630920282) (lf 57727649128457) (lf 57727649128457)) (lf 292768064666533936) (lf 121510733373595)) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449485359) (lf 109963645616186) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 141302345490649)) (node (node (lf 14832345243) (lf 3309881) (lf 14832345243) (lf 14832345243)) (lf 279253966913847318) (lf 13758980293) (lf 66527500755045))) (node (node (node (lf 1220741) (lf 16175194319) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 864795044384964764) (lf 122060287959238)) (node (node (lf 1204243) (lf 1153058409375531192) (lf 1204243) (lf 1204243)) (node (lf 128104447385737) (lf 102264782405656) (lf 128104447385737) (lf 128104447385737)) (lf 106115288670369) (lf 69825498701915)) (node (node (lf 84122774184073) (lf 3260685) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 136352327729216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489772093574) (lf 9445746397716005126304)) (node (node (lf 4228112407) (lf 3162443) (lf 4228112407) (lf 4228112407)) (lf 66524279136281) (lf 7449731147) (lf 62129453998121))) (node (node (node (lf 79791760605864921497911300) (lf 62129856946257) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 14362402902) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 6510288969)) (node (node (lf 1946329107) (lf 69827243532351) (lf 1946329107) (lf 1946329107)) (node (lf 11611234467) (lf 117659019165736) (lf 11611234467) (lf 11611234467)) (lf 3615931174303144902723) (lf 105785658223678075989245982)) (node (node (lf 32437539397651) (lf 3227927) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030849705) (lf 139652339056726) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147913) (lf 486445941139456036)) (node (node (lf 35736342749209) (lf 3162479) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 53331750412361) (lf 136905372803273))) (node (node (node (lf 1417349) (lf 132507057856721) (lf 1417349) (lf 1417349)) (node (lf 127005338427555) (lf 10201735192) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 136904298930377)) (node (node (lf 47832446984211) (lf 141304358969585) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315365933) (lf 15436513382) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 120409073901723) (lf 3162407) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685090997) (lf 131956831289446) (lf 12685090997) (lf 12685090997)) (lf 120410416455883) (lf 61029808136231)) (node (node (lf 106113677893785) (lf 10201636888) (lf 106113677893785) (lf 106113677893785)) (lf 4501284810151336230938) (lf 132506252353741) (lf 15839346858)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 11658630518499585654812) (lf 5906137108)) (node (node (lf 1695903) (lf 67076786634802) (lf 1695903) (lf 1695903)) (node (lf 3837174995301750308872) (lf 15302008932) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292766964886405152) (lf 999920078253801626)) (node (node (lf 18143619768341) (lf 3260675) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 141302345490593)) (node (node (lf 12684861589) (lf 3277119) (lf 12684861589) (lf 12684861589)) (lf 105015642742935) (lf 14832771277) (lf 62129454243913))) (node (node (node (lf 73735) (lf 132507192058031) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 122060220711062)) (node (node (lf 5570207763) (lf 8523833435) (lf 5570207763) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 53332690001951)) (node (node (lf 119307817394327) (lf 3211535) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446959) (lf 123158724870216) (lf 62126769446959) (lf 62126769446959)) (lf 3837319128084159971396) (lf 6778806339)) (node (node (lf 10805829787) (lf 3211601) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 14027448523) (lf 128108608659657))) (node (node (node (lf 7379454313395251101828) (lf 508967238281003088) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540137507) (lf 15033491552) (lf 56628540137507) (lf 56628540137507)) (lf 96114251522628260181950494) (lf 5973286937)) (node (node (lf 99516071190675) (lf 69827176415294) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550791339) (lf 126455112319016) (lf 12550791339) (lf 12550791339)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 50031738707987) (lf 3244315) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607917) (lf 131956025983066) (lf 132504104607917) (lf 132504104607917)) (lf 128107668971721) (lf 130307766132933)) (node (node (lf 53328528777241) (lf 3342703) (lf 53328528777241) (lf 53328528777241)) (lf 136901614280857) (lf 62127843418185) (lf 9150666052579048063176))) (node (node (node (lf 1679533) (lf 132507057660081) (lf 1679533) (lf 1679533)) (node (lf 8486285992611741450374) (lf 1474705) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 1117015867454570696)) (node (node (lf 84023517546408279781031942) (lf 141304358904001) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906218155) (lf 102266795671606) (lf 15906218155) (lf 15906218155)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 981886983952629915) (lf 3162411) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12148056213) (lf 139654083887216) (lf 12148056213) (lf 12148056213)) (lf 14698520779) (lf 495453140528185382)) (node (node (lf 7084274890716363292816) (lf 1474693) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559979) (lf 8855446076609906966672) (lf 62129722662989)))) (node (node (node (node (lf 1597603) (lf 69826572574767) (lf 1597603) (lf 1597603)) (node (lf 24741763391523) (lf 16107217008) (lf 24741763391523) (lf 24741763391523)) (lf 103916399665325) (lf 52232641372183)) (node (node (lf 139273) (lf 16644866228) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 16107315312) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 123709890977949)) (node (node (lf 18143619751945) (lf 3350935) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 127008023060679) (lf 141302345474257)) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (lf 855785096552431766) (lf 15906611405) (lf 66528037642341))) (node (node (node (lf 1122439) (lf 16040911055) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 12214919222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956087) (lf 8120901719)) (node (node (lf 3422773267) (lf 999532) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602263833815416992) (lf 69825364451415)) (node (node (lf 119309428007061) (lf 3326223) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446953) (lf 136352864600136) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 1876069)) (node (node (lf 10671579287) (lf 3211615) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 13893198023) (lf 132506789404841))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 88859811120685952352403462) (lf 15436144742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117051) (lf 66526963769369)) (node (node (lf 810733704834072708) (lf 141304358756543) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3288703019) (lf 12215287862) (lf 3288703019) (lf 3288703019)) (lf 5167947843) (lf 140202833862863)) (node (node (lf 87421711769747) (lf 3277089) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827497320592) (lf 126458870415456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 87046200935750735069642768) (lf 1105925) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150418326558640242840) (lf 101553901283135817486237712) (lf 9150666052578913616040))) (node (node (node (lf 647185) (lf 9445818464107210014928) (lf 647185) (lf 647185)) (node (lf 1384489) (lf 12483436602) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 1117015867454455960)) (node (node (lf 100615985504407) (lf 141303956119745) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992677) (lf 119858981978166) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 53332622901328)) (node (node (lf 4093878299) (lf 3211569) (lf 4093878299) (lf 4093878299)) (lf 34638441930775) (lf 14698504387) (lf 130857454854342)) (node (node (lf 8265006124671490523280) (lf 12483338298) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 104466222637210) (lf 680003) (lf 7315693645))))) (node (node (node (node (node (lf 548883) (lf 16175177901) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 14362001413) (lf 6644080675) (lf 6644080675)) (lf 35738222026797) (lf 6107586627)) (node (node (lf 1302673) (lf 9445818463007429755056) (lf 1302673) (lf 1302673)) (node (lf 31338833174537) (lf 14362001425) (lf 31338833174537) (lf 31338833174537)) (lf 35738356260897) (lf 549489187821797402)) (node (node (lf 118209782145171) (lf 1157564758318907584) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 123710025212121)) (node (node (lf 10805813403) (lf 3309875) (lf 10805813403) (lf 10805813403)) (lf 279253966913945638) (lf 7315529805) (lf 130857387475110))) (node (node (node (lf 303109) (lf 13503584176538181550126) (lf 303109) (lf 303109)) (node (lf 10773348923200854310916) (lf 139271) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 864795044787683484) (lf 122610110881991)) (node (node (lf 1319057) (lf 16712016089) (lf 1319057) (lf 1319057)) (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (lf 106115557105825) (lf 1826911)) (node (node (lf 3246879176145877778440) (lf 3178765) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 7896134315035445444742) (lf 9445746397716005191888)) (node (node (lf 2080595991) (lf 3227975) (lf 2080595991) (lf 2080595991)) (lf 66524816023607) (lf 7449747535) (lf 57731139051561))) (node (node (node (lf 40134926082057) (lf 140203773452463) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841275035683) (lf 13422362631) (lf 25841275035683) (lf 25841275035683)) (lf 69823216705591) (lf 66526426882121)) (node (node (lf 84672462880915) (lf 884796) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 69825364418591)) (node (node (lf 7969822190145161576584) (lf 3326229) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614601) (lf 59930430971941)) (node (node (lf 14966841503) (lf 3195245) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 16040845519) (lf 132506789388489))) (node (node (node (lf 1417361) (lf 132507192074417) (lf 1417361) (lf 1417361)) (node (lf 127005338443943) (lf 17046683655) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 136903762043081)) (node (node (lf 30238650343447) (lf 1153061708313116862) (lf 30238650343447) (lf 30238650343447)) (node (lf 7315267629) (lf 14631207002) (lf 7315267629) (lf 7315267629)) (lf 6778626117) (lf 140202699612367)) (node (node (lf 120409073885339) (lf 3227941) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840803) (lf 131956697071716) (lf 3959840803) (lf 3959840803)) (lf 1486230763086635074) (lf 61029808365639)) (node (node (lf 106113677910169) (lf 1089553) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399003) (lf 132506252353743) (lf 15973843146)))) (node (node (node (node (lf 1335429) (lf 132507057823917) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 15033171973) (lf 3422904355) (lf 3422904355)) (lf 4094124061) (lf 5906251796)) (node (node (lf 1433735) (lf 811091) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750325284) (lf 15033171985) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 122610245001371)) (node (node (lf 7896026205551489900678) (lf 3195139) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 123710025179297)) (node (node (lf 10805813397) (lf 3178813) (lf 10805813397) (lf 10805813397)) (lf 279253416822489110) (lf 14832738507) (lf 57731273498697))) (node (node (node (lf 1351813) (lf 16175194287) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 122060287959190)) (node (node (lf 1543675923) (lf 1040507) (lf 1543675923) (lf 1543675923)) (node (lf 101716705222793) (lf 105563317338136) (lf 101716705222793) (lf 101716705222793)) (lf 141300197695649) (lf 53332690034719)) (node (node (lf 101715094462613) (lf 3293453) (lf 101715094462613) (lf 101715094462613)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (lf 8486466157489704943750) (lf 9445746397715736690848)) (node (node (lf 6375596055) (lf 3195211) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 6375989319) (lf 66527500509225))) (node (node (node (lf 110512261243017) (lf 62129856946225) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003282983) (lf 14630469639) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 8120967257)) (node (node (lf 1946361877) (lf 69826438225983) (lf 1946361877) (lf 1946361877)) (node (lf 12550774955) (lf 119858042454056) (lf 12550774955) (lf 12550774955)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607919) (lf 123159932829786) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 468429893160960036)) (node (node (lf 53328528793625) (lf 3211631) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703129) (lf 62127843434569) (lf 136905372803241))) (node (node (node (lf 1679493) (lf 132507057856689) (lf 1679493) (lf 1679493)) (node (lf 127005875298467) (lf 11274616849) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 47832447049751) (lf 141304358969569) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686315) (lf 16107602032) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 120409073868947) (lf 3227943) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622757) (lf 136354877866086) (lf 12416622757) (lf 12416622757)) (lf 13893214411) (lf 495453140528414790)) (node (node (lf 123705863938201) (lf 11274616837) (lf 123705863938201) (lf 123705863938201)) (lf 4501284810151336165402) (lf 132506252353737) (lf 15973564586)))) (node (node (node (node (lf 1597575) (lf 62129856897103) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 1761367)) (node (node (lf 1695919) (lf 2040037) (lf 1695919) (lf 1695919)) (node (lf 97318121824421) (lf 15435874321) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421873) (lf 120960977551514)) (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 123709890961617)) (node (node (lf 14832345237) (lf 3309887) (lf 14832345237) (lf 14832345237)) (lf 104465954168998) (lf 15906513101) (lf 66527500755017))) (node (node (node (lf 188423) (lf 140203907735759) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 1474567) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 1777753)) (node (node (lf 1812127763) (lf 8523833403) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123428) (lf 123155503644696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 88520954912905) (lf 3244303) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416605737) (lf 125357748158536) (lf 35737416605737) (lf 35737416605737)) (lf 3837319124235667931144) (lf 6778806307)) (node (node (lf 10805829783) (lf 3244369) (lf 10805829783) (lf 10805829783)) (lf 11511056563710617518104) (lf 14027448519) (lf 128108608659625))) (node (node (node (lf 237585) (lf 508967238281003056) (lf 237585) (lf 237585)) (node (lf 56628540203047) (lf 15301640199) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 8120901657)) (node (node (lf 99516339626131) (lf 69826371108926) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550758563) (lf 131952670539816) (lf 12550758563) (lf 12550758563)) (lf 1613893) (lf 123710025162959)) (node (node (lf 10404224882845128286226) (lf 3277083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 136354072559706) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 15638241477)) (node (node (lf 53330676293661) (lf 3252619) (lf 53330676293661) (lf 53330676293661)) (lf 106115288604825) (lf 62128917192781) (lf 9150666052579048063144))) (node (node (node (lf 918828892453732484) (lf 141303419314385) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322021408760414342) (lf 12214255633) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7084410014100092207262) (lf 1117015867454570648)) (node (node (lf 87421443301523) (lf 141304358772929) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (lf 1026930679425286276) (lf 1843297)) (node (node (lf 1286173) (lf 3260715) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 139654620758136) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 8264866511433774596240) (lf 12214255621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399583387) (lf 8855446076609906933904) (lf 62129722662957)))) (node (node (node (node (lf 873787397950718084) (lf 69826438291535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 16643981317) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 423386749323591750)) (node (node (lf 270353) (lf 2039929) (lf 270353) (lf 270353)) (node (lf 101716705222823) (lf 16643981329) (lf 101716705222823) (lf 101716705222823)) (lf 106115691323553) (lf 123160135155916)) (node (node (lf 48930482233365) (lf 3178761) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040468655) (lf 109964048269376) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 2214846491) (lf 3227973) (lf 2214846491) (lf 2214846491)) (lf 104465886920854) (lf 8707854109071898132676) (lf 62129454227529))) (node (node (node (lf 1237127) (lf 16040911023) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956079) (lf 5973401625)) (node (node (lf 3025491222364862709779) (lf 8188166204) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 52232909938719)) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 139651399532616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125765) (lf 59930430972003)) (node (node (lf 12819095707) (lf 3244383) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 14966972619) (lf 136904835915977))) (node (node (node (lf 630813) (lf 141303419363565) (lf 630813) (lf 630813)) (node (lf 96218610196643) (lf 16107044871) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 66526426767385)) (node (node (lf 810733705035423876) (lf 140203773386943) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4094009387) (lf 12483723322) (lf 4094009387) (lf 4094009387)) (lf 6778560579) (lf 140202833862815)) (node (node (lf 102815008792731) (lf 3293473) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497287824) (lf 131956428636256) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769480) (lf 15369543845)) (node (node (lf 87046201075363972919820304) (lf 1089543) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9150449853405433495704) (lf 101553901350691461298487312) (lf 16040960203))) (node (node (node (lf 385055) (lf 9445818464107210014896) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 12885426193) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 1794139)) (node (node (lf 118208171548823) (lf 141303419248833) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906218149) (lf 123157516910646) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 53332622901280)) (node (node (lf 2214830101) (lf 3244337) (lf 2214830101) (lf 2214830101)) (lf 34638307680295) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 1335331) (lf 12885426181) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 679955) (lf 7315693613))))))
set_option maxRecDepth 524288 in
private def p2464240 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2941e482be9a7302a40528269056934de1dc84bc9a6b204c3b84d3389c61d2a698c4db09fe14da697c603121534b60758d2b88620e22694c3691129349e12887729a4b17f42ff8ba89a470a2c0944d218bfa347e51489e50136032c0678ba8921f276c4874d1d8a3a156a68dc1d7126b24d40424d198d4e1bfa68bc4fd0c45345607586229a270ba417184949a23176442a4d0f848a1dc2686c6211511342e3e1877c924f249c0314d098dc62a22683c45d0971341615e826914f1340e3e183b514e134063d18cf099ff10bc1fd490d89ae156a485c90d121533f62178405097133ee54a8cf9913629d267bc5070c3d33d61748ba899e7118c25d4cf189ca1d2a677c085104624ec4e089d2935b27644d6442789a2163427c4425884e01c42124ced915e230263cc5ed18f133ae1e08ce984d20af2673c83504da1dfa672c3c1072d32ce2928cb299c716642794ce18a4633843be8635106a20cc084809899c30074291877d0f0620d41394cdf8b3213e266ec8351109336e31785430c6923a6232883911d1336641b85e51109335e23188e499ab0f5c0f9814699a719bc3974cd18a361df2667c6d70e4d3336414877c99971eec3bf4cc9916a2352663c357096933165038cc3995a2fca660c8b5193532fe1158cbd84be0aea65dc5190c6132e6130839a996f1b5c65ac5190c6532ce419877c9963204c4684caf848a1e1a656c63d185d32ae137839a995313f43c34ca3994618dc6424ca7888e30f2652c30d0925328e6428bf301c200a4012864f0c7a283c5038c51141617ec3094ca1848a1dfa5ecc82b17b1327e3598c9a993b20544684c9b887a235264cc2390575325e0428451132b24e44e88994992b141c3b74c938fe20b043f44c558b4a3152648c3cd1869305e1e68c16937727644dd497792ee3212647c3cd06ae12ca49ec9c3123b021448e893c90a3235c24988510e05323630086a90d05322e0b786989913115c25b4c878d4e18d2642c029004a185263fc6a7181925de4bb8c7e901b203403b4c8390062202640c81f11a131fe32b8a1e98fb1adc46b4c7b8a3a18c263cc80d110d31de2318c1a98eb1ccc44a4c73902a31c6399876e98df1ccc3b94c6d8e6620543c5877098d7115c1cc4c6984d21dfa633c46d07f9319641088d298c71bac630c84511c1317e28e877c98bb09a46084c5b848a0e7a62cc3270131315e27e876e98ab169c4684c538cc218ba628c6cf0c5d313e1928402989b1b644724c4b8a3a18ca624c40507f9311e1b0838692a327644a84c45838e11fa621c8d50b66234a620c6e30d25254e4ed8952987f1fcc3c58be0987b1acc46a4c3b885e235261cc61f0b62234261bc81b11a130d61ab84ba985f00a40128c2e98671b74618c84111c130be2fc8610985b102c4604c2b8dc215ec34c4c299062238a613c5230c693096134839a98471a9c46a4c2188ba2e8260fc6ad11a93076353862e98370ee41cc4c198dca18d260bc3570979305641588e0982715f434c4c1187760e6a607ca131802285a606c4fd0c69302e1e68239056d302640a88d298031ccc6004c078fa21f2c50d8c058fe6284a601c88f0c21300601480270e9d2ffe3718634922f245c0ac4bfd8a0a1dba5fdc31511a52fe6217839e92df275c4b74bf790521dfa5fac8310f092fce4bb8a1e97e3142c30f85b30edd2fbe28e878297db24dc4d3c9d7134d2fae30086bb0a16187a5f4c029004a17ec3084be791ee198436c872e92ef22644f9491792ae245c4bb82c297cb1ce4301889497c713943a74be18e661d325edc5c517b52f7e16b87ee97bb20a43f74bdb865602625ecc8ed11c12f5e2be82d7003d2f562c8869697a709443b84bd181de03b45cb4bcf8192183a5e0c15f07f92ed623886ed11d52ebe5d78bb505aa0b5c1678a9114aa284445788b116c62d3c2be857b0aea007c04c8077178205bc238819907f92f361fe81c70d252f065d78bb505aa0b5c5488a55142222bc4588b63169e15f45e0801f179705bc3494bc988b60ff25e3c4df0e952ece0758388976309441c34baf97662ec45da82d5059e2a4452a8a1111622d3c0b6816717822ebc03b8691178716743f34bb197861a645d84bc58c6e18b45bc4bc3976a0b545d88a9114aa2ecc5e0c6e90dce02625dec82b11c52ed652a8a91115e2d8c5de8baf0fde2ed44588b4f0af602645dfc46f08052ef64578b63176a11c42014bb5952229545088bb503162ec40b68bb7175e2eca5dbc7e90fde0c042c88076976b2a4452a8bb102da0fec5da87ef0af602644578bb6977719a43184bb9864e08625dbc46f16c52ed60df8a9114aa0cac04c8841176722bc5b14bb191622d3a5d7c84310820262494c06303ba24a44ed895a926b24d45d6c06312232444494490b9216002a5d5c57d0fd92ea60058063121627644934ba7926627644d94ba58af62e8e37386909743105c1fe4b9f888e234a5cec51d0c592e6e2728b34973315dc26a4b9784aa095c5cac00b010a243c4ed8934972724d40424b9189a21f9a5c7c1010c612e3628e8b8b84d21e0a5c4caed0f262bba5c3caf707622b125c2cb85168619645984b858c86191c59a4b8395f2191c57d4b8195ba2dfe1d38ae096fb2df45b48b6f0f162dca5becb7d16ca1e4c5b34b7d8f1a1e745b64b7996f22dee327863d16852de65a5863916c1) (ReplayFast.packedGroup 6 0x20c454e4bd7953238845528dd91ace2a8454a8d210e0e019c4f48a2d00d2388c40885f90c7a387c44688b314fa20ec30787e90fce23ac06483f917ae10bc22e846d018e2a0453c80e11c4f0e9c1c44e2591d6238422e89089c472a647108aa50e0e0194034883111c223cc3524e219532359c5508a951a4222bc2fc863d1c3f18342728a85117a1fcc54e8e1d8f7637aa4e6c9d91399386e04280f1127227444a74e19885e23aa70bc46d073d38564578d429c230cf442d4dc58156029427e85071b8937de3c5874a990702ac05488291905369644b8a949b27222445e4d219a4235866b38aa09a432a246d28d210e0e18dc31781010cae29b2690cdf71b4a019403486a51c222a9445788bd11820bb43f88d93153a376438389e9145a1c6447f862f0c5a2a0408381011b6a29b453e8a751ac2148c28e889b003e2a1454a81ff09ca1ff43068d210c29358627e8a991c2a1e346b04e1593d228b470a87e717ae1fa270aca9910261dbc3998d609bef384455288af1b262a746ec8707015602a4053806513d228b403488bd11821fc470a84051106221c54c88130f12234c21784b9150236d46bf8a7d14ea1a340b783fb05ae226c00f8a950d4a1ccc397876f0cc213f427d84d49b4b38445528d93153a29e46fb88af015602a405388bd11821fc420288831026234c217843d1b49385605580a90fe238526fbca791c222a944578d93153a1c1c05580a900ca01a470c8df70d4a1c6447f862f0c5a2a04070851d087a2a1432988bd1bf20e243f88813112622046fdc60d0f6237ea6fbca791c222a946c98a9d00ca01a46fb843d1c2d38666c98a9d00ca01a41d38e178d4a23fc5404df79bee0384383806500d218bc38c86a49bef3844552889f0e0e02240438e17150211fc48287190c5e29e41d38db514fa22bc460840514ea37dc1c68a990152029c052824504a229c41e982b506ea052270bcd93153a019403488ff0d49385641488829c27038431a4e119c22364c54e870711e63052708c06500d21a92703ca6d020229e2700c4e50a69364e6c9870700ca01a435287190cc22a147008e071531383e45788bc9c0f37347034e0d8036148c08586349c031ea467d8dfd8e661fcc6784d938e0e364c6fe862f0c5a040427e8a6d1c022a6453a865711362a5439987f30ee61d2c45e8be1118e139c26f888b04020ba468f860e9a9b35343f34e05848a3392700cdfd0e0e18bc0808a6d0c5a1474542865f14ea226c54a84e50fe618344478d009bfb1c1c6fe8e01153218b428e8a8514f2029c0528e0507420eb45368a750ca6052444d80c9152a382e27286149c0b038453c8e051c0f2a944578e089c0b20ec7054e0194f237f40708d930e0e18b47008aa51c0e38144098e0b91d610bc1c4888d1c1336a467d4e078e0e02ac053806500d20e9c3528a8111ee1cba702c4fd0ede1ccc67d4e0387a629d2700c4fd14f202a405388af102a23043ba88d3173e1014128842f087a29f45388df7150237fe1eb84b29bfb1c1c3174dfb89ca2a526fcc389111a234a6fbc087145a042c6fac0c507f937ce21784929be307643824d938f52364c5424def89fa18b26f6c8b511a131ce3c58c729b0f19046c34deb815602a43f88de9905222026f3c8f91bcb36a454e4de384c61dfa6f0c047052135fe21784371afd364e05580a50f121e4c6c9855e9bbf141c2ec85349bbb194c3064ddb886e234a6ecc06500d21a8a6ebc7c7110d37561c287749ba70e245e88386926f24dc0424dd19056239a6e7c5070c45373641d88e09b971f245384dc98992159a6e3c813110534161da8d0514e137162ac8a849b870b5c2014dc18fe61d2a6dfc6990fca100a6dec82b121136ee3008d589b73222c3104db791121dca6dac8b3185936b605580a91b5936ce23688e2918722cc4614db18fe220ac4414daf8f761f1c54c8733152936b641588849a4f1ccc6934dab918210bc20284b29b531fcc45e4da7881629f21e5c0a7014a04041e581469b4b12e45404da3885e0e1a6d0c5d90cb21bf26cfc4fd1a99367624386fe9b3719746b24d9989ae15626cbc7b9110936563f8874a9b27147454c4d918a1a2fb65f680849b1f02ac052851d0f7e199c2af4d8d8ca235926c5c73317a536263268d878bb21bf26c2c1010786051a6c1c8b50d0223442b18d8190261f9a6bec101028d357e03289e90202041c06d47078e0e01a403286a50d9e1a8a383c6a70116021c6be8aa50de61bd4383868b1abe2a0445788d5118210bc21b84051aff0ff453e4d7d80d2019435286d30d4535ee27e861e9aef17e467b4d75814e02941d083b3028e29b26afcd771512359c5508d5f0d4e35d4536863d0bf202a40538d5914f229d41dc84bb097a115c2028a7d1af322cc4604d758c7a029c0528d749aef01a4032870b0d4935d60a08d73819235026b8c405118135be20b84809adb09446b5c33d052535a627e85589acf226453a4d6583b21bfa6afc6a71abe29d26b1c83b11c5358644d8a949abf038454488991542357631e8d5b8bf218826acc0eb0c41355e07086209aab0cf442b4d5389ca18326a8c8131101353e2fc860c9a9b204c3b74d4b815202941e48ce89a9313f42ad4d05815202941d083ad1a09351e13787869a8b09bc3c14d438d6623426a0c5f90c1d34fe1b083889a7b176442d4d3b8152)) (q (ReplayFast.packedGroup 6 0x282451e4a31940228e2516c9f9146928ae5088a30941b288451649e9944a28aa4eeca0513b9276e4fa89da93b327b44ec49d79432275a4e8ca1513a1271e4f889c6938327f44e049af941a26ba04cc9e9013126a64f489a89333279c4cc403d805600f2019c9df0065264e010899293c300bc750405580560152028c02b00a1014e0158052809702740254049813a0122026c09d0099012e01a804a809300d4024404d806a013204cc9e10131005e00b8098802b005404c40138026026200fca61003d28f6526801e9473291400f4a35947a007a518ca55003d28b6532801e945729a400f49dd9492007a4edca39003d2766518801e93af297400f49d194b2007a4e3ca35003d2706520801e935f294400f49a9945a007a4ccca2b003d023e047801e811b023400f40438086007a020c041003d00f601e801e806700cc00f499393ba007a048c091003d00fe01f801e80c72664031400b9332002a4b0c99912c125ae4cc896a92e726644b949479332251a042c9c1010924664e0891892bf27044af492593822492496c9d11259246e4e8891a922b274448a498793a226a249cc9d71271244e4eb891292cf275c4b3494d93ae25324a1c9d71285248e4eb8922930b276c4e3498393b626ba4b2c9db12c925064ed894086d727641b5497593b2264a4b6c9d912e925264ec896c927727644a4436b93060daa49cc98506d524c64c3836a810b24ec042492d92720212031c93100c524ae4958062923724b4031400b9236002a48cc9190015245648a800a9227244c0054d17875a345a72cc6471cb133c63c78cf099c3005c6704bd1806e2f425cbc039172d37f63ca8dfc9c1b005c7064e438e66390a653c8b7194d39360218e4c9e1f0f0c72048e991ea23a2079c03701e50d0e0508342868302841a0434581420d120edc09f03b5077e04f81de83bb027c0ee4b9f916e2e7a19fc0a1067d089e0138226844b009c11240f5806e03d2078c03701e1096e01c825a84b300e412c425d80720972286c03b0a19144601d85108a1f00ec28744e9805213a22edc0a30bb5012e011804a8093008c02445df8146177a2eec0a30bb90136011804c81a300940684ea185e23a8271ec0ab1c790f2e33583ca99071ec46414ce38062338a6a5c7c11a95337e0188cde8bef02ac2fb452f808614ba293c0430a4d14ae021852a8a5b010c2964529808614a227bc03109ed015601e80548be302ac2f845f5815617d22f9c0ab0be5036e01680da81bb00b406e435b81520d6a1acc0a906b10d7e054835e83eb029c0fa41fb814e07ea028c03d00a107f605381fc80a700f402941f7814e07da5edc04317b5042e01f810a821b00fc086410f807e043a13cc04104f109ce0208272822300fc08844f3806213ca06fc02d01bd0d76054835c848700bc12141f9814e07e213bc04104ed09ee020827a84eb010413a44f9806213e227ac03109e913ee01884fa848300bc120423f805e08fa11ec02f04793a0e0538e829d4700b475144278062109a68bc64b01d60e341c482451126345c3c24f0d8c963562785c89106c608943a64f0983321a94783c07508593c1602781469e0715ec3f64f018bc2156277fc5b70ef93bf629287869df71cb439381f30cf13be62bd87e69def07b425e4ef58b8e16e44424ef390fe16ec4434ef18af61a42777c57b107a1f9a776c04f0abd3bae2bd85c89dd310bc7724ee7902a3b9645788d29dc7013c0a44ee1852e1dfa76fc187096d3b7627684d49db707041fe4ed9900a201c03b4ed7859e0fea499c93301093b562b787e69da71b4c4724e6f8a0e39ba768c6df11c93b3e3b683869d9b35c42594ecb83961c12764c317062a0e1a763c44f1d8b1ae446a4ec3859e0c0a760c89307153afe2de87e6925f018c4e0892e9d7b1af4300861e9d77223c3a54eb9832e1ca275bc87f0b2e221275ac8af117d3ace367862c9d6314746854995932a0212487c90f00153abe07084fd0c653ab616a832c92230cfc031891112f9267e4eb899e9d570c2c18483869d530b541fd4ea7880a0fea4cec9db13393a961c588930c453a8e061818901b93a8610a82409d3f013c09f4e9d90761dfa74dc21707f53a6645888bc9d2f146c41e877c9d2b20ec4754e93902623aa748c2550e761dc2747c5dd174f2e9c0424ded8d5a37b2746c2d707f53a2e20b889c9d13165c2ac4e878d4e18b2742c6e311d539fe27e8e7e9d0706d40c381f69cdf39bc3b74e8189ae39fe2e585589cfb101445f4e7b8fe622fa73cc7f310ad39de28f862c9ceb200c44e4e738af21352738c4fd09a939be44786229cdb23fc2f788849b7336e44684e6b88060fec0c58bb69cd3105c2594e6790b639963f887e8901b203c40649a393b2268a731c269072d39863d08d549cbf0d8422383ec9cbb2e7c4698e5b886e2bda23dc26f073d11e623d809308f1396628386249caf03ac3124e559182060437f4e53889e394636388d49c9f03ac32486229c9b11ac5ed4e4b8d5a366a724c5a30c3d391e0e3847c9c8b18e46a74e438f1a1dca720c4611c7f03f41cc4e3d8b2e17c2678c73319e138ee1b08e3988620e1a71bc4e5166531660208c589c6b20e423788e29c670d3441c88849c631934717c5fb1aa538b623a88e49c5711d437688e49c53299404c4e23838618d2499c9d912653886354861e9c3f) (ReplayFast.packedGroup 6 0x28dc4f99053918222f4206840f1f4d4146205902f83b2123a26ecae9158613745788ffd205e2352824ca750026005c00a89daa05f2ba456184dd15e22304207840d117a3ff44698ae90d662b9435b86b90fe229cc51b89f3205e2e4c8248baca09f2ba43598ae50d6e1ae445e87f11182103c2068a73146e27cc8248bad1726234c817c813104220745768aef0f7240ba7fec43715c2111c56e83c50892112c2178a73146e27cc46088bd080a103420784b703963ff43289049175a2e4c826c6b70dfd41263fe889715d53ff621b8ae1088e2b7453a8aa91ffa2b9435986390dfd13765748a73146e27cc32788c1117a36d47f08405081a103c3f88ae109ba30f446988d515ca204c35c904920963f54410881d15da2bbc3d8902f8fce21f46598c5f205d3f563278b93126602148078bad12f6274c00280090ff2161c2c4834310461c1430a87991f4a3f52825c81314e628dc4f98aeb1e2e1ff48238aef175a2b8c5c98821202a2bb2824c8bd0c9e3f844608405081a103c6da8ae109ba30f457288d50d721a9c469881314e628dc4f98aa91f4e0c144108315103a2bb45779049188e2b72824c7f114e628dc4f983e320222b8c8238aeb0f621dfc13787e910fe0bbc16c4fa79fc224cc81989590b0e3e9a823cfe709ca1ff410f90459a4a183226ec7f10c9e29cc51b89f307c610bc225844917262eb426e87f90b0e162457786fd0e0a183446781cb111e17fc80184b903fe0d541a782d90fd220a4576879920873e943b85041834e02dc0ac503f835a068c093503d8e661e443a7430f861e0b0a81dc015138d40e600a8a0c8177189430f80bb01e140de3f98be0a06b02bc3028620a0672eb47f08b92a0631734381502f8aea17c2816c605016e1882815c951124d40a63e688ac98731b1461c50278b62187a812c6c519013f8635b8fe0a047139c49a502195de2054576501f83b22aa280ec4e509fa14d280dc64f12662e4c801860f0c1a139c26f8927019a243a80cc25115b9405e2728536a02b1eec62f5013a0061832808c6690c5e03840808d3f15b9403e32789331726402c806d0030c1d402e06780cb124e137448750098a3a18d2803c51d0f0d401639b8735121d400e2fe85ff121d40064998937122613744934fff842e0b6260ec0e118393ff61ec866b115a3c3c080862f0c620e641cd86e10ef2117c00a82749ff7012c1484ff98bf22d327fbcb2f08622c227fac61f1fe713f46664ff1820231ea7f7c6b31ab53fb67f5826f0c6a1b847ec4c7b8cd231ea7f5c26f0a4a3f627f4c09d01420a527f3c4e50f4e18344478be29fcb0c3418a828e9fc7131c44a44dd8bfa13743064f7987123b247bc80f29fc3315437e43cb94f229b41e58a889fbf13943a84fdd902a2ca27edc2cd0fd13f6600b801300813f5e02382929fab04741494fd38ba63f46023853a9f9f1fd47e6c5d710a93f2e39c8fc98e762e527e3c51d0f7633327e2cb5d102a2d7a7e1c5850e093f0619788588c17223c305874e9f7f0f147cb4fbd902a2e7a7ddc5fd0bfe242a7dcc7a717c53ede2ec865b0df93ed630489129f6710dc46a4fb1898214427d7ca9714b624d27d6c7af166d3eae080862e9f53181c44a4fa783b61c127d2c24f04962e527d1c5cb0df93e86499899a9f3f174c37e4f9d839612e27cdc33d09193e661e18f9782020e6212ec2950526080412e4f959346266a4a3c4e901a2251c4d04f93888e0e227c8cd5916093e3e3d9877c9f1b16dc2f84f8b866621627c4c44b089224d27c3c15517513e164a1892a9f07176429c4f818146027c3814f7f96b63df65a286a916a12a365468017002600544d7400b89d2002c4d04179834202dc0bc81569ef7137c2874f79929a24da7bbc1db1eeb246c4ae4f7389ce18327b8cae70d522b927b7c9830acd3db62fd86209ed72b841d88ac29ed32b0c1d58adc9ecf0f9c3414f65916e22d45884f63916e396a7b0cf611ec62d3c35e8b429ec71ab43598b409ec32d8c5a686a916b13d7e16487ea9ebb16e42e1855e9eb710c47acc40b09193d5e16b8e6a9eab175c2e889348a9f153c2a988809ea73d4c56283b515553d4e1d683ab154d3d4626886969e9f07040b94f4d876a011c14a4f4b96d61e9456d4f49864a0ca410c4f4784da1e1a7a2c2d71db21fa27a1ced90fcd3d0604b85bf0fde294416c4f3f8f761df279ec5c30b7e135279dc043007e18c2087c1c5021d3cd62e1852e9cb7396c79a4f39886e111c57b4e5b91aa3ccc72d4f37838205c279acb0b19362bd2799c44711a9349e5b58adb16e2349c5844f318b8e2124797c0930de53cb6431886b0fcd3cae4598f29915e2c7278dcf1b1e52196432f8ab69e532cd432e8ab09e372d8455f865b16793c4678d8f109e4f071408847a18f421eac5b44055814a0152792cb5b0cba2ae2791cab501d62bf278dcf1b1686192c55b4f21820e0e6278fc8b111662c4278ec2ef0fd13c6e321865d15653c66515864314693c5e4598f15917a3c4e3f98aea9e232d845a58645157d3a865748ae50c862bc2534c07302e1299602180410f0d2986399825114bb22543b9861b8c360e2a52cc7e714a22042524c215149129562be84d494a31f9c17a87ee949b07641d7849494930bc411e4a4586c210c41d18bb09483088c5f04a3d8c7635da51cc78d1801007e50e801e946b))) (q (q (ReplayFast.packedGroup 6 0x20543c587330fe62154299874a98db0c4c636511f912a0e241c3873901c6039c5cb511d8cba032c2ff860ea23706f408551198b5e445e0d88b92a22b0e24189838a89ff180c27f8622a2271f2c027855ca223005400b803ea21f07cc0a4510d8d823202667c5e7199d442e32f864916954426051809d0a762a0a883c5ed0e6144162fd8682a2070d54441510183e612da87fc50f0c4543f63ce8ad2a1f703846ae50f9902a43aa87bc7f310b5426e497909a9cf739ec5b450f58c7a4252879c0f3071113d62a084cf09e9437e86f8b92a1e324f436450ef89a616f429350ed8db61b5c7ec50eb8146028442c50e9814e02ac690872ca1cf22dc224908a8bab1754872c4e10a69437e80288948e0f437c05380ab0e0e1cc2871c1f30cca3612870c57f14b1437e05380ab0e5d437601d80370c45436e48f804aa1b3018c4dc50d789c2183286ac6651f55434e32380baa19f3154866c5af0a71137610482c284bb19845ce40b589ba02d412e88fb218f36d457050c395c2424621b90a2a0bf1dbc447861e84bb2bcc45b8a73146e27cc5748aef04ba1ae435b905f20aa422e40e88d2a0bf1adc35c88b714e628dc4f9844920ab24cc7dfcf671f1f241c4938f178ff222f2483c40f1181097657990a315e622dc4688af3088e2b742178ac315d202d426e890715de09747c78ae51f7e2aa432d8f16a0a71fec7d3c33910b53e3e3208449089628dc539881b126622dc4f98f671f4d3c5e40a8aed102617643d680470a7213f47c78f169f4f39547cf89269ecf10344c2c7fb117d097645b8ae311aa22dc217844715ba0f144688a7513ea204c40a8aed0f7e1dfc3be826f04e2145c28d9091008102d657988b714e628dc4f98ae91586137457889051202120c42580b51ece1a9c35c86b70d662b947d38ae30cb2234c12e8add1ed20d841c48c471d9241840708249172624cc4bd90cf0c6a13f486389650f5e011c7a680e30a6e089c26d890e84bb19643598ae50d6e1ae43538483116e29cc51b89f304ba20845c98933130a25ec86790530f5e19641da80471e9a0a4c3b685370a72161446088bd081a1d24400425d86f2120c5398a3715da097482a8aa884bb1ebc1da804704ba4046186831505250976499893712f625bc867825c9f4f2bc445b8a73146e27cc5748ac311a63e9c56e8f6906c2311c764901120c209248078aa89f4f120c45b8a73146e27cc561908b15da208446088bd081a103c82f864f1f4d417e1da8fd49ffb204c7724f67a14602d6425848315e222dc5398a3713e62ba4561844b088e112456e8f670d4e1adc35988cf20be24cc49b8ae512ca25ec4b790cd21862aa41da865d1ffa2b8c02390cf1e9a097414990bd016a1ccc113840d05d622fa05ac0470ede13f428086351f4a03841b48125016a2252867c34305ce103445f4ffd958643345398a3713e6422c57690bd1ffa403a845ca750f76422a866ca7515861e243d7879915c62bb4845c51d19c2351431a810713b53d9e57888b714e628dc4f98ae91ece19648664f67916e2b0c57190cf11a2111c56e842f15e222dc5398a3713e62ba484583a1076a2aa47b390cca117111c56e8449089610bc425848315e229cc51b8ae921aa2aa41e1908b103e24cc49b891f12f6253402590d305260a441718342a1a72aa456e82450eda0e740808ea101762b92845caa915c6111c56e884b14e628dc57690d30f76204c53a89f50b421dfc137908aa1ab22dc5398a3713e6197486650d38892112c67750d193aa208a867c8b719622b0c578879915da1e2445b8a73146e27cc5748c5f1d42433672a904ea1970ebc0ec8492a1930a0429b50c78c9e431a82ac10120aa149431a50c786c20e247bc85ff218b02bc307505587863e5c2309054a18710bc2238f9915b943063348faaa02322dc46a8c3d0d4e404457250bf843e403a85ec73b04961dc285dc4d10b1a13d2817c437205d42e62fd8680a16f248c49550b58dfa069438250b38bae162442a50b18bf61832857c4ff214142b60eb86fea15702bc07950a98e662dc2853c30b052541ee83d81dca14b17e46bd50a3916e2352850c6030c3d427e19c87fb10ad42760518f54a137272440050998ffa425e3ff8baca12b17e430f50938f7e317a848cfd902060e62847c5b70be9423605883f2a0ff41fc348508b84e23c3c7ec50898dfe1bf40d081db0bae3dd2843c447176542160a78682a10709146545081808e14da83fc1c10d2d41f60ed907b925a257282ec7af008e417283cc2710f0d41de34290758ac61f9a839c26b072d41c62d88534a0df011c7d8c5391f6214ea836c03b006a3e0c523506b888e41a61288c46a0cf1ed462f5065923e012429c50638146027c38244dd87c63cac26e8af2a0c3103445f82e107d53e2e40e8f8aa0bf112c2248b92a0bb31542d88538a0b71ffc5204f9386c23e4a82ac45f2091413e46a84490896230445e86fd1fc210342c38934a0970fac1f7836902b13d9e7cb8ea089bb137457385fb15d21ab446a8f6711813ff620688c089bb2ba426e8af11ffa413c46a44dd89ba2ba45618f6907620ed482a8aa915d2193c5398a3713e630f446988d518862b9440986a70d72040431786350cd2230445e840d081e1fc47d3904b104220745768aef0a4a1ec482cc87d0fce415e2c585f0a0ab1124225864f14e6) (ReplayFast.packedGroup 6 0x27b208dc0e1005a00ac008800f001a072c08d814113b203ac08a8a3523de31444d751ef8bf6183a8f6c76d0c3d47ae2ec8858a3d30b8c246478584ce1e128f3c1d7091d47960a091450c5d478e3de877ea3c322c446051dfa16e01228eec5af0edd476e19087e8a3b30b543f751d7865611fa627c06f140227e40358011001e0034217843111ca238c4e086dd0dbe1b4c6274bbf85aa2efa8eac06f140227e40358011001e00342178431138223941fe8f4f8da63d3a8e9c6dd23a323cc4704285865e0914015802f0f120a1415c89f0a39f1b14281861ea39b139450251cb8d9e314431a866109fa405c50251c993ce277c8e3c8d5188643c28e1c90f223147061008ba8a37f0b5420150298d523c32627cf4f189e0262705c7f3118d288632a8e0a80df003c006801100de288444c89da87b323ec814406f87b227e40378a25090600b4008800f001a00bc4fa841706ee22bc44d83a1079a0f3c50a89c713b21e948df89d70e66094445e87710fe21ccc45783e31026207c41087e9058223043fe87ff0cae279c4ef80212386033c0c0860f0c2a048c449874901ce08448018b92a37f01bc51283d9001a003c00889f5005e00b420b8377113628541e689c7079e27648e28a1d0f4a195c8e091bea38b22bc6d451c393ce00848d851c18022003c00691c113ba1eec16a882904e61dfa8e0c011001e00344e38a1509ca011c29b84fd05aa20a41398786a37f01bc512800f13ea00bc01683d9082e0ddc1e6889b115e227c1fd842f08b2116c46982730132204c3bf87870a3616f45ee87dca37b31542ed51bb889e0e240d788d4a37302c40ab51b7889e039c1c451b5806200ac2f786610ac1137635688b511aa1a0c217814b07f90f664fe83d913ea1374887c899144113764fc806f13ea289426e83a1075a27b444d910f0cde285431b8665140a28248d5c4e51a9d137645b844706c2279c4ef802120c23b947998c4307120e1c76481af010a24cc4bc889b142a1374207892722b71ff445e44dd89ba0faa887c02d0056443a7eac671221d0f66008800f001a28444ed806f144a27f445b89f9088e0d8424189e713be00b4008800f004200340178899141a35c41bb83a1079a0f3c4e389d9117a241c8308ec711a6310c7648fd480df01bc1ec915b08ba11942338099001e3d028adc00d001e00441ec806f11c623d400f91ab0dd21b9c04c915b05aa100c8d9c68f0fdd456e4fe88b30022003c006915aa35700340078011135e22c48adc9db228f226c6d48a149e3335c41fe43d980de0f62768c0ef0c4134761fd87e9080a126e3f888c687b3003c006801113b600b401788eb11c2126c24e837680df27e48ad846723563b444fa8011001e00341ec8a0d08ce01bc5048f191a3a239437481c1135e2e844fe83611172226c8bf8a149a3b27d424189e70022003c010800d11ea007c44d8a15228e1e743f9860d09ce1d3446388bd05d2465c8d9406f942227d423380950906279c008800f004201bc00686ed11ca23d400f85f51a3a226c50a864f0c1a451c27387f30e9a183c46388bd05d2060c8d9c8b32363246c4c884149b7f05b46df4d1d806200ac008800f001a1e243c987a9143234744ee51af82da1a4a768c8f71da13efe4598fbe87b3119c008800f001a23c447286a70dbe1bb40e281bb142228241ec915113b10f66016802b07b204fa8d5c9f91026456c8d5846701260044007800d11ca23d400f883b13ae09ec8d791ad142946ae008800f001a1ba437691aaa35f1e2c4478011001e00345e989f113b600b4015802f079a0ddc25482b4a35b0044007800d1136276a8adc84322b54646008800f001a17ec2fc9190a35726bc3008a08a353105c1fd51a7863e0d6a8d2c6a711d5468e45b844b1d8931f640d8c7c9d573aac42c51a18c7a35028cfc0471409467624981810919466e2c28d4ea333465c247817f1a81465e0c18d40a32b19a431751478e66451a8c9c81b0d6e23428c8ca350dc626ba8c7c3351d92215a61bc6c5186d46361a5832ca3171aa46c3518984ca117c1ce5187889a3b24469518585aa1fa208dc1cb01c200b401586370236460e0a089eca30310f41c34ddb916e376a8bfc8bd22fb22543a0860ca2f717740ea8704a2f3118c6145177a02a28628bac1c3027d45ce3538d5ca2e3072c09f516f907220dc04c516d9f76258c112516b8efe0c6c1ac51698e6a1cdc4855167867a0a3a8b2c81510ad458e39a8737175136de1288db6a2c31df43c1883f04e5457e2fc863f1ab1457635e8cc0a11f15748478560a2b7210404c5159911622f28abc317126945563f9801ea2a7139c26f8ba89af335e44fe51518c7217e46ac514f837a1a4a8a6c5bf0d2d452e0df8476a293210c4715147907628628a2c1bb03f13d8e3598f62a2871ffc20888c6a283202c4048076a27f094439c838b227b03b4489513b8f9a158289cc5090a162e5289bc80310f944d6267852ea26719143588e56a26303ac560512f831a1002896c3fd05e6100a895c33d0f562162894c41303a61252893c389222a10ec499512588da0fea891c8b322432ebc5894c6d952200540098a2a93571a4c34c81990b1e01da299c7330f1620543b788af102a23442d785330076234c63681b10f161ccc3f990eb10aa24cc48e89b313561d2c2d784c10b0a143435985da8a67)) (q (ReplayFast.packedGroup 6 0x10148d68a1500de01b4035842b1182231c22b88af0fe6289450e88f5177935e620284171af148361bb8405082e482e79588c0a41317e431152078d2248162e387e6a407210437388eaa403068c0d288d4a3ff20ec3c351fd863a0d728edc2750652476a8fdc46d23eb23ac43188e4a3e70f0c8bcc10118d5443e080866518a13d5623688ea9e9f23d48bc4d49864e09d24fcc3c303e612ca4bfc275073d0a1647a828489c707ac394428588c6238a08dc31306121232037c9f523ea0044007800d1eaa28747a789f9221e27d40378a01005600bc6a4848d091e0cbc27189dd23fe282408d87d112fe0afc12283d323e5046e0378a01221e3d3c008800f001a046c31b8d49091e138c4ee91ff141247f4246828505ce279c4ef8021138e0cc48fd920113da19bc50881d1240624dc49586b10b0e1bf2901c011001e00348c18a0d13f2046c31b910f00de28047a78d49091e0a1424682e709c627748fe91ff1412271c19891fb240217e43d289df0042248c4a1804b01a218443a484df0522092448952018bf23d3c4fc8011001e00348c18a0d023618dc887806f1402279c4ef802101d60734786838d0c4616bc1249000a3ff046c0378a010022003c00686690cc227640ec8a10a3fb3d3c4fc8011001e003408d910f06ca0e2407180ed13da19a451a51fb8022003c006811b0c6e443c7a7806f1402075c8cc8a110cc228d28f8c3650bfe2252142c011001a003c27189dd221e01bc5008f4f1a9212341978f55143a47ec122828512fe271c13f91778e9a27c644488be92ff00ac01787d10571138e887806f14023d3c008800f001a460c5068d49091a3d543d191f123f60c244f8917709c61d443a5820104fe1ccc12d834112de25fa4f8c011001e00348c18a0d1a9247c48fd82450f46443c0378a011e9e12341978f55143a00ac01782e3066e2f844f88a190f7a0ae28fdc9f9221e3d3c1c3888d117d47e62d185dea3e3443c0378a011e9e352424682e70ffa45de008800f001a460c50687a300de28048878f4f13f2046c31b8d49091e279c4ef802109ca1854306817f112617fc2fe860b12560e1c10089129a9327e4008800f001a460c506811b0c6e443c7a7806f1402279c4ef8021082610448bb87fd124e35243d184e50c2a1834449860b1f7608041c34d4993ce01bc500800d001e00442028413004210448bb87fd175a26d44958943117627e48c18a0d023618dc7aa89dd1a9228448ea89ed0cd228242fc8d4122fa0d9406851d583b2366c8e0c7050b4a17728bbc06f140200340078011080a104420989f92306283408d8637221e3d5450e8f4f13ce277c01088bd1112222c44688af1a02183c3068389070e28944ee84df09ce02bc4158d491256284448991f104aa45dc51a4d4993ea00b4017800d001e00441bb8f55143a27e48c1811b0c6e01bc018802b0cc219bc2f78a0913b20f7c2fc80eb0fa235243115147911236a28a2c4d91751300e2728c031a013d56008800f001a460c506806f140227e408d86371e9e443c4fa89e713be008444d8a150f3a1fcc8a38e0b22862224445888d08261d343a5860f07120e1c26f84e7015e47027a7c011001e00348c18a0d13ea01bc50089f913ce277c0108439087647e42098411090a226c50a9145003e1e743f98f4f10b63d545085145a3f227e40378a01087a28942178487023618dc8ea8a110dfe1a9c8a251d5a3f210140378a0113f210f451288f323a947e68fc8a1d00de28044fc843d144a10bc4fa882b11d647d40378a0113f210f451291f9143a20ac008800f001a10c44e0842f1182231c62788b10fe20ff44d7868f0fcd47e64fa889b1c16285208dc00d001e00444fa811b111a226444d8a0d142a23044fc836306ca224c446806f1402279c4ef80210826104445e87fd1256250c48984df0c1a184c32b80d0a3ef22346d451f5913628528f9c9d9232303ac1c64f2789be1832627c4050022003c00688c1118e382c45887f1143a26bc41588eb0dd21b9c04c8bbf05aa1a3c3f5411b989e28440068011001e27e40378a01023610f4512842f13ea226444d8a0d142a193c8f98f27228b20ac4754f278022003c00689f5113228346278a110c9e226c50a806f140227e408d843d144a01ac016802b0d4e45148c88d9b22fe27b44588141135e1b8c79351f3801a003c0088a11085e280400f89091c1623942438d18989f01bc50089f9023610f4512800d0022003c4fa91f3141a313c479801f113628543f9879d1c163d3e0068011001e27e40378a010862270421e8a25085e01ac202848507fa215c4098f4f11d5313e08d89f900de280421e8c4f144947ce4fc806f140210f451288ef189d046e08d910f93ea01bc50089f9074e443a08fc9e713be00843b987710b622e4c5d684e7207a087c801860d023e184a8c1c89913e9046e4fa910f13f20e2407089f500de2804035802d00560044007800d1136285408d8a110c9e450c8f88a350c5e1a9c8a28d9b230547c60378a0113f2279c01080eb01da46647228d411f0b139c7c280d0823727d444d8a15001a003c00889f9071203841c3806f1402279c4ef802d004200bc08d848f080a104c208837723e226bc6288a0901d603b431e89ed07a6271c12491531a9d47c6008800f001a17ec458889522fe1ccc329863d0cae28644ee8a3518f6) (ReplayFast.packedGroup 6 0x21dc43288e0823f265422a41178022003c006811f135e46b450a806b14121804008800f001a271c3c8923914021ccc016921100de28144ec8117043e27d41df8a0d17e2408c1c88e430ee247bc8d68a150f22279c4ef8021019644e41988317052604742494391a35a285410f822313ce277c010824f05022e4c499900b0721045e8d68a150022003c00689c7207a137c3c88733140a27640358a090c0248e4500921117e240bc08b8d40a05f01ac50491ad142a408c3008011001e00344e387910e662fc44f389df00423e9406591eea04703a48174117819e0a441478117204640be35f8d5a940b0044007800d005a27f4037411f8022003c006802d00de047c4fec3bd13b5047e0358a09235a285433f8011001e00344e387910e6600b4908806f13b247241df8a0d12fe28143b8811f205e27f410f8291022e3502817c813104220645128a1d03a71b4c8e8411fa35a2854908923914020044007800d138e1e44016806f23920efc506867f13b228148b7806b14121ccc3b8881312fe17e45f88d5b0d4e40bc84b81d3023e208440c8a2523a228728b7c33704460a3a84bc06b141246b450a8011001e00344e387912472280490889e713be008409180cf0196408c249828f062e087c89c5023a35a28544f389df00420cdc19890231a9d40be353806f0022003c00681cd0d8e06c4512848f11d6102c90b4a0592fe01ac50485f9235a2854008800f001a271c3c8873317e248e45009211049e092c4fe8d5b140a07340d881270506124a502c24f049627f42fc91ad142a1e444f389df00422e4c89c80cb0c220e4409184e70502074c84b8be093fb279c4ef8021241d25fe0358a090bf246b450a8011001e00344e387910e662fc44f389df0042188c72180e901ca093c7d28b9309be13344c1874b0b0615a21c8d1ad142a17e430884df0f221ccc4f389df0042049409480e901ca074c7d282910526088c198811e830b1e44283809989ca4202035d1ad142a0044007800d00de06144bf8a11221e27644e3879100d631448e58661233d01ae8d68a150022003c006802d00de484491c8185205e28944bf8a110d9e443c8e483bf141a27f42998a1d115e27644e387910e661d8c4f3806b004203841c88393021245bc0fa8099140a13945f180471a023f4417581250ffa489406790d8813319848da85ef0c5a1cbc28c88791d5a02624bfd02f144a0044007800d12fe208440f89db2472280401691ad142a01bc4f389df0022003c010800d077e0ef450689d903b222bc6cd8705117a450c46086b90b0e104c49a497fa05e28944bf90998d4e315e45788d092ff01bc8d68a150022003c00689c70f221ccc016897f0722315c31a497fa05e289403791ad142a0044007800d138e1e4491c8a010e661d8c90889e713be00844bf809704ea0e7c070810113b2076445787710ede3b944688127049e446414188bd225242624bfc76312fe40bc512806f235a2854008800f001a271c3c8923914021ccc90889e713be008404c8305247627640ec88af0ee21dbc77288d1048a44641cf88bd01c21ffc3fe8127175a0a0c894523b80de0044916c1011f5618d43348528a393003c006801113b545be4bf882d105e0262817c18513fa01bc008800f001a271c3b1846d0dc625fc475881322de007c91c8a01235a28543f98e6093fb061433f806f0c2e0044007800d24722804016921113fa27d41de89d9205e48b4512502f881610dc45b8ddb205e123c41081cd239148b69089239140227f42058011001e0034016806f138e06144fa83bd13b246b450a87910ec601ac371922d247628443308a05008e472c1c8810911ca05c438c8692a4770044007800d138e0764526848f067a10bc50e897f22de23aa916c06f235a285439986e30c5a18bc27e83911d261dba0c2d239140248b44fe840b0022003c00689af245a27f491d91ad142a1ffc008800f001a26bc916818521614876023921c830b27f445c91ad142a1ccc4fa818506ce48fe2fd8894830b27f40379239140246b450a8733005a0044007800d077a06144ec523ba472280420588b9117d061645c91ad142a279c4ef80210bf6139c26f889506d2244c495814f03a6033c0c2522d801a004400789af00de48ec217846d245a28942d088b5247228048d68a1513ce277c01088d511a61b0c4108933117a1ffc3fe8927247b104c460523b801a01ac3b1897f02e60034008800f135e22c478c5239805a01bc008800f001a0ee44ed497f80de003c049810912fd48de36188d4a46b04241cf5233860a09d2907c0e901ca44e2627c533003d2ef66b88376805f05c4349402d989e00b4008800f001a00bc5de920ea46312dc2598879120148a63009228a45f172c2ad4c4f989e003c006801113b601b4035802d005e10a41bb4c4f805a0044007800d005e313c907522d80de11ac2348098a45713f472152298d7a1882627cc4f244e2892627d1ad142a313c0375227880a33b2912cc550bbd488e4609221911618324f8c9f11a01487e48f8048a43b140429b521b888224d290cc8b50d7a235290bc46d1381485630086a90c41484e2bd882d0fcd48468d68a15074201bc036806b005a00bc90889f506ee101421488c1115e2894627c46d189d48465de83a1001e0034008802f005a483e1bb89da9af317e444a4bbd9af2)))) (q (q (q (ReplayFast.packedGroup 6 0x473e1e79048a087473c40d888b11a1180e3018a8519f246ac54a4dcb9136412250ac149028e030408846258fe22202301ca15153228a405580a513ca14c46e58a9517ae410c93a87890f861eec5388a9d24ee18943108db909fa223c30286031036156428784d7134a1d3c10f890ea4ef28546e5927501c22a643dd8a9d0f8629c43c48bd720862a5405580a7014a49e4536814124fa29e407780ed24ee135c8528558a4ef032493b8610a4fb029405381470112021c045927b877a412293cc0e115321eec54e87c314e21e245eb9043152a02ac05280eb01d2039453c92790ab2135c93b860ca4f313f43bc861f111630ec1cf52779452026c4f2888b111e180c468874f103a206c10f8b94a4eb372c05580a500d2157c2b09273899e13e2821c0ab014e1a9c35987291521372e50a8a99015602943da856109ae353a50ac617145202ac052809b13ca49d4939863d142a372c54285f91aba187c27e85090a1637142af84d70f961f1c3088a71153a40d440a88d111ae22240d690429b9728a405580a9013627942838cf70c4a417c445888f0c0a180c4098815103e23543b98a9d035a200c7d28dcb110149ce30b927324eb1d8c05580a501161e243cb9271150949ce2fc863d115e1b143638a290136279430684d71b8a183c70788c1030616241768bad172620843ba83131dc9285650a8a94a4df1a4c5464a158a661e343b18617145202ac052809b13ca022c70787f10c7a17e4307860d142a135c2728813150a49bc2ac52718abe44d42b0526f8a5e134c3f3526d810a25c412c4e698152029c734526b901213bc934c7e70b8a1352933c45724ce06245d05267913601c422b83b906ee0e5c1fd83fd042e061c11f8297096549962058af4a4c70d5c43f461b9126186a7fdc88d071603b40758387035a22243b885071d9244e4499821f123e3fea930c8cd0d95497e445925d8ca6354a92dc39b1a920e6292cc01b01b5495e16b87eca4ab107420f8076a4a724744ea468591621ab43424bb98fbe0bfc5dc8e6aa4a311bc927c84311d54936185908aa49716740cc80769f6b181c7da5249830e05ca923c8b50d02441446a85ad035202c40bd8317125a24dc5c98957122640140ab924586ce2252747c8b50d5a193c6f6860d09ce139488288d51fc21bf40d483171d1d490e3de924184ce1dfa699c7fd1a6548ee7cf86fd0dfe17340c08934a473145c3c1521788ce2392908c847241f119447151d194f200540098017145947364698c4324020c345c94c038ca6300a8e5c5ef11fe1cc28e4c029004e1d428e1d1f106c6244a657c447173e0e1c4098caea29b453434949d994da005400b801313b146d62eb8a1ca35b2d1c8348b0ea1430cec49a49ab89824282006c00d135543b600690eca22300348885141801a45027f5c00d1fd53f660068fd89fdb00347f64f45801a3d127abc00d1ead023e006808e9e8700347a1408d801a023201fc00d007d02460068090808300340204f3b801a3cea021c00d008529960068a64901b00344064e6b801a39aa76cc00d1db101de0068076976f00345db519f833206341ff5185916a1af446851838f861e0a8b5c58d0afd445e17987eca12f204c3c3502f85e20b62650c00d1941402e0c784b89cff169488b4ca19026205453289d6944b082412d4a1d8d661bf250cc88d112202cc46888d30ede1dc4260820b0626470a50ac8af117a230446888d303060bb43068589125e2724400917f0362224405983e50ede1dc42d7820b06260dfc04289309403003402080430f121e344eb88290f0127d62b484cc877f1ccc037802d077e27d24fec6230b5e1882016cbe1148200b24facfa517260a3c1738bac877f093c7f2877080df088c016c21f175100861e084571cc50046231800f87820e72006c06f0022003c006802113ea00b41df83bd141a195c4ec49ed8e2615624f3c83f230900860068011001e01bc016802113fa27b24efc42f1ac500ae2d385da804300ac4fa8ca1001a003c008802d00de0ee45008413144a0efc50691ad142a0eec4e387a513ce277c01088bd1112222c3a6874b0c1e087c27384df01962ea2015c9f5194200340078011005a01bc1dc8a01082628948d68a150776271c4f389df0042411c01589dc942326d4036c0471fa247e429b402b80562864037802d13ea0eec1dc91ad142a01b43f887f3143a20a43dd916b1421328646391ad142a32843a49222994300ac50c8011001e0034016806f13ea48441df8a0d235a28541dd89c70f4a45dc3f887f3143a20a4650832f1c421d3c8e68a11805a01bc4fa83b9140200ac50c87bb1102172c2f78df11421388644488c0994346b450a87a50022003c0068f4d051e27741228cca944b0044007800d005a01bc4fa83bf141a46b450a83bb138e1e941dc8a0104461ffc2089176941322243a64a0590521f9a4cac1bd02192186430872c92ff1ef4634439190263282015c02d00de0044007800d00560eec4ed41858a0e180471041178a5218d2035c0e1073d00c62e58eca805701ac5048011001e00344e39239140246b450a80310056045c50885f9230628144ec867703b206144ee83910c3e39fc38143918022003400791ad142a271c0358a092306283450289d9030a277408b867714221d8c018802b0d4e1acc3548a2512fe13f42ac855d0fae) (ReplayFast.packedGroup 6 0x22bc6b38aa11b8a23526eccc9b14f137162e78aa502b60224043808b0d8e1b0c5448d21151a199494e4d1f874e0e32248c6f7013627944ac892703ba10442484ca9866a4282338c7fb0676215a2e7c5cf02b6347c2fc8dc511de2a8447b8a811bb2135c8138ca90ce22a62654ce0314f217e405380a50c1e03240a08149107603841c98ca90c45409e0ad8d1f1bb219bc54284e519f5347e54486651a3d37666a78dc58b9e23bc55086370c7a347e05580a71512348436c87288ce3029c052863d1b8a350431180c901c205022e7c15b022628a404d89e50e0e43a431b86710cde17e45508a851a3e2a743d48ddd09b2183c6ec8a990a0e33dc31186a7035e02bc9438a791bf6204c3ba8e9104a22e5c48585cf20c937ee35388e09bb30224043808b1076238435386d3151a22c46d2c681117a365e2b191569a3f43a40ad87070cde2a142fc86371b5a347c6fd8a989a3f056c383866f150a20ac05480ab11061fc46788803152928664148884836702ac05488311b2d056e6b3815b14322a9481386a70156029c3968dd9250e29e46d285f914da18fc3068a75256a188c260860f019e19fc38386170dee026c4f28aa10cf214c41d681b3118222f42c482ed00c6347c4d08363256f45fc274528791ca118c94352b581c203ac95a8a78a04f2864552815b1b4a17e4536863f1ab2188453c80e1204e29d495ac8e518ee4a1e2369286a04f28645528089010e022c3698a8d116244148f08a750296101463b8c67250d28660ad80ab0152029c4579027153a286439686a711a2204c441927f8fe222f250cc15b0e0e369430b8d670cf2409c54e85f914da18fc0448087011641244578a29015602a404d89e50c1e1834707927f0fe22a6444388830f1236bc4098a191129409e4578da502b61c1c2fc8a6d0c7e185c05580a7013627946b386791872498453a90271502261495a86a70e5a49fc70788c115321fe42098bad24ed4ad693085311452026c46a88d11ab2188430f8437087e204c40a80e509fa24dc0428a990efa269c3da850f152a002439a89311129409e5368da50c7e17e46b38aa124c222bc61c815b0e0e185c33c85310dee02ac05392b50d4e1cb493f8e0f11822a643fc82ed232e20543c99026a56b02a405388d51ab210bc53c83b909754ace0458089010e4122958c89920914ab640e844d1dc94a1648e89c30d9526162088984a4c303a43638620a37b0b9442b50279452026c4f28063175a26e45c991bd249a216270ec3c11cc533e62d99026927b28a404d843f08822e4a0d9c88d1452026c49e415b9b4a17e4536863f0dee28a404d8089010e022c67c8a8d02b6222444688af11662a9453e88f30da623dc4778a8115420ecc53a860d09ae06cc70e8a79127b03ac6ac9115176627f40d8893d24c138765508a9d01560294475881310762a643c987710ede091427e8507072e2a141dd855b1c13226c3eb41b3885e11b45d98a7882b733e46d285f914da18fc30b809b13ca382454e88f911fe23cc5508a81154a180c33c860f0196033c30688c1117a36d42c482ed12362eb44ab815b036649dc70e8a98a4ef28a404d90251726379e21f8de590423b920d9c0e90d8e480422081b299f322c467c8aa511e6382454e4cf99b4a1af445885f914da18fc67c8a951452026c4f292849b4b2a246f28aa11bce36928abc7f10fcd379e93b88ef154a22bc6f34de594da33e454a8657151228a404d8089010e27940459157255a379435386d90d9e2a9454685fb250b183c30688d109be491a6f2c65722ae4ab46908a890156029c044808701161ca43308a850f4613946f28aa5117a1fcc3fe87ff153a23fc54092af25324a148588a8ca50b2a240538d2101561ca43308a8509ca1ff43ff87f30d261a442be8a210dee026c4f280cf00c624bc4dc8969244a3f4411281ff135205bc94252af911e1cd439b8d1f0c2137964798de4a55b348454480ab014e0224043808b111222c44578a8d154a1b3c4798729153a19843f98d0115094a6e2be929aa2af195c6908a89145202ac053809b0112021c4f2808b0e0e1cb487486610d4e1b3c5528a85151a22bc2fd860f019e18348f088bd220a1a0446888d509c20bb40d485ad22ad4aae3f888bea55322cc20588bea54f104424652a58b4a16cc42a52a3887a2eca950c57d0d212e2e3db8b8aa53b02ac053929d0e514a7e6348a70a53b1b3c3018a88a53707fc4d44e078afa05bc1fd82d7135135d61d38d750766381a94cc7a317c54a5e07381cf024d4a560e786fea5270b9c2465291873e0a941cc528f82de1002946c63d1a414a2e2728a84a513250c06842c5858a0842943ca81250b36d453e5283a1b21772940c9b50bb949e60b786969b6302ac0548db09a0f02a40538d06a4ef198c38350e995121b64874526f9d3609ca701c37924de227c30b837924ee380c24183db14e20e843018aa50156029c38388f3153a0cf47ad8a7d24fe1ca41b69278a4df2a4403280690d4a190c30b80a7014a0224043808b0bf2183c064814101c204443109215018a1a9c937527f8ec6226c5eb52798e0e029c052808700ca237436983fd02e6035406281409c07185c1bc8e0324ef029c05280871429482631e92089fe73fcc31146038c7a180a199c0a9014a09a41e382bc848f0ccc1238292a4eb029c05283bd028d)) (q (ReplayFast.packedGroup 6 0x28a404d89e5215a428485f8a8509ca3e7c838891d1266275449382eb05c634f441150718b9a41c285fc15b1522132c69088131a7628a404d89e50a3a317c80a87870f862a741228a71103645bc10f901aa1434284542851d18be40543c387c3153a09148b38a70a1432f8c7ef9027911e22448be467b8c062a2455084cb0c6e19ec542902714da0404818c4e50c2a132c05380a50112021c04580c924f604fa813caa10c062a2433d815b022619f2703c6b72061363e0ad8a9103b21764382467b82b62a442658d21102634ec514809b13ca147462f90150cd21e1c3e18a9d14da0914538881b103a0ecc19e90cb22de0a3c22090be8c07056c5488aa109963484409873d0c2e1acc3018d8f153a206c40e867b1c0e044c33b4e07950a056c54886430d66132c69088131a76026c4f285f9215a46d430f84fd0efa1e1c3e1824514e20ec419e916f05262eb4490804a8cf72a740ad8a911542190c30b83791452026c29885d90cf61c0c08981d1126e253405d84fd0efa1e1c13487dc9b1f2a84301815b0c2e34844098483119214443dd86749a771e243d2929e9a43132c69087891ace2a843d2878d0f3a29c454c8a9d105231a25c6c7890e7a019c7038b8d1542363c54c879114e20f2469d8c7d98fa09026c7cb8d1542352c6c78a710f4e2a125c6c7890f4a1e343d18a7115322e345424e078f1202a4052889915421e943c68a7115320eec6744d2182b62a4470a8c5702b62a442658ee5086e29f42178d210112021c04586a70d5a2a34349869102de409c1cb90a11c0d43a62be8d04a1430224043808b06da4122813c2451fde2a64137857d13513fbe39987709d631fcc54e87b91bd5380e31c8fee9bf3084c11f4dd98fee249a6afc7330f222f4a265ca79087a056c24188c9015602a44578dc509961fcc54e8d5f1106359c48244cb810e0224045815b152229e46608a8d1b8a22bc2658a710e7a376454e853317ae39844098d810fd215f46828c9b0d4e1a4a6ecc15b14f229d46e288af087a120c46480ab0152357c4418899120937163f88e0e9b3310142058e8d14f9357e40988d28997132c6b04c7d8152029415f82130579214605480a500ce226445282bf057a084c12044cb82b62a4453c84cb153a2144409889f09062324514809b13ca31f454c87330f1a207c41085110fa22a144578d331d8e24cc46084110826249a682c08700ca341400c82d702e134160448067135205bc16c4cc18d5a3302681c4d30a5114460ad80ab0152144263ec4831192056c05580a90f7a14464828884899709f453c843d02b62a44514809b13ca359c55083a70f3a31f4265865d03b21444247849305ca0cd449989371726258c4b78851102a213c78583892302038c12d9005190708043a6485194f210f477244cb95420e9c21e8aa102b62a4432784cb15121acc2fc86030c3e235c33a84fd102620546858a98899729b413e861709962a1433488511bf2307446b4851902620547588a988a2310f435c81d110a1132e0ad8a910c9e31f43ce85d909ca14ec29a8049123e268c265851124be3022265c4e502b62a4432784cb0c192a5640e885893f3340c68249298c021af467b48fd803205c2199c0471ad5056e199815b0156029c0448087011617e42fd8a891a422a3433286cf0e51173e46a81ad0c41124622b8e688667173c552815b11fa19945448333150224a436286c709222a7447f893d915e02ac05480a71c1e23043f88405110612e4383c8131dd112462e78aa502b61994544870709220ccc54088af145202a404d89e51c1e23041768405232e249c49992ad21ce29e453e845713f124a6383815b11fa199454485cf154a12444578a29013627944948a9d186e383c46088d111aa18841769197103a06b449a49298b9e2a941998a8111fe22bc05480a7118233f446a48fd8e0e0ccc540815b014e029430780c9127a0522383c3331502173c552815b0156029c0448087011618dc38388fd1542180c946865315121ca494e8a85151a17ec494893d8112021c04591ce925302ac05380a50292051c064862b1b32184a248c5cf154a22bc45e83331502056c3fc8589153a23fc38386370cca353c54443338b9e2a94457815b1abe18dc332866f15122a142fc923d21ae056c6af8665151218dc2fc85cf154a359c55088af1872371408986f71452026c4f284911252246c5d6893312ba24f493b81dd1dca2a6440e830d153a124c1d883a714e229e43de8332925310444578a29013630e445f89330ffe1fec21f8a95153a3b94641882115311246494815b1abe19bc5428665151218dc2e78aa51ace2a846e288af02261bdc04d89e5123e25644d9892703ba10446bf83b1074e29c40248a791bb22a647318333085e1ef454e833b0921376645787970a0e22fc29c87fb244935fe20888bf05ce1252494c15b1abe199454485f90cde2a1431b85cf154a359c5508dc5115e044c37b8a29013627941d08c391afe10f4772919914ea0f4c53887af21ae24a45c98933175a0cdc2484929813627941988fe50926123417489289aff056c0448087011649ec53c4d5f8b9e2a946b38aa1090622bc0ad80ab014e029403380650c062a2469087290d4e357c64d88d514f204041de8141085a3a8c6bf4d5f8d4e180c54480a7014a05240a38d5f1bb137162e78aa50882) (ReplayFast.packedGroup 6 0x173622985cd01762a940d98aa111ea2a041d9815b1522076432d81d5008e45bc094815b1522196c514809b13ca033c92f90471179173605d8aa503662a84418845302b62a4432d81d5015602a444288830f7a1fc453883b5008e0a441118d0109ca3f4c957445381762a943d1879f15422a740d9c8ed0365075605d8aa5048a1a1454281d50f121e7c70f877e83ab02ec552885114f22e340ad8a910d0a2a1432d8245015602a449e87870efe13f46b087bd0f7229c45508249049a011c29c85370b9a174c26d8453024e07640ea8a810fe223d444144539452026c4f280e701c62e520eac15b1522196c02380bb1452026c4f281d9039e07545c98085175a243c4cb822301c60d947a6874d024a0e2417282dd111202c41f884529b171f9c3f484d30a4e15fc3718d050d2535863428a8502b62a4432d8a9d0bb2091449e901d0f0d320e39b8c829a9728a404d8cca9a43056c5488a290136039c08c8703254a332e9298826927b02ec41d8aa490a302ec552883b0d0a2a144288aa11a9629c402387a702b62a4432d82450f0e1dfc27e87b91f062a72428c08b0112021c4288a81048a02ec5528463072e0ee482448518d0a2a1449e804701762a94428815b1522196c12281d9024e03841cf842f08da369c24749f988c6339249ec08b0112021c538904901762a94428815b152209141dd8397085e11b42318a7d20a22a02428c3a1076a0ecc5388a8108c6398a342c2450d0a29e44288aa113f2056c54880bb154a19ec54e885115421974665893d01c20e7c2178463150207642498a75067a30445384ccb817647fc552493d8a3a2a242fc8cca8d0b1a1405d8aa5048a03ac49e468581762a945c6824502b62a44342889310a22a8432e91ff199713f428e862315112e361d68d608d0b0914342493d951214748ff4685871210bc342485181762144552468581762a943428aa110a31efc74e468581762a940ad8a910cba20ec47587870d4e13f428e8e57151119ee4188cca81770224043808b01764122248c8211dca0c4c7f743cb81c2309205dc3cb1542056c4578da9153a01a403286a501762a04053867b082e124453c8851191e29c43d28e0f0fe20fec5d086850fce204c4148d8b15311a160a5815b15220224043808b0ac61a148748a8c90a3056c54888af0112021c045842f1dca235440986a70d5a2a3434983f91cca383a248c3b9092119ee0ad806900ca1a9454883cb1542193c45780bb150202a40538a7d0cf629e41dc8851102636ac469485182b62a444578da9153a02ec5408a29015602a404d89e5127a383c48387f1209e22043f490d91e5919ee0ad8a9114fa468c45780bb1502232405480a70112021c1bc8b9f1e66120435b867b07423b3233dc44706c222bc514809b13ca383c48390611d921ff449a451184361d321e5c3cb15323ac470743cb879602ec5408089010e022c2998a9d11f614441e890488a2322bc05480a70976132e21788d2879702ec54080ab0152204c40a8a9d11f6220c44287f10f9a33c454240bb8e7a02ac05484cb1a42204c05d83cb1a962a6440a8a9d0f9e214444243cb94e219ec54480bb1a421cf405580a500d20f2c54c8815153a144454286670f9a44ec939855e8a2302ec69083cb1532205454e8813015602a467887f11106228444043cb89960de405d867b07962a245c68d210a22204c0ad8a9121262a1402384e51fa214dc2ec84fd153a1ee43be4d238fe21d3233dc15b152219ec53681d90d66132c05d851102b61bfc548467b8996348405d8511102619ec54c8d23238a2a72691c15b15221ee43be84fd0d66425233dc0bb02b62a4435986171a4202ac052808b0ec6205454e8a3d150a19cc3e68603a27644d42af451182b62a4431c837902b62a4432883ca8177056c5488aa10c9e056c548867b15121acc55086031532132c1bc8d21103e208440a8a9d1192120c40985111a461bfc3c6815b152228a404d89e503ae07640e889371266253449380bb0eda141c54287d114e20ec48b74d238bf23dca33dc15b15222a843018a990f1a1ccc33d8a6d03b241c43a58fc302b62a44550860315321e3433d8a6d076607648388be11a263484410881f102a28a404d89e520621ae446780851266124c2478981124e0d040c18d22a063056c5488aa10c062a643c6867b14da0ecc0ec907117c2344c8188d21103e205404d89e50e06459c5d689b50bba14c433e516782b642b454850d982b62a44044808701161a9c3568a8d217f43a4349507182b6180c54c8d21102a2a744098483119202ac05490bea063056c5488aa10c062a6433d8a6d03b20ecc6908815153a204c24188c9015602a481880e1024641c485fc7f1119542862c38704a0e30ecc0ad8a9103b21e34399809b13ca2f843a58d1309ca033c27390d923a940c60ad8a91154219ec5368d758c5e1a9c6cd48cb920a220a33dc4cb020249f426581010cd240c4542460395423484265815b15220224043808b0c062a2433d8d751b1e232c21f830d09260764536810124ea41226c7c15b0c9e2a42465c60315122a8433d8d7502b62a442658a290136232c45788d518861a9c35c808513023eac317862d14da038428e81d9024e2a14249848f008e363c69dc2e50681232e3018a89154219ec6ba84411a42233c465815b1522132c4098d3b0ec6))) (q (q (ReplayFast.packedGroup 6 0x19a42b0406580ca33ea044c6b71901021e17482e5051d01960458089010e412444c806480cf085411f40658112021c0459049014e056c033884b12121fcc0328a6d01762a941e7809b14fa029645988bc813711747344067814e2a8405d8aa5153a23d4540806707622824538406780ca29b495980a7153a02ac431886b0fd23cb41718089010e022c5048a7100ce22c445980a9151a29f43dd857d05ae2a6468289a901aa031c07c8a791a0e36da033c0a701762a9447a8a81014a1ffc3fe80ab1e5a01945368aa11b1e0b8c53a8a7110c621ac3f4873d1452026c03389e5118236d4202841314fa246c5d682d7128a248411f8377077a29e48238a85009636bc3dd91f11532034412886150e920a4253ac06514da28a404d8089010e279404580c901aa48f430791ef124e3eec94d8a8c941301945368aa12566363c54e80ab05c61ef43e883d315322a1439980a9118210145f18a0189ca196e10d861508a703241bb40a9950a497c55040a59542363c04480870116412405d8aa5014e23d45408aa105c64aa453e80ab10c621ac0328a6d01520294044845314f2196c1d38a9917c2342410d8a7107a60ad413d89df85ae1fa232dcaa101561eec3428a8488a702ec552806514da11b41de88eb117a0e64353888b01c2040468640ab81562a846c78452815702ec55280ab01521fc4415888088a702ec55280a711ea2a040328a6d01124aa453e865b14f211b42298a75077a22f41cc8397118e222c07081011b322a247f9827488a70194536873d015202940338453078e31f415f465b918e02ec55280a711ea2a0455083a706f20b8c9548a7d0112101453a845314e2342454c88310efe22f4122926f111a368a229c2e300ca29b405480a507a60afc45e821b14110b8e0538aa100ca02ec552815b1522026c4f287890f1a1e8c3ce87a515322a1454e8a711bd6333447a867b0a3a145c54082631512280432180ad118e450c6a08e4508263e12053caa1014e1e243ce82e2814f2a840328a6d01762a9405480a70cb64acc4ef8453079e29f425e88b31cf9277e6c78a810cb602ec5528bd714e20ec40328a6d0112021c0458c41077a29e46848a99117a222c44688b1151a277c67a4d0984a2390c45e8d0789fa09447f785b101762a94514809b0112021c4f2808b111a22c47fd838b151a2a240708bfe9883196c9548a7d01762a945eb8a71076228a404d8089010e279404588bd111622344588a8d188229e44ef8cf5153209447f78e43070e204c2d8842f11ce3fec6844cf590761e1c47084fd0d4e1b8c30f8a8893bf091413c89df070d310605d8aa508da0e5c4718d63048a204c7f78a9897af196c0328a6d07a631041d38a79255222f453e88890a222f5a620c65b255229f445e806514da0f4c32d80a9014e0294444888b111a1d3410d82b5048a2f5c53c838b01c2051c09f8637179d2f5e05280a9056a091405d8aa51a7211b454c88e310263fba4c8c261072d24f62188d3e85c70b8c54e465b81762a943f98db11539173634783fc88a7105c68343d18a1644ca0d9c82b11ea01a622e88e280cb019454e81b315321ccc05d8aa500d223b46d882e30f121f34945874a85c702ec6d68aa480d3056c548865100ca2a740d9811301762a9404d89e501162a8441580690fe21ffc3fe8db10fce23d45408d9b0d4e07545d689b523aa14c42728d030cfa353c3168a8883ab033c91e888b0c1d01a60ad8a910ca206cc54c878d00ca1ccc04d89e519e22f843a588c7117a139c174888b1166183c0678bad123626d44c891d5082901960ad806500d21a94044808701164ac4171815b0fe61cf4033884b00d2204408980bb154a0224043808b154219dc6d481d51162204c54687e914b21b8c85f42e382b62a440d98a990f161fcc3998cf1150a1d2c26f84e70ca2135c81b8a290156029404d89e50ab213f46d4888b0c1e231c3b980cb019e320c67a41d583662a643c5815b15221ccc3b784fd1fde227c08980ab014a2f84680874b10aa215c6418a8509ae137c2e882e304fe08942ac89630cee268c30b850c8367056c5488d67154206cc54281d50f8629c43dd8a9d0f121944514809b13ca1fcc1e888bd09ce137c444888b0e9a447430780cf00dd0f463f983af9d7618320eacd6703662a1405d8aa502261cf441d81d48667007427c41d582b602ac05280690efa317c28b867709f215820d9c1d50e7a1d8c5eb80bb154a019c034853108a606cc54e85cd15420f44540833314e21f04408808900ce022c034883b0fd21f9c3bf877d09a6098c7ff8527135215fc0b78c4086670ebc19943d18b9a2a8432d8eb107a1196e05d8aa511e2358a1e8c5cd154202ec55288f10152029c22e8a7d116629d41e88e7d097917360ad8a9103662a7444f85d908a6196c05d8aa50fe61734540890903b2215438188131bf5173639e889f0a6206cc2e687dd153a1fcc0ad8a910bb2114c05d8aa5171a29e442a885b061a24f25c6c4631c3924f60d98a9d0fe6056c54885d908a6196c0ea876301762e3449e8d210716352e44688bc927b056c548865b0a7216c494b8d4a90a3039c09345cd83662a743f9873d00ce01a4408815b1522176422985310ec62f5c05d8aa5011621544098d8b0ef906ce05d8aa503662a842e68a710f7a37ac342d25f1179174e2088d1322ed) (ReplayFast.packedGroup 6 0x15ec3f3859d14b1424e44c88b115ce22bc57988b315be090c44b8aeb11d636fc90188a9209141be44c88971e29416e2238adc9fff111c1b0838e9cbf03dc04643c5915e30ea121c899112e2bac12185c7115241241e28aef0fe6383c57986e91fa5339605a8ade91f722bc64d48a9907e210c4178aed15e61f3e2998aee879307140e38398878b090c40986a7113220ac87442439132225c5758ce50fe21fcc3f387e91cbe2bbc2df87cf2092071447d824315ba0e6445483c5079221fc78cc2ef06b1090e44c824315e61a9c78c8f83954a2b7a78cc89919ca1fc43f385bf0f9e41240e08e5f04862bcc4578f1891f7226467287f10fce16fc3e79049038a225c57587f315de397c1218af3115e1a9c45288fb07322b8464d8adc8f9f226444b8ce50fe21fa44f08aeb0fe62bbc121832106320b5456f8f83016a1f3c43f88a5056d3e0e44c889715d633943f98aef0fe2397c1218af30d4e23e48864f4d80ca1c4c0f88ed91105339644c824311e3383c57948ed84ca339205ec0bd02ad090e44c824311da238c0e38e5f0fe223c48248e3520b523c644c88f09cbf071c44c87e70fd216fc191904891431fc467842439132397c57486a715de090c6c48ae28487226444b8aeb15de1fcc12181c7114223c63738fd29143226444b904908de119483742439132225c72f88e31142228c7c1824311e21b8c7ff48f1912e22647a68ae90d4e2b9447886390fce29642cb859b1af6155a7c1c89911c6228472f8ae90d4e424c3be8ae509fa17e47c1513984c60aea89ac10502d6031a86cc2710efd397e44c8e5f21b22b92899c5c314d94476032816f02ce05b42bd85750afa412403b89db05a62ee43f4832b1e920bf41fd5119913243644708af3115e2354217910c977301942be857502ce05bc03b8bb9011d443603288991cd62b7c552909115ba2b841e2839706420c6c25a84bb03222eda86cc89921b2443457988ef0dba1b7c471904908de1194863d0c715bd44363538899112e2bac8868aed0a662bbc88c87cd147a2b8a88cc6a721b222648868aed112e2bac2998aef11f2446488dcdc510f944662fc85ef15c618ec67b510da1b21a9c44c85f90ec6443447c87b90efe1df427e85c322321b54824831b110a17bc571863b0c3d446644c88c90d4e17e430b8a73146e2b9c37a819d109616b645788d511a21a0418b85ad19dd443644c889715d6471457750e998ae2bca86cc5c70d4e226486c8af30dbe210c82450d99026315a85fc5070f1e31c2844c467210b2104824507d95be0d8456e50478c721aa437e5031916640761b0917e848722642fc85fb15ca2b9c33386e304853f460e184769c3f1a64348818d02e123c62138fa50aae134c2974243912e2264316862f206622848188f851f8623c42de8a9509a6158482388eb038629b470f8fd906460c747e880fb009e3cec10c824305fe40727e8c0650c5a134c2de862f20662294450889711323f440288a8900320adc34982410b1e41c603886a4a0df2bbc5708aeb15be230e20587f31185411e44b862d0c5e40cc81888f10b7a226446d9047037a1f942018f139e26416a830cb190fe62c5282dc8bd11662b7a823c8431fb140de0628170a06701944728e5d11c140c644b88991ffd40be5708add15522b7c1d2843120a1407647587e903860c8c7ec4fff9fa63c4e7898aee9fb3019400991109fa722f44588ae69bef1ccc6fb4fd180ca444479d810b1c3e41ca478c0650c5e2284478889711323e147e186990d2206f4062818d1e121a940b8859d1fb23f4c2b085190a2a3f448884fd380ca225c44c8fd30fce495c92885c5002e27427e9cfd316da33c459d4fd980ca455c92b92510b8a005c79d4fd395da37f45714fd1807a11bc16883fa9f873e9434c8691031a3ebe2ca86a49f4b16d42c585f49f0b109c34c8691031a16643524f838c72187a7b3c265072d07e60fc81fb031e013c0a24e6b80ca0b547354f63832a10b27a6c5c30b7216fc2ab8a590b361f9a7a0c2451fdd3cce23991489d9b1bac6184ebb909e1232758c6391aed3a763758e7f8a3218b273ec52f1cd315742af859309f1397e4778c4d00ca198c36c862f11c218b472ec1c317b5387e032847508e629b400a801700263cec88888ab073537ee02782be9bd7013c15e4db1865228a26d7c1090c5d28a60328a2894c31e445304caf86c232ba6d6c4831ec536ae1d292a28d4301940c480768d3f1a7c03986a09b4f22bc8194da39f0242226ccc8912385363e32a906e80df009c0374d8b8f322f4a6b3c03b2271358645990609a7f00e47d24d398ad649aa690c09f20f9346e50b8fae9a1b22dc72e4d099166241a683c8b31ecd341645c90849a0719347cf4a418f22290267dc5c71e8133d63d78f4c99a31e4482d4c7d906a490a62cc0a31cfd310645a910c97af00ec88c4aa5916e3cca550c8b71cbd2a761e0918895330c847ff4a958b7a340a548c215205d2a26062911a950b135c2ab4a818b7e1fba53ec55d0b6e158253cc065002a004c00b89d694eb019400a8013002e28c2538ccd114c92656062899494cb01940098017002a2992536c06518b128a600a8fd89413193c91149e58772118c1cb49a9888e311a171c1d11a35056e35686fc8177493454a40ab89a213ca054c46d072d029e08083bd0735026e447860e8117)) (q (ReplayFast.packedGroup 6 0x168449981af01ce368a2eac4db15da2b7447c88e104862bc44518aef085e29cc4f98b7f075a23dc233845d08ca2aa4574904915be3efc2d088b306c2341c48c88bd15ca1fc475f85d4923322cc4f98a731f7e090c5788a370bf2468445e88950fe21ce439d87e912160b0484645d592da0d84459824315e229cc51b862d0c6a19a40708ae3071e095c12a82c31b4224cc0d583f289b72b7447c88e104862bc44518aef085e29cc4f984db11ee119c22e846515d2412456f89e11f7e34246328d0712323da41d583ad1a2e13f428d8ae30bb2175268bc77d0f6e22722eaca7313e617548ef853892330d8463285a114e627cc51b8c47071209143c384fd0a4a146c5728ae3176603bc2ec85d5126614e4495824d1246012226dcadd11f223841218af111462bbc2178a7313e624245708b7f0dee36d456f847108de41242d08c651a9a136c27e85250b7a2b943238f830baa3f4c785891b067a2574249889d04862bc432389191a2e17e40ee80ef0c453f4e8ab8f749e172b0c1218af10c8e29cc4f98a371256248c7858aeb0f6e1dfc68b824500920e1c29b888d09b23662785c7f31e153e0e208833b09193dd620988c69e173a8449580ef12ce3c2c1c44ea1924e24ac49989671e16463a48cc24315e2191c53989f30f6e2b0c2fc90d723320cf43118e4f0926123407781dd08223dd226dc24315e22bbc53989f30efa1e1c1228387071a2234448889306c60d94070863515ca191c4c284db0e7a1edc561923d21ae0cf4495828f12ce089a26dc53115de27cc51b824315d61f743f9874b0e9a09f426d8225123225a26a6cae30a361df43c387b5048a2bac8fb838698cb090c57887890f521df428d8ae291f30cac84488f897b307cc39748f995c20cac6da8adf08e24212451c82b11c223d457088a308e222a2451c8e111ea23e4451904893c32ba41218af10c6e197475086590c5e2aa43168ae301fe146482448f995c211bc454cdb515bd228e47088f511e62ba41218af111462bac32788a8915b1a1c34081ab237122a60328ae11b6a2b7c53989f310061fa43f382cf05ae158c2bd856f0af201dc4ed8ae71fa605dc05688b10bf6478434386810c1a0bb40d581570b1240aa451c2430e7a22723dcc83711c1199e3e888868cc716fc3f343d988ce119482442af8dae1b6c8244243913241bc57782af0f7220a43bf8ccd04862f6457983d90cc6228c47c8ae90d662b9465985230c5e199c3f887e90642085c82488a7820a0232331c89920de2bbc15787b91052090c5ec8af3223622648378aef04862f645798dc500ca22648378aef055e1ee466685b710521dfc12187e70fd221fc269858b0642085c1778a990afe41240468077223a1a4c006819707fa180e0e180c687b322648378aef055e1ee441483d915ca32cc80a86030cc6228c82c889920de2bbc1218bd90cdb3714579460380ca180c44c83d915ca41bc57782af10521ee4666852304862f64579862f021204140e18add1e763d5c7c14603855e22648378aef0f720f645728cb310521dfc1218bd915e629b48248e6b04e22b7c5528adc87b322648378aef055e1ee4666882904860f6431b863f0c7218ec5548ae915c623e488c851b0bde41240f4872e87b322648378aef0bf20abc3dc8ff4855f22641ec8ae5048641bc5778bd915e60abc44b8aeb13e629cc5768e15102622bc61e842f0c721acc2fc8733146e22546a78d411c1e230426f92470fe210141f28ae70fce2b7c88e83fc855f01941ec889920de2bbc121889715d62ba447c88a715c61f3433685ef115a1c9c39781931db221f444388a9105a41240f4860300ca0abc02848a791320f64572863b112e46ac575466b889231921ecc899048641bc5778bd915e62bb433583d91c1d22969548ae08ccf090c44c906f15de2f6447843d98486199c31685150a3218bc44c906f15de2f64579889715d61fc41ec87e70fda204c45490490212041456e8f3b05ae22aa1ecc7f10486199c31685150a3222648378aef0f9a2f6444b8d4d0fd222944f088a707b222b447c8ae92032412416a832106322b7c15b80b4a0332264121862f0212041479d82d7205d353612186670c5a1464317889920de2bbc5ec8af3112e2bac40988a90fca412408481bd03862b7420188ab973e2b7a453c2430cce18b428a85190c5e226407f80fb20920b4c79d48a580ca22643f887e9112e2bac3ff87fd0486199c31685150a3218bc8378aef0f9a2f645798733115e29cc4f98a37114a21f443f85eb06320bbc2bf8077209205dc0b08109020a070c493800d15ba3cec1fe81ff15be3eec3c7c361112919ae032889915da41bc5778243112e2bac571878f21d21fc489d8d4d114e228c455866b00a6406454a863522ce21f48b7c5b520ad459e44c889715d61e3c121906f15de2f645798733115e29cc4f98813115220b4824876f1fde067408485050a022b748f88b96a0332264121906f15de225c57587330fce1fb440988a9105a2784824876f1fde13f412286350576042480c8ac29a9b22645718aed112e2bac3c782430e66353289dc89915da225c5758ae30f1e090c39986631a9b18b427e8a951a9943a644c8aed112e43a4575510d8e661d2a874ccf115c5424e5cf8adca0df212c8378899112e22cc45788b115be2bcc573909308e211bc8248841174a) (q (ReplayFast.packedGroup 6 0xd3444052ff86360d6a872d19b21c94bf61e18c6aa5f7119c4714d9d8c861acc45788c11b3a30f297cc66f014e04047cb8f0f196e29b297bc87910d60c0a97ac423084201da979c24504a2029c58052f18d261a440b392ef8aea01da976ca5115314bae9748aaf074e2aaa974c3b3075a2bda973c3f307de0d9c1b4840f081a2ea2971c33d21953e3e45c90e725c63e3c972c81b0d8223427c7c44b1a0e22e47c752e3a1ce341c45c88d518861b0c7c7c9331f1d4b860288558a5bf123419a833d109e0964161877111220faa96ec2d300294b6e3c3877f0f6a149a96cc84711c54b5e43b872aa5ab106c20c8076a5a71ed453852d185ae0862967c457072d4b3656683b116414b2e4698c4319dd4a4e1769292a3d30ba48f452c987460d8c1249180a58f0fe48d552c5905a20bc00952c38cfe4b0678f88c0a57f492c569879916c9492e3c687a515a90196032924a801b019400650ed80ca43b2888c0652221450603291409fd701947f54fed80ca3fb27a2c0651e893d5e0328f569e8701947a1401580ca0052009c0650025005e0328016901b01944064e4d80ca393276cc0651db133860328ce080a30194028405380ca014a5edc06517b501de0328076976f01945db52bd85da46c295dc24315e2226c5b452b98bfa17fc5cb52b580ca0fec1fe82cf02ce01da959c7bb10664ac628d8780a55f01945148013002e00540218780a5471ccc3c6874a9afb0f1c6be4dcf8c8e373a94fc3c71f2d4a764798c4ca073019400b90389c53019437386e91c514a6e5ba843d16554a5e315810ea51b4624448838aa5172bfc1288b5ca4ab019492a528786020bfc1bb527d8bf2190c30786ff206a05fc08a81db01a225044ad527b8d6617e43218e15115e383c3068e5511aa23042c4831705da369a93bc6fd215a4a0a430c62d0c6a19a4085485f90be218281dc065002e40ea72ec06507361e0c72e877ea4eb1704939c69917fe1a44935c18d1d7d494e060810aa48f11bc1fd832511d53b6e0e38edaa48724ac6ccc88d1b3148fe3208cf6a44b22bc4588b58a44722bc5ba51d596d22c9c5a88b6b1c962ae28e7c7ed0fce0c9416c51c380ca00540098017138146e61d38dd2a3570c8c16c518984a21e6c3b951778b7a134c2bf51678d3a1a4a89dc0650aea01dc88ec69d22370584349414d975a243c066814d017d2fbe3e18beea233041c1cf506f845a3d2281bc01b021940ae42388ea9d1f37b42fd88151d1d3afe0de9036855f136c5798dc50486136c579842f115e23543538ee510260abc2d08a7313e628dc3f3857b0b7a2b9c90c86ad0d862b94574862d0c6e19843328ae3113a2aa42fd906f1c1d0abe26d8af3085e446c3f88ee5102644ec26d8af3055e090c21788af11aa1ab457386a71dca204c44e911b0fe240ac57286f71d7e070c0df86350d321a4c54a84d30b1e1a9467181970fd244d44ed82d7042a2b7c3b087b701690abe26d8af3055e383a846c32b22390abe3f882af15ce2ba426d8af3085e29cc51b88af1dca310c46a88130d4e4234577881d0fd20c8c824819d037e247434989c322321b22846c24309b62bcc21788af11aa1a9c7728813113a0abc5738ae91d7e459c0e181bf211a1a4c31a911915c9459e26d8af3085e3b94409913ba092447619187e8a1d31ec43bf508d80ca024c0df86990d262a54269869d19c61a6c3d880770ec21fa41678a90855f2ba41218af11d7e2b8c32984db15e610bc53989f3146e22d490c85fb1886234c46a8ae50d86423415786651552446c44e906fa3de478486b906f0e7a033c1768b9300c643a288dc4db11e1380632987a31c01423626d8af304862bc421788b511aa1b0c6218ebf15c6194c53989f3146e0c145c9906f8bf647bc8f090d71c1e0bb47fac18317593afe75f8ae520de40ac57484db15e610bc90c8ae70486446484681bf209229b4191889d0fd23fd43a9877f15d942368468692a23301941218af10c7a136c579842f24322b9c53989f3146e1a7434d8d4f00ee227416d88af1dca383c39e8c4311aa23042c486c7232e249c031893321d3272c40e8800a11b136c579842f21131a9c842c8af11a941be26d870715e541660b38400a057136c5799019885e22bc61e4ebfa0323afc33084db15e610bc82481c7038618d466d851d0a7e15245768ffd09b62bcc21782431e163fd43b087e9115e2a44604845b15de241443e4ebfa03241240e38ebea0330cac1938323200e2bb43f48f0b1feb136c579842f10063f4e7738aee9e17090c44e42afa0920abc75fc1c30c5d32ee0808cba9bd71b5c73f4d578fa237aa6a6c3ad15b9345e0e381bf0d25319647f926296ff229456f48a39aae0e6a26dc4db114616fc46f87e70dce2b9c48cc7f11d3123e640c8d669147136c46f81c707b24124570832308de2b7c3f487f1255117561b088b9247d136e26d846315c211b445444db91462bbc21788f90baa136c56f847108de11748248ae11f0624624f0c25104aa089248cc06504862b7c7128aef113a24644588ae7174a15ec34e91410fcd246656f8a7313e648f445e87f10ff21f9c3f4891b0ac615ec2bc82d712ae2b9c04885fb0d0e1a0405681ab02ad136e2ea84db15da2b7447c88e111462bbc2178a7313e628dc1b08d071b6a311c1c48ae104ae23dc233846515d241244f08fbf1a12) (ReplayFast.packedGroup 6 0x523646388c111664182a45c84329130b243f4548782d60232a12cb6916de50945b954859d2a3bbc6b186e911b247fc3f4832114c9501e1328397073e0f1ca035483908e099c3c354819e923d1aa3fc9030e5a06d40fa547d960214cc582547b8a662caaa3ccb0b087a2bd2a3bd2dd0fd151d616687ec9e6f1a5c79b94738032473aa36c16102d651b403b547184a24eda6a1cb2f16422c947958d42a1771a44a348696940b42ec50287d8a8df109c3f3546d9fb60232a35c399072e00fc1358fd8a8d30704a0054679566191c5585465906a0d3c9f6546384e20e7aa30cb610ca22afaa2fcb0d0cb22c4a2a8c5530aa21c9aa2ecb15086e2c9aa2dc5990d2151661a78882a8af004c0b8502fa05e2ba2a15c6a70d31508e36885c894d3508ca158a68a8ab0c8c18e8302a85713443f6908d17220fe434c81c72855514e23786e7002d514616787eca89f1d3c5b5544d969a50bc6a74dc196d637045ba544b8dce210477554498dc618b2534ca69288f1d5c66f5445a11a0b3c3f487ed0af62122a21c1c31fb1508e3ab9422a8832bc4572942d8bf250b2a1fc6890fce171c424543d9c2a2c3aa1dc68911be1f9aa1cc3ab17614f9e00d857d27cd50de34e8076a83f0254a0f5435961e03ac556543386562382a18c219011d50be32b863d15652f6647b8bd8a85b18f4306542b8b8e005aa11ca6928461a249f781c719be007467d8016a847508c5344f03859a3c0c00a5429838606fc063808ca84f102c57054258e663702a11c42719be006c9f35421962a36d4593534786564d1aa0fc09709014f9e34c818d037e05c2534c75714d2109c3f683f90d2d29a63ab8a689847004c6114ef19de2004a534d3e714d14ffe5b48b7727fe2dbaa0ecb01075a2ae2534c42727d64fbc5348cfb0d2129a62138a690d2d308e61189e8a837004c2df9278a8332de436894178c7a4c82055c58d0155505658b88151631504e75f8694a35b2bec8d68acca82325dc4f5540f812e11daa06c90511061f52a05c01700263ceaa04cfd9020e147c0215407818a0432a02c013003d29a600b801314d213e2a01c21b0569500606193e4a7ff14cc5b953fd8aa2164c27d53fb80e601d421445418a82133c27b53f9845e0c0a9f3d3e71a2e423400a46278c4e149a9fbc33d164d4fd61688218a7e711bc2388014a7e3235446993d5102a4f5a9f7c32b0fcd4fb647f8882a7d7071c0df8694a7d311d42398014a7cf15ec3f3933f0d214f960c48170a7c716fc90253e1970a2cf45a5864116c14f7e115821881bb05140a3818f01b94f762fc8b48a5174a2c568530988c64c229edc5f9161d4f662a985410c59232e1ac88caa79f4f3c5a253d796ba1acc5a353d596ea2d243598b5ea7a72d347228b62a7a32d2c3598b60a79f1acc5ad511fa23e18e431f8ab6a23f2d0c3288ab29f97447c44a844d1f954f365cb8386a7974d048e88a79002631b481c89d11326266401988af0f1a22f44608c431d8e12449e4c7fd278f0bb449a4c4f989e27429e2c077278715d47a153c18fd2201476c93bfa4aa41629dec1c3037a100a9ddc1bd018a04429dcc8ff17b14ede3c68feea76b193c31e8b630d9e2d329d9c443088a2e4a9d8c239275f0f341bb53ad839e1bfc0d78126a7571b6c36b9341802a4d02883c8ff220d4ea62c985990e614e9e3f9874ca74b117c25d4ffb86ae1ef415e4bed84a23fbc2d8888d1ff60e2c1c38ec90a1a06b45f653a3905a20bc7ec53a1910621f418c82ef0f920d629cfcd4f0c1a17ec5a0539d89d6156c9cdc58b09a94e66115913899a717bc66953978c021aa4321861ea72b098c9aa53938efa1e1c3db8272a7231f0c9c6538f820a18d29c6c83b18bd4e2e3d4833d1a794e2611a8376a3bf075c0ec91dea70f265c22a538582fe34826cbcd970d014e0e3db877e9f0f053c7c34f9b87623e6a9c0c32704e54dfe213855aa6fb23d4471537b88ea1b7c475537984e20e7c9af862b1e8d4dde1ca8786a6eb25440ab537382020f0c1ce537184ca0e7a9b7c47308ea005a9b6c34b05694dae23a8103073d4ac642292b0a6d309a45f7536788ea4d9607e839ca3c720c48f153638afa1f9a9b0c52300854d7e91a839f22324c2c9a8803ea6bb195c3298ab0a46b11d491a535b8a4a3934234846b14c94d660ec8b62a6874cfc9a153579b621e0a9aac7b70f054d4e0848461073d4ce6292846108be4ce29a8c5230f0d4d3e1e08c24a69b115c1fe534b84d20f043de8e5d1c394d260849332a68f0c74441534591061fc46805343838e171c19593418026005c4f4533f8b8e071c1958014a3d347a419b8294a67b041c31a5335a66a0e6a99dc46114da0ee422f8fd907354ce600a9324a66f032c03753358f0e4cce41f883d1fb14cc641988351fb14cbe442887d05f60d62996c96712554cae37681090ef618d2994c57d239d4c9e1dd8e62a64b148c292801300854c8e0c881f4a643005c009801514694c7e1388feb0c694c7641b8db08813102484e456b8ad617242c984d483ef108c0fb531b8dd64c5298cc90911c947e629b91f90a754c5e202837686bb0af415d82f706b94c5642088eaa6270eec7b35311876a011c0924de1876a3782987c77f04e229c2986c2f706b54c2e42288471fb14c2648488e0a60f015433a8144a60b226c5b5513b8daa44ea981c82f2603)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b43499437059e44b438387e8aa7b005400b80132642191c4ee5527aa4e05b434c85752a7954fe4098fdaaa7b22bc4608405055e4ad2a93ca791452005400b8fd900264c844e389dd0a0e17e467b86b318da549c40987e92a770b3ca96d43725e1549e7728775085e0944a8ec39f145954568468ea8a86f1a6ca1b55078cca4ee26dfc7c729e222bc6df54f1a4264ff408b816d0d322a5431694418c6a03fc33e53fda11a4ff26dfd2131b7e10bc84688d3022e204c0e187e7287f2a5431a4dbfa7fa045c0b68dbf22ce44b49e253fd905e39aa08bc0171fb2045a838c4592a593cde4108932868724cc4bd834294d315dc00b4a0580ea41c23e2c64f2a391ece88180768eaf05bc5d0417191de05c4a9385990f6505c647787c514d23a540b84553a5ea0c0a27ac01702da1a620b8c8ef0f8a549c2cc8a690eae13d4a788f370036134434c818d1d7e05c403b81b518322eac50282f305de135c9fe84fb1f0a154c3979441120612cc1e7942f289a50fc8e295069c1b18b43328e0ca84b50b45a348ef8eae1f1453494252a2a23bc7c254258eae549c2cc84f9003613ec2a993fd084e13d43e28a6909ae1e247c286990d3a545479894f102e206d439788f311ee511ca125515aa4e16643ab84f90f8a3e1434e84270d32006c27d855327fa53c40b88095036a1cbc79694eea9e3549c2cc87570f8a3e1434e8077084e514279ccf391fed52ce02a94b2a9c72c6ca70cdb51659511ea718db529c150fe9ee860c9e63313438c94489e5f40e4a1693208f9b20ac5c847bf808600fc31947b38f661efc27d47c5a88e549c34487c50f9a1b8c3708f2f0f7e53ba797c7cd0dc21b8ca2387c52a4e1a242cc84fb0f6653ba44bd2d507fd1f363e686e90dce549c3448599112e545427c4897912e511a3e6c7c5288e549c2cc87cd1e623cbc27d87bf287d3cc63e695270d12337ca5095308f9b1f14a2395270d121ecc3e68f310fcd1f36a2387b30f8a549c34494f08f8b549ca2387c50b321f3427d5539962654de6da8b24a93f0c94a4f55358ca62ce2a23d4472a4e1a2426b8b9127c6528440995312a6654d400b544da89a2ddaa9acb790dd21a9c62b94c8aa671b843728016aa631b4436a8016aa5f0fec18c84b4aa5b0d3c25c552b8c7618fc558552986ae0f0425952d7a5ae1ca2a93d44709a2545aa92c40b165d548e583843d165954865938c9b1601547e132832caa3b194c59a4b87970e546e1d383ab159154662dc85c71105545e83f92072a2b528400b55118ee6223c91f43f787ee1a3c6e186a708060b3c16a8077032a5454a88941aaa2b275c00f89e92a27205462b45cd8b9a53ba1fbc3f70d2d54460e280c6aa1f20e447a9458aa1b233c3ba550b8d221a4c2c6816700ed28163dd8a04aa0b1a9c9a091d111f629d2a7fc5c30b8e1e1aa7ed3f504da0052a76d29b16093bee47f8efaa92b2ca421e8b02940b1ef450254859dae01daa23d447290a154c3ab84f6a90b3cdc53494ed24f2135c3ab84f70a8252143e687bf292a495ca7594491456391451a5495a4f223bca7e54858eae13dc79b94ed24f252543dd948524ae274400f91c513d152163ab94950a8229a4a4254958eae13e42c08f3709ee53b493c84d70f1253fca4a87d124ae5412a84cb792a0f353c5a25505941a271c4eb89d10066266451587330c9e18343a7888b0bfa17fc03795038c2a060c46054958eae3cdca76927909ae495c506808f01220234a4a54ff9e6e53b493c84d729a253faa80c491126953fe92b8a0d285a28d2a7ed25729d553ee9fa825f189d53e631e8b46a7eb4fd400a54f79672191c5a354f590564f12a79d257012253baa78c6d129df1f9ca50884887ef0fdc3f654ed8eae109a797c0971e5d53ae0478091011a313aa74c5331629539e1388396a9cb2b7ca09caef15da3ef456e4ed3a82618ba477c8ef1da53cde3ab8f36a9c750b458754e1a85a2c82a6fd4db11815376a248e850b8a14a2a6dd42715bd536646094d7911222cc5868b17192a2c3aa6ac0fd1fb1534e44488b3158e2c5c6c58af4a9a31b3c34854cf916e42447ee88d0a8cf376c570412f872e04bc1cf510ba8ce442c3258b30a99b28a47ec839ca9973fe430840c5818a00fa7fbcff7163953267fc860ca98f2c5c21b8b28a9870714a6154c5887a2c2a9e8d3d116ed530e0de8694a87b526c46853a1a7421fa26a1cd431bb650f45895231a4620ac425c52078af6481aa60c2c9068e0c0aa5fd2dd286152f696e8218801f00fc020800ea9772c4c3598b0e9fbb3f7459554b984d6476aa5bc57b0da21a42a18c7e91b6250c44244ddf95c62ba46ef8aeca96b21641738854a85f50bc5a5863f157d0c3e1f8830f07d93b7e0c58edea9670f6c09f54b1961e2bec59084312359402e0ca900aa95f01c40b2808f05b152b67c08a8ea957291458354a9896a12e41eb8e82a65b4cb411253f7a7ee2b4aa53c361160d52960768d66a9472d345848ac10bf23c32060c0c1007d3cde66f84271e6e1a42a50c7e7064a1fb2a4fc3210f0d527658a8b9f1601526e8548815160a52665528b18a1532c5c5528b02989f004c6274dc196d642a46e04c4f94f200546279340a92f0b24a4b808e9e6f337c27c842700e601d479b549784be0862a4ac01314f200544e8801f29271fcc951549184520862a47c0931091) (ReplayFast.packedGroup 6 0x13a430880cb1572077433793b9164e0ec46bf4551915e295c5498a130a62212c3c4855116b64f3c35986b70d72193c70788c105da403c4108085126e2e4c4e489a71002563c2c49012a01f295c5498a13217a1dc412792f3201e2ae22a8c6a70bde15441d883b5164e2ae45ebc66f27711546457867f0f12284c5498a570dee2f5c4698821188617bc35395972b360b6ca1b92a7164e23fcaa5855103e23b6403b85750b3d4a9e19b92a6ab2f234c410881318861bdc52b8a930d4e19fc5a290f10cc2560c9009597164e124c580910f0c5a2ae427e86570ee60a0caaf559b915e295c5498a130c7a56546a7858911792f5e45788cf036242f43b8876f049e16bc5eb90f1200618f46b3889501663502accc9a72b1d560e47f85ef0cc2560c3938807286d36560318bad13722e4c2ee92010e0523be3c484d71b2a23ba4cbc2f100cd11466ae863d1af217e40d680b90c3e0e040428d67132e0d9c228521b8c9e383c72a904f257a230280dd23d243529061d886b90d6e1accacc88d3104224dc4d3958f20364a4c520559987621ae435b88cf087e42f4ac989371482088c17382ed12460a54526804aab2f09443b98eaf07195656363863d172656445d6557f99a23714abf55938d72406aabecbb104a20d8cabe5591a32e2302ac7c009049614343b9558d89ce1ff43a5557d8ee60e3430e81af2af9562e47f958983e6334aac3c1b5030e07d2ac2c5ef0cc21c9aabfc67f0c2e560c409957eab0723fc2f786610d9e440cac0d4370e4d55fe468876f217a3b942d781b12afb406c878557b88ae0feaabccad317a62c02abbc0e1024d55d628a8042aae74cec25a556fa6760e62ab6c5ed00ed52fe3298b0c954f0ec41d98aa6a8cf519c56f4d91874236447a9541396322e7c5824231846236fa9f1cf2128d5416e34c818d228108c61189546a0ab03e401f4231913608c26c8c0d906ed31fe39c876e846308c47958c7f0eaa1e2482d85310f96364456f80b520aa1b3c3a9875928624f8a82aca3713e629cc5778f2b15ca55bc31e85f90892112c61c9054a7c74f8c936c6350a9218ba6c8caef20fa3da4a098a3f14f62c5c5638af5102a362c12892ad2376234439c838b0eea18742d78d90a0b731fc11887550fb6416cab687530eb250c43ed8f2b0f1255bc217929127c6408413e837924da23429f1c107021200fca5f857b27c6387a936ca73146e2bb4571926d15c955c60c68698aadb3cac3aa8789161a2c5c58c88150ea61d64a18865311a6234421786a7252203847378b0f020e04244e08e1f0af652fa82dcc7f04623cacab6905b2add49b6362926caadf4084469556d84622b7a6eac6470a0e37547374c7f9b7e226c63f5567811a28c404783b9299955960b2869298ff31fc578555d923a26e4aae4c7f8462200c90987c70f921e2463f555f835e557a63fcf2b18fe2b7cab28aed2ace2b0a936c5071dca32543ba844908961cec9365567aace204c3f4956b15c60abc5728507073e0384904556b842e476aab4c6471aed559e772842f089610dc53989f315c62b8457285070c8e32548128e6f0eea1ce407082451a7e0e7407283c3155155965768ac31ed241f482d8bb115b9558e49b90a78e7644fa63fcaed18fe185c795867f15be02d437b86cf221e2b0c85388130fce15f454a933d0c6a0424a3b803ea14f234c8538ae2aac30ed455450a78892112c5398a371552197c02388d121e231542828538a127093c8534c7f9e56424c63f8b16a1273da405a86cf2126204c3f38a950c6a03847c98adc98ff41f47b48617147e29ec5638af504a22ec48dd838b089a038463f8813103e1f9c496857d152a253c3188c190c6a51dc36789c10cfa02b408980f298ff03844688c7f0ee9557e0d28126aabb14dc29c85850bbd556e56383ab15e91d563aa88ee84631d4c1185541a5aa4d32a76c8d511a253b440a9494aa47106417a83faa9e7240425e547f92061c9c337947ea837548c5bb5269a8362f2a8cfc83921330d3c1964c238dce1ee22e6c83711050fde2358469002908c60b88c2304621734a1889e92a824f8c1fb908d038e4d02424d08d038e550a118d25705ae556c2ba857b0fd208c403b884902ce42346e145cd9136308c8cf93e329de1a242be83f7211a071c53c941b002a007c40a909887ef4f8ca77857d0d1215d41fb85cca33f05c4611926928625504a79955d0aea15ec16b82310fd24bc403b8849211a467aaa0c16f2aa22f2c34c9445211a15d42bd80772a82004aaaec17113b650c62be84d50fce1714a775269aab650c4934555ba4ae0b5c10c857b0fd20ca44245431855e5542934d4310af649a40485431a9de15f4021808d011e00fc4eb801f286218d440a82cf146a4bc470a943718d9556628a84d4aaaf07cc3945555a21e2abaaa9c6930d22059c2b88076aaa305bc5e5912d07fa1a64a1b81992a9f163c352554da25a0032aa5d4372a09003600683fcaa0b1cb42aa872a9847308c6dfc89b15e5308e6df87c927fa552c16b82751846489c76d4c23a4264ff4aa582d7059e005c7ec9099115e204c61187e7278a10bc34783fd073e106ca82554b8fd2552640990989b7f36fcaa3c89b15e155060e19540aa8b06642005543802640e26dfc89b1b7d55060cb80c6aa4f17e46e74dbfa7fa484c3e387c90f1236fca938b852a7a)) (q (ReplayFast.packedGroup 6 0x17411887d90bde208c52083a107620eac1da827f0d9e1b5436888af23da509453f427f8bde208c13f8bd714e547b68f6942591fe17bc46888d5102610bc3d9869d03e2472c25d866f069e27628f6ca43164229d431e85f918720c146ad889511aa06b48f6427f8e661e247fa9573115e17bc41188d119022354409948504fe2c846ae85f9035a22548f6c937017225340784a4184621f642f7882300ba1e2452086cf0daa1b448f69013115e50923d9ced90f65567697a959d17415666417834f08b23d3425c5425aae61ccc7fa8c0111a2320446a8813085e1144590932111fe0d3c7a684b925ea2b928f6c09d01422a1c14988af0c7a17e48f688d0a02722bc6689424948308c43ec805d2026566445787892ae61ccc7fa8c010bde208c4688c8111aa204ca428a4108a22c82520c8d5085e17bc4118a411cb65554570559d87f6059c1b550138bde208c8098a72ab3333443c488af284b55cc3998ff518023204890c8d52183403c80d412183b2197485087050b0a4a8a08ec8b72241017602e86a704621f64298884b0f12048454b8a5b142e2b54457811d16ba4f5c70786b70d72193c46087fd0ffe5094abe959707560ed458190c11575565e7f28ee506160c4c147557d843e1d2430a860d03063492a12ca5b152e24ccabe8d1a823b1a9c7bd8b29076204727bdc5ef104622bc47f94851026219c416882f1dca29e421781eb1ae212e2411c80502e255fa08ec6f7115e285c52d8a970d4e14c442587890cfe120c91e8eeb023a185c5208b03292a3b94621882300fe3b2436488911ef626f2411c8af21e2208c8dd89cf11223deeac68bac823b3bac457923d142e296c54b8b470d8a1b1c31e85f9284a2eb4aca895b134a0cc421f84931dca077418a8293023a04643088f7b2411509627394248243017411887d90a62212c3c4812113de28cc537959715a2403c70784910ffe564aacbd5970bde1bdc53787330d4e1e2433f88ef2afe56643c48491201e1bdc4578a6f146627bc353867f074e3bac56285511482310caca8accab2f17bc37b8a6f146627bc39986a710961e2433f88ef2afe565cacccac911fe521496b881305b6154477255978922403c457923d1dd615444978bad188626045c983412b0306942494eeb8ffe104475a4a418bde198462881092746565c403886b2b010486090805d0e6608c43ec884b0f1223bc52083ab076a55cc668958f201e22bc3998ff518021a9c298867f2b2615447758c432b2a2d0aac9c8af0d6e1ae432789331b4e2304abec9b303024f8e2ee87049dd72bfc8608ab694832904ac78cd1201e22bc3c495730e663fd460086a70a6219fcac98b250aa23b94621957d102656541b78aff16860674574933d0c5a1554775533d8772146428a933b27c53bae1dc8eeb267a4cec52a946aab2f18b431785190a2a041ca3b87beab2755cc3998ff518021acc35b86b92b26566449b4a4189062414520958f8146027cac1ca8f0c9e1c12520ccd1201e22bc3c495730e663fd460086a70a6219fc6f785511482310c2a285552b2a18b45a14def915e1adc35c8b93247a2eb2520ccd1201e22bcab987331fea300433f923d14822eb42a88ee51886204c5c981a509260cbc6e28882824308c43ec85ef00ba1ccc35388ef1bde55fc5eb8120aae7093c4108feeaaab495495a41218bde55fc0904bd78bde404c1d883b514fe2f5c5355013814202743c4829304a229dc8098a7f11fe0ee497a948510ce20b4ab950138142027c80984928243403c3c4849119a222bc3998ff518021bdc353867f0aa2234c62188132b2a0dbc900948502420ec41d583b5164209feaaa8af682431a9ca4281af033a33443c487331fea300433f957d024209fc59054858bde23fc96b880722054b5e03b81f12a95348e97a845724ce52121b5c2cf00ed09fe0ce87330d4e1984ac18af7221e18b46288aaf09fa146428a81070cae1dcc518955f28ee0a04691412199a21e243998ff5180214c491e8493091e2eb4493840b134a563c7dd889506d602cc05680070a1a1dcc13f82830e9a04843f8860f0c6e565c5878ab32b3a50dc03b81ef25ad56761678fdb175628d2acbc62d0a321454a3b8042aaff20142ba869b0b3d404e050809f085e10dc24a8a7b080a0fec74683fd059e05bca1b92a11331403e3fe8e0e9bdf29cc3c487331bde3fd601d80390ee537be457867f0dee33442a888d31026310c399958d09223004353836f2b2a48040d78ae52b063dacabe8491115e3004399957f0cc22b847fa8def0ee53fd62498add0506443c55487698cae049a2a8c7332b1a124460088cf03623fbc3b780390b5e0dbe457959521e1017611887d916ca2b4c44e88af14ae2a4c50987890aa2223c807805d16b61adc35c864f1c1e2304306860f17260bb42c48ff480bb22bc807873b0e72223c33f876906de0172807c3051042234c2178449087e113458a8b271602105c5d09267077205b476c921329990dbe35385a1188640942d985af085e2d143ba8661048a0944580862d223231441cb8515008604241b794bc8ed3224445786a7033a48040d886c7035e234c5a288130ed21984ac1838f164e2c041d8848f0c5a102c62885190a2a2c54083803f25ba4f0202ec5ef0dee22bc52b8a9314261a9c29890f1126e24b431e959b133e244c4ae805d00c2) (ReplayFast.packedGroup 6 0x54fc118855315d554fe5758b1506a601c411a95e12542572c59395db1bb654fc4e855e19ae25084aefc3cd11fe305caea83772bae036aa06c57d09aa367c7a1436f9182383c3fe8ae90d6e1ae456f840f15da29cc4f98a372a0100be7a086a706de00ba962c6930d223afca1f402f80ba281495080711e565034017869302d64b14a448ef0a81b0d4c6b895dc8aa72814950805d06a601d411887d1046a577c349869102d615ec9628ef10be20b242a9940cabbf3cac11a8d712bba023cad9402f811a00baaeec229059a0c0aae5c23506a601c403a83cd11fe4bd4ae595d529820ddc77880daabb71a4ca5b816b00264b14a44436f84620dbc44e55d9809214eaaebc1eb0e3e4b149f655d587ae07cc25e55d38afa2942ae8c7bf01f618ba1b7c67f0f1201743e88f411e560b6c37b823506a635c4ae883030592484c1b78016aba308d437b835300e20b6c79586a70cfe35c418182cd059256ccadf86990af6004c1b7c19d2b960dbcae7cb172b9b36d459455cb91fe07ac60b436fab921ccc7fa84911802383c3fe95cb09ca44241b7855118855726ae48b0cab9752fc32995c99b6a2c7aadfc16b2426515aad9c9c1011a024401e80411b6a0ad41e68a749e8337141188f4100ba56cc57555b78aea495aad9c8af0d4e571cad595ad279e230420292f12b7e0b5c16a89d102de1a6461586032a8b15d49e5c19700ed3d06353805d0fa256cc7a094f127ad3d063c4805d0d4e56cc7a093cb25e21a9cae3954505ae0b54adb86a50aea1a640b789daab6f065c0b386990af6276c301d5510c06004aaa2d5452b6e1a92aa2c1672a894f2e3c4805d0d4e56cc7a095c727964bc2ae3c57d24264ff427a53cb8f120174ad986a71e824f2c43382a90562570cae2c0732789570e03b92552b6b065c1bb53cb8e661e2402e87d104621a9cad98f412b6a0f3420b95bf05ae0b549e585751916277401e80412b83500c94c53cb80ee55546918177085e116c90993caab7f4efc1fd8575085e3ff43f555b58f120174ad986a71e8256e416a82d72b6624143c4805d0fa21ccc7fa8c010d4e3d04adf85750b2a1a64441882d2b6956fe03b95bb2b7b059c34c55bb846215ec3f285f1281956e69df95b78aea1fb2adac16f02da31b44cc885d14614efe9df80769e832814ad592a117962bb416789db1fb652444098f40ab671a9c118805d2b5a2272ad8c813048a4edaad7d3fd002956b6ad5952caaff17b4abf55ab883a0d4c1678235060556a65528b0680bb371402e5039936a40e29b1cf5726c62832ad1c16f2aa230ac20186e505aa004a02ec05d04622272a2cd2571d1a232e2ba92d4909310fc80d44cb903e142c3b7405d80ba08c45b48b6f15b21f643c484cb11962c6c42488af19025162a42c3b9072d516666887332b1a32c64578a9f14c6287ca1288d4909301745b7823116d22b643ec8733099621245b08cd111962c6c3c4958d153e298c50f86b70d7232c296bc245072d32c6ab98b931a122eb2465c417119655545d083fb0aea568c0b682d52426005a465d21308b2116caa148498bde23fc42486d50da2550c4179458909317bc41192f511fe1e2496b948506aa204c416882f2a8607ac69b8bd3160d132e56c8b2d099621248488b1a909322bc42483c52aaa01d42ba85eb1962241446555a788d611a4aa15039972617740e88700909317bc411955520721b4442444cb82e21a9c26585750bd6208c9e8959f0d325694ad1d25702de2832265c6a719a205c439987892b462d849e886b70d72567cac684cb2b4b36d458d44cb915e55542658a9f14c6287c409882117262eb40bb80770d4a3f6c5e58a0cab471a9c81c8b1b2b43102c9055039a4aa56845e592a10d2228342bd82d727fa10040b69038ab4350dc1678bab251e1004506868d24ad4fe616693f8ab3f15f4aac4fb3a3e62b7a7bdd2d5256921768078eeb092237ba13fc09f0142124a02ec2310fb2017413f8b65142e296c54b8531109622bc42e85810bd6208c5ae864f1caa383c46888d51fc23dea42ec8af142e296c54b853110963ecc594885d16ba193c72a8e0f11a223547f087fd1ef71ffc18b8d9490bb22bc47f8f7b2b3e1fc4437885d11aa3ad47a68cfcab3f23fc2f788af1ef61b5436888d114f2204ca2c4fb3915e3ecc58b88d5085e4ad492a8aecab3b004c81d51218b461dba809c5750bd6167a13fc05d04621f64298884b04fe284c5498a57115e404c5ad864f1caa383c46088d119021bf417688210b0e3652809c8af0bde208c8098b2711fe17bc4118a571526284c4688c8111aa204c41087b3290a1a740f886cf23962d1431b85f908a21d9c30f5013915e3ecc58a88d5085e4ad492a8aea84ff017411887d90a62212c3c4827f13de28cc53788af20262b443278e55201e383c2488c810ffe3652809c8af0e66404c56485ef104629bc51989ef11a2204c40f8821290a235436784511599404e5378a3313de22bc468881f10423bac890427f80ba09fc5eb9012a84b34247c45013915e404a6dbcbed1b6d4f0e4d985dca02701744688813202601cc9e150138f12017413f9013284a234440f88d5085e1ccc7fa8c01201e334490d8ae92b3a2c4c4838f88a84b1ccc6008ff5164a47b6807921aa02709fc02e878920262f5ea568a418c9e2a3a465c8cb11060c643f5427f8e66))) (q (q (ReplayFast.packedGroup 6 0x563432784170906299c5118aa3191623044638a0911161fc426f860f0192553c1bb83b916122fb4693554f847e0854adc4c8b87c6288c55191b102ee3b64ae38177191601daa39c36712154bde4938bad126626d40e893e2a35f0b2c11792f6893700bca39954f080a559424d92a1179627a48d79328aacb066476c95c715e64954645c58f24ae322c4f45473a8e6553e0179501965e36d458e5473805e51cca56cbcb254227a416b8e8d080206fc0b38ed9265151ce5978db5163a51cc2ce88071db2063457993bf0fc61a62a39d45d2b8e52b4994947313d215ec64554f1859e1002a56c16d07fa10040e182d713d2031c34c81972a9d51ce994934113d20b54947545d8d3a50dc76c945d059e20b4417934102da1002a2ec2cf2b8e3f6c94789e8a84b0c644415363a0b2059c19183fc9e9b0d3c4178f4ca5df4cf431652c5858e0fea450d43706ae1a7476c95dd114254fc86193e72bae010291dc4b90e1e07cc02888ef0ab1486e00b8c6c9ebf3b644178f5ea1870f3411a82b4a0370f044c88f21001d340e3ff874d05d23ad2658d0c315bd1d5e53693f48317028c04e8a870a0e14e202ec4571ef500be017823100ba062c5b78b6915e21d5c3998b1b0f1222bc640958d0cb632c23abc7890fa22cf44578733190213945f1958d0e960bac3f888af153e298c50f88d111aa204c410842f20364d8c3ab8b2c831708c40c5889c941b16c42d38e00841f34cc44790d68317062c795802f046201743e88a0d041e2a5c52d8a1716722c5c329865b11a223542178317298e112c4508b5d2476482a506c7d114262a4c52b8b37162a2354848842f28ba22845ad8d03243522864118a02841f062c795802f00ba1f443c487331142320410787c5180212447fa94ad1419447632d9424941b235480787331a021ffc860921b223a2c4a107c8a103163cac017805d0fa21e24411820f00ee05dc64088d111aa20842178a030e66194c2729299004e403c68091091fea1ffc7c48a0c841f0b6c7958c8111a22354410842f041e28348488a4314fe27fc807911d9f123d06207920a941b27ec51f8a7b21822c2a107c353041d2286399818b1e5600bc02e87d10f122c3445088232122235458f842f14070d5c1e688ff25ea12d2411c5ed104522865418a4714062cd46da958d2435083e1e6842111fe12d20c5c8af00ba446c01788d111aa204c21795c52aa900be0178af1005e228458d805d0fa22cf41188b6916de2a7c5318a1f0d4e1e247a08b61031600bc3c4805d0462287c5318a9f16de2da43e88b3d11422c6c7a08b610d4e2834158820e9e831cccac68cf10ffe3cda107c171286e083a506c02f11421a9c02e87d100e228349e88a052589283602e86a7046a0d4c0388b1b115e3d0495095cb165a576c5068fdb1026376a450c02f11422bc20c5c86b10da201c0c58ed8914300bc02e87d1167a08c45b48b6f114201743e8802f0d4e56b4a7893d0a237201cad54f37915e1adc35c8d09284a249c79b88d2841f55fc03b820f2aca28327a0cd711b6a577c596486581b60dda32dc7ff081a3ad22a9c653163d0dbe49089b5009247e2017c02f0fe23d04152cf2b1179062ea1b872d030e1a4a017c23103162bac0c58f41005e0ac43538231054a4f3c1b786930d2215d403b816102ca4ca44e8436f80ba08c43e882b1054a50841e68f2b118210141b794730aea2a543468077032e350c063436f8fa20ac44e8822b24260ddc294819710c90a960b8957f286e01dc107956513a1083e88e932883173d040178f2b0f12062c10788c11c1e0bb41b7420f856205c4353957f286e01dcab286a72236276a0c5c02f1e823cac353805d03160a9410786930d220594977420f8f121f44795820f05621a9c13e865b0d6e1ae43c487d10562342479588c11c1e101417687fd0aa6484c29488652237446c994d21322cf578400a465b8f8a2d7459a8a0f14a628ac39984e503fe34045f187ff22da1832107cb0d162e33c410788c0854b01743e88f411e5600bc0c587c505621a9c3c482a51182383c20282ed0ffa083c6da840f0cb61acc35b86b928e615d454a868d00ee065c0638d4327ae2a1c5038a4b2a01350e07d867d0c59196e5ae8b35164a1ccc27283cd0cb62f8a1f7c21b08a50ac600e9328854b3d0479588c10f1201743e8802f0316383c107840f0ffa0bb420286a707de1adc35c85530456484c294886500e606340cb83770d320f3415282b12b760862432d21300ee15d49e287ed1e5a204c43392dd1dca1a642178ebf295230646a1455393ae00cc4cc89932a010fbe3e28b35141e2a3c5298a2b09ca249c0ff8fbb0c19083e3fe87c5161a2c4c4fd8a3f14f62c5c272885d0c2a060c95e418b82e21a9c3e8827d0f1255fca1b80772542154cab286a7286e4a840b8957f00ee1f443c4818b041e0fbc43188650e4e1cb40f7867887df484c95081712afe51dca369166841f275c01989dd1332264c51a84e50e66403c24886c50e9e4a8c1759594831705dca1b92a129a252dc349913b0296062c0c3953f2bc610dc954840b1dd6376c3fe83ef07da204c188820f058651dc4bc8999132624baaf1ca3114ea57864179476aa7f23fc60b455382ee1a9c58689fb14f62c5c2728733201e1d3c95182eb125e25a411281ff2aca2702017cf411e561a9c118805d005e) (ReplayFast.packedGroup 6 0x2fe2fc88151dca10bc5498a13160252740758e91255a105c1fe92091ace052c1b280cb017d15461e6878903e619bc0278149028e18f42fc80c901c2184490484d709fa3b942ac8551085e17a415192f509653d7e4578b6516ce20544688f5f15d5430632b8ab89ebf0f3433086cf16ca2d9c40a84831dca10bc7af8a01293a18b479085190a2a2644ab34a01879a1b3c20b882307fa554450083769ebf3b940d8842f079a198430b8a5715261bdc33f81f3009e443c0a38b01293a03fc956841707fa43c47af85a11fb13f762c092b488a300b422888af1b522db27afc34b03e6013c0a484b308b2500242ec6cf24f9097e12f936c8aa319bc1e681f3009e05242ac80d90b9617a442c8077065e430a228c1f5005a08c49ff87d50fae1544457873309061e24477849111a223546408813085e11447af959f07822174a4d44518a66297c50d8a9b115e1ccc228802e9ebf204c36786612b3e2174a4d862d1e422644021485d9eae568ca754551805a14cc54d87330dee07d411893ff0faa1f5c3c4867f201e23bc248855110ba22722a8c7331dca340c2a8485d8a66297c50d8a9b115e1ccc409881f119e21740178d032b2921763538a5f153622bc37b867f0c2e1984acf90f1033a06bc900885d1ebe2af41d692ef16093d7e33083cd03e6013c97c8cd502922c1407d80c104563d7c58c93e51ffe30ac12294bc9ebf2f7c2bd94fa90bb06bc50d8a9b0a6209f442e8abd0cae557c0918d03009a033c85b485d8cc20f340f9804f25f233540a48b0501823e4c1c6822b1632091496847cf8ff2383a0fac231005a07d4a2287890f9e284c5498a5716ce2d6c5938815115e383c3388ee511a21fe421f8dee8f9f1e2429988af1536286c52f8b2b16be217464087ce83eb00b411893ff0f1207d435386cf288a3f745b38b27168a20547af4fdd8e6600bc7fa84cb115e1f3e600873311a223547ee881510422a6c68190c083eb07d457681f504622bac0fa802d0f9d07d6016823103ea51165b6940da38a2d920fac23103ea50840fa802d0a664ebe58c8db5165549f6330862ca477198439385450c592fb65568db5155d07d6016890304624ffc3ea87d70f122fb45b38b27102a3d7c5a28661104618b473f85450a2a49b4393872f036e1a740fa94fb2ba13d7e45785f90c7a30e433888d11dca10fcacd4bed805a240c11893ff0faa1f5c4118bed005e3d7c5e5869302ce05b4a3f85e90bc601dc9509497189d3d7e34d943723424954064837707764954aaa82cf080205b434691d714b12fb6330849b0c5a13f42a28c730e4e488ca1b9555117a1fc4a224a0182ce036a411c235045650dcaa98bcb29d5126e34d85e90e4d00be2998b48805b08c40178b6b16e21ccc5bb802d0fa22cfc4118b6309361964272929924be230430a821b080a03249d78af2893700bc01687d1167e08c45b5878916e21ccc4118d3309361a9c5978b7716c619645118aa3215a13946cd91431256183430a8943114317fc0684823805e00b43e88b3f09361a9c5bb8b710d9e55a45a6402d805e126c1188b770fb22b6c4118f2b163a22840168b1d1e56513c905402d96d61e2436786d10daa17bc9a08a0116e2299c5118aa31ff21ccc44a958d25460da426f88c5081e00b2450c02f2a02208e0178adb104622845b1849b0d4e08c40178b6b16e21ccc5bb8789276a23bc37f8af3082e3b6c5f6816702de3b64a06932913d12fb620b8edb09061a9c9a683fd161210bc22c83ab04a24d041c686e1034249f45a648a1904600bc11887d909361b4436a88ff0bde4d041a788a115e528061a787f1105e4fb2450c6d10daa4d0422c8b6b16e21ccc3c484172a5e48ec1dc84fd1a4d208e11887d90a6200bc56d849b16d62dc45bb884b0f122cbc668882316c61a9c3998a2315464ed4ac690ad0dfa2eb44da85dd0b4e4482411c6d10daa4d044118af324aa208c16a8401277e1a3c0b38f5e893700bc5f68b1d1e56126c1188b6b16e21ccc5bb88a116c6193c9058a0115e522860178af3005e08c45b5849b17da3cac58e88a1289a2ddc5b8873316d61f4459f8d010fe2208cae592f500ee07c4a9f544d91fe2dac5b8873316ee299c5118aa30f121f6456d95050bde07cc3938ac10cc22d347fc88952b1a33441b3944d2342137c0678d29124d22860178af3005e2fb458e8f2b093608c45b58b710e662ddc4508b630c9e482c500c405289e1f441e68a00a89f2d8c3c48b771a122dac5b887332b1a288c551840d124e268c45e864f14ce1f6456d85312afa513c26f8d2904960d9c85e8c6f22fe16c42fc850c9a533eec694890a91432fb424d88ff0d3650dc97a8355295a1f44aea8053114152b624d943706aa1a6c97a88ff005e2fb458e8f2b04622dac5b8873316ee1e243ec85ef295a07cc0f5871b00a223bc2ac84fd1a4e1dbc1dc933d10262d349f691a101924a1aa56c72f1a6e19845848ff90f1d517627e8c6e99172014adb4bed805e2bcc24d8417005e52b4017849b082e08c45b58b710e662ddca2e8b63140a193cab28b0917da0e841d58adb0fa2280659f8a0125312fb6017823116d61e245bb8b710e66563424d848317da1f4459f8cf109ca1ffc6458a0897db126c118802f16ee1e243ec853117d9559620b84571a464d34746859d02de571c4f44bed96e22dac56d8cd10e66)) (q (ReplayFast.packedGroup 6 0x53d44158fdb046a0d4c90987e7291615f46b495b29ba700b44158171001a1f6480980771fb6350c90987e7291615f45188d69ab7e004c3748692946327046da8a309a8700340e9802d10561e246a1807302ee01c420f81672aaa4efc5df8c67085e11c43f382d724d215ec2be8a2b13ae00cc4c989991462274401f8043145a193c3998bff074e28d479785f909ce137c8a18bf1125636646e94d43805a20aca7a82cf278100360e9802d1056003450288f51a861fa43f3868911ce35a48d54f5f91ea305c1bb84b7047e35a623393289a871174473868b174100360e98a05005a20ac00687d91a8619f47af82b117da35a40cb819924261fa43f385290d125124806822b06ee0e848fa842f20b250b4ae484e5284141665a18b0f20a22c82806d1ab23e93d7e5028d6900e606340cc92b5277e2efc633847105ae484ca1d8117002e276453c801323a24c84075952713b93cde53a8d9b18d9350e50283d31a860ac46b481970332064c1bb822b055a052409f86751d4f03ec01f4d4387a628146b48073031a065c0cc8193256a570c5df8471055a052409f9213287619d43148d43222100360e98a05005a20ac3e8800d1e6e3a9c0cb819924261fa43f380670d120ddc1ef91f527d246aa79bc7d1140a00b4aa78ea700e606340cc95c318ce0f7a753ca0529ea00b22e9c6770ab100363e881d3140a00b44158789001a1fa43f394f500ce1a240bb819703320ddc8fa83a1077a10bc84691ab1fa207fcae7926d16f2511ca588d411d4e09fca10873318023fd4ac684df0ba53a9e57b8b0b20d22b222e9d1431b6a24ac5638af5122602cc5d8400d805a074c0068d6900e606340cb81990ba64d8c95a943b2426571c30189d09ad32814a7a400d8fa2074c502954f005a20ac9fe92130fd21f9ca7a82d70d1215f43468177032e06640068f551ad2180c21784711b22474479789d70066264c4cc89c71762334427384df248536567c08a3919a22fc493b4d7391ba4b1c34c4d698dc619a43df80fb24d9074e016882b03a5344e40c8fef0612215a681c819109a42d45c948f9859e23e45d589e894030e9c21d8dd293db2ba432e8aa891f30b3c94748238642085c13d45d385ae41622b8c16f0121114e16a8400846315b42b8852e83eb19bc1e980d903de3b8a05fcfab014e3e5c37086e514d900b6118802d0fae1e2405f81f50ba6114c57946cd8c4614245cb838a88a72d8c5ba8b6b16e21ccc9ff83cd0c9e36a49d3888b1e56086c307841708a5174e05f8b2f15e602fc0fa8b63005a2dd41188b6b16e24ffc3ea87d704fa1e244118ac10d9a2d340ec87f30766174c399865d274e086c5338a23154609f42fc81d52b1a183c5f88e0b1b36032420286b506ee3a841dd8b088d9b07643f983b30ba61ccc5118aa30a6219fc30b83b30cba1fcc0ea958d1b36249c49592a51376248c366804d2759208e05f81f516c608c45b5802d16ea4ffc3eb83d310452196064931690471fcc5b88c3f0436193c70588bd080a222c24dcbcf06ed07d605f8af3017e07d45a6823116d62dc40168b75187e086c3f993ff0faa1f5c24d83cd10ca2b0432588bd1e56105c4114865879a07cc337804f029218f46b9449b817e07d45a6823116d62dc40168b75187e086c39988ef0dee1fcc5338a2315464ffc3ea85310fae09f43c48b2f12064aa458e8ff90c7a56345f8849b15820ecc0ea88651ab6187c07480e513da19c411088f893db249c5d68933136a20642ed885490cb1bdc298867f0d4e219416d8d130396552a432c927175a26ec49086cb009a557a24dc3d30cde013c24d86a71ab6187c07084fd13da051a24dc66f07a6126c92a88239ae60dda0fac0bf03ea2bca228c42f1d4d07d6118802d0faa198436780bf16d62dc45ba8c3f04361ccc47787f30fae07d422888bd1e56280422d84591cfe4d02228c3cd0d9e19840f9804f028e03fc45e8f2b2b3e574473f94fa83eb08c401687d50cc21b3c05f8b6b16e21ccc4778b75187e1fcc5118aa30fae09f43c48b2f12064aa424d8b1d24aa48ecac694371c16450c209892b2b3e0b3c4b3862d251e08940ff8042817f00b411880bf08a22d9c5b28815115e07d49e788d083eb08c422888af005a2d9c5b28815017e2d6c0fa93ff0faa1f5c3c488d11dca1a9c35c842f10462d9c40a88af11a22d6c52b8a931426240470788c10ff61fe42028f372462340c58a4823915e2d6c8c9881514ae2a4c50984830cd23eac5808e0f0c9e23049568e91173e1fe495e8183201a2e4a228c231005a1e243ea853127fe02fc22888651045340e74183fc90472a6c50d8a5f16da488c5af93d516921ccc321900f1caa340c26584911b291146118802d0fae1f549ff81f5017e114441188658a665112411d22316be120c52f8a1b153647b2228c5310f1211448e28a9b1436297c5b68b5f157a1ccc35b86b90cba403c6818491126626cc8bd892688a3013c22894448aa314cc5af44518e6619a4353853108a223bc6398fc31ad111463c48b6d16be12445b6873314be286c54d8789201e340cac940bf805a08c42288b6716ca205445788d108a208c45758451046200b43eb87d527fe07d47af8b4516ca2d9c40a87890aa22d945b3881527fe2d1455c8ee5085e1b1c36286a7017e208c58a90e71a0e566a411c3cd082e499c411955110c9) (q (ReplayFast.packedGroup 6 0x3847ec8473180f301c713d4211c0b22f446090610fe6102c5954c07911a22cc5858e2715e9127600687d5055a00b424e884311b6204c48484830fae1e249188e05254247b47e7928f116614c43c48c0729194a3e34981bd24d93f3e58990610c9e523445e8fcf1116490e0c1860ea3db470c8aa80a49c0b204c24185310f1252349218b7923da22cc603c40f081a22f46038e0515262d9ca8487f91256267c27484c709821dba702c8b30e661fcc7f78e0523e94556009801522aa2742921d48d080a210c40984830f1249b49ec959f1fb204140de808d0d3215d43f286a502ee065c7e788b3117a490c5759251879a08ac1bb52438fe63fbc577824527bd3f3e4098b1513f62c6453d8b13187e3f3c91dc2e92361127600682ad093948c65b68b65162e47ee3f980a4a3eb4f743c78b04a3db2c544fd8b1914f64f6c39993a72b1a183ca4690b585d241a60c191b0978715d45e1449d8fae00b43c4849d11d508a604684250452086415195dc9aef0d442594c6d878212cc0db8398893b242423284670942127400b801314f228a400a89d1007a007c3999403274d2e162328dd31fb10ab6006802d108215ec1568a59138f167434842ad8af600b442087e6801b00b4156800d246241a2006c00d055a2dbc01689c70f8e1b8c36993e116961a9c6bb8b3c938f00b460a82ad163600b447a94e086e752ac5b742ad801a00b415683730d4e1b9c37486e30da61f1c40191ed2b5e005c9908c6d002629e475889dc86e70034156802d23f61f1c3e487891056200c92895c70fd2484c16b83730ba654f4990801314f247444cc803313ba271c4c9850704a20eac2fc920919ee06bc8c4877511221cec89f8ec90b6624da2e9c4712aa202321b9cbb5022d0ab601690690da600343e386e90dce0ab4415880306e6174c3f494772742440ca8782d8855b00b4834800d0f8e21ac47a88630da61b8c5c286e90dce1a9c3f487e728ee15f43448a3100260b24ae4905929ea42d415651af8d261cb40da818728ad41a601691f5001a00b444d84da801b41a4006802d235e48c671491eda7fa3b640b38bbea35f00b48fa800d005a41a423784712a8646bc61151b38af64444ab88ba4a35f00b4006906908de11c4aa1886b242545ee20e91aea027119c2329012a0d30034016906911ea45ec6e88e29005a23d48cfc83911c545ee0069069005a119c232954311ea308a888ced9242541a600694e2a027308caa14c93881622cc9548c9307d529761d5825106c229720c5ca9703162a0a7afc015002e274279bc77307062252797c47311c5374e37181c3037e1a646dbd26d287d350e0f8872c93b70f5c25d486f88de3d5c04747b38026005c51845d3982a1b9c2f8437380e601d4a7a42ad95d2573ca6f888b247d074e2be9516801b003444e4171802628c2033c01313b50036016882b03a60034435886f1db2201c4028d6916f205c42e9842300ce1f441e68c17096a063c23283770456238461186a70026005c1b94067855a20ac2e987b31bf208fc03387ef0af60054436c465233d1ece21185d3050a238c6118d91085e1194009903b238629e483491d08a572ec457a42ad88ba55520b8c02d03a620ac006886b1ad22de440288071db221b43f881710fa219d43d98d43118e1014156801d045614aca2588e311c21ba453694bc855b36dc6b4905911c623848d586a70dd2357407082ad03f646cc0cd42ad87a60ab40a24db781ae42ec2be8a309a87201c435882b11c6238461186e90d121fbc96e91aa98030f4c0a482ad855a0dda3d9c7d11056059caaa93bf177e0b5c2388d6911c2308c353945300260dce9908a791aee27720b8c789005a074c415800d10d635a440288071db221b43f887d90a6205c46008d43003a13e4463840506e6014433b8db686e703641b9837707420ef43d9437380ce1fbc1b98d6916f22384353868f0336072c6cac6ff2a71350e6b48d4300a219dc6ca84f91b6f15645d2852e9a87350c6cac57d0fde46ac4714c019056300403387ef0d1223826b4c6e311c1350e06c8a3102ca031c34980e101f61a9c6ae9058980320ac0cb819906ee0e843d983bd1e66238c4708c2317da4dbc23a86a71e6d1eceae79421117a1ccc60092a311663fd453d8ac715ea137c6db4171900a201c76c882b02ce55549df8bbf05ae11c442588e118461a9c3719453283229d4009932114f231b437e89d1138e3cbc2c285f90e663652006c1d3005a20ac0068d4311ea174c99481710fa20d5c44187b300e62e942f847b3836635a22e9c4670dd2239a0b8c02d03a6350c0b8800d0fb2404c97a87b31ba601440d98071056220ac2e987e89ba701c41e780d903da3d7a3d9cd4302e200343ec9013005a23d40e9882b0f66172c2f285450aaa51245bc8a5511ea4bec47188e108ca1a9c37e8c6c9a8700340e9802d1056350c6e9807300e20ac43f491110fa21f148bd90b59462035ca578a310d26031c35386e321694446016882b0fd2350c6e98071056201cc006817103a644448bd80510fb201c42e9d1ab0ba544466e98071005a20ac3f48d43056201cc00681d3222245ee99486e928da1a4a888c0d900e20b64a57808f0d261a9c37180c716f242d60708d5b20b32c846da8b0ea01b224c53045d3805a47d44718e851e6a21dc2e94dd39a8600340168dd31ad3) (ReplayFast.packedGroup 6 0x27ec8dc434381420d0a8b6c02722d938362918e0ca89f1164a9754078126501a627c017189d477e01191dea6f3211c9bc4bb98fc62ee2946c251251948763c68490a36b18e48da479b8f364872a1dc73b2875455600b91549e9b1c547a651b38dce46caa26c7912ae536466c88f68a8930244ab34c1f916a307a97cc3bd25f14e9e3ce93a6a7cf22c434352738dc649ca6d6c3e31b593fb61388fec817f0ef405f486f908621ba296c6df0a59430e1a890c28c834f9c95041858c82061265dc66919753fae1388fea9e730f8c79c510b913e442a313c5c30c4d4eae36c93aaa687232479548df91be4d0a924c1b5249145ae268916a80cb0c040325447975a249c5c9943b121537ee1eb8dfaa88b027c0508494a8831ad4a1fc1d10dfd50ee40c82530ee1506640c811b0ee115a640b8b92899b133430f86b10ad1503e63a8b26a80711d48e153e59006484a917c8eb073220e441b94d4a23f13f49174f91a23e4f745a48abd27aa3e429efc95102b14f66202920a9a5f181469753a1912a35047df87390e764db6065890aa6d7176c42c536384360dda984d4a1261134b61b083a51a594c6627e85cb0aad41461b08af720a22aaa2a8cb5b16ba15445b153178d66424206dc0c30312036a984ca910fd94b866da8b2ea58f16742ca8886a52302d458b40dd9fb2004c06e528f8026274293acaef15e614cc575526b864e09ea8f6cb67102a2daa8d7c095291d453e2ce8810a27f52745b5513d802a5012836c4e5167d39e619d8e78a0b7416c58e4f5f80263d7a82dd4e9163140ee44c8af280cf090c0334f318426010277cc5f9159939be6538acc9c334ceca354dd38c5e18b454a875298db1a6c2b68690922f210429547db86c21ccc2fc874b09ce137c3b787711d22142c12b8bd1029a2e4a3acc5ed25e91d56a688f310ea71a44935869880cf019caa38067001a1c865b48b730fe6029458d452b88ca119caa144db9af22c82212c095281d0d7e23988ea855712342478307033e245a13ccaeb0e662bb2114c3bd021905ae47b8cd680cf019c1558755001a00b43c4816b0fb608a43a987591136386442182791086204c824852b05b614b41af8f6b084a0c0c3f2956b0d223be434c93e7037a0e7c83e84db296114b647b921689b72bbc87594d3117a1fe44608f692b9e509c31e8c6c845321042bd8fcf286e1a420b5c02d1c32210c15587531b6e226c3e5800d00ce1d54824852b00ea17cc6e9852d14aa3be43f284db0d2646bc0b588f70451136e70c802d05561d4c3c480670f96226c6db8843209214ac3aa8dd30a5a295477c87e510261d6426d88e511ee1c84212868d0606072415180e12922023407b942f2b92573ca6c8e6f284e2c3a77cc69928ea521a6e9cdd3189a3be454a86990d2206f4798c71918a13be631a8f31229d386601682ab1bbf226c26d88ea9b6f210477c452ba86e44ec34841178b8a49d2033c52b05561d54006802d0f12210442181170f961d6444d8fc304f236dc2978ddf16f2210c420881315ca019c70c8f69195a41f4a698aef118222f48758aed05da1fe46368d0915862b7451b892b217a44fc6bc4c6d995a28fc5638af5217a35e48cb8c6c9c3311d478793189bbf19dc9704279ab3e49b47ec81bd020a042401f869904f21f9410c4db7a5422e165028b8480cf470c53c8fd9002e0054990801300ce22cc518899320762664019801f1a1231dc45e909f217a47443fc83610756362c636d13f1255045e15587550a5600b44208843001a1f6c08b852d14aa226c3c4881300ce535ca6f87890f8a2b94a6b818b29b222f45778ae9080a0bb43fc906d18da2bb46ef802915be103c5718add125639bc26c8e91227931b623389f9054631b208bce19022e28143488693037a36da70cc02d022e374c5c28529288253725c2c57d2542416c158452b85562e143e5802d001a3814295889b11c223ac1ec89088a5715ec3f387f11c3222f444688b3162e2b1caad852a970b0aac3aa800d005a47b45c2852d14aa1d4c44d88e111d64234484846700cf00540334b85805a23845c28908a3db15ec3a987e6a37329ec8d84b859d0a2e146e9846524da045a7e7c57b14a1381698488ea980f119c24ed1c314f2005c00a93210026474445989d106c217e463a42ad8af62962155c2ab001a1f54016878911ca2384217881306560ab44208c07093a119c00b91ec980f4dbc23a91ec893b50846038ca32b9e38147f7873311661dbc53d8b0f15ea142c2848bd0855b0cac6e9926d17b649d47ec42ab805a127447b800d05562db45b28b2911862c5a155c02d093a23dc156800d0faa1f5c7e788db05553fd6a6680fd25210aae40986f70a621e248dc8ff505565082477c9fd0d950aae42188130f121ccc7f788ef0ede091427e8a55258e0e5c948936b055600fc10c87e5059a50dca6151b98f121984a2484fd085331c4a1042f3976e0bcc2144ff5a8423814444888b111a22cc7fa8b1513f62c6453d8b0b20c22c3c57a8d132b1a4a8c31e8bf109be46e421d891d1372176c42d848529193f3e016849d11ee0ab4006878911d63f3c94752ef8372070c0a3528f91d64a3c71352c7a38629d48aa92a8a51f10bc444888b111a22cc7fa8b1513f629ec5859061161e4a8c31e8bf109be46e457a937b08e6470a7e7c42f001a1f540168dd324da))))) (q (q (q (ReplayFast.packedGroup 6 0x553c5928a7f14862c2c57b8b2906c222cc5f2965322fe3954285850712821882aa7c84b060a36d45898a3f14f62c5cb29850b0a0e3914a2086fd123a58ecaa7565796f20c144848f332b9e594c01d905917ae17e46ae8a3d0a161424b2b8b2516162bdc1b08d09116645fc4a0565797ae36d46178b13163242b472294410dfa58ec84e96570ff6231ab30c61109ae2952b2fd0351c3559763718b792cba597c27e886f0dc61a9cb29565f90861ba437386e3199a3cfc796565d8dc62de443786a71212358c19391ff09fa594a215c4b509764b5497a8301032210aa7cec8bf0e0610147ce565b9aba1bfcb2cc1a1022a3482b2bd0ad288224cc2088926acab588459c87a316c9594e84a90589283356407780ed172625044ce80d10c2258ec27454478a1203bc07694471ace1fdc110874cab6f0cbcadb47858f861e12b12d62516721ea45b656518126025caf28e94ac5321ccb14564f8bca2202b26c7bb0019592e239826b073d59261e3804f2ad1547e1a6951eac8f11747bd56458f4a2b5ab21c7f315ad387e04a857b1c3d5856b0a88eaac832e04578537188e64dc26a6cd4d155158fe1eb8f04a58b11bc962563d85de12ca0e7c1cf213958ee2c286fcac73145c26a56378fae01442ad563588ca210c4735633a9be550aa36d2a10d221a4c2ba81611db251b2b18ce8511c2119c484562fa5421a4c29481bd17fd58b65a190bf16b558ae4998fbeac530c643f45627877a0e62b12c7930f2e2ceab11c353046a0afa6a8c5cb1aa158863c68797166d587e1a982bf05fe2202b0ec46714c93cb641d8f2d0afa149c8ff8a6d0642358c43587e89e5b57ec79683231ac5586e3d48b36ac331e7c5b4429986a212cc14c8302ac2f211c815961591c21194484561395a60eac580561191ea48425cccb99002d37fe0f38dfeac1f1e8c3d28acaac1b099c9c1560b8a2e155a96cc47325b10d76134835cac13076455656078dce1ba400b56058fe62c02920c83f2481580e41e82acac03397473155ffabae134caef55fd8afa387aafdc83f0fdd57e658c8c47160957de514804323fd57d641d8a6499cf339c00a55f38b3213eaaf8c5c30b8e1df2784cf0907f957be18f831b0efd0c9619083250efd54aea958d4eabdb0b3c40387e8abd71dec4404f0780e63c1aaf4c57b107a2f7aaf3c5c10b7a351a165c2cb08015796aef8a6d17b61dfaaf1c04100861e0a5ccc5211731578600b80152ae1577e3c18db10ef9576e41e8a70abaf17042de877cab971dfc2e28782ab8f05b40e1954cab8b56fc7bd4ee99dd255faadfc0750d364bc29d1d3a31db21faaadecb71167e37f65ba8dfd16d556ee5908af722be2abaadbc2c1065956ce1ac82ef05f20feaad7c2ff048156b640193fcab572c5458b8b1d0a662c62ad1c2cf22821fb2acdc5f915f500be0178b46ab2b2aec55e85331571467e8cf8b28ab274804247547d961251f4581557fa9ae05b4aa88dc30119535e049809529ad55f65ba87f316d549d693a8aecaae7284c52b8a93126929a65348698aae3010c01f8634aad730fc5b55569869a54ce13282bc9b2b2fb40ec8d94a3b315f4a99882f23b1559e5928c9b15fd55960848fd8aaa70d3415e554f93721772aa5c063134213a2328c64d0ca22ac2a9ec321064e0feaa97c55f0aba164c2fa54c587123e4ca624f6788d23d9a1d1c3a31585545e11b8760aa1f11a41ae4cb9820232e2a84c59b09f5541601f8041073553765b591ed1c29174e9f985d32641322e16b94dd278220b400a816d0802322c92a54fb81aa03dc06354dd905e0b549e053f390de00549f994dca4f32f0c03b4bd59022453c5ea49e9a4f227a28f5c79523d553d6437920329ba29e270bca291fb2385c8e84d739ae61fba63fc50918fd53a621c8d669f9b1fe47e654df88e25372947d28f29ba3d7c437c86f02de2efaa6ec16d1b86174a947c46f27e611c400b928e8ba7024c37494d70ba55366237847114e9535e2be84f490df210c16a886f0afa1fbaa69c6e7240615ec4208ba30d3228148a783f90fd553464fe850ea99b28148a754b188de210c73554af89fa155aa56c8d511a210bc4098f56a95715ecade9110a94b15f416b808ca93b12f418e84b6805f00bc5a2549b81de5292a3dced927d9467ea3d8b269847090c6118b7716362bc49e8889b16f22dbc5b48b4b0bf222dc8128a63153e287c46a8f732239308ea47824315e22c6c44d8c22a02703b44858fbe922f239448b88e098472da4459949b0a5723d48098c231c5214ac8cf549b9b522dca809c8f520262392a4bc2bf05760c6c13d548f8486538aa45cab91ab22c0271ec8851c7a21fa8a4c465229151fe5608d59161127760098017002a2772a3ac803211951ae2cb85f4a8af19bc0f4872a9ddb19bc2f78eeca4ef009493b4dd58f2e37529f8c8c927e13fd69898ff4a3bf027c8ef537988e64de2988c65f2621514e3d78de0a4cf17ec9f34d69883e499a631c83b1ad2358c63188e10dda29b43c38a6506461fbc846859122ed4f361c480ef01da4f3296fd29325bd3a868e48ea0877f1e441df504f9f02413a93bcf8124ed21264578848829b400c0a6505d8cbe4172973c8b325cd29763cc8a5c8c0705bc30141d58cae07528e6c0a123993fd61e98ff4a1cb18ec87250438d8a410a70cc3b91c31344e3c58d12a373) (ReplayFast.packedGroup 6 0x47d29bfc8192bf9416682c91a09ba323d46e85059962a1e34a468b19030657da066cb7920b2573c2fc80cd15ee2c9c58588b3288d03366da8b1313f628fc53d8af523862c540ce878d0e6650b427391430d62585421c8b9312662eb49bf90ad1c160332b2cc5d316f20d7c0068e9510762994217846720b217e4b2c8af7164e40c458556599b6a5852b0bce2915fd58562fc8b1313f628fc53d8af5162a0e9c30796171c89554683e8b81070e536657b8db515e94a3e10b8272a16b3a5441d847514c9174e1af800d0ba62e8e5d196328ba70d7c00691b3216a174c5d1c8410af62e8c34c8a0502ce49e28d9c37908da480cabf8e16a16b003485a88412366389285ad0b508e20d7c5bc91d1243611c422e94d91c8a0e9c21791990bf2183c0098015002e266401989932092585444d928ea9eb2f0c35250b5801a5544abf835f1ae653d490188eb11ca005c00a921b102620ac4c9801f133224243c9942d090646848598dcb07c64a3c8aa8733274e42d44634d739d2a20ec23888e114ca15ecaf48fcf1ae5592e6fd821304f559164958927122643f40769114aa0b20c447a88e0a6df11d49b780132a09586e23a9384ac33226c5765617a33258562fc8f732286137c48d892b128a36641c48bb301da0342358c50b0d615826654848cac0f43ac617885710aa466c65455fd84ae3fbaa9bc013145208a2a02c47527d24dbca0253ef84d24e0a9c2c0fd2c4d493e1b38d28a1fb24cc48580ed13f91ac63589094a0af00ec01b920914953cb63d08b732c8a2d9a3d0c7a121fa2b6266dccdb16e62d9c3d18b3a99b73cb4b0c8b3c97372cf42728b6893c32e6c5ad435f848600341af896988ca493a1afc35f165a00344b4846f2b4925a647288eb107224224a0c01b12810d7e437835f0d9a4e1400688e90c9e54da366c64f16250d7e9c288430d9a21bc00688e920b23a14a3a800d10de210c1af938511d21b3482c8e85085e2384b038067063a024c04b8969014a1fc499493ef110257f482b8cdb01c203ec97595391b6a41441c48af692d30034421835f11d23a1421788e12c0e573c03389fb14f62c2c57a8b15074e1ccc3c6958d228658243f88f75117a1d34497888d12d227841c3560996260c74049809726524fbc44095fd20ae172c66d870501f65822b03d65110d64232afec0932bfa023a796c79d2c35250628a88608d9b185c79686cd10de308a366c00d0d9a4e1441c8803211a23aa366cf2d001a21bc30b8b79060a19fc9c2884b107223a41af89412b9e033606684cd8f1a5082066c5f9293650840668b0b20622bda066ce4509be139c2728d410bf2437435a86b1185e36d48a18a7b15ea4bdc48e8937074e03344d88d99099a1b32afbc7332b1a30fc6d482e9116646e2a4dd12316262d6c57f94478e661e3a9c2c00d108658529bfcc2f232e249c176902b85d21d327d0cb5d0f262d7a7cec62307061dca768c6b51da13cb630b800d2c2e40ac1938093012e594433d8f2c9c530d8464944cd8d6a1ccc2fc861d01da1dcc5cb84df099908a61cb8229073d1b9e7d2937e8dc7210c1af411581a2183a006c2430dd21b9c08a96070026486c37193210d4e38a47ce800d23a2385c8e18db514ea3864824400d94f2005400980431332264c019803d1f42429400f800d0c7217e451e860d13ba135c7d1855aa14b18e42fc87931b4218344d5963b1a82357484a8d59206a1bfc077850b02fe3484852943b00153e8653c8639002a004c0218999132600cc2fc803d0c1e39146ae8a3d212a40d485686fd2882135c4d5963b13ba142c2e5855b0f12003400f90a5001613a4a1d8fa0a6e34124608959ca14b03b4285850901de2e5c3c986390bf21ccc7b9944710323fba7cec1150dce1ba400a9607002657da70dca2923fd2f5e6d48b268f8300dc70d4115848604520cfc7c124810456421886f0dc64dc40cf82852c964dc40cf837910de1b8c8528c2309062de418286a71f3a17e4b2988b31a8242546ae90dd17ae1bfc58b90350a16068408a8e1a9f3b35740708c7715d1067e43786e3214a4dc42328b7910860c14353938516862c3c57d88b3033e3e745a4419f86c222cc5258a071caa22f468386fd0dfe1fc484e87e9088a067c16083f2a70b21bc37190a518464dc45bc86a72936120c18293851166594ab2bc89b1711594e2fc8e551a8242546ae90dd0dfa1bfc2d19658a70b17e451f8b1715ea350484a8d5d1ab21bfc28580ef2709526e43786e3214a308c5bc83050d4e2d745078a8f22462bfc5898361257717e444a873b212a526c6ae4f9d91ea0d3c006887f110a1fc42e58f9ca14b4dc44379611214a2dcc58d88b3117a1fcc95d50a5a6e25844371886f214a592e5878b49116636a4aa7cb452907226c57250a58dc62de442186a72906429483c54838bf24dc4b0886e316f2210c43783050dd21b9c35390951aba437427e91ff2bbe520c12283210f121fa43f880a5185e2c4c58c8af52ab62b1c46386fd01de465c043909ca6e31b8c5bc886f060a1a9cb2e8c2326e22ca458588b3164a290c59096531caa142cb2d8d40a6e31b8c43790590d4e1b8c182886f16f25974611965712820de4ae7954f1aba0384b25847325521fc49b891db073d598e58a965f91362b7aaa7cb131b3629ec51f96530a1635046ae94412cbd250682c83050bf2)) (q (ReplayFast.packedGroup 6 0x27ec51f8a7b161e18f44c2923d1e2e276c493892b01d6242c4a180d10c22137c44d8b14901f002c3698e95085e20ec4078c93161d203e1d3800b0da63a54320842f10761bdc2fc863d13b60e1c5d980ef048a324c86e827f23fe4b6c8308f750efe13f429387890c3e1f0c952880f158d2e9600586d310de35cc9f994df002e3f640098a7914ea47444cc89930066007c0218793074e2ffc99085f90c7a174c444888d17e23f0c3f987f9244222eca0c902f085e10ec7ce8b931026267464a8ba4a05f4f34246884f18fd3f0e3c985f90c7a174c4448bf1111a0e9c00586f7231e3f0c217843b1f3a24cc40989b310aa32548cd85da9f873dd41c38f830712095407780ed20013e7600586d311d5174e4c285d29c931dac9d9838e82d7002c369816b085229d2716d3210a5a2c822e9c793074e3c5c2e94e1f88da23926e9cac9076a2aba6e8c89b160134968e18adf155a586c57a4baba54a392442a4ba598fe13a25d1ca3d170a549a2e9d23d0c7a17e449585d31b3222442848f9c970b06bc3654a0183ba124a4edc62321060e32407c33d049a41ec2494721a8663132374cd99224d174e2fc863d1af21ce439d964501022802295c1e713b510a63748e2c86bf20e47974117a16a15ec77789c72c05003626985268017090c005800d1636045c1af852b29c10d7e005800d0e41045e0059546819b2dcc6d48b68801b002c1af800d1745019e40788808017003400580cd00ce045c6158ba51c3e0594a7a406780160034033884127ca38921fcc7b10ef9019e00580cd108215ec615920329a62f7c0b3816f07f2024476c8baa801703341af800d04a6537c8228067001611d408488e5093a31dc5ff862f113a2e146e9853f07320e7c1e084af04ea0724109816122821d82005d045001a0d7c066825308522e14789800d019a0d7c12994df208a10a45c28dd30a62174c2338e851026374439e8d25271e49cc60c857d01c200fc0ff889b20fa2ba4831800b00762b7c5778aed116632145548add1f7e0eb47dd838b0ed62252692c0cd001a0d7c12994df208a10a42e984671ba23a144098b851ba614c439e84fd1136002e5778aed15d21e4c3b78775111e1ce439d80390c1a183c01490b30016032c5544b85a9be03fc6178bff2c5e2e1429445d388524114006835f019a094ca6f849d0c82070c5ff8529113630bc8174429a08a00341af80cd04a610a42338dd11a4a174c789c6570c9e2ada2e9c0cd001a3e141af825329be411421484671ba234946e9959f1d0a204c5be8fc30ba613f49c79273183258dcab88575037a1a4c3528199032e494478945d3a4621dbc3ba85d3111e1ccc39c873b00722d9c5098a9315723efc9b6860e9ba719f46e94d25a9be03fc6178bff2c5e14a4502914f056110a6822800d06be033412994df093a070c5ff84fd2b9e3494409882b16fa10a2692c0cd001a0d7c129849d037e1a4c34c85750d4a05dca6f8641208a070c5ff8529185e18bc31b95cf0a6213f4b18884b1a4a2c54864878d0ba53496066800d06be094c24e81c30c5e18dca6f8641208a2ffc2948c2f25d650440df86930d3215d4352819702ee10bcae791fb20c644d40ff8db514862c9c45980a520a21ccc44a87ff0ffa349289ac641226a55c2864d41117da2c4c51f8a7b16162c546ca81211c86450c2d9831525ed4116006835f019a094ca6f8e95107642d42178467038606e40df9631202a2ffc31786990d2619f427e85750d4a05dc0cb9195226a4d840ff91e311361f14ae493a1219227ec51f8a7b16162c542729143041e41129d0c7a32841478e13191e2a1931f1402a813f074236d457b8ac9164e311c27290c91fcd47eeb0b8b24a32b5544a59824523c530be07f91948ba72c546388b1687b32c646d48b1484a7004caf040cd8ba603346118b1b04a63bbc3f880a484a7174c00680cd18463a54217883b16360d7c85a8dbd160e38a459640cd801a174c0668841240615ec7e787ef2356006470f40cd8ba60d7c00680cd07b242d412984631ba223ac40994832c32597c8fd889b16f222cc2fc8c2f0c1e2bbc5c48a73146e3efc7878aa92742032c63f9472a3f754dc8244fa1878638fa1ecc0cd2906094c0668fa111360f627d0cb790ba60334129800d06be36f4b0c8dd11f42597c8fd889b15b947ee6e896570bf2415ca16802911363b448318aef11d63efc4099012a1fb2f4c5634fa18bf2283c5298a8f22462c4c57f921b1f422d7c1b0819d112a1ce439d8fbf2026206487e501386c23a4463f8d2f21fa242c12b844301da0e3a6dece9510765872129c0cd001a12740b8c89b055d03362e9835f001a033485a817108c63744475881304a62c3c5a491fb1689094e5be8b792462415c2418c7f185e416460386b1116639146849063291a22f420691550b122eb40318927033a2e4c4d0825315d613a460d80e12a4d094e3998fef04a634a2603d12316b636a45af4171801a0d7c06685d3093a19049f4847502e112764758dbd11c903362e9835f0cfe59640668c070cfe0d7c2e99659019a00346e89231093a2c3c8fa8b44893b5964006867f06be174c0668dd116f22df49189057090617e4617949b0d62416424e88b31c8a5234684819d20c622f42068589175a2e4c8fa8b671602340ca1d83612766095c63f9013071d47d645987331b52) (ReplayFast.packedGroup 6 0x23dc4798af111362cb420588b31cf62dca0a8c3a5157d047e0ce8b731026226c5b48b7d1cf22dbc5b98a9f14c6287c5b48b7d0fe61f6a08bc0a510de58ca052c00b0da6029461880a5022e002c369811f182a002c36996350a5a276a08fc0a5022e002c369811f182a4eba0a6c8071e3a21fa08fc00b0da621bc8d98c151749045e052867f00161b4c6e6811702e2047c0b5814d11c223948a48e2d0a5a204c21786410bf218f48e18013002a29e48e888b31332264c019879306c2225439c873b1a0e3efc78b896d2026242c03f815105864b9a0b5cf3302d505c600586d3189a1c8412981c3037e0c3a08fc1170906002c3698dcd0cfe05347998429023e239400a8a79264205c42fc889106ce4dbc1d089fc861f31445ff86990cc22a5208bc84b00161b4c43791b3174a56fcb2340a5801623cc47b80a503aa045c58c837f1655045e052857b03aa002c2b885a111ee23cc37b88c90cfe0c3c5908b0b14fe27fc31e811716523efc4dd8ba3163e178ca2584fd24122e1484a4117812e075404a800b0da6480c23b81171dde1fc444d88a48ae3002c3698754861f0294187837f86fe4aa2187c0a503aa0c3c56f437f8fe236da187c89b00161b4c636884111e60ab20eac57b1082002c3698bdf2a5a1a64ae98570814b002c47b88f30da6029418788ef0dc607541bf8b4916322a6c52f8b6d1656501431e840b11d6204c4ed8d25192a2244577889b16fa1dc408d86ca9a4b0ecc5779385157932564598d790e662d9c44d8aee93b7005c89e437f814a075400586d30dc60c3c47788f713b62c845858a7f148627fc5948a7511661e4c9bd88131f7e31fc1bf8891249d0dfe2fc88b3112a1ccc1bf41d580161b4c37188ef03aa042412949db80161b4c05286e3061e19fc08f89db0f2605c4448889306ce27f41d083b119264dec23a88131a1e0e5a649cfd914524dc24fed057081622cc1bc92a91a0e3c5c91e87f32a9e51143c994190c7a32b45f8892b125e249c4b78979126610d496f4171a0ae002c36986e30dee232433f89fd076605c49908ae52c362aca0b8c40b116617e444a923d0e6605c45d9ca931703226c53949fda0ae102c459800b0dee232433f92a9247a51143f9954f02e3341c45985f90c7a32b40b88fbe93b7002c36988ef25521fccb0c8b648d97002c9bd881308ea06742fc86f7119219fc5f88771250a09140358d5c823f1b8c47783790dee27ec51f8a7b161e4f6c58b91c30c7a1e4c08f819d26f6204c33889db23321b2c44688911e2e2fc464a8bad195226d49b549db87663492365c7930c7a31fc33891c3033a29ec51f89fb23321b2c4448bf12c0e1fe445d96088d9718f48e1819d14f628fc4fd88c91e2e2254493873b1376242c4ed89fd0d96356a4edc0e51a49047e31e879314f628fc4fd88c9085e23ac4098843238606744ed888917e21dc4189811e93b71e4c3388f17247a249c5d68975137626d422a8083066a2e8c9b548ef9d2a11cc85a430f80161b4c43791b2814b002c47b88f3174a02949d7800b11e623dc5d294d9001623cc47b8ba5061e2c2c4598da906ff3c14570430f8cfe002c36988f311ee2e940a681d501c20e9c49e800b11e623dc5d2867f0da605340ea80e1074e27ec53d8b170f260c3c446836320fa3c5c91e837f071a3e0c128932d187e203e44d942086ff2244217837f1a6a3a12187c3a700161b4c3a9857d01c20e241c5842f048a09447428ac710861f948e1913b020a5244ab841d580161b4c6288bff0cc21c649508528829b1bdc464814d15f62bdc57a8b03147627dc53b959b0c7a22cc20592a91a0e3efc91e87f3160205c444d907c82e326ec4b68951112a1ce439d890b061e4104816815111dd05360b88b21161629fc52189ff165217e431e88b306c222546838fbf1e2e1ce439d890b01da48240a689fd1c9105c60b8888d06c227ec51f8a7b161e174c58b4171874e05c4459840b0862341c71c8d2b247a0fac1f68209016e0aaa0b8c3a70dee23244fd8a3f14f62c3c9ed8b170ba618f43c9888917e205c41c38389279a095c0778509250a42520b8cb170f264f6c587863d14f627ec51f85d311122fc437b88c9085e10ec21c92851aba0e147498770814b002c47988f7174a1b4c74a883b085e029458c8b051c522caa052c00b11e623dc5d286d31d2a10bc41d880f13b6002c47988f7174a1b4c74a81d5014a1fcc0b88b26814b029458541d580161b4c12e88f303aa22441b0907d161a226c8308d011629075600586d31d2a10bc41d8c9300161b4c12e83a71d2a10bc47b89fb147e29eca5f8b0d0f520e247c180e118a2199438c8aad0d260754071914b15be423444d87f1162a34041079162901f002c47988f7174a1b4c74a842f1076203c4edcaf715ea324c954907d0fe63742407c00b11ee23cc5d286d31d2a10bc320883b0ec6232433f880f16422c2c4ed83a117024baca8d83ab1ae62ecc3f98f0591362c9a6b9ce950f121ea4b2895e5163e3f440dc866f1e092ece31e85f906c222cc4ff8a7f1f7e341c78b88bf12a227342078bad12fa35cc42b833f06120c1c5d94d7386c233e44138311062a2ece1f99041071d276e590863d0bf20d8445989ff148629fc26d8fbf188e276c12280ed25b645a4593480f80161b4c74a842f10760e9c407888d11260d841b2836320fa))) (q (q (ReplayFast.packedGroup 6 0x97c7ec85190ab216e473f4111884e03fc08080fb01ee03e43e984f50fa21f2c3c4813507ae013c088812b03da15047ec8bff09d600fc115825e8a83135c04b8541003a13ac13d8545a18601da2a0c03f24a2105c74e8e7f1b824894353943c8223109c07c87cb0a82135c3e980f701fe13d43e8813507ae013c77180c901b208a427580c103fe08ac12f8fd926364ffc91281111202154425b864f082e18441ec888f0bf617f45278a8b14162d546948fbe82231b5c088442781ee03e43e984f50fa21f2c09a83d7084e03f42a280c901b204ac4868ba9174a135c5d193ff005e18f448b4ba98bc617a47ec845f04512e96027813501f2109c48687d30fa21f2c07b80e10ab213f45d28ba397b2118c36e8ff4921b151406480f701f21f4c27a8c4c8a8b03dc07c87d309ea1f443e5813501c20f5c02785451dc5109e07b80f90fa613d43e887cb026a03841eb804f084e28542a2c1cb03e62de46038ba3121a2ea42a28b41197f22c46d44545a41213f47228e810e0913d6005802c884f03e43e987cb0fa203dc09a80e107ae013c04a80930386079c0e28ee3019203641148075084e13f42a2852f09a632fc2ce84f517b22e9227ac01d239e13d434f4cbf838a1ca465f4427838608a406487d3084e030427585590bd216542c58cbfa98631365bc8c14884f070c11481c50fa61f2c3e8801d02222de421385591f4a1654a618c15892e183a5d1cb57242a2d2a213c01d09ae109c66f94c316f2245e30884978bf617e45a041118bd2156466f872881f303dc09a804f01f2025407f889b0222007473e411181f204d41eb81e71dc6013c07b80fd06ea525a07cc0f7026a03841eb804f02223b8c60a889b03e6226424b8fd90a323d7428985c51746006407c949704f6086c15e83570962127c4738b79197d125e09a8c1501ee0f5c027834b1bf60af41158265122e03ec28a862b2ae1044607b813507ae013c06a80d90256128406084970aba144c28a8fd902220d2ca9944a1803a08ac44d8cbd002a2e8c28c8e68892f030427592f500ee0d4462640f7826a0f5c02787c31a6a03dc7ec851b182a157c06a85bb18d2317c08840f78f860f5c0279399026a03dc0e181e7011a3b8c28b80d90abe15742c98229a5ea35dc03b413587ae013c11487c3273204d404a8cd91a564bd209ac04f07ae08a43e18d35092e04c409a86690cde19cc7ec851b09424bd46ad86d306ed356e97a87c31a6a3f6428d889b19d6044400d84f9097a156c2f28900894308a43e1804f0942153a69ac26706960af2695c0f7011a145c9ce4cd9826208a43e183d7009e4e6409a837718623f6407b81c3011a12cc28b86d3852e1e0a2a7c51b0a7f17842ad44a1826208a444d84970f860f5c0279399026a19bc33984eb0a7e166c01f875501f212841bb8c311fb2572c3be8297106653ca250c7c3080a105c25082bd04ce120425d89012662153a250c3572919125e11487c302620f5c25083771bf6125c2548d62894308a43e183d7009e4e64369834b052e1282369c7c3057a099c3698467038a3a525d4cb5516be48545a4490d96a22d6c90a8b448da74c2c53844a1a5623f6407b9239011908a609a866902620f5c5d48cd906ee128422e83fd096637d49dd81bd052e08a2250cba907ae18dc339866f026219a409a804f1136336469283770436002c24184a109660aa41a58f1f121a0f6436990571fb23e849cf923123ea00a45498b0116a22d6c5a28b670d524292486cb7316de30fc5b446d380164c542dc85c3121a4e7a2aac6a90da512860058d2b0d3e0ddc11a925111ba236c232846708c612847ec93bb189a066c2aa85498a9201dc2b785c89a570ddc11a9251001612f425b834b08ba119c2318fd927761a7c0cd80770bc233ec420856f20661722692c8f5182d33665d483d7113604d420284171a4a52341ab88f519b2355c648846714d934963e8948c992b15cc26a4ba987ae04c490680e10c6e19bc3348ba9043608e465f4ba9826a0f5c02783570fa2355c6fd8213189a4bd41158239043619a4337863701c2325401f84eb197e013c3e885eb1752156a64ac239043619a433786730c6e03841eb804f01f232fc3e885eb1752325265fc02f0aa217e43108e0327aa55ac5b84c95845608e42ad84d70b3632541ab8881057a0ca413d4c95805e50b49ff4c4d98620af4259839504f530c604b809306960af453684b2982b0f5c0278ee30abe15740f6859317ff4bd49c4807697530f5c0278ba901f6146428a80ff007e32fc7ec4ba987ae013c5d482bd1bf6084c48b8f0f01f209947ec85131745245e13d80970126245a5d4c4fd01c222641ab889b174b4ffc904802f805e2d325d1c03f02222e161158261057527f621388ee922f14bc00d811091df166c8e7486f838612023edcc3f16e91d5607b81e71d3d1c8673182691cb91b4e31e8e45272e1bf426b911e8d9716ec2e3872e8ae302cc0c18ba88853364c3a643a58bf62d621bfc0fb26c21e1a187c62f01fe094a0eac00b1621068e5278a8b2c562c420b8c601205105ae1228780823f068c0d08388822f18f459040a5a0da2daa005c243014a045c0ea8b1b0016210436988e111ee0dfc5964117814a045c00586d31b9a05c45a5891711c2239459688431056550c238847516362c1c08f8af0822f029400581171636) (ReplayFast.packedGroup 6 0x109e075864524290bf652a8d9f2ba50a663fa8dd8848314042828b948463194459a8655156d08a67d5839b07321b6c36b8a6c8347071407c419598d22e2c2308bda826b145c276855a8223013c1eb8d3506ae3fec6fd8a2903ce044417f82f105fa0a649778ccd0ef6150cb0f4111809e03dc1ab83d71ff637ec131811103ce33ac69a8077048204d4798851709da156c0d1852b097a070c0ca813e834721a49c9413587ae034c3aa411180e601d42f5824109e22034af5855a81ef0f5c02780f70f7e04d43e18d352732068c03b811106ae3fec6fd82311452079c09f80d50452145c79842318bd6153c419859b1101044602781350f860f5c69a811101aa1d5474b801282231efc0d18077026a0f5c02787c3273234d408886690cde126444d854f0462145c21344998f8613c42758091084d08c63df81a300ee04d41eb804f0f864e6469a81110cd219bc44d854f0462109e515808d146a14fc957800b102638549a042318222013c09a87c30cde226c3739638834704d43e18426826b044433986690f7e19bc31b80f707ae013c09a80250192226c5ff8e9f0396079c25585930a82086c0d183571aae091424c80c7046205d4635953d04bd08c62f5801b02de308c35a86a71f0a156c29782310b8a271c44046b58de61bbc3c686b48de71ad431286ef8dfe2d6a35ac6ff16b918967f78be1102618920d1c3d7026a032444d81110cde12ac07b8e9f039619a431b81a3001600bc2a880c702de3cac45e923129ba1bfc3f993d483470f5c09a80c9113604443398b7d0cde03dc31b86690f7e009474f81cb03ce12ac2c98c0703461bfc0ba86a71ec2117420b8c6b248e2394258825e8b271e243e884f5180e068c37f81750d4e3d8422e841711d6491c4208012895703dc1eb813501923a7c0e5889b004a044433986690cde18dc25587890fa213d49248c0703471bfc3828f610b4a31dc7be859316822bf45a98b550d6a4dfc61081a28b271aa44588da9169114fe4e8801f197e26ba255c0f707ae04d40648e9f03ce1efc5ff804f113604443398541043608ac25582bd06ae0d2c5be853f13ae2744048915517c114fe275853f002d12ae07b83d7026a032474f81e70f7e2ffc027804109d612ac536853f8a2614fa255c1110ce619bc07b83d7026a032474f81e70a820a5c24c84ab0f7e2ffc60d84b504be240419485eb100a2202255c1110cd219bc07b8c7704be025c194832701f223aa24cc1350192150414b821b01ee0f5c74f81e70f7e2ffc44d81110ce619a43378483082e12642558c1b04be025c19480f91d6e239c9ff802f0aa251f49189059194e1f6c5b5454181ee0f5c74f8377094e37ea09ac1110cd219cc31b83d7026a13f444d859306ae355c1228d4116962d1c7218b44826b226c08887d3027203543df86f3026a025c334866f0ce618dc07b83d7009e150437782bd04be37ec1098c7706e208a44808d368fa71efc3798135012e044433486730c6e03dc1eb804f11362ffc2a086ef00ea178415e825f1bf6156c97e821313f91efe07b83d701b207b474f46f3913603dc02783d703ce04fc04981110cd219cc31b85410dde37ec12f837108c237fa377c3570b2730540058d41005d097e1eb804f2c960af209ac1110cd219bc339863707ae013c09a80d50026226c5ff834b04be150627a8c1484bf004c07c82bd1b620c8412f85eb1102166c2ad425f982a1b9c4e387ea826b013c1eb8135022219cc12f8541001613d4114859314523264627459381ee013c1eb813f069630c41b88dfa8a8304443348637182908a61eb804f2c4608a403b425f809e0f5c09a81110cd218dc09c889b17fe3054337866901f219cc027800b09ea08a437394eb09d61a442ca855a84530f5c02783570bd6355c2ad84eb0081044607b83d7009e051466a82292c7e032406a81e70222097c09a85410dde1efc379824309ea164a3dfc6ef04be03dcb1f81e7009e0f5c3e1889b1a6a005c73446f38f7e164e938855d2a5e164cb1180768ddf03dc02783d7028a0354088963f03ce097c09a8541019208a466a80430a2e134c37786f30f7f1f4c62646f381ee58fc02783d7028a0354114811104be079c09a85410086145c2698017153a0d2c9389497057a08d46d8832100ee165c3f546ef848613d43488faf24e1150631985150f7d097e08880f7196a1504088804f0452097c12184f50dde0d4403b85e10ada516c2b046ef8a8203dc02783d7028a090c27a80d504520af46fd8213008208d4289939d00ed1506114804f0f86146c2af85e100ee109e11a83511bf5097e12180f7009e0f5c0a280c919aa3132088c0f7009e0f5c0a280c919aa04447ae85c30b721f2c3e887c30fa613d42ac84d704be1bac626425fa7fe154432786110bf62d645a98b510a662d52088c0f72c7e079c02783d7028a035466a80f9026a55d402780f72c7e079c66a8110826b08ac12f8014822318c407cc6ef00161bca07bc111084e03fc07d80f701f21f4c27a8135045205cc08083d7009e1504486834b064e0ad4861822b00ee00fc27589178ae65562486cfd90902146420b8401059e0b5c03b803f09d63c022a0c4651d3a3f62114c3d701b207b47714111884e03fc07d813507ae013c08885410a2a15649cd813507ae08a477181ed17fd08a61eb80d9025608a22a0c03f0456)) (q (ReplayFast.packedGroup 6 0x4c0058a8d0bf626644c980331fb228a445891ef23c222f4306818305da16245d68445138228c4221801123a2094462383e72766499c2d58682888b005400b801300162a3406e82432a86003cace879923c247bc0c188b1117a0bb44c989990bf618342c4892f1392249c4d689511256267c39e83e31c2e22b426184e91002150c2b34443802e004c00a8fd9146231dc82441a7875609446238443088a0d845f5956314b9007e12883ab0f321dc4448838b070e06b439c8775217a375407580ed1ace242c86d909280230e841d5863f1459003e13e8017002a004c35f80150022003c3d94011801e29d41219543074e007c008934100162a342fd827d01ba005c00a8013132600cc1f1875d111a0d941b1860f0c1a372c341868113a205ec26184e51b3224544858955128a247c0ab80d1009a07340d381268ebb005c008934100162a3406e80150026372c4e8870f8bf622c48bf46bf992628b200fc0112682002c54685fb001e29d406e8017002a004c4cc8993116247bc306923d1b6a22f446082ed0b12249c4a889ad115a130c4eb4011801e29d400b801500263f645148011003d08e630086bd0d02372430f401f802a005c0098ee5003e003c53a8017002a004c11c8db5138108e600b80150026412445788d50d4e08e490d911b0d7e4864a9689ae8d7f22bc35f4239801e1c3c4578a75002e00540098fd91452326c46a8bf914590046217843d2a39003e11c921b00224d043878017002a004c824889b13a208e490d82432a8600449a0800f18964742387c6a70d66094e12993208d7f4c8429fc8d507ab1a9c12942df87e62a8416f82c2801f08e490d80112682005c00a8013001e115c21789c1116e313a00fcca1003d05c67f08d210dfd00465148015002e004c0218d0d0022002c5468015002e004c824889b23c214fc2028d2480230f544ee8fd91452004411c81cb02e2276407b904882e347440058a8d2436090caa180dd002a005c009804302e24c8468c886087ab002c54682392436090caa180dd030a4c842fd860d09ca3d7c12986a71b42276c1ab86be8473005c00a801304724c843ae801707aa08e43af93208d7f1f246ad43d591921afc4ed88ff04fa0f543879049192654fc6b78c9087ab08e41ea93208d7f08e49908017002a004c35f8ca104a61a9c36788d1116a2a323afc015002655c235fc6bf1a5629e235fc2392642005c00a80130d7e1d769d595708d7f23243b1884b002e00540098dcb29d50ae62f787d10abd08e63af9341057208e482444a197d61e4c3008cf70a0e373c35f84a0847300540098017003e002c54686011fb228a400891d10486550c06e8999007a264c01983cd116208e415d87892bea29e45f5875d0f96277467b85071b9e1afc25087391e6d1d7600a8013002e007c4588da913a108e600a80170026010c514821b0472274461f8d0c85731d7c9a0800b151a18047ec8a290022474447b8017002a004c01e835705721f443de89dd14f2141c82483cd056a1d7472789d88ebb0f340f995d506e204fa15cc3570ebe4d040058a8d0c023f64514801123a223dc1219543002a005c0098043007a0af415c83cd07ae2764075875d13ba373c5fa8a788ebb17bc2ad88870eba56ba3afc017002a004c01e8a291b26367c1ab8d350ebe27741218d9314f2037427a89291519364e00a80170026010c51487830f7a1edc6c9475f802a005c0098043007a28a43af91831b3d1d7e1ab88ff0bde1f4415c855b110e1d7c6db4d9f94f2005c00a8013003e22bc40a8017002a004c64e88d30d4e1af421789af001e47445cf8d9e9b830d5c3e88e6c9b6f166c27c4d9fab8a27026c9c8af002e00540098d7393a236a400f4d5b802e0054009803d145234d615e83cd209134aeafa93409a1b47fc53c4cdd87160e341b2836329d133663538aa48c7f118c1ce43d5802a502a06eccd50c6e005400b8013007a3364990863f13b20f5444c80dc87ab335466c93210c7e27641ea904899b3005c31b8013002a3cea66ac0150026005c31b8f3b282e550a65ac5ef0ab1326670c8a2c98e71af464e4c4f802e005400988d5187a1a9cab89320989722bc0098015002e26644c980330c9e2354763844d115e395470788c11fc24f225e8c661189512860768bd10eea1dcc40c8fc881f719a402783d301fe03ec250804290d338f4434932e989b03fc07d8ce7007d30c631581c52bbd308e31695f12bbe07143184c07819e183a5d4d2251b512e9663d901501fe4cc25d1cb8b0a4609a43db95cb27de4464af1847b20de5592268c06503321664268911700ed27a60e989e89517002c57e8b2316aa20ac1424a359516002c5514a2b916217ec8f088bd0c1a0bb40c185891236018c4a289a1139628ac068800701664ada515c5fb0c1a1624272880093fb22c400380b124ce44144ebc5ab0acd2436458890c938f1acc354890d9612002c57e48698be201d41ac47f5999a20a48bb87e68fb74acc7ec47d3885e0ff23dfc5bf03451d562fc8b428de73fe400584968ddf1fc475a46e7a4ca2bda35acff71e7251e2339cc47286a0e32328cf231681164e57e843d1645153eaf78cdc83c303f40f080d9027d150e1288505102e1dd22a0c26513f114be8968f6307f914ae4578e0f1182160c0be92bc89572c6458a8c73162d1266686947911a5) (q (ReplayFast.packedGroup 6 0x1c5400794b718691c565fa8c3502c21a5a0f2c82911021c7438885e7001e51b43fa410597ba2c2447f87bd10f621cc1a9834d020a1c54392887500ee07940f7800f158232cc7778b4d16b2180432580eb1fe530761b1915290eb0d343de882917ee1df415087e70b1a15ccaeb8561001e149c0db862e820b0d341a9882910ea01dc0828ed5001d041641487bd0efe02541a9882910ea4f145ac8077069a0cbc5ee8b09165e0e9c3de826305423d6c3f38b1d0b1e16342b9804102d21df408286370e5215848768526820b010404a8c1d020a031c627c0c923dd307627e8b4d0a4e18042b0866f2262188a43ac3530f7a20a40398875183a1f9a43ac34d001e3bbc03987bd0fe91f4e5ee8b090f7a20a45bb87d3065e0d5c1a9834d165e0e9c619807710ea003c23f85e710fa1fc47ad8b1d1896313caf8872c989f07bc991958707f921d641487bd10ea1dfa625d437186b489445e4c33900a17b443e487597ba1f4c1ab83530f7a0a7c14b8b77065e2c2459783a71eb62c7461988051db221d457981e5083e570c76d872c986720a43f3887d0b1630723e9c7bd10522ddc43f8eb7110a179c63e800f0fa6201c41487ef183b2fd466647d38f7a20a444285e710fe1fc476c85ef10062dac63e800f167e201c75b8bdd16121dfc0f2824504c62a6460e815f165e0e9c6808889112222fc1c384050fa5307604982d917f34b5422d84b89783116c5e04bf5a27645da5eec26914f31ef45fb4a75906a20cc0074a658e5a1cac2f7867894bb43b431a4a3187860e6497e842f2686234a516c2511c8528a641988f51b9a06cc2df94ff25da2f724eec51b1e7d276e4578b9322b62eb24ecc00b168127463de82729393315c5bb49c191ee48424d7c2ef06b526665b68b0528e22b5a477c01d00ea23ba4c9c64b1b752556587836115f524561de8f9690c320c480a47b3954a18647c94767983a3e4a15cc66f009e0ae207dc51501f51d7e597800b164507e60278fab020235f40dd81f88ebb4fbc5d1826917162f6c0e1839a8d7f002c35f87e90fce46ac03a91768d7f002c404880b22ee46ac3f7463f91a20c5c46a453f87ae30d21eac6430dfd094e619800e81e311d400740dda9162d12021c42511c6171c472403d812e11fa00ac8d711aa22d440a8b5480273d74a9740118d5a4242007c0112682005400b80130086003c70d8a7880673c5c5d64011a092226c008800f14f2005400b8013115e20a46b94011801e299453c400f802e00540098fd9145218fc5168bf900224d04457800e805b58ec306400f80224d0446a88d301e20f54990800f0ece35e2007c7630022090c0098015002e550c9a08c0911aa234c6218c4f01e20f549909219135e00b4410899900661b1c5c9921b13b600f44c9800f13ba17bc938866f1af248244ec873b0e720394487400f80224d041219543001e567410e8a750f32037446988211886005c00a80130066266446a8c09189e0f5499086c7125a257449989930eba0ec48cc90e503ba249c19b849281e300449a088d50d4e094c00a80170026090caa1800f2b3a1e6406e80112682234c29f876d0c7e313c90d88211812276c62188d50ec6010c4cc803d006648643639209135e24b405c802d129e03c43ae86bf13b91d76023955c8a7f090caa18891001e56743cc801126821dcc00b8013002a313c90d8c0913b61d8c021803d0a7e4c8490c8507135e277401686bf8bde156c26b942c8a7f004429f93408c7f090caa1800f2b3a087453a83b10f3203740089341002a005c0098999132600cc128843d25920e348c0888d1122224c1b28c9b0b56234c3b981af10422e4c3d9890e843b00449a0800f2b3a090caa18017002a004c10e89c1209232642a1c3ab20d5087631f8015002e004c06e82432a86003cace879900224d0445789930066087446a86bf07560944a1c838d088a22446cc87b31e6d087600a801700263f64514854300224d0445782432a8603743af88d11042005400b80131332264c10e8d5d07024aea10ec2432a8600449a088af01ba003cace87990ebe32044688821002e005400989990066113c5c982510756327431f89a7129a120c4c9875d0ee647c44308893200617f41c5850d01e6011ca298293043a0d0a430c0dd0486550c007959d0f3200449a088af002a005c00982510ee6264c01988951b321ece260860c8ebb264c019888f11221cec3ae475f8c7e005400b801301ba090caa1800f2b3a1e640089341132600cc46790bd0d7e0eac128844517a622443aec7390716431448946bf802e00540098fd91452150a31fc63f2091150e2a18a2c8c7f00449a088af0906005400b8013133200cc31f80112682003cace82432a861e6400b801500262664019842f28924744128844d089e16ac49b463f9dca235462188210d4e24dc36382528b57320440f85af0ee9150e22b839e888b224c447879917a6233ca1c4443983602d2008c00b151a17ec00b80150026090caa1801113a21ccc0058a8d11622254007959d19a21e6406e8999132600cc8f7958d0c1a137c221821f0e9215c4462444380162a3445880dd002e0054009801113a2090caa18da913b6003cace87990e6656348f78cd11332264c019874d0fe220ac3f387e90ac615fc933807502f60b644958d991c2d004606e82432a86003cace8015002e) (ReplayFast.packedGroup 6 0x3b347998e2b001d38e65728f710d6638de0058af29c5b0d6444040d781ae023236fc6dd0dbd38a62e380f89c4b12dc25e831d06b51b7e36f800e9c47170c0e2800e9c3709a43de96009c330f1c9b24e178e6637ee0828b709beb20b4417800e90ab44ec83f478b8f16205c890885480673e0c91e8032807b025401e4ddd8fd217043f64dd9907a3bf26eac7e90fde16442bf4dcb8c3e188c3548f229b930f046354dbd88d246fa6ddc45b2afd36de0c08d209b3f025404b847c9b27454c996874e9b0f2cec59b8533167135f659d8e3116cd35ce2178e629adf10041fd81bf08fd356e5cb8fee9a8711c4237800e9a6b1bb40074d199082003a686cae3147a2b9264cc3fd2a46063403b4c938d7258aa5e5d2a117960232297cea30a5d19562fd865523de183486b80cf0196451261ac2d70801180e9f288032b5a57b43f387e9001e4f14a528bcb032e180a618caff154a2c4a611c8ff1a852ea639c8fa8843b119c232821c89c71b6c271426d84da3d243bf4a598a4621ce31686d70fbf18c4618862c8c93442c5a58abf0c922cf22cbc6571579149e3bd942f0a4e18dc318862d038a1b3c36b8597001e042c41f90788ef73c4ca30459785661f7c3e1942f0c6e149c31881070c5a07143bd8597003221cca4f93330fd121ce007827329fd1f7e31b8527184650ba3bdc7bb0c4d1dde3da86268b2f50bc31b85270c6218b40e282b30b2e014431387b50eee166c74447778036071427c85590b724ccc87046d385fe08fa313d5f12bbd165e00c942f0c6e149c318862d038a4ccc3be87870f86099c8768f1a8a4f50bc28e82b3a6ba2afc32a8b3c8553504c5ba42a790e62d420f2d3610a4a003c20b845b02d20ff209dc59122ee0792048c041082e10143f8813b01210a8e8e48a1282771fc40058f2b117d024620b84051e3e22fa020cc99228203dc1e6809101920354020813b011a2264131822b04320bd43f182d70fc20b4c3bf8811229e42ec2cb82a70a4a4b7415486370c4e36f415185fb16a22ea45aa42a981fe079c3178147038e0acc64942a78a4e170c15386372aae4f82153c497054504ee0488375008214842698523012232648a080f7079a0a9c409883b107e1ddc3bd800f05760adc0f3813b06a22264408914f0b2e41fc15486a70e523d82154d225092e234468642a7879a0104290808f09a6148c00e8091019232648a080f705521dfc52c87ef14a216746958c9306960acc00782d903ce41fc1fe8497054d0aa6020852104ce003c0f3808f09a6148c00e8091019232648a080f7079a29643f78a510b3a34ac54c907f09660ff424b82a1054f4eec0a38637054718448f782a88083024406a80f719324504a8482a3107a1e1c1318e7300810a8e04880d501ee32648a095090fe20a9c3be878704ce098c02082a3001e29542338c34855338dc5a842a7812203dc64c91412a121f7c3f080d506ea1354046826304310a9615486d2819b116c1fd4091879a0ddc04881e7019a35bc0cfc83d107e003a066c09103ce07cc1e68c9917fe16448a09287229e494407b87f1019a025c41e85210a4a170c3f7808d1de2226416c84971c4a383c68640cda4a20f340078d5b107e0d2c133819f2bf60b5425a890100163a540ba80f926c20dfc0634091879a32645ff859106ee4504943914f01ee54243f88d1906960aa414b82a70efe1e0cae5813f0292204c41d87e109fa003c07094c30c52070c0de83ff01223f541524091892e489468680cd2412415c0484d19879a49442598d191a6a356c04b883d0fde46ac22e9269186935be3be829d0f0d356e69595fb001d34d60df94fa9a330f34259842f24a203dc046889909aa14849b08d2b0fde204c5ed845b27d6125c41d8f2b1a3134ae8d583231a4b116c0074d1991a634365bb8ca1967e02946ee42a5a44a0a947b088d0993301cc038842301b24ec44084c93896604dc15a42a384ce0a8c6ff800e989706e4a0f95e497eb2b041d68b0894f32c141d68abc90f718d4317851d0cf921d67b288d090e71e745aa47d3838e388a392c7bd06ae0ada047d33b264d0236046808e854b3d845ba8b3f16c6361c5a64091950e281c152408f8122023c007434d94962a1c5038b4d054b2c3c5a48f8f168107963ef877c820b07943f882a503ca1c940828b770fa61ef44148357110a172c76c87f116c63a645ac8167069a3a645ac86990d4e4ed437e47d383ca3b6440287f117ba20a474c8b5902ce21cc3f782d515e655543e9847e90e71fc44148e9916b20d363f1834c8fa7071c34c434da7822bca0f2c72517ba2c243de882916ee498c43e887f165e0cbc1d387d303ca0d323e9cb2f16123d6c58e434d90521ef4392887f06a601dc5ee8b0916ee498c59783a7069a0cbc43e810516c61f9c2da916f001e057c3e983fd083e2bca3e9c42f038606e424981d915e62b041e980d91d3d1c9608289050fa6200c3f88b770e4a2dac3428b3e8feb02949e947258f7a20a43be84fd17ee09140828bdd16122ddc4ee87248fa71ef41ab8715020a2f74584882916ee220453c82450efa13f42db85f10e4b044480a8ac11e222d341d680eb1d491c564148805110207962c587e6820b1ef44148b770fa604140f288050bda22020f2cb770fa604143de8c7d03ca1fc44038c4b0f7a041463e81e50fe2201c76c88290efa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca6b2f8f2922ca2c5c57a824316362c2c7998b1d229a455430b80bf0dee27ec53d8a3f162a4f6c31e8bdd158e24e4448917e92731e94728923d1dd6404c31e8d792b1a249c5d6892b1092268c499895b11a60c3418a8fe509260a4c10f81dd008e24e408c800721fd3ca67998f28a2cb090c58d8b0b1e66459456f4fed90423fb28b2cb1d13f629ec51f889b1e56459458a5155963a27ec53d8a3f07420ec456f8ac711363cac58a9155162e459681291639dd648f47288934a2ab4c9c13487bd1cb924d6807921d126945361218f3316162c6c58c8b1d13f629ec51f8f2b130a3c5c91e9013229624d4728c4411ca1452e40e8fed887e234a799caf51e6602fc57a86df04a7094c472435f817e2bd41af86df11ca238423a88372385365679583d8817f02fc5d3c243163528c665f8b1891771ae490086fe8ef31ae494a40bf96262bd453d8a3f0c9e02fc518914d162e2b7c44d8b150f1a1cccac687790fe61ffc6ca83b3229622ec8dc8e55019e060451091ef0e0a2a2c2d28b1d0bba487435c8ba69b2b2c4c57a80bf1462453456f889b162a2c5c32787790ffe1fcc3c687332b1a27ec53d8fed0c1e183406784e5175a26d46ca8483257a452a8a6cadf04d2193c44d83bb264e2c5472e87890f7a1f0c8308b0d09ca0eba73dc7b7032a3872518cadf11362c54556864f13f629ec51f877920c21fcc3fe87ff17ba190458b8b1100162c747958fe1243a28c458588491bde2352518cadf11362c54327848301ee39ec5868b1d24161e8c272820f1c1e0bb48dc88698306185205fcb1315ea2b1c05f83b507622ab45188b0a817f2b1c5898af515be45345568a31017e1de6707907b00162c7205fcaad11362c54589864f13f629ec3f986411622002c79580be8c8328ac8f740bf91362c543fe90610fe22c4c58591430c9e227c4fd8a7b147e002c9098b1d120a3f846ce8849161e234c46a80a7122a040405f88130d4e0c9c32086350cd214a43bc886894632b7c44d8b150c9e27ec53d84831cf62c74795920b1c1e1fc43fe92bd1caa465c3568b0f14622c428a6cb130c9e2b7c44d8b150f4a2bd44fd8a7b147e3fb43078f730c1a032c06784e509be01bc21487f30ffe2eb44da8d95090646c48a5d2c31516482a6cac11316262c2c6ca81d923813fb60898b130c9e2b7c44d8b1513f629ec51f888b111e17ec8ac83d91182563458887f10ffe484c0058b1d1fc23fb45858d9503b221246f78ca511a53fb6241933b183646c407080cf229528c60058b1d07863c3c0808a310736204c7f6925b042e1fa273dc3c30016118c5888f97073239ec58749f9850a3c3c98e89f883f30f1c33481f8a2970604091435d809e0f1c3e1924106b9451636f88e4a27b2c043ce8b04a27707ac39651358cc221ca0aec15d018d413e457904ea0db22bc83644a18c8e1282898c8c929d9429e44890a68f171ccc3c54571804a15c24f4c00b13d123e600588f8a1bb002ca1850878ca64372358c361210d19ae45b866a8c7318e43585127907629c2890c31f2c51447e4148f42a233002c9da417390761f9a0b1c1c52b8d02360b1808c82bb0574046416982d20232083c1070119034e069808c81ab0354046416f82de0232061c0c3011902b6056808c8037006c0b94019803205ca085c0190215043600c810ca22f14643348632a21708b415a82b70f96014a872c5e30a32155a870c6d90c5943762fd90d6a1b70f347af50c98bf6161430650c5812e024c07c86e2886b23dc21a41a79172069a21acf330869430e0778d5ca16b2344a679414832306440c38c34a14b3ce456e50938bf62c8a129cf3308ea094a841c8430dbd41ee78f88bc9f5f12f47d784b6a0df49047fa506d993a1adc8738c92a0d7090c5784f219e4226440464855a86e21520b2c1650119416631786350cc214a2828cb772b522c6a478c89b0fe223c2822d14d08a6003a478c00b11e140be7f887c4a053370c99f8bdea02717e431e8c389ff313b4b054ff783e619bc3944ff5abb6003a65bc661196d3fce4498fd98c9e183a7eac397063610d20c9c59d096e12d40c982fb00ed3df630b86f70d523df49ea4fd1a72a4e4a7e4c643212a39141ea86fd1356076c2d189591346143a7e1c0c922e13ebe18e930c9f53190c31f96529f4b0eac00f928d231203bc4478891214e33e476489369f4306041ea4229820208a27cec8b124463df60058b549eeb117425b4f7196aa2a6c50d8a2b18291f7e29187de9ec74ce423087830c4e0e5498f4f5f884612ca79dc1c72bc93ce6570843d15e5271e57f89c715f53cc6291877c9e4711c40074f1b8ec62b845799021087a234a789c6d911c13c46aca8ac09e0b1fec8b247b98dd61ee2780c8411086003a77ec26317dd3bc61919079001a57ea021cd63107637340e380f9008633ec2e18d469c8339040074ea595f6180457e40c7818e0232081c467097100fe081803e9d470ca418d887e9d3b171c3ef4e9783e623fc25e4e89814e04047878fec9d0b0d7c21a4e81869e119425d4e7d91622304341840502960ffa73dc0e1242912a644084a910f932662ce8065193139e62598e4f05de0fea727d2ff072d392620291e09c7b0d3c9d2443599ae14b471e443383e619bc39844098e7622541058772880f10cc21a84070811073e37f81cf0df938f636e800e9c57) (ReplayFast.packedGroup 6 0x1c3458591b9030646848f78b0f0cae4be4556470d9882212491e88d50d8624d2374c24303aa1d8c27a8b1123922b7c44d8b15117a1fcc05f90610fa22b1c3f887890e6656348f085fb163627ec53d825117a6390c40984fd0fce158c34092670d4e05f493e8719257902fe1218b1b13f629ec05f86cd0e1e1902135c6c3088223520eac1d5161e1c3458b8243163627ec53d8a3f23921ba458e8adf11362c54812916315be0754587870d162e226c3748b1d04d6416c2f78b0b1c1e240c47f87f10ea63ff443e46e9acc6075413591c90dd10d7e479835e8dd3002c5888b0f04862c6c4fd8a7b0c7a36a458c864111e6044c1af94350dd109ae8e481d5161e090c58d8b130c8609ac58e800b16221aa48c4426b962602fc64f8c6083ab1c3458b853103aa2c74135965f162a090c58d8b13017e27ec53d8a3f239214cc807921d1d8e02245c9891d137217748b28bad11820604366870484d71c3458b81d5163a090c58d89fb14f628fc8e4866104d60de44e08a2b1616597c58a87330f1a396c353862d0c5e13f40708e43298a094412a83651dd648f48078d929457597c515453f83e623fc29f4a2b83aa09ac481c70d162e090c58d8b150f1a1ccc58e905b11fe17bc70787f110fa221c409835721f909ae57a965f162a09ac0ea8b1d201e090c58d866109562ab424189fb14f6195c44e8903162217ec70791e1180e4af2481c66110ba3144084933c89570f0c114426b8cc2472438681d509562c643868b1703aa2c7458591c904d61a9c64088d50c7e1104b2f8b15239227ec53d8a3f247a3bac4ed426b8cc21c3458b8243163639fc316862f0a2a042408391c304d6240c3c69662920752f46fa821b28ee1fc43ad8be1162912ae58e8b171096205446886a70c5a13f4b2f84aa83ab240c0ea86d90c5a18bc81988f700162c4491091e11136536a0eac90300162c4405f81d51383090c58d83a713822c2a0eac24316361b3458980bf0e1e17ec8e4837913f629ec51f860f1456462478b8e992586212c35381d50d5e0bb40c183d90c5e2eb444d80e1172641f488a490380162c4431b86610cd202fc556870f8bf627ec53d8a3f0c1e033c56f889b0c1a2c548e48f7309be22f43878d990ffe24aa386c70d17f6240c9c68b1c97f7317c28e8e9d1739240e5fd870d14e202fc62f851d0f060ca41228243163619a455683ad120622347b2838b1fea038460c4bfb9f8e1c32538c51d226927061bc824316360eb4aad8adf01ee2ab2386d65f161e090c58d863d13821c346ca49398bb6216a386cc1d13822c743868939161e29c447f884b048627ec53d8bfb0226562436a8641162130764e08c1d0e1931863598243163647247d44c1d963a2c3c58982431636190c8d9919493831c3449c8b0f1382307458949c191ee27046304939acc64f6c49c4c1d84862c6c005883b16221df427e93969273090c58d8b0f16160e9c1bc89fb14f628fc8e4923d0e32002c58e86b517f636748c18e530932396c79981131236249c4ae87f714011c661218b1b23922c3c31e923d13f629ec51f8b1123de36a48bf939f228619040658c1c8e1b2c3c05f91c90e1a3ca438c8b1d11e6240e58c8da92cc51c667948b0b15ea090c58d91c91192240c8aa8f33202624e47728719102625fc563493993f629ec51f88491dd6598a38ccaf5017e47241218b1b247a3ccc2fc86f70ec627ec53d8a3f1dca4a9c4098adf124e1dfc3be889b04de145c58a80ad22d224e2386caf5017e2c3c38691c91e9e2c7438c85ef11fe29c43a981eb11aa1a9c39751e3835a235238ccaf5017e1c647a7c8f723c529c62f788ff0a9e29d4538471995be226c6ca470d817e2c3c33793db0e1a597c5878af504862c6c5568483239227ec53d8b15234236a40678b191e9e2c7470788c11e664af2386c0bf0cde2ab431b8f290e1a1c64b2f824316362c2c8e4876313f629ec51f8b1524422c7448192611e66404c775884b10924b2c90c8829060a2c44a368a70a44347244798e2698c710bc5d1404398c6358c2318042a43709145fb521188760734249410d83860432906c0cb0c213ace28e8eb2a4072c340c28b0e8ed722443b5838aa3f707cc1e184ba98c31b7c630852d238547d63e88e32a3c74b6436f8c61280623928e4cf2b00163c7a8dfc88b1ee546ce768888b1d8d2eae67c8baaa32b2c744fd8a7b147e49ea0eac6b70d56075458e47f78b660c34499479f8f3e1fdc1118fdea1db029c86a826521d946264fd85fb0c1e22c446081830c1a22f42c48a7b05da249c4d689510d02130c0fbc5fb11621a0c34089fd02ae02042b341b786ae23d42318c77231232440db81f6a313118c1e084b4a2e31b6c07f8bd0a29b2eb4495914d17251ba658883ad0c7a17e44fd8a7b147e35743118c07285a1aec26091e120f60bb42c4892712561ba48dc4bfb96362ab41d68617286a29ec51f93431aba1b1c3629171172611345fd8672a2e32c6c55689fb14f645c4b315183887a104494988bea2e317e431e8c071e662eb48b2c7ff1c1d45366cc9114a1ff0324063475391923cac1218b1b202643fc794848314f628fc3a98c96a1ff090c58d81ad0d8e35723a9c42f04862c6c4648f2b0c7e1af458886a7060a3ca457a965f162a227490e8c1b07722c5c3a983970af615f4137803f23853ccea1685891c1d)) (q (ReplayFast.packedGroup 6 0x36f4235800e948b29143f44fdd935a3e162b392669ebf0c6c2594f3983d62fe278dc7e90fda17042bf4e9387f611ac234800e9a23025c04986f4972b2dd46888b6281d303a40728b94933b26742744e759b522d1270bcc6b132a4d323d6c7ad06721fec69e4a8182023e5c92d82d707ee445c99f8a8092cf20a43f446558016227c70b87570e7a04145b8827d16c63cac58e8aa31446299c327958d117a34249058db50ffe249c4958405165e259c73a81ff1f0a195273ac2251a52393e26f874e8cab0f34018807500e2281417e8bff01861a4a018c0f706ae0f3444f964d056200c45e686551102204c6fa876f290e13f434c85570aea19dc03b88a71bf7035c06346558b9617ac2f2870500ee003c0e581651ebe035c32a4bcd905e1fa2018c35705b246ac981803109651d5e39e889f1e961e346fd468f80162c74579875716ea322c5e58dab0d1e059c76c89e88eaf002c3278b1d15e61e743f991590852183c10d80c906ee2f3470386a70d222f2c2bd87571d19381e1d0864f1546288c495894315e6299c6cd86fd0dfe2b0406885d103a20ef4057914d161136ae8228bcd82da2f3266ec7c319d1314623183c303e647ec25b82f91c9d1d7e35486b30ebd303645a92e4948b0c9478c88808cab070c06343a398f619a41d1456598f619a428e83a3a0ce1ed407f862d0b8e4d5a19bc8e111c611bc0d042999586090c578829915da1e6456e825115522b841d18a7313e628dc5228adf066e2b9c0058af3214a470c4578f1b0b563fb491e92a7071a204c64d80e70d4e276c3018aea866f2b84578825114e627cc19b8ae50c9603ac30086232046337219bc8b115c22bc419b86a718a2326c579433795e20cdc07380e301c21e641288565070e224460687728acb2b8453989f3146e10bc79c843911d6204c3ba8e9109fa09043198ae30cc2127219bcae10f3209441c6838b085e3ce44488c511d262f4a14cc24315e22aa456e8ae107462b0c53989f3146e0a64458833715ca36ac57990a5259236d464d8cc104d6310c91e92a70d4e2ba432a80e107120e344498365049a24b45c98957175a243c0ab85650d0d195653989f3146e2f4432a8ae29b572b84554824315e20a6456e83a3066e2b9462882af1d2933be1c682451bb1314635386d91b362ba219bc64b01d618043118993245213f43538af3066e10bc74a433781d60cdc1c647818dbe3c8a19bc24523fd0a661218add15c20e8c5618ae7066e2b7455480eb15e2192c0058af32386204c57090a514e627cc51b8dab25920e34446889111260d9412283151872394c3118b93126613f44878781098213fc3c48ae32c9a1ed45778aeb067a1d2c8ce8298866f090c5788ac315ba2b841d18ae700162bcc8e18813214a2aa453989f3146e2b9415792c919de314457489ed25c6432c5778337202a381c5714c518d9e31440708a890712553483e4e07808e076486581270252123c703833101c6039c0c1900099df2b0c1218af115c22b9c0058af3055e2b9456e83a32386204c8528763155229cc51b863723ba2b8c02387af23d23f745778e7503b2432c0938e070662039c6774e7595ce2b94409800b15e62b745398a3715d21b3c73a87e92a7641f46588ec9236e16cc8784fdd95c22b9c0058af314e627cc51b833d25c6206c40e8f9b233a48448788933080a249c7ee8cb0a3bb40543308aef25c62ba28e1c8c9237342947724f1b91923c6a8d9ccb921d93c6e5768f1b15b915a640c8568a32b0caca21518391c6238423786de9e5f238479786de917307ac007478f96662be445c878ea26b04048718c7b00a93c8e79188e49d8b11047624cd5a40244d265ec5150a32013c31b80fb028a051c06a81e9045632f466a4b85809e2e142f7866f1dda158426780d520aa05126d7c6db1b5d45d63b983150edd3e8622095929b0b19a402796491b0a079c7d58f5d001d34d690e80891a6a1ae449989b327c534d672a92830e0502e635488c105da02e20d0c6eb1a6902e632186010c423e841ea9063112a1a0c0d080b9124e0fa49ba466791fe0d5c2f78666a2cb180444a516391e638d48aac6df11c144d61a084928b9b23d42e651158dca1b8400750fd879e4bd406c9175096d1c9611587249feb0f1c7fa505b8c6218b407f8626989b148c2928c4ca06729d44404ff58202309279ec4d71e793d3e33791ca8b9f1b1c2e74f2988be11840074e9da67624526c9c8ff25ea12dc25a81f119e70d5403b4c9f8dbe239a630c5e510f901a647a883100d130763568aa4983330640de8018983303140de801a97fb23dc6794bfb8a4a18b2081c1eb02050b8e37e86ff0b0e0b8a515cc81103e47724e0ce5d072d240e3e184f4817f02fc56f4753a6523a9a255c66509551c6690081de817f090c58d80bf161a194c44d8b150f46083c27291c90e3227ec53d8a3f0c1a0ebc30a88c1112617ec2fe85ff0ffe0324305840523722c44495821b00de002c4898377158e2c7410083a10776460457a471984862c6c05f8b0d0ca62b7c44d8b1523921394a81470f903e2ff2386d2dd020d1ba64148bf7029a2a620eac7bd06ae498c44088ff22dd02fe0ea80bf162e1eec3da835fa3920f6205fc24303aa1d8c27a8b1123921e2458d89fb14f628fc56f889b162a1ccc8f0958d117a0bb43f99061017e1ba457a835f163a) (ReplayFast.packedGroup 6 0x30c5ba8af300ba226c6d48b6a895f0ee499d8c1b06ee0e5c10b80c081872bcc061851110521f9c2ba87e91dde00c40e9903b16ee4bd425783551fb60b2400794871a2e51b435381c50376445406384b301aa0ee4a5144af8186144441487e900620bd454c865510524f143f3857525ea074c350932902ca49cc34980c7079e0ee494b87868187030c288803103a640ec17a8af309ea195446f85750af601dc97a86a126824ca46fa834f02ca49cc43f84af0335237e83f9329239d1a8603b92f502c2078c0cd46558a2200c417a80c903a642ec2ba80770d42035c34993290126237a061d03b15e613d4288803103a601d4038835525ea4fe44f486550192030c34986a711be20bc43f888111fe172c37e8b6291bf40ec5bb911523422d3232ac5110062074c909914d001e521c34980c70daa1b940d140319b7e2dac81d8b7700ba23e43ab884b0a220bd458e8a2314ce2a8c4f488bd11822bcc3fe87ff080a103c5d68927134a26d45ea8b63140a0ac466f8d370e821d2405284df09ca34a40ff91fb0de617e46dd81cb1f8e2dc43448adb0062323c46f86548d1342f41258c6f0b62143232acb1d06ce07fc6df8b6b20762ddc8e787e90d120b0432a821104962b6a6ddd1c10dfd34de30686150bfa41a43054bd59b7e2dac5118a67286e23fc1aa871f2a7e34dc25c8adb24d22c242178361188e45f41248fba8e3f07ac38f8df527d929561e78e9693d340ec5bb91190c9e194c32b8b63167e562c56048f99b7e232e96f8b6a85eb0bd4288c7f100ba22f217ac2f528b2495c750845b0af64d0217ac2f5207601745ca88c1080a2f246fa87e70af64ff400742f591f248eca1b816f13d2232c6d5405d9e56489452a92ed00ba3c0c92b89e911f250da02ecf2b14aa4bb49128dbb1112017481d8b7711e22dac76c8b750f3a0bd4746845708b22c249a0857b296e57a45ef8b71221e204c5ea42f585ae1fc40328bb7296e36c428893f480bb40ec91288f11e563a2c91288f11e5629549768ed91b76222417a805d2a5a54c497bc2d508b20fea02ec57d20762ddc03a95d32a460174409845911be2c249a08691107a443c5b88bd59b162b6a17ac16f08020bd45ea52eda44a1a7497648f9883223e26ddc6d51b7548ee2be81d328a250da52ac8b3244a3cac4458889090640ec5bb8b63172a193c91d92f70c1a135c30780c920762e545bb92251b7e2dac3ab88891e06495c88f89e916e21a945e188131bea1dbc22d816d2afe071427e8a55018d3c0e2ba92d500ee3a845e48f0311f14bde81d8b6311163cac91280730836059c61a8071090622244598b9524762bcc9df9555242634aa91dd03b16ee193c5118aa30fe223c476c8b6b02ee1d5c3a6860d118e139c91d52ed82ce106c6d552e5918222f420987fd125d27a692b89e8a5bf36a45ba52d9a5462dc295dc5e727713bd609f81430cde0152779c5e71de6221477a806510bd4ade01f800e8a5b23dc8a4852ca2ab1b6447b9635256d346647b883b22a914b647b91550a5a346295bc8f71d9a14b400752b19d021b7a957c73316894a8647992949e7757c479d52958a5a37d48aad14922a94a363de92629fc72a4c73d8a968a6f1ebc29b44c5898a3f8a942c34f11fe07cc74b84bb00ca4d1a941caa314462e5442586409f2b01d403886a28a1f13a47ca850ea4f72eb42c18589115a184a6a4c0a71a923e5a939c377113608fa934d03b16ee2b6c1d083b1097a2cba887c00b24d22e540058b7104fa49cc5a68b751b7e49a45bb84f5286e49ec32b865315822cfc8878af3009e18dc11a83d3197a525c00e8e68a4f7002c6df8b6b0fe60b6c399926916ee1e34511867f146a36a49d3888b1e560ebc167958d0c1e231c26b82fd080a060c93d527380162dd46df8b6b0e6649a45bb878d144619fc51a9273286e0b6c3f9863d285a1d346d484d709ce3cac16788c705fa10148cb927b88024cb40ff816ea4e749a40058b94a4d3226471b50458d3a50dcad182cf0d1a15ec8228402a4cb195c560524f93ce003a6dfc00b1b7d49267878df4a4732c241d58ada979305b45e452238f7a13d2910c5d10d561bf28dfc2490715451e071838aa1bb19a42ac85610a3a13d2834c21b1546299c0648377079a0f3c56d933715812e56347848316ee2dd45b18aa314462e543ce87f3117a193c4639159085222cc8df82e920d2183a072c2e9265a249c03789a301ca53443114f7b9d4e031a750c459294215d47bd4e078986159a0b1c16303ce05b422d896b9db60722347cb9516ea25ac69e9221165e2ddc5b18aa314461cf43ce92a91d322c745ac914709ae36a421488c722862224445821b15e61014209958d09be183c347892b01922814a66894306ee381cadc95150d4e4a9416b8ea101a202b486e94d717313a861d08a23154624ac4918a67019601bc56d804d07764eb47508b08a28f2ddc3ce91470e9548865bb8df78c9e2d8a69ecb750fe62e566df8b6a92d72bcc9828b7716c619645ba87a90bb214c4597873d0fe634f45ca938b066a0cec05287f30f5214d43a58df70ea216c439b8827044a25ac4ea52118d5e50fa2d4c50d0b5216bc34051fb8e6e49128f4c91b1256255c48984c311594776a7394d50731470e36a8692a35706040c18128a29b20bc3f482c92789432e2f484f10ac10576453815ca08b))) (q (q (ReplayFast.packedGroup 6 0x23fc7428aa314e21bba54fc833011d29c645788ff11a610bc64881eb1be927a63e48c788ddf23fc0358a6f1d0a2a8c457835711be234c2178d93096a17b420286ef1105237e0358a6f1026237c54d83571b822a0c02989e90f121e5c6758a9693d301ac53788df1536204c6e08a8300fa01ec03c805b00ae0164884889b09ca55ca46fc06b14de204c4f48aa31132237a4f4c8f708c6150464f497584960e842888a7291bf204c0358a6f013a028c40a8a9704d21e1c63484fd0f8614e4541489980d629bc3ce87931fc5144628884f50d4118760358a6f0f121edc0c5451180d629bc03e807b00f2016c02b80590a22226cab988990fa2187244cc05900b601e403d807d00ae01ac537889b2ae62e1430ec4af153514460358a6f0f122e1454d879d0d4113d654187a309e9092e1d0806b14de092c53f83b3074e29ac53b8a732366115631e8a868497092c3298a82849701ac537824b14ee0eb453980f714d5092e31e8a8700d629bc32b8a6b009e438a035c243153e092c543863d04962a1c22a809f014601ac54786b30e0501ae1218a9f00d60ec453f83b514d607cc1d58a7714e60e842888a9b11fe187420b8c888c3b090c54f806b076a29ac1d88a7f03e6144454d88ff074211544648a7b116e187421793d9096d144622a807900f6016403e805700b6144468d8243153e1e6487c4769902a216230ec45500f201ec02c807d00ae016c2888d1b04862a7c3cc88df0496090c54f806b076a29ac1d88a7f08aa01e403d805900fa015c02d85111a361e6447f818b11aa1a9cac4424b84862a7c03583b514d60ec453f83ab14ee29cc1d0845500f201ec02c807d00ae016c2888d1b122a3a748bc842f14f622cc46a88d30d4e2054ac78a9b0cca4aea035c07900f6016403e805700b6144468d8243153e1e64050809d013e0a4c122825114ee01ac535861d14fe124c217824b073d187603c807b00b201f402b805b0a22346c050809d04862a7c3cc829304a229dc30e83b914e518760358a6b00f201ec02c807d00ae016c2888d1b014202741218a9f0f320a4c1288a77048a027c1cd824b81c21da2035c07900f6016403e805700b6144468d80a1013a090c54f87990526094453b824500d627a4543406b88aa090c54f897500f201ec02c807d00ae016c2888d1b0f3222bc03588d50d4e027c050849314fe185c359861d151d01ae03c807b00b201f402b805b0a22346c050809d04862a7c3cc8455052601ac3b6825114ee091446789e921ea2a1a035c07900f6016403e805700b6144468d80a1013a090c54f879908aa0a4c1288a77048a3b94035824b14d5187647f95890c7a062a125c42f14e60ef41cb406b80f201ec02c807d00ae016c2888d1b04862a7c3cc845500d631fc45788d101420274149824b1fd2289c04f89e30c96226409380af0c3a242c3b789630e66089a035c45500f201ec02c807d00ae016c2888d1b04862a7c3cc8ee5085e028404e829304a229dc1228a8713d229ac32b806a93d3029c539406b80f201ec02c807d00ae016c2888d1b014202741218a9f0f320a4c1288a77048a027c035812692eb115403c807b00b201f402b805b0a22346c1218a9f0f32237e87c8a9a88ab115454d8aa304862a7c53988df07560ec41da8a7714fe29ac63b88f50202335c0709173150d237e539845515362a8c03c807b00b201f402b805b0a22346c1218a9f0f32028404e809f052609141288a7713ca29fca228493080a102c2178a7b072e0e7c63383bd01c22654535929d024e1974547445584862a7c551845514fe563c4258243153e09f447b88df07560ed453b8c5114d5237e1218a9f00f201ec02c807d00ae016c2888d1b0f32028404e843511bd11561218a9f00f201ec02c807d00ae016c2888d1b0f32028404e809f01460ec47f48e110526511424987f304960944205822708aa25d44b148df8526094453b4899813a027c1da81288cab511453f451194e6144444c8a9f2b1e195431e8653150e29c4541465580b2016c03c807b00fa015c539889b2ae6144432a88df04fa226454f958f0142027405184af153620a45fb8ccd11fe30cc12284fd029a4bd403b82930a7237e40f883a11b222a0c4ee8f29096d237e46f885590aa2a7a46fca730f4a1a8232aca730caa1a8644d8a928cab215454f80a101461e9432a80a114fe215454f83b1013a1e9428886a090ab226453947579006259a350d21b0525144602c805b00f201ec03e8057170255cc3c480a1014614443dd8655a1ee2a6a288c05900b601e403d807d00ae2e04ab98243153e1e24541865309eb139488444af8142028c87b433fa49a0cfa17ac8bf17c24564207840d23f64cb2018c03115e501763ab879d16e900c602e85110062074c17a903b16ee1a842578235261215d497a807701ae0594349819b0d4e44640e581f10dfe2d8a257c0310a221a84903805d079a074c81d84af172a13d49a094a10aea4bd41bb94c101ae01da257c0310a221a84903805d079a074c81d922306ae041415b86550842530418184af04f51956288805d0d420f3417a91cf0aea4bd432a83768d4301741e68511006240ec11586a124460d5c15b82170fda15d497a92512bba1952350c22b20762e5442a94b70d41215646f842110a9237e42a835127f11a86a3b8f49268113d6a4391c280bb) (ReplayFast.packedGroup 6 0x130c7b7427f80ae1b043618e0f23c20bb42fd88b11726260c13f805f030605f43098e070d0d09fe02b89530bf649ea125c68303170f9c46a41898f76153a081c63d15f503d602b8d5d01da404c46a863f0702437a051cd9f08fa0cac778409fa3c22c4204ec63d0ca62cc2046cb4515723454580407d91121dc203dce3915d101e616b82cf02d2057c2b9807680d736a4580405b911622c48918b41156a19146e540598fe62d6a011c057004642dc026405790aa563c02c805b00f201ec03e8057170255cc046879d15361e3454b87a3150601ac537809d14fe0d5c47f81031b82199c551881314ea1fc40f580a0813b016402d807900f601f402b8b812ae602343ce87691535023614e8a9b0496016402d807900f601f402b8b812ae6027412280f514ee023468d93b71026027c53f80a314f626a46238aa3085e4df2051c09f14fe016402d807900f601f402b8b812ae60274122808d1a364edc40980f510460a7454d806b14de028c9358f45083629cc200818924a1028e02c805b00f201ec03e8057170255cc04e8245011a346c9db881301ea3d5c735827a813f092c04e8245011a03d44118a771c76511413f845114f5023614e8a9b0496027412280f514ee027c0518829011a29fc71d88df04fe29ec551842f0f021c04475408d813a091407a8a770496023453d89a9188e2a8c21788f5185102360358a6f0f7a0d5c38a8ccd1052027413182672bda4b5403b818b151e14ec5438f31264a023422d81e3114e25aa0c5c8ff03e222145fc818a853b016402d807900f601f402b8b811131028675a8cfd1dc9027605086a1150601ac537809d0146194c2578a930f6e4d5427e85390f52278a0c5c5e7001d02863508a830ca601e403d805900fa015c02d8d1b0dde2a3c07a8a7701422a6c14e84f515461e0453d818b085e10c430e8a7e831703d453b86ef151e028454d84f515461e0453d836103162a1c36c86a115061e5c051809d049614e427e8e13071113d60508a9b0dde2a3c0358a6f00fa01ec03c805b00ae016446f8a7f11fe187421788af11a6204c931880309ea55ca312c8d511ae2234767461d8d421bbc547806b14de14fc1ab8053057a0f34539429d80f201ec02c807d00ae016c68d80a115361a84541806b14de1f2414e40a18d422a0c3cb824b03162a1c3778a8f0142027c875862510262a8c36c915511d637cc53f418b8d422a0c323861700d629bc04e807d00f601e402d80570146016430e95730f46062c29c84fd0f061ef454d9097130d18763508a830c8e185c04e80a30c3a28d45138538946b01ac53784fd0a0e4d5454b4a278f2e1ea454b89e397ee2a6a377c6a11506196483144f58d4213d229dc6430a751a863778a9b0d42204c5d989878f3a43aa350c06b14de1a8454b87c30efd1bbe0358a6f0d422a5c3e18bf682071f442f78e330dbe37043338357106e003c0f5810300ca1cb2350c6ef0d42563a46fc0f514ee10f413f46a194fe1da4350478191e6458c71a88370f011da607a8a770496028404f84931eb610bc21e8a7b154623cc71a91448d43028405186a115351bbe050809f01461bbc53d876915361e4c42c8813102a2a8c22e88e311d623dc380c6a70e022a3a3b4ca7300d629bc1ab87d100fa01ec03c805b00ae016444d83cd2ae60adc3c6821b17c21fc4333958e8ddf01ac537809f01461bbc54d87d10ed223fcac1476980d629bc1ab80f514ee01f403d807900b6015c02c8a73079a302c15b957304361e345f087f124c6204c4158b9f15451bbe05080a30d431e4c539885b0fe61a8232ac82b1b8109fe125827e8c4b028405187970ed11446046807688ab0f5c88042978e3e12e207aca7300d629bc03e807b00f2016c02b805908aa03d414b8a7f01ee2a0c44d829d895e55ca14bc06b14de0eec22a80f50a222a3c12580a1013e028c3818493085e24545439047053903d6350845509ea14c407a4129877609a499387c31cb903d614b8a8f14d61154125806b14de027403e807b00f2016c04f805700b204a409380cb01c2317468d878d01ea2a1c29dcf810d520a763598a3481eb01e403d805900fa015c02d806b14de038462e8d1b06f2289c4f1861701ea30444a5894f048a2594802898718de143400484c1044a1d3a14bc45500fa01ec03c805b00ae016414e889b2ae612bc5418661052e04246f588de895f027405184e50f4614ea14ec6a1148229ac22a824b013a027cabb829794d611540358a6f0776092c04e807d00f601e402d809f00ae016462e8d1b0f1a1ccc09480c9095e0ddc10d8c11274e091414b829d153617bc31244af849611543c6806b14de0eec20284af15361bbc32a4a4194d61154125806b14de027404f8a412aee3172520ca8308aa01f403d807900b6015c02c8d1b0f2e062a46fc24b00d629bc0079313085e3ca413f8a7e88ab115432b8a6a88ab11540358a6f077646cc520424b84962a3c327824b20c62a3a125c3a100d629bc1258a77075a0e9c5398a6b14fe07cc46f835711fe14fc52a842f25ea17b42e68aa312ea2f56844872c92eb16746e38ee48b9b17b447f8e8108ce1b7c007872d0b3a173246fc06b14de03dc5418a9b0f5201f403d807900b6015c02c889b113312bcab9424b84960e844ba8a6b076629cc53f88df0dde2a6c44c90eb15351bbe46f806b14de)) (q (ReplayFast.packedGroup 6 0x2c24327889b13c60dd44cb81430fd203846fa8e0301fe2bea4f1d21306ee3644064914d0c1e4744acd86e5185d14ee005853a91af03341d588d7130e2c1246bc84b00ae03341d5838115fe193c4fb81130c811c2e0f381cb019a0eac1c08aff0c9e044c37f89c711ae2c144c3870b15f9261e65f8dd08e1703341d5800b0e1600c246bc03500ae193c37f87050b4a172c4fb8531113e212c3208afd0016593458488af0d72383c46090a105da17744d989b512662eb4182818323a2185428c8a84807703dc20b803b2ab51da63378768913317a434d87288a7714ec58447699d66226ca3e453b8e162c121c0c0cd075614ec47f8b0507022c24385d1c51ba114ee06683ab07022c2445783cf03e614ec35392270e0330ec25b453b819a0eac1c08b09115e5624035cb05113601aa1c0c0cd075619bc0f980f7079e002c47b84af0a6e2f641c0872a8a6f002c57e88b111ee0f3c0f986df08ca35c425b44af91ee07cc9589588863f12f417d8e24856319bc0f988ff23964ee494284b704961b7ca0f81c70de90a967ca8e24819b03dc06686370c7a193c5668ad103e60a948e58ad7095e2b6c18f80f7019a18dc31e8acd0c9e2b440f982a5095e2b6c8e5853705622b5c299825d15a914de07b8acf1c9203dc06686370c9e2b440f982a50c7a2b342578adb159e1a9c36d86d7001e14dc1e784b3063214dc56283fb154a2b1a29bc8b1187513d60f983cf0e5614ec21986d70bd2003c97a949c895f23dc36c872a854b033431b80f70c9e2b440f9863d159a0f3c12582a515b6002c5f388f707033e542f492f51c490a9607b83cf019a18dc31e8acd0c9e2b441258ad7054a0c7e7598ad50a660ac644d8ad2854b03dc06686370c9e2b441e7863d159a092c56b8acf1c923e540f982a50702556c07b88af079e092c0f982b111a610bc259835b063e0c6468e42b181ee0f3c12582b115ad0e065628b9f056320545ce8ad4854b1b3c3858acf1f2a3924712424b8bde4ee494281638dae1b6c00740cd819a226c12580f715a62b14089816300162b6c4578da915ae3f1c6458ef9203a2b1a125c0f715a6044c56a924b0e66058c0058adb115e28ac01a805715a6002c56d853315ae22bc4f788c1117a0bb43f8932919160674563840f1269058e02b89ef0549033602b80f711362b4c1258ac513de0f3c0b1837724e6086c4cb86d305ee0ac40058adb115e033456a924b0e6614cc8f8874f15ae137c52a8a2b0fd22b444098ec71ab5033607b8ac50496226c1e7816306ee0ac40058adb0da6265c3f48eef102620fc5cf800f019a556a158c05701ee2b4c4f78113054b2b3c4588da90c81058e44d80f70496032406c80d502c647bc567416381ee2b4c0058adb02c60a9456b96430a662b5428b91592cc10a963378a550bde4ee41a7953082c7002c56d88af15a636a456b8e0f0fe244448a681d3001e28140b182b0849703dc20b8ac7007722cc6b8403983e63d3a01bc8e9001d00d627a8a5b049628cc29b8a37006a28ec134889b0776317452b81090076291c28e9334806b090c531838114ce00d45218039006e1da201ac4af0486298c3808a2f0cae092c519838114ce13d452d8039006a00dc82b803b148e14749b48a3b075a3ffc1c68125024e28fc51b842f0192072c20b83cd06ee0a94259475d87821d723b4c43d1a3d1c0627a8a5b049628cc29b896b148e12bc01dc24314c6194c01a803b0e01092e1218a6304961e9425745378486415c53144519e1e0a4653a930e8497090c53190570702299c1218a6309ea296c12583ab076a0ec451d8a2f146e290c0808e891d3a029c48a8a4f012e1494137842f14ba307c529424b946e14dc51d803500720a4410d838114ce090c27a8a5b006e1da451f88b708a2290c1dc824b149e3a242938a2f024a21560648bbc84970e045338243116e13d452d85fb23c2101412583770d4e1ab40648a5321aa149c30744518702299c3b48a3f116e00d401c84f514b6090c531803b1ad610dc52f88d3102640542288a468ed314dc51d803500720a4410d82930702299c12184f514b600dc42a89150a4e28bc09388af0ed2290c24588c08ed3105c3b4485589ea296c01c8035085e115c234846b1486003c6b5852514be29d49bb86350d4e1b8446a88b5149d1da61dc9179259e35a422b8377073209bc92c81068a6f00e413e838114ce00dc1bc8fff07160e3451b888d085e10f429b8a4709ea296c51f8a430a3a226c52b841707f6527c93787830f7636a452f45378486298c01a803b08a3194c3b485368703090c531800b149e17ec51b88990702292c27a8a5b08a2261c5294451946e11441218a630c9e235c519885514760eac0058a4f0bf600e401a80370f4a0a44306838b0e92352a42ac381149613d452d8855148e211452b800b149e278c3dd8cbf14bd278e27a938d14b5211628e90670f6a21143c1932b2bbd261e36c825c90ab28dc0058a4f0bf6090c42a8a6291af235c51b496b8f86237e28e866920b5235e1c08a4b09ea296c9c8800b149e17ec1218a631133291c42ac6530c1a1da627284508ddf23dc37747018f46405a377ce8518a11a8647188e1211a0682322c6d721a918761e38cb88a771b6ca2b44f58486298c01c803b1c8612be51b84519136295a179cbb705ae0bca1c0c24314c600dc01d9208853b) (q (ReplayFast.packedGroup 6 0xb2a07ac8f500160f3c20b8c2108ba03d476f84b503ce0d5400d801908430354939434d913e2de40058f71069a1082257c319135d108602b889f16f2002c24b84830842281c5a0860f23c222c445e81831e2e4af2210c4830c1e03241c088c1117a3c5c2544381a392105c22e837707f6226c4cb434d80ae0f8c9608361113e2de424b907b1e3e341c20787f90702281c1a64381995a015c3fc834d80c626841a642b181ee0f3c0f9866f11ee12bc07a82b1239235c2158c00b1c4a3ebc18f84b71f2a515436f872a81eb105c7ba40c38c7a2d2204fc09f056201ac01d80f7079e044c06180f5080a105c9a188c081eb14c444f8b790702226c45780f511260d8430780bf01922f241bb899707f610bc22c88d511a6003c35388131f9e4bc21c0c89f16f2281444d88af01ea224c1b0860f017e03241bb9273132e322ca6695b881eb00d402b91bb230e03d45a18a0f20263ccc46088bd2b224f1a07ac057006a461c8dd8fe1126624dc5c9899b129a03d45038acd1c1e0d342ff900301e646fa1a6c60d22fe13142c484e881eb015c01a918723763f84499899b1af228742fc8cad1a9e1acc263919b01ea13a2061c0f7113e030c5ca409f856201ac089889f013e2de41a6928316b10d3642581130906227c5bc8f61244a2354227805702e20b2e5a78a0f0c8105c601a863f1caa05c20d3d1891621027e158806b034e10841e7889f092e2de404f82f70935069e158806b01ee044c2418531034e027c20b835b08b20c641fd409f9ec20f3c04f41a780ae00d444f8b79092e3d841658a2315b62d8c5ac8b4d163a341476881a71f910b2e01a8057113e2de47b28aa511aa234431f8c3116322c44587844f103624748da89b10471027e44f922512022e5455288d5085e12d42028417013d0ac615888ff0ed21604165866f03e601ac01d83cf090614c41a683e3070112a602b863d195a14da1c0d225070222f402b80351182062c5038b4116924af4956817d04fe44120c5c63d03150e0602b8a23169a22f4460863d0a6d0ac63b48075059619bc0f9806b007603dc1e785310562389420b834c85630f3c16587690bd20e0415884330b1e167433781f327521cbc03a88670952155c4148f35003a473a433c3cf0ed217a421981f30cde1cbc2c7859d0fce37d443381c709750e061e783810ed217a40f9866f0e5e10cc2c7859d082e12dc22d9205001d1da633792f5059607cc37b806b01ee0f3c29887690bde472c15886a31136036450a4769879e226c3d987691692232e8e28b448f6748944654769806a015c9128e530c7a32b48098769159e2d545a882a71e66564495687f3126626cc49385db1f4d1da631e922901c2313c0a1434da44a0d343d9876901c2050c064863d195a404c46b91ef1621235e01a80571ca60d8455291870d7a24cc7df8b548f67015c9128a2316b22dd458e91e11e2e50b46838da906c2103c262954a8ed33e4c588863d24510b2e33781f311ae2264ac586f700d600ec07b853105963cac3d988f91ca625548dd42cb83e6235c33787690a6203dc01d806b0dee2264ac592f5121a003c2f18729286e0f3c44d8a1501920b2c3468a270a3620f4a114a27a34200ba165c2cb14d2035250ac3770286265c9dd8400921b4bd40ce8bc90f6700d402b8f2b0f662c7458789fb158e2c6495690130c7a3ccc3d5891d172626e42ed959112191ece02b80350cfe0f3c1b080311f26461c22387b313511da633781f311ae01ac01d83cf0126285402283cf03e619bc44c92f50a76562c37b80f70a623cac0188057006a0f3c97a853b060a19fc3b48a2706c23e4c4d4844723761ece0708c43238e050c49680850f6603644ab8979112a01dc10682db058628be1f583f302fa4102513c057006a0c145878ac71632394c8098f330f5624744dc85db13c6234c4098a27096649fc8464a27865e0c6473349e3885e233c7e084b28ed32a943b488d4930f105c97b48d7879e1b4436a800f070219bc0f98a15008a1a9c035803b01ee00c44578aa511aa1da420b80be8ed310bc29d84b3161e2b1c58c832f1aba1eac1c282928a7711641fd831909650e0633781f30bde4a148e5418b80ae32b4799853680d7015c01a803b01ee0f3c2418ac50a76235c1c0806b00162c243b486a70d9e234446a863f15f6566c081818b19f2173c64b476980ae01ac0058b090702235c1e7853b0076230445e80f7158a27dc241958b160a1da43fc8afb0206062c29bd1972579062e02b803511ae230420788bd05da10144fb8afb2b36040c8d090131e66173c0648f89175a0ddc4698b9304363f92035cafd00d6015c1c088d7118217ec4fb84830d4e14dc34086831612062c295406b870219bc46b83cf118210140f980f7130e3e544f193b900d5278e2f7871d1c49261e1c0866f03e6235c8e5806a921b414c5d648d7915e243229dc0f7158a1e946e8438181ee2b142418381160a261c29d8afc8703015c57f864f13ee044c425864115fa002c5848e0f115e23047f0889b16021ff45138afb138e3ea2066c5fb1fb100ee24180cd07560e0457f803b0cd22bec4e388d715fa002c584870b915e3ea201dc0cd07560e0407b83cf00761c2c46b8afd0a760eac57f800b1612278c7074a2780ae00d417688af109627dc2988b011f8e2c0ca268d35240236da4f1c7f10016) (ReplayFast.packedGroup 6 0x5d60078f4925ba1fbc2c8947682670f3c0098377025601d404f866901ee227c168862d0c6203fc096813305be226c73481750ab2166c2c6821505624cfc3f342159c4a1f5c48088d91e8e06820bac5e10bd6003ca4087d6826713ac9cd8558802704ac03a809f01ee0f3c009823f09e2245c2104013843608cc10a8213045e0dd40958073034e027c334803b01ee0f3c156801902ea10040d0846510da0bc4315801326161e1a009c89f0cd24afc3eb8133002612cc022832f24620a5456b8c3f15a50bc623286690286210c8a484b106590ab60f380ff028508be10a8233025601cc0d3809f0cd2185c035803b01ee044c3168c2f1cfe2e7427e8019045d09de22c83fe845f10040078969047500de47a87b9006d05d637885bf0b8e1fba095c1a7013e19a413b8175025608bc15681e70de213147ae42ad8256027c3348631045e04ac04f81a704ee05d433480f7079e03fc3788f5d0b7204b42ab837707460f3c1bb81a700e20bdc1788c1909661004a0f422f82560d3404f412b813e069c13b81750cd201ac01d80f7079e227c27e851d0a2a1464156834703da01dc317812b1d4e08bc1bb4347913e185c1e78113113608ec31780ff001e116425b84b3069e2402156c3cf0de218ac0f381c7028612dc25980d919e624020bac669079e0ab437581a10dda11941ec81ed00ee0d1c25a88f50bea04cc28a862b258a05d426381370ac2226c27c44c786ee08bc06341338cd218c4099801287b3068423286eb0cd203dc1e784b7096623d41a385f500ee03640a183770c56155c1d1c89b06670ccc11f42ad8cd203dc1e7862d185e25043178519001e226c474846509f217d42b0813309660d1c8d388ea84ef027c33480f7113e0ab40f681e700ee09dc1d1862d07b2146401b43a383da01dc07b83cf113e1bac0d0834708ca12d447a88d90bea0e8c1e7866905a218c417f822f02663a9c5c8855884ef079c0d3809f0cd203dc1e7889f244a09dc5ca890107b21a9c37888d50a3210bc16882f709690f661a683a38a3a382213bc1e7034e027c30b806b007603dc1e781130f761f1c1aa8277096a0e8c378800f069a116427e823a874719a428c834d05a20bfca8c427786aa00ec04f81a703ce19a403580f7079e044c43584a310c609dc1a686f10b7e0b4417887ea85a30e8c1bb427790c61f1c3dd861709fa146411d800f22f60b1c13b832c855b027c33483cf113e0ab428a85190a9a0b7c0a3814901fe03640078077068e08bc25984bd28aa11944358900855b069c04f866901ee18b41e78113113e1a9c15681a108ca12dc25982b111b20d1c97f87871c110ab644f9225055a0ac421788d516b22d8c3279282856312dc43c84b2855b227c5ca89010e01069e04f8669113e0b4497a82cb034e5934158862c834f0f3c0d382d125ea027c33482cb098e0ab416f83d9001e03dc31682b1069e12cc19595d30a6f01dc06c927287b319a4370862c855b027c33481a705a24bd416584c7079e007444d84f90aae0ab41ec44c781fe1b9431942ad8bca16ec15643d98bea003c994834f10e212f2165c00b013e185c035803b01ee044c27e851d113608ec5e482ca84773cac11d42d1834e227c005809f0cd2185c035803b01ee0f3c089807505a224041588e25082e3cac31684fd0a3a0f6216fc0d51d4e050a168c075013e19a41e7889f2c9a17ac1688417179214ec16591150aae1664a8542d1813e2e940058f2b0bd6227cb26800b013e19a430b806b007603dc1e7811305a2050c16f855709fa0f6644d823a85bf027c07f84eb0b361d4a168c5eb113e593400586690c2e044c44d823b09fa157c09686308477015c01a92bf1a4e08ec1b08b9f154a111c05b91bb0b6600147bc423b962e2c545168ac6816f015c01a8361173e2a942238f93230e46ec2d98f79010a02dc4bc82de834f227c005809f0cd201ac07b81a705a20f6427e851d047604ac44d92bf1a4e18bc66c80be8477079c04f8519001e0d3c28a851d09fa227cb2682d103da002c334806b01ee0f3c26392f500ee0ddc943822f047602fc75392bf028a151c4408813173e349a263c09f0a3a13f444f82d103da19a403580f70bd6131c353862f026643742c685991da5131e005889b017e4afc5528d2687b35934168866907b217ac2af84c5826618c21ecc1ed0cd20f3c97a86a500ee0f641bb822f0c6204cc75f8ea71ea215721ecc669074704ac31842d183ce0b2c4c3911506990b2e20b85150a32003c22c845307f60b440b741a783ce027c00583cf113e2404158834d0a320b2c0d3800e869b19a431642cb813e079c005806b0396147428c800f060a226c02b8035113e2e54795943d0aa256ac32786b906c2111c70790a1190a34246b08da68563027c88a86a70016227c480806b079e0ac40d3889f00162e54795943d07462a941ec42b1913e24045ca809f079e14740d38f2b2879069e20b944e813f00ec035809f001603dc1e781130a62227c1588b79069a03d496082cb085e1194233800f098a2c445898b0f0d52069a262c03500ae1684425889f16f2125c2988361188e0e2412292b3251646b476880ed098a24cc4d984c700be06046dd44c780ae00d4499893f02291316126825715a90b2e02b811300164b0420288f51096227c5bc84b7096a072c0f3834f001e20dc47386a70dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x204c8d24b93856216e25c0cdcd1e76358a551c51f29dd2a6e04b809301f12a5e065806e95270e8c4b78258951f07a472f8140908f025c42392da950f0ea45d84a858d4e1a547b049a180c62682541c1c7226529fe083925a94f7265c3f74a6994d2159a41bc097106e38b253bc3d3271129ce41e87ee94df397c0634a6b9efa2d22534c9830749299e94980e487270e4c0634a6389fa0fe2078c47301e1297e6598a7521b2003a52dccb115e5295e5ad8ab91e4a3592529c1d1113d293e7cd8ad2949720549268856948f2aec3258b4694872ae43258b44948349542294a3f96ee2dac9db8b70947705bc34b4a37834e225251acb6116964f44354800b16ad28ce7b48af0945b075c0e893df0559289e7758a1da47a0ab22c8c8910756007c2c88ec90745285679b862293c70b3403b49db87ce0e8a4d7cb5319ee2cca4cdcae50c022b9a4ccd2af168d261e12880eb07520bd41c5844f089a0d8c1b285570c4514ae3418681154a14aa4b4c3d9055924de2728be30e960bac485493586b60ab2499cad50a662b4a17ac0eb07520e3202bc05705e924be02b92e481cb015c84d4035806a015c072492d80ae3dda495c03500ae47a2074c03500ae03a2493c03500ae471a171c03500ae0b8a2b4c03500ae15a248ec03500ae41b23fbc057006a1fda48dc03500ae325a48bc057006a24d2320c0570c81101e01a8406839f00d40e7403380ae00ca489c03500ae324a120c03500ae0902488c03500ae276a00fc03500ae007a250c057006a12822b8c03500ae15c2487c057006a332a486c03500ae454a295c0570a55242e02b932c91f300d402b964491d300d402b90008ba7015c01a85d291cf015c9e647c180ae1f0246cc0351a5d235e02b8910913f00d402b8ca8913300d4694487980ae00d488e486d806a015c681486b80ae46c21a1c0350685219e01a916c90c700d402b903890bb015c01a90f0909300d402b88488faf015c01a8dee8f67015c01a955c8eef015c01a92ca8ed3015c01a92e68ecb015c01a93b28ebf00d402b8f868ea700d48b44709806a015c7e5470180ae00d47c746f180ae4af2376c057257116b601a80570b5918ae02b80351d1d17d601a8fb48bd300d46cc45e1806a4732037c03500ae01ba1dfc057006a0efa2dcc03518b1164601a90a68ae7015c7df455780ae359a2a6c0351f7514ee01a900489eb015c01a8f8889e300d402b8da689c700d469044c7806a4272262c035209d12c601a80571ef1108601a890e87cf00d448943d9806a242a1d2c03500ae2e4a1d1c03500ae24da1adc057006a24ca1a3c03500ae2472196c03500ae24b2042c03500ae0212178c05712350b4602b892e80c7015c03142cb80ae24aa158c05717590ab602b89268553015c69f42a580ae2e5a13fcad515a614cc56b424b964a1d7c590423f80ae00d445790250d7a461431f826b123a26c484a87330d7a22bc3b285092b1a159c340423bac1e3eb456942338ca62cda086c39b021a0e5a117c82b1e5d085602b80350c8e141c7d241a7a94e2c6a099d0a916e1042e58d90f5161d027e04f851d00161bac0d086ed108e1ddc430949f2bf637543f485730fe22044038801b184241ea04fc013013e147474a91ff271a119c3e19381021649b204fc09f026605d63e1906e82670974009889f10f6004c04f810b0a3a458412e87bb0f6a2a244a093330f0e09cc04b949f0265027e7e3801304ba027c833851d0c6a2a24049809518be1e1c3e18273003a085c099cdd50fd25334349409f8a3a1f4c009863515122e84409825d113e226c5ca803b9c1e0aa43f9913e8027027c334801300761474870812b813e004c334803b1d6648946b8809f002619a401d8eb3244a14748b883cf00d604ac35386d70eee003c3d9803b013e0f3c07b801303e6147446888130f0e3d1c9c08f5e825714741a6403b813e004c0f9866900761b3c44c92f50596217201dc3cf013e004c03581f30cd203dc44f803b082e05d447b922502563e5444d87d70f66453ca8a835b096610bc22d88d3001e204ca3790e48257004c04f83cf00d600ec20b817511ee48940f9866901ee04cc2f484e30e521a9c36b800f08b204ac2598b59074a12bc73e41338026027c1e7806b0076105c0ba88f7244a0f8c0f980f711361ecc0958ff70b9604cc0d382151812503210ac03514362b5c5aa8b6d16ce513413f41a7a57e278c467813793322d9a099c417079e2354a56842f0a6e58f41fd412b8d4e1b6c36b88d5001e0b5467f406b83e619a412591ca8077027c00986690c2e01ac01d80f7022604ac97a8133026e226c0ba88f70f6656ac11d8eaf1f2505d60f9866901ee0f3c15284f4826f19a4384871109e904ce01d806b013e004c8e481f317ce04ac97a861701ee0f3c08988c102661a9c7fb8f950a6e226c0ff80bf016e1eca095c0132392027c0f9866900d603dc2f48be702561ca435388c1026750f456d8b59163a2dc41d2868306c20f9ca1c412b807601ac04f801303e617a45f3889f0cd2185c07b81130b32226c3eb94af0475004e0098417034e10149604013834e027c334861700d600ec07b83cf022604ac0098377026613f428e85150a32035444d8215026e04b43178175045e3b6c376823a845f003c37888f51d0105d603a889f1c4a24043768174842b05d40f380ff028d) (ReplayFast.packedGroup 6 0x2d5c3d2878d159e2f745a94e6994160bac15687491ccf15343064e5f894e12b41bb4e5d96aa2ef42fc8e5d0c192ef65de8f1e9cbb282c45f82eb0e92039271ac4352449389639d83e69acb2d4c44d878d16a127c61218b5707420ec41d38acf23662bf23a9cae713e21d4c60549f1919227c444588bd0ffa38924f8c8c91ee638923a9c7fd1c1e2d62243c25d1665081e1218b570ca6195c5998013156902be0578f730ffa4562057c24316ae104c1d3848316aa0ba450582ad127602bc44985f90bfe125c2a68201070e0e2c8c0842f08762d6494e80f3169e366c353849c815f282c20982e9056226d41218b5708162c441d38b55051a02bc4858363040e08046808895070e2ef42438dbb169d0a363a4860c815f087c1748a0b08260ac44da824316ae102c58883a716aa183430788bd09ca137c4868571177a02bc5a78389090e36ea08ac11305d2086c1218b5714161fcc3ce868522b22ccc7b9828d15fa004c4f88b2308260ab415889cd1242012c08a8e611c2235ac70785a72022359208acf7305d20bc44a2890b000a0452146c7f322b2101410d83bd093500ae1218b570c6e193c31e8657169e2d0455a802b051a2bf2015cda904862d5c3ce8657156a194c599837900262c8c50584130c7a2d043278b4f0c6e0ba43f98889244a563436c82b1136a1d4c730802b1c211d4e1748a0b121607fcae8851524f91d0e5738b2305d2090c5ab868516661fcc8ac83791416004c55a8657180e3dcc156886b11660d8444a8743241a1d4a342c7f304861a145ab49f186f2090c5ab83a1075a0e9c5738ab51646004c59989f110ca300a1f7c24316ae1fcc3ce8b4125522c4431e8e35092e3dcc1f78e611b52183c6a784291026489426f806f1eaa1a9c81a43ef84862d5c3f9879d168218f456788c7080a2b9c1dd8d4107de10a2724d01306b538d68cb8e0a9c67002c46488c315ce389644d8e089c272dc40058b529c132d440058b6a9c0f03bc1c48e01836235726f7c8af18723ccc49a46bf8f6a20ec0ba93830efa11c413186be9ba729d48744dd18f6a1474084810709da57fc26a4db18fda1fa48d785c11b61371e11687b7227136de45d8fe1123505c645d81709b4f02149c34a938e6631bc8ba8a92898b22bc72a86fd117a230426285870de1365e4478d9720f52a9e5538dd282af2b3c0058ada8007095c21c83868003254c4c182b10002000c50581571f09366621d811f091d36465f38b50977b4894479882b177915162f385ed11fe280c97a8c17037207c453685448a933b646fa887d2206152269fc6611a7d363e4578849055a0ac446987f712b628026b3c2511a3d35961288826810f1fec04388be9ab70ed47eb4d4b83e60ef420b8457096e23fc73c4d3f8a3a1eec6a28a59020e18c269bcab516220eb4358844706c246dc4934d3590860682697c6a907a934ae04289809a53322c5e54d2187ae3bda68bc3b90bda179c7948d929a2b0d5caea4d059352092405b4d0384d631041ad400dabae003267fc33b1e0933f6057838899f31fa478c888299d707a407e814699b3003c2f386d72a0d335e61a83fd08020b3c6954ccb8052009430947b99c6a1ee40d08f228c9b19346a949a1934213a265cd3511ba932c69bc81a097af4ddc31a41a997ae2caa0bdc6ad11aa18fc04486830352246a058c0b102f6055a656c6ff03b21902654c40509b9327e17680e483fb103c27a418f831e07f264bc16907f9324e13092d09923032c1ec4c7198aa31c2644c347137131c61ad93c298bf4ddc41e8f2898b3176c03189b898a3170c1cd81c714d9146e005883b0efe1df428d85171baa313e190928e8427084c13a4c2989fa31c2535ca6b16bd30465d488e6979b38044268d0093b32cac1d38b0493872cd4b168b5c937f147c739496da0424612411c7d10bd615820c3c141030e031a13dc27b10462f324b0c2d113010cc65a28b49005e32fc4ec42c5929a0e8a15ec51b0bca157a0dac1b5037a051a145c2bb05ee0af2030c061010348945ac80811ca20a2a146c3bd04510a2e1218b57076211049538a0b247a2d0457388d5035e4804247840b06620bc44a282ad12da1a9c24988d300fe383c4b08afd051a223c449854d21aa2ad4aaf828b05060b12146ca0b05e2251403189cb0562269416888131096183c146917f10010a365a0824316ae2244059893101a2002410582052abe514c1468b330a1a1dcc80a8b5292c30ec424992c9071a0e242a6828306ca183c09380d08663383c3fe8c0a80c3090c5ab83b1244a48f437b8b591682282c03086c910ba270c4df83311fda10fc4b089a716a64a9c469849300c6204c0ee90151c1e2ccc2c387af1b1d0186912923d16b2282c31f835b15ce30440308911181530469128b591416289c605c89b16a12f9e44d8ae6970b1f445c248318f7620c40c4932e87cb2c8c0f983cf04862d5c5ac922507ca004c599805509ca194c5ec86650292032430a4bd984862d5c5e4cb330ca613949cf43e584862d5c591837907ca2ccc02a84e50ca6438c9cf43e584862d5c59181f300d6334c5a084970d4e404c31e85cf22fe235431f88c107ca246a1c0c24316ae2d3c3278da9111648945e78380977b460c9124bb7a7da179c2f68f39001d2ece40d83a4975b23641564ba5879238a25cec44d21152a8e2698aa2972f)) (q (ReplayFast.packedGroup 6 0x243c5aa88ff04862d5c4428eb71cda4bd45998a550f5e014c2a28ace81cf243c5aa8bbd089e23540d78ee51026067402b8f93071a2c4412280e7001e116416a909881cf243c5aa8bbd089e23543538e531682179ca838ab5012e06bc02b8f931622105c1c68ee5102623fc0738b5304a22b3c1ab953f176e25260f88ed881cf394c0738cef1681243e2968875a44a215645e87f318151e2e6ec8d4726ee297218dc6170dee22bc1dc878b16a621d424d831b16222d54604844910a921d63308deb1e510c6e68b83b9072e306c24d8d93021201d454c80731bea20149d193ed0ade0c6c007485587c622bc1218b57181220543c9842f089621d41cb885d048a16aa3c5c3b90cc2147412e863102c6317ca7345cd9622090c5ab8d3706c2461a2c2ca0b098a2d3a24dcc1b1ad230645d0443b854e090c5ab849b0876118c5ac443b885e011c44580570876557c46a449b8f5e222c1dc8397183609140708de12622086c42a443b808e090c5ab87af0bfe17f4449888b0906015c505842f08ae310c7728b11091240446b083a306860f9c67a82011ab50e061218b57159e10ec59987af0702222c4478497014e040448a82451e1e31dc2178b5911aa1a9c31a931f09fa1dcc5a9443b88760e061d783808877125c214ccbb1d390e061218b57054e0ee4567860f01920ddc44d8f0f04362d444cb87a508521fc43f987e91bea2d52153c24316ae193c1c08b4e822b19748d588c080af0a9c57383a104862d5c08a8afd074e0eb41d58b23156a2b3c009820703e62ccc21d8b550a7e0d5ca9f889b25ea2d442f685cd0f46015c5ac443b84862d5c08a8afd075a2ad457383a71646004c5998be70d0a2d4208ac2a715ce10ec1c0811518151226873835b0ae50e061218b570c7a194c32b8b4116663a0455a411588760e048e482a715ce090c5ab8115076a2b3c6d48b5511fe0d5c68b8e8516b2015c3c4878d110a2a7c5a94057959e0d5c15388ff070247245888ae714160f946e0888511062ccc3de87f1041e015c5a943e5902629c208ac43b0702472458882a715ce090c5ab8a0b156a122456786ef0f4a2d641f28b550fe6439c2b99159117e04547ef8b3325f22d0480985cf06b50f9624188ff07c9122655a843b054e2b9c1d0824316ae46cc07b8bc888770a9c57383a104862d5c59183b107662b3c55a89f11682226c24d8b5087032b9c6058ae7054e0e041d0824316ae10ec55a83b3075a2c8c57e841708ae38d46d48b5511fe331a21dcae7054e0e041218b5708762bf41d3848916462ccc0f984172a7e1a145aa443b95ce0a9c1c083a104862d5c8d98b4108762c8c24dc3ef16aa2e1459984e528590dbe158836e8877090c5ab8ae7054e0e0407b81f3082e0084599953f16a61394a498b548703090c5ab8acf076a0ec41d58ab51646352c57e42a795ce0e841218b57169e0a9c56783b507620eac55a8b2315fa2f9c5a8838116aa10ec07a917916b23d843858b4088772f9c5a88ae7054e090c5ab8acf076a0ec41d58afd07422d3c32787a516460ebc21d84e51666126c3a084df0ffa1ffc1c08b55156a282c58891c91a120ab444c81ff23f6125c7e38d48875f101420b92c0854f2b9c6058ae704862d5c39e83af0f460a9c59984891ce62bf2244c24316ae0e9c1d68b2301ee2ad21d7c24316ae2d3c3278ae70742282c1d783a7076636d48a18afd156a2c4424d87f30ffa2d5424488c1244a11b4917891507321a9c87d8b4089130e842028413091210ec03184e5137236ea24dc64f118e10a48ac84050436126a1d7cb4f04862d5c3278b230b0a231c21483af05d239f22c2cae707421fcc5aa83570b0a3c7c912841708ba23d425a45858fe62d543fe87ff169e090c5ab864f15ce0e8450588c1080a10ec3a084e5166603dc55a83ad15fa2f740db8b5316b2487451588bb18e2245c242c1810e0910ee306861501924d8c305433b9d0654a2112c7331456245a110c16321a9047e1ab8e9681072d6447987b88057090c5ab83a714161e743f98083005609541b192a317c23a441108387087615a47058413090a0ac42c2885a8057090c5ab879d0fe6020c5f0878b1a260e9c8fb811f1c22216c19d8e0b090a2b9c112802b0712258c55a80e706b5047e8fb824316ae1e743f9808317c21e2c9518d13074e282c2c28e0b2286104c48582b1176210ec1d240839b522224425824316ae1e743f98db516222d4c0418857023e47dc19a8671121e0e9c241874d1b52489441d8948823f090c5ab83a70906320c1b18827230210bc5ac883b12e5020e1218b570f3a0e9c3f9811f0b4e216c0418827090a382a041c24316ae1e743f9811f0b4e216c19d8db510362d640418813121e2d4c58883a70906212c8fb8da911121d344a4c22512c6252412d8387085e25ce4758d1d1ac60b54488c6df1211243e1218b570f3a1fcc7308e110b4e047e1218b570f3a282c1d387f31d12104c208811f115e452c48788911d161d32487c8af074e46ec488482799060d8c1c3411f8f3a0e9c3f98da9111a463c413890f13aa047c21d897309260e1c19e8c8304b53a2e1218b5705d21fcc3ce8a0b112208141b2890d0e953a263f988bf1d6a22348c78d99121d00ae01581149d034be40094e7d969e39f450588bd22b2139c459860f1cff060c4354e7d8486193c5ab4e738486) (ReplayFast.packedGroup 6 0x34041008e688b270f2457e818921a91446573824316aa0f2457e818916ae18dc31e86570ca62d0455a8b33014e040469f82450c6648ac5a943c981ce2c8c5aa83c9087a090c5ab83a70dee282c5de923d1dca326c62188c10822144430b8e531e660f146c78315232114460738b2304862d5c1d38b5515ce14441e4843d177a48f446084111886326c46486f7141601843a982ad056226ec4be86c900fe33521e4cb5901ce2c8c6da83c88107039c0418b228a23090c5ab80e7164618f45a085110107020c6da8b108a232ef41218b570ca62ccc31e8b4101ce2c8c32b8ab5074e1bdc21e8ee51936204c80a8b531fda249c90081af0926359c68f832f159e09141e98d568a07141c1b6c35b243e1eca1a0c83b1ea90a062f788f3106106260738b230d4e1444328828106da2d645de818916a60d045a88b411dd6394431f83c584862d5c5a08a0b092e18f491e8dee8683090c5ab8b4114c643d20c4c3c505022ef40738b2306da2d643288d111682062428886a70a0642447288c81162218fc1a0827d2b66164c5a887c71006169a2c9c6a705022ef40738b2306da2d643288c811682394431f835b1416403c51345038b9a2c8a1a0c08513022b9c1e28281159e015c0738b2304862d5c1b68b591096282c1dd8b85156a226c5a88eeb068244a448b43c595ce0db45ac86a701ce2c8c1408bbd0ca22d045998c9b15fa234431f8e51109606241e28763264e2b3c2818ab5077a47742d084308a07090c5ab836d16b21a9c0738b2305022ef43288b410ec6234431f8e5110964174218c34721a10f16599824316ae191c8578a0b16a626bc72c87970a0e3204447860501c21dcc12282a9073a0eec567436d8486039c1408bbd16ae2c8c1b68afd074e1b7c0c48511078a0f263c08b10878b10c4281436d850208be479822e85030db45ac86df16aa0624288828107890db645788c901ce2c8c353909111aa2c442c985110ca20db437a85bf24fe1f9a1b6cedb07920db457346518312144435380e71646058c36c8b5921220f122e6cc9b15f9169e43f87111101140e1b0840b1c763d6c1f582452b6d0f167358b1083131444353842f038e173404b8327064606241e28b590dea005465c8b52878b06245aa85cd08de2c44140c0e71c662c8a0c4c5cd085e090c5ab83c511ba11cc2378afd16220d841408b330bde47d40c48acf28722d4a140c24316ae14442e683c511ba1b645a0947516a211bc588847315fa0d840738b23074e0c74182842f0d4e282c29887a30c8e38ec696893d215e03bc07682810a062b3c3de8b53135e42fc28388e704aa23642d390648a07039c591824316ae0e9c588893d01da03bc6968e3b0dee282c12483d912b24724205923d03ba123a140d0af10fe22143f885cb104e0f641f3891f0746140c30f8539111e0124140874c878b1a9c1e28b588b9b10bc35386df16b2489446a4511aa92420c5ac443b878647721f2c36b1e350d0e19581c70b8e003a18dc35713d10b9e7c991b701c60a92073c0e715cd0a9e2f787c710f90a363f3807985aa0b3c03c800f0ade15e4288422388b234920efcb4115fa090c5ab8ab50ca23b04786417f885e11746238b1081cf243c5aa88ff01ce4a545ac40e7921e2d545de80e715fa345c0bf835707ca4fb411189492a7d05fe605817f16a6039c57e82a707022ad4567890f16aa2ef4668944d051a0c6c0ef8b32851b090c5ab8a0b1682125c93095911bdd05fe0738afd054e0e0455a8acf04862d5c02b817f121e2d545de848314161d8c44d8b5103be2ccc18d8b41092e498480995911e6600d4acb8def0eee196c48d40359416397410f828d006a1cd45e341df854e0e0455a8acf09ca10ec306417f84862d5c0bf8acf0f4a302a0bfc90f16aa090c5ab835712c62a7c6b240e7921e2d5447f8bbd03be204c4698b9f085e2c4420b818b02fe243c5aa8bbd01ce22f20c5c357079a12d20bfc90f16aa090c5ab8acf0f3220a45a940e783be204c5cf8b11082e243c5aa8bbd11a610bc47f83e5159e37d407381eb156a0f3c25b40e784862d5c02b890f16aa2ef40ef881311a6113446886a7173e039c47f84830dee05fc59985ef1bea07ac39786611182062c5a0417f84862d5c32f8047219e120c42e817f05ce0d0a0efc379121e2d5447f8bbd00ae090c5ab86f712e6077c1118a55156a17344c385cb0bde2ccc029865f0a8a2b3c023853909fa22f43f88bb720e2072c3918713024e03843198650930f243c5aa8bbd24fe4fb2111c40525ea22fc2f687f127d9077e4c38a7104462f64605417f84862d5c3238483008e356c075824d024e4c440bf81df1c922562538c90f16aa0d5c4c38055069e0d5402b88ff177a1bdc2f385ed001e4bd403b81eb21fa2f042e64223921e2d541a781630c2e261c5998357159e0cbc1218b5700ae25cc0738bbd09061bdc5059507156a197c67a80471ab609141268251124e2d4c1c28127262243a40bf8b5103be088c4ad88bd13e31ff41584987921e2d541a7835511fe17bc4c381630cc21cbc0f881eb00ee003c2b785190b91261e1218b5700ae243c5aa8bbd06f2004c55a85ef06ae2b3c47f8a0b1682192c4f8887d0f761f1c5a98b51201a261a4f8c90f16aa2ef493f4973921e2d5447f824316ae1e244b18357159e1ebc3d28b3316a217bc89b49638f12))) (q (q (ReplayFast.packedGroup 6 0x2434306403580462d3c1218b570c9e3dcc03c8b23141601841de8b53006a2d040538915048a10bc07893b7091e123494985a103a2075c1868934806b01845a98023169e090c5ab864f1ee601e45918a0b17e200d41c0842f07320e5c07082451aba2e5c9db4381891a4a4c8cc82ad06b6046c18693b6806b074401a848e83ff044c1218b5700462d3c32780791646282c2088413117a1ff4165894303fe1834450861483ff2b9c089824316ae36a40118b4f00f22c8c45e8381159e0f4c2088a0b08261ff403189b90596250c1568b550c9e135c27284df166636ec02787d103960ebc0ff800501a2305433482df0a2a15721d7c8bd0ffa15348bf85710c1d0e0603c8b230822282c20987fd00c626e4165892304862d5c02b8023169e193c3d28341043e39a21a0cfe71b76012c245829485031dac311421d88ba3a52103ca25145d07964b58b3283bf09a46ec8f291c3901e603c8ae6837b163c3f341898ee21dd439c850c82ff1f9c8b7888082bf2504753409f902e21b2041c44d1bc9017e176898f1366271420a805f030606040ef880080f301e45aa808316a6062457e848311362d443f98c3f0e86231a03cc08305022d4c0c48afd00462d3c04f8b59244a3b1c044817f03ca2c4420b8079102620b46fa82231db62e840de889b0c6a30a45a84079813e2d640c48afd00462d3c9128ec701062d4c04481e5162201e42418b111416226c5a8900f1c1e23043f886f10fce05dc2b7857907c901e620b82231d1a46a45d082d500f22a340af8f4283cb020c5a9824316ae282c68483c483bf18542728dba82ff2d640c482070906008c1f7409f81062d4c02b818915fa282c0d9882b11ea00dc58891c911c62d041b0842f043a2f942d088e68107027c5aa88290106584447a8a2925f62a32041c189040e120c0118b5907de062457e8b590ec648940418b11013e2d546e28fc71052279c3f487e705ae075413981e50f0d027e43a802304862d5c02b818915fa2d3c04f8341048a05fc74a86a703be36240098b3286830624103824316ae008c5a7809f182a032424b8b4110760ebc8ff877f09fa43d49048dcb0d4e038400983cf1d2a373433a93070946300204fc02304862d5c02b818915fa2d3c04f8b331b121a9c74a846702fe119412282539bb2003a0c4c18900c24894129885516a9094e0c4806116b20de4241802304862f741c0877b0b0a1a9c7b08fc704a619f41a0862c8313090c5ab8483004606245bd83c916b20fbe7b08584879306245a08b5306f2120c545846318ee126c0708b11239234246838023169e090c5ab8a0b1c8a3c5c90495271b5213044d0418986f2090c5ab848300462d3c505818916b22a2c2318c77006e245424d8109156a2c44780865d1a12341c70281cf8d4e068418281ce83132d4c1e4842f08ae062458843c996a6008c5a788af0112090c5ab8a0b09362c4468491a3078b039c6054015902a00546dc88d1085e03844448d0f073900de47a8037034220e4907403791ea485c01b434187721494291826f04e24c9401f956e8503090c6b28b5684a72bf44f28b59290a10bc1dc92cf16223ca49a9825316a606260c48c0a84a7149499a418984862d5c0118b4f1416421435c86b71a12039e32d891681070d84223805700462d3c5058aa50d721adc8c389130eed018603080e715cd01865738b2300c22c44236824316ae008c0418cb116821a9c5a78d5d1b360384b138ab480c32b9c03080e78486020c6588b410d4e2d5c23190fb1835020e1a08b1100c2118c74a40619b6a2c8a011cae700c22bf401180e7164600ac6054061850201840c4825304862d5c01180e716462b3c6da8b11010601840c48a0b16a60f145ac8f5510263c0491a83c9048a10147108770879311b489287e11d1a476a1e2c8af19fe205478b923d11a623448a58b9322550a061408b5304862d5c0738b230046062444d8b510056230c2998afd16222d641dd8f552b6202a2140c0610312094e12e8b3318161a14011408380c2008c0c4824316ae1e4c3d4848716a5020635f8e9480c3008c0738b2317ce2d441f7802b15f900d60d68e00804736445aa8bbd00ae039c12183c915fa2d5c59186f71416144491e80230c2e17e47b9808116b23bac51390131ca2212403083c511aa234c5a983150fee363c7398bdd159e356c01a408196aa0f2457e818911e6094a030ce51122d00d61218b57159e1e94599851101ce2d5402b80230bf23dcc30b8bbd164648f437b8a0b0ec60a045ac80811dd6404c1e2863f2b2e00d46c7402384862d5c5aa83c915fa144437b8a0b16821d4c2c98ab500462d4c69f8b3309ca1e8c030888f0c22032c5ee853b14222b3a030c24316ae0f2457e8b551682008c5a98d3f166614440738b230ea62ef491e92991a0239a45ee821f159d008e5a0851101ce2c8c3a983c915fa2d545de824316ae48f457381890f1a1ccc03084fd00462ccc94c8d010b9a1fc47348fef03fe087c4098acf0c6a042408387e70af2005c846931280471ccc1218b570f1a2d042c98ab50a22039c591875316aa2ef402b923d141614c404188c91dd6289c5158fed00450186399824316ae1e345a08593156a14440738b230ea62d545de8057247a282c72191750b9a020c4648eeb144e28ac011c84906b6018446a80232abd17361218b572532) (ReplayFast.packedGroup 6 0x34c4154438395f60e0c5a244d1802e180458784c7985a2c8206ec2430c920e0c50980dd162a2d1435d836118210e0e3998243112a28dc339895506c20e0c6e78b0c898322543c78cf712a912c641591d28947266444a43e583360f9224bc4971056377a24dc60d0052190224bc82b10061f9c2b186a7002e002c85c800088cf2ed44ef82d5001e0684233448b8486002c0008b4b0c0228d4243c0170d01119e2bc85bd083f3a9c31a43f7802e2302034c0692b662202180c00b0002441400bc0171162000217fce8d192d0a3614687e885fb034c06341d388da39ac0ccc24311c6244447540318486358c4888e94802f002c795801702da074c0b782d700621fbc68e89df177215ec11183f708fd00c60058f2b002e074c0b782d703321a3401887ec8333090c0058f2b002e05b46fa8f9d0cfe074c0b788af1b7e0c045ca8199111252dc0078f4904364e9a0ccc8af006900c612188f100163cac00b816d1bea204c0e9816f00ca453c4578e8d05fe00c40cc92d1048a09bc51f41d38486002c795801702da059c33f88890afa119c18088af006a01740e986910686204c6fa8f9d172a48ec3f982fd0e96384c26b883f17310d0eae9927883a7090c00588af006a19fc795801708ce0c0402e857d02ce1a2c0e98ed9172a54c416a95fb0fde2dc440982fd8fe215f444482fd00ee1dbc2cd8e70860322bc70441a38a462a8a00bc0170016068c45780350afa1a5c60986a71e56222c20183fd05aa134488c911509aa35ec5a640178016068c45780350afa304c795888b0686071c3f782d52232005c79e860c8347002c457803103450bce0e381c30d32551406341a38486002c79581a308020b3c61a8dab286e2ebc1fe8453111622bc01a8dbf172a2cbc5b5884b0c9e183427284e70c1e450c06480c70386003c2d0857b285649da0d1c1a300163cac457841f05e60c0220fc00b00610bce92a841f0aea0bcc5e18a3a8347002c79581a30aea1f9420092550603090c4578dbf1139068e34c824300163cac180881311161a9c2e39029147650dc1a1840305aa44544e48b7b03462f3c063446f87662b02180c2cf08020c043f642fd91121d2c26b82fc88cf05b40b3857d11e2568ca5080771a72003a232d115295510e616a84692a3d10b632b860d0c1e033c48644158d6e244a1ffc00b00010fbe0eb8a5287ab2c842138aae82770b544f3813b2bf50f26627938107fd0f162e385bb0e510e4e5a2918b166d0e262ce858f0fd5066678091d680f3066421640579daa01da01ad03b16ed00aea8a87ed0fd235bc2e08e928047381c1d2400180562d4c01a8f1f244a015c445888904862d5c0118b4f00f22c8c5058001102620ac7808b55121211c43c988e50d4e34d476d8b4116f610144638671283207fa000c02b16a600d478f8ae7244a015c446888b04862d5c0118b4f00f22c8c000819d176a11c45a08b7b093a238c3538edb1212366c92a884b156a160491f861f0dfa4e142858afd0bba000c644400180562d4c01a92251e3e015c446824316ae008c5a780791646282c0008b5512120cdc47188e116822dec217846d0d4e51041ea86fd1f062bf40eb8003098d016e15892808003212c0158b5315ce00d49128f1f00ae2234445824316ae008c5a780791646193c3078389001e168402d8b41113651045a8925f22863dcc000927700061a9c1c94389806a3c7c91282d508de3472030d289059500061ad89b3074a01e45918023169e090c5ab864f006a22cc445925f22863dcc6dd81d70001016e02b824316ae2b9c01a92251e3e22343758f55262a2bf4217838901c2226c31a8b510a32497c599402b84862d5c01a922500c22bf403c8b2300462d3c327888b0c1e032441d8f1f15ce226c5a894b124be00ac5998b5510c227743dd8f3f0cf62a3428d84fd0a2e098c02d816914dd0e4e7aa8afc83ff1bf430f85a305c500d601a8ae6827b04047d586350a464d6c7cb839f08f604f41c981691fd500d603c8b2300462d3c0ff8ab503b2090c5ab83b30cba00d450583c5087e35fc1d7c3af0dfd0f1601a81ff156a235446980791646008c5a781d904862d5c1d9865d006a282c460841109260c341d7c7d7071b428470742dd85ba24fc1c680d10306479a1c6c0b319f90b7649d835b21560c541c642958c9e183c7f985ff096107fe44d8b5103fe2302124c4370bc2122c4a982b105ba412a002cc4306c202dc00284b0806b2b9c01a8c0a8403245407881010dd6445a0f2c7ab052902be4ce83a4806b090c5ab8023169e01e45918035156a07641d9864f16b2282c91e8d7f1b6a36a44608d8d117a2c445aa86a70ffa20ac0318f5513722bf46dd80af09ca1e8c510860b0c1900d601a81ff117d00d61218b57006a1e8c3c687a50e8a2ccc5a98acf12d650b45a040358ffa090c5ab8023169e193c8138b5903fe008c5a780791646015c01a8497075e17f42fc85ff1126044c5738a0b03ca123c94981d1145a0b2c1f6894d162203cc1c48afd08da24520f2c11304862d5c03c8b23141610bc48a8afd1b321ffc165894d07ce03cc1c58255049208045a98acf253207921d7c079247a2c8a01ac05704862d5c0118b4f00f22c8c32781ff15ce2d645058895006a2bf48f88363075e10e43ff838103ae42b4306870509be10842dc43af8c9e123c94981d70703)) (q (ReplayFast.packedGroup 6 0x1e3439988c1285a225420584130822137c27382ad17e225444d68567017909e613c8f7f0d56354c460860d0826104427386410553016c6f842799b3619020fdc24316f2002c000884b16c228d41218a1f195902f63408687035602f208dc7fd1d310316300902d0d0501fe41581510552031403f87cd137d03165da8d43001e23ac5df86a702960c0203fc82b01ba00dc2418151055201fc08d911b00161a7c37588eb176a277c3f487e7051a0fd42b7846700ee07ec06b819a80ff0aa4062807f023609f40348037092e005c42582430906590456e8aed0016000474c88c1001600044648aeb082610444f982790ffa1e3449782cb13a60d341b185e91216393a1a6c78d112a000c2fa832384aa3a4472185b110490a86121877b03f21f1203fc24300fe2bc2062c11b10563d5421c81a080ff090c01b95a50486046c0a8803709060374415800b13be2ed488d807f0d4e23ac7aa8d4305422cf428c85e5128209cc31a869f0b9207ec06080c50ade01dc92a819a8543090c00580dd092e2da45b08e31000101fe121882b002e125c06e803700161ee403f88eb1a862da4000884b118222f48a184130ffa090c50f85a116c217ec3268b3d00b614645e286fc84e714641a6407f9ae201fa08dc82b023609cc7358037002e03741508c2d16250a861218273109620ac24b80dd006e01a408d88eb0d4e0a8445489152b4a005c6cd8c2d15590a861828017064630b445e82a113f62c4c58a8b17158e2bd43ff82511c864edc2d882e28647090c58d837315b10a8661688bd28be27ec5898b15162e2b1c57a88c10ffe1ff4298825108260ac472193b70b62218a139c11b02a2423208dc24300d2125c41581a111d6046c139800f03860a8493687d8854320ac08d8151006e120c00582a122ee01d42c58e2c854320ac14fc1510fcd09ce121806902a200dc2418497105614642de85b70fb21fac44082ef106d046e41581a111d6046c1548d4302a200dc241882b0fce57b42da88368377016c382411b90560684470806902a2037401b8497002e21dc08d89df185a02fa08dc2430fb206844758483001649b431687d30cd207ec007869f0b9215e408380c5018211dc2bc856f002e230420283e480d30544415800b0552277c4f38069176a0684992811b1eaa27448ff406984e6090c0a882a913ce20ac4ef8173006e120c06e800b13ba19ec3dd8f3f224e145c6a1916b22ee325c47587151e0e162c0348e2303760a8414f88230cee035474f427382a220ac15489df051a279c0b98017001a1ef487791ff04e635c4633400d801a1df2154c0371b6a02fa142c51901e20e7a117c24301ae22720a8c7f10277005c45e411b827632cc007407f834223747544037802e49fc121807f165a00dc41580dd20ea122a03fc11b02a2125c593807f002e22f40058001002e0f8c4ff87fd0ffe193c46081b990d606ce0c191ee82a306cc03f411b80fe03740d98b2480ff125c00b80dd1056002c000811b050a00dc07c807f16ba2bfc5a18b5b02a22c4a03fc11b01ba00dc5bd8497002e002c000807f13f62c3c58a86a91d32395496187fd0de101fe07c803710560a1424b800b0002232442581b91126180430486071d4a281c5a38b450f1a3a6468492c30ffa0bb415682b1127627341ec82551d2231bc2d88765104a0e3c623807f075a03ca0dcc0f901ba00dc4158285092e005c00580010372271c3548361094506e64158017001600043418d9725860fa444a40f9806e23d406e882b2a0a28a497d80f88237125c00b80dd00162c945938b0b212647ec327860d2582183c7b9917f09be10342b840dd905623cc471878101ba4a84479822f1056109408d8b290486002c00080dd105623cc78992a1045e109408d8b470c022c5c581836116de125c5b28a17002e102c1d382a90dbe003c0ce81b9064622fc91e87ff0ffa22541c1c7350e6e23e2191c24316de291c66994f68553037441588f3254208bc212811b162e102c00b92ab2119046e0058dcd038e1b7c536832323fe57ec2698dd481bb090c41588f31e2608bc24b800b000212c46a180170552212c4158497045e23cc950842f0962350c06e85ef02361e243c68885162a2c04593832f074e3d6a08dc84b1056125c11788f3254210bc2588d4301ba17bc00b8f130016000408d89fb161e2bd45858b150c021ccc91e889506c60d9483d91430fe21ff4156887d07b21f442848ac71e6e359a08dc82b11e64a84789811b092e08bc95084b11a86002c00086010705130676c93468707005ca6c83611b6a503a0d2c7d1009e19bc93840dd9e26037208dc017098d0376121800b0002005c464838305520374b1081a50de6046a0d2c0170ec622444cc873314262cdc3238beb1821046e00b81a502361e3c58641a5802e255444a411b8c8e141c50a40dd84860374089801716022c1c57b86e71d4a2e0c57a8af915f61ccc247850722ca13046e78e43034a0da435d811b0f810e0e121800b000203740898383160e27dc5c186408707005c005800107060e9c5858b27164205461b081508707090c0058001002e0aa60d38b4b16d205463008c7481bb037408cc24325d62c1c0a88b2c81bb090c2688649002e0e0c06e8b01160e27dc57b86e715ea2aac57c87332c42123c28384c122ca373c0d281191c8647ec35d83691526) (q (ReplayFast.packedGroup 6 0x1b5400046d18da20002367c6cf00011a7634e80008d371a6c000457b8af60002370c6e1000115b62b680008afb15f400045758aea00023e9c0171b511f3600e852322c11ee642580dc870722441c14239916a08e23d0c025125516562ca8974817322c405c478f802e39d2344c0090d11162e1e9858a817b223405e467d94ae0bca09bc13708cd023633e808c8f030f0c73c477ba01e21e203fc07f174d07f620681fc8ea722d468144518f7611423a6c3c31c811d0e32b8c068e47188469342a185420f92389c7af1ab50a762c4829c8e230ef46a440e992ee03a2135c8b504d51bd61de8b848dd71f446c24691a7de3f420dbc691036d04463e181108d9b00a44864027804e242a22fc45f11d909ce375827288773ca421d42bd8f760af235fc3b92add064e03281928d771874876469f8f6a3fe234cc83313b91a562c688ee8d2323d4742468f879a2ffa09ac7b5026908a63328228832b1edc0ca468b8fa25922342c6611bd519f652182f28cf727642334679948e0d0a081c10308ed017602e80348cef44f423b45978b2e119a082c0370209045e08b84968ceb1b345d3465d93da41aa328d55b174d1936a5f8ba68c47517c5d346219e9600d22e1cf2505e5170651c8bf287972e24835439d89da444a145c0e11ed901f653a897e802b1a4400040118d2a0002005cf6b04860e8457083b3155218845bd8ae500f601f42e183cb15c6013c0058af305162bb40088aef1712408464e8db9002a22dc07085c115be543c1ce428b8f86309414595690fb5002e310800b1336090c572807d00f62dec1d088a287971884572807d079518867b5824315c20ecc55482af253d0f2e574865904860e8430b807b0c462bb430b8f6b04860e8432683cb0c4119367b582430742222c4cd800b15e635cc46a46238c2e3964070839d247e10bc445899b187a38da03ecae90c2e01ec7b58243048a09a4576807d15c61e5c283951080fb3dac121826915da091457083b31552185c03d801115de2e243118af3204201f464e46238c2e002c0008f6b15c20ecc554804f15d22dec1d0921501c246847e18d2e8b87090c1d98aa901fa0e849b3839d048611ac52d452f8d320002162c7970a0e417c869881f10420b1223ac46b07310046570803715e6004433786690a262ba2008c03715e62b84121847515be188c52d843700021a9c90c801115ca43545744475806e2bcc5708f6b048611d457481f90a2736745724475806e2bcc1218f6b0fa2592402783a10c1633ac2f78eed08ea2b94824961f0a26170c297842f24321926a9680008c47002c1218f6b0fa2592402783a114b61a9c7d5807b19d617bc77690490ac2144c63693e509f10a2e1348cdd051647f4731461188ea090c57086df1eaa22a2297c24307423d5c82a852f028911d63088ae107662aa412183a11e0211d471f46119026090c7b58ae107662aa43058ae5002e2bcc46988d11bb6461421786a715be0004abf90491bea15ec93a88f1208a495c5e5460ba1aa058c1328101078e0e6a155c7930ee1082610482aa8c133a9c5dd42fd9d4e0bf21cbc39707720f0405a424384865902303c2431465180e1218f2c8bc3090c51f45dd848628d22e6c243146d170612189028b7b090c34745bb84862e520d3c243034d168e121887a8b27090c828410b8486042a2c5c243197916161218a64820b090c08245798486336a293c2430a4d0ace12182b28adf090c3bd456384862e6a24ec2430939157612187a08a37090cad3451184863812286c2432835139e1218efa89a3090ca1744c7848619d21efc24307bd0f8612183e08963090c56c44a384862d8224bc2431659122e121867687b7090c1ed43dd84860f7223bc243160d119e1218b7288cb090c48044438486241221cc243121110961218b3c87eb090c5a543e584862de21cfc2430cf10dce121867c869b090c55f434384862dba180c2430fa90bce1218b6884f3090c3ee41fb84861f6206ec24316f901fe58b8e43162901e654e845f088501a6121848329c6090c034807f006e1dec01a8483002e01e41218b6100021ab466088d5160e10bc48a8af080f3090c5788c8b00f247640b780d51ef501e664580791a5237d450280dc80ff090c0348b61006e00d4241801700fe1a9c356800103f6204c6fa8ee929c507ee121801716c201a40fd807e847f0424655407985e608fc5e5827900f23c2211fc9df1e8a0b5caf68167080201949784079979609e45028079047d0bce6948c8b140a09e434c85752aaa495411f427982ce0d0c0b7423f9856114c60982f3001d07ee1218b61006e00d435680010d4e01a450f80171b6a23045788ba7082234a46458603140a2da480787d7060a119400780ddaafe05b4a6b82f280ff090c01b8035090636d45d38c9b11aa2c1c2178fe101ba01fc2c088c1080a2bc495a89151136000408d91d480ff090c8568a1f055a1044460406984862d8401b8035143e005c5bc8b4b146a42b46da8ba700d20004460841100fe01cc2c08575055a447c5b7902501bb3b1431f835a80ff090c5788c3b2aa901a62fc8037006a212c76285ad048600dc01a8db5174e23542179185102652b42fc823f16d2200c460828d189100de24b80dd006e01a403f81fb11921bcc00580170002212c13c8029285a281a13cc24316f209e45ad8b4316ba) (ReplayFast.packedGroup 6 0x1b8ca3b86d90872476c4f2410b806e010c0d981a1021610d400b81731eaa389a0b9c1a1021638ac4208f0111b648d40848399077609d400e9058821738ac21c851118ee042478040438fe206cc01b883b02e61fa402182710dc611cc83c82d505a652149af86a709fa134c0858017108e074a021c7f102e620ec01b81e5008607fc6d94043907605cc01b804303ff10e42888c7703421efa0f2c83b006e346436f80171eaa226c71341d3918206a620581a88063490401841b3808a0ffc00b883b055e3a5435381b282971bdc022808120d600dc577843902962b8c6d086a71b99052e04086f7006e2bbc3e98aeb087201143da8b80808b011457580370fa62bba022c03703fe2b7c00b81e5008a2ba4835808115c22bbc1e5873d15da27cc1ff814b15ba19c474885fb0ba6478491e8f1715ca101415682cb0db226b44cf81d3055e23ac7808c97097e0f644fe91ef0c26194c27441d3855e3a320a5c1ff15be005c0f2808115c22bbc1e589f303a63c04338846d07fe17ec8f0923d1e2e10141568c671d1a26b40a581690d061a1c25f89d683ff02041ff942723c107960f286a715de2bb440c881710260114574906b01022b84475842f03fe074c3718adf29b6184475d88a483ff204c35388eb085e005c0408ae113e6090c01988bd074a213cac041e590260ffc0e7c017036717ec6d24045a0d602045708aef07962bb44f983ff0dee0114571818515ca06cc409891904c906ce2ec86592256216419a81cf0a0a06cc35783a312461c141f781d9216657620e7c5d9296a44ac32c85390a6a42cc8ef8704836717643818f9f07dd0116040906b0dee002c5708aef07962bb44f983ff0366011412681cf15860cf41428ae516f601ec300829303ca4e5c127876d1aaa0bac0ff428583660f2c835808115c22bbc12681cf00a22b0c02286f700162bb46b5824504a22b7408082850c61073e02283ff039e020483586f700162b8402787cb155219740ec812701c235d437b906b15ca01ec9cb93190e0509360d9804520d6020457086f7001618dc2a5824d009e2aa40ec812701c2122c0408ae120d6321c6cd41b387fe41ac0408ae115de073c37b800b13e606cc31b824d0f960c2c3348aa903b203349088d9b24421c1406786a70b96175c2ad889f0a2a124c24a842f080e10144758adf05fe3c02185d06b0aaa2b92126d06b01022b84298873d15da0ffc1268ae5272e142457286010dee01ec835863709160334823860d215a43240898307a06a251a126c08115c22bbc561833d0dee18dc1ff89f3119219a4183829915520f842e8837925c62934908842f080e101456f8da701523a6c91941b387fe073c37b81b3049a0ffc18385cb0ab2146448c8081002e10e446094db0d420c266a18d3509390c1e561906b01022b8457783cb1c2244ac3f8881304cb10e4350424d87fe41ac0e786f715ca2dec03d939709fa3e8c2ac41b3810241ac57083ff0f9615842e5864f0aaa2b9438281b3203d073e83584d70bf6193c30641b38f9641ac37b9113211e29f42b0851500e651ac3b0822d1d4e033406491e4810300dc040409f95d2193c83540818a5a2ba4835864f15de14b457483ff1d321fe400b88c105da073c30b809f15ba120c4f9922101021abc0d98aa904ca0ac4126892d134a0e943038705109a17644298ae312d62bb412b818884cb06cc55480810d4e2bbc00b852d15d223040e78d0903022b7c382845d0bb223ac5718c2f1e0106ce00b906b07fe230404f8add075a06cc126c52d15d20ffc04086af15de488474c87f9002e2304176826515d6027c56e848313e61bc41588765074a311c1228257049a2bb4561883b270502061ff852d15de2ba483592211d321fe400b88c105da1fc41328aeb039e027c56e848313e6368472a86ff15c61bc415882ad0eca0c1c1ad892d060a0eb40d08c4704ae0934576808115850c1e1ff819d02a63c0483b41cf813e2b742968ae9090641ac4f983ff15ca2dec03d8427242a00dc57780171d32395446082ed1b45027e296809f006e2bba04fc1cf013e2bac132ccbf07fd073e8358ae9090627cc1ff8ae516f601ec30080170d024e5c72a8e991182488426485830de2159c4d68572813f212c1838ae3108a0f2c57683ff002e3a6446087f104ca06cc574884b07fe005c4608e9905da27cc04f810102122aa478081cf0a21099623186370cba3eac9b981a104ca52e204fc9f315d20ffc74c87f9002e230417682ad13460ac430b830708c6488404f8c5b03110c1e8358ae908c6120c4f983ff0cb2176400b87051d323684460922103960bb43fc86a70d5e38e40c086e31d2a23ac98a82ad0de2003c576881306b604248f583090616072418382ab029622441f940ef81de1642415ca6d1ba5209e3dd89c0904709bc4e047e18d0a003a193c0a7064e24523eec1ef0d3a1ca23edc6c723c639623ecc6d1070715ec00a4345911e0e0a19fc33f06891a263c886888f0322c4497470b87723f5205ec89301791ace359870a8d47115c3c0428d93be0a32348d60d0d2107861de81e08d2f01c4ad1467f8cfe1a8a00cc67f0031006e33f801a8aff19fc2bf40018d2e0002349c69300011f56a43800082df05bc000416582ca00022bbc57700011a36346800082c30584000416782ce00020b6c16d00011b9637280008dab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2e3e686428a3711a428d883d0a4a1e2a458c733217e141c5e648af9b7a003a455c6d5001d22a60b28692914b003c0b6869291470ec41d983a715a62ae43058b00913f1bdc8e48926913b47247284897911a2c3c4aa88b72375223636390c28a7714ec44a488ba4062c5a444cb71292a332243dc1d71a5d21e65ad87a31669218e4318b248cbf2b8c32f8aa890ef2b841d98aa890eb11ac0e4486d95e625b4572486786d21082431cb63086e2c4a102c205004d0926a08848d091e09249ac8ac0849323544698c4324020c3442e81d903ae092455643d595ee0f545924861abce29ca42ac78d16d5214e35486ad1699213e59b8b45030a2d922dac5770b6920d660f9219168520c696c8b6a856b08ac15a47ed95620ecc58f47eb87622b445669317158d0c7659783b115b50436130810c856b09844c8839b056a070c18e847c8f2b232435a87850f2a0e9c57d8aff1b5a2bd23cad0a316151e162ee824b074e271a3bac6af0749182628e8661106a1eec2f78f310f0a3d1c2af860900a106462f38f4517be0b5c0c8841b0b7e44bc3964771803a3d145ef80730afd127e0f8849f28f51c7e34d853925ea0d54403871f09790ade15a82b70fa2014a3afc5750fd9055620b81548d1b1af455242a5854a0e8c7ff894d01e519b62be87e68ad3333438a8f8d1bd10f9e292877c84cb0b3c6ee822284830b3ca2882230d1a225a0aac24313ce20f4111826482a73a440a9873907cd054e74887710ede095c120414f8f2a054c0a7815505620b2c2b48e9107ce1ce4280876e8223044483546438cca279c18743038efe098c18146078cca0c3a2dccb9d11a216e4469422d845a098c15b45f3845a105613192d0860719940b187032ba10bfe0f9825f04460bfc20c8d7685ff07cc29c82ab0aea4b543e580768557528400786d50029097e2bd86970be5090e4f389df0fce15ec2be85750446003c96a8c96846f20745d9411182222b8c17f8ae9046e01ec12f8da115dd08de1558adf04860c0c111811115c60bfc574865903662bcc00b82370cda1fac08984830dc60dee41e868286070bfc30381b3046e20c420287eb04860e8418184b51bfe11943de8cb30ed90c0e0888ae305fe2ba432c8607036620c4202824307420d5c57784650bb23b2c25b42ff9062101430387eb04860e8408f87eb04860aac56f86070366005c11b8831080a19b42418aef06062b9433288bd0fe62bac4f387cd0f6e088c0078a5905fd0c0e5798f170952383a088c607002e08dc33687eb04860e840888aef06062ba40608f1486071fac303823712d62b943218e39048606cc57989f309061312060c1f30cde0302155c25f15de20c456e840f081a181c0d98af3088e005c11b89f30fd623546d486a715d63c5c77292ad0562204c20a883715d21d7c572425f846e090c3f58607106210141ab866d0f7a097c3b682af1bfd097e4198eff11010446088809504bd08de0d9884f24ea2b7400b8243046e0aac03b817703662bcc4278aef20420f2c576883113e6120c78b8fbd0de246f443542ab95ba06cc579884f15de40841e58aed106210144f980171d223ef404188d315be10bc1bd844f1d1a0aac3ba85ab07461ce427e83e7015a13bc64a42378c0e2b740d98af3109e408441884050cda090c1a8823706060b3c455484f95da181c56e81b315e620c420283a10fd6090c1ab8e9715d2212c0898483109e027c00b80891d8e020c400c34713960d6c70782ed00be200468484e32141213e3038add03662bcc418840507421fac12183571d2e2ba442589f30906193c00b900f1c1e48740448ec70ffe0d6c156840f00bd211e3f395ed108b15d403b484383aa1f9a187c163061d20e60b68df5051920de8098e53074920c60d98ced15e520664688d510df91d463a587510e6e0ba401347eb9a9a41aa3e6c6d717f51f2e0b38c350336034c2be8000873b1b1c24440c1809e3b8cb1f8dc70182145c1ce47bf989a416a132c265001d022e02787cb011519b60d9866c8bc7013c3e585e30cde3b8c7ae8eb88f4f45bc3f3476d98fa003a3b2c00d14a214e400a475f8f6e1994798938304c657422f9c5390fb116d63688014878b1ca42f985b5078a1faa381c66514b11bfe35c86b7119a233c42c94b5249a34ac19f46e38d5a05c2350c57500291a1e07f81e725de06d437281c88d0715ec3f3425f8fa20d5c04b85e52066097a338c167000119a61f389b68c23539cab283988baf05bc34945d1801e29d483c42f7812e025441987b125a60fe49f788810a420d6417b8ce30ec1164692288988ab701d4038867e8ab31e9c84045558a4613522a5c7b114bd14e634d869d00ed14162af85c524e113a60f58a74863723fc18d44d382da1b5434944bf8bce1b4439642ef85de0d246b7449da0e2003a24ac5ef1bad11ce3e488ff06ae07ac63c8bf8880f4bd42f69506864b042435f430b801e339c192830a87df1f3467086e514bd0f662ee88d4866b09547ff415f9f5618bc617815e861705bc20142d38d5a1312149c6a70b45006600d801901a90a1631b8fab07c909c609e810128c60932132c16d07f9093e1b9862c849b1b94370800e83ff1d1c748886683cb0054a34800083a7142484a4173912a44141b3875e8217010c01b81b302e6042a0d0c0cb0d9905ce23993130126025c3f888431c56) (ReplayFast.packedGroup 6 0x14ae00b852a8b9b005c2e64aeb802e47ea2d4c0170b510cfe00b833e8f43005c3d040b7802e02da517c017145d2b9e00b959095b3005c8c34927802e249a515c0171455022600b80888b9f005c2e74acf802e3b1255fc0171ca12ad600b914a9547005c8094a9f802e42d254ec017175100ce00b80328813005c20445ab802e16aa31fc0170c7d126600b84988ba7005c2e94899802e2262549c0171c4d2a4600b9520951b005c8984a8b802e4fc23bbc0170eed1c2600b8708915b005c4564a7d802e464a539c0171af129c600b923c930b005c4c24a6f802e30e2534c0172499299600b91f094c7005c8dd4a61802e480252fc017186d296600b917e94af005c8124a53802e310a526c0171fc1291e00b8a60948b005c72d4a43802e3b1a51fc0171ca5225600b8894944b005c62a43ed802e0fb21f9c01707e50fc600b83f087d7005c1f548c5802e23124f8c7ff13e117863568a2484af3b2412b85e09477005c8ad4a398d4e14ba51bc83907fa114c1118a35849a28762bd852e93eb093429749e588da501c5df4961802e1e34248900f0e6622fc4f29201088248f44b0848e93cb005c3c6923d044922fe00b87ff205622fa483c017120e252600b865b0f1a1ccc515900f122e13d491b49298c8e24a23e1c8ff1bea21f443f85e713c91d4e00b87531439155e4a4921888e3005c44983690b9e155c1a383a51d7a26c44fa842080631f0c0ba8471006102ee00b80ba9467005c78b4767888e1d9c8514a2d8d7a264a3dfc7bf11b128a61bd924e8f4f1e9c43e4671801a19c218cc7f110521fa43f3814d0f7645bca128cf8829b1fa40a6887f06320d62513c57d0fdd15a63f88568944b005c74c87f11031287e00b86010d7a461461c85cf0c7e10c250ac7bd0fe220a46324a11992e003a505c8ff2b32058a503c5e712eb07c44ba418183021bc24f6c82913d317bc3dd8a4493cb0d3c00749dd8faa07224edc5ef0f7621f24ecc0171f41143e00b85fb0a1d27463f98b5e84b31cec8958258844b005c1124719802e1c624e6c0170bf2404c4718f8b136d24e600b92ad1d6a223480989b706b60b944d9893886770cec9a649cb894617748a883f48dd715bc37583e4844323fc0f98e3d0441272640385388fb7005c3ed49c78aae2a4a4e2ccc50c8120e60b38ed91071270636786610bde5614394869311fe561a3a7c81327d91cc633085ef2b0a1cc47a68162814323fc33383571b821fc476c88131bea078c05042eb9b8225f46fa42058e9e4a8c1758204860720a43de9241060526ee7038344936f005c2e78dee935f27cc32049ab802a15f42eb45558afa15524d1c6cf04b925d620d8974934323fc41487bb0bde39b4619814d069e01dc29c81f1184612fc455407d91fe0d5c1e0897d00f9267e0b684d3225a14e24cec83f2911266e111800f03d612da4ccc56f02561f124bbc97716d50a1631b856f050a2e3c08083c318a23e62497c92f1601263e25185dd1d61261e3588ba692ff38c459f497d83d6118425d497796b62c0460e8b1492eb088c25c497387823fd40298ce8909f213c5ad402d805a2d124a0c3cf03da03640a4462792821f0c28e86e50c4d22de5828ec71632504c2238ca700091a5e7948610848309042bd86968da71b4c430cf2923b91b4e4cb8ddd10c21b4a152c361116e1ccc335889523e217f4152492fa79e2a9208ecaff16260d845078aff023a2c4c49791bb088e2e7c30b8004925f30c45a186bd125d25b632785ac92c7176437f48a5849a22924a8c5fb09b9253e5b288152af1253656190211b162bb24a4d0231235251e57f8ab713262d0a103c8b71f7a26a47c98361088e081a4a0cefd201205d454488a7127b15f4297492f823a24ba452c383114924ee58a8d01161924be5ad8b5f15fe14ec58941a38afa068c26a492b960a29aca4c49138ca62cea470c657155122d6ab08ac290f718f457248738186165c329896b16751dd65728c7315d903061eb80c086270c4c38946df9512416236ec8730af106b65a486bd11c2486487a8d5d062e16c40d684308c3317e4572453ba1ce46ec2238aa5173e3e4c493823701da186429d46ab954a32bc35390ef002916362c6857e8a1f2ea47128894805b488430686a9272e462c4d5802d0a1d0e4e355877481e31b7436f80f126250c1e2fd860d164e03341c98b450a621aa4213887b135600b41834681980e06822d6c6ad0bf622d445d85ad005a1834340863f1882130c53440f3929e03ca486c90d074e23e2488c8b52a42559c2fd862b117616b2444c8b52a42559c3158888921f1d5c63e8a90921b193c57f46898d12087c94c490b91263c9c2f440b18bf602c2484c901064e0932482c5ff0bfa0ab403789a30a9a2f8c34440b18c1e02c48824903a05e15ba480c0a702020914a2e863491f3193c59248f389c213642c882ac91e306bc1b648ef8c7a194c5a68d3f167d23b631e88eb968a1e345a348e78f7a33e2472c3a71611238e8cd8c5891c346145a448dd90ee182c7b548d58d9e18b2469c8d311aa20fc0b148db8d9e314a46cc6cf0c5d2356469934917a1234e28e9079117921ce330878901ba147443948d19632286c58295f906c246ec468448f892634ec24748d18dda2252466c6a70705231e3538383001d230e2c48d4e918315d42cf48bd82c60972459c4df13b5)) (q (ReplayFast.packedGroup 6 0x142405742a7813e3c2c3e385ef100637d415388810d0a448400742f795e62bb4571892915c90bbe58b8b0f12522c3214bc00d1e161cf442589f315e62b7c57190871c1e4784206840f01c9099e3e3840280cf19842f788ff23961c9c0f88163101a0d3c24a400da0d63c2c14b87b1013e11ec1f7800d0daa05b434f8f0b093a17bc269869d0a7220344f687b106a637a2006c2ef0f6229d4033800d0d3a14e440682f70ce2003a006c06714ea003417c413584ce554a006c3ef0f621b44006406794ea12743d885ef026a14e4033834906a656cc34c882a826b17bc2eb8051026a0c2a2ebc76d25661b442da82630bad0bbe24e83ef0f62177c36a816d05de1a7e29790ef19990bbe0f4816d0daa1ec42f7866f0fba1ca44068539225a11ac1778de88bbf1ec453a85df05ee003c17c869d0a722034338c34910fe1c7444042f994ea1ec400783ef001a19c43d8880d2bde169a17bc49d07de1ec42f386d1001a1a7429c880d00ce0bdc177c2f905dd003600680148bbf17bc337869f06171a64185449d893a116c4cf449d91fe1ec453a849d03e2177a24ec8ff0f6229d424e85df901a21f443f85ed19e5127647f869d083612fc24e43ef8f6232cc2ef83ef0616134c34e88291006211a185c7b110560c2a2efc7b119661b3c4d18c7d001e05b4269852f0d3a14e4055880d2a2d11ee5798297013e3c2c39e884b15be11ec2898ae129b610dc57289f31e662314246ca7114cd11ee56f8f0b0f621bdc30b85df15521ba42a5847b033a2b84a6d9467086e123418689268dd32b7c83e8add088e2b648db89268bbf19943df45138a263c2a23dc7b119661b3c03e854b1e520fbc0f5810908f62772289c8ff0f621ba43ab4297a0d62bcc14b809f1e1627cc576851315ca186431e8ae70b9e0fc45708de71bde0b6c2088539118a4a4c45790a48a270a5c04f85131e1516364ec885c8a6b36f400786d503d203f443a41a58bde0692289c80304be20e436786930a5e1a7429c857d108e0b3c6fa93bd20b10fc6401825f044620646fa84d30d36090429c429795e60a5c83542e191fe1f241ab897d08050a5e04f82970a26027437b884b13e62bb456f8ae50c322b8c573866b1e66141c52b85cf1b9e1e5c19683a5068e26dc20489571372103482085df118a14d417084d910ce0fc2289c297013e144ca6d89f315da2b8456f8ae50c3210dc31e8a71118a19ac94989b68a273c2c1e0c8ff0f8e17bc4018403092a07ac36a83550a721cb214bd0c7013e23fc78588030a262bb456f83c11586150c56e82af0a7a14e49058355080a0a5a29ec6cf0fb2005454a857d0c6a04248b3810687832b7c40188ff0f920d5c9318403102607ac1578b9f09760f0456e451391fe1b3cac2849506aa14e2277c7990f2e2b2a163d2d500ee0b1c749440390061f0a04fd06b013e2ba20a6c7f1029909ee3598b20829b20a40a6417b902646e204fcaf3013e05ec22190c704f6144c570427b8f4e383a0bdcae91e16027c0bd827b07b31ec441487571006090c3f38a492bae1d845c8858c84f705ec672417f8d5a315c31f88bb149a10c20bdc09f020a3c2c0bf83570f6217841ab87b11052200c6f4817b0486243c3b0853d1a1505fe1f287c50aca15ba0bdc7b1105205fa04fcf0b013e02d42778035127e2e9c40184a3068605ec201827b07ea0f644508e14880717ec3568d8284f720e413d841b25aa211c2ba882f13e909ee4bc827a82f7120c1bc84030bf605ea4bcc2c3069e0932277caf315d213bc5798ae9013e193c2418c8507ee101467284c50d4e1ab4161409f813e41aa49fc069092d22862178813103109ee41c82c3186a1b84126827b044620bc756409f95e62ba404f84ef8c9e3c2c39e884b1c1e321445d83f7149a0bb45768ae114e2379c1ad80e5127e1624850860d0c2a076445044039006115c41c88190806204c3f28a3918ad027e04f84ef15d1206641c8dc30fd21f9c423866d05aa15ec20d8a1089df0d5c78587c910310cee45b833b20364b542bb851f09de135240cc64f1096200c2d6883910321a9c16186930a5e163c96a43f38d4e0b0a19dc45723e60cea161c8390a5e15ec66b409f813e2ba2160c6b315c905663598b0e813f0d5c78587c90e7a212c40189f315da2b7c04f8e0f0bc222ec684920b011219ac202840d010a0cb4072897912ae162485082c30c1a072c44985ff2a5205642178f2907e60b046ee40b981723a62517c6ad183e18fc58342c395ba2bb456f907d088e26a47c98d61145e0954161417f900605fa02bd5ed00ad22be26988390fb222ba503c097105a2eda473c82911fe0d5c3de928d110a281c76c43378d86428a184cecd06120cda3d3c7f11f8e20a44f387e70f4e45bc4734b2388ae47cc9a683fb1d0612bc25c4b1b84ce20fc22c82d5231922de6e4845f2ac9075676c81d487934d341e487871bb24d449928223192d005e00b88b68eeb005c3ba453b802e14ea058c017016123ce00b88f291a3005c46845b9802e16e241bc017106d164600b85908493005c1244819802e20620b9c01702e51b8e00b86e29623005c64643d9802e0f620d4c0170351136e00b84da818b005c0624005802e001245dc017117505c600b8170822b005c08a4b07802e36da043c017010d05ee00b817a95fb005c6824a4b802e292a578c0171afd) (ReplayFast.packedGroup 6 0x2bcc5619513129a094435c86b7111e22448a387088117020413e807b00e2353400584830b7640841e58ae915da2b7432e8aa915de385462b8ee7089e113435b835b0746247c4d389630dfe01340c486fb070a049a038c08100e101f6588921502f234ba038c07b001616ec23289f324ea40845748aed15de37b4a89891d1c722b7c038830b164501c622b88b720361b842bb851f00e2093a03dc07d090601ec040800b016a16ec574800b13e640841e58aed15ba2bbc5618e1518ae3b9c12886b90d6e11341d183a5134e427c7e6808b03120ac42ec80bb890a0fda045c6b70d72205432c86f901761bfc1d1891b04a2269c0c4407b81022ba400585bb011647cc03d8aed2a262bba045c00b0b7601f45779291102a3b9c70a842f1f322b9203ec081090601f406983e3001616ec785827d13e640841e58ae915da2bbc70a8c570c9e3b9c5728fcd0dfe258c2e58ae30116383c1fb84d710d21bc20b4c2b111ae16e442c40d3801616ec055c00b29c901f6040807c812728c458a407d801616ec5748aed15de01f403d951280fb002c57789f323e6247456f400d945e2c4a005d06b001a002c088809317ba3daa005c00b01260034088807d158602acab0906a80170034069800b20d5034e069906a81573c2c04987b1001a04449a588290eae0f645fb880314922a643b08a5108a202aa069cae9029600340498111269622d41d080b515be10ec96792fd106609bc82a852107f23c2a049c03720d608f400681110742024c45a816910ed024e579809315ca2bb411e86f7001a04441bc884b022609845708f6b07623c2c0f78ae30a0e1e5c32387db01a61b146f3836c84c3044c579809315ca2bb44f9823d0dee003408883791096098456187991e16186431e864114ae2b9c1f885cf15be19ac1d28953052e1a9cac58ae30a0e435ca9387b305621f048208287081a0da4a8683ec852f2bb411e809307823432069c64701a5098647f8357001a044429f8d1503e63ca477987c91e1508f6835809315e62ba4006800b09060b020c3cb7b161e52ec58680d38fb60b12049d06b0126003408883a101a6088445a816985c23c2a0a0cf411291034e46e8110812741ac006800b1e16034c45a87c906ae024c5798ae90cba1782049c00d0742044478580d3116a002c1ab81870f92024c02983732ad20934316862f02125022049c00d0222002c45a816906ae1f2406f81410125061e130910a828304244018df5028219b43f485e50e19024e049824d0c6905a622b833a8283200c6fa888081bf145428c8f292035034e785800d001604441d0810123e6024c5798ae919ca193c3e483570bc218741ab87c90202093431a8f971e52171428f85b7110220340b282fc813f34248d182248127002c088807915bd003601b800c80e3145476e406791162c4a006caf320d601c40338763001a212c0498113109621ec4d7409389a2287c57240719e16027c033814101a6024c06f849500e1037e785809f00ce00340a080d3012601c440188290f6232cc7988de302d2229c06380df00e615fc3f340719e16027c033814101a6024c3d886db04ba2bcc0c38ce107c208f403887f116fd08f68748813093204241cd4071830e0f8414c810904de0e64a1480df00e601c4279823d0ec1061e5798187102612646318ee4830f1dfc63482450d6a41f41c38adc8127024c3d88cb30c0d034e78587b1196629d4007854b2bbe339c8338c7d2bde01541ed82990f623cc43328c4d028a18bc069880d0b4d050604f80671e160504289847307b1050647f87b1196629d4007854b2bbe579467390671e621dfc2a7834f18fa3a8c2f68055101a10ac80583dd0cca31340c3406780ce41aa057cdf50fcd019e006814105ee0504033800d1e161cf42988af315da2b8457286bd1e664864a1690f5087e110405741ef8f8e17bc33781a50572013c1e385c52196587c03b81ef0bc505065798067001a0fbc04f8f0b0f8e17bc1538067052e00344258ae1028211ec24ac29907c211d20a0c5fb13e61cf40a08aa90cae1d0c30683f71c1e162420880e488eb042423a447b8db611ea0a0c6610db607a407f804f0e52156c0a0447b81fe314a0a0d0cb27960502153caf300ce003415383ef93e62bb45708ae31bce478484384110ea50d26329864084cf1d4c1d285890b06254c456861280cf2bcc14b800d013e3c2c576806715ca24a41338ae280cf27cc24183e3013e3c2c0338ae30692116c1f7847a86933c2c04f806715c627cc24183e3069211ee55485fb23c2383c84384038e861bc21f7c6db03d623fc33280ff2a0e1cac0e485ed031a19fa1a4c8ff03e63364838830b880a0fda033c2f900cd099e133809f08b63c2c23981eb0f8e23fc8f08e0f080a1fc425c83551d1a325c11e84ed0ec1019e3e388ff00ce0c2c1a4805100d60c6c96a84a5258d0d2603386610f8e17bc47f855f2196146433f800f069e25d218dc8ff2b1607cc83881628617019c33088ff06360d5c6e0867f03e21b2c4ba4297a0d6431c5798297001a027c785873d109627cc5768adf03fa2b9418582f983d623fc2f782f883fb3ccc90c8a5703fa482a17cc6db0cc21cba14bd06b05f20a5a185cae302760fdc206840f210e039217cc00d1e160a9c298873d15e62bb456f8ae50d7a3ccc90c942d21ea112422580af94ae))) (q (q (ReplayFast.packedGroup 6 0x2b9435e828318ad049e04081f30116001c78580cf001627cc5778af315ca2b0c3d58a5f02a62b8c32380c115ba4ab451f835b0c322b9c2b989b715be0b6c3fd909f0a7223144098405024d03060058aef14be27cc040800701822b7c0adc07b0911054e0058aef15861eac57289f3000e020437b85310c3218f47998ae7139a341c3fd8adf1272030456e412784861f2c8a040c1878607cc635843b0d464b3c96a826f0d3616d482a408b819e022c579800b15de2b945548a5f0c9627cc0038f0b04fa020437b8763090639ec56e92ad147e03ac04283a312e2030457184ff0bd20e2c12d820d14e503060058aef255a297c51f835b12b2247c0758531009a049c57387188117001c78580cf00160204060815315de2bcc5728add15c6191c82192ad147e0d1c4d8808b146608e2045c00b15de001c0678f0b010203040a98add15e62b8c57292ad0c8e410c51f832d12ae0e8c4b7827d040e022c56f415384d24fbc0ca8e19033d049657389b6819f020400380cf0222049445a81531e150496003875d1e15033e0bc822d019e2bcc55489f3090608f2067c22d02f2056c003808113460acc4f98af315ba2b8c55492ad0f5228cc0678ac3008e05a409281b10562091e8d583f683631fec19c88c505d233d20b4ca6110a1033e005800701023c2c11689a305661bdc30b815b15e62aa4374817914662b8c3d48add255a27cc241827d048e315c7728169036210bc0bb80cf10ba0fdc30a85a10be62c6c8a0840509ae003c0d18c96848f001c04088132c1a090c452880b0a7105a6956824102d1049611b83a5024a315a116c179000e3c2c0408483045a091c4f98af315c628cc38085fb1c1e478432992430de10a064eb81f6845b0204332811302b6001c785861711aa2364291852501fe3a9c187822d15e62b0c56e8afd15be53f43ad8a2884c3194c57c422d87ae1edc1a5822c848f45c40cf906682b7001c785808109060de43ae817902a62aa44f98af31586056c11ec701146617ec8f084031c1d056e3d589f315523c2c39e86170dee268c32f8ae3008e056caaf81250d9221744de881d2b2e091c4b2909f044d056e31f8c57210a206c81f84891235054e3ae9134822b3b2475540e3a07e421205ad0672a92054a040c081016a2b94574800b0b76120c35940bb8d662bea05ac0e3016a02ec0888fb3116902ee07180b5001616ec00389f315d22bbc56f8ac30f5602ec554815b15c6176402387ad1f1604547db86b901dd056e78587b520ce147440987831dca315c19483f7085e1a9c202815324dd02ee0058aef15d227cc0038f0b23e6159456e8ae3255a290c32c85d90f5a02ec07741538a3a1ed46a28dd10c69038e00380e303be0442071c27d000e002c2dd84831e161d744f98ae915de2b7411e865d148629f4956835b12f615cc56f80e315c617643d4815b02a6204c6e2824281c72ba40058a431552197457789f301c6224c1b183651c1e301c3fd88e8847b002c577827d0c2e1d8c089896b15c619642ec87a9148629f4956835b0746247c4d380491f6103be53e83a50f9e0ac2071cbef20ce0914409838b18ae038414940d3981a28cc49a401f84a2007c44a881701de0e2a038c0e30e11001e5768071000e05e43c98045001649d45798261047a2b9481081112a261dd436386c501a63b9211ec11108ae47cc11e88b50502406c45b85fb0c1a135c4df4261808a05e45798adf04c22b944f98a57073a544a130c179008a2bcc4f9870104c10a1e7948f988503182c47042618c2e01c4022800b02f22bcc8108793000e044437b80ab116a544c772866b085e112c80d885d0afa168495287f129dd07be33080df11a9054ea5a833f10b103b67b3814a81571b3c86a400782f201c437b8483001602ac4f9804507962bb457990211dce315c0d880ed10da28cc60681ef15ba020c74883a5074617d44c18241000e0ac45e9873907ee159c0be93e6800f020c1ad89b312f60e944c183a31d2217d45198189067e21641fb85db02fa054c9f380070acd09063fd885705ca23120f7cc0d14663b9c1f1848306f247cc48d8aa92876292c32b85fb23de1fec3a1860d01961e82076caed02f201c40228af31dce002c1e5902118ae06c44f980ab1e1607bc30b86c518fe034c56e80831d22007c1d283a3158610842f4808b0c0a03b444a84d10501034e21783e309060de4069891b04c2292a0f7cee718ae06c42178f0b0dee2b941438ac3047a2b74041825103dd08f611e85390d36326412042879dce315c5728a33036227cc78586f7090609f40458aa9050e2b74041885d144a28aca5a888f0e8605a2143c25f116d0a0e40981ce84c31fc412f94ef001e15d40b69540849f0b3c29c423d8d9e1a4c0b388a50d421f641634125944a4332055c179001627cc0228aed15e62b7c8108ee718ae112c0558ae50d8a1222055c17915da01c40228af300160f2c8108c570d4e27cc56f87011dce1124225842f01561bdc30b885d21aa168451292a5145616ac55488590fe21ce439d94ef0afa406c82c8ac301c20a0c32b8573192204920f7c5ab10b906263c98815255a05a20bcc00b15dd052e26987d9001d034e1f183051cd6246c7fe408b87ae07cc17f880b228214e420d87ca80f71b1c22590a280e32ba4045807b00e2353400589f302962bb456e8aa915de) (ReplayFast.packedGroup 6 0x1bdc1bc8617161601143a9884914e202ac842892705960b444828aad039a06bc4d388950cae048c34480b31261011e00380e30dee185c12f804716ca2dac58a8a130cd608845b391ed0e023b9c62b842f089609cca424221800e2d9433583b904422ae432b813b16ca081c8f08c410bf6022c207840d0c1a1624ab9427390ba09142d5427186ae09661238e0e808f038c0238b1704b22dc212fc0dd257e595422f825b85f21f8212cc65b04b21f4c5b64259800e285c1dc822115760924103813a8493195c2fd91ef15d6032c2164047800e0ee407187330f1a303c45f8047163a090c3f98b75040e08842fd8ac115d622541b4842c848f001c68b88ff077225f40f742438e661e34ac6823883df1fc46fa8882808f1e34607873301c61bdc299900f03de02fc48380ab0472081cb2185971e2208dc6c3804709ca3ee48fc879b043e08f644c89b2846f001c3308daf267a2352103c007077223fc11b871f0e6107be003878d201e303c39983b901c61aec103890703de014c11c87f1046e0c046c3929904360afc15d8351153236c211cc78d0e6622fc46292a3081e137c15691590b2108de00388ff07721fc4116c71f0a79081e0038733077256ac47f8d1706ae25f40508df5268a2c32071c207257e303c07195cf28425404003873302761ff43ff8617243a28ac108809f120e2c94431890908160922108c13b16262c2c33a87d705c5038e0038207257e303c24180e316ca2dac5ad8b151c1e193c262891d0fe21ab45b3820d1bea20b419240e3840e4afc607861701c62dc458e8df715b63344399958d1a120bc4482894515d62254307860d06d21a0406840e38906081c95f8c0f032a196c071923116ba212c707864f1a12293451d85ad0fe213d47fe820c81c7196c807873301c6027c48388131f8a08343f88ed9254645640bb84df0b220ab2106c007077219b453f87e70fd215ec10b8f29072d081e13e81b12b9e50843c6813b28421fccae78c0f2a021ffc4b08b0b013e2c920d8c0070906117c0d880dd2caa0d5c37580df01ee05eca08965501ba1e2410380b51c1e09343f8863502120832103c78d162e2d7432d8e0f1a12468c526900f05620ab43a287470e7e0e943bd860d1dca224c2a68311062a08420d8c45f181e06c45b885bb16c62c745b58df710960d5c6848733027622fc3f889f1139e081c11685fb019a190457586810c1908b60038909049a18b431a837302121f44106cdf52c9e003a103c73309fa037c3b79175167e283441241b1981e120c0ca81b10aa248c47078d0923460224335891d074a27c45b341b1800e120c0ca8c0f0776212c0d88b6516b619ac707864f1a12468c04483f70fe216b41d28405081a0ac42c4838d0c2a072c0648c8f06ee3ca42bd93088363001c4258483032a303c1dd865b03622d74707864f147634243f885ad149a13d477288130cda3c843418f288363001c32d835708be038c483809f1026242412681b10c5a18d41b98109001e17940d9c57b0b9106c60038733077613f406f877300a62cd412295c0832b56ac58b8b13162a19d4425921d1c1e02241fb805f11760d6a0bdc85516e105e6045890718822c0489f8361088e26a40028a9d05cd05a632d809f15a2150c57f4153920e2d74356813282232b6468d40e3a76e3b94122842f072d02d65b58b5b0b860b4a006cb1d0c460032022d5ab162e27ec58e8b1510962582019cb2913fe2c9c5858b2f164a1e34005c65b013d001e83580450016001c577803302223dac43b835d1fea2b8c57287a902f23c2a019c1b315e6002c577800715c227cc0198ae50c3218f44c28a71156a26da019c0450016001c0d98f0b15de00cc3d48ae30f562b0c579936902f6419a019c03315ca002c57781b315e6001c5708ab513e61864538863d130a26da019c00715c2002c577803315860cf40d98af3156a27cc30b80b5214a29c47c18a53210a124c5308168816b002c57781b315e6001c5708ab513e629c405a826b23c2104406940b58016001c0198ac302a601145708aef067a06cc57980b515c60abc0718aa907c24b5c389415383662bcc0058aef000e2b8452d946729b6233c7cd403380162bbc0d98af3000e2b8455a8f0b13e6054c5728abf14be0e940bc90a5006505e6005800715de06cc5798a5f15c227cc02293ef10263b941208a331091054e022800b000e06cc78587b715de2bcc5708ab513e6185c0a990a51dca29c47c18a53210a204cb0686911bc64c940ce816981de034c42e415383662bcc022800727de054c409946682a74fbc5c58e4d174504f64b5862681c704f41388469049902d602280b51e15011602280e2824f09cc18740e3a0d62bcc0718af306f2002c00389f307962bb45708aef204233fc773843f146629c442482cb144a28ac2d5896f04b1038e003800b15da42947e940cf8d3620242ba825f0555030620c8ed6810f1b3c324408187920b5413b4007a0d6021c0408d19000d021e57980870222033c005848313e62bbc57280e3116a28cc0608e0f23c21c0425440e3800e39ec785408b88960cda043caf3024e022c0038f0b019e002c04086f713e62bbc5728aa91586192c3d580e315c61ed457389cd213e0e4404340e38c9606c4023824714be011c51980e3056208dc1d28ee514d20c4a071c6c701c5049e067812715e6)) (q (ReplayFast.packedGroup 6 0x4c07b86ee852f1f4c58a410b800e226c085429394d62d2458289931579042e0858277008a0ffc049c09301ba303c2b792310276342496182ed0bf647bc3068589055a0b2c4d689fd0a1e0d9c2b883e90986499a085c0071136042a141c7050d5e24b20c2ca1b0c81042e141811304ee01141ff92bf01262a4c10082990f8a04ec918818502160a9a0c2c299109e06144e84201800e004c787820102761fc48628f010e9a198c2884283800e09dc1418007113609dc1499625022601141ff829701261f1409d8299054f0a9c02cc05916bd0a9e607804507fe4b0c684840d0bf6190486b8e310c1a23cc6c485d905622c04448811507250a6614c8b36830b06141984299997e2cea14bc00707a6118c78785411322003c67d93148527001c13b80f70507226c5494277806e0112100c201000d09ce5f4864084af2c542ea8b00848732dc53642418cae2aea11ec6cf0c2e1bdc24c8a4514a6204c410866d0fd21f9c42e85750af6067400792dd059214e44548076808b001c44d804484731a6c3504237800e07cc1e78665028d088604a86d111fa0042104caff13ee0b4a0ffc00711fe0ee403981f10d3a364c25f8f28835313bc59c87af15a901ae4fb870116090016003884b0116185c08983cf00d6001457c89f7069100162238005173d065644d800680ff2054120404580fe540403f942100fe573c03f80450e661e3460788bf243a06a4483809f032a07f603d8d09044906a65878b0b27b629c455f863d1bdd06565908b43081610dc4ec889e82f32254575878d0e66132c1b485cf1ee619ac459847082671c7c003407f800e011403f813316ca2dac58a8b4514262c044978361088e50e47738ad316ce0d5c47f86b1157204acaea92f503fa2a9434d85ed0d4e139a099c07f008a04cc5b88b4d163a2c24399836114e504ce03f8045026605e458b8b030d1a2d1a0bcc13300fe0114399878d181e22fc90e890702f104ce03f8483008a04cc50b8b1716062d1c4468361088e1acc29d8ad90eed04ce03f8483008a1ccc3c68c0f117e487451581330dee05e4092807b1a12245a0bccb0f15ea04449ed888d15ce37ba099c78d243a1ccc45f8c0f008a065404f8070824b054c57d40b7a7ae04ca03fc007090601141dc807f16ca2dac58a8b4514261acc0fe863d0bf22d6c52b8d090cd601ec4db848905b610345b38539118a345c3f880b71b2601dc79486d1184502de47f85390aea1f9c2cf8df50d2a13dc36a81eb28ae161203fc0070772120c02280bf00fe285c5b88b471e661acc31e85f916ba29bc32d8d0900f613d44db8489243242141828b6d0d4e23fc68b871f0e4e1cb42738c2303d61524007407f817e0114399878d181e22fc03f8b4d0de62bac44a8d090c7a0da41c0407f8f1a1ccc45f8c0f017e0114299921d00fe00bc06193dd1a1226da03fc0070f1a1ccc45f921d013e01c4807890704720ee412388ff069e1c7c68487330f1a28ac80788bf09ea0894842819d118d01c65a183e50eaa0492023c42f1e522334842404580e2508402380710d6a01145b88b1d165e2c24399878d08160d848f08a7114ca22fc1f583ed0412311a022c04700e20114ae6804700e2011430b878d181e196c0bc809f02a636d457b40458d6a2c5c4fd8b0b15ea1e340228cd104a2359c538807f044a06bc3124071808e185c03886f7016e2d945b58b1514262c040bc8153888e0d840d48aa4816f01c437b8047016e2dc45118b1d16121ccc3c6824306c21fcc3fe8b7514ca22542fd86cf02a607341598b3f014a2b040299299045a088456d40b780e21bdc0238617016e285c58b823703fe196c12487010c8108de00395350cae04ac55d41ff962e2c0c2238361026606a656c8a53035102de03880470e661e34299900f145607fc05b88d1088e51f205bc6f70f1a303c807890704721fc4367921d0a66185c0a981cd0566014c05b822d03f61f0c0ce8237088e249a11bc78d0e662be42729299158a087c3cd823d00d908b600388ff079a0d5c2a2871f227607ba05bcaab016e09544d441ff8e661e3445f8c0f00e2120c02395ab15ea299408881b903fe04ea0dcc1b923c107fe00387f10f1a1ccc37b8153161a139494c81cd155a014c1108ac724ba0d5c2a2874f03fd088610f879b0cd201b20e6c0070d9e23fc0f983cf0cca1c7c3954153800e1b3c47f86610bde0be4398872f03de12b438f4111800e193432b812b155901c60038483008e26640888b6516d62d6c58a8a13160219ac521891d01120d844d48f9307ee200437680708223011c0888b710b76288c58e8b090e661e344258d0914760d8445f8063055a095c44a89d506461532088c04702a62c5c5ae8b030cb634245218a3b149a0d840884153808e185c399878d0b82487445f8a2b032a054c04f8aff18620d840d4ca6310b9048e0038237077208b2071c0ab044227244e04047808e50840239501008e573c02380e30dee185c399878d181e48745158123120e07348cf8a9f035216320e6c9070f1a403c11c87f10e6622fc30b81cd044236d41fb8ac9163e103c482925c844319846d788d511b237d428c851528ee041a0e6c007015614cc399827d077625845578657039a2c7c27292990c2a086c43283f6839b19843e885ef1b5e4c0c3f04123808e1ccc3c68a2b243a22fc607900f01c6) (q (ReplayFast.packedGroup 6 0x2ec13b82bb194e047200bc151002d054e06d868e802f011430b83ff007e04a405f80170dee02ac0a982e682731f4c5b54017800e004c09d85bb133204e402c8113002e468c53e8c85091104e62dd83730ece02ae09d9605160902661bd80990d9e181c33281f30d261a8441f83150789026600383ff08ca17dc46092f500da34840f680d90696066c0b0800e80db001c97a80770d1e0d449fc80d4807f02640098139007e1fc4462884b008a092c37b80ab013a331476c806d0dce1a741ff80bf0d565492036c177017e001c202823b0816103458f8b27159213941078c031fbe018c064821b13720ddc03683bd155d00fe05580450272004c41487e70fd243bc1928007008a20a433680ab00261f9c87785750fd20dec04c8d470ba202fc18a803f018e032406a94211b6a2fb45108b1e8157026442580ab07fe01143b180bf241636d43738293165d02ae02280990272004c11d824b015602fc29382cd0fe23b649548177163e2c9c5578ac9041e0abc68042cd808a026409c8013049602ac29380bf0d9e20a41ff837b0fce1fa43368575062a1a4c29c9421241604ec6da82cd0ffa103c58f8ac9015a3f9c92e85fd00dd0c56336831500ee522416687d5001d0c56336816128ee0592125c3ff08860c6409d41c9800e2454053826f14da0354a1441398132011441483ff00262f743de810508f204e41258a450d4e1d920c7c8290f7a1d9209cc7bd10521df47988c7d1bc64c9412688a70faa18bc0e480c70d2604e438d818e8133054404c8013008a0c5441487e70fd204a48778325989e1e1a191c0a529950c56009804502a20bde41488428133004c02281d502a20262157cc031fbe1cd454b4099808a042c11d882910960ffc3b187e70fd219b42ba8997189e1e1c27e80bf045e149c04c8293167e2b6c052908115810a4e1b0844715b2298c3bb422f800e4bd41e7837701aa03644f1409995f22b145808099155507560a88129800e0ee40e2837b10c1042e41487bd18fa378c6668f31049a4c9445387d5018e14bc11781d48027001c44d810b00262a4a011c129000d004e0ca8007008a042c01182af00260ffc18a8d1902760bdc14943158a3a4e4441d91ff062704ec6278e6485ef01643f98ab9168a109c58042af808604ea011c1510045025e00383b90da621841bb857b03c901ae57583690d99008e00380970216120c0228763055e008c293941105d21bdc03581ad11360114293810b28220bdc38082e680d7001c08580450a3a226c1738045061e32bc035430fa0c2383a174c5bb05a62c4c3808b5e85cf2dac3e98b7482d701ac3808ca31f25008e003889b012e0114293810b28220abc298816b0c060b9c37b89a305ee0ba45a68b6b16ea1bcc5608b090fe63dcc6838bab0e86238c1b082b1022a008a174c12500f60ba417fca5f09110ba655e86b116090b9e0228527021650442dd835f05ce14746578aff160a22ec526848882d7042c0228097055e120c31382e902d50bde0858531163a2c648308af5161e2c549ed8f3315ce1e7449c42e9800e1bdc02286270a4e05d436a80bf05d21a7434d868f0192183c6a081250de50ba60038693002a036c0b085750d1d05ae022852728220d7c15d816a85cf16ec495813b20c21fcc49742af800e011404b84830a4e50440e2889b021601143b182e311a60abc0d6c1ad16e90b8e2dd813b05a601620e2c00707720dec79486bf290a539c308899504de003c01f81c51279025e003804502560f3c7878861012e0114089810b1fe2067c9698cc506f60234157c13b20c21fcc3808b6a821700dc0a8804505c60abc4f6810a85c7001c17387f1055e0b8c35a810b109601143b18fc7020a3b640fa88c509321b9c3398315112e1dda172c0070bde1eec33783d3009e0ae49cc82bd0a2e0b9406a8a8e85cf042c2f780450f7637a41a988290fd22a645fb42e594ea4c0400742e3855e011408582c705c320a409d87f113d10b6e148882303d203f40a180d50593145c66642c7800e09a41dd8826855f0114157810a858b23fc0f586d50b090b060038dc109d254fa157c8ff105205444ed425d84ba18240b1410b806e01143dd810b05820abc125c13b0fe20b1435a8443008a20a4163887f020a0cbc5228f5904950b1e1628443008a0b241638b2e85930114522824b058f0c6495442c5963a52ec52242c18216110c022813b0fe21eec4148bdd21b221fc78e83588217001c02287bb09060aac009899928220abc085816b032a0aea05dc0bb16110aee13b82bb16d62c24379903085771ac405dc0bb15fd0abe7e380448557001c3dd83b91046333434c82910a2e00fc35f4277969a2d0c5a28afb12aa196c8d1900f1a12111c56c82b114a60e920b5cac1156e2aac6538ab282172c7455694bb15ea2c3c62b8d591cae204c27e816b0c350116003889b008903ae4898184811b33140618640808b09dc549827701ba042c02283ff11920234075827701ba042c02283ff11920a5c1538c0f22aa027437987d30c1a1e3c5808b3709b212845b242a796ce2cec4898e2e852f001c0f983cf11ee118c3858bfc81d709dc06e810b008a0ffc46482a7011b10d41558297181e341c8aa86f3011a2d941248aba811b1f4c55c8b0104ae2d1404680eb0ed50aae13b804507fe2d9c5b68b19160a1ccc2ea42a7800e) (ReplayFast.packedGroup 6 0x4c41bc800b11360d5c13e8b7b0906011c5ae8b5b1626283c5a187330f1a180435e8895210a295c5758369089611244e340478bc20b4c3c48c0e801704c403a800b032a2c745b88adb1a122dac3998cd10de64f4c03588948017065403a81310906001495f8c0f008e092c0ac8293076a2b540058ad2808f01d495f813116f6303c023875516ba2d6c5898b430b9e3424057c65b0449011e03a813116f64afc60780050742011c2ba88051e1e02ba023c0470afa15ec0038f290e9a1afc8399054808f001c97a848302d60794023801506ee521454d821280eb001c098889b00ea2d745ad8b631626283c5a1878d0cb607f203ac00711360de4098800500ea2dc45b58b1d169a1ccc3c68d09117e076c56086f327a62bac0d091a083b7001c511827d0906044c07b83b7167e262c69982b080eb001c098889b02c200141d081db0aea01d4402810d239d076e00381311136058400283a103b615f42bd800708be043495b86be83b7001c08681db000200544ca8cfb0d7d076e22f8a050d4a063416c852f174a1fba0b5c6a5031a28e42624161800e09f41bc8b7b0906001408980f7076e59544c4898b131a257c6078159234634240ed904d071a0d6c158866b0cb62d92098c483000a05ac0b081311ea6044c91c82a30dc60a12151cad107562bfa142c195000e04c40b080051ea604ac0d480bf181e0a145ae8b5b02d22d8a142c007026205840028f53025606a40b58c0f022602fc2418d0900c205c4353816510260a120b2d13f02ca3b92142c277050a0074294863501fe3714a3b4285850a0832098c00702c205ac05f884b000a226c0738113025604c4b2a8299981e1902073cbf501ce2bfc1d68ab681cf34248d18293075a2c0c4fb80e716010a4e8d18d09157627ac55c80e78112039a098c007113609f40b080bf0c2e044c0959655181e04c45ae8b5b13c22d8c59a8aff18621ccc515900f1a120a941028937088e06bc12a838e8263001c05f816b02c2044c44d812b2caa34240988061981e2dc45b58b09014a1ccc45f8a650c2a56340304131800e226c0b0812b2caa05ac6078113017e120c0b886a70d6e0a4c0988813227e1dec7724131800e007413b820d0a5215d4316863525ea04c49284293850a14bc00a8a05031a3b648e742858afa2a5420f420d8a5e083400a42778dc2086e2bd852f070608360c68f4282cb1adc3bd4161800e05ac05f8483109600140b2820d11364afc607821b257e303c05a824b02c20b4c1da8ada841b059405f80050742083211fc6e11ced0836003823f0dc220b42bd820d070614bc0c68ed884972b441da8ab6847f3ca40cd9485064241cc1948177944e29fa0b2c00702d602fc241884b113605dcb2a8c0f02ca08fc05a8f4104920b4c4bf424996ba25245b1423f981e086e089864082cb001c002817708be066c1ab83a1049a031c1b9862d0c5e147c7908107072a08ac15b40c7800e117c126819b014e040430e86350a3e171406a80c702ca1a3c03a8a9903670e24350417788be066c1ab87d102ee037a0d6c65b049105de48c81768337001cab286be82ef1794416888082132aec560862b1571037e06f845f049a18d4084800f0bca20b40d9416b850a2664003416193d62aec4838ac082bb001c1dd826918ba3fd49a88053056a041a03cc079049a044209cc5f9136d04965f482e8800b0654002411d885e42145a686f328fd04561fb8e7f0c29044600383b90736306c31a84611fd503e658f87a3164d005e00388ff079e29540f9834f06aa12fc25b800f03861b5409f84e701b255b2009d33917ad00160028a93000a00dc00b8013008a4b8400b80050026011442594211b6a196c4ff8b1f04920d22022c64d161a38bc58a402d980a0a8a002c0f90026001402280170ec602742fd835f0222346414c813b24ba01640168b668223331404e81ad0e0200fa07cc013000a01140888279022a03e441d83130efd03e602280050026044413c811501f2365208ac0070772208c7b18c1b0c22041c41e8f308223011400980050af2005c0ef835f01f220ec68c82990f8a04ec05583f700b20d8468481cf210e0bb46be92210d5e38c42ec81152ae503e600b80f902d604e207cc0450ec62dd40cd8b18800b001402280f91096005c0098763013a17ec01f8a1f1662354c5a2403f814a5322002c151000900360038ed910521ef463e8cb31bc63cc400780d702b9001600b84831096011407c8013001a00fc2fd8111194217ec4258763000a0a4c2938af91aa62c02088c111161a354c58a403f80261f1409d89770ffa1ffc2fd8ccb0c8209240dc400d800e011407c88291096120c00b83790772003447f8d17220651943f387e905b208fcaf39476801b004c3e2813b001a482c17685fb1996190408982490169005e01f8a9302a2005c24183ff007e004c2bc80450ec604a404e8cc5023a1bdc0b08177024a2dd45b580a5169a2c246838a330fe634243a5836113750496092807b05fe066e1498b0482ef004c662809d163a2c64586906115ea2c3c58a893b158e225c5198ae70f3e0d120b0c00707fe00fc2418017008a04a408e86f7002602740b0869b0d3a04ec347906101920c8c8d0812482c30ffc01f8483002e0114094811d0dee004c66280bf05ce0494355807b160a2a8c244411d8026331404e85bb06be))))) (q (q (q (ReplayFast.packedGroup 6 0x379c5638ad3074a4aa457389f0817f295c5858b270cb619ac03d900f15ce24d2050c63d259900ce003800b000a038c05f8033014206fc3c6889b031506fe003889b198a134400281bf07662c2c5938b210cb601ec0fe41bf998a13445568ab3155e2ae432d81be83fb2b9c11240bf800e038c13e801d0016212c08986f5032a59540fe8131017d07f604e8cc5162e2dc45b28b39168e2ca4a63840b1bb6196c10785f915462b9c44e8d1b15d60e04188836907d502fe04e86f7017e2d345b58b3f0de6141ca93873319ee2fc48ba88f0817f027466281411bce02fc5a28b371546080a05fcde7013a1ccc8078a2b017e10dc205909103fa080c44f8a7109ca06ac10283ec84071bdc44e850283fb3bac662809d166206fe573889d044905060fe8b1e81c7001c44d8007000a002c00e86bb006606fc00380050016007435d80a10066212c0718203181e05043204203800a07941d995a11559079632b8aae81c7001c00286bb0066185c13e86f703ca303c07187ed03fa0ecc4518de7155a1ccc272820f212210dc2058a710e1e081442e81ab07d907f65858b270e662f8c107865b1a121c3c112893709ea0024101908503561da20f2c0070d76038c15941bf8f1a062e55c83b3164d05061d98b0b02822c9a050c46f165d00ce55d83b316510076002800b00660c7400e80a082132b246ce8ad08143001496687eb013f1acc592401d800e00145538711064e245400e8d9f1c8e48b2019c007001600cc5bd818b113606fa019c0070142002c44d8005013e59540fc80330766042455b409f981e573c09d9501284254e43ff87fd1882124404f82108143002c15080a1031606540dfc4cd2b9d062e003800b2b9e5404407813b198a1ccc3ff87fd092228ac108809f16861d540bc40a180160014050819500660ecc6da8aac8143001c00581f9064e2454080824d08fa18d40df8a950a5d01ae6fa8ed91105002e003884b000a01ac05081e50016062c7a9400b800a0284005816b03ca01ac4258195257e13446078641076a2b545698141158d002e0f2806b0226002c0b9c84b0261002e0f2806b001617ec0f980a111fe00141d08cd3032a00e435381fd16e2288c58e8b4d16d61ccc31e81d3040e084c2c088c5081a05ca109c00703e619fc06c828b1de9081e0f988ff19a61a9c3ff87fd02e507f601c819503e623fc66986a7000a383c1d087f103f6163c6c08c5683f7001c97a8d930cfe3ca406c8ddd132e0dda0f2c007014201ac00588ff000a0e840f28f53247204ac0f9805503df005c74b84bb25ea10bc2ca85ed17a9005e003834f06aa046c29c80170eb2139a0f2c00501420e84005815902d601ac008825883532b4c1da8ab88023001c0ac81ff11fe0d3c1aa811b0a7201dc2c282c5094e003c2b680110442036c9394159800e345c47f81f31c7a046c396869b0a724bd41aa8a5482371b4445540a1800e01ac00580051136056408d81a917ea0794a0e80a10f1a0bbc60781408353001c08d815900d6212c0c5c113025604c604e89c4823705641ab800b11fe00141d0818b17ea06a409885ef0fa2046a0f2cabb075a2c0a0edc00725ea280ca9f941f065622e2098c0070016062c0d4815911fe014c2a288c5080a04c4a9f41a9800e0d5c47f87f10cce014c2a2822d0daa07ba0c5c00702b201ac00588ff000a0e84095853f023e108c97a869b0bda139c36a84c109010566003889b00160d5c123827102b20294418415980160d5c00283a111fe0baa08dc8c5080a046a035c007001623fc00283a100d605647a99239025619940f98055028f051c07f8cd9069e12f425d92f5085e16548834159800e01ac00588ff000a0e8468b84ab02d605640ca818703f6383c3f8824710fa0d3c416819a830f001c25580510cc20be499e8cb5030e156c2cc92f50cfe0cccada4187800e198417c933d0956014465a88ff2b0a333c0b18f2920e6364c2758a7e82d72b6c1da8ac082b3081c707411b910a1c1c25a406b800e002c42580050742226c035811b01ce2fd42fd815926ba011430680290c820eb47a08b0312922c020acc8ff1b82199c4098c571dca1a9c21781932b09039e003866503e614fc08f80e7038e120497a85ed250a441a08dc06b001600141d086cf01ce046c029822d1c1e2fd2098c18b03d61204195849e8237001c36780e711fe236c17c95850cce494c943853881cf001c203811e80d7001c44d8357001623fc00283a1048e25f412f845f0fc201ac5b88b6b014a443205cc00711fe1c7c3ec406b84e2002e4258131001602e40ca8007000a48e47a9812b035202dc328806b181e0eac0b48b008173001c0058131109609f444d80b9025659540358b3f181e2dc458e8b09169a2dac2838d0906c21ccc3b98895117e34cc12a8bac80d7001c5bd812b2caa044c0358b5d16b62bfc6188b43166a270c2488a3f0b66140a05cc00501ce2ab41d68af480d7001c05b808916f6120c00281130256595460780471a1219ac8d1835b09c626241c683b709e20d842238d60808f0014a5d8b0f030e2c34842837d1cb1002e09884830016011c0ca806a80eb1b8c16983b513dd01ae5bd92bf181e01ac4298e9905a61bf45b88b4d16d6161c39980b880d72d6c5898f410491011e003800b0262226c0238b7114462d8c5a68b6b0e66046c05c4047800e) (ReplayFast.packedGroup 6 0x2c00295ab28fa01d407b80950ca6009c05bc0dd181e342407e80b71bf903f606e8b6d16ca28cc27287f3018f1d4446240b7816e2e7c55284471a1219ac8f689270e66403c0d78335126d02566c38b3e808f001c44d800d04fa002c00295ab008e3c4432b8095005e009e2fc80dd15ce02bc5b88b6b16ea30fc3998f73117e2bac01340af81ba303c551807b09122db40578b66812b117c0b1819b012a1f84ade80dd181e361c04c80b78bf61c0492e8b668133001c3ec857b0d3a1a6c0a9852e808f001c1bc827d0906044c07b84ab076e00bc4c68cc3008e02165b88b6b167e22c45ba4047954601ec04284890cd62db2006c0071136120c023800d001616ec1af80bb016e2a92006c047001600140068091a83a1f4c53c403b8dc60eb4104400d800e002c063800d008e26642dd8483024a01b404885750fce204c01d406d800e4bd427d80410aaa02640368197031a494417e40c7800e011c006800b09062664092813c808f001c006800b0b76226c993934f085e42147728813008e02de53587d3279d011e99c9376801b001c0058005001a011c44d8075a8fa0eb47884047800e226c00585bb090615440d8801d8d6600ba006c007001616ec241811301ee003400e80bb151602dc2238046803b001c44d80070c2e003400580f72c4a044c2dd95ab0aa251f422390850d6e1ae460792311dca0a948f6400d800e226c006800b0b7605842a8400d800e002c07b84830f8a0494063400b800a01d400e800b0d6a00cc00680fd170e046403c92e902e64214353818e81fb00145c38303023101e600381f51db20b92006c005003a01d4019800b08861e5403c8005170e046400283a11052001c3de8f311bc6035400693fb1d6e3b841bb400d8f7a03f4006887c81fb0f9c2f84079800a2e1c08c896b0f0a291203ac00700ea007400280791ea604ac07e81f311fe015491c8113074205cc0f740fd80f20074002865100ea120c051c2a3247202ec1d58e6e80f3001c03a801d001600141d087bd06ae028c47f80d700f2014c2a28885110e29d40ed859d03d60e7c8834079942a01e416040d7800e23fc1ab87bd01ee14fc08f92f50bda3adc9638a75038e139a051c00b000a007405180d717ea383c3f882f681af007403a800b014600141d084c7000e0d5c3de82f71db203640f690db0286490443740a3800e002c03a801d000a0e84095848b10521ef405182c9000e0d5c3de871525ea028479f8bf70a8e0a6c440837701ae3b62051c00706ae1ef438a92f5032a3fec09a9623057a2a64007807703c6305c05185170fd213e443885608147157c4388966813f37ec0034075800e007400283a1013e3d4c91c812b00aa01d447f81f30cca051a03ac195000e001400e809f05463d4c095805500160e8408992390ca2120c3b1884b133205c403a86a70d721adc6428165105209dc10684310afa15d4182800f03ce03fc09f80d906ea3b6411787e8813f001c00587bd06ae027c05188ff04ba014c2a28a188147001404f800b074202843de814100a604d41b98cb3001e028c3ef88a681470dcc11885a30c620934291932523de070487f409f8016007400283a101ce027a050c00704c61c9204fc00706ae03dc3de8569027500760038005003a0e8400580a11c36027c5538113022201540b98829028a477405181e901fa07841cd8ef51db209bc33680d4828b1b4410d4111800e0e843dd866f05b5027e0508005003a0e840058e1b259a0c7408483b1013d0286003801d001600141d080a1154e041e7cb83271b3e391c0808c270391028600382c7264e31740ae8d9f23290076003889b001600141d0801d00264d2c050816b08a223bc01f40a1801600141d0801d00264d2c05081a9055633140ea8173035a0112050c00b000a0e8400e8013022611440b9815880f310144624013800e1a5c41985250dae351c0888013020e15ac6c9401d8016001400e934b00f205ac22881950fe901e60ca800b003a4d2c5bd8483000a01e4125807503a901e6005801d16f6212c00283a102261144662864100f24214353934b08a20154263886110660284af3820c8143001c35389411e1e2184050814520aa3afc2bb852e8143001c35380d5280214842bb856b0d4a2a1203cc007000a0e84430842f290a306c13790550a4215dc26a950902510076005884b000a007448180a114462c7456d816b076a040432080788143002c00e800509060e840508527049605041b9807502f210bc99c8e87210905e60038611290a306c11f826f020d05067e3800a8143001c7cb8f0f014e040421790850d4e4c7a00ec7bd26d20d5c4b9400b800e0014005801d0d6a00cc050889b000a03ec0a083a715ea2c0c4fb8afb1602566c399817882832c2c5948b2715ee1ccc1b084da81f7040c1d381168143001c44d80050142038c974884b01f60e9c57a8b0313ee190495487f1047903ee003800501422e1c08c80e30cca09f4974884b13fe2ca4593878d0c82050415c87d101f62362071c119170e02fc2a983a704c102fe00382b90fa2162a050c617032a001448680a1074e5362050c00525d22c2c4ff8b29164e2c9457b908511761adc152403391ca2cba00ec00b000a0e8400e8033154e0c7411492cd0142001c44d800501c6330c05f40e395aa0ec459440bf800a295c05f83b1157e)) (q (ReplayFast.packedGroup 6 0x19c5b58b6714660fdc09d87f10de205540c1809b129d019e003803f0082180c00280491a9604ac03d802d00ce01fa016c02d1435019e241806680df13941288733207a390c532850100dd01fe3e98b3a80f7001c0028041007e352c095827900aa07cc1e78637013a194c0a486870d9e025470687cd01160b7a024c007007e01040028483022616ec232807f02562664024809100f6023a048c00507c6284c5ad8b671c1e17641fb8a3303021c12047c00709060014047815102a9023e3018c0f00cd01260248b3a80ff001c1e7841708ae12d4257957a8083001c00280f7007e105c241811300820ffc22e807b11ee115203dc00507c61f1409d80eb0fa61fe43fd8a1303710106003803f01ee120c089807b008203ac03f80858bf600141f187d30c1a2dac5098b3709c206e43fd8e0e80ff001c00280f7007e18dc04e8653012a2c6c3e686068083001c07b803f000a01ec04786f70af209f4241811300820c0404a8c0f012200bc2fc808514de2b9c2e790d701fa141ca9380e11b9251f4041836d00fe0622048c007079e105c33286cf010e08d41a88a77057e04b4317408f800e001407b803f0ca6010404a407b800e00fc07b800509061f1403d804117d20b8a03dc007000a120c07b803f0af21f142dd827d012a154400e8c0f1c1e131445d91f307ee51f402f87f312c63b9c5b2405f949a00141f18b6d00be020c1ad4041800e105c020815480cf0fdc09d82ed000a0f8c3fe84e50229011600385fb000a105c26e8104807f001c002804501ea212c1e784170226019c02a807b007e07cc47f8a5520e212dc22d8cd9198a190400b407b800e001420b87c5013a07cc47f823720e203fc66c4067800e001402280f5079e105c09584571ad211440608e8d1db249cc8ed812e808b001c00283cf082e044c07b811f008a011e0038357082e308422e88f5295101163e2803f909609cc0038005082e20e401d8ba10fea10bc1f990848077001c20b8a36804f330c3204005800e226c002400b81c603ea002c0471526001c44d8005007e009c0d4800b006e00ea013c007113600fc0058005008a1bbc02380270fa6584a022c00b0226120c023820100cd00fe003889b000a011401f941d00161f4c01b8a78808b001c44d800701ee011c08984830016011468c806780160ffc3e2835f01d604ec3e987f90ff601645098b370bb236846848282808b001c07b8047007e002c296800b07fe0a9c02287c502761f4c3fc87fb00b22d945808a13166e095c0a785730e7248847ee4047806e002a01fc0071136001c01f800b171a06dc1ff8435012500fe003800b000a31dc5c6837904fa120c1ff811301ee04041db898b13f20a5c5bd8cc500ce061409d8d0707ee1fe420782b0801b041c003400b800e226c006800b15250036003889b0019009e58283ab15ad0036006800b000a009c0d4803b8fa62af41da8ad6804f001c01386f7001600342418005022600fc3289239025600ec023809d075627dc5828af915f6410c0ad403b800e002c006803f025609e402a8005074200ec01381f30cca1c0c11b814905be03fc03d808b800e003caf295ef04da0dc4259407b84f214940cf877c807f002c173803b000a0e8443085a1004e12ac089800b0116331401f830f00f6190201fc03f0075022e01384ab0016030c31e88ca80f7022c244403b800e009c37b800d00160014ad5803b005e12ac740923928fa361c1d580b68077180c66185f90c7a00ec5b88adb16d62dd468488b1187e1ccc66887f305122fc4471885a8077342405740278016003424180050b7600ec7a9856f004e049401fcdc5025100ee002803b0906002c1af800d16f6028c1d0801d10c204942bd8129107a455ca6688c5080a025a00ec5bb003a154201dc0070226002c1af84650b7600342418005074200fc13c87c500f60a8c01d8171190a1a9c0b28813011e48c43bf8c4f03661fa497a881105f60c7c625842a811f16ec301816923d901ee005803f001a09e42dd8603000a0e847cb842f210a3b94353881300f64ce43be407b800e002c2dd800507423e5c2178ee5246224048f6403f800e10a40954027ab2a0ed413f400d8016001401f800d032a0242006c007001a1bdc13e8483022603dc0ca8027013a002c002857906be011c5a68b6b0de62cfc0528b7515ce1fcc86b80c6808f02746628579008e341c87387011466342416882b1131a0edc2238aa5106e249c5988b45035613943f987511541011e2bc8b3b16ce1394107865b1a120dba013c0071136002c1738007001603dc2bc8027001a0d7c03d802d0e02011a03dc00b00f6044c013800d14361904023c6cf008d01ee003800b004e21cc07b806d8ca601263e98b36808f001c07b823900d900fe00380271136011c293802303be00fc0038047000a0e84013800b001a149c011889b03be04349938461269e40dc0568cc506be0384217808f210a1a9c024870101310126662857916762d9c9ee8b490cb6083c5758d0909fe25a2023c007004e023c2d09327085e09a444d8379001a09f42418005022603dc25583b71312262c4c689250092002c2bc809d198a0d7c0238b4d16d62cfc5ba8ae7041e341c15840478af2027477288130f0e13f402390e706b601ec59890171689011e2bc8b3b202e2d9a013c195000e011c00686f704fa) (ReplayFast.packedGroup 6 0x22ec202813b149a1fc407e947d014e054c04a8275042e00aa07ec113074e10f477282dd05290256045827d0016037400c83ff0b7a467c1fb841303f23e5c0a98095085e093407e8ee502b647b2005c0370015001e4a0800682b7240400340f181e2001a0aac155000d054e1938006829f397c003414d8a8a001a0a4d485000d051e68b8006828b352c003414394ee001a0a0d1a9000d04d629b800682632954003412fa4e6001a096d3f9000d04ae5d0800681ab03540034125922a001a08fd385000d045eb118006822b07d400341119a46001a086d2f5000d04269938006814f029c0034107a4aa001a081cd69000d03ee60b800681ef0ee400340f58846001a06cc0d9000d03ce1bb800681c7107400340c7882e001a05bc235000d02be1158006815b0f34003409d8776001a04dc3bd000d022e1e9800680df0f3c003406186ea001a01eca7104d6383c8f082ed0bf6332c00283e3087e525462082668017065400580191096044c002808b00c208ec04e803d14462dac56d8b2f167e2c2453886530c82083c000806f0d3a2dc476c8829108d00f600c800b00c208ec04e808b1096044c00280ad07ee04ec20287f105da026c414828d07fa00f432181308137044c0578c0f013502be11982728137006408982730aa654d4135809a815b001404bc09707ed0276030808b0016212c056809d16d62cfc2fd925c813b015408980b704e6001c1de8637013a33ac0538101064e02ba05bc007077a001405b86650e223e5c080832708ea058c3198a9517b62f7a057c26f1fd62972030c08b001600644258113000a0f8c29880af00c2031c5118b6b165e19042fd863d228604ec53880a50ffa27c45b8872305e2269439989570b52225426480bc818f0064298884b05c202fe0038019170e044c95f80b70276185c60780bf164e2b4c5b28b0125e609ac0418c41087a460468f832d06ca03ca05fc019170e0fdc17681130ffa02fc135841313e20894490949515aa1ddc02590111dc902fe176800507c62ca457b886b0bf6020c620852b030605f4361861327ce0a741d24061815e022c005884b0226001403080bf016e2d34511863d0c8102de00c8113198a02dc32040bf800e0ef40538f97020211d412140b7a57e045ca7c8cc502760fdc20982ed04d6379c11287531e662d12057c0070116001441c80010d3614e492a94f0812f101441c80970003000400340ad800a022c41c85350da22872052c7f113d9000641c800080c301840034097849e1002045c84b0226022c04b87c504e5028e57f843d1069025e005808b047600644258097010a212c005808b047600fc04bc0190226025c5b5408b80160064425811301162dac310809795b62cbc18e8b631476288c6fb813b22860fdc53889f1055a24844da83410e92087c733408b8032110c005884b0116025c05187bb029a04ea051c01902264afc09d83f705da303c44480930c8225b436188f916ba026e2098224812f001c4258005012e01863dd8060812f044c1398007077a00145408b7a8117006403cc03f01090186148846b270901260848acc806709ec592400b8066212c089804900c2002c5118349167d002e4258113001659542fd849b06060272005c84b022609cc03c827d1096006404e800b0aa60c0c1199535181e258203cc0071096044c35d813080c30124019884b0226013c3e8866f0bde158426b806100f2288c320942d017e2d32030c7d10bde19bc027856109ae018485840798fa217bc337804f0ac20ae42678cdf00f2212c0898299000e1f441e9804f2c4607d403b85ef0cde15842cd82b9099e01e437a8019017e03ec08b8f3502061414394843d1102072c19784928093012401987c51096044c13940498066212c089808b0092288c6fb86408093212c024409396b61ab4548408f8f1a023c5ae86ad1221012600c827d022609cc47c8b7b121a193c5078b5b12d60122047c8f9121a193c5078048811700cc00c884b02260a840fc89c480670014019807f800e446c41c8539000300040a5857514810056367801480c301e405f88ec80670064089803300fe1f1404280a516d62cbc5b18b3f0f462824082841300c10216002807b00db001c41c806c80f7001441c830b0802114c1fe842f188a11fc772852f0386204c03d407f800e00cc03f803f16d62f743fa89091c2501fe00383d30f121c84b2a4041800e08ac649403f800a20e46de80408067001400c884b022614c401f807f14462dac5848b2f1bee2d8c019813b14e2450c1fb87fd13e20b2c2028839129626d448583fd1b76296421781d10bf217fc879407f807e1f4400c844300cf001c002883900da001441c80670802114c1fe8c4508fe14bc0e187e500f715f43f1809f108d01b616b8c3524aa20143af404992c22d7201fc0190fa207e415082c70d16012401f88551c2500fe2218005107200fc033c007000a49542f58005107220142ba887d2a9214ba024c113181e01045a68b6b0de604ec57387ff14b235047b982cb01664a22020c30b000a20e401fc3fd085e11ac842800f0d4e287200cc0071136001401f80410092001c1e7841707fe308422e91a9132e12bc1bb84b301b2079c00c4049800e00fc02080050906044c0248d4b0256019c075806d0109019e0038041000a01246a5803f0c06120c1f1807b005a))) (q (q (ReplayFast.packedGroup 6 0xfdc17685fb004e42c4538858900c60bc407289b112ae296426f804d8ace02f2025c005013a3d9c23a800b0ade1f8415940039096001400d827d001620e403f806d0ade303c00e811900f62dac5b88ac1165e2d8c58491430e66563453883f703b20b2c1688405121626041fe8003085e123a00ec09d08ea36f451a800e80370014012800b003613442418027009600740a5811b0a72026411180c0804f009c09d404b800a002c26880c710720b0c9a6812b0d4e0472016c0fb06ae266c0f88ed9140d006e00d813a804b116416a81408037120c00587f10036009c32b80251e21009e2fd800507c60fdc30682ed005216240dc40258ade199c159401b800a1fc4013801b090609f400583e3007655f4788947d00ea195c607808700b200943bc8a7d0fa60fdc3fc92ad074602443788923009a46aa013c0c7016e0d4476140258cae01643bc805f07ed006e05680c708ea044445b84570206406c9a68f67137e006c2cc88a48033002c5978aaf164228b400c401f801619e45a38a1f16e10066005800507c62cbc5578b2716422ca462084910c96155a005c13b032a0094002800b009e007c01387f3005a553c30087fb0ff21fc400c957d14262c9c41d89e7033203ac217863d006201f4527402d832a009404686bd005a012c01387f311f62c02046c0270fe6013caa7408b968a1af4548404b803e002c0218d3d032a001400f80d1004e1fcc012804f168a067c35e81ce805b009c3fc804f003200141f18b2109520fda013c08d004b04ec054808b009e009400c804b005a33145c3800507fe007c37b81130fe21fe43fd8027165e055c538833d019e28a41788107033a05b44ae83fd03ba37ca013c019009e00b405487fb198a02ac31e8ae7004e04e2055c7f101520064012804f005a007c37b800516422bec21e8ab51452067449340a981161cf4027800b0032012c0168cc5170e0ffc5ba8b2b160a4a6c5a4813b1e661232045c0a90276013c0058019198a0ffcabe87f30ff6022a054c04f00160064025802d198a2e1c1ff8b7516562b5c582929b16924f740618b6702763ccc2e7929314e24b241a28a65070100b6002801f01a200b2025c13b032a0ffc0278019001655f402587f30ff6284c045cb27168a18f45388ab50271012e002800b003e0654080819d07fe55f4012804b009e1bdc00c81131656286c582929b0cf62d249ee887316ce29c43ff89f11bde256c0ee8ca51dc9012e00f8005021211ac016c1010275007e016801f027500b6005819501b9009e55a92ad15ed007e0ca87f1000a022c013801f013602a4236811f1e02277c8ed401f804e2324055808b009e00640058113170e00b405f87f30ff64fdc5938b4516022d945698601042a35b4128801f00960a3c1b1892112ca089a05fc02d16ce2cac56b8b6d160a2d2409b87ff0ffa1e04523873304a2274c3b985b10a1220942f4830d062e46741654027804e02ae027801900160ffc017957d0c7a330c2fc919f154629c455f80a70ff62ad46f740a796ce2db43ff89168117013c00c808b014e0ffc662808d0fe62c9c5a28b010ba62d92046c04f0016044c04640a78116002c012804f0dee0064089802f28fa55f4661919f087a0e9c53890851e6622347729293055a0bc43fb895d1401022e0128005009e022c013846d13ca03c498a80d1001d009e005804f022600bcabe86bd0c7a009c3f9951316c9022e045804f004a002c00283ff005e18f4076869b0a72350408380c90285013e0ca813b009e033401280050fe2279c45e80ea809f04ec00580a7019a0094332800501d614c402780ab07ee101417680bf2afa1b649238126817f002c06e8019005a467c05f826b0826034a027c0cd01d61fc40128665000a03f436c804e81d7002c2fd811301d61fcc3fc87fb142608cc03e83f6809f022c027815f13be21047808d43036a370a07ec00b2afa033400580a728fa00143f880dd004a0064089919f087a29c41fb82ed005a2a341358ee50d4e204c4ef80fd01d6034e95680d281fb19940af40a7804a001404d80a71f2e11d43228a6c819b001400c8025012b04ec015c3ff0fe2021c16780e3005500960ca813b0016016400580cd004a2dec04a8019022606143e983071601009609d80cd012a009400c800b087200143f88059061216f407e896b1bda204c3f48c4f200d03f606686ad012a0064005811301d61f4c54840cd832a04ec005801907fe16f400280250fe2016408089e7033a05b406688a50dca03fc63d95f30a5e068c2ba81070d4a30d417e40cd96f6025400c80331b3a293407e8afa812b0654012809502a617ec0058019000a10e406685bd02760fdc654805882a7001401280d1003202540058439019a16f470781018fe228a2068c46b023d025604d8019001600140538f97020211d47f5842f08da18d484485bc80fb044c307818300c60b2c4d8894313fa0342012c195012a00945bd800b198a04ec03e8058812b0ffc0ca8094819b11b470f8db3023e38a204ac00b003216f40128551005e36748cf407d801600141f183311d322c4403e83f70d5218040be895705da121c2c182f0804b065400c800b0872001404a83090016006408985bd0aa2467c356864f019a42148568185117604ec012843f0ff6034a04ac00b0c2e006400283ff0b7a15448cf864f07ee) (ReplayFast.packedGroup 6 0x19f2009c0050002002c02085270c0608ec7e386210aba00ac00e801f005100160ca8019002600042bc8041000a00c40ba80c71db6087200cc195002600042bc80410016008c33b8527003200840138e0f21621d1404586dd0125009e00580410a4e008c002803d002604f401f80270d4e26ac34d85390276041c01682cf016e1fc4a2a8d6e804f23ecadd402180ba2daa00cc00b004e0102009c195006e004c010800b0082149c4258001020a2f7400c8fc701f2012c725801d13c242c200cc84b00821d8c0058527143e00645598e4b003a011a009c02100260102010c04d00420104000800511ce011443c4021801602b4002804100a63fec0508021018e00ec41c82f7058604ac2008ed92a121f8c0878a8309aa027a026c00500820084063800b0a4e0b04014884b008204147e3801f80821d8c0bf801e805300a4020404b8002002c55c87a31561011e00583d501462d8a020c1950002037401b804700021ee406e804f0082007600594110002001404b864121624784707801d0b121d1464f40418016011ca08804f00021ee41fb813b00820bb44758f331a9e2b9c3a280e4808f0004025878d00990106027804100024afc13e87b92caa03743c4844302761fc40238067011e024a023c0010f12001404e84751ece37d4630800e80830004b2a92bf01ba00140208655008d013e0bd80008083120c00092bf01ba002c00283e3003615bc02088eb1a9e0fdc09d858909510106005800500024afc06e801b0ade120c01d85fb199642c409d8745016900060ca8000807f002ca088f9100662ad44c28071159e0ebc0eb80ee805b041c1fe83fb02ce0daa00ec5fb0e85006e47f8025018e02b4016400180160004293801b003a0ffa017c1910ee1006e00580010a4e007409d801b005e002c01f83df000200143f8810113ce05b41fb84051ade3b6c61a82cf135604bc2978197108900fe09d8005000204040b6846b06160ff2017c029000100ae00280c7001603dc70b401b80160004293801d02760014000803d005e006c01587f10202279c0b683f7080a35bc76d83fd059e26ac29781c30a7215d42be809f0d4900f60578414805709a4002809d021211ac0119335033e43bc14f40278a4e120c01380298052001200dc01b001600bc0008527003a00040058627027600040058005005604041b9816d0dca0fdc317840503860ff2017c005001600042938483004e00a60a8815480370004002809d04d23d9c23a82528033002c5978aaf15ee28b45904013820a2f740424009818e0a344ef8080800703dc00940018006000400483fe800700dc000c00b00023c4400186570039000e000800b1e22000c017864b0031000e00580011e2200140018657181e00a45538095003500a60008003181e00141fb813b0fe200f40148086807b002c09d957d05da001406384831e22195c232855116461de4262947d00be1f4c956893301de2d9422287428037006c0058f110aa216f40ec8af1075e379c55a8b6c805309940604001801600a4268801d000a20e401e8001008214e201ec03d0006002c5538c0f0052134403c8adb16d62dc45608b63165e2d349e991a114e21ccc31c9441024229cc26f80b3077d00f60028839001600a40018483018e0094161934d02561a9c08d842f210a02ec56d8b7115822d3412882f4805300f401f801d00160fdc09d82ed181e0794209804b009a00a4932404d80160902025c00b218100fe0028839007e021c020c0e329e100fe01e80030016303c30b884b0ade01e456d8b6b16e22b045b18b2f22861ccc6cd81d9024229c4482870524ba169402d403d800a00ec01e802504b6002c159801c807b002c2b7801c805309ac112401f8016251c5a186bd16c5000e00183ff006e0026004801d8bf600141f1802707ee18342098411005247bc09d858900c60bc44d88957115a130c14040098016165c32b87d31571000e005800309a2002400c802e8037467c597401995ce17e4607800507c604ec1fb957d11861bc41768abf14de212409c80a7103a3b92004c01b0016000c2688c0f000a212c004807f00da007403d8b630fea1bcc5b58b7115822d345978b0903b20f44603853122863dcc0dd400980161344607800507c600642fd91ef23c2007c3208a710822183409d80cb0b121e84072806305e200242048a591362255c0fb85af0099007600d800b00061344607884b000a01fc01f86f316d62dc45608b4d165e2d8c9e9860f0e86450c7b9925d03421cdc5f882a88007006c005800507c6000c7888657181e007402085fb23de009c8f0813b21621d0c06584112afa162403182f1007a1e844d8895714a600242b388ac8083007400d8003181e04eca3e800b1e22195c002957d0056467c546843d0aa229c435c86b71dca0764053884d0e09007600d800b0006303c7888657000a027423a8f67001e168400e85fb004e478409d90b10e860bb4abe858904d60ab40538ab506b5007604e8f6708ea003c020801d114a059c0b789bf0276166401586a48007185c00d827d0016212c001804b0232303c2fd91e102760bb40278641004e47bc8588a7101961624072842d0596497452c874109be082c4d383630b521dcc581404f8016079432b8ac11572258455d404b8006212c002809d08ea3d9c00785a10096303c00283e30276)) (q (ReplayFast.packedGroup 6 0xc00380350a1a002c90c83f48017000401a8e0f0022149c31b800b0fe21e2c0008005291d002e0008005127d00262b190b0800b04ec000801110521fc4241800511fe276c2b18425000e002c000801110521fc4241800511fe276c2b18007001e00040088483000a285441487f100122e9c47f89db00aa00dc01a800308ee08dc00980ff048a3764a3b837e800b00040028003006e00d423b80070bf6128c356852a80170fd431d90b0800704ec0008003092e00440218bdd00d202942128563002a00340054015800e0044007c52721610036000809b024a146c0064003800200441558563084a000c005c3f50c76353a001c00100220aac21282f3000e000c71884a2800f00040058007092e000404b80188017000449f800780020ffc01a801b000e002c1fa800f069a005402980170962025c00084770752261a00bc8ff00221ef40568357029a045c4428539058a29d200ac00713420042007c00b000e23fc008806f01ae003c02a8017026203d408685ed0d36139c36a806a801f01bc2f7958b00724a1408d400b8002001c008825d05e6006c2b18001001612c400881cd0a4e097421286cf105208342bd857d0aea043400a86930a720d54403899d025a4fb40078717114e236200ac001069a2a2431a84fd0ab1002e008825d039a014c36788ff0f7a02b41ab814d022e221c442853914ea07ac42f40078002002c2b18007002a54ac1fa40158002002c0038373069a0ffc00d8477006a005425883a900761d9c5d340078002128c0058563000e39141fa400780de002c008801500aa20a400e878726a2007c010800703da18a409f4021802220a476c8f430fd215d44cb822e803f004441480d900c203547a182190aea08ba00ec011105201bc00d8c4f0fde1fa42ba8ed9100e043406c8df901e50056005810b0021002e000801b08ee002c1a680151395002e000800500221eec25183ff090600d446f800a803700041ff80350022006c6e281c4803703dc008934b02523b6436980d901ea03ca00acfc7002300dc0084013846e03847ff4011832a000401a834305e61ccc00884970026008c00a84b10f223344ac68c41000a00041fa884924310056000801307ea00d401191850002004400983f5006a008c35e801507c6125c1a18813103e208400d84d1157e0cb44ab80b08037000400983f5006a008c35e8343147a1094008849700d200540d281151db2015a009c0010022125c1a182f3006a008c00984b1000a1ccc3c8958d289a33443a940138002008c009801b002a00441a18001092e0bcc01a801d003e11dc47d86c30d82008200fc661013a36bc7b387e0803b00042fd801d05e5006e00080050022125c1a182f30e6600d4009801f09621e44668944d2b1a008c00d84771abe207c012800111f600d2012c6c3074a29c415840238026025c00a401f8002004c00a8011092e0d0c01a860b08ee025c00f86c30d820004179802181060e94707800514e227c200fc0010c1623ec23b401b813608a200ccdb5174d00560008011291d004e000893f0023000401a83430022004c00a801b003200041fa86bd147a109447f801f08ee00848af834c804300942f780c711fe01bc219958b1336156c2e385bf005e3d0c0398134803f031c07b8457028a55ec9a684b5096e265c06d814e8033004400980150036006400085fb05e600740638a0b004a23fc03795070bce266a00cc0c70636014433082f90bde031c47f802514161cc4007872f0ab614640f880770b3232d200ac001002600441a182f30e6600d45d385fb002a12c400c83f50d7a28f42128021003e1732010c001006a0fd435e834305e61e442fd834d09a2074c010861f0a16513491490bd01d10086000834307ea00d435e82f303a617ec399881f104222541b380e92451007e2f788ff0866562c92480f711fe007c76c819300ca036479480f30b7e29ea00fc0f7037a07ea00cc001002a00442fd801306860bcc39985cd00020bcc2fd80f7030e12ac00e40158002004400988ff068600d40568357002a0fd435e8a3d00320bac2124015802a006200ec001084a0acc6a94019800217ec17987330b9900560008357015a23fc179824712fa117c3f08cf10849004e0008011006a128c00980c712a1004e0008011094600d4356848306862e9c2c98aa50026109400c8113002a0fd41f28a571c0603148d1863f0f8100660008005094615bc169401599760a1a009c0011c620bca008c013012e0004009834305e61ccc01a8ba7002211dc0d380150962006453983f4803300041a18001088e0734543834c802b0004008801306860bcc399801507ea17e42e6401591fe02b409980e70d9e005405c86930afa1b7a008c01301ee05640a381ff11fe04cc76c8123058a01ac1ab80108027000401a84a30026000441c803b025640641fa401380020d0c01a8ba7002611dc00084a3088e468c0448ee510420d6c00082f3201e000400282f31a12196c1564013800a00042518483006a004c005c3e50015004e00980f70032066c794882f029241cc1908176802700041a18013084a00744c783f4803b117c0cd8019905a09da009c001000a128c24180350dd6037c005c5dd098900165f98001832a00140008603006e001400086210aba08ec301804100163f1c2938013003a012401987a5279e) (q (ReplayFast.packedGroup 1 0xc00087d305e5000e001800108cd000e0ca80370002001424b800308ee001c01a800922ba0fd2004c0010022002c0038fc70011002e01b8001000a) (ReplayFast.packedGroup 0 0x32a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464240 : (runProg 6 (evenMask 217) (s2464240,get4 s2464240 0) p2464240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h46 h58 h59 h62 h64 h117 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464240 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2776 u53 53),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z795 1),Z3914,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2076 57)⟩,⟨⟨(R u7 Z296 7),Z2908,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z954,Z3990,Z954,Z954⟩,Z1586,(R (R Z2297 u46 46) u173 173)⟩,⟨⟨Z510,(R Z3311 u126 126),Z510,Z510⟩,⟨(R u70 Z1103 70),Z4070,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3550,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1334,Z1905,(R Z2643 u113 113)⟩⟩,⟨⟨⟨Z35,Z2824,Z35,Z35⟩,⟨Z852,Z3934,Z852,Z852⟩,Z1518,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3089 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z983,Z4010,Z983,Z983⟩,Z1622,(R (R Z2378 u106 106) u126 126)⟩,⟨⟨(R Z548 u140 140),Z3352,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R u71 Z1148 71),Z4092,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,Z2477⟩,⟨⟨(R u7 Z691 7),Z3641,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,Z1958,Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u117 Z2846 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3952,Z896,Z896⟩,Z1544,Z2228⟩,⟨⟨(R u65 Z396 65),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨Z575,Z3413,Z575,Z575⟩,⟨Z1186,Z4123,Z1186,Z1186⟩,Z1828,Z2547⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,(R u71 Z2000 71),Z2682⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2888,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z926,Z3972,Z926,Z926⟩,Z1566,Z2254⟩,⟨⟨Z474,(R (R Z3258 u123 123) u125 125),Z474,Z474⟩,⟨(R u6 Z1067 6),(R Z4050 u26 26),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u42 Z1704 42),Z2419⟩,⟨⟨Z610,Z3475,Z610,Z610⟩,⟨(R u57 Z1229 57),Z4144,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1851,(R Z2590 u113 113)⟩,⟨⟨Z766,Z3898,Z766,Z766⟩,Z1427,Z2038,(R u117 Z2730 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2785 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),Z3920,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z302 71),(R u57 Z2923 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z962,Z3996,Z962,Z962⟩,Z1599,Z2304⟩,⟨⟨Z519,(R Z3316 u126 126),Z519,Z519⟩,⟨(R u7 Z1116 7),Z4076,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2463⟩,⟨⟨(R u70 Z664 70),Z3581,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1924 6),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2833 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3940,Z872,Z872⟩,(R Z1531 u126 126),Z2205⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3093 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z990,(R Z4016 u26 26),Z990,Z990⟩,Z1628,Z2383⟩,⟨⟨(R Z553 u140 140),Z3373,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1155 71),Z4096,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1795,Z2483⟩,⟨⟨(R u7 Z700 7),Z3647,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1383,(R u7 Z1971 7),Z2664⟩⟩,⟨⟨⟨Z162,Z2857,Z162,Z162⟩,⟨Z900,Z3956,Z900,Z900⟩,Z1549,Z2232⟩,⟨⟨Z421,Z3211,Z421,Z421⟩,⟨(R u117 Z1034 117),Z4035,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u1 Z1653 1),Z2404⟩,⟨⟨Z579,Z3422,Z579,Z579⟩,⟨Z1193,Z4128,Z1193,Z1193⟩,Z1833,Z2560⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,Z1410,Z2005,Z2686⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2893,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z933,Z3978,Z933,Z933⟩,Z1571,Z2258⟩,⟨⟨Z481,(R Z3262 u123 123),Z481,Z481⟩,⟨(R u6 Z1074 6),(R Z4055 u26 26),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1716,Z2424⟩,⟨⟨Z618,Z3495,Z618,Z618⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1876 u5 5) u53 53),Z2607⟩,⟨⟨Z772,Z3902,Z772,Z772⟩,Z1434,Z2048,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2805 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z814 u145 145),Z3924,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u62 Z1496 62),(R (R (R u42 Z2141 42) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2927 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z975 u148 148),Z4000,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z526,Z3320,Z526,Z526⟩,⟨(R u7 Z1126 7),Z4081,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1772,Z2469⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1354,(R u70 Z1941 70),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2837,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3944,Z878,Z878⟩,Z1535,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z373 1),(R u62 (R u57 Z3111 57) 62),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z995,Z4020,Z995,Z995⟩,Z1633,Z2387⟩,⟨⟨Z557,Z3380,Z557,Z557⟩,⟨Z1168,Z4103,Z1168,Z1168⟩,Z1799,Z2487⟩,⟨⟨(R u7 Z706 7),Z3670,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u7 Z1977 7),Z2674⟩⟩,⟨⟨⟨Z188,Z2869,Z188,Z188⟩,⟨Z907,Z3962,Z907,Z907⟩,Z1555,(R u42 Z2236 42)⟩,⟨⟨(R Z442 u26 26),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1041,Z4040,Z1041,Z1041⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z592,Z3441,Z592,Z592⟩,⟨Z1200,Z4133,Z1200,Z1200⟩,Z1837,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z749,Z3823,Z749,Z749⟩,Z1414,Z2019,Z2692⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2899,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z942,Z3982,Z942,Z942⟩,Z1576,Z2268⟩,⟨⟨Z495,Z3297,Z495,Z495⟩,⟨(R u70 Z1089 70),(R Z4060 u26 26),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2432⟩,⟨⟨(R Z627 u69 69),Z3505,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,Z1883,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,(R Z1453 u157 157),Z2059,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1509,Z2183⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 (R u121 Z2976 121) 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z979,Z4004,Z979,Z979⟩,Z1616,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z532,Z3325,Z532,Z532⟩,⟨(R u71 Z1139 71),Z4086,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2473⟩,⟨⟨(R u70 Z679 70),Z3613,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1949 70),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,(R Z3948 u26 26),Z886,Z886⟩,Z1539,(R u42 Z2224 42)⟩,⟨⟨(R u1 Z382 1),(R u57 Z3124 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,Z1637,Z2392⟩,⟨⟨Z566,Z3386,Z566,Z566⟩,⟨Z1176,Z4107,Z1176,Z1176⟩,(R Z1824 u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z720 71),Z3696,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R u71 Z1993 71),Z2678⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z2884 u64 64) u184 184),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,Z3966,Z919,Z919⟩,Z1562,Z2240⟩,⟨⟨Z459,Z3245,Z459,Z459⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u42 Z1695 42),Z2414⟩,⟨⟨(R Z602 u5 5),Z3469,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1210,Z4139,Z1210,Z1210⟩,Z1847,(R u122 Z2582 122)⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,Z1420,Z2028,Z2697⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2903,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z949,Z3986,Z949,Z949⟩,Z1582,(R Z2273 u106 106)⟩,⟨⟨Z503,Z3307,Z503,Z503⟩,⟨(R u70 Z1097 70),Z4065,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1744 u106 106),Z2440⟩,⟨⟨(R u6 Z635 6),Z3524,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1322,(R u117 Z1890 117),Z2630⟩,⟨⟨Z789,Z3910,Z789,Z789⟩,Z1468,(R u57 (R u42 Z2067 42) 57),(R u62 Z2767 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u117 Z2780 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3915,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2078 57)⟩,⟨⟨(R u7 Z297 7),Z2909,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z957,Z3991,Z957,Z957⟩,Z1587,(R (R Z2299 u46 46) u173 173)⟩,⟨⟨Z512,(R Z3312 u126 126),Z512,Z512⟩,⟨Z1105,Z4071,Z1105,Z1105⟩,Z1751,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3553,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1336,(R u6 Z1915 6),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2829 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3937,Z858,Z858⟩,Z1519,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 Z3090 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z984,Z4013,Z984,Z984⟩,Z1623,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨(R Z550 u140 140),Z3353,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1150 71),Z4093,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,Z2479⟩,⟨⟨(R u7 Z694 7),Z3642,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1380,(R u7 Z1965 7),Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u117 Z2847 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3953,Z897,Z897⟩,Z1545,Z2229⟩,⟨⟨(R u65 Z399 65),(R (R (R u62 (R Z3182 u46 46) 62) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4032 u26 26),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨Z576,Z3415,Z576,Z576⟩,⟨Z1187,Z4124,Z1187,Z1187⟩,Z1830,Z2551⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,(R u71 Z2002 71),Z2683⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2890,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3973,Z928,Z928⟩,Z1567,Z2255⟩,⟨⟨Z477,(R (R Z3259 u123 123) u125 125),Z477,Z477⟩,⟨(R u6 Z1069 6),(R Z4051 u26 26),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,Z2420⟩,⟨⟨Z612,Z3488,Z612,Z612⟩,⟨(R u57 Z1231 57),Z4146,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,Z2594⟩,⟨⟨Z768,Z3899,Z768,Z768⟩,Z1428,Z2042,(R u117 Z2736 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2786 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),Z3921,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u62 Z1485 62),(R u42 Z2126 42)⟩,⟨⟨(R u71 Z303 71),(R u57 Z2924 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z963,Z3997,Z963,Z963⟩,Z1601,Z2306⟩,⟨⟨Z521,Z3317,Z521,Z521⟩,⟨(R u7 Z1118 7),Z4077,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2464⟩,⟨⟨(R u70 Z667 70),Z3582,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1935 70),Z2648⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2834 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3941,Z873,Z873⟩,(R Z1532 u126 126),Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3094 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z992,Z4017,Z992,Z992⟩,Z1629,Z2384⟩,⟨⟨Z554,Z3375,Z554,Z554⟩,⟨(R u71 Z1156 71),Z4098,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1796,Z2484⟩,⟨⟨(R u7 Z701 7),Z3651,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1384,(R u7 Z1973 7),Z2665⟩⟩,⟨⟨⟨Z163,Z2859,Z163,Z163⟩,⟨Z902,Z3959,Z902,Z902⟩,Z1550,Z2233⟩,⟨⟨(R u42 Z425 42),Z3226,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1035,Z4036,Z1035,Z1035⟩,(R u1 Z1655 1),Z2406⟩,⟨⟨Z580,Z3424,Z580,Z580⟩,⟨Z1194,Z4129,Z1194,Z1194⟩,Z1834,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,Z1411,Z2011,Z2689⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2896,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z935,Z3979,Z935,Z935⟩,Z1572,Z2259⟩,⟨⟨Z484,(R (R Z3263 u123 123) u125 125),Z484,Z484⟩,⟨(R u6 Z1076 6),(R Z4056 u26 26),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2425⟩,⟨⟨Z619,Z3496,Z619,Z619⟩,⟨(R Z1237 u26 26),Z4152,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1879,Z2610⟩,⟨⟨Z775,Z3903,Z775,Z775⟩,(R Z1450 u157 157),Z2049,(R (R u117 Z2750 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3925,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u62 Z1497 62),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2928 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z976 u148 148),Z4001,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨(R u7 Z1127 7),Z4082,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,Z2470⟩,⟨⟨(R u70 Z674 70),Z3606,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1356,(R u70 Z1944 70),Z2652⟩⟩,⟨⟨⟨Z88,Z2838,Z88,Z88⟩,⟨Z880,Z3945,Z880,Z880⟩,Z1536,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z376 1),(R u62 (R u57 Z3112 57) 62),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z996,Z4022,Z996,Z996⟩,Z1634,Z2388⟩,⟨⟨Z558,Z3382,Z558,Z558⟩,⟨Z1170,Z4104,Z1170,Z1170⟩,Z1800,(R u57 Z2490 57)⟩,⟨⟨(R Z709 u143 143),Z3689,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1394,(R u7 Z1978 7),Z2675⟩⟩,⟨⟨⟨Z189,Z2871,Z189,Z189⟩,⟨Z911,Z3963,Z911,Z911⟩,Z1558,(R u42 Z2237 42)⟩,⟨⟨Z448,(R (R (R Z3233 u59 59) u64 64) u191 191),Z448,Z448⟩,⟨(R u117 Z1043 117),Z4041,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨Z596,Z3443,Z596,Z596⟩,⟨Z1202,Z4134,Z1202,Z1202⟩,Z1839,(R u122 Z2578 122)⟩,⟨⟨Z751,Z3824,Z751,Z751⟩,Z1415,Z2022,Z2693⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2900,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z945,(R Z3983 u26 26),Z945,Z945⟩,Z1578,Z2269⟩,⟨⟨Z496,Z3298,Z496,Z496⟩,⟨(R u70 Z1091 70),(R Z4062 u26 26),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1741 u106 106),Z2433⟩,⟨⟨(R Z628 u69 69),Z3506,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u122 Z1313 122),Z4162,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u117 Z1884 117),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z784,(R Z3907 u26 26),Z784,Z784⟩,(R Z1454 u157 157),Z2060,(R u62 Z2764 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3931,Z845,Z845⟩,Z1510,Z2185⟩,⟨⟨Z315,(R u122 (R u121 Z2981 121) 122),Z315,Z315⟩,⟨Z980,Z4007,Z980,Z980⟩,Z1617,Z2357⟩,⟨⟨Z534,Z3327,Z534,Z534⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2474⟩,⟨⟨Z682,Z3632,Z682,Z682⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1950 70),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2843 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,Z3949,Z889,Z889⟩,Z1540,(R u42 Z2225 42)⟩,⟨⟨(R u1 Z383 1),(R u62 Z3167 62),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,Z1638,Z2393⟩,⟨⟨Z568,Z3388,Z568,Z568⟩,⟨Z1178,Z4109,Z1178,Z1178⟩,(R Z1825 u164 164),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z721 71),Z3750,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u71 Z1994 71),Z2679⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2885 u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3967,Z921,Z921⟩,Z1563,Z2241⟩,⟨⟨(R Z469 u106 106),Z3246,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1057,Z4047,Z1057,Z1057⟩,Z1696,Z2415⟩,⟨⟨(R Z605 u5 5),Z3470,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1212,Z4140,Z1212,Z1212⟩,Z1848,(R u122 Z2585 122)⟩,⟨⟨Z760,Z3868,Z760,Z760⟩,Z1423,Z2033,Z2698⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2905,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z950,Z3987,Z950,Z950⟩,Z1583,Z2274⟩,⟨⟨Z504,Z3308,Z504,Z504⟩,⟨(R u70 Z1099 70),Z4067,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1745 u106 106),Z2444⟩,⟨⟨(R u6 Z638 6),Z3545,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1327,(R u117 Z1892 117),Z2639⟩,⟨⟨Z790,Z3911,Z790,Z790⟩,(R (R Z1476 u89 89) u125 125),(R u57 (R u42 Z2070 42) 57),(R u62 Z2768 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2782 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),Z3916,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,(R u57 Z2080 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2910,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z958,Z3992,Z958,Z958⟩,Z1589,(R (R Z2300 u46 46) u173 173)⟩,⟨⟨Z513,(R Z3313 u126 126),Z513,Z513⟩,⟨Z1110,Z4073,Z1110,Z1110⟩,Z1752,(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3557,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1339,(R u6 Z1918 6),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2830 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z866 u26 26),Z3938,(R Z866 u26 26),(R Z866 u26 26)⟩,(R Z1529 u126 126),(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 Z3091 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z986,Z4014,Z986,Z986⟩,Z1624,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨(R Z551 u140 140),Z3357,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1152 71),Z4094,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,Z2480⟩,⟨⟨(R u7 Z695 7),Z3644,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1381,(R u7 Z1967 7),Z2662⟩⟩,⟨⟨⟨Z141,Z2849,Z141,Z141⟩,⟨Z898,Z3954,Z898,Z898⟩,Z1546,Z2230⟩,⟨⟨(R u65 Z405 65),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4033,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1649 1),Z2399⟩,⟨⟨Z577,Z3417,Z577,Z577⟩,⟨Z1189,Z4125,Z1189,Z1189⟩,Z1831,Z2553⟩,⟨⟨(R u71 Z730 71),Z3810,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,(R u71 Z2003 71),Z2684⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2891,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z929,Z3974,Z929,Z929⟩,Z1569,Z2256⟩,⟨⟨Z478,(R (R Z3260 u123 123) u125 125),Z478,Z478⟩,⟨(R u6 Z1071 6),(R Z4053 u26 26),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1707 42),Z2421⟩,⟨⟨Z613,Z3489,Z613,Z613⟩,⟨(R u57 Z1232 57),Z4147,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1857,Z2600⟩,⟨⟨Z769,Z3900,Z769,Z769⟩,Z1429,Z2043,(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2791,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z808 1),Z3922,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u62 Z1490 62),(R (R (R (R u42 Z2138 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2925 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z970,Z3998,Z970,Z970⟩,(R (R Z1609 u64 64) u160 160),Z2311⟩,⟨⟨Z522,Z3318,Z522,Z522⟩,⟨(R u7 Z1120 7),Z4078,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,Z2467⟩,⟨⟨(R u70 Z668 70),Z3586,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1938 70),Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 Z2835 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3942,Z875,Z875⟩,(R Z1533 u126 126),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z368,(R Z3103 u123 123),Z368,Z368⟩,⟨Z993,Z4018,Z993,Z993⟩,Z1630,Z2385⟩,⟨⟨Z555,Z3376,Z555,Z555⟩,⟨Z1158,Z4099,Z1158,Z1158⟩,Z1797,Z2485⟩,⟨⟨(R u7 Z703 7),Z3661,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1385,(R u7 Z1974 7),Z2666⟩⟩,⟨⟨⟨Z164,Z2862,Z164,Z164⟩,⟨Z903,Z3960,Z903,Z903⟩,Z1552,(R u42 Z2234 42)⟩,⟨⟨(R u42 Z428 42),Z3227,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u117 Z1037 117),Z4038,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1661 u161 161),Z2408⟩,⟨⟨Z586,Z3425,Z586,Z586⟩,⟨Z1196,Z4131,Z1196,Z1196⟩,Z1835,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z745,Z3818,Z745,Z745⟩,Z1412,Z2016,Z2690⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2897,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z937,Z3980,Z937,Z937⟩,Z1573,Z2266⟩,⟨⟨Z490,Z3295,Z490,Z490⟩,⟨(R u6 Z1077 6),(R Z4057 u26 26),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2427⟩,⟨⟨Z622,Z3498,Z622,Z622⟩,⟨(R u122 Z1308 122),Z4154,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1880,Z2613⟩,⟨⟨Z777,Z3904,Z777,Z777⟩,(R Z1451 u157 157),Z2051,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1502 u26 26),(R (R (R (R u42 Z2143 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z977 u148 148),Z4002,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨Z528,Z3323,Z528,Z528⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2471⟩,⟨⟨(R u70 Z676 70),Z3610,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1365,(R u70 Z1946 70),Z2653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3946,Z882,Z882⟩,Z1537,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z377 1),(R u57 Z3117 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z998,Z4023,Z998,Z998⟩,Z1635,Z2389⟩,⟨⟨Z560,Z3384,Z560,Z560⟩,⟨Z1172,Z4105,Z1172,Z1172⟩,(R Z1820 u164 164),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z714 71),Z3690,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,(R u71 Z1988 71),Z2676⟩⟩,⟨⟨⟨Z190,(R (R Z2880 u64 64) u184 184),Z190,Z190⟩,⟨Z913,Z3964,Z913,Z913⟩,Z1560,(R u42 Z2238 42)⟩,⟨⟨Z450,(R (R (R Z3234 u59 59) u64 64) u191 191),Z450,Z450⟩,⟨(R u117 Z1045 117),Z4042,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨Z599,Z3445,Z599,Z599⟩,⟨Z1204,Z4136,Z1204,Z1204⟩,Z1842,Z2579⟩,⟨⟨Z752,Z3825,Z752,Z752⟩,Z1417,Z2023,Z2694⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2901,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z947,(R Z3984 u26 26),Z947,Z947⟩,Z1579,(R Z2270 u106 106)⟩,⟨⟨Z500,Z3299,Z500,Z500⟩,⟨(R u70 Z1093 70),Z4063,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1742,Z2434⟩,⟨⟨(R Z630 u69 69),Z3517,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u122 Z1315 122),Z4164,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u117 Z1886 117),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z786,(R Z3908 u26 26),Z786,Z786⟩,Z1456,Z2061,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2815,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z846,Z3932,Z846,Z846⟩,Z1512,Z2188⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u122 (R Z2998 u106 106) 122) u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z4008,Z981,Z981⟩,Z1620,Z2359⟩,⟨⟨Z538,Z3328,Z538,Z538⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1780,Z2475⟩,⟨⟨Z686,Z3633,Z686,Z686⟩,(R Z1373 u123 123),(R u70 Z1951 70),Z2658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2844 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3950,Z892,Z892⟩,Z1541,(R u42 Z2226 42)⟩,⟨⟨(R u1 Z385 1),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,Z1639,Z2394⟩,⟨⟨Z569,Z3390,Z569,Z569⟩,⟨Z1181,Z4110,Z1181,Z1181⟩,Z1826,Z2541⟩,⟨⟨(R u71 Z723 71),Z3752,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u71 Z1997 71),Z2680⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z924,Z3968,Z924,Z924⟩,Z1564,Z2242⟩,⟨⟨(R Z472 u106 106),Z3247,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u6 Z1060 6),(R Z4048 u26 26),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1698 42),Z2416⟩,⟨⟨Z607,Z3472,Z607,Z607⟩,⟨Z1213,Z4141,Z1213,Z1213⟩,Z1849,Z2586⟩,⟨⟨Z761,Z3896,Z761,Z761⟩,Z1425,Z2034,Z2699⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2906,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z951,Z3988,Z951,Z951⟩,Z1584,(R Z2275 u106 106)⟩,⟨⟨Z506,Z3309,Z506,Z506⟩,⟨(R u70 Z1100 70),Z4068,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3546,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1328,(R u117 Z1895 117),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z791,Z3912,Z791,Z791⟩,(R (R Z1477 u89 89) u125 125),(R u57 (R u42 Z2072 42) 57),(R u62 Z2770 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2783 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z3919,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1483,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z301 71),Z2911,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z959,Z3995,Z959,Z959⟩,Z1590,(R (R Z2301 u46 46) u173 173)⟩,⟨⟨Z516,(R Z3314 u126 126),Z516,Z516⟩,⟨(R u7 Z1113 7),Z4074,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2462⟩,⟨⟨(R u70 Z661 70),Z3560,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2832 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z870 u26 26),Z3939,(R Z870 u26 26),(R Z870 u26 26)⟩,(R Z1530 u126 126),Z2201⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 Z3092 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z989,Z4015,Z989,Z989⟩,Z1627,Z2382⟩,⟨⟨(R Z552 u140 140),Z3372,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1153 71),Z4095,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1794,Z2482⟩,⟨⟨(R u7 Z697 7),Z3645,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1382,(R u7 Z1968 7),Z2663⟩⟩,⟨⟨⟨Z161,Z2850,Z161,Z161⟩,⟨Z899,Z3955,Z899,Z899⟩,Z1547,Z2231⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,(R u1 Z1650 1),Z2401⟩,⟨⟨Z578,Z3420,Z578,Z578⟩,⟨Z1191,Z4126,Z1191,Z1191⟩,Z1832,Z2554⟩,⟨⟨(R u71 Z732 71),Z3811,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,(R u71 Z2004 71),Z2685⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2892,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z931,Z3977,Z931,Z931⟩,Z1570,Z2257⟩,⟨⟨Z480,(R Z3261 u125 125),Z480,Z480⟩,⟨(R u6 Z1073 6),(R Z4054 u26 26),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1710 42),Z2422⟩,⟨⟨Z616,Z3491,Z616,Z616⟩,⟨(R u57 Z1234 57),Z4149,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1875 u5 5) u53 53),Z2606⟩,⟨⟨Z771,Z3901,Z771,Z771⟩,Z1431,Z2045,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z809 1),Z3923,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u62 Z1491 62),(R (R (R (R u42 Z2140 42) u46 46) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2926 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z973 u148 148),Z3999,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2317⟩,⟨⟨Z525,Z3319,Z525,Z525⟩,⟨(R u7 Z1124 7),Z4080,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2468⟩,⟨⟨(R u70 Z670 70),Z3598,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1940 70),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2836 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3943,Z876,Z876⟩,Z1534,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z370 1),(R u62 (R u57 Z3106 57) 62),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z994,Z4019,Z994,Z994⟩,Z1632,Z2386⟩,⟨⟨Z556,Z3378,Z556,Z556⟩,⟨Z1163,Z4101,Z1163,Z1163⟩,Z1798,Z2486⟩,⟨⟨(R u7 Z704 7),Z3663,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u7 Z1976 7),Z2667⟩⟩,⟨⟨⟨Z187,Z2863,Z187,Z187⟩,⟨Z905,Z3961,Z905,Z905⟩,Z1553,(R u42 Z2235 42)⟩,⟨⟨(R u42 Z434 42),Z3231,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u117 Z1039 117),Z4039,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨Z590,Z3427,Z590,Z590⟩,⟨Z1198,Z4132,Z1198,Z1198⟩,Z1836,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z746,Z3820,Z746,Z746⟩,Z1413,Z2017,Z2691⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2898,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z939,Z3981,Z939,Z939⟩,Z1575,Z2267⟩,⟨⟨Z493,Z3296,Z493,Z493⟩,⟨(R u70 Z1086 70),(R Z4059 u26 26),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2430⟩,⟨⟨Z625,Z3501,Z625,Z625⟩,⟨(R u122 Z1310 122),Z4155,(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u117 Z1881 117),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z778,Z3905,Z778,Z778⟩,(R Z1452 u157 157),Z2054,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2170⟩,⟨⟨(R u71 Z313 71),(R u122 (R u121 Z2974 121) 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z978,Z4003,Z978,Z978⟩,Z1615,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z529,Z3324,Z529,Z529⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,Z2472⟩,⟨⟨(R u70 Z677 70),Z3611,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1947 70),Z2655⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,(R Z3947 u26 26),Z884,Z884⟩,Z1538,Z2223⟩,⟨⟨(R u1 Z379 1),(R u57 Z3118 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z999,Z4024,Z999,Z999⟩,Z1636,Z2390⟩,⟨⟨Z564,Z3385,Z564,Z564⟩,⟨Z1174,Z4106,Z1174,Z1174⟩,(R Z1823 u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z717 71),Z3691,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1396 u26 26),(R u71 Z1991 71),Z2677⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z2881 u64 64) u184 184),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z916,Z3965,Z916,Z916⟩,Z1561,(R u42 Z2239 42)⟩,⟨⟨Z453,(R (R (R Z3236 u59 59) u64 64) u191 191),Z453,Z453⟩,⟨(R u117 Z1048 117),Z4044,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1693,Z2413⟩,⟨⟨(R Z601 u5 5),Z3446,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1207,Z4137,Z1207,Z1207⟩,Z1846,(R u122 Z2581 122)⟩,⟨⟨Z755,Z3854,Z755,Z755⟩,Z1418,Z2025,Z2695⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2902,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z948,Z3985,Z948,Z948⟩,Z1581,(R Z2272 u106 106)⟩,⟨⟨Z501,Z3300,Z501,Z501⟩,⟨(R u70 Z1095 70),Z4064,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u106 106),Z2435⟩,⟨⟨Z633,Z3522,Z633,Z633⟩,⟨(R Z1316 u89 89),Z4166,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1889,Z2626⟩,⟨⟨Z787,Z3909,Z787,Z787⟩,Z1462,Z2062,Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3933,Z849,Z849⟩,Z1513,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3052,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z982,Z4009,Z982,Z982⟩,Z1621,(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z540,Z3351,Z540,Z540⟩,⟨(R u71 Z1146 71),Z4090,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2476⟩,⟨⟨(R u7 Z688 7),Z3635,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1374 u89 89) u123 123),Z1952,Z2659⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z2845 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z3951,Z894,Z894⟩,Z1543,(R u42 Z2227 42)⟩,⟨⟨(R Z391 u137 137),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,Z1640,Z2395⟩,⟨⟨Z574,Z3412,Z574,Z574⟩,⟨Z1184,Z4112,Z1184,Z1184⟩,Z1827,Z2542⟩,⟨⟨(R u71 Z726 71),Z3753,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u71 Z1999 71),Z2681⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2887,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z925,Z3971,Z925,Z925⟩,Z1565,Z2243⟩,⟨⟨(R Z473 u106 106),Z3257,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u6 Z1065 6),(R Z4049 u26 26),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1701 42),Z2418⟩,⟨⟨Z609,Z3473,Z609,Z609⟩,⟨Z1214,Z4143,Z1214,Z1214⟩,Z1850,(R u122 Z2587 122)⟩,⟨⟨Z763,Z3897,Z763,Z763⟩,Z1426,Z2035,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2907,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z952,Z3989,Z952,Z952⟩,Z1585,Z2276⟩,⟨⟨Z507,Z3310,Z507,Z507⟩,⟨(R u70 Z1102 70),Z4069,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3547,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1333,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z792,Z3913,Z792,Z792⟩,(R Z1478 u125 125),(R u57 (R u42 Z2074 42) 57),(R u62 Z2771 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464240 ok2464240)
