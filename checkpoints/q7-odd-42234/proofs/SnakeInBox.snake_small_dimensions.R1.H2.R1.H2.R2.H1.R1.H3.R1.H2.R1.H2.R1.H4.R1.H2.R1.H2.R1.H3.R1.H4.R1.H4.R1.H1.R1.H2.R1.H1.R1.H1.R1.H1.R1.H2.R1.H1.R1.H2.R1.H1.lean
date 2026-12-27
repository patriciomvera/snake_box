import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2457713 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 1917061) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 385031) (lf 3195179) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 15302008932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 123709622460577)) (node (node (lf 47832446984211) (lf 3211601) (lf 47832446984211) (lf 47832446984211)) (node (lf 1396149973036711958) (lf 109963645616186) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 16040714443) (lf 1639378441399468076)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (node (lf 9298023808194401697948) (lf 138555109113976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122060287959238) (lf 136904835801273))) (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 12214919222) (lf 819750800901554310) (lf 819750800901554310)) (lf 117111747322053) (lf 6510338079)) (node (node (lf 1187857) (lf 3359031) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 14362001432) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 18143619751945) (lf 3490135) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184565) (lf 15436611686) (lf 136902151184565) (lf 136902151184565)) (lf 123709085556937) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 106115691372719) (lf 1117015867454570708) (lf 70926889492541))) (node (node (node (lf 581639) (lf 3408153) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 15301927012) (lf 129204361732267) (lf 129204361732267)) (lf 56630687883331) (lf 1008928926708973774)) (node (node (lf 3422773267) (lf 3211583) (lf 3422773267) (lf 3422773267)) (node (lf 3959873587) (lf 15033172008) (lf 3959873587) (lf 3959873587)) (lf 7315529805) (lf 61029808365639)) (node (node (lf 102814874558611) (lf 3375457) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834533905444192282) (lf 125358553464916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995625029) (lf 17248936169)) (node (node (lf 1335331) (lf 1106053) (lf 1335331) (lf 1335331)) (lf 106115691323553) (lf 999920078253801626) (lf 7449862207))) (node (node (node (lf 368669) (lf 3178789) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 12215001142) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 12987084341976316379168)) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387141674136010772) (lf 15704948788) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5436465227) (lf 15638257893)) (node (node (lf 6241361941) (lf 3424615) (lf 6241361941) (lf 6241361941)) (node (lf 106115557187757) (lf 136354072559706) (lf 106115557187757) (lf 106115557187757)) (lf 118761551593620) (lf 1153052362329948336)) (node (node (lf 29139809902627) (lf 1572997) (lf 29139809902627) (lf 29139809902627)) (lf 5033730115) (lf 68725718556749) (lf 17249050817)))) (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 55531042054213) (lf 9298167940976811344076)) (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1917073) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 9445746397716005126304)) (node (node (lf 84023517546408279781031942) (lf 3342673) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 123157785346106) (lf 105015777091751) (lf 105015777091751)) (lf 8781650092566125297862) (lf 16980484331)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 122060220711062) (lf 136904768684216))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 1572999) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 6376087631)) (node (node (lf 663569) (lf 3506487) (lf 663569) (lf 663569)) (node (lf 16040452263) (lf 15435874328) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 1603336999258325028)) (node (node (lf 1261025489527685128) (lf 3440987) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136352328261812) (lf 116561655005256) (lf 136352328261812) (lf 136352328261812)) (lf 8265082710607389065360) (lf 1648378493358686254)) (node (node (lf 53328528793625) (lf 3506557) (lf 53328528793625) (lf 53328528793625)) (lf 864796144299327662) (lf 1794139) (lf 1711438235534458940))) (node (node (node (lf 1630343) (lf 3522841) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 1917063) (lf 129204361715875) (lf 129204361715875)) (lf 98531217821735768159698950) (lf 1004422578034032798)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 16643981352) (lf 3959840787) (lf 3959840787)) (lf 100344827939109294114947140) (lf 1612349146651181094)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855787295844155546) (lf 138552693194836) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545771588) (lf 17248919785)) (node (node (lf 6644080675) (lf 1187973) (lf 6644080675) (lf 6644080675)) (lf 106115557105825) (lf 68725987057755) (lf 1720445433782452286))) (node (node (node (lf 1286289) (lf 3162407) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 1573009) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 123710025212065)) (node (node (lf 99516339626131) (lf 3424585) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 12886392886) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 15638257865)) (node (node (lf 12684861595) (lf 3178861) (lf 12684861595) (lf 12684861595)) (node (lf 103916399665309) (lf 15705309280) (lf 103916399665309) (lf 103916399665309)) (lf 52232641470487) (lf 811059)) (node (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 5570617411) (lf 105181121531399715726917660) (lf 141303956119745)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 1187975) (lf 56628540137507) (lf 56628540137507)) (lf 97926681115941660810297348) (lf 9298154428528259072156)) (node (node (lf 1695889) (lf 3309873) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 16912621692) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443753096) (lf 6778806339)) (node (node (lf 118209782210711) (lf 3424597) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465954168998) (lf 136351925076026) (lf 104465954168998) (lf 104465954168998)) (lf 12396576851988690042896) (lf 130307900350637)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (lf 4228341807) (lf 123709622509769) (lf 2072795))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 1333088032240467976) (lf 14228185172) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8412670172896167501956) (lf 105784551419033653416149022)) (node (node (lf 1712273) (lf 3440955) (lf 1712273) (lf 1712273)) (node (lf 1369121227842879504) (lf 12080021544) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1053962173398212802) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3244381) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064487963) (lf 125357748158536) (lf 33539064487963) (lf 33539064487963)) (lf 5704933395) (lf 16040911055)) (node (node (lf 106113677910173) (lf 3408255) (lf 106113677910173) (lf 106113677910173)) (lf 860289795624386718) (lf 12765570287955625001034) (lf 16980484317))) (node (node (node (lf 79791760605864921497911300) (lf 3277083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064430763) (lf 16912539772) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538661834773) (lf 12886376500) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 131407277777063)) (node (node (lf 2214830107) (lf 3375461) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860085) (lf 126458199326806) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545656852) (lf 17248919729)) (node (node (lf 3422904355) (lf 1089576) (lf 3422904355) (lf 3422904355)) (lf 7121298999747529801888) (lf 51133398294557) (lf 8658067577))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 14228267092) (lf 12684992683) (lf 12684992683)) (lf 12101424440460528091144) (lf 141302345490641)) (node (node (lf 810733704834072708) (lf 3162443) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101167217803412) (lf 119858981978166) (lf 101167217803412) (lf 101167217803412)) (lf 7449862223) (lf 136904835899593)) (node (node (lf 14832378013) (lf 3342701) (lf 14832378013) (lf 14832378013)) (node (lf 106115557138589) (lf 15705342052) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755446358038) (lf 25233981561)) (node (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97322144410151951708749891) (lf 139103322218715) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 1105960) (lf 100617059360931) (lf 100617059360931)) (lf 125907571876035) (lf 6510338139)) (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 12482723864) (lf 11879702699) (lf 11879702699)) (lf 1486237360290619458) (lf 13060754226330580041762)) (node (node (lf 963870386419851398) (lf 3359063) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104465886920854) (lf 14362869846) (lf 104465886920854) (lf 104465886920854)) (lf 14027448525) (lf 16980484301)) (node (node (lf 10671579287) (lf 3539321) (lf 10671579287) (lf 10671579287)) (lf 11732412989545260630046) (lf 136904298930389) (lf 1794235))) (node (node (node (lf 1105927) (lf 3211543) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833058) (lf 14630838362) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 5570207763) (lf 3195197) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 13422362664) (lf 3691421747) (lf 3691421747)) (lf 6241755211) (lf 127558718357668)) (node (node (lf 10404369013426501156891) (lf 3162463) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11584834534455804051498) (lf 138551887888456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107586627) (lf 1076488969238724782)) (node (node (lf 864779649745649808) (lf 3539327) (lf 864779649745649808) (lf 864779649745649808)) (lf 141300197744829) (lf 12765570287405265141786) (lf 1153060608667254972))) (node (node (node (lf 630801) (lf 3277089) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 1187880) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 12987084341976450695248)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387141674136125476) (lf 119858847760436) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 15906480325) (lf 130857454854310)) (node (node (lf 2214830101) (lf 3506533) (lf 2214830101) (lf 2214830101)) (node (lf 68723570810909) (lf 123159932829786) (lf 68723570810909) (lf 68723570810909)) (lf 121510330671253) (lf 15638077617)) (node (node (lf 11476967587) (lf 12214902838) (lf 11476967587) (lf 11476967587)) (lf 9445602264933327044768) (lf 68725987057749) (lf 17249050873))) (node (node (node (lf 253969) (lf 3457321) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 14630920282) (lf 15906250925) (lf 15906250925)) (lf 114912455614661) (lf 141302345474265)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307680279) (lf 15704965174) (lf 34638307680279) (lf 34638307680279)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100905971885) (lf 136354877866086) (lf 139100905971885) (lf 139100905971885)) (lf 122610110881991) (lf 25233981561)) (node (node (lf 125906229436579) (lf 15301910628) (lf 125906229436579) (lf 125906229436579)) (lf 111063963566275) (lf 121510733455517) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 1026919682631049348) (lf 16643981317) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 55531042021443) (lf 139103322218653)) (node (node (lf 647175) (lf 3244331) (lf 647175) (lf 647175)) (node (lf 1433647) (lf 15435874321) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 9445746397716005191888)) (node (node (lf 47832447049751) (lf 3244369) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396146124410372118) (lf 116560715481146) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 14966972615) (lf 1639370194458083372)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 9298023808194401632412) (lf 122060287959190) (lf 140754200363224))) (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 12482723847) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840344261) (lf 52232909938767)) (node (node (lf 139273) (lf 3408183) (lf 139273) (lf 139273)) (node (lf 12819226795) (lf 14630469656) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 59930162274341)) (node (node (lf 10330320810210796666888) (lf 3539287) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 105565532897460) (lf 1917120) (lf 105565532897460) (lf 105565532897460)) (lf 14027432137) (lf 1957999)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 1117012018962530504) (lf 70926889361469))) (node (node (node (lf 1122439) (lf 3424537) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 15435874311) (lf 102815948431523) (lf 102815948431523)) (lf 56630687948871) (lf 1008928926708973726)) (node (node (lf 5570256915) (lf 3244351) (lf 5570256915) (lf 5570256915)) (node (lf 3691405347) (lf 15301640232) (lf 3691405347) (lf 3691405347)) (lf 6241755205) (lf 61029808365607)) (node (node (lf 120407060603027) (lf 3408225) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341499) (lf 126458065109076) (lf 12819341499) (lf 12819341499)) (lf 51132995624981) (lf 16040927441)) (node (node (lf 2617548835) (lf 139269) (lf 2617548835) (lf 2617548835)) (lf 141300197744817) (lf 1810525) (lf 210015311741022))) (node (node (node (lf 630813) (lf 3195173) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 12482723857) (lf 7315267629) (lf 7315267629)) (lf 8486466154191170060422) (lf 123710025212121)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 136351522422836) (lf 103916265447589) (lf 103916265447589)) (lf 5436465223) (lf 136904835916005)) (node (node (lf 6241624093) (lf 3457383) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187741) (lf 138553095848026) (lf 106115557187741) (lf 106115557187741)) (lf 120960574849172) (lf 1153052362061512880)) (node (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 5570601027) (lf 68725718556701) (lf 141304224555201)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 139271) (lf 30239724216359) (lf 30239724216359)) (lf 55531042086981) (lf 8265136760400524181660)) (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449485359) (lf 16643981329) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 3277139) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 125356808634426) (lf 105015777091735) (lf 105015777091735)) (lf 1712209) (lf 15906726093)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 34638576148527) (lf 123709622509781) (lf 1153058409375531192))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 10920688686960707141640) (lf 13422362631) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412634141899923931268) (lf 6376087583)) (node (node (lf 1187977) (lf 3522871) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 1916952) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 1261025489527668744) (lf 3490139) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1531963) (lf 117661166649416) (lf 1531963) (lf 1531963)) (lf 5839167571) (lf 16040943847)) (node (node (lf 53328528777241) (lf 3539325) (lf 53328528777241) (lf 53328528777241)) (lf 864796144299327646) (lf 52233044189211) (lf 1711438235534327868))) (node (node (node (lf 40134926082057) (lf 3162395) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 16643981319) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 1843297)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 92484965266054652776169490) (lf 16912449576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027432139) (lf 1612345298024710182)) (node (node (lf 981871590655615122) (lf 3195235) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (lf 1531274456545771540) (lf 15906709713)) (node (node (lf 2886000675) (lf 196613) (lf 2886000675) (lf 2886000675)) (lf 141300197728433) (lf 53332555816989) (lf 1720445433782452286))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (node (lf 97318390292645) (lf 13422362641) (lf 97318390292645) (lf 97318390292645)) (lf 40136939708425) (lf 123710025179345)) (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (node (lf 846777897163456660) (lf 109963377180726) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 136904835915977)) (node (node (lf 14832345243) (lf 3195245) (lf 14832345243) (lf 14832345243)) (node (lf 139100906021037) (lf 136354475212896) (lf 139100906021037) (lf 139100906021037)) (lf 47834326425623) (lf 679987)) (node (node (lf 55528894308389) (lf 14362001413) (lf 55528894308389) (lf 55528894308389)) (lf 6644359235) (lf 105181121531399715324264476) (lf 17248821441)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 196615) (lf 56628540203047) (lf 56628540203047)) (lf 97926681115943859833552900) (lf 9298167940976408625308)) (node (node (lf 1302663) (lf 3309875) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 327704) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 6778806307)) (node (node (lf 819742003734659206) (lf 3473749) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465954168982) (lf 138550948364346) (lf 104465954168982) (lf 104465954168982)) (lf 12396644407632502292496) (lf 16980484325)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 136904298930391) (lf 2072763))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 1333091880732508168) (lf 14362001415) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1630279) (lf 123710025195735)) (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 12214255656) (lf 12953460911) (lf 12953460911)) (lf 1679437) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 3277149) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064422427) (lf 126457259802696) (lf 33539064422427) (lf 33539064422427)) (lf 6107619411) (lf 16040911023)) (node (node (lf 123705863954589) (lf 3441023) (lf 123705863954589) (lf 123705863954589)) (lf 106115691421881) (lf 12765570287955625000986) (lf 16980484285))) (node (node (node (lf 79174032212100) (lf 3178785) (lf 79174032212100) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 196625) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 70925010329633)) (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (node (lf 29140480991253) (lf 109963242962996) (lf 29140480991253) (lf 29140480991253)) (lf 14027432133) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860077) (lf 15705227350) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237829) (lf 15906513073)) (node (node (lf 6644129827) (lf 12080021509) (lf 6644129827) (lf 6644129827)) (lf 9445602264933595545776) (lf 68725718605901) (lf 8658067553))) (node (node (node (lf 1679517) (lf 3375401) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 14362001425) (lf 15906218155) (lf 15906218155)) (lf 1477220814650114056) (lf 123710025113761)) (node (node (lf 954848892909928580) (lf 3195211) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366241058964) (lf 123157516910646) (lf 103366241058964) (lf 103366241058964)) (lf 100949364644900102929465414) (lf 16712016073)) (node (node (lf 12684861589) (lf 3162479) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472885) (lf 136354743648356) (lf 139101174472885) (lf 139101174472885)) (lf 1540278906820018198) (lf 25233981561)) (node (node (lf 88255274414894044026257412) (lf 15033171973) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13356277955) (lf 123709890977949) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 12080021511) (lf 127005338427555) (lf 127005338427555)) (lf 117111747289283) (lf 6510338135)) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1572888) (lf 11879702695) (lf 11879702695)) (lf 113813212455107) (lf 1876069)) (node (node (lf 18143619768341) (lf 3408215) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 14631305306) (lf 106115288719541) (lf 106115288719541)) (lf 123709085573321) (lf 16980484269)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 106115691405495) (lf 136903762026697) (lf 138554170359994))) (node (node (node (lf 73735) (lf 3227927) (lf 73735) (lf 73735)) (node (lf 1342097980676988962) (lf 15033171975) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 14227767336) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 129757741613220)) (node (node (lf 87421711769747) (lf 3277151) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584834534455804051482) (lf 117661971955796) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107586579) (lf 17248936173)) (node (node (lf 1008894837821505680) (lf 57349) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115691389105) (lf 14967087323) (lf 8657952863))) (node (node (node (lf 237573) (lf 3326241) (lf 237573) (lf 237573)) (node (lf 4094009387) (lf 12080021521) (lf 4094009387) (lf 4094009387)) (lf 127008023044291) (lf 12987084341976450695200)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387141674136125460) (lf 123157382692916) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 3539301) (lf 4093911069) (lf 4093911069)) (node (lf 11658617006051033448476) (lf 125358956118106) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 120960776315076) (lf 1153052362330144976)) (node (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (lf 9445602263833815416992) (lf 53332555767837) (lf 141304224751841))) (node (node (node (lf 385041) (lf 3506473) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 15033171985) (lf 12684992677) (lf 12684992677)) (lf 119310502125765) (lf 123709890961569)) (node (node (lf 30238650343447) (lf 3457357) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 136351656640566) (lf 30239992635415) (lf 30239992635415)) (lf 16040730831) (lf 1941613)) (node (node (lf 1302559) (lf 3342703) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 138553901154406) (lf 139100905971869) (lf 139100905971869)) (lf 122610110881943) (lf 141303956185305)) (node (node (lf 125906229502117) (lf 15435874309) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 123709890928845) (lf 3260675))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 385055) (lf 3260715) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 15436226662) (lf 3288719403) (lf 3288719403)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 84022336846697872777953286) (lf 3260753) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396149973036613654) (lf 117660227125306) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 16040714439) (lf 1639378441399271468)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 9298010295745849426076) (lf 118761685827734) (lf 140754200363192))) (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981531652230) (lf 12483354682) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 125908377215173) (lf 6376087639)) (node (node (lf 270353) (lf 3424567) (lf 270353) (lf 270353)) (node (lf 16040452267) (lf 15033171992) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 1603340847750594628)) (node (node (lf 1261025489527685140) (lf 3359067) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136351858475188) (lf 16644571256) (lf 136351858475188) (lf 136351858475188)) (lf 15101206733) (lf 7449927759)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 1117015867454570696) (lf 68726792364093))) (node (node (node (lf 1237127) (lf 3473689) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 15436144742) (lf 129204227498147) (lf 129204227498147)) (lf 98530627489893313900199942) (lf 1008928926708908190)) (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691405331) (lf 15435874344) (lf 3691405331) (lf 3691405331)) (lf 7315497029) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 3440993) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325099) (lf 15705210964) (lf 12819325099) (lf 12819325099)) (lf 46734814781461) (lf 17248936145)) (node (node (lf 2885984291) (lf 1187845) (lf 2885984291) (lf 2885984291)) (lf 106115557171377) (lf 53332555817045) (lf 210015311740990))) (node (node (node (lf 630829) (lf 3227941) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 12483436602) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 123710025212113)) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447573) (lf 138550545711156) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 128108608659657)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (node (lf 139101174472891) (lf 125359358771296) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573102740) (lf 1153051262549885104)) (node (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 6644342851) (lf 105180088500219139439820828) (lf 17249018081)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 1187847) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 9298167940976811344028)) (node (node (lf 1302673) (lf 3244337) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 16644186232) (lf 3154468903) (lf 3154468903)) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 118208171532435) (lf 3375445) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 126456320278586) (lf 101717107859607) (lf 101717107859607)) (lf 53331750412361) (lf 15906726061)) (node (node (lf 6375596055) (lf 3375481) (lf 6375596055) (lf 6375596055)) (lf 34638576148511) (lf 119311441764553) (lf 1153058409375531192))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 1333091880732508196) (lf 13422878792) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8412670170696942895236) (lf 6376054863)) (node (node (lf 1319057) (lf 3359035) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651750) (lf 16643981336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053955576194228418) (lf 130307766132933)) (node (node (lf 1269787) (lf 3178845) (lf 1269787) (lf 1269787)) (node (lf 34638710399019) (lf 119860189937736) (lf 34638710399019) (lf 34638710399019)) (lf 6107603027) (lf 16040943823)) (node (node (lf 10625473221738958618640) (lf 3359103) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 864796144299262110) (lf 51133398278171) (lf 1711436585126035516))) (node (node (node (lf 79790579942186610048679940) (lf 3195163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837765199746654370) (lf 16644104312) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 84672462880915) (lf 3359043) (lf 84672462880915) (lf 84672462880915)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 981886983952629915) (lf 3228003) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504365) (lf 123159664394326) (lf 33539064504365) (lf 33539064504365)) (lf 1531270608053633044) (lf 15906709681)) (node (node (lf 3422871587) (lf 1089560) (lf 3422871587) (lf 3422871587)) (lf 106115288670369) (lf 51133398294605) (lf 210014103650366))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 13422960712) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154308) (lf 141302345490649)) (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (node (lf 103366442524836) (lf 116560447045686) (lf 103366442524836) (lf 103366442524836)) (lf 6375989319) (lf 16712016101)) (node (node (lf 10805813397) (lf 3244397) (lf 10805813397) (lf 10805813397)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (lf 52232641372183) (lf 203416228479026)) (node (node (lf 55528894341157) (lf 14362386518) (lf 55528894341157) (lf 55528894341157)) (lf 5570650179) (lf 123709890978005) (lf 1157563659344150720)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1105944) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 112713432342723) (lf 1826911)) (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 12080021528) (lf 7449468967) (lf 7449468967)) (lf 1486230763086635074) (lf 6913024067)) (node (node (lf 963857191810515078) (lf 3490133) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101167352037526) (lf 13423345736) (lf 101167352037526) (lf 101167352037526)) (lf 12396644407632502259728) (lf 15906676941)) (node (node (lf 12819112095) (lf 3473785) (lf 12819112095) (lf 12819112095)) (lf 4228309039) (lf 136903762043081) (lf 1925339))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 1333091880732491784) (lf 14362402902) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 1812111379) (lf 3522875) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 12482723880) (lf 12953460909) (lf 12953460909)) (lf 5436448843) (lf 129757943210180)) (node (node (lf 10404224882845128286226) (lf 3293533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638576115739) (lf 15705112648) (lf 34638576115739) (lf 34638576115739)) (lf 5839151171) (lf 131407411994831)) (node (node (lf 123708011454623) (lf 3473791) (lf 123708011454623) (lf 123708011454623)) (lf 106115691421873) (lf 12765570287955624935450) (lf 16980353213))) (node (node (node (lf 237585) (lf 3211553) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 1187864) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 53332555735073)) (node (node (lf 46731190509587) (lf 3227973) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3424613) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237781) (lf 17248886993)) (node (node (lf 87650737709102135901454371) (lf 12080685108) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9445602264933595545760) (lf 68725718605853) (lf 8658034785))) (node (node (node (lf 1679533) (lf 3408169) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 14362484822) (lf 11879686309) (lf 11879686309)) (lf 1477224663142154248) (lf 141302345490593)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 125356540198966) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 1117020816129425608)) (node (node (lf 14832345237) (lf 3211631) (lf 14832345237) (lf 14832345237)) (node (lf 139101174472877) (lf 138553766936676) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446259734) (lf 25233981561)) (node (node (lf 99517413499043) (lf 15033475168) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 121510733455565) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 12080701492) (lf 127005875298467) (lf 127005875298467)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 13422362648) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 59930162520133)) (node (node (lf 13745439023113) (lf 3424599) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 15033958496) (lf 136901614297269) (lf 136901614297269)) (lf 14027448521) (lf 139104127590605)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 106115691405487) (lf 136904298930377) (lf 2072701))) (node (node (node (lf 188423) (lf 3277079) (lf 188423) (lf 188423)) (node (lf 1342104577880981547) (lf 15033491552) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 3422740499) (lf 3309885) (lf 3422740499) (lf 3422740499)) (node (lf 3557187619) (lf 14362001448) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455803985946) (lf 119860995244116) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 102157552558725185994768402) (lf 16040960209)) (node (node (lf 1008911880453079184) (lf 1105925) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115691389089) (lf 14832853147) (lf 8657952831))) (node (node (node (lf 368645) (lf 3359011) (lf 368645) (lf 368645)) (node (lf 7315234859) (lf 12080783412) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 106390194929471084095471648)) (node (node (lf 46732801155093) (lf 3211591) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 125356405981236) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8707854109071898132676) (lf 127558852591782)) (node (node (lf 6241394717) (lf 3359079) (lf 6241394717) (lf 6241394717)) (node (lf 11658900734477227884572) (lf 126458467762266) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 990910679573102740) (lf 1153052362330144944)) (node (node (lf 93469629776035) (lf 12483338298) (lf 93469629776035) (lf 93469629776035)) (lf 1597507) (lf 68725987057741) (lf 141304224751809))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 15033573472) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 141302345474257)) (node (node (lf 47830836387863) (lf 3359055) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 138550679928886) (lf 34638307581975) (lf 34638307581975)) (lf 13893198023) (lf 68726792429645)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (node (lf 7084401006900703232156) (lf 16644915320) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311441649815) (lf 141303956185273)) (node (node (lf 810742502000967812) (lf 15436128358) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734143692867) (lf 139103322218709) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 30239321546787) (lf 16912449541) (lf 30239321546787) (lf 30239321546787)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1916945) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 9445746397716005191840)) (node (node (lf 84023517438318590189256710) (lf 3293521) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579116744491030) (lf 119859250413626) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040845519) (lf 15906726117)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 9298023808193998979228) (lf 999917878962077846) (lf 140754200232120))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1572871) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377247941) (lf 52232909938719)) (node (node (lf 401425) (lf 3473719) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 15301640216) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 1603340847750594596)) (node (node (lf 1261021641035644936) (lf 3391835) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136352328261814) (lf 16913006716) (lf 136352328261814) (lf 136352328261814)) (lf 15101206729) (lf 7449927727)) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 1117015867454554312) (lf 1711438235534458972))) (node (node (node (lf 1368199) (lf 3490073) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 1916935) (lf 102816082649251) (lf 102816082649251)) (lf 98531217785703672605851654) (lf 1008928926440472734)) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 1916968) (lf 3959840803) (lf 3959840803)) (lf 7315628109) (lf 1612349146651181126)) (node (node (lf 120407194820755) (lf 3490145) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325083) (lf 136353669906516) (lf 12819325083) (lf 12819325083)) (lf 51132995510293) (lf 16040730801)) (node (node (lf 3422855203) (lf 1089553) (lf 3422855203) (lf 3422855203)) (lf 106115557171361) (lf 53332555817037) (lf 210015311609918))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 1572881) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 141302345490653)) (node (node (lf 83418980840616371656237060) (lf 3408201) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 102266795671606) (lf 101716973625493) (lf 101716973625493)) (lf 7449747535) (lf 16712016103)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (node (lf 103916399665325) (lf 126458870415456) (lf 103916399665325) (lf 103916399665325)) (lf 1761367) (lf 811091)) (node (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 5033746499) (lf 105181121531399715726983196) (lf 17249018049)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 1105937) (lf 56628540153895) (lf 56628540153895)) (lf 97926681079912863791333380) (lf 9298167940976811278492)) (node (node (lf 1433745) (lf 3260721) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 16912449553) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769480) (lf 6913040483)) (node (node (lf 118209782145171) (lf 3391829) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 15704997946) (lf 105015642742935) (lf 105015642742935)) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 6375858207) (lf 3408249) (lf 6375858207) (lf 6375858207)) (lf 4228341815) (lf 136903762043093) (lf 2072811))) (node (node (node (lf 565253) (lf 3391763) (lf 565253) (lf 565253)) (node (lf 10920688686960707141640) (lf 14227767303) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670172895966150788) (lf 6376054815)) (node (node (lf 1450129) (lf 3391803) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 16912449560) (lf 1450033) (lf 1450033)) (lf 1053962173263995074) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3195229) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399003) (lf 123158724870216) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 16040943791)) (node (node (lf 10625756950164884652048) (lf 3383707) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 864796144030826654) (lf 52232909905947) (lf 17249050861))) (node (node (node (lf 79791760533807327459983364) (lf 3244315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981860438178) (lf 16912449543) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 1220629) (lf 3457347) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 102266661453876) (lf 33538661834789) (lf 33538661834789)) (lf 14832738507) (lf 131407277777095)) (node (node (lf 1286173) (lf 3309923) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 125358687682646) (lf 33539064504349) (lf 33539064504349)) (lf 12544200348022960848916) (lf 17248919761)) (node (node (lf 6644097059) (lf 327685) (lf 6644097059) (lf 6644097059)) (lf 141300197695665) (lf 68725718605909) (lf 2105473))) (node (node (node (lf 1286277) (lf 3260711) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 14227767313) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 123710025179297)) (node (node (lf 117110136348821) (lf 3539273) (lf 117110136348821) (lf 117110136348821)) (node (lf 103366442524820) (lf 117659958689846) (lf 103366442524820) (lf 103366442524820)) (lf 7449731143) (lf 15638241481)) (node (node (lf 12684894365) (lf 3309933) (lf 12684894365) (lf 12684894365)) (node (lf 106115557138605) (lf 126459138850916) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644392003) (lf 123709890977997) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 327687) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111478853827) (lf 53332690034775)) (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 12214255640) (lf 7449600047) (lf 7449600047)) (lf 1486237360290627659) (lf 6913024035)) (node (node (lf 963870385950048390) (lf 3539285) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855785096552431766) (lf 14228652116) (lf 855785096552431766) (lf 855785096552431766)) (lf 114912858317001) (lf 15906676909)) (node (node (lf 14966595743) (lf 3506553) (lf 14966595743) (lf 14966595743)) (lf 4228309023) (lf 123709622493385) (lf 1925307))) (node (node (node (lf 1613957) (lf 3162391) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 14630469639) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 3422724115) (lf 3178813) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 1572904) (lf 864788446912544912) (lf 864788446912544912)) (lf 5167996997) (lf 129757943210148)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 32439015923739) (lf 136352864600136) (lf 32439015923739) (lf 32439015923739)) (lf 5839151123) (lf 131407411994799)) (node (node (lf 123708011454621) (lf 3506559) (lf 123708011454621) (lf 123708011454621)) (lf 106115691421857) (lf 12765561280206010400794) (lf 139104127525053))) (node (node (node (lf 368657) (lf 3244321) (lf 368657) (lf 368657)) (node (lf 3288703019) (lf 327697) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 70925010214945)) (node (node (lf 46732801122323) (lf 3293509) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363464594523139899412) (lf 117659824472116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738501) (lf 130857454854342)) (node (node (lf 6241361947) (lf 3457381) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 119311307415701) (lf 17248886961)) (node (node (lf 11208532131) (lf 12214255621) (lf 11208532131) (lf 11208532131)) (lf 9445602264933595480224) (lf 53332555767885) (lf 70926889590881))) (node (node (node (lf 918828892453732484) (lf 3424553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 14630469649) (lf 12685025453) (lf 12685025453)) (lf 1477224663142137864) (lf 123709890961617)) (node (node (lf 30238247673875) (lf 3260747) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 126456051843126) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 15906726059)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 15705358438) (lf 139101174472861) (lf 139101174472861)) (lf 12617996332616565440534) (lf 3080313)) (node (node (lf 125905692565667) (lf 15301640197) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 139103053766869) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 12214255623) (lf 127005875364007) (lf 127005875364007)) (lf 125908377182403) (lf 6510338127)) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040468655) (lf 14227767320) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 59930162520101)) (node (node (lf 18143619768329) (lf 3473751) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184567) (lf 15302393956) (lf 136902151184567) (lf 136902151184567)) (lf 15101206735) (lf 139104127590573)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 106115691405471) (lf 1008925627905638600) (lf 70926889492573))) (node (node (node (lf 319495) (lf 3375385) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 15301640199) (lf 96218878664867) (lf 96218878664867)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 5570224147) (lf 3162431) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 14630469672) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 1892455)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584825526706189451290) (lf 123159530176596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1744981) (lf 16040960177)) (node (node (lf 1008911880453062800) (lf 1089543) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 141300197744825) (lf 14967070875) (lf 8657821759))) (node (node (node (lf 630789) (lf 3522851) (lf 630789) (lf 630789)) (node (lf 3288703013) (lf 12214255633) (lf 3288703013) (lf 3288703013)) (lf 7896134315035445444742) (lf 12987084341976450596896)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464594523139899412) (lf 126455917625396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 130857387475110)) (node (node (lf 4093878293) (lf 3408231) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187765) (lf 15705260122) (lf 106115557187765) (lf 106115557187765)) (lf 120960776315028) (lf 1071986469257216176)) (node (node (lf 1351717) (lf 1572869) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 68725987057693) (lf 17249050849))) (node (node (node (lf 253959) (lf 3162411) (lf 253959) (lf 253959)) (node (lf 15906349229) (lf 15301640209) (lf 15906349229) (lf 15906349229)) (lf 119311039013063) (lf 123709890896033)) (node (node (lf 47832447000599) (lf 3178833) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396149973036711974) (lf 12886425658) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 14966972619) (lf 68726792429613)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (node (lf 9298023808194401697964) (lf 16913350780) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122609976533143) (lf 141303956054201)) (node (node (lf 1026915284114751620) (lf 1916933) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530236715075) (lf 123709890928797) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p2457713 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ec63d89d7021220dc41c883b0fe21fd43fc8853111221344138135191a04da648c58f0f11323602e805b138600b40158029139e32344fd89df035e186464889d305760b7444a8897101e20144d688750f9a08ac14582b0992327144de89c3005a00a44dd8bef18e6087c1d1809f09be117404585850b1e279c604890d121e203c40289ad10ea1f34145822a991b273c02e89c3005a00ac01486bf191a27cc30c89df1922274c15d82dd112a225c4078805135a21d43e6822b0e4e0ac2648c31f137a009c5f78c73054e088c00f81d705da0bc41b883b901e6323e2c78786991b00b401580290b2632244e982bb05ba322e44b880510ea08c2644c31d19113026017802b181132263f28786990b163c3c14c818dce1e0a63dcc7b13a6273c64089fb190a0bfc3b4876b13be0c84017802d005600a41188875100a243c4a9854d0d52279c4fb858f190f1b8c3c44c85805a00a4636c8a1101e31b2641c3210f093206017802d005600a4118887310ea203c40288a112ba243c17f87690ed61b2c2a6843313ce163c2c24c7f8b2a1e0a63ec7e713bd31ee016802b05720b7417f8c79972a2252638c08918e131de3ea86190f8d31d630a858298e70c6c1894c71939e31be01680291807300c1184c19983221e2636c873046131ae31f858898c7270c4dd8775131a203c4d687c70f8a13c46314c698e461b62633c80518cb263c3ba4c638e4e022a44fc80d113d022604489ce98c30dd403b4c5f931e268c44b82dc98bb153462dc80b122931662a68c5792ae25f44894c558a9a314e16e8c51922a313e4a4889c989b239c625c9a3121d31265d9889a988f164c5f64c45931a310e4d789ac987f1a3c61f4c4197be263261fc02f005a1aa461ecbc50eed30ee2e487aa987326543bc4c37887a1b1a61ac68f0d5130be4758c1992fa2652609c7c5181726b4407898d0ee921b64c5886c980b1f745fbc31f0f0908e660c87848113081407a808901fe275c11c8a03185e0c525f8cc3313a5238615d82dc90df0ce416bc80f115908e60168029180a0a1c04480ff030a270c4dd8c0b04723004143818500ba016c4e180011232305409b8bf7109508e61438bf0811308e4102818501ea016c0168029000226ec16b89d7021220dc41c883d0fe21fd43fe884d10de238409a808914062fbc4e98c33112e201443a8c13046930ce15d8c31805a00ac16e4c1d863e1e1a609c20517de274c15d8c2b1826203c60e8389062e30be18f89de98570abc0d3834b06a2277c503831f0fba0f6a60ec2af034e22b419c834b13be0c7c3f383da97d711546034089805a00a4044820d17d6301611a8c03980621e25f3c6ef066f1094248408993d60814017802d0052001400189bb13f6085c19b8089050e278c224823508e62fe443d42d793d608e4102818505f60bf4107820b13f630746028a0317ce278c02e89c313762fec15781a7005a00ac5f488e511ce203c40288ad112e30ac19c82d713b6274c4ef87e706be0c841ed4c2b855e069c016802b0696277c3f383db18330c8416e89d298231b8c3c14c0581ea0614102820b041e30744fd89eb066e278c60289c31376302a5ffc99708e62fe640588ec866f00bc016802b183211544c78c07100a279c48789530a9a1d9c3548bfe847308141468bf91856083c11c43338b361e0a11cc9d7030a08e4199833701ea3042616c4430ade13c43634c2b97f20614146823906660cdc10280f5184a30444eb4c298ade1f34613c91d132626ca608c02d005600a411a887510f220144048897132a3042612c20501fe3072611c32118431f9c3c24c1f88aa1b7260ec9eb13f6270c017802d005200144dd823510f221ec404880b132a23b460c89e317d211cc04584491837209c46fc98b11bd30665f38c0e982f278c21f8472982b14cc31184430add304e016802b112a2634608c2d713a62fbc607c7771405303618d8bf297e3000c4dd821717e221a25fcc28d17f1302e0458bf110453026296854c980f16342c24c0597d223ac601c809132a1dda600c80f131a1dda5ffc9f70dca1b725fec77717872f0c44b4bfb81162fdc4114bf980ba270c001823b10fe2fde3f8888905612fa6017802917d12fd629689e697e70dcc1ed4bf18fe22faa5f7c31d06292fb63f2878297d7222402e89c305612fa623984e308ed2f9e22a86eb0db908e602e805b0006000409a823910a222164bb888497cb0aec1a882d897c71f443b94be1912a2f7e4d7895c97bb10243544bdb8d1e1a9a5ecc36f00ed2f5e296876c97ab163c2c14bd38d721adc26c871700ed2f4635c86b709b210a25e5c50517952f3e1558731013d2f363e887c497970aac04f4bc992ba2f1e4d78872978b254c5e1c9a3131d2f06081810117752efe55280dd15b52ef6453896392fa258a5ddc21104262e2e5c580109773033c2a54bb783be1aea5dac4030d492ece4048956976307ac5604baf81fe0c025d6c4090a912eae10782fe974b2e9448c4ba9900a225c16d4ba78fe600425d2c80f12192e6e00881ed17352e8e4ce8854974320945cfc06710331fd440c47ef8fde00425cec0111737019c3f7899b102d2e6617f8b97931a2e564d788a097271c6c03b4b91871e1f125c7c4550b012e362048b2e9717022c3f9899d10492e26412808a970f1e9c5c2c80713492e0e4bf89af1319) (ReplayFast.packedGroup 6 0x332e017802b1a4d08e6665878504720c846964ccb90ea00b40148ccb1951195e2c989f30b1e279c2ca89e3005e00ac0148d2b1a52333432b8551121e201447384769a5b0ae44e94d2b8b2627cc2c789e70b2a278c017802b005234a46668551121a243c4078805135a239c3e386150ca211bc21985889a5300bc015802902562104402890f1a4f1544666c5d90b8a32ec5034cc798fa00b401589df19b630744e989d70572333417e8cc699c3195423b4ccd983a275c6668ce09a4b0fcc2304d238e4a1f0a690c2b905b9347e18e87889a3b18543e34d1b8e2a01da683c9c5137a009c60385830a0618ec04f8d070fa2281c29382b30bfa1a342ad81b7084211f403b871b0ec9341e2c1887d8c2a3312406c80d10f92f26383875e90ef264c43b484d97921b2a425cc5917b90226044818501ea213407f89d71a0e212c5014d19805e00b461a4d17884a1ad268ac7190e3605b403b4d138e2a1d92425c9df005600a40958841108a211c40288091016225c43c8997139e34444e98c3319ee1dd43e8884a9a230c6c0168029062a343e10282309a1b06dc5c9c7191725342e5c288989a132e144884d0781ea022442680ff1a0e275a60bc68f0d9509ae13589bd005e00a401386bf0446007c0eb82ed05e20dc4079859b182d341e014802b0256211440488791a02274c67b8841100a225c01689df063e34144ed833105b934161cd83129a0300b40148bef040a32a2677c61b0f8d303e4a98874909b02240c280f500b600044dd89eb181e0bdc084883710721fc43fa88ff109a04d46808cee9a0714143b14d01805600a40958841108a211c40288091016225c47589971866274c4ef87750faa27cc4e289bd00be270c017802918e60e841d1809f09be18e428985890866114467fc46f13c533f622a86d699f71f3c3ba48e191c2274a67ccc43128133de016802b005204ac1708cf599722102677ca0300b6061400089bb181e0bdc08488390fea213409b813513d602246774cf3854e027a678c807128933be017802b005204ac4208843100a201c44b890f128a30cc4e98cef19ce164c2c789f313ce17142a84cef8f9e277c3f487dd13e6281c30c85c90cb5339e18e8786981f27ac04489d713be303c17e8ce699db1f5430f8ceb8cbe33a627387c299cf00b401580290256211440488791951212e02e805b000204d442587f1116e0d7266dc3210f0d32e64d18896981f0224015802919b632e417d812b1082211c402880b112e265c6078ccb047300b4015823899cb18cc2c14cb999b6022407a8cb899c7239c4a9c9a312a532e6017802b005204ac41f8841101e2014450890f05fe1dac2a689e719c6280c014802b025620fc40788a105fe0b044ed8cb90fa21e4c5034ce38b1e338601680290f0e0c844e989cf057208c417f8b9510e5336e0448185005600a43e78cdb025620fc423880f101626b44cb8ce113e6016c4e1800113761f1c3e2861f0c320a546554ce18f9e1fa43ba8a0299b7022407a8cda99bf265c66ec949108d336e3e78cb9805e00ac014812b107e2104423880f100a202c45089ad121e265c65c4cd98fd627ca66bc6f30f0533561f9855a99a710842ad4cd1900e2642667c99b109533363c18ccb8dce27ec10789ce99931f1c27887c499771e444f74cb98f8e0bfc3ba86150ed6280c2a68bd513cd32ae0458137104a23064ce884c84d71b9c4fd4089830a03d4044826b01fe277c4eb81a7195627cc46083890736276c30d8cb9140632ec50387d30f8e26b44078873197b00b40148ca8997700b40158cc9063e1f743c2802706e62fbc17683db03ae09d437681fe9973186c3ea8cc49183277c4eb88c1193e280a460c9d713be27cc65c8a070fae1dd44c6880f135a016c0008cbb026a21343fa88c10c361f1c3e18297073132ee50389f30fae1dd44c78805112e00b45f28c7313a532e63f08cbd13a632e415d879313b532e6016802b05ba225c402898f195b1f543ba4cab93be275c0d3805b1386000432581af10a61fc44258135026e32ec3128cb914061fa46658a07005a32ac6568be513a5332e016802b179e33264e982bb198f32ac16e4cb9871232e450387d1198b1dd4661cc450f8d32e60d3802d005632e45e7c7e3138a26f41d083a3013e009c1b9831b07b60bb418a827503ae07fc11187130a3e1b845e7875a9977277c4eb802d005632ec501831f0fd232841ea89d3069632ac1704cc18ade13bc3e14cbf901e26b43e34cbb93be32ec4eb4cbd86e60c6c1ea4cbb805a00ac6398cb993a60aec5fe82dc996f201465ac98f0eed32ce11589ce995700b40148cab112d32c64b186ca995f00bc0158ca2995b00bc016802b00520c743c3859913ce14ac2a6890f1957201443a8ca98462273a653c6ed0f0532962138076994714ac2a64ca1863a0c4a638c80910f11fe63b68895135e25fa38fc71f00ed09ae3fc838901ea31c44ef826b13ae327e18f831284d7277c1c48089034e0614096805d00b6270c016802b0052000417c826a993b17642a8426b871e0e544ed813510961fc444489cf04d6274c16e8897100a21d4158822a84d70c841af83d106920bb43cb826b0532326e0ec824e98e331c45014c99931e325e4d189a0992b20144d087aa9927164c646c7e90f0531ee62188948ff327ac6388a030112061407a805b0002)) (q (ReplayFast.packedGroup 6 0x248463787769b5b243407f880f123215c26d1cda305b536ae391875e9b530d2c16c4da78b861a226d2c52b0a91368e41688949b430c7c5304d9f8fce29a26cec52b0a95366e0d4865e9b3333a43534b838eda2e0c3bb4d97843a1b7a6cac21d0db9364e5f78a609b23186c3e14d8f81fe29526c6c2c106012e165c289549b170d2c6c4c31d05d9361e1c4838f07ae0d945324d8586360f6a6c1c5c30ac5360620386a49aff0ffc21b84729afb14d43f74d7b8fbe1ee26bcc7e10f7135de10786ca9aeb14bc2988b9c9ae71b9c3ec87849ae304a46b7c8a1135e20fa6b6c0cf05e135ae1908a689ad30b043b64d678e461b5a5d3c57308d6049a3f9c99d0fe51fd63fa8403174d2e865d0808a9acb03fc2b94d6381fe0c0a6b0c0d905b5328e06e8ca29abf1ce43b04d5d902e019a6adc6150d1135666a587aa970f2e1c4c84d578a56355606e854a9aa710243524d518fd629a23f8cc590d491fbe3f887ee9a9f10fc2b74d4d932e316c2a54d4b999626926a4c0dd05b5351e20486a518ae15226a2c08b0e5220ac49e89789a8703746a0c1eb05b923c64cd88f087030fd4266842e86ff0e04038837e9a7f075c18682f09a7b1a3c5bc872b16f934ee3d5899f101e26b45c84d138a4a344a630c37718c134e626a84d30d6934de399821b0db134d60db86030d0d331e22e8cc69a67135c2144d3188b634bc36b85890e661cc4088809e9a5f008c22d86d70dba1ccc1104d2d96ca164c5a74d2b9a562cbc2c98b2a9a5716542ce8b4c9a53135c2174d278e661d8a688c0ad016229d453e85930d15341e025812a9a03064c0cf83d699ff0dcc177490588a61b5a44bc905112d30e631c868290f308c443c8809187133a65e2877099b3149c2474ccd8eca0a7c3ad4ccb99a21dc2475c97d11d5331e39886d698cf319c44b4cbd805a00ac15c8c5f98be1dd265dc6fb0d6932ce10286de9953087418a4c9d871e33ba63ecc4b131d31be405899698c710942b04c25989615425e7ccaf13d52e8e10283149387203c48c856e92bb310c4cf493f901e257436549398002272a482c9a310e923b64d7895091c3186c67788c5984e15ba45cc993123921165d2856e905b26bc48c42398fce1e1a044cbdf12a1017e37386ed00bb27ec68c89f680b7022c1cc882912ee2312000c00101fe275c11c8a0301fa022407a89df00ba016c4e1802d005600a441687d50fa227cc503884513a6017c4f38caf121e2454402880b1082227409582e1186606bc1ae8855111f267445c405f940e017c02d89c3005600a429f87910f2627bc4ed85330c4a30cc44a8897101e201449288410b6604ac2f581af108f2e8c4974845805600a46398bcf034e04ac4228809139e21e4688482d93be00ac0148775131e265c402880b112e211c095882d11c2274a416c775132a202443c898d101e26b44ef805b138600b401489bb18e60c6c1c483150f8e1f1467782050c5a06bc42987f11046022c1458cb2800b10fc363400181ea08e450189eb000a20b44eb89df00b6270c0158029000226ec47688051082263c095877502fe1f5444748ed912e238661989db07360c644e7820518dd20b6016802b00520ae416e8897113a2014405884111ce263c48a812b0472280c3ba80fb01ea1f3c0d3805f00b6270c017802b0fa21f5450389f3035e21543fa892f127e27ec470882d13cd238601780290b1617f45f585850d1a31f44f146518e0e1ada002c239140600144eb89df01ea274c4f58c73005600a432887cf0fa21f5464e8a0713e604ac0d38bce8ca308e4501800513ae277c07a89d313d631cc1c4805b138600ac014800113761dd44c6898f132a265c40788051012202c4d6890f11d6211c3e3812b031a1944447c109035e20dc4cd88528ffb139467440058472280c4e980fb11c2277c4f5805d00b6270c0158029193a04ac00287d5035e21643fe888f139e23b4637820b05623092002c029005608e450189eb01ea03ec4ef8c9d0256069c02f805b138600bc00289bb0eea26344c78995101e201440489ad121e21e44758ca90f8a1f1c278865113e606bc42988590fe21ff441188db1272241463184490c62144c604846f13ce278c2c58d06995300b4014838905fa0e3c4ed835f07ae0abc6594c9d9082211c402880b121e265c3ba87d10faa281c4f98373193a279c6048cba993b2714013858b0bfa157c3dc80ef172531f6219850b08dd238647089ea985700bc0158c9c97e30d7c176493f939e23b61078c6e91c3277c66c8029005608e450187cf0eea265c40588470256265440488eb10f2263c402890f131a203c4d680f5005a19443e382fd19511946017802b00521854328864f0aa2279c2c185890b1a10cc67f482d8aa230242f44803927e195e0458803105909ae1a8833a847300a401580f5047203fc4eb808913be0c7c68289db11c204ac135865713a522b62958c548caf0c7c68289db057600b4015802905ba225444b880f100a22b443a8cbd040a273c18b8235071230ac19d426b847203fc4eb80f518fa195c4ef831f0f0a00a40168c7317de0e8410289cf046221ec40588ed04d52386016802b108221144028809112e21e468088e08caf275c60e89de847327ac07a8c7d198e164c2c789f313ce195c1c489df1996243c48a88051016227411c89d7063e34146508bf113b5) (ReplayFast.packedGroup 6 0x393e62482d89c9b0fd42564e4b96c2166c5964e498eda370c2b74e47806600dc2b14e458dd2386240bc0670e52205c4b9c99b12e5390e0458105105225dc41e4e4185760b6271fc5491c7b315c3544e3b9c3615ba71ccbbd05fd38de3798e009c6b08143654de9816202ac219843f1bd138ce3838a889c631cac36b4bc9816202bc3958bc89c27166c709491193262442717c56d08e938b66cf878292ab264c4aa48439326210a6f0cde1136938ae3f38c809c531f9c66d4239863e08e2474c99311d1389e2c68b8e9c4b1e645324e2382b6196a710c7b11c2b1e545444e118f221ec2455c8cb115537864b186c6900b008422d81130b111ede4d18e108f63201c05880ad00d201b440287b10c16378430847b18f622a3470a85fd14fa1edc53c4e1f887e38762b786c71c37258c48f4e01816202ac5088091091e124420b84649b4331143e14d5f816202bc3918e008f63386c70a88050f1e1ec405880af011e02446408d5e9b0f02bc05683891b0e36841ec4d87815e02b46c34e1b8fb2385248ec993123a15ba70cc0b1015e1bec6dc875e9c2b201c402806900da385270bc7230f89385605880ad0c1e35443454e138de20cda708c9a10f4d383e2998d4e866f02c405583369c1b1dc463e85489bef1bbc68b4de18fbe1a2a688c713016202bc3ec8c4f8dda1d9248cc6190faa37fa402ca79100e01a403685c31bee192c33c880514ea34442c58591151a29c43088a6d0a5a24645408de1196d245648a8c4f05b5382e1fd85489bc302c4057808f01221e3c3d887390dc21d9265bc713016202bc3b0491988121524487ccb7121d20166fb8a7900d201b42e18805151a16642ce8a710c2229b448c8a810c4a36fc5428de11b731cac5444db39b8a0c0248cc805151a01b40348df70b32184452a8a7114f214cc33c85c30c4a246452e8bf314d1246606e8d9d1b7224344d789191b5e29846d9878497e702bc056832117e5201653c86251009382637787649c0f0bf43664dbb86022f0417f4827904e022a4c8cb870ee1209621f8572900b37dc53c85330cf2283405085c31b761dd44c78991131a268c4c989af121e249c4d989190b621f0c3e3856f0ae20a5c277818b07ce022c412899d11e6381c53885fd100a2a42703c549096e12526ddc6790b861f445348a910bfa29c452a8dbb0eed381637086b49bef29e4034806d0c1637dc3074e038e4637fe60587c29bef29f405880af1bee2a342cd858f14da29d429986170fb237fc37387b10ec937fe3ec80b1015e2a1421f856f124225244db8dff1c031d843848a889bff1f6405880af015a023c04887230e721f3438483890eca29a43c083d89bfb14cc30b8dae9bef29f43dbc6190faa332c3ea80b1015e02b44d987c30f8e1c8c1c48a690fc21eda6fac08b105225dc42c81ac99f31c8c3b047b78f6e1d82600ccf90cb5228660088a09bdb2e5c3ba49479292251a6f4c48914d9374e20f86b50d9e0fe26dec5331b5d35ae6c78300978f1bec35b49ad86961eaa4b0c3510f5521364168940901f1ba43778a850d1e2a02404c76d04622f1c4bf48079b7a20246f68a911bea298440387cf0fa61f4453e8a8d14d216643c186e70de6336c3768a59150a29b452e8a81041e1a3c0f58a551bd2012c2c2823108662132403c8091bee201c4078c8f1519203e6fb8ded152218542e18804900f37dc6fa8ded1522202430a85c3100e2a34402c0b1015e1dcc4c6898f101e20144d689a10f861e9c39186fb0ec1201e530858f0f0637fc2c284331ba6201c6fe8d6a900f26cc40389610dce2964542868f1aed37fe2c787830dda1bcc6f44dfd857202bc05687c7071229a41eb834b14b21eac0f589ab113e0b626fbc091011a37da6fcc95d0f5537d66fc8ded152237d45f18a8c9bf71e9c4ae87c29bf337b45488df5151a1f4430a85c3016202bc048808d131a263c4078805135a26843e187a70e461bec3b08df78cce16ec3224df59012163c6d98d9f0f0d37ce1cd8a649be3196c3d58def992e250a6f6c809012202342fb85fd0c8937ae67887709bd30234508806d1392044c01080c7085615826f3c12d0b65379606783fb0ac1378e0f58bda91db23b4450480980da01a440485bb0c15378605880af0fb21b9c3b14ddf8df61a9260dcc1b0115377605880ab08aa1bac2ca848e9bab16543c44dc981ba0b724abc20f0d9120266de8a710b86198c333863314f214b46e48a8d0f0632046ea8a5d0dda29645428a810d1e07ac3798a6d08122f744ab88091226153c6edc0dd14a9376617f8dd7936622964c988a49bab336c5344dd38dda2a026e8c9b31b9f264c4b04dcd83d60b646248bdc9b9329c46de863314f214b46e48a5d0b8629546e5c0dd1a9a1dda6e4c6671b921ed43c98a69181b02bc056808f011a30341d883d6981b02bc0568c0c9b9336f403680690c2618cc3084dc78e261ada6e2c921129222a26e1c91b134626026e0c20f14b136fe295843f081215bc5d285489b7b024404685bb0c9136ee29580af015a26344c7880f100a246448789a11b5e367453080dd14ba0c6c1ed834b06e62a443e887aa8f6f1edc1eb4cf199e22642405c2dd113a202c48a8d9c9b7314ac37886e314da2a1421f8845908a36726dbc1eb05c136d60f58c349ad735ac52e4db3863e29a26d8c82d131936be07f857098df))) (q (q (ReplayFast.packedGroup 6 0x7644ce49c983d62f924e0c0ed137b0bc4177827b03fd266e4cd87a6935f166c37587889347166c3788788933b09bc0fe499b96121724583499383d22f6a4c5c7d31b2100964f68024931327a44c4498793c2261a4c2c9d91309260e5048982930327d44c0497f940a25fa4beca0112f925de4f2897692d727544b5494f939a253a4a6c9fd1299252e4fc894a929327444a4493d93ba24f249ac9f11269027e4e4809e925f2724497492b938e24aa021c031008500e64df80389193009c46440538062014a027c0a3009d0136051804c80a3028c028404f8076013a026c03b0099014601d8050813f270404f401d803a027a00dc01b013d006600c809e804b28d40124989946200924c3ca29004926165108024930729440124981947a00924bfca4d004925f6524802492ef28b4012496b943a00924a7ca150049253652280249297290401249499432009249eca25004924d651c8024925f2844012492b941e009204ac0950049024e0498024809301240124047808e0092021c043004900e601c8024919326f40124097812e0092022c0450049019e464806680232324008485b9192216a045c93d01151ffe49e87fe924f24f449a4907927a241a40ec977103920064bb88008ff725dc3fd48f792ee23da417c98b105d1fde4c587f690cb262c432483b931620ea419c98b106520564c588148d33267434c4925933a25aa490c99d125d23ce4ce88f2910326744404863933a218a418c99d106122fe4cd88be90ff266c43f4869933621a241bc99b106d224e4c988929217268c4c040c59346031247ec9a3124d22be4d188ae90bf26bc42f44f3935e13ca414c9af105120864d78820919726bc49241d59196075245ac8cb11692126465884891f7252449548cf92922482264c97d09910fc64be83f08edb26243b648cd930e1db2449c9830ed9217e4bf876c90bb26143b6469992961a62417c94d0d3120ae4a786988a7b242c29e44f391fa13ca264c8fb09910fc646783f0905323341f842cb91260b2a0eac85f03a9208642e81d4818b20bc062408b9056022a40ec8290115019e41080669037206c0334801903a019a008c80100211ffe3ff80108ff71fec00847f78fee0042698c01d1a6134be00e8d2e978300f45e04bbb807e2eea73ec0491cf9201600e880498831a3c6204c0d86e6303271bc59b1c6d3b963728e849a6b1f8c69a4107807a041a158c0a7056106b605281ac835f02940d740e38056038a072c02b01c907ce01681f283df00b40f741f1805a07c2084c03d0211041601e8104842b00fc10a4217807e085a222c041088911260208448888f0104223440f805e103a206c02f081910460178410809f00a4027404d80520132073c02b01cd144e05485128a2302a4288451581521452028c02900a1038601580e09dc71bc46ea4ee186422fc25f9c7dd17e539b60588e6c97931b845e44d2580923492699c0371a6534a601b8d2888cb0124232445f8092117a231c04908c511860248460885b00dc2164529816214a2078c03301e103ce01980f2856f02bc15b41b9815a06e20dec0ad0379014e0218052837f02b40df41bb815a06ea5e5c0491795044e0228112822b011408a4119808a046208bc045022d089602382248443011c1104429806e10a2101c0350405089e02382268447011c111442f806e10ba215c037085510c601b843083ff00d40ff4201806a08020fec03503f93a7e0568e9e9c9b13347264381806e0e0276fc45d0dbd3b762d186829db706dc1ed44fb8eba13ec3b24ed98fa62cfa4d0c9a10ee93b5e6058d909133264c44c4ed582ca0f52769c61b1d613b4620c83f8934326844c74ecf8a662cea766c5250d113b2e06881249d931c2c38680769047208c0454e95887e3a52209c47508ee0f7c2094ec78bbe3b161ac87aa9d870a5c14a82fe9d830e5c75fc6210f8d3af606c835905b53aee0b082da903f019c49e881e9d73189475bc5330add3ad63b386a49d67172459e44d58eba13543b14eb1857203fc1818dc50ae93abe0db83d69d5b1a3c5a047f38fe6004246bc93d11ad20660338819111523564c588d49d57033c16d48d3933a234a754c7231d4f10cc36b4ea58b921e9a751c0ff153d3a8600f80cb06921e5c12749a1934626843d44e9f832205940dd4e959d2a1b1a74ec34b0f513a6e22b85809d3312a41fc4e978a662cf274ac7670ae53a4e3cb8b449d231fac29387629d1f108c35a4e8d840a03d418b4d1b8e2e346a46dc99b11b53a2e160838f06753a265c88ae89d0f087418c4e8588a61b721d5c19f03462f521d4c3ab01320ea2741c43f1d031dd46d885749c4726944a285df1c461eaa73fc3970c5e1f1a73ec45f09ee14143af4e7b86921e5c152824e9cf32f0c16c4e778c0e181403b4e758c02180c03b437d80e601d41be4e7383460eb2620c77318821b2a738c2f105da05cc0794bd197a239be01b86b89cdb13542944d478d1e351a4c0c9810ed939ae3768b1e9cd31524626847299c7338c2394cf3808e33ca733c4091629399601980370ac1398e58a8e618a5a2eb272fc59519ad39760f58e5b881238fa72cccf505b5395e514809e9cab0aec15c8ae69ca7163c2af4bd788122f5c3528bb31309393e0f58e4f1bc539460cf85889b871a3c5bb4d699ad2370c6d74c0f981e08c2411c99b1045) (ReplayFast.packedGroup 6 0x28cc5a58ad7169a14b42e28775131e26344cb8c4b11fa310c4a3854b0b661f1c06e81311e513cf63c78ae11e0e371c3c78b5f16d20aec34d85331e7a1f1c1c983911ec53e564e1898c9ec72d145238a871ec62df279ec533136626dc48888b919a2224c4a3856f0ae21dc40208939168e171479e4f638ee217144cb8dcb128e3c4a6e3cf630dda1e3c6e38ae09f2329145668bf715a1371e3c78b5f1b8e2da27b9ca4515e62fdc58e4dc78f1e3c1c6e38ac71f162be45fb8b229b8f14cc783832b1b8e246c4678c4b136e29147c88bf71dd63e345764dc78d363dcc299856f08663dfc36e872305521f0c4d989111b8e08845fb8f9195363e3458b4dc783ae371a7b9c53313f63e447b988c49f27088401181d717a13dce02082bb168617147b98f91948a2bdc5fb8b209f1f309c3e14f8d81ba17142a54f73936626dc4888893128e3cf2688c8f51e0e3dcc6888b6316ae14cc3768f8d15fa29144d988b91b5e2aba7c6cbf7164d3e2e522838f041e375c7804d119e0e34447b14f89871e2eaa688cd111e393e1e1c783009f0b141422f4d118a661c4c68886ed0d6a29242138f851902154c3dc878f18c22c8a7c2c6ed0e261ad4212841f07f63e042318f85087e15bc48f88cf11d626dc23687c30a161c8c3ad4f859f06166c70984250de2014c2464f838f1e2cd27c0c78f16ed3dfe37186d69efb1bb435b4f7391ea1a6c7838f7316c62db45728b8116ae2b2c29982bb0eea263c4c68cb911fa242c6218f089ee73dcc7ae4f7583ce35727b9cf631e5a3c1c7ba8f6d1ee53dee38986b49edb26cc6688f6c9ef31b8436b4f739ee623f465c869b1ed63c747908f0998661f1c1c883930f861d9c3ba898d132e20b44a3856f0ae23d0c02083eb0d8213bc784882703c220ba7bbc90b18c93dd615d8f73121614cc78e4f73931e3db63ba8f6a91eb23d47b4cb7511f71e3c5b848f59e0e23d447d8b6316da2b945c08a0716ae2b2c299877503d63db247dcf631eba3c1c7908f6911f63c727b8c3931edf0e445d048fb857614cc42f898d11f63d9e3b88ac891f70aec299885f131a07ac3ba8a03057614cc48589b10f8e233447d88cf10be22544a08f671c913da67908f071e3a3da47964f6d931e26344cb8cb911fa20b462189470ade15c478487c69ed33dac3ba8c451ed13dae3c78b7c9ed307ac3b3878f0f8e2df44ff8775131e26344cb8cb911fa20b44a3856f1ecf3c242b848f59e0e23d47b2cb571ec71e3c5a94f59863e3d3c5a848f591ea3cca78bc8190561327e3c3831f153523d62998f23193e0e247ac8ae5149e2a3c5038acb057607ac67789b3113222e444985710d221a4c47a85cb0b8e3c5c5574f599eba0e2429982bb1eb23cb40f586930d220e242998cef136626dc47a88991172251c2e585c70ade15c47a1804112723c5c7aa4c9f993e3d867ae8ae49ebf03d41894f5d8f1e2b827adc1331739327e64f8f4b95963cb63c78ac6993f0aec29981eb1e96327c67789b3112623d634986910d1e14cc4d989b112aa22e447e856f0ae216cc2d88041127204cc47a8f2c993f0aec2998c9f1eb3242c4d887c6993f171c2e581eb0a661a443498c9f149e2a3c5038cef1366226445c8aaf0ae23c5e07c8f171c81327e2998cef136622e42b880f5193e3d327abc7f31072041264fcc9f1eaa36bc7a34f558f1e2aaa7a5c1eb057614cc7a5885f119a242c7248941112a233c47d89b10ae224e47844f539066206a784c18b1e8601041c887c309de208c7848f518b96171c6ae834d1c813d2e3478f4b16f60e3c5938afd063e3d3e37387849e971a3c7a58f4d8f1e2c8a7a5cf49063e1e143c786e716ed3d261c78f478f1e2be27a2c6eb0f05306e02083910f8613bc60d84469e8702a4052865e9e830c7c3c387850b362cbc21f86e716cd29e653c801d0032006c49a4f3f928e15bc79ec6591e570fac271854b0a92035c23484bd1e553cee3ba8b469e731dd45b94f378576242a79ac77516c13cce78e8b629e233c4409a4f3196923cbe3c78b449e5b13a44718495080e12ec3554f2b881e234446d87ef0d2e111a794c3911e253c9e41d88269e4b291448589b09e472db4790c78f16d13c7e0d6880110b123de0d6849511ee2162471c04109d2111c00888e29e3b1e3c5af4f1b8bae3c66205854891eb1fdc47a480b81ba202a787c6911e1d3c5e1a68b9c9e2b214c0d64f138a5a171432c865b0ffa207442c81ad02a205642d9854b122224a2784cf091c813c464608b889e1f1a4c5c54f0d8a6615c2785c65b19da175c5d04f09865e16ca783cf0316b23c163128b4c9e07186430d8b4a9e030b0417f4eff96d617245b04efd89f2140c2474efb81de0dc41774ef981fe15d277bc04b04693bd60cb81ba9de7346c03b84270d753bc610d86de9ddf1ba436b4eed809201142c24eeb9532291454b4ee98a061192773cb690b922d7a737ca4d15fd29461c78ae8949b29145744a49806a39ba522c38f0f8d290604c86468c8700d401982f08c83190c04d8640947b025c04986469473068408a4a3588421222518c417091128b657a89c91599287655180ff15e1266e4cd8a1d0f4d28a6512860f0ab528962b081750ab528860878312943b1ea41a88adb0b922b624e0c01f138128660398148942b012402386de94231a3c107890b0d96283e2b58302933b)) (q (ReplayFast.packedGroup 6 0x1fd681c885f0d520b1c3fa50398d261a443f950378c363fea81ac4c30a9940ce29785310fe540c605d810899c3227466e8c5b113623ac5d980dd009610248108ce11a0d194637681df0ca22dfa817cf7f08b62f42816c1db049940ae45189b106021f1c63ac0f518e940563ba898f19723e5c7fa8997128e263462181e1202e40541c983910f823c2a814c3fb1c19409e42f89510d4d409610e845d1fdd4026204854c9e1740240d68f0aa0270aec3ba898f19720b7406e80d71f2e3fd46188997128e2634621899518e222bc3e287c70c42187c80f901310462e244088853111235744608fc3035a04dc33083410a1e072c02782b10455408e05180a70469408620485490ece2f7280fc28b052a08b280ec2911741406e485854d07ca20aa809c775131e312c80950178eea263462187c70c3e18843e2898f19723fd44578c4b03c200b415d9017115e312c0f381e103d600b415d85d71f863f2440f8b8912161c9c148882b07ca0ce416a854ca02f403c80b852f0a9240661f2890aa02f1fec3fb8851104e04dc1488340a02b1dd44c78cb91fea26346218c4b0f861f14310861f0722404e4118827171235747e18401201e1fda808c0dd1535403e29880d71a99100629784010a913c9e1808ec31e4e041a806c54920170fec35d500990a621544118fc3200f1ff432c446988d2197a802c4090d55400e2ca8f44a0030c7c54b4fff81ba3ff620485509ff714ac2b84ff981fe2a4a7fbc52b11253fd615d834f01be0b6a47ac8f50f223f6a7f9c7231dee012c1458231171208145cf86df080e143c21984709fe3065c1eb4fef803a00640234fed85b6054c19d4feb809608ca090c12104653fa67138b7a9f471ae435a81d71f453f9e460888104760cfc05a81369fcb1c1c7ee4fe38e0e1aea7f0c7110d753f7e02584769fbb1b8435b4fdb8f2a2dfa7dac1eb0d1e378c3938fb49fb307ac6338e409faf07ac3554fd5852232aa7e9cc61162d23d647a8f609fa31bb47bd4fcf91fe14426a6cd4d0ee93f3634a869717153dbe2968775131e263462588fd188615242d985b10f8e1f0c09884b709d63dba7e5c5cd1e3123d647a8f229f7703745524f738dda3dca47ac8f51f753f0e2ed85d7173d3e5e15d8f969f7f0b742a2c7670a8a1aa27ddcfbb16922d8c30c8fbf0f8e3f045574fbf8b8a14b44d989111aaa2aba7ddcfbb1f7e3f0a7e4c1e103ce35d27e3cc4905b93f0e7e18f1c9f8b31442a84fc38f8e3cbc7aa8fc18b8a14b415d80dd1aaa243448b88cb113e16cc19782da98a703746298d549f7f186478e4fbb9f763c727dec52f0a621fba7ddc9b312223cbc29685c51aaa3d527dcc52d0b8a2eb27d8c0dd152523d647a8f229eeb185407a8bd491eb23d47b04f519dee2a527a4c53b0fed371e18f8acd071e3c041078c8115bd23d66e388f51e963d247b48f7503d60aec3b9898f19720b644cb894719ba2634621899518e21f1c522838907260e441978fb116c62c9c7a88fb29f6f07ac3478de31a463ed63548b89098a2e7a7a8ca8f149e0aec16c834b186616345578b391dee0abc1eb81a719da197c32d8b891046143c7a84fb399720b7406788fd0abe37942e187670b653ec60f58cb905b20d2c16e85671f6216347a18f831e9a3d540258ef701a208c4157803f07ae069c6768129104e20ec0844fb199720b7406788fd0abe37942e187670b663c727c0c70500ce25c27a4cf691eea3d247c08b811f622dea7c0cf6b1f023ec62c78c809e933e2c7a48b81164e2bf42c78c1c9e933dac34781eb0576163c3c38de513621f1c7a4831f1e993ebe3b98c4514893eb61c987c69f572a0c5218ba09f531bcc5984fa783d637927d0c4690cb137964a98cb90d52379416e4dc79e46371c7bac6191e653db629c890a9e7f06b43304f29841a08245c54dc79e46371c47a8f2915ca293c5478acb17023db45bd8773131e26544c68997197231c44758c43128e1f1c3e18d2307260e44391882317122dfc3838df70e0e281c5478b630d3614fc59c8aaf11a2012c79f4f6d8dc2302c3e1872319fa1b5c36c8b3908ba08147cf8771132a31c4557804b04660abc3b14f299eba3ca47b68f749f37171c7ce4f758f861c8c3898cb70eb61d747a682b514923e6a794cf291eda3dd27cec50f0cb13dd63e387c31a460e4c1c887230dde3dac7c18771131e26544cb8cb918e223ac4a38f2d18663d0c389869b0a7e1e3c7aa8b5f148e012c41388231712235479fcf3f0a16143c3b08f51055e196c11a81ab1ee93ca67948f9d136633447d08fa71c4e2fac67e8507034219127d3c775151a2c945248713198e1ad47cf84270eca318415a8e770f713e863ba8b789f3b3ca43e187231f3a33f436b845d1f3e3e827d2c6b90d6a3e8e13e81fc9f431c4c3ad4f9f9a7214a27cec7c30e4627f45428b210e261d6c3ae82b51f3739dc69c8c610f713e662ad87b9084e31827cbc34d03ce0b627a8c5cb173e079c7a84f63846a08cc0e182169e7f19642e384129e531b847c04dc791ea329e2c78ca69a2314ec29c8131171523d678388f50d3634446e38b4916c62db45728a4f151e281c5ab852b0b8a0aec79487c7148a0e4c1c88afd164e3cf45c08775131e265c62589470a9603747894f3d8dda2fda794c52b136626dc48888b91e7e224a6e3cdc71e0e3cf459d8b5514e6) (ReplayFast.packedGroup 6 0x1ea472082db0bba099c06888011aba207c428887f12de04dc381833f03ca08ea83dca17139e295c1a88775131e26344cb8c971972310c4a389611d8e1ea472085dd04ce22d2061d04b018623d2829c0b30a6e15c245acb9f116a2e227acc6ff1d973cf45a04e8d856a1d92115c0cf0abd030e833838f0712030c05280a3014e299c5378a5f063e1e1c2c78a5314e6186c7a18945108621dc0948e8d0465030e1c783890b52030c4218877045639ac01e803b007e289c50f8129063e069c1ec82af046539ae1a882bb11320b6c75e8e4103c23e5c6188391072639ac4cf89a905ae310c4a3907b07220e4c15d83510bba422a735c3510576226475e89c91f2e30c44b087a90bba33ae40f896f0e0522ce0f0823a845722641a882bb05b60e3c2d4822b1352251c50988b30bbe056432d861b153e414c4dcc58f154122ce11589a9128e267c62182d711323e5c15d8c3107220e4c45988b58c3e401c3fe85dd1e3e197a459c351113239040f082bb05b63e5c844422b86a2226472081e105760b6c7cb8c3107220e4c4b08ec70bba41b46ae8b9f100221fc42a8835035a038c00388230c3e08ec19f88b3116a251c4dc8cea818716a44588945134a26cc4b085c3210e226c44a889d176631c44168cdd211a030c020803d007628bc0938129019e193c72985751465030e0e789610bba0d443d48ec70b523b2c06141cf805600a4000812681871f0c41683510f5225842ee85c31d8e0e3c2d480c30ffa348c277865f2062073c3ca8af8839f0e441c7839307120d440e781e70dfe098c4348f590aea03d408f822b040a0c62434c58f190a1e1c18f8e6a839f0aec6ae881f1036333c434889112de0ac438181eb039e3d642ba856f01f2047c29a813704561fdc0e5833e9eb33d6458c41cf8b1e156c1fd822d039e1aa2818c7951689030e1c88393103a2e2442880c29d970e441c783930576187c30d864f103a2e2467b8851107a2e7c12e833f026e40c476540c392c217741a887a91d8e0e4c15d8b9f03ce097437f8263067e04dc061800b001a217c34c86c3045942363ca8aaaa10f269415d8c3120f9419e83389a519a2421c3ba8a8aa10f419c4d288991352251c4cf8c4305ae334447482bb0eea421c75e8aaca10f1dd41a88e4103c20aec16d8f970b5242342e185dd210d4236525839107260aec1a8908ba00e42267f38b88a0cf258476385c30bba4214833889911d23344843d085057630c47cb835105b6033c5cf89c907220e4c3ba8b4714962dcc5c4856307f6109459b850d155a03440259075086a11ba842c2bb06a22a2c5378fd914fe420e05180a90eea263c4ca8cb911d60b6c067856307f6109483fc47714d5419e15d906720fe00ac01480011862420644e8cdd024d41ee836907aa0ff16a483e889f13321dd4835507d916225842ee8ec707220e4c15d83511c823e5c83681e120f7207c19f88870475419e4b085dd1d8e2ab450989cb07220e4c833507998ce30c283bc4250ab541d67208f9720e707845ce50718a6e02ec2b850678eea263c65c8f97173e2e2430f9066a0df107c2ad41cf839e085a836c2bb1f2e0b6c40080b510a204da835c79516f93aae755855e8a7b002c007853ca0cf26cc4a2885520ce2e22834cc671f2d419e3fe81ad0cbd41460c0865aa09723d4825905120c13eee44c8fbb05b5419615d83510e4e0a445b383390dce22c445a8899135639044e487a903be2f1c5b250639e7a2d9282fc2bb06a22074411885120be25843d485e10bc63574437cf9704ba21bc44a505f857626944cf889905ae417c19d50618f2a2da2828c5d912c2267c62187c70c3e18843e2835105760b5c19c8291067626a44a389a5113224442d48c2b20b2414452b8a17103a2e24428813701be0b7c2a581c52065415606f82dea0a3244482c87c70c421f141488899057639047fa8f9705b607848284f678c4217644b089a519a241547b3505f85763fd416d80d7026d416629880d70a9541562ec8961134a244461589a9128e267c6218cd111320aec1a887751c823fd47cb82db14962a2c0f080d70801412e47a8393071e412c82a905915e541764b1885ca0b71a3c6e65059963a0c7c560853f05760d4455280dd05b6225444e889f18b626ac4b087a90bc2178c37d90590ace14ac42f854d07f61a745b286b50f0e1bc42cf505986a20aec16d889d19ba2c7418f8a7b13e641645b286ff173e21540d78d07165e34ac3c550599e7a2c72660c62d1981415e277856e918b18b44628d22a0ab0d442ec8961134a226482a82bb1f620b6a3c5c6f30f1541562ec89611352251c4cf8c43134a2264488839107260aec1a88c311c823fd47cb82db03c2035c828c0dd20a1414e64f8a96a0a3294c5098400a097412c5608ac9209f1764826cd4b12c1412e1c883930b5241144f98a7b16d641263ba904785760d444c78c97197222bc4b087a91f2e39047fa82db098e078406b8d5d199e21fc09b823b067d41162ec89611352251c4cf8c43134a334444c891107220e4c15d83511c823fd47cb8c3105b6078406b877514962a2c200c401200f187c8034401904610045c440d590462e247e190331a9a152420584031aba03543f950438dd233f2820c68f17b940fe4118b891f8640fc8198d4ca07f036c06984019aba10043f9503d91e62e2281dc25d067d)))) (q (q (q (ReplayFast.packedGroup 6 0x1a545b34e6b96b20aec1a885cf12c23eec4d249c396b22dac7258351057625843ba891d931e26344578c43067616ac3e3488596b20e3c5798b1d10d20c7c4428b3f17ee1e1c2c7859b1e0e2d345978533123a2d944e488951e82270a48ec6e31ee62d9c4d9843f1239221658e85cf12c2269444c89c920c521a65b5888516d621a4725c9a519a22f8a434c3511f2e2dac7ec8b5914f627cc195899b12c2131c2ea8cea8023030c47a8869080227bc53b908b0eea2d842008a77146e27bc7f680110a7e2a8c84980078f8e26c464b800690d300441958393071e0e4482f876f10d2226c44f88eb1356266c4b08ec7098e17244f78a3714ee2bc458d831f15461e1c2c78e4b1696012c44b8b9f20c921a6008905f07220e3c1c982bb06a230c47208f9705b627240f08e6b0b9218644b089a5133e26a445c88cb1886251c843909501a218647a1865b18ce046c0208a1f0aea21a4519508792c226a44a3899f1886284c83ecf43200e196c78ac82302b23c52735ca3714ee421c7358aa2a0bf0e441c982bb06a2282c2e48961134a267c4d4889919a2232c6218947186239047cb82db03c21dd45258a8b155a3b2e84a80d118cf1864803865917122e7c3f984b50a7216c2505cb611a9629dc4f78c67199641f2008c2bb06a2004420089ef146e29dc59e85d912c2267c16b8c4306721f143e38cc90522188482f44018b9218644b0895d0f8d00461c790a500222cf45768b170b9225844d2889913923b2a008c2bb06a217644b089a5133e26a444c88cb1886251c6188e411fea3e5c16d81e101ae100430c852d0f8616c444984eb07de429c24a88f900ce282c00850a7896a1962200c0d70bb225844d48947133e310c4d2891107220e4c51b8a77080142968228b3d168e428e2e4904ca14313ac1f78b8aa13f061405d8136a137012c094506d851208ca832cb892097143421d84749957062c0c0812890df061c836428f851e08ea061d04b0b5223d40618ac1213e29ec4f98a3b05760d4484d8b6b10de26944cf889905ae310c16d833b0f8a1f1c6648153016a41940c48caa90df0aec1a889610f52131c437909d02ae058419d82db113222c284fcb1d071e2bcc59f8a7b13e6426c5b5831f17ee1e1c2cd8aa5165e012c67a89a5113227243768b6499eb0aec1a889610f52131c44b909d02ba058475e8cf5025542762f288011265225e0f38f9704c6225c11a509b9a960d4453d89f3057625843d4901d02c2425e63382daa03b131c2f2893700ce3e5c442c89f13322f8a061d04b0b5223d40618885203a2aea847c01b129140764e78a5705760d447f6901d0f8e26cc4d88899192e22bc72082db12c20cec19c8259038a02d42ee881f1002221c4288137010a08ea80ecfed142e295c15d83510c42187c80e89a5133e226416b8c4305b60cec19c87c5016a3f5280ec61b157a187c31086151fda285c4e78a5705760d444b087a90b8617743268e590eea2b242c78e53190a156c2c080cf07f610cc23e82db1572226c475846c9cb30aec4c7898d197222bc6218e4106721f14133901c99ef006c4bf4885a12e16a415d83511fda421444280079fda0aec1a889610f52177443780070f8e26cc4d889b710862264457894718620b6c19d80b51e862e7c84d881a800f2584327861b0c2a170c15d835119ee001c0518a731ca62f5452980cf01ea3964094400792c2193c31083510f5221bc2ee8fed0576423c4008007007a00ec428813714260cec094884311613fb615d83511fd9426e83689011066426a84cccbd13ad42162d482bb06a24214442c9a5133e226416b8c431c823e5c16d833b06721f143e381e1016a0a44310813710a2221411d50858b520aec1a889610f52170c2ee886f210a42643e389b3136226dc4218899115e251c61882db06762e7c40080b520da240441a909b810e06140be80e30cbe04a40258510a13325841a8864f213233de67b89caa133422c84787751495425e84682bb06a2425c57690991fdb3b1c4d2899f11320b5c7f6509994de279c2d482bb06a242643e389b3136222644528c97115e0c044b0833b030a17748365099945e29bc4f385a921262a7a84bca2f14de279c2d482bb06a22a7c84a90930f8e26cc4d888431132325c4578b171392258419d831f168217748368785030a05f409486f100962ca284acec71a163af2849c61f0c420aec1a8908f134a267c44c82d718860b6c19d83390f8a03447ea508f8c3e188415d835112c21ea42ee886f173e207c5c4896f211e1f144d989b1113222bc836833aa11f0aec1a8829106721c0c4588899139121be15d886e9ea73d4c071508d94de279c2d48b470eea422e15d8351131e263464b8cb9115e310c4b08ec706761f1c2ee862120d9030e82585a911ea0e4c1c7839101862aec5598ab721162b2418f8bf70f0e163c2cd8a93157a423455c4f9d8bba3e72846c61b142e295c15d8351211a20740458b8910a2221c8478ebd1132388a847c2bb06a2423c4d2899f11320b5c72082db01a204dc19f9091838a096411d508f939e295c1a889610f5217748478b9ea11b186c21d850d211a1f0c4d9889911d222e416d8475023a15d2847c6ff0dda2b0a846c7250dce2b12845c5a920f542262ba856f017e041283dc9cf14ae0e441c982bb06a241ec3ba898f192e32e445789611d8e) (ReplayFast.packedGroup 6 0x16342128a289e272dfc3ba898f197235844ca88eb18e241a45038a8f149e1f0c39187c707260aec7898b7503d63f641978fb30b1a2ce402590631fe53c4e38386e11f221ad436b8b3907f610cc4cdc04b08e523d60ce80cc89c30044809801112f23f044cd88f509c130ce32f84bf0cb523d63e383910eea41a44c78995132e32e447e88eb128e30cc6b08f4311ea1e44789901720562e7c2e38659096a16c42da832f1a22078472050178c821f0c26f8d230c8a0684843901717d61f8459050878096418a80dc21f0dbd3c2607a812687d703e43f9853512160fac2b7499b9f8225e4008879109c21f1c1c887c300221dd4834898f132a265c65c8c7111d6251c6198d611e863c4c4cd90170096418c7cd9086933729143e3901b0712119c360899b0b1a39942c0858308a21134088810f1dda1f8453483290036306e10c83108d831dd44cb89471e862634416898f11fa32e43e383930f860aec299890b0ade3c2434886c1183542b60b380c901e142ae8318f709f8318647e090a19fb62d8a843cb9f111640ac158803f0465406e3f08ae8a02f1f8458a5015841e1dcc5cb8f009fab2bc47c48b5c9f83186400887911e253c2e15d901692f300444bc8f0b16d93eee78580109f231b9467e418985760b6c19d833901ae06247ea4f0b8fc22c724bcc01112f23e4480a8f0b1f761f1c7e090a116c2176c2eb901a9f2318645b18f138fc22c6a4bcc0111f223c4c80a89791f76176c2eb8dc7203703743e3839107260aec3ba9069131e265c6258cb9128e30cc16e8f4303d60784843881f0106348c7e4901a92f325e47dd5017869e3aea4bcc5db1b8e1f1c1c8839320d21dd44c789971972251c6198f4312f13c4e789879115953c4e7898fbb0c9e037480b80a3151604ac66f8774a02f16a480b4f139f763f0c5298f12a12710cc23a8a6a9f871e445c04f138c3e16a48348775131e32e46198fc31e2640ac3c88a4e9f2300447c89093202a3eec850c7c707220e4c8508dc6a153078416e50a181ba42843ba9087132e251c8035093a02a424c7dd4d6185760d3c6b050938b5203748509017a126371c06e861f0c420aec3ba9087131e020465c901705b9428605480a50146198409588431289424e1c8861f0c42371c843c0dd05761dd4834898f132e312c65c8cdd18660b740f0903f007a00ec09350159596404e3f08ab69e173eec7858a8b1bd63d0a785cdc70f8e0e441c990691e1e1dd44c789971972251c619897992f23c2a7ddcb490fc22c5a7c8c4e100213c4e3ba898f197230cc4bc901520253c3e3ba8bc31fe9371e5c08cf18fc22c924cdc7e1163125e652788f58fc2289a270caaf0fc22a6a008c8f500222ac456d84e115aa3c4c56c85c919e225e44d989b1136e22946e789471b8d25e656d8ad90c32172452d8a1b13a60cac52287c70f863e44566839307222b4418f8f3d0f0e2b742c78ad70a663c3c4cd87ab12f20d547dd4cf195c6302c5718d4b15b62b6430c8ae30b92296c50d89d30f560d545f18cf1138541961a987a904ba0ce2815c39307222e226e3cc9714b6274c3d587a706960d4c1aa8ad120562a546e38ad70cb619640d381a909822e7c8329087159a0b045d7508794b6286c5fb831f0f0e166c569850d17121bb43738add15be1a3c21f820d0d9541961c4838f07aa0c7c5664dc795a2163c6e38786a0c71ff427784749f77296c50d89d30dfe3eea82fc6ff132540ae30a861b15ae163c5ea878701ea2b4418f8acd1f0f0b047c34fbb973e2e243738d2315bd3dce3b88ae29e27004447b49c38f8e0e441c987ab0f4e1964803835309822e82442cdeb1385138652d89d315b60cac2ec88f715b21864296888515c63c4c4d989b1136e325c47e894713361eac2d985b104d212ec1aa833100ce224c47c83ef092a138432c4f1395b214b456d86190bb2296c50d89d3065629143e387c3159a0e4c1c88ad11e7a2b74787899b0f5609a44bc8355065e2e7c2d98b89119625048034f0f934a267c46585b30b6204cc19a84eb1e1e224a442c52d0c32176452d8a1b13a63dcc78989b3136226dc4888c9711fa251c3d585b30b620d540988331110a224a7b9c52d0c3217643ba8d4d131e036c64b8f6f1e7f0d4c3d54f138c321f1c1c8839314b6286c7898943192e3cfa7a0c4cb0a513cfe1c883930bb2296c50d89d30f561e9c1a98355199625144d989c29d670b048154e6b94ba006400e801b12d525e637e8f3d15b904863ba8997128e2654638898f189617645c48823011640fc5cf888912f2002c00784c1098a0ac439486610aa23ca409049c3a00e208c45a885309823cfa47bc79515c122161f7865909c2152432d8659097a23da061c5d91d65004606182bb11ea0d440088ac114ae273c50b8abf0b921864200896107260e3c1c889a5133e26a45598ab7113222e466888cb1886251c72082db0f861dd4564831f110a2aec3c38a930b1e196c55e811b1e19221629680d7112616c40e490a08023030c15d88f506a200445ac88851386225444f82d7188626ac19d87c70b5625824e1c885138639ac59f82bb06a239047cb82db1392077c0f080cf16ca3d044cf8c430f8e1bb46428f069e832d6453d89f314760aec1a8832b1336258437d84c70b86175440d8e531e0e2d343e38533136626c444988af06761adc09986e30fee)) (q (ReplayFast.packedGroup 6 0x44062e189608d330f9434c50ff8bc617847b850fd8ba617547b850fb933e232c2d850f98a662f8c4c6882d188615bc3e1843f214b10ec85250f78a9a43d662d88cca1e714ac55d50f19ca615842fd90ef88fa0fcc21550eda1ce2e22875c5ed0abd43a60ae81aea0132d1459a852b100703748044631900618c2873d03910bd210e025852b01ba0aec48888431132224c2a6812705ba35847cb840507ca03e48394c5588123152872cb711556350c5a248ad81ba102445650e398a21532870c855035d437e31d86391fdd43765d9885c9feb00ec01f8a3f03d608c27ccc0dd1a0d24ee30a8f99057630c4325878f21ae2cd45238a87168a18a43158ff512753e662fe8f99015a02c43444f998f1e2d4c500858b1f3234d438fc71d0e3d435e3c7879116bd3e662fe8f98900f201c86b50db806600dc4f485fd0ac9201e05680b1100e1a3286cc1af1451435e05680b10d1543562cb90d38bfa157a868c041007a15ca867c811009d433625e8f70a19708d4864c231050e0ac2863c067121143162dc85b1026604bc2e68b9ca0ab0aec1a79054927720745c4893b0c6214b45cf84050b9a1522861c859035d43063fe84ed08e938be7178128a17f072c11d4b8f8b222e3a008c011000e04843f38ad0a17b1b1c3b3856ea1671b9c3c450b18bbe3dce1aa87aa9e7f25147118f9d1ab937be45c89111ff6046c6ce464d9bde1e9a090d08d0f3a001c52d8a1b13a62b6c558801115c61fb479f90b10c2a188430f861b15ae04845698771131e26544c68c97115e31c44758b9518861f143268acd05820c047808ec320ca03d41038b891046222485b858908662a54431804b1dee03dc23981f307fe1fca326c771132a23ac638898f192e187c3108a5b14363dcc3938b891046249444490b7152a012c77b82330d8a11cc23a84bd0c9a1eac3d383530d461c0a7b9c2f714b6286c54a804b1ee640fe145829504653dce4118827111221b485b8f6282432b8c52d8a1b13a62b6c5588f73131e26346258c97115e2e5462187c502422b341608f011d8641941078207152a2b7c81f8e2715a904863918a5b1436274c55890b315be1c9c57090bd15aa17643d587a706a60d540908884a17b16342c08583089a1144087811112d639ac10c82b30742092415650b998162f3279fcae314b6286c4e98adb15620e4c1c78391159a42c430a861f0c361f048158823104e2b5c431888910da3dcc4c78995131a265c6258c9718e2258c66e8a951e7e2b4c02590b71dee3d8c119908b21721a3c0f983532177099c3d450b980961b1c21984390b123ca407a82c9024e02e442f50b78562098c85ac3530f513cfe5588a5b1436274c8598adf211642d456a85d91e7e40fa85ac58d0b0210cc363868f15ba2b8437787071a2d42ce52e86e908aa34c46ca8589021e25aa858cae314b6286c4e98adb0ee2263c4c6899719a2325c62189471c46270c2e490af91ee2b62855c2330462097c15850a587220e4c6a250a392f61ca284ac20f1e014236003801115a21f84572508b8d2e082436450858ab641f61fa84cd085541ee4a3865ca0cf205440d5061887e15d2805c2dd0aa2077c80550458a5a1522809c4372025405e2128e589ecf033c2b14e598b1a156a270c5f70abd001e00884e1000e1f9c58e486f903e221c1a882bb10dd282e64b88a2800f138400380110fce2ada003ca0b09c200440038e589a17342c4b04e5986a20aec3f38b170bb225844d288991bc3352454d48b39a160b6a437cbe510de22ca003ca0b09c23d9c00386150c32186c4f08a6916362c642c785811cb2170c2fc8961134a22644e48be5163e077c3768bd2800f001c54d4c678e4a10f46f08d22800f14fc6338401000d319e15d909506a20e4c1c889df14ce289c7f98b1b0b9225844d2899f135222644658c43128e0b6c5f28f9701a2078463350138a6a15ba7f9c79516453fb669285609f8300ac01682de9cb32f5472980c71cb122ce459833e9f7714ac2b74fb78b2a2e3a7b3c4e10fce0042789c8cb12813bfe6b08f97173d282e0088a0b09c13b2e2cd90769cb3163c729855b215a03c41f985c100e61e54678c4fd0959282e3f387d9164d21a638386b489c321a42708b6b15920d4415d8e5919e22d1c2ec8961133e0b5c62183390f8a282c3e34e599516292c5018b6b15920d4415d8f1316c23bfc30c840112c20e4c1c889a5133e26a444c88cb1886251c5f282db1f2e0784765907c939f1fcc815486989c2273c560906110d1282e1488f66939f302c2708a0b139e428c55f49cf942e273c52b85a920f61f1c66486210eea3fb41a8898f192e25843d485dd1cb1282e270904f141633c4200908d167933c6852904520cd282e2708cf10c323c4c505877513de29dc8454f138a7e419c7f6853f20ce4212678c53f0f8e419c8518a0a92f3172c4bc44e189c226cc6688cf10eea2e02678c4e10022302c6784dc78ab641dc1fd8db516e513862708fbb16d928a60258d07025203440844979825e16ca360c5b3097216e2270c0111b8e138455784e11596281c5478a4f1f8225e43ba9069131e26544cb8cb911d6251c6b08fdb16c63c4c3608a2916ad3c4e3e187c700963e6c8554a2996c61dd44c78cb91ac2265c4a3895320d2281c5478a4f0f8e0e441c98f1316f6348c7db902b16ea2e7c2598f9b1672) (ReplayFast.packedGroup 6 0x32e44a982bb065e104451481eb0d563cbc16e83fb1ecd28a65a08b5b0b161fd63128b4e88231dd44c78cb91ac20aec618898d188620b447e895320d21f0c20881eb0d560b741fd80cf0ac62d12208cb41147e29fc5ad858b08222d3a24cc7df0e261ee42fe8f2e8213004408484991ed62e0224cc2bb09320d2c88a8aaf05760d2c88a8fd90fea2a9a492c5250d191fd63da82bb0f1e2c8c3b987df0e26201c1a5898f131a32e462182d903be1aec01b8c610a4a1a0c3468615079233e43e14499857612647ec9115155e2a9c3ef82bb222a1c4c3dc89250a5a1f7c38987b90b861dcc4c78cb905b2077c81486ba89330e441c783930576192c1a7834d099212645278a0716ea2abc06e8775131e26344cb8c4b1972310c66e82dd03c220bc2e187f490b71f0c691872310b62dea49dcf712056130c819854c90b71b8436b875b0d7a149c29283f3085120be06e900f1aae3534819885a8feb0e2455780dd05760b740f081df164e1fac5488a09065a3f745bd87f50f86185434186870a4e069c6838b388feb281c5478a4f05761c947b8902b206640d4805432d8fd60cb468d4499871e0e441a684c909310cb60db832c89930aec34d81eb0ee6263c4ca898d12a632e46388c3105ba3fd406b85450fea242c435888b0d261a3c41744998fbe201c24c88fb18ca1f7c38987b90b861e3c15d8c4b197213244928b230c4a1f7c1a683910712249c377893a924f1f7c38987b9149239d415a83d70cfe1d92492c5f1154520f615a83d6899332e462580dd201512663ba87df065e0e244c788fd0932170c2f8870116b61c4c26447018a5a16ca264cb1b13e22492084c38f071200440848a05151a2e045a38afb164a1f7c2fe855f099231841bb85250d1a0f1c1898515818e03c2264c7df0f7213245c941098022042479882bb0a2a3f643608b750ee60e3c5478a4f07220e4c15d864b131e265c65c8cdd05b6033c8758b630c52189440e883d10b2158455784251ac2436459c451587220e4c1c482bb06960d3c1a6851520f21c040f58773131e265465c8c7105ba408c06790d3155e034415d8cb905ba033c8758b630c5240ac81c8de48e030d2c28a86150c961c045478a9116ea2abc02985e71672012c3b98995131a265c63888eb18863374860881d0116216444881af056204ac16a8ef68e031f7c2fe90db21a6201c3438d150f71042615d801102122a3c53787df0bfa1e4453b86c105760d2c19787b90e2629fc0f58fb318c904261c78389002204247ec8701169229c44f48aed162e2d043ef87130f1e24941ba8c611cea14943468683078e0f241888d130ec21b4415485070e7124963ef87b91cea0ad41eb867f106f380c3b04701857600443608aaf1fb22dd45488a07149e0e441c783930576192c02985e71672012c3b9898f132a26344cb8cb911d620b46218cdd1ac20b6c16c87c320c6033c0f0881d21d620f442c8b63035e0fac51446c18bfa157c06790968d330ad43b045e78a4e2f9a1f5c5330ae215bc1f584ef205504261c482bb0696145483c8ccb021114564df8a0d149e28bc51387df0bfa1ee45c9855f099305b4196c3d70ea61a32084c7750696042454f89b30f8624a4197834d069e0aec4c78cb9065a13248158f7110621b0429d853901c642a43f944c989d616d42e184c903d6445a264caaf09731f7c24cc7b90e2623ea196c10921ae2aba084c77513661f0c494832d065e0d341a7839107260aec4c7898d132e32e44168cdd0212104424c902b1ee2195c4bd86c10ece14ec29c87f303c220847948728893326cc3e18929065e0e3c1c984eb0b7216d429d85390b861264067855f1e6112661a782bb0c960b740f087f310b51046299856f0b7216cc27784b91ee104263e1834d069e0e441c9864b2232446c34c902b1ee2195c40e88d311e624844928909107a21642f381af22420d341c783930576192c4c78cb905ba07ac4cb8cdd132a341c09285150212003420887010932132234cd11b22421a62417c21710570ac41164699a23613ac2738725132a23ac4c7838f07260aec325908710561a64485482b8c9644748914699931e32e415d82dd03d607844ca834d069e1a64006882b105e235c493881f12da104488f4699931e32e415d82dd03d607844cb8cdd069e216c34c8836a247263c65c82bb05ba07ac4cb8cdd132a0d341a7855b07f620dc05f8125035e215449089251dfe447e2f3911e906f263c65c82bb05ba07ac4cb8cdd132a0d341a788370bce216c4928eff223f1c04264485b9072215488f4837925a24dc41b885b223f04240d78124a2330d341a7839107260aec32591192056207442c81af2246033c88f911aa247265c66e898d105a263c65c82dd024a07841f55119931a20b44ca88eb0f86139c27584ef210e15d42b780f90a6a446488dcb490f222cf288cc98f19722654325911922360b74890c0cf223f157c88ec5fd0bda2d8a88dc1e103d61fdc3f7896d103623443808411099144664c78cb90b86179c49687ef03c2445e11582dca22b037484b5113839207c2888c52b0ae2443e6d88774a21b0374093510b962e44145765109a13a18a47b85107805600a449c8c312102272a882c7e91839440e4c78c9712c20d443d484c719723c2c1c983911ee218a4823901c9edf0e441c990690eea3c3c82385cf1edd))) (q (q (ReplayFast.packedGroup 6 0x3f645f1898f192e32e44b087a91f2e3c2c68a422b89920d4411582370acb2a9c7ec8aac846f0044264835107223c242b28eab1392371c11b8b729d570d4415d889b112a227c63882d7135626644b087a9098e2f8c5018a8b166e2dcc02581eb0dfe08c411a90b71112222c43f8b9f02ae42fc19f4dc786a23aac78445658aca371c2e189a512c13c265a38fd91681371e44c8cd113923ce22b2c5270fd60d4434186150aca226c44a889f1766310c4d589990f861ea439186fb0eb61ba45f18dc716f13aae15d8eaa845713241158a9f155a392e5f1898f192e32e4456c9610b86159615d83511d5508ae264822b006600dc50289e90aca08de2e1904c845708dc44f89991e7600443f5880700a6132411b889f135625842e183510f521bec1968999045622b268ac4c719d508ae1a8889f13561ea411589609997305487e422b8b860e4c325822b18ab227c4cc87751516227466e81cf0096131c683815d035e215444b8b9e9873012c44f8999113a33743ba8d07024e2bec0d380f507ae3a1c5f3c2b503f9282628f8c38915b1dd459b485b8f2a39342e048438b0a140c692432d8fd6201c29386ef091e1a343b2875b0d6e14140da82b3056a006c0fe423780221fac403805309920d441c482bb0c962f947e08f9705b6077c0f080cf01a2210c2d790eb046e0cb47ee855f0ac2170c2ff85fb12c201dc4cf82b507ae19a433f876110b616042828d2490b70aec4168c4310be216c0258a0913e222b2504cb5514662d445398be30d2a440c3f98d23205527c6312856f008210fc21b843b1506273a456cb6114ee392c67a485b965a29ac5158b3316561a5460a89ce865b1fac4038d1b0bfe0cb22d7cb4714de28bc594804b0eea263c4ca898d2206325c4758c430f86258467a908721f908de3f5880706a20aec875855f0b8617fc2fd89611a3601dc4d2899f056a334416b8c4307ae0a0433f82370ec20cfc3918be30f8616bc5b048438dde179c35b8707168913261c782bb002204243f284c915fa2c9c3a58b4910860d2c88285930b3a2abc5ab8b3901ba3524295889d18b615342048f3d16e9210e26487e5071e2bf4593874b16920c7c5488a0714122a3c527838905762abc1ea83d3034e06dc15a80770966037460e85930b3a2d5c59c88430a56341c4d98841189632e42a68eff05ba102481581df16ea332c316885a8e97166460e44c9871e0aec264834b0e9627c42c9859d115a2a6c58c8b1501ba3524295889d18b615341fd84091fa22c7a49dc6ed0d6922b62c9834b0fca0e246c388ad13b227344f68bf71a9214ac37686e7112a217c4fc868f13f922b62ce859318c21e3c456893b113a316c66e8aab0a7e03745f3900916a52f9e57a8b31063e012c7848312927714fc87248ad8fca1bb43c283c51a251d2e264874b12760d2c3f2838f21b6320488588ad16421e0c3768b1f03d6390444d8bb3186a249e1fd855a915b1f944038c610a4a1a341e3878689930e3c15d84c913e2164c2ce88ad13c229a454d8b19162a03742958927163e07ac62a49278fca1c4c37687b90cee39d43b282750d6d22b62ce85930fca0e246c3892717ce27e44e689ed13ca07ac4564be78fca34545f387b89a2b1f943c78b93036e0f5418f8af8924f1bb449349f18fca0aec64089f114a22c8464f878301ba1bb43798b1f162a07ac20482dd189230d24f8c7e5071e30747a344c989921d2e2cc8f2e89931f9440390db2216434c2fe87b917261e0c0b684118e961a32084c2bb00220424208834b09922e044f88b49222a2aba4f8c775131a310c4ca88eb18e2263c65c9069155e35844f844c989923daa514cd4901ba225444e8c5b14521d9c2958dcd16aa164459b4a2990be15343478d3d08122de43ad86e9166d20be2138e0489930d2c15d87751fb2263c65c82db0992037455382bb06961dd44c78cb905b6132406e8a9b05760d2c3ba898f19723c3c16c899511d626343ef81df0e263f741a5878f0d6e1aec41786ef07f600dc63084b3196e28a4020803b08e628aa65bc0a9014641fa514c2bb05b6035c6188fc920ea217c34a8b7689930d2c15d8775131e32e416c81e118622634621882d1fb213245a08a3f14fe162c3c88b4f154e2d6c51483eb0f8513261a582bb0eea263c65c82d903be1f7c264493b8bfa18042f887b113d23f4a264c7131fba1e3c41784c91e9920be048808f0e7232da264c37706ea1c4c35d80370f1e3bcc5a2441187220e3c1c982bb0c9610445278a8f140e2e04557877520d2263c4ca898d132e312c65c8c7111d6258c6218cdd1ac227c45a480dd09920b745ba81e1105e24ec66581df140e2a3c5278fdd16f6348c392862d09da2d5c3668591045212e459c4ccb8e0e2dfa4f8ca07151e293c1c8838f0726165c2c58b3916ae012c25c843f0876209c045886d11220ac47b144b988ea11cc3fe90cc88233dac2088389097219ec7a685f10f62170c3ef83d7056a39d44f8852d1b96273225cc38f072241a426484b897cf19ec5f344998e122d12208c7df09322c5c2fe879115361e3c3dc86fb0e26104224cc7df071212642fe867b0be21ec44f48be787ae292615a8e74893312643ef87b90f221e3c37d8f5508230aec3ba898f197230c44c68c43105a10447ec82d9168228fc53f8b5b145207842c587c307d62d3a208c775131e) (ReplayFast.packedGroup 6 0x1f1c3e286150e461a0c524876086ff108472c432d8a4e1fac15d837f1f2e35841f283eb03d60cb416e8a4f019e43521f5c7eb100e2dd44fc85fd0f72343434643e585760d2c72081eb16e61b045ba437f912a227c62189990f8e1dd430a8b810bfa1a0a196c1eb0a4e30c416e80cf21a62a3c5c08775131e26344a98c430f8e1f1466486150d064474312862b16ae3ed47f442378a4e1fac40386ef0bce12441fd8037084608dc5c08b4901ba1dd44c7898d1896310c2a887c70b86185434142378fd61c4c63087b914921d92115c4c906a21e74008832b04560dfc3f58237065a15941f28b7306a20e4415d84b91392227c5148eaa87cb0d443258fd90eea41a44fb8a3f14fe440c7b784b907d50cb6195879d06fe1fac19683e5155910d600d801d00890f965458a0306a20e4c15d864b086a03746a48895113a227c16b8c5b19ba26ac4b087a90b9e17842f186fb07ca2cdc0258d07024e06bc4298855199e2e7c84f903a886b2a2c5258a0306a20e441c982bb0c962d1c2cb858b166e2d540258435134a267c44c88e911720b5c6218be51f2e0b6c6b081e1019e034444b8b610bda158c1fd886f08de1ff47f3902a90df10dc21d89ce886b012c5458a4b14060d441c88393057625843d484c7086a225444e82d7105a310c66e886f1a0e04a406c80d1115a14cc44b862510be15bc34b90a50f8522b626385e5213a24b412e8ccf213e0cfa437c15d035e214c42a8823124218b421d8eb70bc910d61a887a912c20aec5f282db1ac2077c0688434865b0e441c98775065a33d41f5c3eb0eea263c64b896106a21ea42638cb91e160aec7e090690c962a7c5098a53153a162c884901d21f22a821f5c597153d0cb61a88775131e325c3d486fb057632e47e0898d188641a4325911507d6149c2cb86ef0eb629bc517872322061f0a11bc32d09920d442b2832d065613243ce822b06fe332c11b432d865a2ab4264822b115a21bc195879d18aa0dfa456c32d0992392c54f45af82ee0e12196c011065613243ce822b06fe1fac403835107220e4c15d864b00a616bc88a80dd1a92292c5458895113a227c4168cdd1356258419685c30b9e178c59b8b611a0e069c0d7868710a61854319882316aa10ec7dd45af80220cac264879d04560dfc3f5880700a60d4415d88d7168e179c59b804b0b5e269444c88e917ca0b6c0ef81e1019e034445649078c52348a456ca8b14962814501855f0ac217fc1fd8d1b1fba2de4239843d0872273a44bcc430a6618944f887c30ade1b8475445af86561e741bf87eb100e014c5a385e7115a225441685af06a21ea437d89610b860cac3ce837f0fd6201c0298b470bce2cdc025838f15f62a2c5258a030712192c5aa896f16f2225c483496f86fe1fac7ee827b03fa0e1400f8e8702de28e434348d780220cac264879d04560dfc3258c5507d516be1a8879d065625843d485c30df6157c2ad817301e20e14063827b0b0616147ee86391a490fae46b906913ce16ba196c351002225843d485c30df60cb2115c4c906a20e4415d8011045625bc68a91151a920fac5928b73113e3aac3f58a299356149c3d486fb14513456556839107261dd467ac98f192e25842e782bb06a232e47e08a53208d0fae1a883930576192c88a80dd1a92225444e889f18b626ac4b087a90bc21bec1f583e598862c943f58a8b14961a6c23385270b221bbc5aa875b0a561c8c2a6885f0f860f94207862d11a640aa4b7c22b09920d444b7856519970d4415d91151a92227c4d5896116fa173c3ca8b6092df08ac4b78aad0992332c437c35107220aec5f1898f132a41a47878c97197222bc47589611f820b6c2e785e10a8e32dc4374ccb89920e441c98ccb19ea173c8264cf593be299c8244ccb899231566a580110fd6201c1a889610f52170c37d8053065925be11584c906a20e4c15d80110c96445406e8d49151a2c9444f8053135625843d485c30df60cb41f5cc55166d08ae2648351002208ac1f5856509730d441c882bb0c963c242cb858b1d5627247e08f9716e628fc53f8b31169e1dd4025898f2206325c87c8cf487d7192c1f58b25162e165c46b8a9a87d70d4432583eb153e2ab42cb858b0eea41a450989cb14a62a74550898f2206325c65c89610f523c2c87c901c87d70d4415d864b09722d1c5378a2f13ce1dd48349103131e26342d78c97197220b4621859112c21ea46b08be50f862cec80e81e107d512e63f583510c96165c2c588d7166e2d5402584b9113e26ac3d4889712dd30e639586d892df227c4d5896106a21ea437d8895105a2a2c5258a030d360e3c1c4890716f23f7461c80d91a29241e4b0804b199633d225cc04b1516292c5018351057635845f28f9705b6077c068890709722582483c35117ca077c7cb8a8b1496280c32584350f5212e64d2899f11d2310c4838fdd16f210fc25c49078e0e2df221acf971516292c50186fb098e3f7484e90751ee22de429984351189235e34d835105761dd4834898f132a263464b8cb911d6310c4b087a91f8235845f286fb098e077c7ee8dc70096235c3e190c105760d443ba898f19720b6c0678c9712c21ea426385c31f82265447590690ac6420c1fd8f71008211ca46bc04b210e1c0c4b788d7120e144c2094dc794d628ac5998f712212348a115c4c906a208ac5338b2513be)) (q (ReplayFast.packedGroup 6 0x263c4a989e1002e005400981eb22f604845ed89fd22fa25f2090cfe313f207ac16686fb1402004c00b80151fc627e44f2840122fa25340908311040a3104235823082431dbc200839b07420e8c4ee809f02421cb43f59172a2fb279439586d9040a08c402589cca2f73f8c4fc81eb002e00540098fd7186a1bec4fe897d0e5638c436c8433040a11b411691798a160abc3af517787fe1a4435449bf937e009c15f82bd0fdd2e8e07a8ba2a2eb18942b851738a3e1d6a8b8c7fd0a2545be21c8472a2db03d41c48312a2d71bf484e51698c4a1f1a8b3c5330c2e15c28b2c39b22c7277400a8013002e001c4b551618bb236928afc7dd0f09457617889d4a2b714ac2b941818302060c3e35159854e088a8abc2a9044545562008033006a0c7417851538b861e9a8a8c1b50d09100620089e0a29f0b14298890aa29b138c28944e58cc21394288514b87fa2e727d9c4091f66354a8a4c0ff1ff5356e02588a3114e22a462588eb19ba233c6d28fdf02523fec2e1850b034e356a8a3c5cf0f5545163ec8c80a28714b42e7854aa2831f94640513f90ca07c289ec4ed0d8d41ce0f39072a27718b421d856ea2731a443fb513788061fda89ac7c7199218c2899c125034e1a1a5d3c0dd0a562ea416d8895113a20b466e8ba6a2630c8c3c3491581ba24546ab4dad8a5a355c3128dac99c30374670512f8de6440a896c5930b0535be0938d6f060544ae1079129887e3ac23c5c7e70f15100600a8013002e44642004fc983d63f22893c24f224b1ccc15086d8a2471b8435c4fe3806e005c00a8013006a3f8c4be512189d616e288fc397060206343e3511d8dfa3f5c88dc4c30f4d44663cb897ca22f1e6449a510b872e03ec18051098eea36c42b95103806e00c42938591092143f64f48013002e005449a852d0b86372a81ac037006640d287cc0dd138e009c6e5854d02c6130c45dc35d100222ea872c6a1121534ee0098015002e34ea871c1eb13a110060098015002e100469dcd3b130541d62c78e64a077371c4c14d3b8f1e28024ecc409175110064ee89d9080234ec4ea903b20ea281281dc9d91a7627543e8838f0582271c4df8775131e263464b88af18862e545e68a4519920c0417f8ec3031a022c44387d105820e3c8328033002e0054009803505e60d2c4a48339040e08ea69dc64b002e00540098d3b12fe1f441a8838f0582271c4df802713421dd44c7898d192e32e44578c4312c241945e68a451992247478584c71e1f062484e4d3b86a20e3c1608017002a004c69d85930b3227b44f4894f173703fc06e8b9a9a770b046468351006e00cc00b801500263c3c2b08988880327744ec838f0582271c4df8017002a004c4fa87d321c625ac20083512076258469d89a5133e22644528c4305ae3b04664833b06720a445c488c105b60c040a9909ea1c727744ec87d3071e0b044e389bf0066005c00a8027002600d483a82f312fe0d2c3ba898f131a325c4578c43172a1eac858906506723b0466482ff0bba35741468822a1bb0bc41d982f2a1b722ac18150d985660f5a6d9c0ff1b6636ba841c52d2105435606e89cca0a3187482850cd820615c285fc9f5002e0054009904f12c2262485bc5c31c8d429640088bb06b5420e06e86c0a0eb00cc01a9074a1031f5c3ba507f806600d41b982f2a0f3190c4ea507586420bc275fc3931d7d41a600b80150026170c2f8893520c714b42a5505b897a12fc6d2504d82c6057c6ce504986a22682823c3951d861f1281dc017002a004c2e185d91c8e262281ac5f70ac5407664b901d0f4d40a62a382dca0471cac821501d9896242c34e8548987b30f4353500f8e621b62805c1eb1b3140262c98fe98fd2336a7f3c6d71fa71b74399822099f31a3c1078f011146229c4a98c7111d6258c352823308ee1b2437d82af0a1633e27e8c6910d261fba670c1eb19c20b727e4c40917ba0b743b390e29b6b005c00a80130dce25346da89489f8324542a84fb38ece15327b7c6ff0d221a4c5ce4f6b8d121dec3424f55a1020b72787c6ed1e1e27e27a3c8cd119e35926d1c52b01ba368c6d74f3d8b3a335a79dc29717413ce636580fd1e513c3e00b801500261b9c379894d1292416c4f24f098816100c5ce4eab90be267a725c52b1c3736bc5d28d549b8f1e4449a47118b16157a387c7110e1e01da68ac20f0d2a0c0c08087f68e4301cc03887209a1b15cc67ace1b0d95332e3798490994b11042218b8a98ab0de41bd807698a322ac3b64bd98a5a3e325d4c52b01ba24542a6446587e611925cdc3011752228a524c955113228a635389f18ed20b624e7c197037126ae86e86a4930329f400d8019130125be34982bd112524b60f28b9a92430d5c37f87a891af1a4c15e890a915b0c74188456580822e7c2b24897972a217c18082ff0d2a03dc07d8bba8d830d442e786af85b631442a545e78332044a2b2c4ed031e2e22264c30105260c0a25cc535086e15ca24cc0d1057e0b6a237c7e71e790fae2af856102ee32921f2cefb17b10cb635786b109b908de3f582bb0a4e08dc19680dd07ca07ac16e8895113a227c6218c5b13321f1c30a86830b861dd42a58b810a5a17c45b043e58fd6201c5b98b7513f21dd44c68c430f8e1f1430a87230d0634d473a8b930d310cb629387eb100e0cb45a48b4713d21dcc4c68c430932) (ReplayFast.packedGroup 6 0x253c06e840305ba0b844df904d04d23572200c9cd006a1f3c2008017002a004c4c389e18de62fda384c9cd006a1f3c2008709140a1bac5fb89e08e13273437487090e562802384c643006a1f544fa89cd0a4e1f3c3ad8709140127962ce8f44939b278420089e5063e27324f2c0150026005c6da89e512fd36d60198567006a1f3c20080150f0a36d481d83130dce45624f2c76f139b190c0098017002a27344c480330ace399472385fd0b4927364f289e1002e005400989cd12fe3f8c4fc8033081214ac321907f12d6253c83ac0dd20d31ddc63ecc7d0a9927364e680150026005c8aa896b1fc627e4019852b01ba2e944a446438c8627824e8c52b0e9703745d246438026005400b8983006600d43e78fe313f210043e887d3140a27d43a5831f13d2190c4a4894f0a5625ac06e8ba512ee11ae2ce878a806727840098017002a009401989f5006a11ac3ea897e88d700540098017004a00cc01a87cf080241d418f89e91cbe2fdc23589e4806700cc4e84d0b82220c4a019c017002600544c3894f006a3f8c4fc8d0b12fe1f4401989830eee162c2c8907f131e27a44f2896b12a63f2606e89fc8067005c0098015130e253c7f189f9006a00cc3e889830eee41fc869898f12d627a44a98c4b197207ac06e82dd05c21da43b582bb0d4e09a487c4d0b802e004c00a8401130e00d43e78593225e0c7c7e4878c93ab1fa43a541099a162f9201ac035080204244ea831b13c13f660258fdf229a11ca69dc199022931665cf881b11162354206804b21923bda084c017002a004c4c38d3b002e0054009803508020c7c4bf89490ef2263c65c8108974b102462c89fc93db16743c14617887e00de29986170add00c601b803105d5277621f851b8812266a175c527091108de025916e824318ac3e341099fc627e400b80150026272488c893c813f0d6406c82e080df18b46914035802e0054009894900de04844f08fe313f2100401a86f30dd225fc4a687790d1e263c4ca898d192e32e4621864312d62724805893d0df60e6c18882050446146c154829b13ea1fac2938760806b01bc7f189f9006a226c4ca8109013e2772084c06f024227842008017002a004c682877101ea281411b894e806b31c4037812113c23f8c4fc8401002e0054009894f021224f41cd8d05062203d4102823712fe1dc44c7898d192e310c01a896b03d6146c11689f5055e440c3f58115036a0f6201ac033006a0d7c175451b9fc627e46388bb3138e009c0f5911d12423b1c116881f11220ac41458289179908de00b80150026190c3c5896b0b3616742ca89e913ea27b42ec9037174a355a084c06f0242278400b80150026042450286430f1625ac2cd859d0b2a0aec1a889e913ea27b42ec8914821301bc7f189f90eea263c65c809f939241e2037c12113c23f8c4fc8031002e0054009898320fe25ac037915f12fe1dd44c78cb9129e1e4c4ee82bb129200440f58109046e0b742cb80dd13d101be090806f0de62812037c9e120fe10043bc898f131a325c416809f13ea146c8b2806f037641fc8b183650fc20f5228dc9e1002a004c00b907f12d610041d1831301ea04444f69101206e27a204fc9e10fc61de44c68c43132e33744c78fe313f20054009801720fe25ac200809f074606d41ea834b06ca27747ec8948813f005c0098015129e32e46258fe313f2278483f896b0242100404f85970b2227a44f681150a560374682854d13ba0aec87282dc813f27843f18017002600544a7907f12d604842008033211a027c18980f521a627a406e90692265027e3f180150026005c83f896b08020e8404f851b0d0617f42f890fca11b185484690b787121f1a846c401006e00c40098313062204542bf86390912027c3398dc785360f62090c12121c63f8c4fc89e513d2102400b8015002625fc3bc898f18962784846898320fe25ac6e3852d21aa1532846c017002a004c5008795126a14b481ac5cf1c1904860908017002a004c871897f0ef22634621898f192e2784200864312d6445c732858b13ea42341c4839b13ba1f1c30c8935206a42fc4c1508d9cca162c00b8013002a190c200806f062604440dd90b713061e4c84689dca16f45741a590b70f5545761ea875707a144060098015002e45ac49a91010f3224f288bc017002a004c871897f13da1de44c6882d131e325c4a7915d01ea45d48b59116a2eb005400980170c8625ac4ee9101802e0054009916b126a40d47239101130545ae2999174a2bb005c00a801321c625fc321896b0a7e1de44c68c43131e32e464b8fe313f2278420089c7004e341418989dd071235848b4893519de40d44c1892106a21eac8b59048a1c704844f289e10802005c00a80130c8625ac7e4846b131241d46da903b1a0a001c4ee503b802a004c08a80990dce088a6dac40100260c4418a83a3022911ae4fa8fe313f2005400980170c8625ac204894908d636d44ac8c5b0a9217142ec903a9f933f8c4fc80150026005c321896b13ca10043f4894f0e9627a420480dd1f9225644ad8c5b113e15343b590e305b93f2600b8013002a190c4b584010fd21d2c4f48db59fc627e42048db493fb07ac7e4876917b904864f0812118422812235cfe313f2005400980170c8625ac3b58ce1139904864e88033006a45744f28fe313f21de44ca88eb18e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d42048ddb14ba295407f8a610f8e0e2466acc7314d113860558a6d2306249c54283370eea2634621882d132a23ac638898f1896159c04884e1150238847008dab14e21f0c39186d719aa117a6d5ca0d0142271429584090ade15242a68433086e05848298a55023a11dc25f86dd040a2964018823089c302ac8c18927150a1dd44c68c43105a138470087c30e4636ac538852b1d4e15ba6d5d06f0ace02442b6c45f0dad13862708a9123061dd44c68c43131e325c05880af0b861e9c37d856d1b561f0a2b6c4e11522460c19b8775131a263c64b85c30f4e1bec3d8882d0c3615b453e85ed14e237a4712c3fb0d69138638980ab2306249c5428775132a31c44c78cb91896023c04680910d6a1adc1fd81df1c4a39ac6ed8a7109c2033c16e82bb23131e4c5324ddb8a56376c2a64e258d6e077c35a8a6d00da07e452c8e2508520fcc52a804b0462081436e4e25883e24bc07684e18abe13843d84337866e29c48c187710a56263441685711c423802437c3fb19761e9a19bc337230602c4057886f0b861ec42f685f714fa2a4430d918d131e368464b872323121e9a437c337124e2a148c18e0110de15d4219918d1acf359c6d0486f919e265c8c64337924e2a1437080ab2306023c04680911c4238043b8898d105a15d42b8916b1ff61d9c29b8a7914e229648c18771131a310c7108e010f8e263c4a9855b14da2a0450680a1138a0fec35481e310de3892055c927150a1ba419b8e211c022a048c180b1015e02ac247849108660fec3ba898f131a254c621882d0ade1d9c3e187230d4a462637d875e9c0302c405686150c361a1453e4337924e2a148c180b101561b9419b848f092229c421983fb221e37a62959183016202b42b786150c3629f434285c31c19249e8c180b1015637a48c68995131a258c4168927231229b47008a710a5615bc21986ef091d46264168c43141a02844e2843f1a9e15d485e87670a6e14d439287c70d96062c7948a58924f460c54089272316170c7088a7d23122a42700c6bf0ace1bbc700518da3061dc26f4d1830ee226345ef8c430c3629f4046808f0122189453c80ad0c2a02c434285ed14e214ac2f88a910b8618b43179183141a02844e287711c1a263c1fd8c4b192e37a42a587a70f56057c2628269173e2e2439386cd05262f32493d18b14fa186c8c5892714a9462e6a88806924f460c5408771131a20b44c78c4b14fa462c4938771132e251c4c68c43131e254c668868f141a0284047808d138a024435286a904ce463453c87911522262c71186fd00de33bc3938067173e24245c4818b03023a0c288865ea31b1dc44c6882d1886263c3478a0d01422714299916922d62464485856f052e03f407c81c71949462e047808d012229c4295856f1bd20fec2a485d90b8a2a443c88a78a313186c50680a1138a1dc44c7898d132e334464b8c43128e388c3d3898b00de33bc37f86fd0e4e41445d051878d521da416e5185891e119424851838f9e1f544038a7c99370e6c18d80712302059c0b6834907a21e5c14c8c9b05d9460618d82ee941f1dac507517f862a4564189517d82ea34cc8bdc02101e5459617882ed02e645928bac36706d201da8b7c2f105da1adc35c817309b2459613f80769e732f7c41690bd0ade15d439287670a6a14dc79c50bd97be20b485e51638b1e156a8aac4db02ee01da7a4c5391e9144ce2e08799032205940a4512f8e6218e4284511991fa16c438087c709d6061c05a8153052e20744138b8910a21fdc81c8135058e242a788c5b90b62061c0ab8f10a22f14b45c151038a4e165c34151018b1616026c0c6fd1b0143f63f382b507a522fe1a88357073222fc6ae50f99f3a196432d850d02b62e82872ca610036006400e8984a1c7389c5f581a10225437e2f68710a1ab1f4459350c98a4e1fac34650bf805e00b4355508d8db21b5c227821d009141fe8a782c30fed41e60cf811299670e3c5c882ff0e4632ca4a7ca550036007400c894ea077067c08a502582e603c27f7cfe305fe0c0410780ff15513f8e5a8909516090f962428d328027004c1f24c5580263152779c01321bd10d600984348e3f004c38f470f80261c3a1f5c01307d53bb600990249d93004c7f74e7980263bca04ac013012928f60098a3c8127004c04940458026011204bc013012d011e00980469cef004c77640498026012250ac013142939d60098e769a37004c68d4e71802639d2732c0131d91391e0098e709727004c5c94c61802631825e9c01317a501de00980769b6b13642154b9d8c4a1f0a502c4cd095528060b4814893f3094c14049f584de09324f4c16d07ad27360b881ba938f1f547d749bf82ea03ca4c9c1ff05d9261e15c8e790ee525ae0ff82f29293186c32c492d8816100c49647098a4e1ba424546438ae613b42b8402797b6264c013440181fa18bc2b84035841a407c36440338e4e1b22018c1e9004f078c5ce401783ca0af416e401581fe0492009c0150026005c3218035080225fc4e687d513ea149c7f189f90e12253434780330ace1f3c4a48777132a26344b1882d004e00c42198ee90d8e1a0c3dd85fd0be215bc4f4852d1269009e00a8013002e190c01a840112fe261c83f896b1fc627e4384894d0eee263c4a98de303d630d42628cb918961f544fa89cd0066271c013859713d2) (ReplayFast.packedGroup 6 0x265c4a3899512c6325c3ea8a0d01422714763892111ae242c6ae8067057e1fbc48483df22ee1b1c3928fb50a2206a4310865e83ab1ebc4c789530122023c04680ad1cd629646f181eb00d22a3461a84c5132a31c44b18a550d1e00d41658a7d0faa001c65c89990ed60f8c16c82dd04d2036406881d489c31c9c5e682931d3902b60348a8d059629f43ea8c65011a023c04884e115220b2c53e80ad0b92385453c40ad992e29a40348a8d09c22a441658a7d0faa1e9c3d586fd0dfe0d2c54487af131a265c6218b95128e401c056831b14c231b4656cdb914c931b61658a7d1d82283405089c521622e441608d5d1d86208a056ca6900d22a341658a7d0faa02bc056808f011a02441e8838917c21f1a606c79914f12f8630c879514f11ebe0348a8d059632b453e44e194d201b61b9806d0f261ebc606406d9c2235e4534406b98da0c0a034ca690fce01a454480b1015e1b9c395876280d335445368be114e23884534869b059629f405780ad011e02340358069012201b4542868f1b3e377453a861b087e2a2452a84e1004210ac2b180ed1cd61e5c3c78dc1070a0c7c1ed44e1950a377453a8a6d087e023408a84e1059629f405780ad011e02345f9832115220f641ed87d307120d7c67783b113662fbc6e78e3489c337740468115150a29d41658a7d0c3629b421f8a550122191c71080af015a023c034806d1cd603c42b1842b07ea370418f8d0507b2052427085c11c9214cc53c4dc1950a29846e08eb09c6f0ae45d74e1999b603c26eece2100d201b4729858f22c6336c2158d87804203c26b5cc1d022535465f08a7114d235443f38e5f1c6d35465f08a710b3629a43f38f4497c30b2c53e8a0d01422f845428d5115221f4c70c85d90f4e26944cf89a912aa244462189471ad629b46ee8a750c3633bc4c58d9d0cb6401c82882971bde3c526b5c4091d6a15226a8cbe1150a29a4047808d01221f745f98d871cd62964373878503d60b2c53e831f14c2295415c8ce11b9229b444a8ddd172a35ac53a4be18122023c0468a6917c22a445f98e6b0fba361c6a8868f015e02b471c83d907b613841a587850de629646e68a6c9c730c7c5308dc1057238e474e4be19aa229a41658a7d011e023404885d90fce46ac190831f1cd6298452c8a55057207ac6e08dc917c23a728d5c2cb14fa1f4c05780ad07b20f6c1c4834b1bf21f126a8c68f14d20b2c53e80b1015e1c8c6a88a910fce1f4c3b087630df61bcc6ed8a6ca35317643d351a7822a45fa3dbc61b0a5617643db856e88cb332c232848ea34b102c70651a3898e13043304e9d8d1e1b2270cc6e71c3136e63cb8a889abf075c0ff4d518fb2357a403c61b175e371477c47b18a6618946a742cb9aa236e43d882cb14e2463454880b1015e02b440386890b3218545468a690ee2263c4c68c9718861f0c3e3872307121d841eb86fb1d3936e61658a71231a2a443e788070b3236e23d8c2cb14e217b43d851a18f8e062c2b847b78f6e246a8cec52b1c19466e2f187aa9a83178420285488597463454882cb1a8236e63e88a8c9a830b2c3e788071a8214ac05880af015a023c0488e210b3a1a24536861523421d943b186fb1b722a1439c8d4f0e0e246c54089530d1e354a6dcc0af016236e43b150ff8dc61e12407d01d081d0b2e6a888071a8214ac52a8567231a2a4429f8a0d016202bc05680a1138a38843448615233a1f1c3e18723052e1d843b186fb23422a342d1919b0dd2203c377898f131a2a1452c8a8112a6325c485882d1982366482f8de30f4e10046d7857103c643fc04580f9059546866a08a55141a02844e2859d0dda1b9c5368a8114b22a144ee919f887e3ce4472519d9a8202c40568d511c421a2430a88070a5626cc45c8cd10ade10cc8cd859d14da353c54286e71c622a228cdc7711519466607a8ca0a0af13c482b4cc1905a310c660519783f20bca79dc7271799350653a8f3b151a1f946a05195936626c44888c9710de152265dc3fb1975464e68491429e7729546a88e2114ea46345488a0d016202b4050808f011a271404888070d12164430a863314da29e43e885cf0a5a1dd46a6898f131a036c6258c9711fa310c2a491470f4e1c042d887c30f8e1014134818709d63cea8c8c1df0461463e370878f0e7146363c78a88a3171024863518385e2031c72350e78352196a863c771178a1aa20eac9c50142206c50681d5215308243fb41d5941a02844e2881b1aba1fdc43f82bd047a0752829d0c70a21380648085109be7258c4da898a9bd314ac70f4ddb8bb236ae20486a51b1f2ecc4d387a69a83164c4034cd59216249e4518bae8abb246c6d744e185720aec6f98a608157249c54284e10dc202aa19bc2bd215102ae19b8d8f066e376c2b585350a6e1dac3b3918315021dc44c68c431c423804055898f12a629b4625899511d636ac53887c70f860a5c0c58cb9011e02340488a6119aa39ac6f484e708da0fec2ae8a59019e35026f4ca0d014227145c487f303ca1aa41fd8017019e15726edd18315021dc44c68c431c423804055898f14da0cdc41687c70f860a5c0c58cb9141a0284047808d138a024489d856f1712209c21b8ddb14c2335473588d714b21fdc0f580b3057e0b726edca0d138a040417c90e699ab460c3b8898d1886388470083370f8e0e2407a8cd49b57)) (q (ReplayFast.packedGroup 6 0x14e03480529e5313d47a04307871e0b041834ee380222b3a764c26d056d395e0348673036e39943b04e398b261602719c21f0db107460e8823a9c2718bc3e3818b0aed37d662188cb0f8e1f0c2d8829709d635126ddc4090a561a3c6a78da3123536ae204852b0d1e10fc6d1891b12be353c3dd86c69b47254c62586a50f3e15226c9c0690de6149c2ce868300a6332c24783f31a5135462958d469a772b3c1608acc99e72c2c0f58ab4945b28b45594cb381960522656c069003210d2061c0c3167e173c5ac4ca58a5639243b68443088222ac6dd4c4f80d2006c00e80191305307e0cf8bca981b0aa40504bf38222160a050c069014122d63e988b497930b046594a918ece3caa115c2cd04551b0629686c0800f0b340034a8d8572368a534c6e314d11836034816700ed182630480730c192a2629690c4950b1da483f48bf86b222fa540c68f1b5500c60168030925b00b44964a7d80823292360c2bb0d8129d601f8f2894e30aec8414a6d814a37d2534cf91205d29963eb904e94c327ec7d5482f8e2a20ba471c3e711c529662c590d294ab0a8481649f583b227d22f3c0cb0bcd123624684f709212536034801b003200744a64a0d80d2395a482c905059524be2298eee8f93032c69d42cb80d2006400e801b142902c60348cf28143006c76440918bb23562047c1fd0d7502367b382dc80db212448b40698122023c04680a11cd601a4540806d14da1f245468e1314e21bc453482cb14fa02c418f8a6114aa0ae406e918d152235442ec86fb0d6e1ad40ef83fb1f8a3722058c069150201b453687c9151a1bc4534892f0162457c54840b18122023c04680a11cd6298415c8069150201b45368ee314ea384c53886f11aa202c437d89170d6e227c0ef8dc914a924be53487c91c722a323e4ca0d231a2a441658a7d1aa21bec3e48a710bb21f5c048808f011a0284735806915021adc35a81df07f604245328775131e312c2a4852d18191f260368a6d00d2345c54040ab931e32e472040a180d22a040368a6d059629f453480ab1c262fcc378832114e22a447718a75016214ac4868c43105a02842b787c908661b5c391898a8f9301a4540806d14da02ac53483211dc629d45f98a910de202c4486882d1c2629c40508ffb01ea354437d86b703f214ac047822314aa36bc6c940a180d22a040368a6d015629a41908ee3014229d2055c069150201b453686ef151a01b4536806915020b2c3e48a750156462421285a08f9301a45408e330d6e07e40368a6d0d6a10644978a59011e1f2453082210eee26345ca8bc9150a083c544879714ca2f861c78f00979301b460f8a6c8f9329a40368a6d00d22a041658a7d0636043c510917f071211547c887d50b121c8c3bc8615188a1f2252ec34b019e0bba058cd510df601b4536806915021ad4058842514e128360348a8100da1bbc53640b180d22a041658a7d1aa2176437d8e251b4902be00f81f91c8d0286165861b14f901b65348e3300da1f9c0368069150202c40578c4e80db32b452e806d1522028454449c5a1623dc2050ca8d00d22a045e48a85059629f43ea8771132e251c4c68c43131e325c6a88a0d0142023c04689c501222f843e187270f2a29e42e491af8f56196c134818121f12f861658a7d011e02340488be0a31f18642e48658995b32b47198a9100d22a0405880af011e02443f08761231e1d928d6cc4b1b4932b61668a8d059629f43eb8007195946ae0eb86dca31301a45408e330d6944e630d8575184e33ba7a2c1d722fd3c5600f80f09c6701a47198a809917012c6458dc89d6b391c8c1801f22fd377601081489aa329a46a88069150237745468e358dda308a6a8ce351aa229c41658a7d0bb224444d28e458fa61e9a71cc06908de2a0271ace3514ca0244047808d1cd635445388a5501ba450c6064e358122023c0468e6b059629f43e980069c5b1f5c2ec89909c43187c6914e1586a21ea2708c26504c208b26a8cd51151a377670a82cb14fa1f5c047808d012229e42e489909bb71b8436c4dc184ca36e61308ef69b3f283c6d74d5194b235446cf8a8500d22a045e48a8898d308146344d9f80d22a047098a6d0b1e29d421f8a55016202bc047808d01221bb453487e708de1e143b18a6106421c8c10780ff1cd61b3415c8d79a1b6259a6a8c06915021bb47164c6d8d1e376a62cc1d903fd28a64a98cb91451266600f81d71c8d1ebe011842e86cb0ae418141d58d26070c35340ad8dce1b62034c7af132a31c44c78cb90122023c04680ad1cd601a454682cb14fa1f5405089c514aa29640f581d50ece1dac80590c705b20b746e48269098a0f8c06c8c5883ab07545428091011e02340568e6b14b207ac0348a8d059629f43d7898f192e254c3ea8a0d014227141b28a911d8e248488e88d7103626643b482bf20161fdc8bb8e4514d926664e280a100d22a34048808f011a02b473582cb14fa29543d7898f192e1f541b28a9112423b1c4a98a59223a206c46b81eb1972283416e890b01a244e21b2c069151a0244047808d015a39ac1658a7d0faa001c8c441d580d22a34048808f011a02b473582cb14fa1f540038a6514b21ebc4c7895314d2378c37d81d5152238441b28d7883ab07543d7898f12a60244047808d015a39ac52c8de303d601a45468c35098a1a3c52a82cb14fa) (ReplayFast.packedGroup 6 0x474c726829d05560264011801f07f610ac03984d30292170493d92a30dea0a7415583890c2a077c3b087e7163e370c94f52a785564a9c23e8ef0a54f474c72680990046007c215807309a605242e086150dce0a7415583890ec21f3c93352a5848e0772951c7cf0ec14a863f58760a53f1aa465f8950a4f749ec94ec1a30336170293dc01b01620a8c0ee51d38f3249ec8e9848508421e5404d809d07620eb42af9299253a18d4379929aa53b157c94c86f325361fac881529b8f224a4a94cd28b01de07d403b529782ce05228e9c09b0f3202741d883ad24f6474c358842725161e4494b86350f2a1bb494952978f2a007c04e809b075a1bb4949851f0fd61a2489983c1252b14043b05293a4c24a460088b0ea51f13f42808d96a3a7026c3cc809d07620eb493d8023003e10ac03984cd09a605242e087950f22185431e86350a0e474c37a838907f60eec3f387610f0e0ed408a8557062a0bbc102927f24ea2ce45ba8acb15ca2dec5578c0f83d6303a93ad28d0fa649d45d88b70a51b1f4c56d527f96fe00445678cf324e949f615d826aa4f7008c93e927b093a49fa63ecc7d0ee147368e68ac0a4f749f4376927aa51747c4944c31b05d94a1e582852b16054a16011801f0b82052403984292507121423e8580a4f71e6493e80230dde10a404d801f00e6052493d528199a2499293fc6ef085149f6011842d0de649f292ad255168149f63cc809b003e008c217807302920e0493dc3890f2a1e442e092798c2a18d493bd26124cd303e0258c0ea4eb49d46e189550d522dc293ac9b30f8e49ce3e98b68a4e32554937cb7124db370c935c6a924d32b840f58ac6a4cf33145be52658ee22df21ddc3bf07761d82930d26524c22e02932c7d10faa2db28d8d23b2361498e6e18b71218e2df2930c7d316d5497e3f68760a4bb2d5c30d8b6ca4af495c5a7525b96ce186c5a84dc39b862dc292ccb550c362daa92bc61b16c949562ec8b64a4a71e9c58b85d916394946240924f89a610a2926c4bf21393f362f691030b2e149c3f590eb218a1a1244bc89710be0e547e6524b97760bfa924c5f91ca5491e5bd85cf16b9491621f852b08da2fe4466438d80e601d41c2438b87160e345c449258fd62492921c4d309ae1a32920c3a107b1367e48d88a31b3d48fe396872f195948f61a591f10f5648ee3e88b24a47336942a4852d1695132e20a848b09960fe291bc597246148d6164885ea46704342c44f5b825e3d6a918c6e5231948be239804b155d457e00c821f22bd48b62c6902e81e3158451280f0a457037457f86c1164d48a622d8048a44f1b7c39887330035489608883a30631487622e83a307424872911c45b0dbd488614e8760a43f0e8c058831b074232b418a521d8036483a90bc30f242e1b7a90dc7370e6a32b290cc1df10f1485e3988733195948563b1875b04f20ada432c8651035484e68d875ea4230d2c61d520f88b6117400c8048a41b05bc0dc4025803a006400d8024a417087c7768588a29b11cc8a68476a41301dc213855aa40f391c079807103fd481664b8ea499bf012c3bc8cdf024d480e60c822c90f3012c43c52018db2087c48251ff89ee117a8fec1f905e147ee17882ef137a0cb48f851f983f6459435d48bb9c96372454685d90bb6175c0f688baa3ef14ac72451f58faa001a8f9c52b22111d5e3ab8749050147c61b8836f00ed47be3f38e5ea3db163c2c049cf8d1a273c34151eb8bfe39927c2c6d91f0a1b728f4c98f192e0d4415d891d12c1479e02984888493092400d47558eaa1a1a8f2c36306c201da1b6c6e512090dae1b6836b00ed478e19382eca2ab0e6c1884d458f8a33246a2406980d245528b2c06922c945be034916e802701a40094c5580d23152779c0691de510d603484348e3f01a438f470f80d21c3a1f5c06907d53bb60348eec9cf301a473c401b80d2006a00cc06900310076034801c9ceb01a473a4d1b80d2346a738c0691ce139960348e649a6301a46984b9380d22e4a630c06918c12f4e0348bd2979701a45e5407780d201da8f0c2692149477e2958f76a3bb14bc2988bba9733083c5cc8772a3b707b45ed826905b13a163748e84a3b31a3c35251d78e0e1be28eac0690bf217d403b4cf780d2007467b51d38a06141c6cb51d197be2e546bb91cf8ed20c0a8e6caf3041e2d9a8e5c7e51cbd47266059168a2eb01a48ba51c782ee0e0a8e2c7d32351423e034801d211d307e03483150dba307c36c51c38b0647060638112a37f0e3c5938ee11625303e6078c34a37b10f42868474a377157c2b18597085546e603485fb0bfe01da8dbc01f17de0c7406389bca36b374474e51b380d2006c00c801d127946c686a8b80a0b726cc4a2861b13161f4c2ec8ec100de1c9c32c8e230f561e9c5c4905b04d22e7a8c6c069084a41dc35a86b9144a136c13e8076a31313f41fb84aaa2bf043c18c512f80420452659c19919651d3e343874f0d09434e22e851f225d43160b681b8a10709a4675507f8b9e1e9a827c6e50db140be228858090ff21fc6ae4a85950a242a816c2b507b53f16034875d0eb60ad42928e7118c21ee27d5c10d01253d0637d850b0eb53cae2ec861b1b7e14ac4d989b1136e244445c8c97128e36946ce856f0f4e1eac4a4840b02be110c37f90528c9b1d8c3ae850b0df6193432c446588ca))) (q (q (ReplayFast.packedGroup 6 0xee639192b4853b09ac26b90ef077a154c2c085f723aa17b41fd809d01320aac15382a3053a49e41dc802100461b7c92f877d0fce1a623bec3a90ec21df48d3525fa4c2497c931869903be4b821dcc26b077a17b404e927909ae47542fb83fb08561bcc15182ab25c60ea41dc86e91b850ee6930869916fa2dc41dc92af0ead4b8e14e82ab0742497a96ac09d07614ace379842aa55b1dc44c78c970f562c9a1dec79107794a9e15a92b2a3f714ac71f51d3968246745b9474192b22ecc62d89950ee22d1c6d28b54877b09ac26b84311a524aac1c483bd03461d048fd801c8e831bcc14e82ab013a068c3a086470cce1d823a0c615071218cc93b43bd84d6135c1c092a7255634a4218848523a61bcc2c0802300420e2437492ad0e461ce43a0809b075a0ec495a92610d160ef48d352b598262df2956c509003a065495687cf0d164982956cdc316fa2c8c1d18af9161e2d145a982c123bd474e13584d708621bcc8e9527f8d4a2dc28e9c2ab254e0a9c36f829d25561d843e78b230fd64ab494d426b8f2a09aa43ed17505e511f63b890c7131a2c2c57a8c43148909ae3cc879108fa1bb423e92b516461ac41c491d310fa49fc1d8809d1c9a0e242df85c10aae04b486e826aa3a72c8c93f91d307120e8496a861512fe499a009c31b00260bb2970c3b905014b5623e86e1256a10941fd92d525a64b7e5be92dd8ee24b6e4ca88eb25972cd45638b7716a64b2c55552b588fa1bb423e8b23256a4b6c1c4887da5a621f296dd27f0762027472686b10712170494b90dd1c9a1704096826b84d64b4e9648b7c84d72df43ba898f115e2b8472a8b0f04d62dfa4bfd2610c6a007400c897f189d4ad623e86ed08fa1ac459192d323a64b6c1d086ef0dc2088c93f83a1252618d400e924f25694b6e90f831b05da141c27c83b507721d82969cb23074249fc23e86b125a64b6c37792930fd63b74269851f003a10a296dc47d0dc24b5296cc4cd07ea10a296ac47d0d6249fc59191d325a60e8437792d52526147c3f58689078206dc1de92a122fe140496bccb30b814b566568d250b114b4e945831b099a0bc494b85c0a5a31a6403b4fe395de3f8c55e52cfa3e20bca966c0e901994b2e21f899aa573073c4e552b1a50e2c146d78a98a4ff026c726929c90b731ec6a4447d8f321e4423e466d99e62b3a2dfd2b10b8111f659185bf10b60fec23e927f0762027415582a7053a4ae4336863325824b2c2af80cf1fd22dfc5b8926d12b6227c5708e5505ba0b6c1a88cf2a597216c93f83b1013a0aac15392b908fa0a743198b230fd61d8424192c10de94b263e88b7ea57b22845d752b1a52e157a93fc47d1646216c8e983a124fe18d4963527f8b7e2c8c23e89d507421fac42d910320fa1bd43f5927f0d1244cc1e080190e624a8293fc7430a3e0b2a90bc31b137911f659185bf10b6474c90b83b1013a0aac14e92b924f21d843e787e708fa155c958447d90b60ec404e8647054e0aac93f855f0dea11f420b8c07018e025293fc55f0dbe0fcc02480ed2521485e59185bf10b6474c1c483fb242e185495e85572592191c28384f9077649dc37387e70ec20ed4177927f24ea2dfa964c3a10c7a4b1e00e897d803225f295ec615047249da90bc85b242e1bcc37387e720fa456460e85c10aae4af290bc85b242e4b1c2af84850b494b1e94b85c11c9a0fd404b80ed2535485e1d09217258a121437a52c58b061604656810f08ae012290bd20f242e1622961c47d257d19b6335866d0ec14b0637492c090b7026c42d52b9813a393495c85c0a5831b7c95fc3f308bd4af67298781062a032c08a52bb8ee22c9295cc5bf01324a5c2af8485053a0a9c155809d16464ac42cc92a109a610ac1f986df0de94ac693c876107761f3c1dc82ef252149e624184d30a5149be100828092ff1f444bf45bf8f3216fa8fdc6f324f116fe3c8926f25564a9c1c091d32562066c50c84850de616fc0cd9297075a0ec43749159256a14243a0868325360c6c8fd52b5995a1ce41dd8314a56349bc1c085c125621bcc93783810b82068c1d683b123a64ac430a92ab07f610b4218801d00ea18f431a8507063e0e243f386e70ec207fc6e183b505da49fc95a8ed916914ad695a8b1316722d5c5bd8ae505764ade21f91f6a56b1f4c5978b6716ca36ec5a652b183460eb41d892ab071249e400e80b1195a487c2168315090a4ac494d52b38fc21d82958c3bf25614a5e0649296a5630ef4346526fa4de1e44155829d2556474c379876108621f3c3f387e50efa01d495481ff05da4a8e0088afea4df4a9c15382ab0dbe0a74955876125460fec3e78b7d0ee6263c4a9926e943310b4218802114314aae24184d308614a8e95583a9254e0a9c15586df053a1bd4956848325454ab61fd8b7d255a370c15586f509060eec1768b71255f077c86352ad853a0aac8f883b909a61d82955c2ab0f220a7404c838123a60e241d092ad00e601d495492af25561702957c149019225aa956c791070210bc2188021090a120c3b087ed255644cc34252ab8f2246c443ec87d16f94aa6039807507054a9e23e83f30859474e3cc91d2a4f707d414051d3a3a6216c00d82a3016249ec35881dca53f15e422f485b8346066c42d527b8f2a49ec37982a7054649ec0ee8483254e0fec14e82ab2546077c931527ba54e) (ReplayFast.packedGroup 6 0x392298dcb431676353c59449e982e627a298ccf4314f54c5e5a685d9167507be43281ee9de331f40b08e0c942b0b0457d42cb85963bc450a52b1a5622b9a98ac0c700894c4e2ec8b66a6232c2c5c88af4a61f2c345228af6a61b2d5c5a48ae519462aba985c14701254c262808e4c87031e541c05095a12a26ca983c1b521912f165e29305a4c200425e2cb11161619b45898bc516194bfe1a8833ea59316140638e76a4bf0e3c5cc4bc5978a2f8a6c8cb191b222c725e2cbc51869395694b82f29a772d5c5bd8d4f167120de72a8d3a886b0c4c1888045043232b21c0c79107010f961c78aec8703004c1c0861507ca10d42428483106e2df4964925e906f4b4c5be92f70c6e18d430a8b230fd6432441b83cd056625fe6568312886b0e041f280130856134c21a897ea5f737443e6497f8c6a18dc30a86f522be46c4960801b12fd4b0639982b3254110d631986350c6e1bd49608019086a028418c52c18e66087c96052f386364a4a1f2d2610702185400983e5090a1ba48af85bb25e610842af929325fe2c8a979d26107f64a4c5be8dc316e2431c0ef8eb524cf0c6c591525f8ee22634621847d0f8d495e5be8dc30ee2263c4ca898d19a2254c4758c43196e1f1c5b890c70d4a00b41338b7f148e2c3c5a98b7716d201bc7118f7087cb185437a83e5244f49848afc47d24cd28f6589838f15f911f657c838f161d0f9621683e50b4a18f431f857b22be0c64743804687cb16ec2af83e5252603b451c8e8714790f9631e863f22be39dc10e8e870afe489a1c0cb2307f60e0426b83e51a52156497b90ef085649842c086e91b864a4c8f892cf05de077c18d8b7d218e495c23e522fa526497c0fa92ce87032c8c00983fb07021fac2b4907d085610b497d85c100e612cc0968cb325e648bc981d27726032c4c5c08afd16ae2abc95ec2c1071e4af293bc7d116f948be9178b1317022bf45ab8aaf172f0b041c78771172e2eba917cb7d0ee2263c4ca898d132e325c45788eb18862e5466e8cb724ed15a624284830d050e06930930107021ba49418dc316fa1dc44c7898d18862e545878af905820e3c5228f87121615a47f14381a6020e0483e842b0b8201cc2598cb3245d49de95c9302a45f41f42e0812d24c20fec93b85a516fa1dc44c78995131a265c64b88af11d6310c5ca8cdd196e162421992b926062ce49178acaa6072be458792c385820e3c7458b911f0e447c8328cc906aa3b0c01e8ba0a4ef1bd483e92610b7e160c04d92c317932f245888b5516d62bec30d838f24ed2f263b8898d18862e5457c8bc9161d4c061c092fb090a10842af929325ff31cc94c80ed00890e06930842f085a0e0403986e925061704659929318e62df43b8898f19a2312c64b8b7f13fe2a1c5238af916a62d145bb905b16d14bf619382ef25fa263c95d52fd961e2dfc4578cb9145a456474552f38b1633927e6c55f01da44cc9798fcca5f741f421585c100e6134c65983190dea3a1c36986d1043e011c284814700314be60f58ae4a5ef17b469452f5803e07fa979c09b1c994bc65b98b41169e49548ce52ef8de610c2974c6350a1149be8f6926f0b094ace37692b2a5cb2b1c59a8fdf15554b865a992d58c362da2937c63d195944a65ab8ae515fa38dc55740138f32004a83cd19d1631004e3ca8012a02b2c245738ab5159e2c045868b051532083c30d912887cb154c1f243bb8bda49e2009c3bb002527e62f9807686172d242958b56853b2c44571835125d109ae07982f28027004c13580210f220a7420f83f30d62135c2e1838907f61b8437692d50be60c2c1d489f9202a41e42c45015a5da2df46a5926f202a258457049f981e64372185d2d50be601dc01180210b864b84972867b0cee19e418589f925db2df4931c7d11692498c5ab430b87660e242c4819f06160eb415a869907b61c8c1a592e725d74ba43e88b1316922b9455782bb0eee2f0c6a452e9968e2c445568ae301ba0aec7e052e7a5ce1eac5898b4917022b9455782bb22294b9e4cf8c430f894b96011858113f21f3c8d882b507420e8c129801d0502147c1db868a93f32df46a5926f25c61eac1a59159056a0e844fc52e196fa03cc97052e3969246745ab52e1a51646c41798773131e325c91e8b7ea5ab184c94992b582ea05dc179529b81364b52009c26b253617dc2ac829d0bda1ac43769293002643741d440138bda17dc94984d7002617b42fb92610ab22df494985f7255b170c179834b25594abe58280ff15314a6e14e826b24f31bbc699526f96064a1c7065263921e369214ec795053948860cd80cd012545661a88ad0a02b2c4c57e8b7b170240545655095914a33443b98b1115922de484a8afa877b160424284d70862154c2c0429d853a0eee2dd826a87670aac910429d87761bcc1dd829d04d6135c1de85530bee47542f6842b0046094c373915924c60ad43f3878719b60ecc9375263875a0ea40cf8bef2522469e593877d8fa62c721ddc3bd234e120c13584d70bee17b414e91d50ab21ba43be929323e2498c1d8809b0e720eec177526389ae4a6c8f89180a34f09ac26b90ef077a0fec2fb85ed053a47542ac907d0856008c8d3927901360eb41d8925fa42e4a4a8d3c2530efa49841c482b50772497c28482cb0dbe0e8c110477d87121fb493083b90ec209d413b82f32525)) (q (ReplayFast.packedGroup 6 0x30742424bc58042157c0b68e1903711d5e37386330fca1bcc376861507f61d5c95584310d1a01d43c081ff1472391c1898485906e12123abc7e50b32157c3468759164615a64f48e18890b370c24292f724d512165988b41169e4adc5b744838a5615344868c43105a217c3e38ffb05f24c7a055d2cb07ea120c3c887950f3217040109133002612143e7926123621a248ae84d3069628048f88569015649dc5c040ab8fa21ddc5898ae516ea4be4055456987ea0fcc9968c6b0f22498401091330f9e1a1c2b4841f0b45121696584830f221e543cc801307f612143ab86ef082a105c94186e91b862f1474f8b23244e077c92c928b25b91d5e1fa879100461e543cc85c100420fcc72a86f50eae4cb4635929316462f266398bc88eaf052403881ff0eae4a4a72ac3f500461e543cc85c107e6008435886e125221d5c04c932d044631ac18c93008eaf280472a4485a59600841fa848322661d542428483259600841fa875700461e54009909516460fec998850b16fa1dc44ca88eb25c91d563aa8684a12b170409687910f3244cc5009297029228648ae90df00e21dec0ff92fd05e60ca4189475780264b2c010802307ea120c3ca87990d62107437085c1025a44cc8af8099027e4cb4129822300ee0c645be875706961dc44c788af161e3a2c57c475785021d5c84a52df97222be28afca01164645763f583d7212b1d6434444838f22120c3ca92d289071e543cc92cb09064b7c59183fb0f2a42543748bc5082e105430a8023002647c4913863f22ba457c90b816d1de9457e30a915ea44f370c9138e9f25e7077c94552df89064b2c3cc8795212a004c59187950c2a0fcc01086f525be18f431f801d0e661b7c10f9226a5bf18549499227147231ca241d2cb0f321e5401080130c6a18dc00e92df09062c8c31b86330c6a18543f582b30ec2303408a831922bd4b7e96587990f2a425431b879507e64bcc37a50958c2a1ac420c841f083a1b849a68b2316fa4b7c84a534d8c6618545be8771131a20b49a24d6395da358c54f52f38c2a18d400e87332036457a8aec615269a4574979915ea69b1fac31a83d7056600729a5cad503d62aea9a2d34516694d268a48a9aa68f1ca44b98f3ea68b2d145bb8b53268714ac6a7534183d62b2299fc2b7267b13e42838760a66f2be45a98a8d15554c9e15b8760a15342a440d53138486077297cd2f915954bc63f58edca5971e64216519f950e291c59a8b7713fe2aac563919f25954b5e3c08e46a54b17645a24e9f9d3e1aa48638741168e2e042ec8b6a9d3f4bc45ba49cfa54a006a216c79107021b9c216477ba65a0452216c9cf070210b493c801307f61bcc959907d00e6135c989838d25ae1dec3c08ff31d3e0f5296bc55f0f2a4c9c3f38c1d1c32032496b85c1202a1854008927596fe40543e99275071e2bca993d1a72545290604e8a40a6271bcc1fd8ff30fce0c843c385570b1e0bc40ef87951b862dc435492f792b22fe49654e9f9dea3a7c2e049cf87021b9c4e75271843e0c424e7c381085a166493c92f707f64acc3f2807309a61a0c34686150f2a1e1c4e7832113aa0f34950872324e226cc23e87cca5af42b496b85c089eb170434184f51c994b5e31f863d238211842c252ada5ae160a216c38124f21bcc21652798dda0e022dfd31716ad0eee9898b7a87030e042df83bb0bee49e21ddc5bf07024ab41dd9260a55b16fc26b83810d621bbc69985590bda4ab45889305259e2c92956c5ed255a4b3c96dc01125871e5458752ad8b864ab400887711626263c64b9264a0f341e458b52658f5625f68ac8afe8b7f1e441c0879525b61bbc370926512fa2df45bb83fb258616fc930925ea6032df496ec771131a310c92f925aa5872df496e87d126014a1607f8f8692fb49941c086e10dde1e544be8b7d07f64b64214807309664a1493090950c2a4cda84ad25f161a2bdc987838f2129497e5878ac724be2be2942c6330b8204b45be8777131e26544c68997192e22bc4758c43172a337465b8b0f16fe4ae43e892c315f149961c086e10dde4b6c3ca86b10026499494285bf25261e541c086ef0dc2499400986b125b64a1421386b125162c8a942c429250a18cc31e926108c24a440398eb50636169c9548585021e09aa942c42900e64b6494285c11966162418c8461013a088a932c3810f2a1ac44be842724ca498459192dfa5164a42932d2d316fa0fec37786e10b521ac421392650c9614fc3b8899511d632dc4c78cb9192e27fc5878b7f16a62ddc5638b3515c23e5c21f904912c211b42609326a4cb4a2c96f497d8f2a0fec4be926124ca263c625933b96fe2d4c5b49161168925f61c086ef0852134c96d879516461fac76e86150c6a4b4c5be897d0566380c950497d803625f299cc50308c130be6178fde8b7f18cc2c585bf1c9a13f42c05337a5b2170465985a70b054cd606782f28197032c022525ba4b64c3a96dc3810dc21e5404d8e4d265a1bbc2308c6b0dc21bbc1fd8b7d25b61dda96fd1b125bd4cce5898b090bb22c0a998c7eb26554cb60d0932ca65f186c577532d83321702995c6372656170295dccd125754cae0c88688a4bf0b0492f53299612186c58253279e164272992cb511b5e2aa2147c33f051e0cea991cc3113a53b560b48ed4a643258c6bb531f95d6353c57b531d8582) (ReplayFast.packedGroup 6 0x63c06a86309d2b1c947da4e798b1a160267bc54705c132fe07a81288bef1e443ca92d30bed221607a83148bef1e545be8ff30f221e643ca8f0f19ee32fc18d91d316fe17dc77d91d500ee39e42ad85631d2a07e48bf8cb3262a12842e0857b0ef517de3ca8f0f1fe61bbc67b8b770f2a1e6465f831b23a61dc476a8b0f132e33744c6882d18862654638898f192e1c943938a87148e27fc5638b35168a22145b485f70f8e0e2475a8aab0622077c1028878910b17648d490b11d7e1eac37d808b06a61aec448888503be0ac477b45f78c2a1e545a28b3506361fac2dd91f916a63b742fb851f01ea486690f8312a3f3192c5238a870b52159c3188aab0096060a8e9c07523f13b563ca8799197e0c6c4c68c430f861f1430a838918e60c4476a8efb1a3632cc35d81fb03f2475403b82231d2a170425080949dab263462187c50f2a1e644ca896307120c441028b0f07221f0c0c78ed5158a2ccc75a921915513b5618882050c2a1e542d486cd1daa2a1c5238b35086610f45a985810c62192c2d34cf78f221e643ca8cf716fd3a5607685629d133a2457f4bb79972325c70a8be50df62eda703c43f1c0e3a52450c38f041e2284780467981de19e283cc657121241e20c1c18d030546be0688a74a2bf0d4415d8338a2bb2bbc86cc38f1fc5345634b8d14a0db08348364183830604a283cc47308ea12f42894f0f8d5a094a74fc4c7213933de57087710b52263c4c68c97197222bc6218b0f260a258470a864b098e2b1c1a882bb04563e5c5e687c7199230c47858a87148e3c3a65fd25f16ed2f2621f8d4f0d9614ac86f49f996521764597482585660ab2410cb39087e2d5a3a0d2e1197d19e68ea85628c27006467b45f78a5620922ddc5ef13f1120e1ce90d888fb17b42ad4431a3c21eaa216c3570f550ef63e387c3052e4c6452389ff16fe2cd45a28b690bb246bc8d443b98b4a156a1c6c72710450e060fd887c853b078415e8209104102ae15c820f1915004e12986e70156004c2fb825309ae0a741c0401384a60e3405584d700261e543cc842d00420fcc37083bd070215648ea85ed24c22c8c9498bc9245e045a1c0c6e908610a7637082538f220e0405584d70b7602ac26b838104a610bc1c6843125061e643ca80230042170c1fd915d053a49842f980f30906485c981429d870202ac26b825308621e546e1838d25061e641fd829d0c264a4c74f81df25690a761fd825307021e5405585c309ae10bc1c68431250645743cc802300424aac2f9867900ee1a64079829d077226f418d847c8cf31f3c3f590788907370c14e9263168e2b245b98b5515c607ac8fd429d8e8249b48e98b4e84a7094c05584d7070216ea129c7910f2a0e043cc92790d620e3405585c300260fec14e92ed07f6170c14e915d0046135c91385f300ee094c1a5848325022692129c2b50fd60f5c140867f04a60a9434c429d87e6008426b85c307f616048af829d24c220f41a591f125d50a7626b802107e616048af85c307f6489c2f986790cee20f403b8699069647c439192e7053a2b94589822b15950a763d58d4b0539489e26b9291256a184a41ec5f30cf619e441e8076a2bf46c4913915f164d489e95d89a4a2bf170c932923d256a09aa241c7ab090545768d89079a0f22c9287ec67f07ad437e55d820f15d940565be919d16893b56366843f166935ae28f92e887030e0405585ed0bee154c1c684d707f61bb437990ef23da1e543cc8b230fce30747149015002249cc92e92748f031a3c00243818156154c1c684d707021e048778580943301240228586870302ac2f685f724c2170c1fd87810f2a1e641c0841716fa2dfc3b8898f192e1e9c5b886fd25c2495a3c0c41f259516ee37692ee890b2dc49348e3e89074b8c5c0438d8b7602ae00992cb01561e543c88485071905260a49297140201c44b5438d87ea008c3cc85c1004244cc1f983fb0dda1bcc3738dc31daa286421892ab013204fc9968075044631ac0ff83191dea1e04939838d255209ac951438d8dda1bcc3738dc30f0249cc3f3838d06420bc406784828f032c4c59c8b7b16ae2db457e8b49087e186c16091f68907370c5a28b5316d2186c241438d871a20dc1ea87811ad649cc84ad09515c93bd63f2932a9dab0fd401185c1004244cc20d8ff30dda1f9c77a90ad0abe1e0476a83d507b209dc03b509596722d245658b7516da33845574e1995e617645764bc5a54a2da23abcae11fae2b1a2b4cb35158e2d4c5708b4513a22aaa242c7910f32121405586e70de61bb4965879507e6008c010801307f62f142b4843100ea07fc8d387570642391a3abc073234e1f3c1c68e19183a1d5a70cc7cf0f0238623abd1a70f9e185493a863f0ead15a68d383f30046008420d86ed1dea1f3c2b48c1d063e163c51c83129deb47c419090fd132515a637386f30dda18541fd85690b1e49d22b4c7cf0dce1bcc376861507f6157c2b482b324ea18fc9374bc58156004c965802100461e542428799178a2c8a72ac01116252f1637386f30dda1f9c5e284311ad61e0403a81ff1c8e01cc1c68e199dea0f526b5ccdb25212f165e2858f0f02155c51c89bd0626004480a4bc58f0e0c8496d47579ad61612242d2cb0f2a004c05587990dce18cc3f286370de61bb430a802300420fec3ab866f178a10c403981b91fd2)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc0548409145e44ce1c689c2877b0ef406a84638fce2c8a1decb7716fe035437986ed08c60ef45b88dc322662cd45878b5316d2186c3e98c670fa62d4c30d843f158e2a1c52389ff1556467c79c840712a2267c82f89c5216233bc6ae89b31172373c2ba8ed501fa208a899c58f161e2da43e980111c522c8a1decb7716462dfc06a86ed16e203543798b3501aa1bb423186f3168a370c2048b0f13fe291c5438ac716d21f4c0088b8522a60c845558cf915f23ad40ef8bdd12a225645d98c43128e269c1c683bc99f3012c1c78cf89e8b2d1459a8b7116a62da49738d6b8c3636fa231c463164533964d287a8890b4a6c5a9446388c603546b5846301aa1bb424286f316a6164c8048ce501ea2dfc5b88b451e8a2cd4204926c9e8b25444ad8b95113e2c3c7c38a2c9ad730742c98b5289eb0084089446381aa12142318b76890b17b42cc855f1fd2156c85684f488c7159c06a86ed0de64bcc94d92c716fe03541c486f308c62cd460e831f0dda370c21f8b450a5600144af8965119e15cc07a917f062a007c0eb92d7090a2c2c79b8adc890b36ac7a244638a3e159c06a86f30e4612142f7849d1ed644cc6b5802108c54bce5bb929b166a0c7c21f8dc3168a14ac8cdcf5f233634321f2c3e516054b1e5a992c725362dda963c3a107464a9600d92c6a537370c5a28b35161e14ac21f8ac7265a2be27a2cdc3000a258c4da87c48fe33d145f7448581aa4a6c4ea851f0dda370c3798b450a562dc459a84091b5612142e18689036e0edc1e0807725424a9437d926d13561fc45d989a715c20b443d44485881238fc9798484a66309d413d83d6921f243c6ce4bc19782305a996c2c120ba35da7fbcff716a94cae0fd86baa60709ec0b48076a6032bb45668d55152d39e62618e78a5fb2b743478ade84e709cc12852f794c64292977cb0321be3c0457652ed9cd60d448d952cb8d1e17643d589a512aa497c4cf82d7122210245ee8c6d0a92154437f876b0a5e0cec19c8153038a4b2a541ca8324ea29aa975c01b003a252a972d2e5166147562b189bd05e207d48ea42fb8d960bec42f52e7978a2dfa972cb6f16824d0c5a752e3961a2c1458092871a9d4b76160833aa5b706dc344467980e219e2508c76b142124de3478bdb125a1a92113c2a103b6089a2f4c067126e17a2969c16d02de0bba071c5ef0a421a0a05cc0b901c54b2e6ae92bb9f7a48d43f74ff183463fc2955c2bb10bd395e159872f1cad035606a906aa54b0c6c03a82ef251603cc06381f522fd4a8e455830486eb1c6c1ba87b881ab1e4406a87d11fb5260600e89809f7f254c65c8fbf12154a4600f80f2984b1ddc06e8c25131d0b4e1698c7ca5072c2415d8adaa5032cac30d8b2ea4f702a40528660a4f309943d452758152028c539843f08e949be21f8ef8a4d736043b38d40a4d30b4c2a649c5a16a271274ec5e31ee5129629284a485273a7414987c49aeb15442a480df1ae90e3630f8621216227146ae838d0f8942d637f90b4a45f1e9c70a9332a3a705d417a40d581aa41aa288c067173e24242884d9b8e4a110c3634511971214446cd431784460c5a8d4c31b0621466e1028310970b417c37f8b84a2a71bf492f8b85970a46a2122c24524f5423e00c908ea237148c26e50159a463dc43e34fcd8e5e0acc1ce8e5707ad02f605e81248513407c5e68289052608b2252c70b002612927dac5110cc13b7618d8451089a487c51084349dab08343938e9c9cf3131c35244a58e1612946efc5ef09b9231e64b89530dfa446c8ec45f7808200fc36540d58f2a035223ec4c50f4d10c61ac919a81ab17dc37a8dc3245e2dc456380d508621dcc3c8898d18862dfc5bb87c30e4e348c4ff8a47150e119c4c7899719a2254c64b894720be094c23e8b691c46231c62cc5dd0dfa1e9a463c067173e24245c485110302197a23ec59708f9094e1fd8ddf04a510c65638b7716e2370c3c88430905709bc62c44318ee226346218b4516fe27fc5238a87059a263c4c6899719a2254c64b882d128e497c2188b69150e291c4ff8d230f8e1f0c3938b2310562d4c7fd91df0a56062c05e856f05f2022c53e88c7058e0e62218d1c50bb2388c4e18430905718cc76e40d596ee17dc5b8922f1b861bd43c88771131e26346218b7f158e035430a8ed516d2186c5a9899512c620ac73c4ed58b2e17b47e687549cf32b1c2c68ed515f239e49418583089a156c2b0810f008a17d494c8b229dab26345ca899512c6083c3658305086603d42c3482b8f823ed45a991d3164503564a98b4524be26544b184e118e2417c64b8c4b0c2a27fc5238a870b522c8c76a8cc9202a2d4c76e8b690c42035404581e30412224441550158c5e2e249318b9e9dbb1fac293895320be325c76e85910df6454c34140d58c42035276acb4512a6417c64b8c4b13fe291c54387c1202a3b54931c5e3209a1eaa92fc40b0dfa1a9280acb4513fe291c54387c10d8e3b542b2840b0bc2405292bc79116f53f367e6855a82cb06440b281b8a47b149c2c88682a45f1e445bf85f716e22b845638be3131e32e44e492278f322c3a8fcc8d90819474e30a861b16d21fac2f691029f6b37fc36384330c2a39e276ec5a90ace3b743918ed49dbb1fac29385910c661a642dd86829dab2f8c4c68c43132a258c4c78c4b1bfe1b1c8458bcd09da) (ReplayFast.packedGroup 6 0x198430e81ac826f05f409b537d81ba3532992d32515ed11963c884648a531d9427d85289d473a8c59d4465a6b61194623937d1fe60c849b2537f9bae3e1a9bed35b0f0a1f9c7f9537b8fd2320a990cb0316862cec54f8aed07ca2ca455d90df01fe10fc18392a3114e1d9c9904d7d8a6e35f29bcc1f922dd11969ad8ff3184611929b8c4d70d6911967f9846508de4dc29bbc9611a12355a9b8c5a9106e4d9432593711626281c5478b4916ae2b9457e8aaf01fe28f47c38b9b11460d341a78c4b1aae4c3426185e8a6e320dc3ca937116762c145778ad715420e3c1a880dd05b622545ca8fe2a6e32c3c5a2883715c22be41a8838f17362aaa9b2cfdb0f2a2c3c981d27300214b1e3e98006a3f71c5c35a4f57887e14ac44c88b911260b7c9a185730d2a1a5c06b818d1ead32960fc8bd093b3176458c8ae90a56465464e4465994a11942c9935b17d911964ec8b7516922dec5898ca526b62d5c23287e91b262ce482e82c117ee2bf26c9c7e91b2511964ec8b49162632949ad8b5716ea2dec3f284651672417416082bb15fa2e9c572505d8a561a3c82e44658b3a11925d3c31d0f092766652935b0fca4c0c81889d9063e364c1908c93106e47ec5858af5169e2b745538b3101fe0d445d351fb906e4b1c7a09287159e2ad454c91598e962c027a0c68f1e822cac56b91fb15793d06347852b10be242c8ac8951112a239448d895f26e2497c68c8a2d150643446168f4107162ae477f8ad2a58f2d4456f8ac51552274459949d9994a1f949ad89d90b261e0a4eccca5260640c43f2935b258e0c744ec8b0b250e2b3c55a8a990e9627b458049d9963e32943f2935b0f064c0c9638ca50b3a0c7481889d915a14b1e57f8b21163e32949b28b1920621f949ad92c708cb1f94293868b0d0605c40dc809b08c94d96652903126b62c643f2859d258f4d94528937105822bac9638ab2a6e314ac347890b1146257c5d78f4115d5467e1a882bb233e45649b8926d1a554dc6347852b10be4cb644a8d48a33f2ca48cf8b3a977b1f943c685930b3a192c99693710d1e2ef45948d2b153a2bac29582c119ab0e3c66a53759b9a2af29b9c0dd06a20aec295885f121a267c44a8ca31c2a1a8c16f532d958a2d0c5b78af716660e3c204932ca6e32d046968af5154e2cc4561852b071e4d5e21f9356a6cb2a5c1609158a6c31a3c45188a7114a242c4b189b30a6a14dc6cd8c171cfe2eea8acc68f153a2a84295905da0ba3d024ecc2bb22b22c6454d89d916294c0e652935b248b1f943c24ee3a6de0bbc17892a9260532967f9935b0fce4dc49b9831f26c632945b68b6516122b6c5608af3239a27241c78c791e01329641b8ca50f064d842ca90950bb23b8a652d361194a17649b24f418a561a3c42e8bb308121e0492286a50e463d029b9d35b18414dc69ad8c22a6df03240b380f2a6db3e1c559536b8ed62ee65dc82ee9fff2c547ff8a9aa6d31a3c9b3c40926b92f265e48b0a9ad72bac5778d6b15e93b8e84a934d16161f4c7715365906e4d84652934d250e2b3c3368c53153132965ab8a3d19494d8e586934f16f5329641b8a07149e2a3c5ba8afd24ba1a3c652536196924d3458152cb96ca2c24597868f2595354656f8ad515ba2b5c6a88ad2a6bf043c8bf535da1ea1522771c68f00223b8c5818ab5160219b45848a99081233843b58e3ea6b71e441de5199871246629acc5ed0b32156a9abc20f25454d5698a89bca6a709d413b82f2a5d70064975535185822ba26b6c1df1ad90ef63ca83bca69f2d9c9a6c7d300214cb658682c116a22aa407f8d5b1fdd42a621f804b1e722544439889511ca378c1188f971ac211d426090a8a5e7375c182526d8d1e49b48cfc43f1b56279c5378a2f15762b5454f89c9113622544b18f390f761e025ded19f0d1e10fc6d58abb15da437c1608d77177a358a951cd6501fe4a8c49152d7919e2332963c409153633e45745281864247c4425526d957a2cec56b82bb23f70d446e6519f957a2cec5778aa122bb102467c484b88120bbc17680cf03be212a899c1d7008d238621f88e097932c145818b0116124ccc6b5438d8de60e344f18a6b165e2ca4595928115d63cac522438d8d1e4b2c1c691331792269445288b9269a45725e4c68f25962f2448d91fa97931a3c96590b1216a254c963805f1b0243cc96b926d25e626cc31085bf11722f22899c68f25961bcc4af896512c6254c64b92c717f2233c4a389b500be36048798a83009644cc2df8e19087e186c77c5133a16242d48cf804122654b2e5608b4d167e2bcc21f852b26590e36379868f071a26944cf89a912aa23a445c8dcf1886251c02f8d81150617dc75f934d157a2cec5778ed520be0e3c45a835525950e36347838d1236257c8fdc9b123f616fc9a6c61b179147ee85890b50d1e1e9c37e92d7005e00b44f591fb13cd0e36379868f12a64b1c02f8d8121e60e342df8e19087e32746e8cdd11aed0e3685890b5071a4bca879d0f315794bce96b89b7128e26cc45c88a50d1e49b4310865b179205fc577820f060d4b5e75f926d1566327455e526d8d1e17dc76a926d087e10f45398ba0871b42c44b2896317f2251c4da8a831d7e200442c81ad0cb6186c519838ca58f312c48582c115da38645d64435a43e10d2936c5f71aee1b1c52f87251741467e85890b508ea)) (q (ReplayFast.packedGroup 6 0x12144a684a516ed121623286370c6a135424285be89ab0c843f49105243e0c443378dc712fd1216232863510b60c843f4863710de009424284a585661cbc33a83db23e2129426a486f88ca18d442d87910c6e1854295886f150a4d0c48d89231172312c45589b3195e2a44160838f12161f3434786950d2e1b0c392872714fe28fc183810302022e2a548cafd1b762bd2542c79106421fa423286350c6e2ce44bb8bbd05664a6c33a84a513b347c41ed486f90de1a3c5988af52686309c522486f8a560eec57a90e515d60acc9408de900e614943918af90d7b399495045bf90b60c843f48a9105664c84882921f0cde0f621c5c38b20d50eee1608f24871b17646258c9710de45821c5c38b08ca185435e838d0ece1da43c889d90b7e2d9c5a18b5107762dec3e98a851896325c80e9161238a2dbc1fd86fb12752a1648d89b1206e4c3c8cc87c68b7f1e447ed838b0d7a0e344ec868f150a16fc23787951b852a1671a8b0a8b7f0e2c35e838d13b21a3c3b384650c2a38d45a78af516ca0e3c3e98cef136622e46d78aa6871b0e343ca8b76871b27643c884650fce0e3471a8bc90b7e1bcc5fb8ae69483120435a45bf960a2c0c5848b13250e1f4c4628a6313b6288c30a8b0b1e56262c73f8a990e4e209c55a80ff1b5e083c686891b08822a121c6c7e70f220e342378bf70de61e547a2438d88ca16fc323850709f240c43f387910c2a38d45208b4d16ae2bbc5a787d3148a0e344d8875b192e1bec8e24a418f22119481886150a5639cc71a90310a56119430a8c230de64b2c2ec8d6b0582233442f8e491126316c5fc899f00822a0c82d45bfa0621f9c3c8832108ca18540d181a1032e32841ea834b14822d345ab85bf15de1f4c7ab87aa9483119430a852b148239ce57e8d69155d290623286150a5629043e98e72948314ac5208e7395e635a45524a418bb21eac4d2899f1352244445c8c43128e36747fd865b02363baa4eccacf0f222b9494680108d7b2c8457f86bd07161a3c2328a411ce62b443c88b17163e1bb44ec831d202a22b24ecc68f163e1bb48d38b1d13b22c9a35ecaff07161af458b49ad9896325c48589ad26d51af62328791148239cc56886bd194222b418e8eaaa02b4de41114eaba3062a360eb82228d7b185458c852b234e29344d9935111250e2e35e840f168e2de4588838b0c6e18d430980d5151a3aac3478b7316fa3ea63f582b30e0e1cbc3ae4eab81aa2d545bc86370c6a184c30a852b1e6e246c9a18b3705663a443978b7c8717103c5888b7916aa2d1c2d48eab01aa1e445be868f16e62dac5258a8b14062e04930870707153aae2078eaa951b2c94207c6bd2702103c96186350c6e18547f987911f522dec1a8894d16a22d0c3f4861505662aa45468af7063e11bc1d08dc30cea0f627d4c7910ed21a3c818885b266e2dd45a78b31154e0d449a1891b197235227a0c7e50de6149c66687650d6e006c13a81fc881f103c92b8b4316a214ac58682bb10be22541a88d491551103e35e93810c6a18dc30a840f15fe2c0c8d99287160a0b3442d8b01087e47dc41b831f0742466a207c79105761af49c086350c2a40c42078b570a56233446793431672216e3799014881f18d430a840f270640c415d885b0dda1bcc7d48f41169d3ea61a882bb059a3ea49368b2a9f5314ac6dd885f265a2a7242dc2bb202a216c7a0879516a53d0629588cd1c92233c21f92e51ff62a7423780ff15d5216e3f482bb0c960b3434d919f0f1a0c7c7a0440f8c6e18d430a8351270640c415d840f10b614ac46688cf268641743768fa8a0bb405482e485b85762a845a7846f15de216c522505d8a56392421f8795166940562ce852700a64612207c3510576103c379905d057614ac7249373087e2a72207c3510576103c012901520bb4dd45955015999a1bec7278abc881f1fa415d852b20ba217c485899f136225842188e151242170c2f086fb081e29ac4f18a2b2029103e3f4859d0a4e4324207878aa7072c5c58c8b270a560aec1a8885f112a3782666c7e50de6149c6665381a5861e441668795002249cc5bf533788de1e545bf8351266d4dde3b18e6d9cda1d729afc68f163d3d5e4ae8a449523006400e8a9092ef006400e801b12ed2a4600d898891a314d42208e488d7b1194835440f879a1d921c5c5d906a21a5c34a868f057614ac3d59377134a267c4d4891111720b5c4a3916125fe41641fd87ef0fee1fcc35e885311a2213c0ef9381097a2a4420785731eae143484f838b24f93aae5a38b111d561e4493052ff81be176c2a54fc381be152a755cb6b16aa14ac7558fc293871f4c4e151198a5a44626c8d1a71b212e163e98b8497370ae45cd52f7803e4d7a463c7d1118d47d632591f499370da464d524b8602040c080924a93873d0c4e15119805644620c4c4f1031114467a18510a1f33d0c87c49c58fa6271282dcc2b20b5009e85f80269e571f4c795464d8fa61932548c0411521454e3e991528f6f1f4c3db48c58886231221ac31b086947464ed92f697f7029c5fd483d8bde20f272bc20f23a119d633a8e56a31f1f4c8c74fc58fd63f1214ec69705394a9e38d92a6a53f0aec97f4eed843e3bb21bac7e106e933fe18d8cfea2fb140c94f4a058ab245f21fac3f5140901a613f80689d570aec2ec8eab12c14e062958d550cb2) (ReplayFast.packedGroup 6 0x1dc35a8423099a117c71886dd04422ef40a3879a833704343738047150a308c0df85e70336346c03b86b508464afc73e809d056d179e36c900f0e6600620dfcf790e624e1a0cdc6e7008e03a403987d9021a1b540cd831d0442046404e9125019a05040a184ab23ae1e6a0cdc6d501d201cc3ec86e7150a308c64382ef22ea05a48e380cd0336241408c82a724e1066e22f917d013a103c2e082b70f361c1c73e410d8dce011c663819b021a119400c919b181a115490f9125037e1bec3898d1b0e0e03a462393770bce1dfc2be82ef02d203322f3c6e7188e03a47768c2311ea03d42f383690f3649245748b27163a2bfc58b8f87141647121b4c369069123d60668583028619120dfc75f0eba1f947cf410d8dce331c5428c230132043415b9233085215e47c88f9f2425066e373804718461b6436e87230e66483c0868bef085215e468d86b5037e0fec0cd457982764b32214c63b225906fe37386b508aa331c5428c231f3e3ffc3ec81bf11ea42ca0dfc10d0b1e1dfc2bc842900e606fc0d281451dc5066e086838907520eac0d1819b0f261e642c180cd0b26469c9d980cf26114f5e036812aa6131f144d989110aa22c5a919c10d0daa08849eb92329ba71cac37386b526121ccc39883f3003a1b741108d1f1ba634c408893d7834632826e9cdd30832167a0a3c10b028e3284066929d01d2135c03b53658dce308c58e47898f061f943c48321163923d67ee8cc703f20b9c02388f508ca006422a8733243e4d9247ac10d11ea160a9eac9a5125229144ef8a670b9214cc2d985b127a71e9c3d584bb02aa47829e8c79916354f162c2858103424f129e7d3c923814f2e2c793392796210a9e6c5c322c5210e2c7884317a94f2e2c793c52793026c0d093c79a4a47b29e2d1c10226157c010860508554ce62b080f1018e00845ea93390b094f0e0fd8076a7831f6414f85290f721e1413a83c5056d4efe01193bd83ae3e129ddc439087a2e2a9dcc2b912a2256c5ca880d113e0d94118811d05b9335e3f38cd68b7f172c2df53b787be11129dacb4116b617145b253b381862d8c5b685c516914ec67e887029adb35b42a653af88f610a422f85570e213b4e5828ae716122b3c7698a98a75b103c25653ab93661f1a5e5c3a317954ea6227841909154e9e3478d98a74b112c24453a1a7464e842a553a38a5a14ac5a5451788a6145c24553a1818617145b144cb889e132a9cfc53b12154e7615f80d105b94e6637286b4853f4e6c35a809d053e4e643ad539b8d6a13ec3b2939989023e7a30ec76b058a0b0c2b9861d14f92576737895d24c94e5e10286daa7134e245a35395803a4b2a9c9c8cf0ae54e4638b875ea71f0fec2a8538d83b60882321c20f0465132640d8d5d0fee190c08084c884df09bc12751df8572477a8adc041007a456c519464390461fbc0808642a717102463e5389966e10245b94b8d967e2e345b250cd8582407230ec61d21994e1e37184649c8700f47214d9d8bb214ac4c7898d132e3344625882d128e388c6ce8fbb1ff6434432c865b09c64e1a1c2c3d307b247948f8827f02de0e129c3c17f023629b29c2cb67167e2cbc9a18b4ca7070ad43ae538196ca1f5c5ba51fb8dca47ea9bac1f90d754dce26184bd0cb14dae029848a85330a644fa478196022c2c3c08b049fc307ec7f048d18d2a23429b2cf9f0ebd4d4693e8afea69307dc35b533796ea2b948058aca8d5b1ab4009532d87ee1b5a6cfc9a5192e22e46cf8ef8a6432c8454d8b19162a2adc6bc8ae886671bc419952e79af210fc3b38d649af310fc10780ff1af235da965c45f08c94a6e5e88fa503fa01d42145207a40e26f2242c485162d4a063f38bf6a4db087c36d52579a6e006a6fccdf90f8548fe28185070dad487e14f829b0db119c633586710f0547de22e8e38a3671674029848e9ac7358c59d519f8cee1e0a8cdc46501622f2c36c4047808e012436e5199a12a2a92280cadd05722bd2232c6dd181a1b5a207c50109fa1b5a1c5c38b081e18cc3cc846491ef48fc73286f8894b16743f28cd6890b2c649a48ae8881f0e2c3b787e50f32103c2328ff311ee18d431b83211c6a12148d984a5161d461628f86350ec60ad41e085bb0d1115a62b48b7093a32d5c5a48b7516722b9456589d1155d44de0118fa4a1eb05b41ed5095857235221c5c38b1fe647bc3ca87991fe61f9c84a90f5168a2ddc5b88af915562cd42048b0f19f22b1a87acff307161f9c3cc84650c7e18f418f8c1d1bd215ec0508314a12b3fcc3c887991c6a4d926f4c2b3074237a2835c011236541764ff8a47150e2e8282dc9f7147e29fc5d05041809201142c4503195ca2bf415c8ae51b922aba80acb7b20822dd27ffc7650eb60a7c15b4f5796922abc84a8ae516ea2b2c59c8f458ed61d2a792d2e70f553bae7ff8b1e9d572fbc0588ca09d1f012c06e8d6e9ce7011402383149bd30f641e9816f037537666ec87c4916722cc3d54dc7a1ea35524f0c7e713c122ee15c852b1b5e246c65c88ba9b7724444498549058a0b0c89b4d6b858a1fda5e4d1a70f852ef61d3810b19412116295884495231c547474a8580e207ec5e9497f8d76004c35b486f9022357402781e70469216e37688688cdf176c2dfc1ab0cb513562f18d9c888f190c223438b8ede1e641c5448588ca18dc31a83210fd2))) (q (q (ReplayFast.packedGroup 6 0x31e4de80c7240d0b9670c8afc85c71e649d940478b86303417286e718462c9c17186e71846172458d85c3181a367c17185c91ba6011c0298c810dce308c09682e50f320e0c2198a51234e2c64677861b136622e46b18ae887071b5c3a2848e808f1b9c6118b1b0abe156c1c180ed12d6011a1c1c2e5025a04343738c23004634dc7c28205234e156c6da842b00ea134c15b875f0e461e645288e89136622941c18ae89ba7170c6068d9f05c617243738c23021a34bc729916301da03bc73b90e320fa331c92b8b1b0f3218fc9564d9f8dce308c09685c3181a0b948d38b27163a17242c78a9b15d22c6458d80ff0c361e64737937f15fd358e77c8a9a9ab7008c7c24d27804625ae1f98fe685cb04343738c231ae645143ec859b0e360de417287b318aa3ffc26985628e371f643dc871b17261c64077856312d6008c2154c0d8dce308c1718c0d0f222c5c2e28b1a979324248a643a9875230340868791179130361d48bbd025a4ecc0868bc98dce308c54d8b1f156e2c5c58d852d179238c45914bc98866115458a804b081239a25dec6e718463fca50ecc23164d201e59f8b8d0a910ea61d487990f2604b43738c23234e3c1c16682e3164e2ba458c8b1b090a1e2645c89b327a90ea609686e718462c7454d8a5115fe2ba458c8b23058238c4219880685c71b9c611812d163909ae5a6852b167d06fe3128fba825b1b9c62387e5174e04b40118fe708661e0c2cc8c23037e1cac36c82050f2e1e220dfc6e718462c8a0cdc72b164504b637387e50f0616746238c23033604b48d586e70fca2e9c6118c470f0616747f3819b88be47fc04e82e2825b1b9c3f28ba7025a3f9a0b6ce7b27462cea096c6e71c621f943c287830b322e9c6238c23003e045c36b86dd0e461cc4606820503b6066c0df826b0c6e1e641d4816d05e60d2c95493ad143a04b45de8a5194a22bfa5decae90706228c45792dd15fd287631b85c10cf606921c1cf01255e0c120b6d36f01e605b40d2426b821a1b9c3f287830b32308c3c2801f037e311c5d3859d0f3609ac067936f01e60da41c483828af328745a5438396be0d9c3e689b3122222941c1857914d3450c2a68a0b967210245ba457995da3a8c18243838ed64e8c6b143678c4a2c62135c2f310fa0d9c13541bf837e0bcc1bc8c5504d714947ff41bf85ca06ce07981750f71066e39186e70fca1e0c2cc859d174e311c0868c230e7a066c3c98b930c0606cc3448615161e29443e689b3114a051c57c419b8df6007c390826b069609fc1c18799163206fc59c8aaf15962bf45a491bf033506fe54d8ae916362c5c2e786251b3e1eb20cdcb7501fe10246ad8304821b1b9c086802303f23f740cd8f790e761e0c0df859d0b322f420dfc19b1ef21b9c0869379063a008c0fc8fdd0e7615e43c187130e0e1c8c38a93ad17a61bec95a86b91846469c9b281bf234e282c9b78a690c2a17047814a69837a2f22505c87d162e3a244d88c97238a2c9a2bccc851cbe2f420dfc55705e621f4744834b037d066e21985790fca066a2bcc6e7021a07e435c8d370046308c3c1847b17a232148ff845f05c71cc490a419b821a07e47ee87130df61b9c9bc831d17a64ad469b802318461f3c3bf873b1bb608140ed819b14d203bc729419ba56a066c077855e837f26c464b87a9164d066e5e8836d163a066c3cc813d1e0e0da41c487c7037b26cc45c848483372c5c0cd8a51037a3c0457441bd9146229464b89b3238a4974737410d8dce04340108bbd0fca349c0de8d1f037e3dfc846845b0b3d06fe5de87e5021a1cec6e941bd821a06fc22d810d037e0fcc5de86e70d6a1cec6ed82210132081468d86fb0d721f642198d270fca308c73e90b305c60b9c0de8a0b0f323a5c2bc8b269d2f2ef43f293648af32c5c8e28ae90af22692505c60902f204b450541bf8dce06fa73ecbbd0fca1b9c0868d911a4e167a73dd3a31d2d364622781be9a4f2ef408686e7150a20bc20f80770d6a2894077877f1853158c03482ee977b04343738c23174e1e0c69781bf08660fcc22784590d6a1c4c68d8bbd0b3219e47cf85e7242a1c8c8d38f070f8626cc45c8b190ade15d42998a1c977b04343738ba7037e1e141f986b90d6a346c38982e310b611641fb844f08661e0c6978a851846167c5de86d90e661cf49ca8d2718522c6a693c5f31de930a639185a90f3604f473d8389163218942998c28977b04343738ba7037e113c3c18d2f0b3e1e141f986b90d6a346c38982e305ce10cc61182050442179c33b868102f204b43c4879914172c6458d86250a6615bc48d88fd0b6623d659385cf162d1e2658c8ae915362bfc58b8a510a564a8a2bcc8a51172051c54c8b05250e35920a3ca511e010436373810d028e2e9c3c181bf0f12166c2ce847b1ef615e23c4d1ff08be179c110900e8af31b9c0238147174e06fc21987850f0604345428c230b3e2a4403b847b08a611fc35c86b505c61bec2f38019242a1c8c2bc80f5033e3a845748d91136622947c3819b1611179e90f8d26837f3f4c7bc419b960a2c0c3db8b12828f1f943ec810d0dce011c5428c230336026c04c8147027615e407a819f0216088436c86dd0e461cac39d845f049e1ad468b836908f62c5c3c48ae91b2226cc45288b91f0e40dc58241478336026404d87d9021a1b9c0238a851a36) (ReplayFast.packedGroup 6 0x2bfc52891b105822e6455b493583ca002c00b82d902be3d4a1efc7f320660f7c2a6492b807a00fc1b28a1e91931f0c14b87c68fb70c845744613973a2bba21ac32105971fa43c640a18fb61d0c8cf4049a6be224a012c4d90ab500762048a9c80370c741774019803200944a6872b2549006600c801d003600944a680490595010e9b985488073012c83c4025941a006400e801b004a260c3c792a4804b423c0218613003a006c00c87d10ee226345ca80251312028449e80391cda06261078be08073010c30987d1131e325c7358431211e263462188af1972007400d8019125600e449e92ed045647a462781890f8d02863cb92a4804b010c309908f0fa21dc44c68b95188626544b1801d0036006449588c90072028410784ed086a1da416282c312ae1c9c4a780250fee209c1cb80fb0609009600e80190036028421a80430c26423c10787d10ee226544b187690d9601246568439088225dc6038024886b010c30987d1086a0282276cd230e4a13b43664435a11e010c30992a5003a006400d8b99071e1e5c49e40338ed20af415f87f714ea00cc41340a1803a006400d8985126a14fc0218613211e1f443b8898f115e32e464b892b119232b405084351cd639dc3b48e73127a4bb48fa822b23d249f47cb89612092425c0a98e9e9cef3cdc49e8e7387360c6249ac0190036007473980250a6624d43ca92a499b3165c66c4e73a54a006c00e80191cee41042c587950c89381e4c68b95041e26544b186c90ed20c0c17f818b0d2a1b34845882d18e2381c07f810114fa1fbc867906c9c77312c80645b78b6e12ec3d34c4f808642e43094a79a00e29b432d4a198b8a14b462949c19c761b324c0d16b0c4a3e3a4a5c6151489010e506801d003600648478e7321ca010c73583210292260437986ed12ee252c4e080251d42481a4e0c94d0d1e083c21f8c1712ca233c4a78d790ed635924c0c043184639aa021c04312ee006c00e8019189e26244e0879914f214b484782cd1302252c3a5894e9303006c00e86ed2535010e4e08c4f0f3229e400d801d0032262473990e50092010c73e89810c8a253c2e28dad004a165450c4ee3841e0ae407f92e71d2f37141b24c4fa11e39cc87282b90fce007400d80191d4200944a78be712ee313c4c085990f063204376894d12961a3c6bc4c4f97ce25dc4a78019003600747508025211e39cc87280490c3644ac4a686e71fcd2f9e2cd8cd6938339cc87282b9059a006c00e8019127a0e3c5f38ea1004a253c71b80ff114622a465c88cf22d624d43c88c4f25da0b6c06789c113021f4c8354be78036007400c893d1d2e006c00e8019131239cc872838f211e0ae416687e7129a0e2c1078a7905fe14b44518f370d1e4bac95286ed0e0e1e0c94d86b71e822f9c9cd4e73803a006c00c8a0d063e39ca750c58f1ced3a5e00d801d0032012405086e70db939f62ce86f319b139ee2908a349cdb10d44c24e698dca1b6a733cf9d1c463cfc45a9087104537ce2b084d71ca537be26984d70d11374e2f3921f0e6639b26cfc57f034211926b1d1190f8534fe1a591469a1f0524023831d075133967e98f7e981b1dac16d41b98d061a2c0b881b8901f17f452c90250f71003664b8c4b0a5a451c3d3854904d2057c2628d5d1002019c41a88d912e2303400680e105a24ec4485400d801a02dc4074c0d989614b42a484c508121c0a307ce530ac2109c30746ad8d5a4d625decdf3000928065248ce493831664875496b8ada39ba474c6e7184615b45de8149063a1b9c611812d163a23a45918ae90e561b647378205136622940a38afe829304b43738c2302922c745de88e98c322c6a0cdc61916c505260a486e718462c5c373812d18462c743738c23008e35cc3c287cf164e0b340cd890d189624446218943134a388c32c8e450f5613041348789144e277c4e191d08f131b9c611856c83371b9c611819b16321b9c611810d008e42cc6b987850f9e0524593859511d215443c480cf1362325c3d5834b05dd23a67338b1e8f131e143e785490aa214b406787c707124f447378ca1115a288469f92068e8b46b448d419b8dce04b46118b1d0dce308c086812d008e35cc3c287cf0292066c59382cd14ce289c4ef8a9b163e2ba458b87450cb619bc6f789a5136639143d589c30dfa47823a2c9411886250c64b87ab19de0d2c1c482ed115a32840eb80c683370bdc2b382cd163a12140cd8b1b11721e644d98e6e8adb1e5c59141498dce04b46118b1d0dce308c859858f16321b9c1668c23021a04b402390b31ae61e143e789af0b1e05242b68f0714ce289c4ef8b2715362c7c55b8b151636012c3a28f9d0a6616fc3bd887711d222e46bf916b01ea03e418a80311a1d1dee49489a5136616c42d989c327a51d164a289411172310c3e38389194203d48b58b1a8adb2c7458d8b191e0e066e2998b2715362ba43c48dae829342cc373812d021a308c2b6819b1382163c4d781490db21b5c899917d08be0bb404d82f10f3228042aa85c08293163c01186d70db20fcc22c87450c8e27048ea85550f3205242e047459382163c04c82210e8a15548ea456da166163c4d786e70ef64cb4207856c8ef71b9c611819a808f1b9c6118ff3008d1d163bd929d1941011e023831d0dce35cc0968c2316362c742e48b2687072d345ab85c91695)) (q (ReplayFast.packedGroup 6 0x46fe3b587670a662cb455f8aa315e235e45ae4fe38f1e1e4429486f30dce028416693cb1fc646be577853315e13f8e3c885290de61b9c5a98533165a2afc5518ee316b92ebe29486e7057202843c78793235a228c58782b915560e3c5d78fe2a35b370c4854c6995722af46a78ac491f7028447d47df959a2acc5768a970e962baa294c7910fb21e0c3ef858f0b323c1c3c287930a520c741908b1b16322ba457f85331b8a2a6a294c7910fb21e0c3ef858f0b323c1c3c2879301423d3418f8d690a522c2c5a78af5154e31a45ad4d6995b22b5c5668acf152a31a62998dc48a531e4c3c787d90f061f7c2c787910b323c1c3c28f4d063e14a43b391ac8a5302843ec87830fbe163c3c885990f0a3d3418f87930b361e3c57c883718d233cc5828b09160e2a64294891b1bf931a641b8f07071e35a45508b2b157a012c0f58529114631a47f1452992a632e435486a705ba0fec37d80cf0ac639d430282b50a5131a643a89b1046231a43e64d699e0e2aac6b4853316bd314e58c853316351f7e3ec87830f0a1e3c3c98791014246bc8df859318a60c741908b171a1e45745748aff0a5a370c52890e5058247342e287dea2bb2d6c5968abf15462c1c59e8af122ba2d72629c7d90f0646fc2c991af0f0a1e3c3c987910142314a8ebc52d1689314e591831f106e314c5a291d515562dc45638ae11bda07ac50c8b2ea3ab2d6c5968abf15b22a8c6f68b3ca3a32b642968ad4a37f46fc8d7878f014215a2656ccad15ad2ebe1c78baea38f2b3c58191599616456455a51bf8fb21e143c78321164546be3ec8f3d0f0616543c2878f0f261e447838b23063e05b48d6cb5315f22c3c6e28aaaa023026c04c8738a0032ad415d8ab09fff2a6c568874b162d0336066809282170aec581874b15310116085804498a72b3457a8ab315e640045758ce115d91fd658b852d16351f7e58a8dc3162e4d9c5b8455396a218945ae44818fea2d6a024c0491641028637687d90f06120405086ed0e261adc13a81df0d6a1f643c8878f0f261f7c3c281fd053e008c18f83c5106e1ee42e185531a6616540b68aab168a314c570448181421bb438986b704ea1ad43ec85991ce21ee43ef8785078a07f47ff802324a1028638986ed0fb21e3c3b2875d0142026415582a90f221ad435b8d3907f6077c3c987df0f064e6c62385990cee05b492887b900420d2c6308115063220dc56882d9113a316c5a290110a99028638987d90dda13ec3ae87650f1e1ad43ef87830e7212049cd85990cee02827dbc2a905361d7214fd39b053e1ada7a0c5950dd611547db85071e8137a604c8de895231bbc54843cb8ebe0f2c3ad51ab883e1aea8cfc7b9076a4cf28c9c2b3248140b63da902d1ce1454634b890b039a1b2a00ec01d153d40ee456903b17dd35ee2fe8d7aa2970dcc8a2c7e30f7143d69c7848a9b8b03fc6d78dc51f0d32960118ca483670ba40d9473386e62e4c3a690f505dd0df63768fdd273232044f2848108f64e6c3ad86dd04ea1cbc0fe40a18e661f6437687830e261adc3c987b906fa02849e047338fb21bb43c287830e261ad45fb873321f64e6c69783c51a661ee214fc29f04ea0ada502c6011ce207ec9678a050d751f7e3898e350fb21bb43c18a850fbe4e6c14f82b68fbf1f7c7388fff0f72149462a40e981d2024a6b9c479249d1cce37387130d6e1f645fb8c231f8a311c4f28733129e3e12050c6e70e261adc35a87d913ca311c0968d7306463e1410e929b03fa0fcc13d82751ef21ee40508764a26f08147c251338252049c0d491aea25b1d341ed512b87e6339288cc7071ef9340e22f91ff1a050fd69c988cc81cb04a409580b301c90a663ad875d0a3e0fd414c86f89f0b403c36e8f85257e44da397c023003e44cc36886b68e5b1cb43978018a1f7167c60848ed8572378c4768baaa1cb0b046288f00a1c71f4c5ac4edf8e6a3b7a86ac45d247e47b252ec9451286244464b8a6914ba451a70dcadb169a386c5524dfb8fa618646fd50cf82d601da075c0eb012542ce15c8dc8a11f22e4488816d270a4e8498d508da32641fa83bc31d22fe02640cf8223115906ee96981baa0d714b48a185491a82036c069914aa0931c9c1c887c4a083172487d8ea4a04b2bcc5228b08a01b1fac96d4ff38f2a462437c4f6d8d2a3db27e9c3b72419121e2278417090d1cde00c821b04921cdc1564f8f8c7645427bdc45b1ea7160431c8f418b0a367c2c04f03a372482277ac6b70d6a07ec21380769de703bc2ff855e9d4309f40ff4e9fa47e119273bc619167d39ce85f89f69ca30e7c00c40978b12160c22a85a6812b068c72840938126025c04a80189cdb1c2c292875a9cd747941cf83d69bdb03740f582b91b9231244fe425d8e660972458c6890d0e149c2d1433b9de6162212ec7310031074e4588929134a0cec19c85b10f5a074c1f784bb04ba3d6a656caa1157a2cac59d874b169d31d66fc8b80989f2c141608aee984f156c2af8421141b03bc03b49778b2e41da49ecf4d164d051e4bb8ae914ce289c591879715fe2944160893d141a1afc0a38773156e26341058c43223e3512603cd77156d28364bb8dec931331d47c340f188c2349401080f0930b03fc5d78dc522d5260e0c9858292ef3d3486a494f83ae08824a6d169184e45aa49ecb2115d21dbc59187970f1e) (ReplayFast.packedGroup 6 0x29669978af2939b147424749bf9e8233f247dc59d228123361ed83d3032a2732426c45b0dad0a9e32f884d1b5d0896153822490332b043a58b648fb32c0c8ac8a988f232abc5a48b3915ca2b2c3a58b748a532a8c54e8bd7154d10465578d5516910eb658b8d551535042e0858b6883672c5c54d8ad124562c6a055caa316ba2cf45968ad915e202ac55f410b968a2aac5af8bd915c103c65548b5d16ce3e3456f40a18a521b9c3c78b770f220eb43ec8f4d183a042c2c785991e0e14a43c9878f014206cc07886f31f061b9c6e18ae1161e2dc437386f30576202442f8bf9119e25445418d4f18d2017c55081eb0821042e0858793160606cc0508b410a524d2c56a86e716862aec3798b2914de279c0788a9f0823012c15d868f1e6e217c43a895f12a2225411a8ed50d523e5c6b082b1080e20620d9c3ad1e9a0c7c3ec8c1d0f2214a405088fb06e61ccc3dc8d89181e10446af91b70365202615d88cc900710fc67a8d4e8b3f189458d43ad821614a437383ad0b3e2d0c47d8b208b3f0eb42cf88fb15d20eb42cf88fb0a521bcc58a87930a521b9c050878f01e21e44401880891f71f6429486f301424822404cdc31012083c6e18aab11f610fc582838f21c923ee6e18d7712be25948d688cf1aca313a404cabf157a2ad421f86252639200e29486e70142167c3c78dc30f261bcc2c791e9241a29442198c07156e083c7808afe8b3f1e4c08580f101422d045768b0321be1a3c1f290e4875b1e4c08580f10a521bcc37380a1075a2b7c57b8b4327962eba1d6c83711f6042c07885290de61a3c2cf8b2915762a7c9a590df0759167e47d868f106e03c43c885290de61b9c05093cb0b3e2bac5788aef087e1894724459f8a521b9c37980a1279623ec347883701e2167c55c8abd152610fc7a3459f8a521b9c37980a1279623ec347883701e2083c2cf8b2b153a03fc62883028b3f14a437986e701424f2c47d868f106e167c54a8d7915ad167e29486e70de602849e580f1175d0eb60258808821703c429486f30dce028408583ad0f261e3c41b8dc3235a23344518c5b161e28e45b8853f0fbe0e3c5d58ab915620ede4018a92875b14a41d6853f0f2202843ec832106e61ccc3dc82ef05da336c607841103fe007c4df410b875a14fc3c880a1063e0edc208859f02160dcc67f82ed25a603ce97a80f282170edc29486e701421e3c3c980f10f22042a2cfc791075a0edc29480a10b3e0dcc3c9878f0dce03c4085c6f30a7e391c9da810b166a2b845558ac719c22da2085c53f20024a0c2e2810a94732dbc52c8b328b3f1f6429483ad063e28e41db8c1d0a7e1bcc37387b91cee05d42cf92f701e539de1d6831f0fb214a451c87b90b861e3c3c980f10de61b9c0508cff1c8f370c59a8ae1161e2dc420482bb26b928e63d9912c876f0eb418f85290fb20edc5c987b30e9a3b6a1dbc7d9075a307418f8c0f0b261e4429486e70f72318429283b723263dac51c83a3233e192251cc3130622391c51c43b787920edc0da92a106260c4408a82a91c8f007c1114c0f8cf640b238dc60118c1042e596810b15b10eb629486f3162a1e4458d853f0e36303c204879301e214a437380a10fb2391c73b831d19ce3ad497b859303be481c0eb8bef115a04441d6878f1b86212c71f86a90f6617144ac83b3154a2b045fc850b1fbd39de3ec8c0f08121e4c29486e7156e2ba45908aff19f22a6a723c71b181e1e4c29486e71c8e14fc07885290dce028418e8eb50f1e370c42583791abe46dc81d4e4795d22c8458c8aff05821a3c31292b6981f028458f471b81421c6c58f4a5995be2b143a58aa88e372adc078853f1ffd03c652c852d0e3614a4379879101e21b9c05087d90f26457252cc0f11e5d1c6e3c880f10fea1e4407887d902da1c6c294880f0de6303c3738c53014229643b58c1d063e164c97b81b323a2441c0f58e4714de2cf459f85391cee1e440788a6f0a52203c0508a5903d61b9c62986f3181e1dac3b3879d12a632e46f186a905b20b74203826901b23e0273bc04b108221d44738231237a081444291329c8f1dac2968ce116b1379673b8b3c98a72d742968b42981f2cb42968b2894b32d6c2968b40901f2afc2968aba8e372a7c2968aa2882301d4038860b06e906ce67f87330366391a078c5290de602843ec8fe301e230742088cff06e61c6a208c79101e23f8c4ea87d9183a163c783878f0f2614a437986e701422d4c29985350a6e2d6c5968abf13de2b645518a3714ee2c1c5ae81eb215103c63ec8fe30a521bcc3738c530b1e339c99c8843021e044407885fd14b2203c862841081e33f8c629858f0fb2028429486e70de6339c99c884301e2160408880f50ed61d9c3c88645181e137c909842b07ba2b4458f89df14ce2a6c55b8b1516422c740f5804b1bca21048995213813a01d438c933e81e303c4877809d0a0a13dc03a8719264d303e62985290dce1bcc3ec8fe30b1e339c99c83fb01422b4454d8b1f156e2c546078b2098a71e4462951bf81fa29d27f1c5290de61b9c05087931fc61e448df8b190b1e48342198ae9164229443b58767180e2eac55b4c07914e258c603520d8b0216149e281a1238215827f1c7910a521bcc37380a10fb23f8c8df91e915ae48261908cdb06e60bbc38dc5550e3547a629486f30dce02842c78e292795)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c8975213833e04525e0ceed06311f660448bc116061f64906c59922811f665e08b030112011c90687d90b1e3b4a3ecc0890dce1f643c14ed381121b9c5878e311da630e2906c0890dce4a0457f4ed388660814769520b83ae07f25e0c53f1782192c0509332937f1bac4df4bc181122c240968bc0a41303e406991c78a9a01b40934bc181121b9c5848bc1160a324c57f51bf821e044492b4bc197822bfc3f4919f97ee2b3c54c80dd0a56159c29f8ae7106e03fc5808089156a471c89bc04b226e35ba7bac7e913c92f0647d80888ef72eac3b48956811302243bd91bf178247bc57f4bc195ce2f045818a9907162c1c0508b130b9e02248df919f0de22c147258f75159d46fe8df8afea40f164c5f651bf96022f04581838b160e14b40448b0d01421bb42378b1315ce173c8df8c93160a4abc21f85731236312c6d283fb10b62c3a8dfc08908de2f041c58b0716062c2454c8e35159e20dc50c81df22322c3a8d9c1df21652f06044877b178146762cc8bed8dda2fb25e0cbc1159e02243768f7598462bfa5e0c0890dda2c3455a8ae715fe1f9c6428b0515323b8c1998b008fb31f9c57f477b88de2bfa337c8430ac1187621f853311ce246c2b98c1501fa41e2044c66f161a0284589877b0fb22b9c04487cf0fa62bfc5848599156a187456784350de62f0230ecb0515323b8c79e8b0081130224584866f0b321f643bd8b0d16162ad45e0861d15fd2f065868b0b0fb22b9c3bd8b050d1e2c0421f8d7712ca233c3d889b5a5862c1a30ec6f30a4e2b9c1078b0513b6298c8d98435255e10cc567883726c20d92044c7d90ef62c2c55a861d0cde1dec3ec808916022c1430d89b317ce39ba30ecb0d15ce229445c8dcf1daa083c58289db14c64abc30e830281131dec582861b0fb22b9c5868b0b0d1e276c531843f18ce022445c8dcf0aea404c5e04089961a02845898b0b0ef62c143478bbd0e4e186c633843f0fb22b9c4ed8a63144625144d98e231f3a3b045c48ab5173e35dc044905e8fb31dec5828b0b01422c4c586866f0d1e276c5318a2315fe27545f38b09156a2a6458087d30c36012c21f8bbd18ce3ce43938951107e239482f8d7f0f0a26cc79f8cef1956208a3c2c8b91b9e15bc2ba8c17017e46fa3bdc66f0b1e1dec11c8afe8ef719bc2c78b0b161a1a3c573877b0f9e2bfc72f8cdb26722ad454c8acf0cda0fec10793b90d511dee55a8ae725862c1c337858f161a2c2c107877b0c2a18648f68bd5161210cc07a8c1712be259c63488ab159e0c147f48a508ef72c34573820f0cde163c585877b01ea16142198c1712be258c63489b5159e38a4737477b961a2c2c3378ae7041e1dec3798b010b1e2bfc3f38cdb153220dc336804b00d51dee2c787830f9e1f9c528877b182e10cc8f685850c2a03d49798e6e8ef7259c4b188ab136a0c147ba8e6e8cdf2bfc1c58b070ef62c2458185c50cde2b9c586852d16161a3c18f87851602102471f81df1d6a19b23c2c7e70f091dee3378ae707162c1c5868aff0ef62c0c2968b0b1602482458290090fb22b3a3bdc31f08d519be586838b160e2c2c5818a990cde1dec8ce8afe8ef70bdc586852d0d1e481c3bd51e98cda42ca8ced00906422c14235920916011dee9058ace8cdf2c2433787d323d119be17b8b090b8a186457f8b0d0a5a1a3c4ed8a63144619bc76089071192209c0508dbb162625144d28e23233a1dec905c8371b8d19be30c85c50a5a26cc4d889b71b7623f48a78947109e1c0433790a902691e163798784a41318946df92078b9e47a60508b1298431bb461051d183ca414446b51a59cf246928dbcc431d8146b6278828b1045467e30c8b0923961894582519d8b9e14b416689db14c61eac3d386fd23c2057c0aa854b121a232c38086250c322c148048b08a2b3178c06d8d4ca25b0874022447d8eea263c64b85e108fa4672883c8c709c22e82873c1810359437e31081810cb542a631090e6801b312c0069142a0af0afc06b82dca0a31d9c3b58fbea07716348c64f5388aa16447a95031808a409e09d80cca00318542c048038d1e200a78fd3d70a9536462b38f1e8297008c6c840ed8ede08aa049c0ed012505060a08092827704ec0494145828a024a087c10f012503260648092804300840a5401f803e052a089c01f0225045600f8114822f007c08b4fe3959621e459c4fa7955e2b2c66f8b389f2b23d458d4f8d8a5a17342028e0c9f072b5c5a58aa101ba42327a3d03116913d06067914281e303c45a14f2f8b9e36b278fd325263e15c46a780ff153907760fc81dc9db72c8458c8a9b156e2ba49ab8b149d871a143bf86889d3f083c4528877046204741814e77a48e2d0a72bcb1315fa2d5c6e28aae9c8f17646aa41438286024a074d37901d20bba703c52b1f2a1dd2482c52b19811cd600c8735120915063b387a70a821a926cec98d1b3a310c4644dfb84d23c7a68ac995131a381c4b18b95105a395c6bb81030ece1da468a90571d86209a67ec5c91bf531a615c868f1f4d13b610788751146257c4d8822d223e3b542768bfa86f70dec1774085810a021c3944c518fa6186c2ec9161121a312c4888c43128626943e388c91f3a1eac82888be981f0ae40f590269443008c22d8ce48aff28842bf4c07a43a0e8c36e8e9f061e482a2bfd2290afe3a1a5d7c1a32335) (ReplayFast.packedGroup 6 0x5ec39180950d7e2df43e88b710dfe291c5438771131a310c3e28b9d0f862d7c3168799161e0e44413886d07222df43e88771132a31c40bd82f7158e2fec555804b1ec5025659a8095017f1cc44974095966a0f0c37480bf089e119404a922b0b5e4c0c4d7c089074e260418945af80a639f204ac0951555065e3e88ed6812b113c37486d716fa1f4404a8b530e460f0c3ba8053131e26346258c4313162f345b483890e1233641fd8b4519462c8c6398ae0817f2cd437480bf032e09749368018832f014c555809516a61ba40cb8ae10b5e26bc5be8c130e1233641fd8b450a5641d2609cac7249e1dd44c78cb916e2272458749af9cfa022497a8b688b5f1ba41e1809516a60e9c18987990dae2d7c39185af16fa260618f8b228b5f1f443ba8c451739065e933922b16fa0f0c18983890fa21dd44c68c430f8a1c8c77740bf88662cd404a8b53158e2aac0cb8b690b5e2df49278775131a265c668882d19ba251c95c92d51c0e388c2ba856f16e24c6401e80bf0ece14d437f86fd0062019c8fc90c68b5f02545a98b6924562b842d78be7164516be97a8089168a1e642958e4716be243441681be832f014c37d85270b5e26045be8ccd0b3a1f9490680191996065c921842e930318542938433078602545a986e90df626043ad87cf0eea2634621882d0f8e15bc1c4853306322d7c10f8637003116be29380530dd21bec2d78b7d13021d6c3f58b2293030f0c39186d506321f441c48c128b5f149c2ce87e5241a16ba1e1c3c3164516be6658d290d050f0e1e1844f08a610cc07a809516a61ba437d85af16fa26bc8b985270fd606d40d0875b0d121d9439182b50b761f444c08b5e935f03d45a98b6925aa1f4c74045afa4821f9c18f929d225a0c421e1c0f5012a2d4c3ce86e90df636541e18193033e068402280530dae1b74391830d164616bc5b492d50fa636844c0877516be2df44d792dc8b5f1ba473e852719b21c243f5841507aa22c43b2923304ee47942d743c384ba3bba04ac6e908aa365404a8111254502563ce86fb012a1ba422a805315562fac2c48585168a18542c8859516d22df43eb85d92102263c4cb8b231896251c639865915c2142c06e90f4812b1ba422a8d95012a097436d821f06120c3c0588dd5067648bc28e87ed07861d7a984c6fd148e2a1c4ff89c5161d13ee3ae84fb0e714bde6428b52a5eb0b343259302a5e747bc59352eda50a375e6eb8c9c9ab72be45a980ff0dce308c570809b25da008c6ad845f040a1b5c1b28723114a26cc4c552ed81321f4c57c80ff0dce08843cc86d916be1c8c4c052eb8fa64b721fac5cf01fe35941fa891b0586312c83552e9a0120c845a9846b01fe2cd46bc843f0ed6343296ec38b1a1e4b6e3cc92cd80220222961c2b523714ade0258aaaa2e71fac12e917325394ad63cc8b5ea5630c7c68252a5828a4c2c3cd52a384ba2134087529d84ba0064159875ca37f116c22e91bea53709743af50e78fa24b545b48775131a265c6688c43128e4c647118f9d21ce401c94d50e7a5aa1f443ba84c7132e251c98c898d188620b44ca88eb0bbe4a6c676843b13fe2dc42ba86ff1002412c42c811f21cd4a6e3e88775131a310c3e188c90f8e334494a818b1d062dc437f89ff268d4a565b886ff20b949463f5851f25d218d434c849d24a1377e3f58ddf0d32494603b85bb2019493e3eb8b68a4931bfc543910716ed468631791a0a48f1f9c7a7524187420e8c00c451987420e8c00c839b0fce3d3c11c9241248e362486e928b1d6a0ed428c85550aae4a5426e524783fe357c5f781150b1e0e2c3cd52418fce052403a836f056a4a2c6c281f5037645fc4ea80c6a4671fac8f883d507a606dc15a8076a45f1ba428e875aa3d30e3c50f51b3988a31da8cfc35f19360c6c1cd8d05062206641a482a103b609bc5f84199a33e066400f519f81960664010513d8b1611742c050fb89ae10aa814cd230e4a44f260fcc1f062111de2048767218e354c0f581ed03ca3ef44088d5d098e13042a8847701ba0132769c181035d3aee5678089162220dc84b4c818ee232642184c378572447a608c725186d1f6615c83591d7635621bec6a120510b2e18f82ca81132bfc1be80890dce320458187d918461f9c567878d18222ad4336831f16162a6457390b31bda22745808c5b2006355c582437d86fa32047698595250e1f6454c8b0301121b9c57f8c23159e355448b889f250247a4573437d99023b4c2ca92870fb22a642ce8b09160602243738aff18462b3c6aa8911134a245c424890d105a03743f38b0501422c4c1be846f0df62b9c958922f0ca600527fec7e721f53b4e57f8ed30b262c143f28089025a1b9c640919f16053b4e54c8b0101422c4c58487d315fe46cc4d28c81160602243738c23159e03740508b13245e1bec7fe8913122e2ecc44f8ed3161627f455a4ed381121b9c6118acf19022c0c2378ed30d6d3ff66408b030fb215447fe83fb0d6a2c2a8d9cc81160602243738c23159e03743ec8911113215447fe83fb161611bc35c8ed3a3662b9a640cc8115fd32362cc8c8c9903022492086e324661f9c2378c81190a16647695241a4662a6404486e70fce2f9c9408c8516022ad43368ae7106e012c957806b040a30e45875233a4660c8457f523382920222915c31d029148a618e831117de)) (q (ReplayFast.packedGroup 6 0x1bec12e9173095a2c3c1e18019095e2d4c0cb90e715c22cd428e922f1d0a1d7c1e7894f17e112be1e18019061a331a1e1c25d0df60c348b98b6907862d7c92782b30ebe142c6f5918e895b025457c86fb061a45cc5b483c316be493c30c8fae87871bec18691730f320f0a1ccc09515f22c3c160838f249e2da435f8775073226321e1c09515f22c3c160838f249e2da435f8be3131a310c1cccb95208e12b20cbcaf9249e2da448c92d5032e32f43ba898d132e33446218b95105a46dc4a38e23119224ac7a1929509de2dc477c86ff11690c3604a8af90d7e1bec3748ac7061a1ddc4c78995131a325c6388c430732004c3e8828b095e18545438b71100a097400c84df078616bc36a8b690f324c22402ca87012a2be43748ac70eee2654638898d18860e6414587d10d7e05ec36a838f244d12be04a8af90eee263462183990fa229149134399900a0c34257801902f62d7c56386e9166a1ddc4c68c43132a23ac4c788fd12321f444648dff07da0e6494a43ed80aa17546ac81550b6a16cc1f684eb092a291c81e4805861a12bc00c817b16be2b1c3748b350eee265c66e898d18862654638809515f224643e8862905164a542ea8d5902b6057c426428b872a0a2c5e644af96be12bc5b48619095e2da4927877709be26346218cd1012a2be4711866b92323b0433544af89be2d7c3748b350eee2634621898f11fa025457c89190fd61f4425788c90f8e0e5c94a85d51ab205542da85b3092614cc8698b52895f1f4428f809b16be025430a862516a6201486984af099e1a0c2c58b4516e21f66296862d881240d22d7c51f24a213f46ef43c3812a2be437d8e7f0c563b045a98b5f16d21174928428b966a082c1458980861b025457c86bf12320a0c1868389073a1f445f1898d18862e546648b0f0582447c1e144ad8fa233243e389190c420f0e94a80550da90c361598099013a025457c86fb0fa22f8c4c68c43172a0c345a983c31d820e5c61b8b690f8e2b843f592c10c2a18ac292880516be47c425683d70f321a0433f81b725590f0e5f1898f192e33443e882830dd22cd4563891907862da431692951c4642c430c85ae8dab291c6a2462d97c6265c4a3898d188626544758cd10fa201f4041861f17d237fc73386ff16e10f0e1868b5317c6265c66e898f19721f44159828301321ba459a8ac7012a2be448c86fb0fd64b0429283c3252a053c3ec807715c20dbc1eb81a70ce61a0433f8aab2386012c2af812b01b62d121e1cbe3131a310c3e886e9166a2b1c04a8af919920f0c1c786290b5f489c5af430d97c6263462187d105660a0c3748b35158e025457c89190df6439c73f92c10a4a0c3494a862d07872f8c4c68c43132a23ac3e88dff0733421c555430da1ce1fac5f1899719ba263c65c87d1029e1f6403b8ae106de0f5c0d38aab01fe426a04ac6fb012a0f0c1868b53164616bc5be87d117c6439c1cc898d02f618bc621882d0f8e46840c585330aea2d7c2199251203600621ccc92f012a0c345638b5305ee24643e88be3131a265c621882d19ba1b545708c6b073226bc94a43998ede10ec3168cc9211208ac1cc883b118531ae5f1899719ba2634621899511d61f4448c804b188a4a5421d87fd08e931161ac80d91ab2057468346d5812a0c345918ac717c6265c66e899511d631c44c68b530fa224bc48c831b0daa4a540308aab009631140ef8ef7180600fc5fd492f812a0c345918ac70b5e2df43e8892f17c626544c6899718e2310c66e828903be26bc570831b1556311602582ed05e20d2c0678d591827057409549af86b235640ae81611099260695b8232925f2d4c3e88775131a310c464899719ba265447590e70c9601ec48c89ff16e21bfc5cf8855120206bc8b88aab009638ba48cc6fd16e121366838aaa8dab310c21d87fd256e11d227cc5cf10890c3618684f90daa044418c8ac70da60c4c21983c3012a26040888319040a1bec5be8be3132a31c44758aab009608cc8bc84748dab1b5427c830d08ba10cc04a8eed00320c6414180f5237e1b9c5558b7d158e012c3e88be319be26544c6899711d6310c66e8475025232ac26087fd10991b5627c830d08ba10cc04a86d51dda006418c828301ea46fc3738aab16fa2b1c02587d117c6337c4ca898d132e23ac6218cdd08ea33243e381290982060c426c15925291b5608886d50fa61f445b4842916f91b5627c8111062626045be84f902220c645638095040a2c8c6398aab0daa2b8227cc30d243a2c8a186c30d16450c3e18786de87b318e431d8018861b0f0c6cb809509f203d4088810f1556213436f901b0dce2b1c102830d061e00645be804b09be1ddc4ca898d132e31c46218cdd0466049c09482af034e05641ec83d10f9e1fac1a58b691ab206a4263864f0cd7232494a44f987861bec2c485850cd62da448c8389248213e431e8b5f125e2df437387e70eb524be8d98be292331bec2c485850cd62da46398ae1012a1f4c1898319158e0c7c1028b7d15561b5643c81eb16e119ae31d86390cd64b0400c43c384ba0f0c5a9811112322da431d8589125e2df43e8825d07862d4c08887230daa0c641c490b892332c8c4978b7d04ba0f0c5a981110e46489436a8c6b12322d7a497c25d07862d4c088922b15c210a45b492f5135d0f0e1e185af8dce4a0459143c384ba) (ReplayFast.packedGroup 6 0xe2c5af852d0b9e063c0cb84ad13fe24642048e61155624344898c4b1222232c47589431e7e16c432c88f1158e143411b849487db00145be83c306422d1404a838b16be173c0c784ad16e240242358b531b7e2cd21e1cae1168a00145be809507162d7c29685cf1b860f0c5b48ac707da1bcc59a8e5d16e10fb60028b7d012a0e2c5af8b45031e1f9c0cb8dc313fe1bec1f687230eb6291c543850b0b9e463c4a2894312222f6400643ed8a5a173c3e18df91366244444982d122850f0e5708ac7000a2df45b88b45012a0e2c5af852d0fce1bec55580530e962cd43798527199a16746c9875b1dfa1ce20c7c00516fa025430a818f168a0e2c5af86190c4a14b45b48b5316e2364c8048b3515c22b1c3a58aaa831f00145be8197095a02546e1818f16d22dc44ea85990dfe2be45238aab158e083c1e18283857207ac63484ec831f00145be87e7012a1bec30c861b16be2d4c72f8c850b1e004c071ce292671001655580951b8612b40718197000a2da459a8771132a258c2fb8997128e2634621898f192e33444ff8b71031e0a0c71187c724924c2485487991dcd0a0e0cb84ad01c600145b48b350ee226544b1898d18862dc44cb818f012a370c2fb8cdd131e325c4ff86212492177c0d587ab02be341c563418f895a02546e18c1081c7065c3b884ad012a370c4c78995131a265c66889631886251c2fb8b71000a2da40cb84ad1c42325c23389ff12321bfc54380e30302441c2ef815b0f55038e2708e2101c6188488388230bbe23fc7da40e39c46414c32f40058df602543f580050a4e065c3b9898d1886014c07186150ede1f0c39192a10eb61a6415980d516be0fb45a291b90b2e1a3498381b7003201dc2818a34800b001459a40e38fd61dbc0cb84ad012a370c37d8ac70ee6263c4ca898d192e258c62185f72052001459a852701c60ad434c87650e4603546ff87c50d92255c5af818f041a13ec02a85d51ee6016a071c005166a149c04a81970ee626544b18dc3095a26346219029131e312c55587eb0ede1bec1418b4501c613ec0c78dff07da14720c7c76f0df6063c31587c50a3b2d7c39180d50eb513ee04a8dc3095a17dc4ff924916e1038e1418b45029e01dc06d91590a56450c5a98b5f0b22038a141d1b92205001604a81970ee626544b18dc3095a263462190290bee23ac638898f158e2aac3f5864b0ede27fc48c86fb08ce012c37a8283055e0ad41598ef70466070c107820d09f61d6c3918dff0f8a0014363818f252a01549dd863100b60b249cf44fb84ce142c292851f1fbe01dc00c86a3029e05ec82d42839556065c3b9899512c602546e184ad131a310c814899719ba1fac48c86fb0eca1d7427d85250e460a0c1558dff0f8a255c0c78af9252a3114570831b246512be2ea8ec4895b02545bb44638d3246e21f6c52d0b9e065c48c8c4311961f0c3e388c90e0216c40c384eb07da4a520cbc19724ed0fd665888a6832f1e8404a8dc3032e2aac93989d516e22be45638b77041e0c341e1d2e915c10c3615c81eb05b2226c44a8963172a255c3de8baa832f2d1404a838b16be14b46e18aab032e1bcc59a8ac7061a2b849398b71201210245a98b771b46239c4ee430d832e1bcc59a8ac7168a02541c58b5f0a5a1d2c5b84197a4e62d1404a838b16be14b43e78dc313fe2dc437f8a47150e2ddc0cb8ae1174e10d48048af90b3a2d4c59a843f07e9065e04a8b71168a0e2c5af852d0f42370c0cb8af9063e11ac145cb350e962b1a0cbc2b90ff2425204ac09515f2065c5be86e705161e7c3d087d316d248340968b4515c22aac15c891507850a2e555809515f2065c5be86e71646308c57082b9061a26cc44c8ac705162d146a18b708517065c5be920d16d20254145825d0dce308c3f38be7260632146ad8088861b0c3404a8af905161c8c0cb8b7d17220f3e3cc8088861b025457c828b04ba05ec391819716fa1b9c48c8b5f1646308c3f38ae115560c344d289b30f861f145ce8629072a2d4c94a8c8508622d12186c19716fa1f9c373809515f222e4186920d190a2da46fe8b52861b2264488819716fa1b9c6118ae1012a2be415c8b4516e203742e7852d1b921a8c2a7428b832e2df4231819716fa1b9c37d875b0a160c3404483cf16d21f4c0cb8b7d05162aac5b492b5032e2df4373809515f2463c4a2891111722f646fe92f716890f3e0cb8b7d061a022404a8af9241a04b45a2879915c22d7c15c852d155603748a1890d122e217c44f8dc90d3e2dc2186c09515f20e3c1868b691556065c5be812d15c20d449068b450dce025457c8b9b0787311c5a9430d832e2df43e992f5051723a457041979646065c5b4828b0fa21c8c04a8af90eea1f444c683c318862d7c5c89226832f025457c830d032e0a2c5f181b50fd61f44391817b12321bec4c7898d1896325c6218b910f862f345878615072a0e6434487650b860ad43d591b90b762d145af91430c52057c94a4399836a1fac3a385251cd50a2e0cb817b01320c3404a8af90d7e1bec1cc8b690fd61d6c3ae8ac70a4e149415a8077148e2a1c3bb8995131a31c462187d1051635141c4838f161e479409e8349049e076c36c4399879e2d7c3eb864b0eea2634621879907310f3e3eb809515f21dd41e1c6190b921f5c4c6899719a2310c4a38e23200e19aa0cbc30d012a))) (q (q (ReplayFast.packedGroup 6 0x390209bd2c7163a1f9c4f98a3b05be22bc65c83510dda11bc1998c8515e62cbc5528b4d1d160e3c07f915f1c6e2f946b08499038a22a466e88cf22d612e456087f70096213c09b81288a8b2c6c2378af085bf32e464b83510a8a167443f82df101e17643e98960901f2d94237919915e50b7e65c82df192e167440787d313922b02407c3510f3a203a43fc59d05be325c1a8879d1db2203e3ca8f248b3b151416f838b059a1fa42ce880f16823dd43718bf71926086a407ccb91ced16762a287e905be0e2c5db8cb91896254c15d880f10fe1b9c3c6859d0b2627944e58a13003a2a74550852b1b4a2a4c6a0854d1216178c7eb80d71edd279665c82bb06a2352243fc54505be0e2c65c880f0fd243fc1a882bb17fd203e1a882bb063e2f9416d8e7703be037455386e30d723dd477e4545962e32e41a882bb1bc10b7e64b83510f3a0b7c3fa8f9516362c5c3d6887f13be289c40742df992e0d443ce82df276615143d689610fa63b6451d89f30a5a203c43f42df85be32e41a882bb0fd2382c18f8be503be39dc62986e30d72279477ecbd1004644aa73bc35105760b6c5f282cd13923ec49a54e0b85be1fa47a74c5398a62d0216fccb906a20aec16f8b3d1a922a8a2a2c79d2766151216fc2df197221fc5a08be5168a35c60ef911890ff0d4429685cf057621fc629ccb917ff3524553487f992e0d443d686fb18961bb470586b485bf325c1a8879d05be27ec5a18a4316ba39dc62987ad101f1bf437f8bb7115e32e41a882bb1e6e235c348869f1eb60a3c82a887e85bf0d4415d868f12162ffc59e82df101d1516871896085bf32e44a981eb0a8a0b7a5ffccb906a20b34296934b1c812ede5338efd14de2edc54580a3014a32e43f38be514ae07ac53f86ed08de321452f8a7314a603fc6b89284976f32e402c805500f601f402b8079176e416c4e48a56976f1f440038c9706a21f443d585c31c2a1bec77e8a6f1bee29ac051807d00f601e402c805500ae32e41a882bb17ca0b6c5db81df019e0fec7ee871114c229cc3b9843f17fd3bf665c8efd01ba294a77ec35105760b6a76fc69f22253b5e1f190189d93131426187ac897f012c7ef914d098212fc3d64ec58baa3562740cd7106c939f637080d4888f09940f78d5d0062236c07c84472211399e3498e5d858e217a717c15b02be04aa2cfc27b02e601da242cb190b3e121270dc3670f8537ae2408aa715ea45245a74d8f8dfa363c92f44358b3a10d21b3c3671635377e2908dd5884612426d0ce1b167d31fe3788c7e9b273eac81343cf86a20f3a6c5c999018d35b619081489ab71e5c0444d438dce30e2694c2870dfa1bfc78b4d1f8f2a3c1a67ac2b700ea3fca671c0a1234d31366268fde99c302241a888b299b33d146704ccd9a1e0e2a071c58f1c56038a27ac58f23da16140d084f498d331a44af461d887e226c65c8963052a1872665cce3186932f63b58d78996306d47354c6b8b3a2fb262ec0fd01f22e2a3a2c7451f7531162cd923097e710cc75c4be992a6312c6b686a8974725444ac8bb31886251c4d38cef1f3a27125cdc5991fd128863718a20946b1b8c35a4981819e26024d7d24124e200624c1c5930b1e030c3ca85930b1e2f124c0c34b003524be1ab90bb13e124660258c0287d70bc40fd83eb05dd1c7e3798d1e8c0f4494764875e86f339d41bc86068e3b337c5d188788c0f39d40fd82f31cea07ec303871f0ab21aea216c5c90859023e03a871d011d230e1028ede909b1f3c7a7483b9b0e3c5496448098b2643c2402c5931c72161431d84f5a38213d421585608e8f175440d46d580ee46e434184d30ab51b2e4c1868a8d9313d4230466b836a0062313c68f0812317440445bb95be2d745a18a711551086e7c285bb013a026410d92cb270e0fcc7d245bb9f263e122d7c5cf20d5157655180dd167914ee2c991048a3b2dc45638af913aa4a0411c858f0dce370c5f3818f148e2a1c4ff8b77166a2da45558b530fa6186c21f8f3912a2267c3538de30f52077c6c58ae08a33254c64b86a50f4e0fec9e6450d8a66189c07e8570801b173c00644fb8bbe3562256c63b17e511ae282873887871e942a442958d960a543634197a6ba152416182c512261fbc4758236831f2c8c25680951b8600145be818f032e0f0c570846b166a13ec2c7859916a62da421f92f50112143457c831f07360c4c18880f5040a33d42ba450d895a11ac59a800516fa065c27d858f16a62aac1e18ae11dc62b1a27dc46b166a0f0c570800516fa065c3f384ad012a370c4ff89190df630745638af9041e0ae427d8b53190a2aac99c804b0026210c5af80f506ca01ac45181eb1972242c7b68a3f14fe3af429d907289f700145be87e7183a2be4563846b166a0f0c57084ad1dc62aaa235c00516fa2f9c0cb43c3832e00145be832107862cd42cd878a87870f0c48f89630f3a00145be8197095a0fb45a9843f064202546e186fb0d962b1c102820f15f2146445643c3955612b40028b7d032e0fb45a9843f031e0f0c77c8af887db163c71443c38f3a00145be8321032e063c3f384ad0df6339c28c83130b1e03d48308b52832f065c59a83ed16e1065e0028b7d07860c845a2809507162d7c29685cf031e1f9c0cb8dc30de6397c5d38aab16a62be44d6855c87db2a1c37f83ed16d200145be8b45012a) (ReplayFast.packedGroup 6 0x292a17cc2f90c871e5452342538c3600f4020857481ab1afc01f803d00820354525878b147e1a3c60b895f12ca254c4678643145e220c51b825326b228ec30d85749107010401f878b147e305c4b288cf007a14cc31285768f1703543768a4a8c87159c8ad43bd9fea285a06ac6bf0ede035417cca370a660a9e3bb8db121a108be1618d6a844716cc19787c6820300844168ffb0202310c48287c711920be4876420381422d82100cb9114b21f0a054ca3d1e8e31ec3e240a79c361e6474440a58d720fcc5e840a38bc23c6203ec0210052419c028407b804200a401d8ba08043008452b40798e2631846bd40598bf6249202bc3790ac6109c62a82f280ab071465a402194ce01e403d805700fa015402c820114c22a1c05380a300422a2c0548a8f17c626546388233041e297c3e880a50636296c2798882814b294c03c807b00ae01f402a80590402298405380a300422a2c0548a8f17c626546388233041e297c102899719ba029465f83148153015c03e805900f6015403c878f20b901b61b992888043080c5338201014a008452d80a914d6088c65b8a8307f6038c5298a6f0716037453b8d0700da450a111c07900f6015c03e805500b2299c0108a5b11ce23bc0e2880d14c6088c52f831f08de0e6c188905b040a08ba111c07900f6015c03e805500b2080453080a70146190a054c07900f6015c03e805500b2080453080a3014a1bcc8f7928114a629cc52f80ff041e3a02010c20114ce088c52f80a91c6a0082054c321014a02a4379843523de1e2c53d8a5314e6166c30d838b02da1f4c153402180f201ec02b807d00aa01641008a6120b61a3c1118a5f041e299c3f38a6b0042260c66d422394ce1f9c3ce807900f6015c03e805500b208045308bf708de08e4379905b14d61a3c111839b130629cc93a8021087e2394102882d17de3ae407a8a770aea18541de498386421e7480483ed130629ec537838b0fa649ec53b893f8a5a2972111c07900f6015c03e805500b20804530846f20b61a3c3f38bf70de629ac19088ad1942081401083ed1b1500865399275087e24fc472401b9b12006c4568ca103ae088c83b931505420d243cc8167004121fe20b855a90cb4cc40fe420180ae01f402c807b00aa01e4100905c8407028454742018f1e2194100820311d22a2c05180a90ee226544c688eb105a38c4219847514d611545398eb910fd080e5478a670f9e320c3e88a8a840308041018fe514fd24763cb8a548407296c3c78a8f040608141178875176e220e3cb8a62845f07ac05380a3045d080e4328c38840321944ce88830402080c0eb807504fa1cac7f986da899b1c1c266886891072674432886910ca1acc266c72b0f2a1be426691891c6121fe3ca8a7690cb21943738a8a90cb029c0518777132a31c44758233040a028c054872b0dd2424c36f47478dbe486c18a45ad96c63ae45ab44f3838a3192272d08b0412305c2778444897f139432d4499836a19fc39692a0887b01dc8dc8cd2851b30bc3bb42858bfe2f4a0f0c5972191071609b879d038a0b3498241c590ca04dc5db8351057607840e28285155a325c0ef81eb16e632e46a484991d7a0a345e387ad0ba62d845be870712fd0a360f58b7303ce292c325802d03be325c839828d213a33ac3d6428d9eda2de47f28b7c850b04dc56481c59972325c1a887d10f560a1478582bb176e21940168c9706a21eac70a84c7051a242c133881f110e192c4578cb905b6150c84e81c50b5a0024147428590ca325c3e88e1504ce0d443d584c7005a2edc65c843c83c3192c432802d176e32e464b835103c21f4470a87ab098e099c142843d93923c2c6754285850a2a4a0e2c865192e385413383510f56131c0168bb7038a1d1a142c865192e1f4470a826706a21eac263802d176e32e415d91151d7a21fc84e881b010607120f0c137155a2b2409b886513ca2d845db8cb9192e0d4415d81eb16e63af424c86ef0dc2247459b8b791d92174c02587ad098212ec0f0843d0c521c9427988e508e1078609b886513ca32e415d835103d62dcc64b8b61176e3af424c891d03ce00b452581e10dc22de47b687f7110622bc14781310fde23fc3f986ef166e012c764864b205629d4427915f050a08cc43d8bf9097d279673e934116e52476525802d03d641cc5b986e11eda2de243fc865192e1f4470a826706a21eac263802d026e2edc65c82bb1d7a2f8c84e891d0456285c7b8486599722f920e2cc9706a21eac2ea8e15098e2edc45782bb038a0a3448548618d1e2d3a427ca4b14062e2a407c75b0eba1b6436b851f0a4e487c22f80230441202665c8abf0b3b27245ad42df96c21f5c5ac41c58b5a3d240e2929e851b099c4328ede84b348fc5d7413785be04dc12c828d233a2c7a146c2591972272455b4259826e0b7c9068599176e22bc65c835105760b344ea8be505b6077c06790eb04b227248ce8b5b0b3a28fc5168e8b071e0a348af459d9eda2dbc88c8b76851b32e416d80b502a6078406781df1862325c83987f70966174c44187ad0df64244146829105fe22944d987cd1efa166487589d50902324c8f7880909e9096665c835105760b6c5f28c31176e22bc64b8ab31526285c5628abf1d160e3c0688f6d22be09640e28f5b0fde174c43087ad0dfa07c209bccb906a24b1c09b8b651762)) (q (ReplayFast.packedGroup 6 0x293c040803f0076002401e89bb046208cc0ef825f0562222c43181f308e2287c18187691b022e7c3e887a702c61ea2238c0411436289c01d803d0636190c17840418082285a1dec0470eee292a020ca13008e292c51580d5148600fc0208777123226540ef81eb11d628fc1de899a8857011c52584bd149e1f445138a2b101a17dc51d87eb008e292c03f803b007a01042158a330ee226544c6899711d620b466e847508e615cc2ba850b07f614cc30a8a370bda158c34480cf1426069c091442b944e28ac40685f714761fac03f80d51486162c23881b50c761a1c02c85830b0246e42ff819f08b60ad41eb842b1f5647c478a856088e328ac40685f7147624ac2388018925701fc06a8a43117f18e489e447181aa290c515880d0bee28ec5139173142e097403f858b008e292c01d80412582142c29288bf0cca156c1fd90ef08e2406c47589e4917f01fc2c58047149628fc25e8a4f007e00ec020858121de1dcc2ad898f132a170c64b8c7111d61e9c11886a308e117de51f8047149612f452787d70ee200ec020899511d611cc1fd898f192e00fc50b88bf0b86391435185f6917f01fc0238a4b007a158c0678cdf1425094e4168252901b03545218fdd03be203450b481781d604ec0bc480d897a293c0238a4b007e00ec1188c1917c51dfe25e8a4f008e1f4452545f790f2284a2bbc07f1466035452186e5207512f63c78a46877b0fec891407f80fe285a17cc2b51ce10a7e12e920081071f546058c7680ff011c5258777145e265c66e807f14b6286a03fc0210106287c01d803f132a31c411881df0466097c4cb8cdd145e011c525807f007a26ec513831b00da293c3e88a13024e04a406d80cf05ea0d2c8f88d590966176440090c2810700ec01f899518e208c44cb8cdd131a2e5401e830706ca286c0ef8a23144e0d7c01d803d0c860bca023c0831476011c41683bd04a628ca041c0d5148648341de8047105a456c517404781aa290c0238a2b0dd600ec01e883f144e020c21a8c8d1436295c5174083944e0354521804714561bac0418a1b05f2320a041c3bd146628ec30d8a2701aa290c0238a2b0dd601040418a2f1f76248c455829f180a24aa14fc021145e24341de8a330a564bfc30d8941133e01fc4dd8041149e17648b087d30f6e391c4a487ab0cb612f46fd4083808e2f9c515404780420ef4519804701aa290c9068a3b0142293c0418081007a26ec020861b0fa615d489c891b1172325c4a289b31f3a262c509829f147e23a47118a1b1242205a14fc021192e028452783bd146603545218081007e01fc4dd8041021a286c09b8eb1011222fc3d587990b9228da023ca13077a28cc51780d51486011c51f829f0a5600ec01e80dd024e20fc41690d0808f0ef45198a2f0a5600ec01e8409238e037450d8a2f08120ef451980d5148600ec020847311ce312c0238da4877b289c50980d514860be48018a2b077a28fc50b85770b26163c51d8a2f19b235b450d457781aa290c17c900314560ef451f8a1319b6286c7fa887512a615dc50f831f191e3f245174577877a3fd44398b95007e00f41b243bd877a15dc18f8a268aef287c06a8a430dc615dc50d82b90bee0be43c145f7877a035452186e3007e00ec01e858f0efe28bc5098d6f01ba286c6418a26877b0354521829f01aa290c3718c91077a28dc3cc8a23190e164c51d8a13145e43fc3e780dd0576028452785d919c10ef606a8a43190e164c51d86e314263244517803b007a0ef448b88490aee443450d457781aa043452143bd81aa290c5ec829f821a286a06ac0d51466260c2bb803f00820ef43478a47147e1c1c4b286cd0e461bb46238783053e38d463f8c850d6a1adc96c899d0df10ef62fb8967101a25941de8983143617dc4b28a3f12be254c4b3857701aa28cc35f8a1714ba287c18e8ce714a6323c2ca81df145e2f745154a5d930622ac406803f007600f418182310582077c52e496592ce22ac40680d51466260c2bb86bf007e00ec01e89651436285c11881df14a6287c18182c114bb02247708a2694a70c746478eb492cb259466e8a53145e296e01d803d14af44345094a53930615dc06a8ca71465260e4c18a4a93cb287c01f803d114e26541838a230ee61f443c98a4e9307285c2bb803f007601043bb899518e223ac4b18233182e1b341578a47147e1c8c383875d0ec21bbc515878b8a1611d22bbca2705f2292c01f80410fd61f8451d8a4f0aee28fc60b8963132a42022bbc2f9149600fc01d8a170f1615dc0ef8c0291df2a448f8478b80421a6c17c8a4b144e1f8452787eb14761f3c4dd86ef1cfa28ac51b86190b921dc44c7899719a2325c4a38e230f4e1eac7cd90828aef15dc50d8a2711de28ac35c842325161e2c50f48ef85f2292c3e7803b00821dc44ca88eb08e60fec4348a468f170be452587cf007e00f43b98995131a258c5ca91cf0bed16362c68c628c87033c0938a128aef289c3f08a4f0aee263c0e28a230f2e291a2bbc2f919f6292a17cc7e7144d0a663f2870710b644643cb829881ab190c51b853301aa00fc01d803d1376010417c8a4b0f16293c31285771236247c64b88fd11d6258c60b86cd147e1c8c52387070d6a0fec4418a3b0fca1d6c285852708e228aa441c0210fa6172475287ab0b6216cc13484bb02aa33aa3c5c2f90142) (ReplayFast.packedGroup 6 0x30be630914497d7410c7138beb0dd21cc46cf4c278b361bc48c64bc1a79e210a1d2c5032385091e00c83a5215a2f040758173048e0d225e0c83b0a2a2f04230497f8b323222479c10f22fd21f60499077225d1c7e2cd871e8fbb4f2442144f589ae43bc27a470f883e4aca1f5c3eb0929191632293c68def208c7e746d3a372158a367c0930abd172e04e8099259516f66428c910fba0c8a2dcc0ff1d2e37f22abcb930f7239d415a88cc87d723cc4b2434780e24e4413a8bd2868b4f0c945434380d2158a151c0ef265601da13eccc704ba38cc00c42738d0e064c8e1427184fa008c0ff425196ae162c5b641e783ce0d5c4c3416982c627920a6c18f0f4d02c62dc85b51476172c40d405788ba116c02b809301de0a8c0fc80b10d721aec04c86d30e1e07741a2827280af117422d805704a2466c371814d021e15f41f58561064e109c35892ce829b116c02b8251019a0d1c0b4856302d616f40a6416980ae117422d842702d209c2128cfab2441015e22e81f923fa02c4179805721ba02641d58343255209c412881dd043a0c9a128c07104a21bdc7ee42a38126155c058819f0346160a058c01901620a8c0ee427180ee07ec179887d00ae09c413f8ef512fe1b3c7f9879a82d303340b4813b05e61ac48cd42fb85f615ca023c7d3128a011a60ccb5d0d1e2cb421f8aa31df2247c4b18d77157d2eee56b853315b121867568b42858b21845a8422f841e03fc1178303072e0e543b482c3058a2eea3bdcbdf172a1dea12fc25f14cd30160ad80db1e3d29ee49489a5136616cc2d88a4514f52ffe3f7892a97f72aec54f8b3b12462ca25ecc82312552ede5db8aca978f2b5c56c87b115a5248e21f820f01fe359468689230ed2436a5ddca271a192ede5ab8b39155e3b8c5724bb183d6254c64b8cb9223a0b7440d80d10fed213e56587d3158108be07f8304800b00141174101800a0402010c021109d2ebe0108cea888f0014010844688ef0014010847697470084926400d800a00840064ba1800a008462e4b9f800a008489a4b8b804200145d14b89804234a2141c0050505065e0028196951f008400291ac89db0014276478580421e1202dc0050042016a545c021000a441a544c02118a12a1e00280211a290f7e00283de950700848994935804224d20e9c0050042074a2d7c005004216ba53fc0050042358a019c021000a00ca53ec00500423c2253dc02127a500e60028021007107be01081ee8993001401084c89177008445d4a798042492a53bc0211c8529d60028d7c94e700847c0486f804221ba537c0051b7529b600292ba938b008400289c48bd300842f449378042001449b4a6b80424292533c00517f5144600285108c630084002863094c70084002907894bf00840028d7494bb00840028d4494b700140108f5a94af00147e84897800a008444b4a4f80423caa525c02123c1291e01091dc948700140108df4947f00140108f10947700147a44a378042001479c4a33800a43e2018c005004200c2496c005004224b2013c021000a009a517c0211e7d28ae00280211511289e0108a7c8acb00842b24a23800a40ca50fc0051f79286e0108efe942f001481c4a158042001474a4a13800a00848154a0d804200147b849e58042427245ac005004222d24e1c00514d926ee00289c2930700140108f268fff00143ff47fb800a1fea3f9c0050fe5259e00280211a211fde00287f68fdf00143f74965800a00845c44827800a00844134823804200144114657800a008432b481d800a008440e408b800a008404548018042200240fc021103d019e01080669037008440d494980422e7a495c0211ab920360108bba8f5f2c7430d8b188c3b00840028625087e1a3c55981eb13ae2a5c025861d1996200c7248f39013e101c1ff82bf12a221cc0138d2904691dfe37686439a363bd221ac6f3086917de21f8844812b325c5bf80950f4d133e37c84cf1fe515de3748f5289e30c549098310897b051c5924473a37228348dd4471a372165c613442b96c62dd45a4852d141638fa1ded1b90e210a9e5f792131159096e29986251b89094e0508afc81ab285458840818f5e07fa03fc021000a22bc1608b91148a0e3c7c39047223e13c4793808b0176221c745834104b608ea023c0051192388c53c403b804232bc01d403f8fa2356201ec3390682055484f403ba09a4782004c7d51b390016040803b001215dc51984bd149e289c0238a4b01aa290c81180048077008403f80d5148600240408a331c4e18542bb8047149612f4527803d14761f5c1de898d18862654638898f192e3344513803f007626ec72287a90f8e388c2ee834b142e3fd46018e111436077c852928923d1020601e8a3b077a094c4c6403d801201fc06a8a430b2e48c450b83bd132a31c401f803b04660abc040877f0079020600484bd149e289c0238a4b01aa290c00286e90e563a4201eca13142e28fc1de899518e200ec01f823103d2077c03f8ff5143600242cb864b144e03545218053007a28cc22a8beb1c4e39ec31d91f125164704179403d80420ef44cb8cdd131e254c0238a4b097a293c03f853f007600f44dd82a70252049c3b3853302b2264473c909c80833fc43454009808e292c3bb8021132e33744c68b95132a31c44c78c9712a6011c5258a2b0856010450b86fb097a)))) (q (q (q (ReplayFast.packedGroup 6 0x77c21593b30b263222328cb2700d60e2c32986e7015201ac2d686510596164c4e8465380d602a47ab86518b5a01ac915838a8b5b02a45ba8b39159616b457e806b16922abc6f68ae50ca2164c5ab830b1246343c5bd465181522dd459c806b16922bf45658aaf1bda2b9466680a916ea2ce40358b4915fa2b2c5578ded15ca282c00d8b2727660c8473089131766343c3f38b7b202a33e40ef8bf1162516b657e8aaf164e2ce40358b4901522dd47148acb1bda2b92035c65101522ce432985ad00d62f0459386ad8b1e1f9c07184f50f05194e2d68afd01522dd40358b7b0d1e2abc5ab8acb197a248a2d6c5ad16da275459345ad8c9601ac5bd8aaf01522dd45038653234e08e45f3831f1596163c59c882116ae49740258a37107e23946bf91bd0b5a247c4b18ed5182e081410484f117422a0c5728bef24524d522d6cfdb0b59194e3568b570b1e194a356c0a916ea01ac5bd868f155e281c2b3861b0ca6166c59c882118ce2c9c18f8acb009628dc41f88e51afe1e144d98cef07120c4c07a8575123e258c60b8205150622b4572465384722c9a035c06b159519465f38b2680d71b9c0358afd25022c9a2dcc7fd0ded0d9652b86a880d71b9c5938c2315ca02a45ba81eb05722abc37387e717ce321459c8b57009603fc035820518722dfa171cdd71f0d04363478c6912ad02a659380a905c604345bd86ed0d5904360548b5705c62ce4371846f15fa2b2c0868c8d26f62d245728f85155e0ae4328410d88de2bf4371810d003602a45ab82e316da308c5728f85155e08142dc410d913a2dec08686530dda2abc0548b5705c649742378c2315fa2b947c280ff040a3ac41b28433114a3dfc4d987230f3228f43e6489d8dda02a417186ad88de308c5c446538d5a3232086c0a916ae0b8c59c8b4907161e64371810d0fd24dec5658bf715ca3e145578afd106e194610280ff1d1d04361c580a905c63ff2054c2e316721bb46238b6d159619440868cc715ca2abc593846f1c561f9c57e8a210b1e374c15c8bd11692077c4a78a191e8e376c5b18895113a1c8c3cc8c4319ba28f405487cd0ca63e62328c2e316722b2c5bd86ed155e2c9c23787e718462bf46428ae5041e2d2415c865119150b8e9798c6b171604345728bb706162d245d88afd16ae49745578e5705c6392a5dbcc4517172e2c5d8c46f164d2e2e57e8b570de22abc59389ed24ba335c2cd838b16922e2c7258e3515c927b63f489ec9717170c76593b285430a849c64b89976e2bf2544c4f517811c5638a937093bb01dc8f8817505dd273668f92e09317035c06f8bfe90f71e5428e487788ae3a62404c1eb18bd1dbe158859d903e2242229c45313990cce3f58b1a81573cd400dc0ab16b6006c5ac8b1b06662e6c59e8435165a1024804816d16962a8c1908abf025a2d7434789dd17d2239a199c33316c6006c5ac8b1b0fd2314c0448abf01562d6c56c88090576228c2ce889b17662a8c3b78b3d1f923cf4596476f98a6022400d8b59157e27549068fd48b3b0ccc5b18c5301122afc055859c8abb0c74096897f1d6913b634781eb05720b64727830d19721bfc2764203a542147c2928cb10031006e325876f04062d8c3e9801b011200445518b1b01562d6c3b7820316c61f4c4748b5d157e1a3c00d808907522cf432589ef17ce0fb45968b4b1e0e012c21f8c67146e2e2c4cf88e520be36048588d7f141a1e149d5401b8ede080c5b187d307522cf458d8be710ee2b6447483ed06be2d2c2ae8af10736006a43bc3a9167a2f9c5968abf1546012c0558b5b0ede080c5b189ef03d62d7c43d895510ee22641188235013e08145c48de31a862d7243dc3a9167a2a8c55f80ab16b607ac5f38b2d00961dbc1018b630fa6192c4f789a51366248476389811292222c4ba90cb10ea21ec4a98cdd17f245dc54486a907f6038c5a58f0719de262c82588c9195628543944a898ed21a4c5d849818fa631621d4c76f04062a245a5864b1e0e14fc9d9898115e20ea456c8e4b15450ea65448b4b0c963c1c29f816d276626045788abf01562d6c1d48b5d041e200c5968b1b0de6308a544cb1b0c9626045b187d30a7e4ecc57880ab16b647bc3f38b2d23aa0ea45ae915d18da269e3cb818e9303192c29f8a8906662d8c55187d3276602ac5ad8abf16360c7c8f79247165a2d742048cd915b23ad40ef8c3512b22ecc62d89a70aa226043d54a8985ee192c3b78b4b1e0e3064596820301562d6c204853f0c9627bc5b193b31b7e2a245ae8d0f15b13066379928116352f068b18bc11ca515762b3864b01562d6c7838c188a8b46d43e240ab81561f9c58d40ab81562c6a199c76f040502ae3b782030dda308c2a28ad901563cf419940ab8dda2a8c6118ad90a8a15745ae8abf0ede2cb40558ee3190a2d2a2aec76f0ab902ae5b080ab16ba15763718c5d19062fdc2ae90e318a902ae5b08e35015531561018b6281572d8423786bf0156077c88c8b5e86670ccc63f8b3d276631545514c5d96c21b8c6418bf70aba0044629808898ab2d2c7838e4a98a71e5c5af455d95b22bc415c8aa30dc62afc7ba8c8d19262cb42ae8579226d0dee0ba837a98a3209c436821485f71dac5ef882d05f530c69de86b6899b1b8426646d194aa1be43689156811f01cc213808f1e2a158a609c161182525e64bc8f130b7d) (ReplayFast.packedGroup 6 0x1bdc30c852d01820bdc3e985d9021624344cf87ab069606f456881db863a2ee20dec6f70bb214fc486852d0759042e62188cb0f8e042c3e1417d8c32310c46587c7119238842d9818700b5042e46485b10b66061c275805a818314fc37b80c125d60ea2060c10b136624444d8852d01821bdc2ec85490dda176464b8cbb1c89042e37b852d0b52030429f85d902fa15241fd885b164638d4085417d8c3214b43e985d9121a244446589a51c8a1eac09ac2690b6605542d884bb0f8e1f0c4648223030e13ac044879720b9030606086f70fa617640be801b0a5a186409a81bd13ae2bac57a8af703b61a3c540890d1222388c63386fd0dfe310c46589490f8e23242d9818712c906f637b86190a5a1f4c2ec81bd136626c44888c9711fa39143d585b10b6612ec0aa826901e239844f18b33103e1a3c45e889307760ae41ad41bd8dee18643e985d9148a02240de8911134a19320dec6f70fa6186452280890bb21e5c59a8e6116e104d637b817d00361864296813501821f4c2ec86bf037a26944cf89111886076c7608a4283b72bac7308af4837f1e5c96641bd8fce1b9c3e98e45029a1bec3958c390eb63edc794822103b61be20bec53f0716343c37b87d325b504d637b87d30a7e030409a8151a5ba0ea209ac1350fa617642968619163e2c54730890d189624444658943134a16cc32d8e450f5605f413488c913be28ca09ac7d30bb226c464b8151026a006a0a8c53f0f560e2c3cc8d0f12f904d62ec87d31362325c3d58e4504d223f44d989110a5a18642d885b30976055473180f193ee2eba024c9b1192e1eac4d983310091030637b87d30a7e06fc1c5801b0c3211ec0de80f10182293458c8b2113be293c58f40c181e206f437b81bf0a7e0e2c00d86190a5a119c3e985d9011218244d2899f1352310c46589470f861f1c4648b1f0b6216cc59084eb030e1a3c4b288931182030409a806302a216e432e46098dee1f4c0de85d90c9903c60de853f037e0e2c23d86f70de6006c3e985d91846004404486090f221864464853f0a5a26944d489111172251c0789301181237ac803868f1d8229bc41347918fa619363cb814c8c13186429687d30bb226cc4d88153122222e464b8c090a9637ac722914713021e420dec47b0dee06fc379853f0716006c30c852d0f3a18243e985d9037a335c61187e70022308432689b31362054c4888c97247230242a58e45228e13143c8ca4b0dd70374006464d8c3214b43e985d90f861c8c32682b5079a0f1454880770dd61bec752908d133e033c4658de702f11bae520875a837b11ec37b81bf0a7e0e2c00d86190fa625ac29f81bc88f7165466b8ae90b2a335c37b81bf0a7e0e2c00d86190fa615b40448e6f14a22c84160838d93662adc4528baa837f06fc8f7838d0dd61bdc3e9853f0bb2343c00880890f3211ec718814d134a2444085447b8866269c3e987b71f050e360df86eb0dee1f4c29f85d919ae343c8f789cd002202243cc816d232a1f0c39186d70db211ec7d141bf8dd61bdc3e9853f0bb21e446878807139a2c644ae852b071a1e648ca891b00361f0c75481be900f1bac63f84551f22339436e873b0e5d1e464df86eb08ce1bdc4e686bf0fa614fc2ec8d0f16322c7c4ae852b0f32006c32981bf22ce10cc49c8e31031e05348208ad1211a269406b896f11c51bde3c886f723de2c7237bc8070a7e0e2c061826b139a1e443798b1d0fce308c5fb86f6900f2c7429f8819003609ac4e68b4d0f221bcc6118bbf228624344168806903314fc13589cd169a1e443cc8d0f01122b6c09b891b163a201e3798aa51b5e4a045794791963a1e4456d83210a7e2a9459789f31c6a05245b28b8d07162d9c560801b01861a3c025852d100e38fc6a3890d1226077c0f186fd11d63b848a6823701121ff653688fe8f232a9458e8b2f059a1ff400d879901124a0c1a881371082228c40c8af308de2d943c88ac110431d9c6e64819859a006c3cc92830112037484a910b1f0e225416b8e8b1582341c0a8909f035e230442a47fd963a2a9406e852d22861e4448b846f113e2bcc85981df22322da23c8caa510322cba3c6c06717911bde6d08af28ca30d5450645298c323004522442b953e2a9c34785288823028403543b7876e2ae20cdc593154102a63718c8d043501ae593806b0336343c572842b0de62d240548b75140e1f9c557900316ae0c2c47d8b6d24ba10449408afc8823371445d419b8856129421586f303362874572419b80d62d243288b5707162db40cd93b3003614b40548b7516f61a3c1668acb25f238fc2018b49140e2abc20880dd1b8e24344228bdf105a110c20080328ca31bdc3c8842b0b2a01ac1c593b31692006c29680a916ea2dec34786f30f9e469c3c68aaf063e19446e346f795961e44035838b27662d2400d852d01522dd45bd868f0dee371c55746f781522dd43c881eb16f601ac1c58b6d03364ecc5a4801b0a5a281c37b890d1226310c5ef88cb176638843e385b3186a061c20180328f2310ac2ca8ae51c522c9a37bc06b0821194e48d88b9189626cc6d2854b080629fa328c2b915f916b61028c1e82a726c447e89b3122217442a581530b6510ae0358b490ca2006c29680a90f2216b4915865100362ce40358b4916f616b40548b75063a282c296868f17d2246c3d88b571d6a)) (q (ReplayFast.packedGroup 6 0x4a820dcc34b0fca1e5c9488089036e05d411183db0c2a1d647b54115825a06e42ae405f809203c4056812d0a7e017c2c981150aba0c740dcca8d17de0a9c063411581e202b409685930585017e02483ef015a03c43f2812d0f06339c08a851f003205ec0dc895500be153c24287971b862c7c6a98b14890b03c429f80ad025a0e2c00d87e519ce0454024851f003205ec3c184850372255402f854f20fe325c4cf891107de02245288b151d6614b457a8a9715662bdc733905f0b5d153e05680f1025a14fc1c5801b0b9e14b40c787970112153c4d88b1f219a2ba22a7ca5119923a2405680f1025a153c3938b208a9f06e4413865712f61ca405680f1025a14fc1c5801b0b9e14b458f8ae90d1e29ba0dcc0ad01e204b429f838b0036173c4d289b320fe451c0a682690f2e02245288b21163e3a241aa8cc90dfa1c9c4ef8bd8822b012405680f1025a1f94673853f0716006c2e7852d07de04542b4854e822b045431d86ca822b006431c81b8809302b407887e5025a14fc1c5801b0b9e026402487230e5a05344cf8c430f862e7430a8b530b26311c80487430371012604c809d0a7e02b4078812d0716006c3f283ef00920c847149009056618243b086fb004e157490c81151d411826340852513b1012604c809d015a03c409687e507de18242c98ce70092185471c86c90b0501264b5853f0716006c2e7852d1362325c47e814d0b661e5c02480888c13026404e80ad0a7e121418e8eab022a031a242c0f1015a04b4161c3ef0a7e0e2c00d85cf163e2c542049239121a20b4242401d8036173c29683ef0a7e255448888b900be152c2a48deb003a1a7420486ff01a6036c4498aeb058629f22b4c79714a23b6a013c5cf0a5a14fc83f908d134a255448888b90a9237ac00e84030816102406980db1572009c599454f831e2c5458f8d4716ed11ee0ba868c833718e48fb413592aa244444c830f076e07ac08580dd0a9e005c1709057013e0d5c53e410b83d60c3c29f8a9d003a3f5c2a78bdd22ee1bfc37e8693131502b61f7879d021602b409a801b0a5a066c23d8b31154e2b0c02580dd0d8229a404489171092049c07a92b1163d11ee0cd81350036173c29680ad01e2042c1f7853f08f626944aa8911076e15a454e8d57195a14ec775456983d6408223dc01b0b9e05344b08d5a833704d400d85cf0a5a03c408583ef0c96274c56e8ad3152a2ac4204804b0a92244c48888eb134a3f7c0a6907f228e130437f914d120225241aa8d5a826b03c408583ef0a7e0e2c8a085930f2a15a2056c6090036173c29683ef021603c405689a5133e25544888899114a11ec09a819b1aaa2a9a0cdc769188614b429f87df0d1e0edc88f8a3903d6290c8a090b30c4a066a09ac5cf0a5a0c3c56e8ad3152a2ac43498135204111ee2e7852d12220c3c4aa853f112614043ef82b905862b4c54a8ab117ba04d60f485ae815b042c09a83ef01e21824056832b0036173c29687e9029a41fc8a386fb04d219c423d867713a62b745698a9515621bf40258c0514d519de29f84310cee1f7c15c889310be21743b689b312a224344b188ab223e0edc51c8d19142a255a33bc9f70a022ebc262935c8ce303c4304801b20fe451c13486fb0216173c0a6852d026a0fbc3f4847b25fa28e4218868f0d2e27dc5988aa715862ebc2d784c50982313223dd1410dce1cac2c9880e815b006c2e7852d07de022441b80ad12c21eac83f89d315ba2b4c54a8ab106aa0d4c37e84090096207c9ae901d11221a7c43a90ca815b20dc04483ef134a11ec44c88a511261c8c5168be1040a1b0c0568a388c130fbc085853f01e204d43ce838b0f3202243ca860908f61c8c10d4609831e3854570447b934a267c44c8c43172228b210dc7e90dce45042c987951e9e1b5c36c880f0e42086c01183f7044202642f38ddd0ce219dc2e0421b8b261fa48be845f23fe340c8c283c5079a20f476141358a7e03c409a847b00360e2c19186e7248904d607885930fca44c2085c0f1240e042c304801b0b9e14b41f7853f04361bcc3128d91123622e464b88fd1366451c09a87a68de714fc1f7810b04362b5c5778b2b157a2d4455082b9041e322c6b88b5282171bb40788c4701e212ec17b860915a2006c2e7852d0de62a6c58c86251aae042c48646f38a7e1e7419581b28c130fbc29f80f107161e643718089015225f43048f851f460fec56882bb15362ea458c460981e214fc1c586e3188d086e371821a81531b8c64980a909771fa45fb447b95a22a6c2e78b191b5a2ba21f7c4a501e10eb657a8dad154d0ea60f590b2861f00bc015854e83b7232c3804151861e1622078c0c105ee1bdc3e9853f0bb20544940846f0dce0e2c00d852d0c3203c400880890216267c32640f18dee14fc060815125021b9c1c5801b0c3214b437987e708de0c7c3e9879d0bb224fc32d81a72326076c54688ad07121f1c4d989b102a6244464b88fd135a152472287ab0b6212dc34e826901e1076e37b853f01824a04373838b0036186437987e7063e1f4c3ce8d8905e2294c1a580cf228e423c4d241bd8f2e2b820a8c6f70fa614fc0a889df0dee1f4c2ec852d0c3206f419581db1886232c3e387c311923afc2d885b309d604cc19a896510be0fbc52186970fe5076e06086f70fa61764486899f0f5649941a581da837b) (ReplayFast.packedGroup 6 0x48c5758be715d1048e57982c3053206fc57b8af515662a5c4eb846702462bbc5e086ad15d1048e02587d30d1e10fc30d8bbd146e319c3938951128220fc472905f1afe266c3c283fb136628bc6778823215206040c585c31ece048a161c299037e2bdc5598a9713ae309c57582c315de10fc1658a59146e23944cd83fb10b62be2165d19d05310b0e37682990b1e1e0c64882c30fce0c8a161c2990fb63242068c2bf01f203447aa41bf81422bf40028aed241a2be416188e9241a06fa161c7d315e50a66576800504a50a2e4a289a51366388c32c87a70f5626ec2608a4a850713145d74223925226942db421b97ea28ea0e4c5e30bc232e4625854d05ba0b6c1be81c906ae44fc40d41b98b2206e2014c029005a08d20dcc4550dd236547bd810f0b0906ce5518b07250a0e3c160910b173d066e10b886d1035065e37784250b2e149c0298490826b265c4a3898d1886437a096c31b0a4a147c9209232822b4a9c738410d83d630f2085c98d172a310c4c78be1040e01fa024c3d10ea20f52003c0270f3a469c0038048804f009c59089df003a16648ce87e5094a2c7c64f8ab7162a012c0858b2303d61a3c3ca87970036022409b82bb139221d44af88950462304476a82d710be08244b3927c8217042c3f284a5162a2adc2cc8c9f0096467458f81eb0d1e063c37f8797011204dc1c8839310ea257c11a8c1114cd042e55b919d163e378c4ad889f139201262b68088804f2c8400e859915d22adc8ce8b1f09da0d5c14187a111da1ef4086401d962e001600280271645001600e802715c20c840248149000903c60639218803b03c408a810b004e01241f7853f059a066c656801d0b9e006c1c587990dce022425d81370436228c553928515e9007629f810b022a012416683ef033632b400e8027031e1f3c3ce8135134a1eb41a880890f32006c312812d05720b3c168819714d20c7c48689131e9e20b45d98a3917b64b92096c79d004e01240c783ef02160454166819b026a26943d6835101121e6400d801d0f9e06cc18f8f4f1b8604b451c41b38a7e0b34656821b0759066e078804907de192c29f876b02da0f3c29f87670a5643cc5958dcd1a5904d6488853f195a04d46ab8aa6822b042c0138049031e03c400e87cf07de1e7429f8fe9022a006c2e78e2b1b86354460e81b8822b14fc08a410b81e214fc2c9810b022b38ac1c5410b81e240242c980270092063c1f7801b0a5a173c0858ad315ba38ac6a38a388217006c2e7852d01e20fbc8048593004e01240c7879d0a7e06cc0cd86e70596088c08a87df0572217c4a8890d112a0edc1d4810a822b14b408a42238f3a03c41f7801d0092173c29680270f9e1da410d8b3115862a9c02580dd14e23c7c53486af0112069c48b834b0906212400c812701ea10a210dc28b155506e629681b9022b2a9c2808114837314b429f87df0572303c5eb8ab88367370c00d852d201214fc51c812d057214ec0cbc7df0a0104b6296853f0856045642f80dd121a29a2024c0f1240e009c591802707de14fc024838b003638d42378b53274618946c8891b189602b68a180a795c20374555404987de03c402480a8804f009c0568e3507de045401380a70f2a006c2e78b1516322c8442d8625087e0fec3a24115804e481c07840ad804e1bb4013801d014e1c1c29f83ef0f2a006c2e780f10f9e1e0c35a86b70b260fec0ef9239121a245c416889f0f2e02242dd8be5178d029e29f83ef004e1e54078879d009202a43cb81b2809304b4078402781e2009c096800581e200148048fe906420fbc325853f0716006c9d185cf00922cc45538b6f158634b424089230bee2bd40679217133213c2024c53f0716006c2e780f1000a40249d183ef1fd20c84325804913c62a745998ab91a56029c4a8895900be316c05140a78d1e173c3ce905f24be017c4868a690a92033c06980db14fa07044de405f8c4a1a3c5ef882d119628dc76a8d9b080216c422083ea809314fc1c5801b0b9e03c480493a306420fbc2049239121a244c4168bb30092006c5a8855322d6364407a87f10ab9012620480f120120c8400e8dab0d1e4da461a884b03be0d7c2ae8c4e800b03c400e83ef0f3a14fc3258b1513be2c7c55b8a9b025a1024025838b16421fd47ca868f1c7e351c9ae8da303be1bf4473855d229a08dc57480051205009e29f80f107de0074013838b0036173c296864b147201244e98ad315a22b7497e8a95156236ac204804b195a351c6d1853b0dfa239c3ef914d032e23fa024c3ef004e14fc1c5801b0a5a28e40248aa714e2356a024c53f0716006c296868f00922a7455c81eb00be1fe46e440498d1e14fc1c5801b0a5a10240248a9303d630d44a8885f00bf0aec6ad40498a7e0e2c00d852d01ba189c6ad4027804e213400e4027804e0c7c1f780f10a7e1e7439586e70dae10cc024801b0a5a1e5c6498089195a189475c891b026e35a2024c72b063e1e6410d402787de14fc5688b15163e2adc3738c3903d608147ff8a9b0ed6322a00ec0ad0a7e03c43f2812d0716006c29685cf003a2fb471a86ed0b262e9c8ca80a70e460a64591401d8a7e02b4078812d0716006c2e7852d0fca0fbc024805f19060c847149009022a009c37d818f003a24a44d289b3228e0d2c11182ef0372264a111c075056a48cc30483891c2e))) (q (q (ReplayFast.packedGroup 6 0x2afc0c68b2d049605645a58aa305eb006c5b08ef701fe06cc0ef8cdf06be4cd2125c18d165a2afc157801b16c23ccc5f1899518e21d645518feb040a083c36c8b5c82b30acc1ec8567031a2cb455f82af00362d847998be3132e33744ca8c7101f61fac32589ef15463bdc0258feb040a082c1078b9f16ba0bf40948cdf1bb6069c0ac8b5b0d1206bc0f485c310aa2644117c6fd1291063615982b50fd6149c0c683d90b221a2c0db81b500ee00645af849f08a214220c6c01b16c23ccc5f1898d1546149c55f882d172a26544b1898f0fd627bc5a5818d0eb61ba43778b5d16b62844117418d80362d845518b4b1e661bec4c885c3031a39945af418d8a4e06dc80681e10c2a05b46d740fb80362d8479983970f8e06345e6872302f62f8c4c68b951f0e0c14583820516be03ec00c839d0496209207dc3970f8e2a8c0c6830501f62d741078abe81f739fc07d8b4b11860c120e1c1c30b220e8492083d9205d070e096831b062231cc0e19233022201d452a8b5f00e61cb438588f72542127c14d801883672c1c5ca8c4303660b0482342f180362d843ba8cd10f3a27bc5ac93b30515070e3cb919e8307006c5b082f10712012c00d8b610eea265c66e898d18862654638898f115e325c0e181830f8d0bc618d831118e6081407a891919be077c067854305ea0d2c6ac41c38096006c5b085310a5e1dac4f78389073633245e68b07207e41944138a670fee3bdc0e18fea83372a8c00d830305be2d6455f8333165a0bc40ef819b23e2460406783428337006c5b0830316b20b7c55f8333165a012c17881df18060db43ba899518e23bdc143898d18860c6c17b89ef0966066c1e18d590b86109c2b180cf0e390f0e15782cd069609841848a6b1292137c75f8964833712cc03a828703be006c5b08775131e254c4f78b5b03fe07041e189a117b609840cd43c384c61dba1b6c775132e337471784fa85e3012c00d8b610eea265c66e898d18862654475898f192e0c6c4f782ed17e20bc4945834b160e033c25987a90f5604ac37d86550c9e3f7c1fd87c70f86421c4e286bb16b50cce00d8b6106060b7c3ba898f192e0c6c19982ed05e24a2c1a584210f521eac37d85c31cb20db404986bb0df6063c251911a86db2d2c00d8b6116b20b7c3ba898f192e0c6c5f88b0721624a2c259898d09e2070437d801b16c227bc102821d16ba1aec5ad86ff18821a3c495881b088229d491a87f68667006c5b0830305be1dd44c78c97066646041a591f10f5610846c1433380362d8418182df16b21dd44c68c4306360ccc0eb83110712490467787c716961854916433385d20c6c77d809306662a441a24333882e0c0c0ff827516be0c242258e9886130c6c92083d10376064c90c430386363bec55f830323020bb45518053019e077c1849299068a01dc0498ea104ea0ccc1a18b2d082e04b495082eb179648ca1a1c01b16c20c6c3e8871c8667006c5b0831b0b2e1ddc59689970096246466e8205110a049a184c1df1546192c00d8b6113de12cc199859706122cb40258777132a265c6388cdd1dee049c717812b04c205fc0d7880110b10cce2fd81df15460c6c00d8b610fa21c746698b2c86072afc1a5836f23e246e42598aa30606033c184855b08422cb4259830900362d843bb804b132e337409581a700b10c26325853f00362d842c5859716962cb43bb804b132e3374095812701fa1f446ac815d0bca211c0d74303954612cc8dc864b0a7e0c6c00d8b6113de0bc40ef855f0b2e2cb43bb804b131e26544cb8c9718e2337477b87d10f5235641318c1313c902461a5809085a31a3c8148a8a83df170c26e41c98f2e2c1a0e3c15f14d503863fd8858816f006c5b089a104ce27bc40088351292240449588f10df61dd44ca88eb131e312c325852b05a2072434f854d16be3ddc0e380b703de1fbc070830316ba1cac7ec8b2d0dd2149c199875a86072634416899512c630b4220849710510b461338bae8393006c5b089ef1342099c3518bae83631a5c3fb416f8d460f0a070c54d1de203820a5c7d10eea2634660847d17b104663e882b90eea26345ca8c43208e263c65c8c97121624bc218830306020464550847d2212159488841198eea265c66e898f19720ae406e90b31a9a049c11481c8822f449c1a440698dca46342cd92372076109435c8d170e26346c38381b100d207e40ec81d7022e0c9474292930f320db492b8641027a0d240b781a480d306c4372903b231a166c2128fa51a2e346c077856300d20bbc193816b0cf21c1c38991fb224e052c066879b02320e7c1b441b18dca345c3838d1b0e2610948fd82d103623e9407786790ac61e6c0b5912706d20c241d3825d1bb506c63728d171a3646342cd84250d7207e410e8d370652376c7428019248206c439d873f13d20d0c1eb43ad87420f5a1b6cee50dca466c0ca904f1346109435c8d17246e20bc68d873b0e7e0db42b1859f07b612f21b6c177119a12f2168c6e5183e10948fd86e50d72345c10e920b00a630a40778093099601da161c38907460e843e2872306d90a66395875e84a7265c4a38135200e016a023ccd1026a011a111c68f182e0a5462841bf8ba6088a091c25315d2048c0df8af705861f9479e8aeb0532192c57c8af517362b343ca8af105962bbc8d7861c85971ab45e041238532) (ReplayFast.packedGroup 6 0x6a215c79708522da4050806b08561e9c4d48947133e310c35f839d0246186467e8ec11192115e80384478cae428a215c5a90852028403587971dcd10a6906836c882f36f45a643ef81d6364a1e8c88d2195009626d8024879f14cc96b85708787163c6f9438782ee0e1a1cec4110ada0c7c610839c82cf059c0b58e52873b15b41b682f70f2e14721cccad1241a009a1b6c79706d90e5e4cf87aa86db0284035800516890d0e00284108667022458842f184ce29ca16fc315133245fa14dc9491c01002e66482c100fe002c4c140fb8ece1a8463e4091857e1fda00dcb1b16be024456c801b01f62d8a10fc621010a1f0a05bc1eb0511006e3c98b07012202dc5ac801b16c21f5405b80108393270c33041c19192094a0cdc0f7112d04761ca8f3a815709a445b88ff12d20d6c031815f02b60474381409196be1e5c58380ab16ba087c00d8b6101221dd44c68b9515e2062455f411d8aa2102425f40ab96be1afc04881c915e1024604882f71e3a2d8c10f8b5f059a02dc00d819b05e2185478390230156169c08e858081233c745b1821f059a02dc0e08f1d16c6087c05b8b5905ee02ac18d801b16c2066c75a8a8d167a027414d8091061102ce05987f2843f0b7c5af41c19e0e066c178411d8636117422d821d043e483c022921881572d7c00d8b6115e202dc5ac87d523520e2418d91550156263462187c70c2a2c1c75f899512c623ac9209225062a0d0c5ae81c10f1e2d8c08e8b5b063602dc00d819b0b0202bc2d3810f083221da0e0c4df15462bc4219845708a2043c59681c106662cf40578b5b0a36088a1a1c45d0e8d047600d8b61016e2d644f7879d023a1dcc310861f131e26544c68c9712c6310c858836c85bf02dc00d82df0f1e2d8a199c33316ba02dc5ac801b16c227bc3c7879716c64984583834317c6263c4ca898d192e258c6218b9521623afc710836d16b607e438386bb084e2afc0c48af125162c6a1b6cc97216a2a2a1a1c78f16c6006c5b08797160e02dc93084f315b10cce35f80b716b2006c5b087d506860e243c78b630eea26346218bcd0f8e1c8c7838797160e0ccc5788d97243a2c6a0e4c33303910d0e00d8b61016e2d643ea86bf0f1e1e5c5b18b070eea0ccc4c78af1038a087456c831106362c6a199c2c1071e006c5b080b716b21f547d787750c420c164c68c43172a0c0e8238a5c85fb27d47ee42f58982131414640b7816e2c6a161c87f0d9d0aae29386ef0ec5047600d8b61023a2d8a125c73d0e7e1fac38c8b9318c2180c0db83d70d120aac0d185070031080e3f58ecd185d070e7c3910b01ee20320d9c2b9208d02de05b8ad921ae2d8c07d8b5e831b149c377875a81f703ec4c781c50391060e3f5818318c2180429287190d120f243b041838fd605bc0c18b930ea63aba0c1c5250fd63f14617875921f905be3f581150f7240345c94129873a394208eccc317c502de00d8b611e661f4405b40fb80361ddc5b040b780362d8479980fb15e22f8c4cb8cdd131a20b4621899511d631c44c78c97189604b43258abf03362cf455180b716ba05bc5ad8129169605b4200890524c6063459686ef0306047463e83fb10d22d7a08ec0cf023a46048f991f10866108c9b541838306208c42981af0256033c4779180831b012c21f803903071c9c83687c482533ccc07d8af103360c6c0b78b5b015e02dc5ae8b3d15462afc00d8b6117c6265c66e898d1886192c4f781c311e62cb475a917f07ba012c0c181df01ea300c8ac871d02520824069818101c206ba0b7c0b716ba3ccc07d8af103362a8c55f801b16c22f8c4c6882d132a258c475898f192e312c4a9864b20be3b540b781c3031a2cb20b7cb3d00362d844f78b4b02da10040acd263029502de79980fb15e2066c59e8aa3157e006c5b08be3131a20b4621899511d631c44c78c971896254c166864b13de1afc0ac8b5b031a2cb40e18b4b02da1004482926308fa02dc144814b14ba42d402d40b780362d844f780b703c605bc2238691176906360cd8b3d15462afc00d8b6113de10240c1926b0a9a3bc47ec80d311fe240452b89491aa6099c863415981f62bc47998aa3157e006c5b08be3131a310c18d86e122de077c0ac8b2d0b5a24620acc31b05862a449194139874648ca07dc01b16c2302c3f5801b16c23ccc09c872317222c1c3e1861517c6263c64b80fb031a26440da83991b4d03ee55f8aa300362d847998be3132a23ac638898f1896263409c87230f8a0e543e18615172203ec3f582cd0c9605645968527031a06d4344868b0b8616442cb87ab16962cf423e803a831b1cb45af41598096430431882f504c6299a09cc0fb05ee1fac799801b16c20b3432589ef17c6263c4ca898d132e325c4758cdd02b2063455181b3065604e42858527165a2afc025828d08ea10cc12586fb0406120c0d386810ce604a407a85870af1092e5f1899518e2263c64b89910f52130c0b18dc114d504e600d8b611e662f8c4c6864b131e325c0c681b306562a8c4ca8c710fd61d8c95086fb13221ea409c8b5b0e0e2d7a09cc16312a60b344f7824b03be0994535835b1cf222dc3b387690d261a4466787ef027203dc99a80c48497058c4f78bdb0d562d7426186e914d62cb46dc8abe831b0d2c8f887a90a4a1bec950415980362d847998be3131a2654638864b055e)) (q (ReplayFast.packedGroup 6 0x1e0c4e680e28027001c02f80a101920e2c0358027003e02249ad861501c608e400981230bda4d3c008928d0fa6213c5a681139dc62a92071c02700be0e2c05080c900d6007c0448599269e004494687d3109e27cc5a68aa516ca272421f8a371129004e02f838b0142009c233855f0ab6004c6da87950e42361a064c38b000e1f9c01384670b1e038c64282391e1e2a2202fc0a100be192c00f8089269a01aa02fc34300be032459f858f000e08e400f808902460e3c2c7928315b6009c2339339108603d418088a3038a3c8403540c98686044c0648b428227164c0648343153e007c044841115aa071443a83510576001c3f4801b004e2fb44308b41157639dc9a5804b09da22541188e4f0246217c1048f5904360f42064c593000e1fa40138467190a27545e093390bf61c3c27a405f80be044c0648ae082272da402fc3430036001c00f808900be032456b8ad5177618944ea8a951b8a048a064c4110686006c0138467000e007c04481c512360324299862502262d0c4ea8d908227006c1a180c9003e022420881c512361ec401340c9803e022420881c51146001c59d89d521b2048a02fc01b004e007c0448adb16ce2d343c7853300d627340e2891b1a9d009e013805f06862ca202fc027000e007c04480c90de227b40508e3500bd032606489e1000d032601380c90246044c050806b11f6009c0028b3b003e02240038ed9167e32744d881c51ada2b52089c12301920e2c0b6801f01120284252806b1e0e001476c886107750326003801f011216540508e29094a017e0358011000a3b62013c00717ce009c595800707da007c0448ad300be2cbc963841080bf009c5958007003e022420889d52012048c41b8ad3071e07144518ab9175648345994027800e007c044802700be2cbc20889d51736048c54e883715a60e3c0e2892680bf2f9c0034027800e2f9c0508007004e0c7c9238ab90ace2ccc03589e3000e009c18f82f70c96007c0448a9d01922cc428e87d3002200743ca84f103ae006c9458d890a661724259834b00be0e5a064c00708de009e0038be702462a7407f801f0112028403587d305c5001e00f8089000e009c6718010800f2c8c0648113000e1e5400f8a51004e338c04481230582066400d861916420e3473740078e3e02840138ce302ee044c003417780d6009c4e68113059a06645908795003617244ef8b19162a185c45c828a816302c42e385b48227009c67188e8803b26f443e917e800f2c84050806b003a001c376801f011232143e78c91004e044c0084007814201ac0028b17164202840138007059a05dc0358191128626c4591879500362c7c58e8907003e02242e48619156e277c58a8a9b0f8e3e742df828b141a255482f4191803e0224035802712a6325c0c88b1f162a1a3c68c8b1d1b02271430f8c668323325c4a9801f011201ac0c8879500362c7c68c90b50332172430c8c3b15361f1c55b8b15136626dc6e789471daa06768548a328333009c58e4191831e370c28c8b1e82270c740898122800f001c568417799c6009e00f8089082200140bb87cf162e48348ce84a50b32009c5908b1f156e1e1c568868f063a048c52882c117564c844538bc112c617ec6bb8433100905de2088005162e007c0448599241a1f943c1819112fe048c5288177033222944d98a4d0c2a4d6c1b34199803e022409182c11fde3e1c7fc8b1883230e642084177a33a472c906801f01120bdc1c78bc10bf620142198b21003e02241608b1f156e1a3c10783f51755044e67182f71782170c54d801f01120e3c1608b1d162a2adc1078bab0096376445388a90e4e1c946388947046208cc854825e8197012c855401f8f2e007c5a98797158e08843cb8b77014201ac0028797168a1e5c555811317ce0e7409180cb0f2e3b8c59a41678f2e2da2089c0cb0442001e00384108197032c3cb856d15c210440028221073a007c0918b9b0f3205b45a1843517f5032e06580a100d61e5c93940cb8f2e15b457087e7014201ac00f82210f2e3b841af83211c6a077c6e1818f10562dc435389510e820e241ea8349032206ea060c1d904dd007e2b6836d0fce397c00f8221073a0b2a00fc01f0f2e0e7490380a100d603045a240c981420074035401f8b1e007c20f8561144a1dfc6c3401f8192032c0fb93130486007c110839d044a0d2413f8f7c8197032c2c78077084e009449d40cb819208841ce8c270b1e289442187dd0225032600f858f04421e5c1ce80c9262a3eac2c685610abe032c03885f902ee17fc322809d049e0d241d786ed190a0efc64840cb81924c541e180770702032498a8799073a1bb42c78c910b7a0c8c646860e8193163c1108bd50b0a140c6138460803f163c110801f0192032c2c6866e803f059c3cc8199003e06745ea4221873a0db43c484290df60dac1c380690dc628d435b8427083e2674110858f07560d2421593490c1a433c2af442b86d61e2421486fb070e0db437186b7133a0e740348a35083e08841d583490f2632143cc814108550eae86a83ab233510ae2c7819901922f5430786670abd08866188f850b9608821c3c4290f2e0e1a1b5c79708520dac1c3c18f08210dae21486fb0f120db403486e3146a1adc213841f0b3e09ec0fe91e506d630c41c38e52885310a43cb80a100d649cc21584818f32) (ReplayFast.packedGroup 6 0x7667ee86e12692076492b8077027a0d22252c25d0706483a04ec069105e1b842d084a50dc21ad47ee8069013a4afc9df8fe6813b0274398894f0db112968f28fdd0dc20e6c2e584a501820d240a2814104ba4b2c03b8f7909ee0d1a2d0c41f0d69167e30c828a87f3148c6ea437b952210748bd84a120de0ca441783f90afa45fa1bcc06d03f607e467f831b06f20dec4ee917b09ae4c5435a86e105bd076e0ed890c89631484272801882eb14b486b40f38fc20dcc8c0806d0f72435c0ba84b100ea03ca2cdc12f17b1166622084030e89165606983ec88df11bc55745939a3637da2c7c7710b9e2e1a2bcc21d183d02263b3808883a71da40e944c98c4a1322001c2bd00050bee3b482fa8013186c004437d8ed20df22b8c43f150d15a62968a688acb0c8472a431f863e49922aec5a90c91154e2d4879a8a9f16a430844b18b52182a255c5a90955050e2d484b08037050c00d44a7894e006a2a1c5f5003514ee2fc801a827f04fc00d44a18942006a290c63f0035147631b801a8a3318d400d45078c66006a280c5f3003513ee2f8801a89eb17bc00d44ed8bda006a272c63d0035127624e801a89b71e5400d40898ed20222061c5dd018513262998652805300a443744bd801e1392001c003126912ee3a48732894b008c618449f930227120a9c52d02a512161a9865088fb14c4904446f9fc60892229cfa7044910f63e8847c87e70fcc9d74435a66e0892215c77d24a510a62cb843c882300ac4c5400180022e821fac7e320590fb60178a7c87a31ba422943c3863648621dfc731245d0ee637293a8875f165c73d43aba13209ba1d3c60506fd0e769c08136873330fc137439787e635ca0a3c14700bd06560ca8fd2871b170400d438b82fe270a1c3c3a715fd0e0e3af875b056608ca1c0c31106360042002c00524b1035600280d4812f001404b4021800a00821b6c00511610dae0028c7486cf00149c44343800a3fda194c00507710c9e00292f0864b00149824323800a478a190c00524c10c7e002923a863b00148d8422b800a08aa180c0051a790b8e00283268597001419442c5800a2b22153c00516d509be0028a0284bf00142d0424f800a2df2121c005064908e60028afa846700143f64225800a2e02110c005166d086e00285a483af00145aa41bb800a168a0ccc0050b4d06460028b4682ef0014571416d800a2ab20a4c00516f104de0028b728247001437a4113874231cc00840e3822232a2064cae50b922b6a061c6fd240a41044a190a68153024c36790fb0ac102862048e0c81131a4434984c880d71fdc446405f800a2c92013c5210915007e732875a803b15242a580db14f9004e2e18da4800f421437c4005800e004c0028b9b004e007c04480a107da00741c780a900be01ac061884f157a2384560406b8152017c0028027003e022400e838f014201ac003801307da2e6c5528aa10fa62382061c01d0152083c02f80270026001c71a8005003e0fb4044838f0642052449182c521c902a600e8005014201ac0038013064205241f68b9b003e02245548b6716a21f4c976405f800a009c00f8089003a0e3c003801307da02845cd805f109e2af45498ac1087e03fc89c405f8ece0014013801f011200741c780a100d6001c00983ed1736017c5528aa10fa610fc6e88cee80bf1dac3b38005004e007c044801d071e001c00983ed1736028403589cd175635e44528b4d13661f4c3e3401d803a02840358007002638d443d8004803b001c0098e29000a2e6c050806b07da273419081491c6a0b34013801f0112006c00e87670a6627ac5a88b4f169a0e0c4dc8abd0fa6017a00ec007000a004c1f683210292006c5cd80a100d6273471a82cd003e02240548aa916ce27ec5a88dc50b921f4c091828b003a22e4278850d03ae290c6c4899f242102a6003800500260fb41908149003638a45cd80a100d627340138e35059a007c04480a913d62d3c5a6838313722af416287d307760a2c4bc812312aa373c449801d20be360416382c909e224ac10287ef0872305a054c01b000e004c0028b9b014201ac1f689cd064205240138e350f62246c45c8c9711fa26cc0548123003a13c4102880313ee220c5b240a9804e10fc003800500260fb45cd80a100d6273471a801f01120b045228e490fa61a3c5b240058686009c002800700260c84166801f0112279c59f8a9f014238d40a4806b10c22d0455d838b1686030c00d8ed91bca017e633828b12aa373c6c0905f1daa017c4cf89a91886251c3e385bf1419017e00f8089216227144a487c712ca26dc4a390a8800b001c0098321004e007c04484112012001459d8a9f1576017c09183e505823a8c18088a9119e4b9c0a48b4280bf004c00383210292017c009800726f60c8416f86ed018d017e009800720120c844cc82a680270324009802708ce001c054805f014201ac00280130dce2a7c0138abb00962b5400f8089038a21d45a0934b0462081461c8b448193017c050806b000a2b5459f801f258e022202fc013000e007c044805f0192028403587d3241a1b9c940928d169a2a94091813711464a12064c013003e0224906801080bf004c003858f1c55004e0138007003e022402f80a1071601ac0648013233a11bc091934d15b62d9c5a681131581004e02f80c9000e1f9c1c58013191a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c2036c78f158e1e3c3c98b0f01e60b743c790d700da170c738811504aa475c3bb898f131a265c6258e6719ba4ae45a28aab15f2031400e406d81e60b747a690d70f1e452c8eb80f305ba09647a6824b02de2e4c0a786fb0f1e435c3bb898f131a254c6258e6700da0fac4858577168a2aac57c8691166a18fc0628031200905be7a6837306f204b41d083d902dd096679680f305ba1e4c86b878f0eee26344168259022a0bc41d3cae715322c141bbc0ff22d50bc62e282f116a6189436442f185822be208ac6031e9a0de467f831b025a4904948917b26aa0454398917e84b31e3c3c98b0f01e60b747a687e322962e4c0db836d0c2a053c37d8777131e254c4c690d70b8a1e3c733806d07d62d4c3648379063612ec12c406d9e9a1da416082c90d4e1a940ef81e907da01b457642dd8db61e3c5b886cb01e61e3c2fe87931eba0e9c388858b06ee033c2ad883707f62b1c7a6878f03d60b7444d8bb305e23f5a1d3cf5d0d961e3c5638f4d01e617f43f181eb074e1d9c3b5867119690dde7a685fd0fc6162c1bb8b930f6606dc69a868d07b21d4c1d643a78f261e3c58781eb21ae3d34079878f0bfa0aec1d38b93036e07843bb898f132a26345558b35197231c44168ef712323e5c1438b530a1a44ec53343a783d63d342fe86f086ef17f47a6858b0ab61c441ba87e30f7230bc1bb83a700b21b5441d83c7032a18e42bf8d248d971e3c36546f18fc61ee41a58bfd05b11bb628f92408dcf12641eb46cb8d96093a338c953197219c435446e5825200640da83d487532ff41d446cb958e1e4c5b88b4515c22c3c55581eb05761ddc5e18dc881e71e3c12780f30f263c8486b878f0c321b2a2abd0f303d641421f5cdc3170503ce07986da86f33d3418d806d06e61f848d483d3056a357a079c6e51e9a0c6c1f583730fc203cc38983790f710fae7a683730fc23bec2ab40f39e9a1b943f0831b00da435c0798f211bd22a348d48389010503ce7a6831b00da03cc25d83ea8dcb1e4c36d86e50db61e3c79091f5161d1b9656d86e3959e1f5400846db8f1e093a367c13302620082364caf90d922aaa365caf916d2271c587461b8c361f5470387750866359a364c38f1b650f3e31283ce8d871f54021c7710faa010a04bcd011fe2025a360c12907ad1af620f801a8d6f49042e046af840e2ffa356c50d00b5105e579841715491a765b88b35014e3eca016cfaf0c2a00b2340cb510a664c9233cca170d4919de312916b22da1f320bfc17f14364382062c2c10a5a04cc07b80d30189146e54a8ab10a362b4a2f4c1630bd119c633886a68ce72b542958ad68ce31bec3518da90f7117162968ece82032b5456b862502010fae2bc8ea081c3012c6838127035e03e407043e183ca0b620d8cf6d0362242a07dc41101f60b72021c5c50c3214b44c7898d132e04d462588fd1886290c4a380430a9216c4464890707c20faa337c72b1bb5175e3478775131a310c4c78e2123a23ddc511896487bf12f40f1918a8087175c021411b988623244168c4b0a56468481b8fbb12163c6c4b2805b05920b1c0598a7707be16e408d865e805b26345ca8f8701ea025a015c02f005600b48c389d287570eac4e94667857e0fb493486a88cc314b42e88fc28cb32d4c31293448ca71c8c0c68b348ca318947d744e98c5213a42d8464f8a0e16020e6c1cd042919264a98c4b121649a45ee464581220b62059c82d0a56404c7fd938b1cce02ca320c51d003118fe2968fca820718bc08191108c7b2d4c7078b3481230af4048462383ca431a21dc43b0c463ada31bc775131a310c3d78e6e8c6b33a43554633973a1f0c30c8b4c88e731dc8b48b4c84e32e4c38c80ef08e609c417946278942024a278c21d09e10bc62fe879d049e27fc37d87e30f2630bc3dc8b0f09660d2c5558bfd1c823584178461d814e41a21d2c09b0749185e3b583350b651846400893288f701dc17781bb08f50f060db83c10d79183e27a85e523e20ad4386849907b515169698d1a872b136c1274213872a1c9c10985448c1b195c4b888230bb2471413480ab0e0642c44e191a28c171e5c19946098b9e16fa302c36106c63c0a023c98d188618642e48046847f13b44bb41dd81263bcc0ee823f1e0518063fb890283b73d7c8b5412f8ba204bc0ed854889f7170c83184fa8b8349c42e04247832e162c38884ad20de160486284610a3e1a1210cc5070c720f6431d81970b161c442ad906f1a4a4b2410c8553139e07e412345f98f62075a2fbc01904ba406a2fac625268517ce72e8a6c8be301d4038854e8bdf1b8413e45ed88c234948d5856103f6361a28ac1970bfe17ec1a2858b0b06440425685150b8e3fb22f2c4f50a0201da2e0cd0b003116763f58689064e0f24704457b8fd60f641d082b30b8230bc3dc85250b3a172c2bd8311078e24922e0c6690f6a0f5a17cc7eb0a4e1bbc548876505f230ba2cec5250fd60c4c18c83c5078e172c2e08688813f027c2ce90ca8b970acc15487608b8f1b848b945c18a4a344c3b0933d0dc21ce2152c2b3054a1d822dfc51f0a321a222dec24307a905160a281a48b77149c70445b781be1aba09fc13f07190fde1fb8cf08b5b253c36d45a98dc2349c35a45a79fce119408883c28b4b29c40b645a38c32120227bc52d09010dee1a284270a864dd42b1837b11e5) (ReplayFast.packedGroup 6 0x263c8e88cb91896254c34780dd140e2e0c8d2854d057e100c04887f312da21ac46e93b7182e0a540e6810d1b6e09a438240338066023e3e88771131e254c02e8771131e325c4908c4b1902474415487670ed21a3c051901d011e2aa2154c771131e325c49089531902497c4958a1f1eee0afc1f682d3218d00ce0368a07155e0c2c5bd8b5701ba1a3c3bb8b83121e263c4ca898d132e0af415f8c4b12c620b466e930d1b361004201803301221fcc42b881300a243a409540bd95ba022456f80bd055104063cb8ace81c304043b840bd95c209c40368a9525fa2b943e88f770ee226544b18adf131a310c814899719ba2b744c788c712a6159c4e98ab122b2417c4958a8b11b606041ef8ae101c2165405e83ec81c3038470642a980da2b943e889d315ae19cc3b888c5131e26544c68c4b192e258c621882d24c6468454586ff24f24e9a138c52d09b509662e1860884974aac44a89c884071f440f58be3131e254c64b8cb923a22484218911d20ae24ac1f68364834b01b465c8c4b12a62dd459c8a0b23a201b456592f913fa3f5c5ee902122ee27c426382690821052e3ba898d105a310c8d0814a816f06cc05b8ab283071cac26d8bf31ddd0406006898e813f141c2c140898112027c0c8816d020201b4811822102ee04dc1128797058a0ccc3a582bb06a22082080c24f013f01b4044809f0202060c4f38b41153e2d2457687d105722d148118b290eea263c4a98c971972248475e8abb269644749ce891922ee1aba0cac7971615060e0448195020206940c189cb0fa21ddc4c7800d09b506960369023155e03743bb898f189615a426d41958112029c0c787d10eea263c4a98c4b192e41fc2838b8f0d39040603680890c962b9456e8ad50fa21dd44c7899512a6312c4758ae10e56408c569926b15a6102454a89d30ace1afc558851b051a3f6421984e311fe240436f88db040a112443c852f03d23bc44a4409f80da022404f810102eb2d243e88775131e071408acb450f2e2c0a080c1b902021ddc4c7879700da045458581c516e904564a98115038a19b455a8a99160241443a5411580da2abc59c8fc9159504060dc8115014d023e047892a813f01b404481b90ace1afc3258ae515ba2b5454a8ad30fa210243b8898f132a254c62588eb24d62b843958ab10a360a347ec843309c623fc36f901b1b2e236c19d844907ba043a044c09f011204dc0bb819102da075c11c824f02020b1208cc3630d81040603682b9044a07ac40580e18b9e136a044c06d013e03840448a9f16922cec57687d101fe1dd44c6882d22d6136a044c06d0202027c04489f702322dd2044c101013e03840ba87d107561dd44c7898d192e2e544168431124202240c1c0dd030502263e88aa1152e10f4081808923bd060e3e88775131e312c8a184da82eb01b457e806d155e0ea4565410180da027c0708ae513a62b7456a8ad70ce62b343e887750206263408084da81c32b845a280a7031e1f444d083ab0eea0d5c1ac898f192e05342f0892b01c204665538b4f15ea14ac07f811881c32aac047c775131e32e462580dd002e287c2a6837d011d029e0368b7e813f192c04f805f162e01b45918ad1063a1dd44c7893d038a0b2c070872b0dd23bbc61c8e33089e087439a8045070e0c4a04fc06d0fd6027c112813702ee06440b681d701ba14ac162824f174a1cac11080bf1dde1ba429392410866113c61c8e330eb6087439a8e65008a04ec0da81a50c2a13e428e409f80da192c053872b02ea27443e88771131e26544cb8953192e32e46388cdd2572060c0708b4115762a7c9a58b2912424474025809e81c301b44e887d10ee2265c66e92b9131a20b4621898f1972312c640819515862a9c5a78b3101ba328c29591a1066e0ff4070419580da27443e88c810ee2265c66e92b9131a20b4621899518e2263c64b8c4b0aae0edc49080a3195a07ac49591a119820a24411418380da1dc44ca88eb131e325c625895313a22b7456a8a9515ae2b4c558851b24d6012c9318409086610dc23e86df0062081448c417580a61cac3f586e90a4e02fc7778c391cda38cc3b1875b2482113c102821d0e6a0abc37d8e65085e04ec02281b50922069418986630a3a0f140bc80cf0306080c0ba8b41032a2aea101c06d16ea2b2c0cac1eb24061dda0c1c06d15ca2b540bac7d1211904560c787d10ee2263c4a98c4b0d39029e5708b4500da2dfc5b88ac7014e063c3e8810d0ed22022079c4811615023e5c19159057a0afc1f640798e2a2772036cf4d00f203cc036871305f228148a540799e9a03cc036811500f203cc03681150bfa023a08ac78f022a093a0b7c5a91a66381208ac7930f1e2c3c08a824302ea1e3c0b78ac682eb01b43898f4d01e61f8c3c9871b1ce20fd415a81b50cfe0f4c1d983b082df3d3407987e300da1e4c08a88370e260be486b878f0f7230bc1a580c502de2b845a280a715f22ddc16d8c79031105be0798f4d00da1c4c61785250fc61ee437092c10eca0f641e48202822b03cc3c781150eee263c6258b45014e13ea08ac06d01e63d3438982f921ae1e3c3f187b9185e03142bd8203078e06d40ca85ef0622060c1548a8d0d760fec5a281750c39031629281bb0b3a24940da83c9267a1572036c78f049e03cc16e878f018a01b45b840c59e9a0dcc2fe8d7b06ea)) (q (ReplayFast.packedGroup 6 0x2ca40368b490fae2b543b8898f192e248476389e7130225244ba888b1036265c4a3898d188626546388cb912a62aec9a590cb051245dc02588b50122087c09a82d90f4a378a019c06d002e00cc5ba839d24aa2d940308adc806701b400b8029064200cc0268775131e312c65c8c971242018c4a9802b0111018e3b4807c809b01b400b802906421dd44c781a5006701b45728adb15a60c842ec90811c5a1024050898f0dfa35643b385310a5e312c8c5855102be00c455840298052005c59f8b4108ce01b45a48ad50fae1dd44c78c971d8e26044f389211292222c40d886d102a24ac4cb8947131a310c4ca896318e232e44a98abb26960a2486582b1009e08b49ce8a570d5201340078ed70572085c7108a8b0c421442014c06d002e00cc0148b75073a49545b2806194ca4204585898f192e1932014c0170066119c014806d06421dd44c78c4b192e32e4030892100c64c8c03e80898eea09c44c740638eea263c3b4876b02e9018603683210eea265c4a3898d188626544b1898f1972254c5038b7b16da1a3c8e8829300c2175c48591db0c42060409a8a1f1866176c495406180da0c845b68775131a310c710876b057201842b381cd155d00a6031802880fb1d9c3498088805301b400b83210eea263c65c93230066119c01480a32046063c101807c814701b41908775131e325c4908cb918964744154855701131a4405180fa805301b43ba898f19724c8c4ca8c7118962db456592f923a2202416c8fbf1b92414482b80df0d223c6c52b802904c21042031c01700da0c8401980612046018a03ece2d1581018e036876b0ed21dd44c7817516fd018603683210eea263c6258bcf05721dac3b48997128e26340ba925d16da2d5c6628905023500ce0368ae515b60c84716908100da2b942ec8997128e26346219007131e325c3d5899512c6312c56e86ff031e04d44e9800915ae408c56f82931516208c85880aa802f00cc09b8089032205dc00b822106ce018c03681490d1e0894137864b00fa14c4297806101ae07943fb812b03da0c2c2f0881a82570d642f18fc081af3f1c5ee407d8d1e19249b4831310be26ac87b88e712be17844a886ff01ae30445ee81e50529018e0c8876b00c62e9416240638322018606e816c802f00cc04480170321014615e876b00c610c42f180df06220bc200bc06d029205dc09b822500c2088c02887cf063a01f400b86ff06ae07b416c8c4917b501f603685910a4e08941ac85e301be0c4c16d852d1132141c4d2923d0d161eb42f286fb049e0ad424c401780da1f3c2c885670a4e119c347822504de0be42968507247a1a2c0b685c3034e037418591d1002e21044af889b02562ecc92f894900fa237425e430b8a62287c1f6892b0aa2315c92f405180da05dc112830b00da08940bb833b00a2017a19dc3590bc6037c459405180da1fac2c885670a4e119c347822504de0cec29685310a5e141c91e868b0b8605b40d38d8f01ba252440d881311ba1fdc8e8884112be04ac25e8050867701b4233868f044a09bc485885f1082257c4d88951112a40a4149925f1292204c4b2818102da03746e4812b03d60142111c06d026e05dc0a4868f044a1dac15e82bf02da0374111831107da24b437f835705c2312449b431186b2178c188854a86171bfc1ab81ed14010bc66848a5e84470bc42a6406180da0524347822503ae14ac111806110be2544486889506160c4c49b86ff05f10c4e1ac85e30b6d0be6347885f121a22541858951126e0be43d083e08617035c82c87a305b50be6347885f12a224dc1f6879f26b90186036868f044a09bc15e82bf05f2100c048830b00c21bfc1ab81ed126e29244ad89a5113e33dc3d6430b8816100c40d841106160d642f18311922e244444f89a505c21a8c3d6430b9036104426a422380da075c29581490d1e089413788c502ea246c4af89b123420a4c41182230686217c4d28951124210c492f892a844714ac347826f05720af415f8a27004215cc111840314ee07ac71e8ca285271c9c14942f982da328c178c91317661aa416ec1eb058905d64a98c4b192e474448589210862199a019c03300da05d456a429580ce24ac48487ef0a260ffc21c846c817b18bc662818b1d05023e46b84e10fa2325c49088c7038a23f431284af22d224ac5458a3f0fde0f9c709404d80ce24ac46c87ef081a188a019c0bd006601b45ba87d100da2dd43b8898f038a2c2c6258aa701ba450c2404033817a0224019808f0fa2192c04480bd0066023c02687710d1e263c4a9805d04e34744154404d93f62ccc3e884090ee201344c787670d261a444a98c4b192e4e2c93589210821023e0368b3914161ddc0368b7b0d1e192c4c789531972192480a8d5303da2abc036852d140e03746128c0d098e17a2026c7712316263c4ca81eb03ca07b44a98c4b0c9223ac3b58477143e018c40888ff14be45340b19115009900ce23380bd0112192c019827108ce023c0368a07155e2dec57e80dd0d1e1ddc15c898f132e2e0c7df8953189632e48e8914f19ba14bc6068a1f03d607b43fb881100a238bc40d892d1cf21542138c08f00da2abc14a87cf063a029c16985c304e2372a169c5910a4e48f4346867507b10a560368b7b0eee2634621899512c61a3c17b856708ce40a40538271039b01b43bb899512c6) (ReplayFast.packedGroup 6 0x1cb2035c06d16f6035c0368acb00d632d206cc2d323d601f6293846305a501ae0368a0712a632e46f18c351f2e3904262834f14e5003e036800f00d61f445ba406b80da003c190800f0fa201b4007807d002e2b9497c806d15961f3c18e80411672035c0368a070eee263c4ca8953197231c48bb8f9701b21a4c557804b273a01ac86540d98eee263c4a9810d0d52131406c40418b2e010203ec00f0fa2029a020c6e90a4e01f407d91b904fe09e43b1825d036a010206cc06d140e263c4cb8cb919ba03645394061972a310c1c789890f8d00ae51d890a801f00ac0078175090201843ba80f3931e071457f408d89da1a140b2838d09b6103c726855a8057003c030802b00da2dd427980f2805701b40158325001e01840ba80170eea263c64b80a30f4e170c65c81830c6a36641fd87690119060e2408cf282eb003c0adc06d214100ae0078061002e13b429f807d0ee6263c64b815b01461e9c3b9898f192e24844a98cb90056192c0ba89a102d2101c26d875682eb136c59a415b80da1dcc4c78953197200ac4cb8cdd132a31c4276807d15964be459c917701b22abc2378ef7273a056c0ea8fd714521fdc20382611035056e77b826305ea29ca06cc06d01b22abc6db804b1c5d04ae58a804f1631046e05b8b1882331e5c58240b7905a310c2998625173a33048d088c9088d003e0308017001e02dc58f806d15862dd44fb87731322263c4ca898d132e170c2e485d30baa325c6388c4319ba2d943d4807d06ae2cc440f8949112221547698aa70096341c16a90ca816f01b45ba818f09e60652007c061002e003c05b86bf0a7e1dcc4c781c5016a2ad43cb8ac681cf1fac7e683d8816b26442ea8773131e254c85f85d3192e248440d88d5103e2244438892b129226345ca8c43132a31c447e8cb903d6402c00182890ece295c61b8d2112ca02d431491211bfd02de036800f00c22b2c97c84350ee618d43b3876916fe1a4c348898f101223f4514811900da1dcc4c68c43131e22bc56580e7016d046603684c3096e101c2d88b390c4a408c5ab40e780da0d3406bc797162502de036815f140e207c4958887117a1fbc1ae80b501da0d043e282910475003e03080170a7e003c05b86bf0ee6263c4a98cb900561bfc37e8773131e325c257881b11aa207c4488871131a2e54621899518e232e44a98ab7000606cc08540b780da2c9c007c0610d7e005c29f8773001e263c4ca898d12a632e46388c43172a00ac06b818f038a02dc073810b8dfe1dcc4c78c97095e1bf440f88910562206c46a8871129226345ca8c43132a31c465c895303d6000c1168987186e081c3d28965147618a452140d780da2bf43b9898d18862e5461b81b30d7e2dfc52e87971479003e17b80610d7e005c29f8773131e26544c68953192e32e46388c430056035c257818f0dfe1bf40e2881f103621c444888d501ce000e0f58289056208b410b800f00061a4c77b840d0d51039e3cb8ab481af01b43b9898f12a632e4015898d18860bdc97c80d701ce0c945b68619038231da073c06d15961dcc4ca8c710df6039c07d8b39021629cc1318ef7155d042e036899719ba263c65c80d905c2056c6838aae81b301b406c8aae81f71fac374807d0a4e3a348dc40e780da1fac56586fb098a13045bf872b009a2ce41468aae81af01b497c8773131e254c65c802b01ae0c94589879716fd035e03680e7098e170c29f864b00fa2ce48bb85eb01ae24c4134864481cf05840b182e081af18442f540c9836e0462030c061215d028e26d818e81430e3c88f830280c32b440368ab10ee62654638898f192e26340308acd13a62b9435f80170a7e02844c887a91d4a170c06485d30baa01f4569804f014609941308f508147028c53540a180da2b74558877319a2018456689d315ca005c0c786ff0dfa02846ac80d7064a2b6c52580df8c32388a06bc06d0e561bec4c689d315ca1afc29f864b0fd60134569804f01ae0d5408040d79496028e028810a814301b44c68ab1159a274c57286bf0a7e170c3d280c90b92175403e881b15a620cc027805101ce042c3cb8eba80a3012c028406180c22b42044c5270dd2181a030c06d0ee6263c64b8ae500c22b6c37180891d4a1202044c06d134e2b92030c06d15621dcc4ca88eb18e2263c64b8953131a2b744e98ae5002e14fc325806113221ea42e1816300fa2b4c04480a1152a028c3558ef7080e09844f240a382c609943508ba31fbd02860b186a71cf209944f2408980da2b4c0b1864b0ee6265463889d315ca174c54a804b1b82014203ec6e90b2e4c1c029825d07a23a44031c2b30031018603687eb15622b9435f80170df6063c395804d15a6018402784da80c32b4c56b858b117e12b42fb8a95003210cc025878b258101464cb8cdd131a310c4a4881b10aa20cc76980e4809f20b4621853322d22e748d0913b052e111a026c5270dd21d6a019c52d036100a6375898e802f005c0148191006604dc1108177054e0b1466c816c806700a40c8801700da00cc0a48467044a0a9c0bb813704de0c84162868f0bb22e140f59153009a0cec7df881b129221d44a1895f136220544458901006a401c86584bf12ca06a4027404d8ed60af415f805107da38fa019c06d0642089415385d9026e093c81184db03ae13240c1402980662d0400b8b3f0052))) (q (q (ReplayFast.packedGroup 6 0x1204047c98d1886023a041c9db161a2c2455a8773131e26544c68997192e31c462189471d8e388458787071bee2c040418ae7041e3b0408e81e712ca2524533850f0bba3fac0e44083961a1dcc4ca8b0f0e0e37dc5808c7105ee2a6426d804b010641b44c68c430b92094c041408f98ee18642e481c0802f084411d40038352000c08487cf0462023c08780030176075c2998003029e05dc0e2891b10ea06cc09b8017058a01040f5824b0d261a4406840bb800602ec087c333020f1e5c12740bb802e06cc45f858b0ace000c0bb8137029e09bc15d81c506a221d445182c5008207ac4e48221113622545d982d722ee093c0878239071e3e1c5f08e8b067202ec103820b02621fcc3ff8839110e041c11d804b04ae08d2087c4ad248217dc00c845b1dda0acc18c8737021d023e001808f049d08661a490ad0e21023e001813702921a3c0848231029e06cc0bb8017058a023c0eb85330496182a06bc5970a4e07849839103036e014c2ae85031cca28c410c408f8f9e162c13f8333011e035c091810b036a18ec1cf822b0d0d09fe2c582c5026e0524347814f05760d441868e4f04721bec256872d02160364091423180060e52068c22103ae05b4025913b080208c411a80d1050e0082115c7eb23720ad41b086e684331fac2cb91030a4e07849838ee9036e1cb402983af25a104260848003049d0426084800302ee04dc305814f06a20b745004109800605dc09b814f04de136c162860b03d60714084822b10ea26c42ea87c70f8a3324007862b203e25920d4c00300bd021e04381a9053619720d9c003049e1e5c00181b3066501b6036821884f301b4252427180da17c2131c06d25490986036855284a301b42a7423d80da0e0a119c06d04a102560368094845f01b4229422d80da0daa114c06d11e908960368568844701b4505421f80da0b9210bc06d070908560369128840701b480a41ed80da4d8a0f2c06d24b907560368564839b01b469d41bd80da4cca0d9c06d064906c60368a3c834b01b4986419580da4cea0c5c06d0641061e036831c830701b4390418180da281a0bec06d0465059e0368afc829f01b4112410d80da2aba080c06d16f501ae0368b38805701b4589400f8dfe08ba001c00316e201b40018b7515ba2f8c4c781c50329000e036802b064201ac001800f020102e637e85dd1321003e3b9898f038a1a3c4a98c9701ce003c02e8997128e2634621899512c623f465c802b002e14fc463902909c2053c76382d11036207c0338801125618840c08ec1106621b446f888711f21f1c11e818b030e059c2b3817d01722ad4086853d0f2e08540c78c4123b20fa42348444821b14e42e484950b6902e63b58809021a02e20bec02b0ee6003c4c7895300ba1a3c64b80e7038a231c4c68c43132a258c81484e1029e3b1c16886211d82265c4a3890b02fa0174240818282fb17240be41839036024467991770a222a620b3c98d18861f1c4cb894704a6197c2e4829b1d06136c5a9414f8ee6263c0e2811982ce2c22086c1eb053a30d49ce83e30fdd0406036802b15b6000c00783210ee6263c4a9805d192e01ac08090b10bbe1934567410180da2b6c34783210ee6263c4a98c9701ce2634621899512c60b4475f807b837a2b3a001c06d00d600ac1908c65002e14fc007802b15be2d9c08089fb192e26044908ec7103623544a48975111621ac65c8953158a2f8c4cb8947131a310c4ca8c710ece07ac00190cb2016261c144821f00f61e948034101801e00ac56f8b6713f62f8c4c7898d192e07144c08ec712422c344a489750902310c30c85c9043e290a07dc797014d039e37f87a904ca1a9a05acbe3131a310c4ca8963131e1f4405a83551d8902d664b87d1216a1a3c81488c715162834090408f8b1639942ff81b706c6039c3a7402b80d61f44035810101f6003c3b9898f002e00ac0e2879715fd00ae3b9898f192e24844a9805d131a310c4ca89630c9614fc3f5808f016a1a3c81488c7021a1cb406c812302161bec732899117b61ea40a789e503ca0b3c015881a821b162c64b892102f606d431d8a8b0d0e12bc276410b8fd61cb43ad875d0a3e018a05ac773131e07143cb8b0c811f1dcc4c7899518e22634621895300ba02d434789632052071408c898f12a601744c6882d188626544b184db0d1e14cc48582bf011d02d629f8ac503d60a2426d810b0169040607d810d020105d63569168821b01ac3e8800f15be2f8c4c68ab1131e254c82f8b95118e03ec0c48acd021a2b4400b858b095a1cb455889d30c96003c29f87eb01b2048c5698e6d152a01440a78e6502cb4e0c03b40d98fd60362086c06b001e2b7c97e801715ae2b445588be3131a1f444ca8963188640a427088eb131e254c325810d186a0fec0b28ad3087e02f401c8a9482cb1fac558882d13a6165c54a805305d610cc75c8a3709da1854881410d97c626343e8899512c6310c81484e1131e254c82f882d11d6192c0f1810d15a610fc62080bd0452298a086c7eb12c613844638c970fa2274c0b2890b152a10040868a8b0d460d543d441658a6614d429b84ed0fe6440c5098d1c821b1dac16491a1144e195c4b28eb911f21fcc24b83f081f701ac0078ae10fa2063c6e1900b158d01ae036800f15ca4be403580a681af0b4c8dc85fb0e1a0ad403e84991cd6) (ReplayFast.packedGroup 6 0x1144128801905660322014c02900be00a4199814f02ee071448d814900da043c0088055044217e40a781c511460aec04181490b1612b411c8f8905890156199814f02ee0d4415d8003032e03b40c881d70b9e0752014c029127a00a4568805515fe00a6036810f0022000c34d802913a63d8456f8acf0fa201ec56a85cf01e62b5c0768ad31f1a07264c882311ab103b60da87eb0a4e03b2079c52d0b9e1f4421e8775239223144c78485192901ee7b08adf0006065c569824717c62b5c4c6858b095a2e545668189156100a6036801102f6043c32580030d3600a415d807b00aa06040808f310a5a03cc0358777222e263c34b8c4b0cc20434084c777132e33744c78cb901ba41d46e482db080a09944a4881f10aa219c0d78f9903e103ce03d8055036a1fac29380ed1eca189415d80f3069a0d3c3f581b50a4e03b47b2810111a23cc40c0810d01ba3d2c48787770b9a263c4c6892b197223f441688f1066e28ac60a849481e71fac0da852701da3d943778f31039204343838e25175101ee325819700aa040403582471eca08cc256816711423d2a014c02b0fa201ec01440ed8c761644345407b80561f440da87eb0136000c0cb81ed17c618ec2c5898f0d0e325c2e185ff23721eac68d82b5069634042f6858680db01b4199805f021e05dc03d8083832216940a7407b80060044087817700f608840a781c5123605242fc80110fd6000c087807b0106093c2ff8d1b2372162c3f5872d0d32147c33280190482133c2c040838b161c442ad906f1412109c23084ab03d6093a03dc6ef00be00dc127406d821e01b42e1808300f63d84080802b00d60aec1238f6501da3cc42968777222e263c34a8697189632e42a4854b080a10447cb8f4a81db000c008810f00da020c03d8f6101da061c8dc85ff1a361f3c015806b02023d2c079834b0eee26345ca818902ce029c15a872d09321a6437683d681e73d2c2c5802b057604343bb898f19720b6c067856107f60a34130850b0e5a1a62076c93d020201ac3b9898d105a1ec47b2898f0b8603b4079810881db1fac3b9898d188600ac2c585ff2372346c7a580ed0f8a1f1c39186150d32440428f85ec80f7020c03685c300061a6c03d89d3159e2b4c3e889911ab20d4c1aa8baf098a1304558828d152901ee3e8806d0b86043c008807b1a960c7a03dc0550fd61f442e18003005217fc8dc8be31ab2346c15a834b00f61cb424c92a107b60f5c28f92410485020e008800300da170c08780831ec2065c0bfcf3101e714b46e5810c810700440418ad100061bbc01b8ae0810701540018aff0dde00dc079406d821e020c036823b1ec22b7c5698ad70fa205fa11dc23b049704047b2806b048f31bc3d8423b8fa201540f6cb0d160a2c040bfd10f0f6101b60bf8ad102fe24f40bf81870106043c115897d030e043c00880030e22033c036883714a20b6c459889518860b5c73785ab26a101b62c5855b084e41bc38882470c7201b469284ab03d505fe041810f0022000c34d87eb02fe274c7b08acf15a61f443b9898f192e07b456a8f8d20fe451c118c35306aa2eba0f6c58b0e22156c8378a091a4a109c25581eb15c105fe041810f0022192c00181ed030200ac03582311e6214b43bb898f132e312c65c8cdd0cc23d2c08680dd20ea012c683840502fe4432118c7eb0b161c442ad906f1412349421384ab03d6029a0f6c0110106043c3e881ed04570154014c9db00522c0a0f6c7d10fd6000c2c587110ab641bc50480cf1a4a109c25581eb161e0aec1a8909683d71c1c39686f904924b22041c0830022000c377803703922b820f3c5910a4e1fac8648683036e0f6468d82b30b75075648a816c839303cc05341c18dc213343838fa905f906ce8068d1a821f120408741a9966a337c555410f821e0e5208ec7eb0dde149c38380370b7606d428e82b50bca1a22087c4db15c2136c05384db01e71f4403d87748107061c3ba8ad101e624f201bc707021500460088082806b02ec1274011806a000c00880bb16d100a62e7852d0eea00a46a640118316043c008803700863cc201bc10f0022186400180350dc2062c3ba8995131a23ac621882d0f861c8c08e8f651d4e00da08ec0691e9601ac3708cc71bb63de47cf8433068e482c35c83fb13360432008c10f03160044240802a821f00d435f818b021e04543ba410f8902043a08ccb4500122d4a08ac5c9132e251c4c68c430c321f0c464813508ad043e00180350176062c3ba807b0dc502ee266899d1fc901ee4c781c5161d00d60c58011021e062c00881190176062c03d8011022a1dd44c78c4b19a2000c34d85d91c5a30ac01a811d0b460a2a08ec98f192e17643d58269189630ac34d8ec7023900d60c58775131e325c2ec87ab1c5a09a44c68c43132e251c8038135189630ac4ca896318e2004455a81ed159e3b1c5d784c5234615242a8876701ba0b5401a89c2823b2ebc26284f70a91042679881c516050346581802b00122c1203dc07b0107062c008810e80b72634621932913b62c345828ab50f8e23246918b0f0e0e37dc58080bd0ae2016a03dc18b002201ec0c58011010602ee07d81d48107000c041879716d21dd4001808301761e5c34d898f131a265c64b8c43128e2ddc7108af91d820474411896909023a94216918f09821c0a05dc2f70eea)) (q (ReplayFast.packedGroup 6 0x2c401e80df03161dcc4c7895300ba26345ca8c43132a258c0b28b6f1586062457a4165992e062c85a816516ce2bdc98780b921623afc16090470c3e2f620b2cc97216a01b4560818915e500f60c58181020200ac7b48f2302ce06c434782c104261dcc4c7898d115e310c5ca8c770f8a332475f8be11f0e022c40e800b0386221c4288ed7007a4244863414b831602d45b38619261d050e2a1837e8243411c530410f82ae3a2a06fc18b161a276c5738b0916161a3c3b9898f132a26346688953192e258c62180e720523b0454585df029a037c26d40b18ace043c015810d00063d2c0c581011ed21dcc4ca8963131a310c1498f231d7e1a3c814808b1122209c46f8c71131e23f44a98181127a029c26d861918ee0e248d482052156310402593b7097a11148ec86a91eda0f9c13383350161043e0c58773131e254c02e898d188626544b18cd105ee043c0478121027b04240c58b65025717242cf4121816a04545b3410f936a254c02e84db1b86043c5b8408f8316023a087cc9712a6062c5bb8b6901ce01b2084c2cd000503ee1c9812081bb498c0a540c99d4a1e9c2e78b3e80132bbc0048aec814b18bc7d6408f811e2c22036cc9721623afc168403f8b922cfa01acb7713fe2d4c57c8b35158e15c43bb4029889a3b42001c00300da00d401486bf021e00fc0a7817702da06440eb8f2f047100fe052803f0fa21efc7b28f31021a059c6379148814b029405dc775016e2632001c06d006a043c0018187014a0b2c02f8779239226341c4882d03b502962e281d71eca2b5c5508b3b0b9e4df2008d1c91ec9000e0368035000600a400880bb01ba1fac06083a3036a026c3708f85043a21947ee8bd3014a032439f86d68177000c0088029006a01b43f580c1036a037405d83a301361b845488e6b23ca0ad403b813d022e08740ec873f209d037600880030052042408740c18dc209749008e331ef206ec00c84590a0647fc341868b0eb605c468d406d806a000c01486bf021e01a4036805f030e1dcc095898c80db00a4001882f006a043c00887eb01f606d40a1806d073e47942de406d800600440878029006a03ec0a180dd000600440878029006a03ec0a1824301821dd44c68c43172a01b40b28723028905960da809901361fac41786e102be17fc0b286fb13420d2c1ed83d50ea6068c806416580d21b842d08fdd08be16b20afcd1b02c905163098b9d17222c120a1c1b501361fac034882f0dc23e1405d8261043a39ac04e8fa50e7e4afc36b41098382098207dc0110fd6000c014882f006a1b8401b80fb23ca027468d85ff036e120c0d280190ea648fc806403f807e1f447b082b902cd03ee00180290022043c37080eb806e098206ec16d0666075c12d8238818320dc3e8807b836200fa036c1b1042900fe3e88f65021a26140b34035806a017c00180110052043c01a803f030e2b443ba898f132e337495c818700f624f201fc6e1105e162c7bd803f013218ec2c1819f03263eac05d806d018207dc8dc83bd00ee09840b9821880db1b847ee82850e9d00fe370858b1ef6331c12e80192336495c05d8261007e346c38b80eb077900fe3709125243e1b647db8fdd0ebe07f413d867d043100d60018029006a0044087802900060374076806d0d3603ec4e98f6115a62b543e885cf0a5a1dd46a6803f131e057c6258c971a821e9c1348bae81f7000c06e863b036a026403687eb0dc2331c07d81291a6202ec0a1810904861b941a5836323ca14946f781451a3607ba0a2c03f02fd04260888e87028903ee001806d0382029c3e8822a81bb01b43f586e1198e006423292570bce0e5c7d2406d8fd61b84663882f00da097400c85ef23361b641598fb70486085a036c58b0fd61b840da863b0d0e160c8dc8285033e4cc2014c02900da041a048cb211632091c58a40838df6264203dc0fb162d01b6036856d005100e601c804b041a40fc366406d8052043c008800300f63d8456f808315ae091c0368ad281073d843e889d306560044001805515a62f8c4c78c970106016404840839ec2000c008805515a62f8c4c78c970fa2274c195808301232b5454a852d228e41fc7c69159149501ee087807b0122092c01487d10eea2634416879716ee02b65a986250c79024603d8029021e004432580030d3602b40bd8059021204340c0806b1e963cc43bb80dd0a5a263c4cb8dcb20ea32e466e85d107fa0cdc0488f9882131f443ba898f132e337495c8e9301f7312c375914280b318ec0da87eb0b16016434392c31cd502b601480ad01f502460d781090122215a056c07b0052043c04187970fa21dd44c78c4b015a2d12041c0110fd6000c2c58605010617fc8dc8d1b056a2f8c4c68c43034a19a433f92a10e462f341c483d3048614542829100834b0f6c1eb839b0485020e2c587eb141241bc2af801908c20acc064883a80f700443f58029021e000c29386ef032e01ec08080551eca18940538707031a1c8c3bb898f131a312c85e843326d60fec0d2405581da015203dc011000600a4087806d80da004407680030fa21fac03d8775131e325c83f86fb031a1e5c808407b832e1fac59d8b450c4a1c1c701818c80db015437780370fa2065c23387eb168a1dd44c7898d192e310c83f86fb0ca62e745a9405580a6079c2c881970dde149c3f5848f1bbe) (ReplayFast.packedGroup 6 0x28c5774015807a2c145738a99255e02ec2cb81e10abe069c067801481772c144168b9516021e04937843f09721f0417d8a788173000c2cb82c28163019c01e80df0eea2634621925b0eea2634621898f192e42d44ca89630732136c0368b6880cf00f40338b6f16162d3c4fb80b1168203cc0d740b1807a019c058800316de2d3c1238b310172189418d8efb1bfe1c8c5b88e650fd604b434c91b901ad02e60848b4f0c4a27dc5b285c90eea334414540b1835e019e01e8067016202ec5a840b189b62dda033c773131e254c02e80670ee6263c64b89530d1e039c4ca8963131a310c03688c702e501f65a68b3f04d60372033c03d161a2c143478be3132a26344b18c43105a2c3c2708d9b05ee2a640ba84da807b019c01e802b0eee059c080898d172a06247a5403d8fa200f40588b1f007a02c45908067007a02c457f856717c6263c4ca898d12a6325c4b18c43172a017485a817700da028c574403d80ce01f42b3810100563da401e8f3102ce1a3c32582c10ee6263c4c6890b0a5a028a058c0670ace02c432580b916de2c2c4fb8af50eea263c4c68c43172a05dc051c38f0582310c5ca80a3148902e6058864b00ce01f42b380b913f62c345a18775131e26346258c97021642d4006c01d0019042e5868af7071e0b046218b95261e028e8238cc9014502e6058864b00ce01f42b38be3131e26544c68953118e23ac4b18c43172a0174270814b016a066c3258be3131e254c02e88c7016a05940c786fb131a310c4ca896309c22e544758567017201fc091810b02f6067c1c78b9e833f1a3c575840923162acc0f182370ffa3f6203fca9700fe08445f0419b95da0f94160911f173d052e08489530d1e325c073805d189602c4033807d16062b9c8a78193029626443d485e314d5064e0849147038e450a0a5c68f0c9602e4580840923162a6455a812183c608dc3008fd88173000c283818f0fd6164429380ed05a61a2c0d283cd0c1d02c6084806700fa1dd44c7898d132e312c64b8c43172a251c0588b6f16ca2c2c4fb8af5168249548248ec11c420b045f08f870f561834523819a81631dd44cb8947131a2e54621898f192e019c03e80b1161a2d9c57b8b43216a17648588ec10172401c160812081631dd44c68b95188626544b1898f192e254c033807d0ace1a3c1cc84e101ce40a4055814b00da2bcc81282c10147447c3184067800601f40588067020200ac7b48f310146061c0968777131e254c0c991d907f6088c2c880ed1dba479a0c9c99512c623ac4c78c4b12a626340868f6902021a3c0c0864b02b614b431f8e6712160b240c9806b044a080c60880db04ce0a520c9c003131e14b418d812d0d1e16440768edd00a612241fd8be88147019c03e8f31005602c449e800302023da43478773132a258c4c68c43205241244c78c4b12a60604051859101da067c76e852d01f618fc4b2805305d60fec35491d91de2099c4a440a3821a04047b4868f0ee626544b1898d188640a4475898f12a60604325806b0446080c6a98f4b1fbe08dc0f184c10ffa144a033c067163e019c5908067030e02c43258773131e254c463805d02e62bfc033c0b100fa064c5858b4100062dbc56187d117c626346219049132e33744ca88eb131e325c62589f70c961fac0968aa70146264483f87a90b8617842f18507033e0d4c34480671662069c4848d070a8e3f62051cb6f0146451c483852d01f6173c1aa83530a92131482d41af89b62dc20c9c07d0162064c58687d1035d064e3e88192835f2d0c3b9898f192e42d45628773132a23ac4c78c4b12a626344fd864b155200740cf80a316662644025840924d6178c3c6401d8a5a173c8a18e6701a600720d2c6fb031e1cb43b041938ee6263c4a9805d0162192c03e88c702e6064a0cfc0030b2212b476e864e8327000c347831b16060b7c75a80530222077c5ee8c3516020fec2c88edd05d505ce05a8169814605963b9898f12a61a3c64b80e7131a26443d491d906aa05a4201892b0a8217ca09ad241070102ae084818b0ee6265c4a3898d188626544b1898f192e312c5868b03161206f458584e1238a38846ac80ab026a208a03ec16500fa04040158f4b02e605fe450816682e724f4012c7eb004901f63e8807c804b000c2c58ef3095a009492083a10c72282496286d50bf607d49454025800604b418d858b1de646a49198075004a1b542e583d880fb1dcc4c7895302ca01f40bf817280fb01f43b9898f12a601744c68b95188605942b3819f032603ec0bb8af7261e0b045c886290347411c2234193833e2634621899512c631c44c78953161a2ad4585819315ce1384483820f20be05ec0768a9914ce3fac580419f931e254c0b9c58b09da156c1fd817280fb05940b8807d02ff05fc57f407d800605940b8858b095a3bcc0c9819f0fd601f45bb419f80061dcc4c68c4301f6263c4a9805d132a31c42c58ef3016a41244838ac3154e208c3f5812d1112067c1c49241179a18e43918b7107821a2a0cfc003063646a4919820500ea42ac214804b1661064e001858b1de61fac587807d9cca1cb4085807d024505c62c584ed0abe05c42ad417f93be2c8405a8b1e82ef03ec05a890715ea4c44160838f17c2002c7b681c282e7136c0c78dc324fd05c628384ad0c9e4a5c1c684db1c9a12741fb41658ace)))) (q (q (q (ReplayFast.packedGroup 6 0xf42e29385263630ac03240a395e6275c032403580061f443ba898d188618cc23987c1132e33744c788fd06363bec1a284b3084e009c19485c31ab20cbc2da92b909d61212013c00306363bec2c940178016009c00b84db006901fe03f80291a36028c052c003084e107c35880a48147000c27686bb0ac60a8c049852509420cb203fc00309da06dc1b880ef02f2158c8cb86bc8053190c00140178fa2009c01d8be3131a005c3f58b95188600542338197023a149c03780290e46194c15586fb1a360acc4c881b70a02403412c864080531f4496f40178fa2002c5f1898d1886009c92d80170075009e0018be3131a310c00587d1002a00a43f5812d00fe028c68d8345004e13d419386150a3214743e1924100321c8c15985cb054a0ab2051c0030fd60c6c03981b70a0248cc2df9240804f000c02984db0dde04b43f58d1b068a16ec0c684f508460acc01384dd09fa1ce203fc003025a0c6c77d84ed1a360d14213937509ba189c2b14029802a002c01484db17c604645b4403d8dde097c02983f90006014c377831b23e20d1407484190922123403f86b48053000c18d8efb1a360d1421385431bee0ca2005c029007a2f8c4c68b95131e325c625803b0fa2005434d800b008e01bc74e85cf228e41fc2968353061e0a0c706406f96860f9497740378dde03b401b404780060c6c09680af05be3ad4479811104c21c1c01b872d0d624a8443b80628017265c66e898d172a263c64b8c4b19a2159c3e880a30016073c037400b8fa2263462180fb008e002c57940a380060c6c3e880af11e6028c95c837100ca46047a08b3e8147000c3e892b900ca45ec59f8d3f230100a65f1898d0fa200ec2b380290c96028c01e80150156136c57c40ab8006141c18d812d05be3ad405788f303f617948068345196601f6250838c805300f45f1898d172a310c01d87d1002a00a40558b67261e2bdc75f807c815700f400a803b0052005e26d8be3131a310c3e89049172a263c64b8b692162005a005c98d172a310c4c7838f00162e4200bcebf1c4225944608881002e062457c4029800600a418d87d1015601cc05788f322f6136c8c0834b178a3562055c0030fa20c6c8f89181019e0b7c07a84db010706a4563402980060c6c377937900a623cc20c844d00522a4435a848b094e47c403fc753061100f65f18015007a01fc03ac0030b163bcc7818075068a0dbc0fd87eb1a360ad48d58281044e4b3c0ee82a307b22f4c2ac8a090cd61d5203fc015132e33744c68b9519a200ec3e892b900b601be0328af3239a2f82032c1090255016e001831b1df60d1468d8075084e4dd447985a104c2128c43b86d1248246a201ecbe3131a310c01d87d1002a00f4037806516ce3afc5ca805b261e2bdc03ec61f0582068c5c8406f8b16141c0b884ed20de157c2c083a508c1019600a803b17c6265c66e87d1007a4ae429f898d172a310c4c785670d36016c03f806f00ca028c579406582122f8c4c68c430fa241244cb8cdd132a23ac638898f192e42c475f8e2112ca208c460883110c622044698889002e012c85580e5041201f40328353082619546ac407d821207cc8654017931a2e544c788af192e4db4559909f05820e3c5f0834120ca005a037cab903122baa02dc00306363bec68d837a807704243e8801517c6020c4c78b051896325c02d8b03087a01bc2c7803b228d01be5828be30fa2016c581843d00061f44581898f192e2c14625926301a22c244c6882d13b62c3403e8ab504aa1794587811d16024b8c2b8861515ce04b4193405b960a2c344c68c4300de26544b188eb18e2016c055819703d902ae3258b05161a08fc580843f017a2a6458680391569020e4ed87d117c6263c6258c9701062c0c4da85cf228e41fc2968269032613147064083800600540418b090b163bcc781800300ea0dbc0fd8d1b056a2c3c8d58245014b024c967408382122f8c66889db0fa204ac4da407d8212263c64b87d113b629ac3d4869b175d00f60018425202e16340a182a30b86020a00ac015127a005458f8015164200540c38be3131a310c347899512c640a4270898f12a6325c073805d132e3374457803d00fa2c64052896505a222041aa8d5902c2055c0ae8a9b024a03e4055876b0ad60a3c19f81cb182d02ae41688af0d1e242c73381d1144e0cf436387c10add01f600a8afe80db059c033d2bd0219005600a8f6902021a3c01e8f65005604343bb8995131a258c4168d9b02b614cc75c916b1cce11040008ed51e9500563e88067002a2dbc5858af505820e3c5cc8ac2802b019c01e806d01ae01b400a8067007a1a3c3b9898f132a26344a98c4b192e258c621805d01ce138405a807c80db0054033803d00da2c3457b8b511686040c160838f060a1dd2036c01500ce00f43478773131e26544c689531896325c45789631886017407384e1205201b4325807d0176029454583551d3a1eac0878aec80fb2c1457392871606040c0ac406d8ee62634621899512c613844c789530d1e325c073805d189600f4055806d00f90056033803d002a02c406bcb0d15ee19445a840b1807a019c00a8773131e26344a9882d00ba02d41d3401580ce00f400a8b0d15ee2d445cb8aa8802b02c4276864b00ce1a3c3b9898f132a26344cb8953118e258c6218cdd00ba40a40b480148177) (ReplayFast.packedGroup 6 0x1dcc00586bf022a014204bc0090016136c2e185c90112062c028c773131a310c5ca80508113000c395858b117e1c442ad907d0df20a8461c86df244643bc04984d31f1e0922028c00b0d7e2bcc0138b088067000c004853f00161afc17b831b004a062c3b9899719a2023c66e92b9027a00cc3d587a706960d5400782ef10aa033c4cb8cdd131a310c08a8ed315822a946838b2e806704244cb8cdd2572062c2e485d50ba62b045528b2f216a0142013c2c1014100260138b23004e061c00486fb00661dd44c78c970f4e08a426d4009804e002c00480891645024654280028113149c374872b053238c4044921f19e902360c3811a8067002c00480270066024413080030a4e1ba42cb84ed1de602e42ad842903ea0b8c04684210646459428e82772535024600185270dd2024414c847104ee09d419140918006165c7798e6480df179428e813e8067009c0c3800b00121dd44c78c97164600cc0c385270dd21cac7188e3309b608a43d386fb0532022467a40338b2e00cc02983d104c2165c29386e909da023405c851d24ad00ce00185270dd2165c2438c39053e087405c8093206246e473293530531009e3e880030016002401385770fd6010429386e90eea263c4c68c97188600cc5428a9100a601dc1dc806f0df61e9c2e1900d0c2a02442e783e50f8d024600186e9150a2a4403b81b70aee1fac02080350b7e097400c82b3055501be00186e9150a2a4403b91f101d206dc3f5818d22e63f7439181f905ce04ec0bc81450bc900ce0058009004e1fac0208775131e325c4c68c43006615dc0a685c300a600f401a85cf168900f6374825d22e63a440c182b3056a01dc00c84d90a2d00d63f581b50a3a0db2019c5770fd6010439584db009a1bec73287a7036e170c2e7836d1606252c57640278012002c01987d1004d00ce00187eb00820c6c0dc80c1152204e2013c7eb008201cc0c789a10696000c374831b0af2031c17683c31d420efa00bc77519320322004c009002e009c0c58636802f00240be818b0016005c3ba898f192e10ac37d8b230dd21cac7188e330eba1d6c15b852304da3fca013c0090016408c5914017801205f40058b2300061ba43958c391c6238cc10e844f242a024c23f84790ac100260c5800b0dd2005c01e8775131a265c6218b95105a337495c806f004e00cc01a809100122d4a048c6e90e5613347f2870710d20a844fa8e6908f208f201ac18b0eea00d4004cb9700122bca037c003002e002c01e86e908aa408c0378f91198e2a4436e84651fce47c4397873b0e7e025a037c18b0eea263c64b800b029a06f40168e18807b01bc01e800300de097c374831b0af2014c1e880f080e7000c374831b0af238c405f829f089e01c602283c280df000c374831b0af2115401c403b954a471454f40398006331c2d340178316002c3748069002e2fac3ba898d132e310c5ca882d19ba4ae40138033006a2e5c00580690316005c5f58775132e337495c86e9131a310c5ca882d004e00d40198947132a31c44c78c9708ce1afc5798af514b242d4100898121622324288894919da13bc435888b0aea0ac408f8f63156500d60c58775131a2e54621898f192e2d345a78aef189e42d475f898121620e3c823894919922592019c18b154a2a5c64e8aa0804f062c54c932915ce2c143e18daf1df21c8c2199397141d005e00180690dd200541a591f11342148c37d818f0e560f2a00ac0030dd20c6c2bc8069251202fc0ff82750611002e00a800b127900560058b21002e009c0058187002a1a6c01a8aff13be2c5c114852d1ab226445f1835306aa263c4c68cd1175e310c0df890701f6412409983310066209a01ac0150e0e37dc013800b030e2f8c4c68c43120e26544b188eb18e2334457f89df01222adc58a80fb2092022c54d88910096019401c90ab163a10cc362858b200237fa013c4db002f2c8c005c00b005604047a5817f0016005c00a8027006a011c052824a806b3cc43618f22804f002c00a8f4b002e04040138075032e018c7b2806b021a059c2998922804f002c7a58017005604040c58f230c32009c7c58166804f002c00b8f230c32062c00a805b1eca009c29987791b62073200bc15b0017002c01d87d1002a1a6c00b8035014617140388775131e26346258c97172a02ac03785cf1d3a41fc8a3854906a60a0a038c003006a1fac18d812d014a0264001807300e206dc1b8847a8133000c5f1898d188600d4052812d06361fac3e88d1b068a026426b83270c2a1f0c391875b0d620314176409980060d1468d8be3131e312c05587d1131a20b401a80a50d364dd432c84b30132170c0e440ab979e279a04cc003025a0c6c19384dd094613fc920855d0132011418b40a5800604b418d86ef00a60294039837101d248cc20c92410896122a052c00300a61bbc09687eb1a360d140c685bb08460acc245886908d5028e00180150eea26346218063028a1c8c05181b706e203bc2ff91970ac6107c052881701d5028e00187eb1a36028c21391f102be01dc05282b5048a0982051c0031a364dd435d81fb237201dc2b1852501261374251826080c7000c3f5831b025a3bec68d8345084e17ec9ba856309ba024c24d86bb24820ba41ea83d3036a018a01ac7d10eea263c4c68cd11896310c41684730c660e3c3e080a3006a)) (q (ReplayFast.packedGroup 6 0x26344168c43132a31c418d8f4b002619dc2998625087645ac7339013021a012c81f80008027000c7a5831b00d61ddc4cb8cdd131e312c00984ed021a13c402589bd019e341c01d812680273d94798808d0446004a016c007003600440c3800b005601040b382c100f6056a00dc011000e1f540c581870f9e00ac005801b02ce06c401686e1011e34bc13080030aee01ac7a586e1012201fc28385e5194a2f4408687770072077c0258995086631c44758475046a142c15781b30ec900b62bb806b058206047b48777131e26544c68c4b11d6310c5ca8be11f0e03d40168f4b0416043488580f7009600d479882230a5a18fc4858fd9142e240201ac58b0b06161430a84330f9a11d42738a62805b15dc03585670a0e027c2c4823308663cc4086822313363d2a00dc00306361ddc4c7899512a6312c475801b0dc2026200dc5771e9600940868f3100d63da4111899b0866006c112863f01b600b200dc003007e193c27a85e50cf647c415a8d848023001c0058011011e029a00ac6e1012201fc79880a11eca186c79185e500910046003893d000e00ac005801b1e62004400a8f6900d6088c2968ef10eee263c62582251f723e344ca88eb12a600b6111806b1ed2060408680d31e963f6447f890114ae19e44a4826717b900563bb898d172a310c4c786bf005a005400187eb0636012430785c3012900b6798806b0eee26344ca88eb0446010c01a802d02cd010e7918c431ed206047b281e519de02cc4828a12806b01ac01a8111021a06647a5899b086617dc27285808023001c00d8f310016056c0218041036215dc008404380863c8a020c073014d006e003802b0016006c3b9898d0082056c6218c7722d23c8c7b28233004a01840b3404180060e240d8831b235231cc10e80f5137a033c117403b81ea069c2df83c2806b044c25880168037002c00d80278fd6010200dc0070ee626345ca8c430056002c35f8009002b009c0b3400980061ba418d8beb002a13c402991f1053e02fc2658070800f002c003808f16461f440058007011e09840018773131a310c4c78c97000e002400586e1012e329404780a313221ea42e1834b00761fac024801b037600d42e38d1b036e1a1c34686150ea642dc1eb401b8dc2141c697804f00de0e3400d8d1a809300fc046403b800e0024005898d172a310c4c78c97037a00ec10f8be1172208143918dda8077000c4fc87a906961b8418d80a1230201e48b7854500764c5c06781df00921c741c48cef1581028e3b9898f1896025c0058009000e023c37086fb0d6a0fec96c806f032a000c03c86e10d6a4b646528cc70b4e34bc0b78f9f04f2098c290838c80f3000c3708091063601e400186e10d6a4b6465280a1014646049b7838d247e191c0d083c28147000c37086b523e234e420e83cb0e6201c412e40a180060c6c04cccc7180e1702037c6e10d6a02443f585c70a3a06d40378def00ed025e0058009000e01fc047826080ff000c41791f10dc2024403b80ef232e01fc29d85630abe107c00d821b019a331c2be85a6811f1b8404884cd14aa19ba00bc00306360c54639858907463bb2003c017000e2c8a046c003063604b4193851d0a3226ba027c7eb1a5e4eb429284d10d1206d48b9403f8006141c3f5831b025a1a240da825d007e1704919849d21a500fe90e8150802f1f440048007031e1ddc4c68b9518862684587834b001a001c00b401d8a0e13b42c5871104e6027a00bc00b0d7e009c57c400d80060c6c944918103be033c59a8aab0e3a2b1a003c017030e136c0038773131a002c35f808c800f136c00b818700121dcc4c78c97000e00744c68c4b163e42d44ef800d162d00765808b030fb22c2a003c017028e0024005801d00061cac2c588bf1de612b473285f708b602a412484cf000d007600b81870ee6136c00586bf022a2c7200bc4db0012002c35f8017003a1bec01f8777131e263464b87d120fe013a01fc003003a1c2c8f88e6501de460401f401d802e002c26d80090d7e00742e28777131a1f4405b804f165618b45a7404f9652013c59d401d803a00fe3e8801709b61dcc4c6882d172a310c00586bf016e0e9c0138aee803b002c00b80330316005c004800b09b61afc3b9898d022a0072019c00306363bec39587eb025a13c49608699242e093403b809309461be200ecb4d009e2cba00bc4db0066007437d80170fa21dcc4c8898d0b9e310c5ca803e802f000c00e870b23e23994019800b09b60bdc18d80170fd606dc9198d8507461d3413e401d8fa2136c0058033001200743b9898f131a312c6218b95007e14b42e7808f0b9e14b43b9898d172a310c4c78c4b0d7e009c5758bad15e9023e5808bad161500fe00586bf1606009c576401d8006002c019872b09b60bdc18d80170fd604b434c8761258200741769183076a31ca00ec82b03fe1be4071928f0031005e00586bf03161dcc00b898f131a33440478c4b192e00fc3d5826900a214b418780e1003a04f2028c18b022a2cfa01fc5cf007d00ce00184db00661c2c732870d23e203bc8c083bd03160142019c00b001200cc4d28cd10ee6062c01280888067002c00484db0066025c0c580898006022404c85fb23e1025e26d800b001200cc04b87ab0696014404cc0030e561fac2c5808923720ad434c82450cca02a422d858080a3) (ReplayFast.packedGroup 6 0x54c1c54021800e062c1998043012e23cc03584a310ee1b4409a401f800e00a401682a70322173c377886907f600f48224011800e093c02f800700021c1c6fb802f029200440eb8533003e062c00a401f800e1c1c6fb8221058a018c0b68923047100560038029005a075c312853304420a9c0278d4e8023001c199802f0002016c03a823901aa0a9c0c5816d000e00041628149041e0e3c7808dd9114e229412787250e4e31c44d987071d7e37dc04582211122032a000c00700be001c0838007005e0ccc00a82c5002200a400381d70c4a052409b81910a5a173c347816d0b32008470e8443004a007c42e83cf12c6422c000402587224bec76a4021800e00a4016814903ae189409b85cf0b3214b434787250e4e007c1a1885f079e4d74494895101fa102c380905f0b35007e01480070c4a173c16482c7000200848b58131123623f43804011800e0b140178015032214b41998033029204dc347801104720e3c10790e48023001c014802d029204dc16281910a5a173c325868f00860044110836702da007c72d90451a8e0b2448986fd11d6048200fc00703224da41104015800e0ccc019802f029204dc347816d004a075c2998625002a08e406a8cd4802b001c0a4813700a6075c3f5868f0086028402480150442048c70f8723003e093a012c007006605b419987eb029204dc34780250b1608e406a8081071e0b141078bab114e31c44b18957049e1c8c73280d90442048c7f582af0eb900ce01d87970065013e45c80648083001c014802d026e3ee401ec91100c900ce0038333005e0a9c0c58149058a00f411c80d5006500f600382c5054e062c0a4816d000e00a40168137066618642e4868f008233f43e18df90dfe1bf44d989b1136e0d2c1aa89551b9e23f44a3809310363b5484586c703be28ec2748c351f4200f2020c007005a00a419986190b9204dc392872700821bfc37e803d009e1f1c4d889b7192e251c0ce8c3a809f00b40148a0d090a06ac6f84041800e00a401687270e4a04dc30c85c90d1e3a9490289a5133e26c44aa88cb1d7e1f1c5ed861700b2209a01ec007005200b409b86ff0dfa00f44d889b7192e251c8588087015500f6014802d0dfa1bfc75f87c70b72127c50689a9035641ea01dc007049d00d60038029005a04dc74e90b5125500ce0038029005a04dc109820f071e2eac6ec88a3114a1c944a98c971366417c4c090b11d7e2f62017c007072900b6003826e8053001c0a7400d808200a2003c05d0fa200d4017802d0ee6265c66e800d00e24ae466886e1012220bc034800700c201dc020803d03be2a6c55b8b1500ca21e458e82052372020436e900f07e6158a017c04f00e2001c006803b005a00cc35f8773131a20b4370802f0122014403380831a5e331c02a812900f6045c13181411a36171a033c6e10122001c01d80430736025c033936f022d013e0068071005a00cc3b9899719ba4ae44c6882d19a20194003803b0dc220bc0488077009e010401e8057013a02a435986d280af00ec3708091105e01dc0208095009e00e4697912700ae050403c408396762a7c1bb8aec80e300cc038402b8b16020401540719646001c038802f090101c600680070ee6265c66e898d105a4ae40198b45014e120404180710152065c4c6882d015a1a043128b508107001c0068033168a12040318082814f00340198b4500ea00b4041cb690ee6265c66e92b900e33344032400d801a017601980a680b3078c51d885e801b1f440198b23001a00d6019802d005e2d1200cc043002d0036003803b006a0cac019818f00ba009c00c87711342263c4c68953192e20b4739800d029a170c0b1802d0ba601c41328083019e158c1fd8af90c6a2a9c1bb8b4e803300d401387eb031e001c01d8059117e00643b989910906265c2e181a719ba1c440678aab158e341c59a408395562d4c57c80ff01050176019818f000e1dc44c78c9709023a945b44035805a1f440198dc3031e001c19587711342263c4a98c9700ba05342e985d5006902ae007896481533c1420b402f8ee2263c64b85cf005e1e9a01ac07101ce2dc2017c52d0b9e001c19587711ab238344c78269005e131401a4003a6ea000a051d1a9000502860968002813f042453d40999fc2000a02bc0570005025e8c08002812b465c0014093a512000a047d23300050236049800281033bcc001407b994a000a03cc369000501c60848a6a80df485c001406da516000a035d1f10005019e057800280c345d4001404f9936000a024cefb00050116639800280870c6c001404181de000a01fc10906b500f6179800280770d7c00140359896325c0c940338f2e001a016c481000d00ae2c58f028047000c039803d01360e8c1e19233008a105422787088037399401940178006009435b809b0e62117431c85ef1b2e031c00b4015800604b42cb8015237217ec1b792332516460492081f50ab24e94049401580061fac88180b900463ba41d791f125324602009c5190c8100460018053004a16440768edd05d6004413884d723e2094404091d28023000c2c880ed1dba014c17587eb247a28241ec9241183648cc20a88f28017139474d4007800e00ac00d800b02ce019c7b2400b801600b4008800700561f3c0c3818b0036004c04782610029004e7b2806d00063d940358f690eee))) (q (q (ReplayFast.packedGroup 5 0xbc2e7852d0d7e006435b8797054e137c1998fb90c3224344898c4b122204bc5178c43119623ac4a1800f141a23c44b987cb0b62196c42a8085092a06b41f3899a800b001c014852b0bb208e419980d5193a40744d84003800e017c0038001000620bc370809100ee0034034807f00d6025404b8239000a00ac8dc81b702da075c2b1817904b6107c0a08332800b001c000800300d21b84006882f00d6025404b8239012201dc03f818b02da00140eb821b01fe096c2af894d066605ac1c48797022d0016000800300d21b84006882f00d6025404b807f012201dc6638d2f00723e7c1f782790e0e015c1304003800e041c003805f000e0ccc0b680050472000c0eb825b0729000e00280030fd60074130858b010200040138e650111001600180010086005c02484f100de0234002801b04c10016050800109da00141d0924100261cc422c84a70a1100160008043002e011404787c9225e068403e4003800e017c00382c503160a9c199816d026e000c11c80d5005e00a4016838f0c3229144d989b1114a325c17f8d8d130242d4858820701ee24ac40d8a3b14ae0eea001c007005200b4162818b054e0ccc0b6813700021afc021800303ae13c4002806f0012023411083dd009600ec26d8533016e01940618979133e21cc45c90b51e1a252407c888b0062432a001c0010086012435b809b0e6211746cb806f252e023400182611cca21dc254841b0df220ac036400389ca002c253855507190006003824f0f2e001c02f8007049e001c017800303ae189400082c500220644296833302921c1c00a87eb003e008411085f5087e22e44e089b3040a083c3e682390712028a010c007029200040178011000600540eb8625032214b419980a5047203541c78db302d9007e01480070c4a173c29687230e4a1c9c0c682210bea10fc48d891f0e8a23f44b183fd0e02454436740158316007c00a4003800e093c014800700020b1401780110322173c296833302921c1c0018021008e00dc11c80d504420e3c107816d00962eac3bd88a310e6464471d4021800e00a401681910b9e1a6c153818b0c3233f400f87c3045a09a411089b706aa2ebc4a38f9a8007001c016802900020b1401780110322173c29683330292000c023803704720354110838f041e00843dd816d1756439445188a50d2e074c62583530b5d0086003802d0052083c1c7852d02da2eac87288a30d2e312c64b88af20ca16ba001c02d0052001c0a487270e4a000438382c5005e00440c885cf0a5a0ccc153818b0c32019448888a52286152406783fb013221a435d800303be008411c80d5041e291418385291d3e) (ReplayFast.packedGroup 4 0x4127872b0df600143f5804d06ce002409b86fd0dfe08e40c8802f0b9e14b43cb833301aa41149ae890d0d221a4c16b8a5b1d15002e003802d005204dc000824f0e561bec00287eb009a0884162800306ce002437e8239032200bc2e7852d0f2e0ccc06a816d009641149ae901d12221a7c43a88a31362269404f823522162e445478034800b001c014802d0012093c09b86fd0dfe08e40018191005e173c29680010d7e0a9c0c586190082027c11089112046075c00280b70656267c0c94009800e017c0148007005a000c0048191005e173c0078221001626943d6892906ce003402182f70a5a04dc000818b002e075c31282c50e8a16cc2d89045086e05544868913105a2ecc475916b20e21aac0c28679006220e425a8fdf0209003e006804300021ba42bc818b00a6008a006c029000e00240018191005e173c3d389a50017001c488824f0052001c0018191005e173c000807306ce4112004c029000e010c0008003032200bc2e7852d0df6093c395807306ce00243e7818b002e02840eb875b0d3218946d28745121a10cc41688cb1b2e1b7c8b585b101ea124c68286d0801300a400380030002093c0398367032200bc2e786bf0012075c6d280b7121900260038029005a000c000824f00e60d9c11082c5026e1bf437f80430322)) (q (ReplayFast.packedGroup 2 0x2ecc0028221122226943d682c50d4a1a4418086ab03d2245c42488eb121a232c5ca8567001208e429686bf02da012c4cd8e2f086613a436f8449040a23745f0888f007d002e0148007000a00bc09b800303220a9c00582211f7224444d2818b0191002e00380012046093a002c029000e00b400587a10006) (q (ReplayFast.packedGroup 1 0x93c266891d0cdd000e003805f000e093c003802f0006075c004823902da096c30540038052001c09b8003032200bc2e78001001615dc1b390451226) (ReplayFast.packedGroup 0 0xe000400186e10122))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457713 : (runProg 6 (evenMask 217) (s2457713,get4 s2457713 0) p2457713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h52 h53 h58 h59 h63 h76 h84 h120 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457713 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z895 u84 84),(R Z3930 u53 53),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1698,Z2369⟩,⟨⟨(R u7 Z293 7),Z3519,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1105,Z4002,Z1105,Z1105⟩,Z1836,Z2479⟩,⟨⟨Z490,Z3690,Z490,Z490⟩,⟨(R (R Z1345 u28 28) u59 59),Z4078,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R u71 Z2000 71),(R (R Z2775 u53 53) u56 56)⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1530,Z4165,Z1530,Z1530⟩,(R (R Z2217 u105 105) u123 123),Z3098⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u84 84),Z3950,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1730,(R u63 Z2392 63)⟩,⟨⟨Z315,Z3572,Z315,Z315⟩,⟨(R u71 Z1148 71),(R Z4022 u76 76),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,Z2551⟩,⟨⟨Z538,Z3722,Z538,Z538⟩,⟨Z1414,(R Z4096 u32 32),Z1414,Z1414⟩,Z2048,Z2804⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1565,(R Z2272 u76 76),Z3173⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3433,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z3966,Z1034,Z1034⟩,Z1760,(R Z2429 u127 127)⟩,⟨⟨(R u1 Z385 1),Z3608,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u57 Z1229 57),(R Z4040 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1921 6),Z2606⟩,⟨⟨Z612,Z3758,Z612,Z612⟩,⟨(R Z1454 u61 61),Z4116,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2122,(R u120 Z2890 120)⟩,⟨⟨Z792,Z3898,Z792,Z792⟩,Z1621,(R Z2324 u105 105),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3488,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),Z3986,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,(R Z2461 u44 44)⟩,⟨⟨Z442,Z3647,Z442,Z442⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4058 u53 53),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u7 Z1962 7),(R u120 Z2674 120)⟩,⟨⟨(R u6 Z651 6),Z3787,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1509,Z4137,Z1509,Z1509⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2909 120)⟩,⟨⟨Z847,(R Z3914 u32 32),Z847,Z847⟩,(R u1 Z1647 1),Z2346,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3335,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z3936,Z902,Z902⟩,Z1707,Z2376⟩,⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1118 7),(R Z4006 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,Z2485⟩,⟨⟨Z500,Z3696,Z500,Z500⟩,⟨Z1353,Z4082,Z1353,Z1353⟩,Z2005,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,(R (R Z2222 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,(R Z3954 u32 32),Z954,Z954⟩,Z1741,(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3578,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1155 71),(R Z4026 u76 76),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3737,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z1427 u76 76) u84 84),Z4102,(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,Z2059,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z746,Z3878,Z746,Z746⟩,(R Z1582 u127 127),Z2276,(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3439,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,(R Z3970 u53 53),Z1043,Z1043⟩,Z1772,(R Z2434 u127 127)⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1235 57),(R Z4045 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1926,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3763,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1475 u89 89),Z4121,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2138 u44 44) u58 58),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z802 1),Z3902,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1627,Z2332,(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3498,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),(R Z3990 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2465⟩,⟨⟨Z453,Z3654,Z453,Z453⟩,⟨Z1312,(R Z4064 u32 32),Z1312,Z1312⟩,(R u7 Z1971 7),(R u120 Z2679 120)⟩,⟨⟨(R u70 Z667 70),Z3810,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1513,(R Z4142 u53 53),Z1513,Z1513⟩,Z2183,(R u57 Z2927 57)⟩,⟨⟨Z858,Z3918,Z858,Z858⟩,(R u1 Z1655 1),Z2353,Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3942,Z913,Z913⟩,Z1717,Z2380⟩,⟨⟨(R u71 Z303 71),Z3550,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1126 7),Z4012,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1851,(R u57 Z2496 57)⟩,⟨⟨Z519,Z3710,Z519,Z519⟩,⟨(R (R Z1370 u89 89) u123 123),Z4087,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z2034 u56 56),Z2786⟩,⟨⟨(R u71 Z714 71),Z3860,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u63 Z1549 63),Z2254,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3958,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1745,Z2404⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3593,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4032 u84 84),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1904 u69 69),Z2583⟩,⟨⟨Z596,Z3745,Z596,Z596⟩,⟨Z1434,Z4106,Z1434,Z1434⟩,(R u57 Z2074 57),(R u120 Z2838 120)⟩,⟨⟨Z768,Z3882,Z768,Z768⟩,(R Z1586 u127 127),(R Z2297 u61 61),(R u125 Z3192 125)⟩⟩,⟨⟨⟨Z164,Z3446,Z164,Z164⟩,⟨(R Z1054 u69 69),Z3976,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1777,Z2444⟩,⟨⟨Z424,Z3632,Z424,Z424⟩,⟨Z1275,(R Z4050 u32 32),Z1275,Z1275⟩,(R u70 Z1941 70),Z2627⟩,⟨⟨(R u6 Z635 6),Z3775,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1488,Z4126,Z1488,Z1488⟩,(R (R Z2143 u44 44) u58 58),(R u120 Z2900 120)⟩,⟨⟨(R u1 Z809 1),(R Z3906 u84 84),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1634,Z2336,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z3994,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1822 u52 52),Z2469⟩,⟨⟨(R Z468 u76 76),Z3661,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4068,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2687⟩,⟨⟨(R u70 Z674 70),Z3817,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1519,(R Z4148 u53 53),Z1519,Z1519⟩,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z868,Z3922,Z868,Z868⟩,Z1661,Z2358,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z3946 u84 84),Z935,Z935⟩,Z1722,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1139 71),(R Z4018 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1878 u5 5) u53 53),(R Z2511 u53 53)⟩,⟨⟨(R Z525 u76 76),Z3716,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4092 u32 32),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u120 Z2040 120),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z723 71),Z3864,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1555 u32 32),Z2261,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨Z88,Z3424,Z88,Z88⟩,⟨(R Z1025 u5 5),Z3962,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,Z2413⟩,⟨⟨(R u1 Z377 1),Z3599,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1220 57),(R Z4036 u84 84),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1914 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z604 u5 5),Z3750,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1450 u61 61),Z4111,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2081 57),(R Z2858 u127 127)⟩,⟨⟨(R Z786 u76 76),Z3886,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1617,(R Z2302 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3472,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),(R Z3982 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R Z2456 u44 44)⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,⟨(R (R Z1291 u28 28) u58 58),Z4054,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u70 Z1950 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3782,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1500,Z4132,Z1500,Z1500⟩,Z2161,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z824 65),Z3910,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1638,Z2341,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3512,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z3998,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1826,Z2473⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨Z1334,(R Z4072 u53 53),Z1334,Z1334⟩,(R u71 Z1993 71),(R Z2749 u113 113)⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,⟨Z1525,Z4155,Z1525,Z1525⟩,Z2201,(R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z880,Z3926,Z880,Z880⟩,(R (R Z1687 u105 105) u113 113),Z2362,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z897 u84 84),Z3933,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1701,Z2371⟩,⟨⟨(R u7 Z294 7),Z3521,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1110,Z4003,Z1110,Z1110⟩,Z1837,Z2482⟩,⟨⟨Z493,Z3691,Z493,Z493⟩,⟨(R (R Z1346 u28 28) u59 59),Z4079,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u71 Z2002 71),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1531,(R (R Z2219 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u84 84),Z3951,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1731,Z2393⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3574,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4023 u76 76),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2560⟩,⟨⟨(R Z549 u44 44),Z3724,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R Z1422 u76 76) u84 84),(R (R Z4097 u32 32) u53 53),(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,(R u120 Z2049 120),Z2806⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1566,(R Z2273 u76 76),Z3174⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3434,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z3967,Z1035,Z1035⟩,Z1763,(R Z2431 u127 127)⟩,⟨⟨(R u1 Z386 1),Z3609,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1231 57),(R Z4041 u84 84),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1923 6),Z2607⟩,⟨⟨Z613,Z3759,Z613,Z613⟩,⟨(R u125 Z1458 125),Z4117,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2124,(R u120 Z2891 120)⟩,⟨⟨(R u1 Z795 1),Z3899,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1622,Z2329,(R u63 (R (R Z3232 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3489,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),Z3987,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1796,Z2462⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,⟨Z1306,Z4060,Z1306,Z1306⟩,(R u7 Z1965 7),Z2675⟩,⟨⟨(R u6 Z653 6),Z3789,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1510,Z4138,Z1510,Z1510⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2910 120)⟩,⟨⟨Z849,Z3915,Z849,Z849⟩,(R u1 Z1649 1),Z2348,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3939,Z903,Z903⟩,Z1710,Z2377⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3546,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1120 7),Z4009,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,Z2486⟩,⟨⟨Z512,Z3703,Z512,Z512⟩,⟨Z1354,Z4083,Z1354,Z1354⟩,Z2011,(R u120 Z2782 120)⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1545,Z2250,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z972 u28 28),Z3955,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1742,(R u63 Z2398 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3579,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1156 71),(R (R Z4027 u53 53) u76 76),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3739,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1428,Z4103,Z1428,Z1428⟩,(R u57 Z2067 57),(R u120 Z2833 120)⟩,⟨⟨Z752,Z3879,Z752,Z752⟩,(R Z1583 u127 127),Z2280,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨Z161,Z3441,Z161,Z161⟩,⟨Z1045,Z3973,Z1045,Z1045⟩,Z1773,Z2435⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1237,(R Z4046 u84 84),Z1237,Z1237⟩,(R u70 Z1935 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3767,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1481,Z4123,Z1481,Z1481⟩,(R (R Z2140 u44 44) u58 58),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z804 1),(R Z3903 u76 76),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1628,Z2333,(R u63 (R Z3236 u59 59) 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1084,Z3991,Z1084,Z1084⟩,Z1803,Z2466⟩,⟨⟨Z454,Z3656,Z454,Z454⟩,⟨(R Z1316 u89 89),Z4065,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1974 7),Z2681⟩,⟨⟨(R u70 Z668 70),Z3811,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1516,Z4144,Z1516,Z1516⟩,Z2185,(R u57 Z2928 57)⟩,⟨⟨Z860,Z3919,Z860,Z860⟩,(R u1 Z1656 1),Z2355,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,(R Z3943 u76 76),Z916,Z916⟩,Z1718,Z2381⟩,⟨⟨(R u71 Z308 71),Z3560,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1127 7),(R (R Z4015 u76 76) u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R Z521 u76 76),Z3712,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4088,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z2035 u56 56),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z717 71),Z3861,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u63 Z1550 63),Z2255,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3959,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1746,Z2409⟩,⟨⟨(R u1 Z370 1),Z3595,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u120 Z1198 120),(R Z4033 u84 84),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1905,Z2586⟩,⟨⟨Z599,Z3746,Z599,Z599⟩,⟨Z1436,Z4107,Z1436,Z1436⟩,(R u57 Z2076 57),(R u120 Z2839 120)⟩,⟨⟨Z769,Z3883,Z769,Z769⟩,Z1614,(R Z2299 u61 61),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3469,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1056 u69 69),(R Z3979 u76 76),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,Z2445⟩,⟨⟨Z425,Z3633,Z425,Z425⟩,⟨Z1277,Z4051,Z1277,Z1277⟩,(R u70 Z1944 70),Z2630⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1490,(R Z4127 u53 53),Z1490,Z1490⟩,Z2154,(R u120 Z2901 120)⟩,⟨⟨(R u1 Z811 1),Z3907,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1635,Z2337,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3508,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z3995,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1823 u44 44) u52 52),Z2470⟩,⟨⟨(R Z469 u76 76),Z3663,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4069,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1979,(R u120 Z2690 120)⟩,⟨⟨(R u70 Z676 70),Z3818,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1520,Z4150,Z1520,Z1520⟩,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨Z870,Z3923,Z870,Z870⟩,(R u65 Z1670 65),Z2359,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3947,Z937,Z937⟩,Z1724,(R u63 Z2388 63)⟩,⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1142 71),(R (R Z4019 u32 32) u76 76),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1879,Z2541⟩,⟨⟨Z528,Z3718,Z528,Z528⟩,⟨Z1402,(R Z4093 u32 32),Z1402,Z1402⟩,Z2042,(R u120 Z2794 120)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1561,Z2263,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3425,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3963,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1751,Z2415⟩,⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1223 57),(R Z4037 u84 84),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z607,Z3754,Z607,Z607⟩,⟨(R Z1451 u61 61),Z4113,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2083 57),(R u120 Z2887 120)⟩,⟨⟨(R Z787 u76 76),Z3895,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1618,(R u125 Z2305 125),(R u63 Z3219 63)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3475,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1065 6),Z3983,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1786,(R Z2458 u44 44)⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,⟨(R (R Z1292 u28 28) u58 58),Z4055,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u70 Z1951 70),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3783,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1502 u32 32),Z4133,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z830 65),Z3911,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1639,Z2342,Z3302⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3514,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z3999,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1827,Z2474⟩,⟨⟨Z480,Z3675,Z480,Z480⟩,⟨Z1336,Z4074,Z1336,Z1336⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨Z686,Z3825,Z686,Z686⟩,⟨Z1526,Z4156,Z1526,Z1526⟩,Z2203,Z3095⟩,⟨⟨Z889,Z3927,Z889,Z889⟩,Z1693,Z2366,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z3934,Z898,Z898⟩,Z1704,Z2372⟩,⟨⟨(R u7 Z295 7),Z3522,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1113 7),Z4004,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1839,Z2483⟩,⟨⟨Z495,Z3692,Z495,Z495⟩,⟨(R (R Z1347 u28 28) u59 59),Z4080,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u71 Z2003 71),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1532,(R (R Z2220 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z949 u84 84),Z3952,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1733,(R u63 Z2394 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3575,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4024 u76 76),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3733,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R (R Z1425 u76 76) u84 84),(R Z4099 u32 32),(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,(R u120 Z2051 120),(R u63 Z2823 63)⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,Z1571,(R Z2274 u76 76),Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3436,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z3968,Z1037,Z1037⟩,Z1768,(R Z2432 u127 127)⟩,⟨⟨Z391,Z3610,Z391,Z391⟩,⟨(R u57 Z1232 57),(R Z4042 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1924 6),Z2613⟩,⟨⟨Z618,Z3760,Z618,Z618⟩,⟨(R u125 Z1469 125),(R Z4118 u53 53),(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2126,(R u120 Z2893 120)⟩,⟨⟨(R u1 Z798 1),Z3900,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1624,Z2330,(R u63 (R (R Z3233 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3491,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z3988,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,Z2463⟩,⟨⟨Z446,Z3652,Z446,Z446⟩,⟨Z1307,Z4061,Z1307,Z1307⟩,(R u7 Z1967 7),Z2676⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1511,Z4140,Z1511,Z1511⟩,(R Z2169 u122 122),(R u120 Z2911 120)⟩,⟨⟨Z854,Z3916,Z854,Z854⟩,(R u1 Z1650 1),Z2351,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3940,Z905,Z905⟩,Z1715,Z2378⟩,⟨⟨(R u71 Z301 71),Z3547,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1122 7),Z4010,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1849,Z2487⟩,⟨⟨Z513,Z3707,Z513,Z513⟩,⟨Z1356,Z4084,Z1356,Z1356⟩,Z2016,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z704 7),Z3858,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1546,Z2251,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z3956,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1743,(R u63 Z2399 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3589,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1158,(R Z4029 u76 76),Z1158,Z1158⟩,(R Z1901 u69 69),Z2579⟩,⟨⟨Z580,Z3742,Z580,Z580⟩,⟨Z1430,Z4104,Z1430,Z1430⟩,(R u57 Z2070 57),(R u120 Z2835 120)⟩,⟨⟨(R Z760 u32 32),Z3880,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1584 u127 127),Z2283,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z162,Z3443,Z162,Z162⟩,⟨(R Z1051 u69 69),Z3974,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,Z2437⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3621,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1269,Z4048,Z1269,Z1269⟩,(R u70 Z1938 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3769,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1486,Z4124,Z1486,Z1486⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2898 120)⟩,⟨⟨(R u1 Z806 1),(R Z3904 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1630,Z2334,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z3992,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1820 u44 44) u52 52),Z2467⟩,⟨⟨Z457,Z3658,Z457,Z457⟩,⟨(R (R Z1317 u89 89) u122 122),Z4066,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1976 7),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z3813,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1517,Z4145,Z1517,Z1517⟩,Z2188,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z863,Z3920,Z863,Z863⟩,(R u1 Z1658 1),Z2356,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z3944 u76 76),Z919,Z919⟩,Z1720,Z2382⟩,⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1129 7),(R Z4016 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1875 u5 5) u53 53),(R u57 Z2502 57)⟩,⟨⟨(R Z522 u76 76),Z3713,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4090 u32 32),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z2036 u56 56),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z720 71),Z3862,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 Z1552 63),Z2257,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3960,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1747,Z2410⟩,⟨⟨(R u1 Z373 1),Z3596,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u120 Z1204 120),(R Z4034 u84 84),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u6 Z1909 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3747,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1440,(R Z4108 u53 53),Z1440,Z1440⟩,(R u57 Z2078 57),Z2844⟩,⟨⟨Z775,Z3884,Z775,Z775⟩,Z1615,(R Z2300 u61 61),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3470,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,(R Z3980 u76 76),Z1057,Z1057⟩,Z1780,Z2450⟩,⟨⟨Z428,Z3635,Z428,Z428⟩,⟨Z1286,Z4052,Z1286,Z1286⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨(R u6 Z641 6),Z3778,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1491,Z4129,Z1491,Z1491⟩,Z2156,(R u120 Z2902 120)⟩,⟨⟨Z814,Z3908,Z814,Z814⟩,Z1636,Z2339,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3509,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z3996,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1824 u44 44) u52 52),Z2471⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,⟨(R Z1321 u122 122),Z4070,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),(R Z2697 u84 84)⟩,⟨⟨(R u70 Z677 70),Z3820,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1522,Z4151,Z1522,Z1522⟩,(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z876,Z3924,Z876,Z876⟩,(R u65 Z1673 65),Z2360,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3948,Z939,Z939⟩,Z1725,Z2389⟩,⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1144 71),(R Z4020 u76 76),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,Z2547⟩,⟨⟨Z529,Z3719,Z529,Z529⟩,⟨Z1405,(R Z4094 u32 32),Z1405,Z1405⟩,(R u120 Z2043 120),Z2796⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1562,Z2266,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3427,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3964,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1752,Z2419⟩,⟨⟨(R u1 Z382 1),Z3603,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u57 Z1225 57),(R Z4038 u84 84),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),(R Z2593 u122 122)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,⟨(R Z1452 u61 61),Z4114,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2086,(R u120 Z2888 120)⟩,⟨⟨(R Z790 u76 76),Z3896,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1619,(R u125 Z2312 125),(R u63 Z3220 63)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3477,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1067 6),Z3984,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,Z2459⟩,⟨⟨Z437,Z3644,Z437,Z437⟩,⟨(R (R Z1293 u28 28) u58 58),Z4056,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z1952,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3784,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1505 u32 32),Z4134,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2165 u105 105),(R u120 Z2907 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3912,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1640,Z2343,Z3303⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4000,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,Z2475⟩,⟨⟨Z481,Z3680,Z481,Z481⟩,⟨Z1339,Z4075,Z1339,Z1339⟩,(R u71 Z1997 71),Z2770⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1528,(R Z4159 u53 53),Z1528,Z1528⟩,Z2205,Z3096⟩,⟨⟨(R Z892 u84 84),Z3928,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1695,Z2367,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,Z3935,Z900,Z900⟩,Z1705,Z2374⟩,⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1116 7),(R Z4005 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1846,Z2484⟩,⟨⟨Z496,Z3694,Z496,Z496⟩,⟨(R Z1348 u59 59),Z4081,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2004 71),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1533,(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z950,(R Z3953 u32 32),Z950,Z950⟩,Z1736,Z2395⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3577,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1153 71),(R Z4025 u76 76),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3735,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R (R Z1426 u76 76) u84 84),(R Z4100 u32 32),(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,(R u120 Z2054 120),(R u63 Z2824 63)⟩,⟨⟨Z739,Z3877,Z739,Z739⟩,Z1572,(R Z2275 u76 76),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3437,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z3969 u53 53),Z1041,Z1041⟩,Z1769,(R Z2433 u127 127)⟩,⟨⟨(R u65 Z396 65),Z3611,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1234 57),(R (R Z4043 u53 53) u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1925 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z619,Z3762,Z619,Z619⟩,⟨(R u125 Z1470 125),Z4120,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2135,(R u120 Z2895 120)⟩,⟨⟨(R u1 Z800 1),Z3901,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1625,Z2331,(R u63 (R (R Z3234 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),(R Z3989 u32 32),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2464⟩,⟨⟨Z447,Z3653,Z447,Z447⟩,⟨Z1309,Z4063,Z1309,Z1309⟩,(R u7 Z1968 7),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1512,Z4141,Z1512,Z1512⟩,Z2170,(R u57 Z2926 57)⟩,⟨⟨Z856,Z3917,Z856,Z856⟩,(R u1 Z1653 1),Z2352,(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z3941,Z907,Z907⟩,Z1716,Z2379⟩,⟨⟨(R u71 Z302 71),Z3548,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1124 7),Z4011,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1850,(R u57 Z2490 57)⟩,⟨⟨Z516,Z3708,Z516,Z516⟩,⟨Z1365,(R Z4085 u53 53),Z1365,Z1365⟩,Z2022,Z2785⟩,⟨⟨(R u7 Z706 7),Z3859,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u63 Z1547 63),Z2252,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3403,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u52 52),Z3957,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1744,(R u63 Z2401 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3591,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1163,(R Z4030 u76 76),Z1163,Z1163⟩,(R Z1903 u69 69),Z2580⟩,⟨⟨Z590,Z3743,Z590,Z590⟩,⟨Z1431,Z4105,Z1431,Z1431⟩,(R u57 Z2072 57),(R u120 Z2836 120)⟩,⟨⟨(R Z763 u32 32),Z3881,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1585 u127 127),Z2289,(R u125 Z3186 125)⟩⟩,⟨⟨⟨Z163,Z3445,Z163,Z163⟩,⟨(R Z1053 u69 69),Z3975,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,Z2439⟩,⟨⟨Z421,Z3627,Z421,Z421⟩,⟨Z1274,Z4049,Z1274,Z1274⟩,(R u70 Z1940 70),Z2626⟩,⟨⟨Z633,Z3773,Z633,Z633⟩,⟨Z1487,Z4125,Z1487,Z1487⟩,(R Z2142 u58 58),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z808 1),(R Z3905 u84 84),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1631,Z2335,Z3264⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3503,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z3993,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),Z2468⟩,⟨⟨Z466,Z3660,Z466,Z466⟩,⟨(R (R Z1318 u89 89) u122 122),Z4067,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1977 7),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z673 70),Z3816,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1518,Z4147,Z1518,Z1518⟩,(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨Z866,Z3921,Z866,Z866⟩,(R u1 Z1659 1),Z2357,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z3945 u84 84),Z924,Z924⟩,Z1721,Z2383⟩,⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1130 7),(R Z4017 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1876 u5 5) u53 53),(R u57 Z2503 57)⟩,⟨⟨(R Z524 u76 76),Z3715,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1373 u123 123),(R Z4091 u32 32),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2038,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z721 71),Z3863,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 Z1553 63),Z2260,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3422,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,Z3961,Z1004,Z1004⟩,Z1748,Z2412⟩,⟨⟨(R u1 Z376 1),Z3598,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1210 u84 84),(R (R Z4035 u32 32) u84 84),(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1912 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1445,Z4110,Z1445,Z1445⟩,(R u57 Z2080 57),Z2845⟩,⟨⟨Z781,Z3885,Z781,Z781⟩,Z1616,(R Z2301 u61 61),Z3204⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3471,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1060 6),(R Z3981 u84 84),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,Z2455⟩,⟨⟨Z431,Z3639,Z431,Z431⟩,⟨(R Z1290 u28 28),Z4053,(R Z1290 u28 28),(R Z1290 u28 28)⟩,(R u70 Z1949 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3780,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,Z2158,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z821 65),Z3909,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1637,Z2340,Z3276⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3510,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z3997,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1825 u44 44) u52 52),Z2472⟩,⟨⟨Z477,Z3666,Z477,Z477⟩,⟨Z1322,Z4071,Z1322,Z1322⟩,(R u71 Z1991 71),(R u125 Z2735 125)⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1523,(R Z4153 u53 53),Z1523,Z1523⟩,(R Z2196 u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z878,Z3925,Z878,Z878⟩,(R u65 Z1679 65),Z2361,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3949,Z942,Z942⟩,Z1727,(R u63 Z2390 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1146 71),(R Z4021 u76 76),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,Z2548⟩,⟨⟨Z532,Z3721,Z532,Z532⟩,⟨Z1408,(R Z4095 u32 32),Z1408,Z1408⟩,(R u120 Z2045 120),Z2797⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1563,(R Z2271 u76 76),Z3172⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3432,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1031,Z3965,Z1031,Z1031⟩,Z1754,Z2421⟩,⟨⟨(R u1 Z383 1),Z3606,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1226 57),(R Z4039 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,⟨(R Z1453 u61 61),Z4115,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2117,(R u120 Z2889 120)⟩,⟨⟨(R Z791 u76 76),Z3897,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1620,(R u125 Z2318 125),(R u63 Z3221 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3486,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u6 Z1069 6),Z3985,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1794,(R Z2460 u44 44)⟩,⟨⟨Z440,Z3645,Z440,Z440⟩,⟨(R Z1294 u58 58),Z4057,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3786,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1508,(R Z4135 u53 53),Z1508,Z1508⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2908 120)⟩,⟨⟨Z845,(R Z3913 u32 32),Z845,Z845⟩,(R u1 Z1644 1),Z2345,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3517,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1103 70),Z4001,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1830,Z2476⟩,⟨⟨Z484,Z3689,Z484,Z484⟩,⟨(R (R Z1344 u28 28) u59 59),(R Z4077 u32 32),(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u71 Z1999 71),Z2771⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1529,(R Z4160 u53 53),Z1529,Z1529⟩,Z2214,Z3097⟩,⟨⟨(R Z894 u84 84),(R Z3929 u53 53),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1696,Z2368,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457713 ok2457713)
