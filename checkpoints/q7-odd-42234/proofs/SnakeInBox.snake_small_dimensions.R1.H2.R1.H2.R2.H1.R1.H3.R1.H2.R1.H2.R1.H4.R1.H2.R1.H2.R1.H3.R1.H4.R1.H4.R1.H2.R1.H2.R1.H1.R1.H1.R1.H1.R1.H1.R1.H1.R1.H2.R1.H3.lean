import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8389615707) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 3506547) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 52232909938719)) (node (node (lf 810733705035423890) (lf 3219847) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (lf 963883583378350274) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3457321) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 139652204838996) (lf 66524279119897) (lf 66524279119897)) (lf 7449747535) (lf 136905372803273)) (node (node (lf 2886000675) (lf 3375445) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 14967054551) (lf 132507192058031))) (node (node (node (lf 13423149193) (lf 2089087) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034107016) (lf 3391869) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 122610245099727)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 1835104) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 13208364209916567142438)) (node (node (lf 4228128799) (lf 3473717) (lf 4228128799) (lf 4228128799)) (node (lf 136901614182553) (lf 125359358771296) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125297862) (lf 130857723052202)) (node (node (lf 10773132750418941878306) (lf 3195229) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823350956091) (lf 136903762026697) (lf 62129722695761))) (node (node (node (lf 13825851550) (lf 140754602934462) (lf 13825851550) (lf 13825851550)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 123710025179345)) (node (node (lf 119307817394325) (lf 3227925) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443753096) (lf 62129454243913)) (node (node (lf 14966579351) (lf 3350935) (lf 14966579351) (lf 14966579351)) (node (lf 104466222637210) (lf 138554572243056) (lf 104466222637210) (lf 104466222637210)) (lf 123709085556937) (lf 16175177933)) (node (node (lf 1026919682631073957) (lf 3228003) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019871287689390) (lf 14967070923) (lf 132507057856721))) (node (node (node (lf 29139004465171) (lf 141304224686305) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 105564391079976) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3178785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 119860189937736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 663629) (lf 132506789404901)) (node (node (lf 123705863954585) (lf 3227975) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 1794195) (lf 69826572574823)) (node (node (lf 26940786663461) (lf 3195245) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744829) (lf 8389402701) (lf 2039929)))) (node (node (node (node (lf 1335443) (lf 8255135803) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 3408249) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 69825364418591)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 129757943210180)) (node (node (lf 237589) (lf 3244331) (lf 237589) (lf 237589)) (node (lf 66524279021593) (lf 126458199326806) (lf 66524279021593) (lf 66524279021593)) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 11208532131) (lf 3490133) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 999917878962077846) (lf 16040911055))) (node (node (node (lf 147339658756124) (lf 69826438225983) (lf 147339658756124) (lf 147339658756124)) (node (lf 11745468587) (lf 3506557) (lf 11745468587) (lf 11745468587)) (lf 55530505150531) (lf 140202699612319)) (node (node (lf 18143619768329) (lf 3293453) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333661736) (lf 2031736) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 128107668906183) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3227961) (lf 6375596059) (lf 6375596059)) (node (lf 1116998273120665752) (lf 138553498501216) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 62128917192783) (lf 68727060930661)) (node (node (lf 99517145063587) (lf 3211615) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 123709622395033) (lf 13577312605488510795824))) (node (node (node (lf 1812127763) (lf 141304359002353) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 117657945423896) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 141302345490593)) (node (node (lf 7969714099905612644488) (lf 3227927) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11289668610479358230546) (lf 116561118134336) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1486237360290627659) (lf 57731273269289)) (node (node (lf 35736342749209) (lf 3473729) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (lf 1008921229322191048) (lf 15906676909)) (node (node (lf 56628003266595) (lf 3391845) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 6510305365) (lf 141303419314385))) (node (node (node (lf 46732801187861) (lf 141303956250817) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 119858042454056) (lf 3288719399) (lf 3288719399)) (lf 12027664488512367419458) (lf 1876069)) (node (node (lf 102814874558611) (lf 3293473) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 131954818023496) (lf 103915996881045) (lf 103915996881045)) (lf 893005) (lf 136905372803303)) (node (node (lf 123708011454621) (lf 3424585) (lf 123708011454621) (lf 123708011454621)) (lf 95507501207548606221221916) (lf 186922681532436) (lf 69826572574767)) (node (node (lf 57727649128485) (lf 3285391) (lf 57727649128485) (lf 57727649128485)) (lf 106115691323553) (lf 12839366270349736509468) (lf 206716307046456)))) (node (node (node (node (lf 1122313) (lf 8389500989) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 3506553) (lf 128104447385737) (lf 128104447385737)) (lf 6644392003) (lf 123710025195727)) (node (node (lf 1252017190694215698) (lf 3514795) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 3457327) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703129) (lf 139652339056726) (lf 106115288703129) (lf 106115288703129)) (lf 14966989007) (lf 9150666052579047833768)) (node (node (lf 1351717) (lf 3424599) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 136904298930391) (lf 140203773452495))) (node (node (node (lf 13691617436) (lf 14093884496544365527102) (lf 13691617436) (lf 13691617436)) (node (lf 11745452195) (lf 3408255) (lf 11745452195) (lf 11745452195)) (lf 55531042054213) (lf 9371954918370892693662)) (node (node (lf 10330428900450345598984) (lf 3244303) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 109963645616186) (lf 106114751766697) (lf 106114751766697)) (lf 119310502109321) (lf 127558852591782)) (node (node (lf 10805829787) (lf 3506491) (lf 10805829787) (lf 10805829787)) (node (lf 94902964506261946789871642) (lf 136354743648356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 12396644407632502292552) (lf 68727060930605)) (node (node (lf 125906229436579) (lf 3408225) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 8265118743802991411352) (lf 141303419363565))) (node (node (node (lf 10403094675) (lf 141304358969569) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 1026937276696404162) (lf 1153045214564909264)) (node (node (lf 7969822190145161560200) (lf 3424537) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 125357211287616) (lf 33538661834789) (lf 33538661834789)) (lf 14698520779) (lf 66527500738633)) (node (node (lf 53330676293661) (lf 3457347) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 1761493) (lf 132507057823949)) (node (node (lf 127004935774371) (lf 3539301) (lf 127004935774371) (lf 127004935774371)) (lf 35738221944865) (lf 6107603021) (lf 8892402629997261095088))) (node (node (node (lf 86321931657363) (lf 9482770506747171700928) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 131952670539816) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3309861) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366241058964) (lf 117661971955796) (lf 103366241058964) (lf 103366241058964)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 1008911880453079196) (lf 3162443) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187757) (lf 118761551593620) (lf 13503584177088541343790)) (node (node (lf 89464347826477860678582308) (lf 3408241) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 69825498701915) (lf 141303956054201)))) (node (node (node (node (lf 145140367032329) (lf 140754468831420) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560118009301034123428) (lf 3219847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1614019) (lf 140202833862871)) (node (node (lf 118208171548823) (lf 3211529) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 1638472) (lf 62126769446959) (lf 62126769446959)) (lf 12101532530700077006856) (lf 61029808136231)) (node (node (lf 846764701413228692) (lf 3162419) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136901614280857) (lf 131956025983066) (lf 136901614280857) (lf 136901614280857)) (lf 16040714443) (lf 15906463915)) (node (node (lf 29140078370853) (lf 3359067) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 136903762043033) (lf 62129856946281))) (node (node (node (lf 148439304618014) (lf 141304358887615) (lf 148439304618014) (lf 148439304618014)) (node (lf 1417261) (lf 3539327) (lf 1417261) (lf 1417261)) (lf 11953940565911115702338) (lf 6510338081)) (node (node (lf 119307280507029) (lf 3490067) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912544936) (lf 123157785346106) (lf 864788446912544936) (lf 864788446912544936)) (lf 7969930299079227113608) (lf 66527500755045)) (node (node (lf 10671579287) (lf 3162431) (lf 10671579287) (lf 10671579287)) (node (lf 94905178115550791936065562) (lf 136354877866086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132505178595533) (lf 13429788193594314162220)) (node (node (lf 125906229502117) (lf 3514795) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 1794139) (lf 132507192074417))) (node (node (node (lf 1269907) (lf 141304358772929) (lf 1269907) (lf 1269907)) (node (lf 12685025453) (lf 139648178307096) (lf 12685025453) (lf 12685025453)) (lf 43435608825923) (lf 9445746397715736690848)) (node (node (lf 32437673615379) (lf 3162395) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538661720085) (lf 138551351017536) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 10625756967207516225564) (lf 3293509) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570860061) (lf 1794263) (lf 139104127590605)) (node (node (lf 126455112851618) (lf 3457383) (lf 126455112851618) (lf 126455112851618)) (lf 11806208975238511067168) (lf 8389353501) (lf 1007715))) (node (node (node (lf 99516339658901) (lf 9482761497348356702400) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 1474612) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 13134568226422340206660)) (node (node (lf 1286173) (lf 3309863) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 126458065109076) (lf 35737953542169) (lf 35737953542169)) (lf 1695823) (lf 132506789388457)) (node (node (lf 2617548835) (lf 3178833) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 188022797295638) (lf 16175194319)) (node (node (lf 89464347826477860678565896) (lf 3359091) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197695649) (lf 69825498701903) (lf 140754200232120))))) (node (node (node (node (node (lf 548883) (lf 8389615675) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 3539315) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595480224) (lf 69825364451407)) (node (node (lf 954848893111279762) (lf 3227907) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (lf 1035941177416278210) (lf 130307766132901)) (node (node (lf 4093911069) (lf 3522857) (lf 4093911069) (lf 4093911069)) (node (lf 35737953443865) (lf 119861129461846) (lf 35737953443865) (lf 35737953443865)) (lf 7449731147) (lf 136905372803241)) (node (node (lf 3422871587) (lf 3391829) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 14564384967) (lf 140203907735759))) (node (node (node (lf 368669) (lf 69827243663455) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 3416479) (lf 1400875) (lf 1400875)) (lf 42336097181763) (lf 140202699612375)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (node (lf 11215908654132681343016) (lf 1867876) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 119311039013063) (lf 13208364209366475784230)) (node (node (lf 6375612447) (lf 3506485) (lf 6375612447) (lf 6375612447)) (node (lf 864792845361676440) (lf 126458870415456) (lf 864792845361676440) (lf 864792845361676440)) (lf 1712209) (lf 15839346858)) (node (node (lf 10773348923201055662114) (lf 3277149) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956079) (lf 119311307448473) (lf 62129722499121))) (node (node (node (lf 1204243) (lf 1153061708313116862) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 105563317338136) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 123710025179297)) (node (node (lf 101715094446217) (lf 3277077) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 138550948364346) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 62129454243881)) (node (node (lf 14966841503) (lf 3375425) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 139654083887216) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178579145) (lf 16175177901)) (node (node (lf 1368103) (lf 3260771) (lf 1368103) (lf 1368103)) (lf 1144019871287689374) (lf 14967070875) (lf 141303419347153))) (node (node (node (lf 46732801122323) (lf 141304224686273) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 6913024067)) (node (node (lf 87421711769747) (lf 3211553) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608667668) (lf 123158724870216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 136904835916005)) (node (node (lf 123708011454623) (lf 3342663) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 981902380739608722) (lf 62129856897103)) (node (node (lf 31338833174565) (lf 3309933) (lf 31338833174565) (lf 31338833174565)) (lf 106115691389105) (lf 8389402653) (lf 25233924200)))) (node (node (node (node (lf 1597587) (lf 13946306041455445753914) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 3424633) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 105784551419033653416149022)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 129757943210148)) (node (node (lf 499741) (lf 3260715) (lf 499741) (lf 499741)) (node (lf 11511056563710483300376) (lf 131955757547606) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 100949364644900102929465414) (lf 9150666052579048063144)) (node (node (lf 11476967587) (lf 3539285) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 123709622509781) (lf 16040911023))) (node (node (node (lf 1417373) (lf 1720444884832075870) (lf 1417373) (lf 1417373)) (node (lf 11611234467) (lf 3539325) (lf 11611234467) (lf 11611234467)) (lf 55531042021443) (lf 140202699579599)) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783081) (lf 2064508) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013061) (lf 130857454854342)) (node (node (lf 4228112407) (lf 3359035) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 125905424130211) (lf 3318163) (lf 125905424130211) (lf 125905424130211)) (lf 11732417495893935505438) (lf 136904298930329) (lf 13577312605488242360368))) (node (node (node (lf 3422740499) (lf 141304359002337) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 119856968712216) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 3277079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 117660629778496) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 66528037642341)) (node (node (lf 53328528793625) (lf 3522881) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 1080978823360118984) (lf 16980484301)) (node (node (lf 1324083581899038754) (lf 3424613) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738356260913) (lf 6510305357) (lf 132506789224625))) (node (node (node (lf 10182836931263069331474) (lf 141303956119745) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228259887) (lf 123156577386536) (lf 4228259887) (lf 4228259887)) (lf 12027736546106405347394) (lf 57731139264581)) (node (node (lf 120407060603027) (lf 3178789) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524836) (lf 136352864600136) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 132506789404873)) (node (node (lf 123708011454617) (lf 3457353) (lf 123708011454617) (lf 123708011454617)) (lf 95509714830349899919622172) (lf 14564368581) (lf 69826438291535)) (node (node (lf 57728185999397) (lf 3309935) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744817) (lf 12839492374438240419868) (lf 206716307046456)))) (node (node (node (node (lf 40134926082057) (lf 1711436586065690684) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 3539321) (lf 101716705222793) (lf 101716705222793)) (lf 11880144576919061954627) (lf 140202833862875)) (node (node (lf 1252047977422446610) (lf 3547567) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (lf 12101532530700077023300) (lf 1892455)) (node (node (lf 10805813397) (lf 3178801) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184565) (lf 123159932829786) (lf 136902151184565) (lf 136902151184565)) (lf 16040730831) (lf 9150666052578913616040)) (node (node (lf 29139809902627) (lf 3473751) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 123709622509721) (lf 140203773452463))) (node (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 12550791339) (lf 3441023) (lf 12550791339) (lf 12550791339)) (lf 55531042086981) (lf 9371950412022486253726)) (node (node (lf 10330428900450345582600) (lf 3260687) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 130857387475110)) (node (node (lf 10805829783) (lf 3522875) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12396716465226540220488) (lf 68726792429645)) (node (node (lf 99517413531813) (lf 3440993) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 9150593986187843240088) (lf 132507192107217))) (node (node (node (lf 1220755) (lf 141304358969537) (lf 1220755) (lf 1220755)) (node (lf 12684992683) (lf 131951596797976) (lf 12684992683) (lf 12684992683)) (lf 1026937276964839618) (lf 1013431976446263456)) (node (node (lf 1269787) (lf 3473689) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 126456722931776) (lf 29140480991253) (lf 29140480991253)) (lf 13893198019) (lf 66527500738601)) (node (node (lf 53330676293657) (lf 3178821) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 1794261) (lf 132507057823917)) (node (node (lf 127005338443943) (lf 3359079) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 8389353557) (lf 9445818464107209818288))) (node (node (node (lf 99516071190675) (lf 9482770506747171569856) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 136350717116456) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3162407) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 119860995244116) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 128108608430249)) (node (node (lf 1008911880453079192) (lf 3195211) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115557187741) (lf 1761367) (lf 13503584176538181550126)) (node (node (lf 89464347790445215167578120) (lf 3441009) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728433) (lf 53332690001999) (lf 136904835801273)))) (node (node (node (node (lf 110512261243017) (lf 17181941948) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 3277179) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 86871620378770) (lf 3227913) (lf 86871620378770) (lf 86871620378770)) (node (lf 35737416605737) (lf 1736788) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 13208364209916567371846)) (node (node (lf 1302559) (lf 3375413) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 136354072559706) (lf 106115288604825) (lf 106115288604825)) (lf 14966972615) (lf 16040681643)) (node (node (lf 55528357437477) (lf 3391835) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 123709622493385) (lf 62129856946257))) (node (node (node (lf 1433759) (lf 140203773386943) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 92369177608216) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 53332689952801)) (node (node (lf 119307817394327) (lf 3522835) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080961229026328744) (lf 125356808634426) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8560226109437932765320) (lf 57731273498697)) (node (node (lf 12819095707) (lf 3211583) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124557991190806554) (lf 138553901154406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 123709085573321) (lf 13429788191944442740780)) (node (node (lf 810742502202319010) (lf 3539297) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866543) (lf 6376087627) (lf 141303419363537))) (node (node (node (lf 1220629) (lf 141304224751857) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 1153045214162190496)) (node (node (lf 50031738740763) (lf 3195163) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 139650862661696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 62129453998121)) (node (node (lf 106113677910173) (lf 3342661) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 1761475) (lf 139104127590573)) (node (node (lf 126455515512999) (lf 3506535) (lf 126455515512999) (lf 126455515512999)) (lf 11806208974138999439392) (lf 6510256205) (lf 1007667))) (node (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 91277957943850287122169894) (lf 102266661453876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023060679) (lf 13134568226422340206628)) (node (node (lf 2214830107) (lf 3375401) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023605) (lf 131955623329876) (lf 66524816023605) (lf 66524816023605)) (lf 5436465227) (lf 136904835899593)) (node (node (lf 2885984291) (lf 3211601) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 188022327394326) (lf 16175194287)) (node (node (lf 97318121824421) (lf 3391859) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 69825498701855) (lf 136904768684216))))) (node (node (node (node (node (lf 548899) (lf 8523833435) (lf 548899) (lf 548899)) (node (lf 128104984289447) (lf 3252619) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 69825364451359)) (node (node (lf 954862087250813074) (lf 3285391) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 1035945575462789314) (lf 128108474179749)) (node (node (lf 270365) (lf 3162411) (lf 270365) (lf 270365)) (node (lf 66524816023593) (lf 123159664394326) (lf 66524816023593) (lf 66524816023593)) (lf 6375989319) (lf 132506789159081)) (node (node (lf 3422904355) (lf 3424597) (lf 3422904355) (lf 3422904355)) (lf 139101174472885) (lf 14967038151) (lf 140203907735727))) (node (node (node (lf 630813) (lf 69827243663423) (lf 630813) (lf 630813)) (node (lf 32438747488291) (lf 3441021) (lf 32438747488291) (lf 32438747488291)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 13745439023113) (lf 3244301) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124826914795126824) (lf 1884262) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128107132035271) (lf 131407277777095)) (node (node (lf 2080595991) (lf 3522869) (lf 2080595991) (lf 2080595991)) (node (lf 1116998273120764072) (lf 131956428636256) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 53331750412361) (lf 15973564586)) (node (node (lf 10773348927599370608674) (lf 3342685) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 69823350956063) (lf 136903762026649) (lf 13577312605488510992464))) (node (node (node (lf 1543675923) (lf 140203706269886) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 109961363914776) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 141302345490641)) (node (node (lf 101715631349897) (lf 3162391) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (lf 50033081278531) (lf 66527500755017)) (node (node (lf 8191210140627843104918) (lf 3408193) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103366643761306) (lf 138555109113976) (lf 103366643761306) (lf 103366643761306)) (lf 132506252353741) (lf 16980484325)) (node (node (lf 56627600613411) (lf 3309923) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287591070) (lf 14698504347) (lf 141303419347121))) (node (node (node (lf 29139004497941) (lf 141304224555201) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 6913024035)) (node (node (lf 102815008792731) (lf 3244321) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 125357748158536) (lf 103916265447589) (lf 103916265447589)) (lf 630853) (lf 128108608659657)) (node (node (lf 106113677893785) (lf 3375433) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 1744981) (lf 62129856897071)) (node (node (lf 31339370061861) (lf 3342701) (lf 31339370061861) (lf 31339370061861)) (lf 106115691389089) (lf 8389304397) (lf 206716307046456)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 3449251) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 105785658228184424664121374)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 131953475846196) (lf 16040452263) (lf 16040452263)) (lf 57729259987013) (lf 127558718357668)) (node (node (lf 10805813403) (lf 3309867) (lf 10805813403) (lf 10805813403)) (node (lf 11511308769138242289688) (lf 136353804124246) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 14027448523) (lf 8855486620552901755048)) (node (node (lf 11476983971) (lf 3359063) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 136903762043093) (lf 17114718415))) (node (node (node (lf 1679517) (lf 1720444884832075838) (lf 1679517) (lf 1679517)) (node (lf 12550774955) (lf 3359103) (lf 12550774955) (lf 12550774955)) (lf 46734412161093) (lf 140202699579551)) (node (node (lf 10330428900450345598996) (lf 3162383) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 2080894) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 130857454854310)) (node (node (lf 6375596055) (lf 3391803) (lf 6375596055) (lf 6375596055)) (node (lf 34638576115739) (lf 126459138850916) (lf 34638576115739) (lf 34638576115739)) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 99517413499043) (lf 3342687) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719620923932702) (lf 136903761928345) (lf 13577312604388730732592))) (node (node (node (lf 10109040946669330530323) (lf 141304359002305) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 90673421238059478307651620) (lf 123155503644696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 954875284611965122) (lf 141302345441441)) (node (node (lf 7969822186296669536392) (lf 3375385) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286643) (lf 119859653066816) (lf 33538930286643) (lf 33538930286643)) (lf 13893214411) (lf 62129454227529)) (node (node (lf 53330676293663) (lf 3547567) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 1080987069898670284) (lf 16980484269)) (node (node (lf 1324114368627269666) (lf 3457381) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738356162593) (lf 8389402715) (lf 9445818464107210014928))) (node (node (node (lf 10182981046451145187346) (lf 141303419248833) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449485359) (lf 125355600674856) (lf 7449485359) (lf 7449485359)) (lf 12027736550504854519879) (lf 57731139264549)) (node (node (lf 120409073885339) (lf 3195173) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442524820) (lf 138551887888456) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 864779649745649816) (lf 3490121) (lf 864779649745649816) (lf 864779649745649816)) (lf 95509714816837451367415836) (lf 14564368533) (lf 69826438291503)) (node (node (lf 57727112224777) (lf 3342703) (lf 57727112224777) (lf 57727112224777)) (lf 106115557171361) (lf 1826911) (lf 141303956185305)))) (node (node (node (node (lf 145138219417609) (lf 141304224653501) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521225897) (lf 3162491) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 123710025195679)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 1523770) (lf 35737416622121) (lf 35737416622121)) (lf 12101532526851584983048) (lf 57731273482311)) (node (node (lf 12684894365) (lf 3211569) (lf 12684894365) (lf 12684894365)) (node (lf 101716973658265) (lf 125358956118106) (lf 101716973658265) (lf 101716973658265)) (lf 13893198023) (lf 16040960203)) (node (node (lf 55528088969251) (lf 3490135) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 136903762043081) (lf 9372026984762097385646))) (node (node (node (lf 647199) (lf 14093884496544365527102) (lf 647199) (lf 647199)) (node (lf 12550758563) (lf 3473791) (lf 12550758563) (lf 12550758563)) (lf 11953868503918762827842) (lf 1843297)) (node (node (lf 88520954929301) (lf 3293455) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 117660227125306) (lf 132504104607917) (lf 132504104607917)) (lf 128107668971721) (lf 1908841)) (node (node (lf 12819112095) (lf 3277117) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665754) (lf 139653278580836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12396716473473078771788) (lf 68726792429613)) (node (node (lf 125905692598437) (lf 3473761) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 9150562459341049888920) (lf 141303419363561))) (node (node (node (lf 10403111059) (lf 141304358904033) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 136349643374616) (lf 15906218155) (lf 15906218155)) (lf 1026937276964864197) (lf 1153045214564909216)) (node (node (lf 32437673631771) (lf 3490073) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286629) (lf 131954281152576) (lf 33538930286629) (lf 33538930286629)) (lf 14698537163) (lf 57731139051561)) (node (node (lf 10625612834976808796184) (lf 3195205) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860085) (lf 1745091) (lf 139104396091597)) (node (node (lf 127005338427555) (lf 3408231) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568160) (lf 6107602973) (lf 9445818464106941382832))) (node (node (node (lf 99516339626131) (lf 9482770506746634698944) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 138549740404776) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 57731139018789)) (node (node (lf 837756402579759250) (lf 3211559) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 1008911880453062808) (lf 3342667) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472891) (lf 52232641372183) (lf 16175194343)) (node (node (lf 89464347826474012186542088) (lf 3457393) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728417) (lf 69825498701911) (lf 140754200363224)))) (node (node (node (node (lf 11275534473) (lf 16980476092) (lf 11275534473) (lf 11275534473)) (node (lf 8560118005452542083208) (lf 3342715) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630403) (lf 140202833862863)) (node (node (lf 117657945956498) (lf 3293449) (lf 117657945956498) (lf 117657945956498)) (node (lf 62125695672361) (lf 1753174) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125765) (lf 13208364209916567371814)) (node (node (lf 2214846491) (lf 3391797) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184553) (lf 138553095848026) (lf 136902151184553) (lf 136902151184553)) (lf 16040714439) (lf 15973843146)) (node (node (lf 55528894308389) (lf 3490139) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 136904298930389) (lf 62129856946225))) (node (node (node (lf 1695903) (lf 140754603065566) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 98966247473176) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 6510223393)) (node (node (lf 88520954912905) (lf 3178773) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564880044) (lf 126456320278586) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262138234951729288) (lf 57731273498665)) (node (node (lf 14966579355) (lf 3277119) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 139653412798566) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595529) (lf 16175177957)) (node (node (lf 1026915284316102818) (lf 3162467) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 6376087579) (lf 132507191877809))) (node (node (node (lf 29138736029715) (lf 141304224751841) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 1376296) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3244315) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 116561655005256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 66527500509225)) (node (node (lf 123705863954589) (lf 3162439) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 1761427) (lf 9298240007367613317292)) (node (node (lf 126455515504802) (lf 3309929) (lf 126455515504802) (lf 126455515504802)) (lf 106115691421873) (lf 8389402709) (lf 811059))) (node (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 105565196386356) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 13134550210374361710628)) (node (node (lf 1946378261) (lf 3408169) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 3422855203) (lf 3293521) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 1540282755446259734) (lf 140203907735783)) (node (node (lf 101716168335525) (lf 3424627) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 52232909938767) (lf 1153058409375531192))))) (node (node (node (node (node (lf 141841429446674) (lf 8523833403) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716168335497) (lf 3375481) (lf 101716168335497) (lf 101716168335497)) (lf 9445602263833815416992) (lf 69825364418639)) (node (node (lf 954862087519248530) (lf 3326211) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (lf 1035945575865442498) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3195179) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 125358687682646) (lf 66524816023577) (lf 66524816023577)) (lf 7449731143) (lf 136904835670185)) (node (node (lf 6644129827) (lf 3473749) (lf 6644129827) (lf 6644129827)) (lf 139101174472877) (lf 122609976533143) (lf 17114718439))) (node (node (node (lf 630829) (lf 69827243532351) (lf 630829) (lf 630829)) (node (lf 1342097980676988962) (lf 3473789) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 31337759301653) (lf 3260685) (lf 31337759301653) (lf 31337759301653)) (node (lf 11216124835161333678124) (lf 1966192) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 114912455614601) (lf 131407277777063)) (node (node (lf 4228112411) (lf 3178809) (lf 4228112411) (lf 4228112411)) (node (lf 1116994424494424216) (lf 136354475212896) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 62127843434569) (lf 1941613)) (node (node (lf 95119098552483) (lf 3162463) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 136904298930377) (lf 13577312605488510992432))) (node (node (node (lf 1812111379) (lf 141304359002361) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 123710025113761)) (node (node (lf 6789122479188201341064) (lf 3211543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 109964048269376) (lf 3959840787) (lf 3959840787)) (lf 1486230763086635074) (lf 66527500754985)) (node (node (lf 1318945) (lf 3440961) (lf 1318945) (lf 1318945)) (node (lf 104466155389082) (lf 139654620758136) (lf 104466155389082) (lf 104466155389082)) (lf 132506252353737) (lf 15906676941)) (node (node (lf 56628003282983) (lf 3375461) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196232862) (lf 122060489179290) (lf 132507057660081))) (node (node (node (lf 46732801155093) (lf 141303956250849) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 117659019165736) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 13060754226330580041762)) (node (node (lf 120407194837147) (lf 3277089) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 126457259802696) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 128108608659625)) (node (node (lf 123705863938201) (lf 3408201) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 5704818709) (lf 69826572574799)) (node (node (lf 26940786647049) (lf 3162479) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744825) (lf 8389304349) (lf 25233924152)))) (node (node (node (node (lf 13020446866) (lf 8389615725) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160357) (lf 3473785) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 123710025195735)) (node (node (lf 47830836371475) (lf 3482023) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040583343) (lf 136351522422836) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3457325) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703145) (lf 138552827412566) (lf 106115288703145) (lf 106115288703145)) (lf 14027448519) (lf 9150634525732254580904)) (node (node (lf 93469629776035) (lf 3408215) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 123709622509769) (lf 17114718383))) (node (node (node (lf 1679533) (lf 1720444884831944766) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 3383707) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 8265145767599913156766)) (node (node (lf 10330428896601853558792) (lf 3211535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607919) (lf 105565599039546) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 3440955) (lf 6375858207) (lf 6375858207)) (node (lf 67624193450011) (lf 131956697071716) (lf 67624193450011) (lf 67624193450011)) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 125905692565667) (lf 3375457) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070832476190) (lf 9150593986187843240136) (lf 132507192107241))) (node (node (node (lf 10134659219) (lf 141304358969585) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 1026932878649893058) (lf 141302345375905)) (node (node (lf 7969822190145161576584) (lf 3408153) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579237) (lf 123158187999296) (lf 31339638579237) (lf 31339638579237)) (lf 13758980291) (lf 62129454227497)) (node (node (lf 35736342732825) (lf 3391811) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 1080987069898670280) (lf 139104396091621)) (node (node (lf 96218610196643) (lf 3506533) (lf 96218610196643) (lf 96218610196643)) (lf 35738222010417) (lf 6510305309) (lf 9445818464107210014896))) (node (node (node (lf 10182981059645553156114) (lf 9482770506747171700960) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3154468903) (lf 126455112319016) (lf 3154468903) (lf 3154468903)) (lf 12027736550504854511682) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 3227941) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167217803412) (lf 139651399532616) (lf 101167217803412) (lf 101167217803412)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 1008894837821505688) (lf 3539273) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187765) (lf 14295802005) (lf 13503521126143398363182)) (node (node (lf 89462576903014139050622984) (lf 3375473) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728441) (lf 53332690034775) (lf 141303956185273)))) (node (node (node (node (lf 145140366901257) (lf 17181941996) (lf 145140366901257) (lf 145140366901257)) (node (lf 6789194545579406164104) (lf 3187075) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 123710025162959)) (node (node (lf 118207768879251) (lf 3178761) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 1572928) (lf 62125695688745) (lf 62125695688745)) (lf 12101532530700077023240) (lf 61029808365639)) (node (node (lf 12684861589) (lf 3309873) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 126458467762266) (lf 136901614280873) (lf 136901614280873)) (lf 14966972619) (lf 16040960171)) (node (node (lf 55528894275619) (lf 3539287) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 119311441666201) (lf 1974385))) (node (node (node (lf 647215) (lf 141304358887647) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 3506559) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953940561512800755778) (lf 6510338129)) (node (node (lf 101715094462613) (lf 3326223) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 119859250413626) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769540) (lf 62129454243941)) (node (node (lf 14966595743) (lf 3309885) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550600218) (lf 131956831289446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 114912858317001) (lf 13429734148748914294828)) (node (node (lf 125906229469349) (lf 3490145) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 9150593986187843141784) (lf 132507192074449))) (node (node (node (lf 1237139) (lf 141304358904001) (lf 1237139) (lf 1237139)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 1153045214564843680)) (node (node (lf 50031738724379) (lf 3522841) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286613) (lf 136352327729216) (lf 33538930286613) (lf 33538930286613)) (lf 14698504387) (lf 66528037642313)) (node (node (lf 10625756950164884652056) (lf 3227973) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570860077) (lf 1745043) (lf 139104396091565)) (node (node (lf 95668787273890) (lf 3424615) (lf 95668787273890) (lf 95668787273890)) (lf 11806208975238779502624) (lf 8389353549) (lf 9445818463007429755056))) (node (node (node (lf 117110136283283) (lf 9482770504547611443392) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 139649252048936) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953542185) (lf 125358553464916) (lf 35737953542185) (lf 35737953542185)) (lf 1062963875027697860) (lf 132506789388489)) (node (node (lf 1335331) (lf 3457359) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 188022797295686) (lf 17114734831)) (node (node (lf 89464347826477860678582280) (lf 3482023) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115288670369) (lf 53332690001951) (lf 140754200363192)))) (node (node (node (node (lf 13423018121) (lf 140754468831420) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034123400) (lf 3375485) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1663171) (lf 140202833862815)) (node (node (lf 117658348609682) (lf 3326217) (lf 117658348609682) (lf 117658348609682)) (node (lf 62126769446957) (lf 1785946) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 13208337187768711561254)) (node (node (lf 2214846487) (lf 3424565) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184537) (lf 139652607492186) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 15973843114)) (node (node (lf 55528894341157) (lf 3178845) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 123709622493337) (lf 62129856716849))) (node (node (node (lf 1695919) (lf 140754603065534) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 1245208) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 1585320401457250336)) (node (node (lf 101715631349909) (lf 3195157) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769480) (lf 66528037642343)) (node (node (lf 12819095703) (lf 3309887) (lf 12819095703) (lf 12819095703)) (node (lf 104466222637226) (lf 136355548954736) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353743) (lf 16980517101)) (node (node (lf 1026919682631049378) (lf 3195235) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 864796144299262110) (lf 12765696389844702937114) (lf 141303419347177))) (node (node (node (lf 46730922074131) (lf 141304224751809) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 102265856147496) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3277083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 117661166649416) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 108807751488355205353373736)) (node (node (lf 106113677910169) (lf 3211591) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 1794243) (lf 1957999)) (node (node (lf 1384489) (lf 3178861) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 6510256157) (lf 203417839222834))) (node (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 109963242962996) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 13134568226422339960868)) (node (node (lf 237595) (lf 3424553) (lf 237595) (lf 237595)) (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (lf 6376005711) (lf 128108474212521)) (node (node (lf 6644080675) (lf 3342673) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 1540282755446259734) (lf 132507192058063)) (node (node (lf 92919941079177) (lf 3473779) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 69825364451415) (lf 8523849851))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118c34f4d39885e19e269bc42708b6125269ac861102d34ce393881c90ff286443f4d3182a22e3e5c780389a5f019416e4d2d80ce15a2695c2fb057e0d2c16d4d2983221c9c5ea4d278de61aaa450c8a1005134962f686569a471b44690c4310cf1347e161887c9713261c33c487d90fa2e2268ec4630aed346e03382dc9a3300e43b788b5135627aa418c3a1106125c650b89708727105c276845287230e4c01583908eaf218c3ab4c978a8a325a60fc389183d345e27984f10d1134563c081d50d5934466888d138eb2205a688cc4b102d343e0b4865499c711fc6714d0d8d561ac43c081d69a17342c571859115bd342e2ca85a71609342658386b716111d6e40b87590eb634223abc8170eae1d54684c0311a0f0e2440d4d0585fa340e00980b29a0333fc57386d514dd33fe35d86bd14c533f63c1853d0fa933ee18d816b019d33e62d4865899ef0e141764cd188f21aaa48eccd1123933d630b865097831e045e04cf385f61f9a678cbb50fc533be3eb82830f9933b650487e299d706a4674c1cf0439339e5198ce598ce1f8a4b5c9f712d5338e3bf86aa99c31c9c3444cdf889215c266ec983141122463f288911421336e3b08cbe99b30c643fc4cd79812287a612c761184933563bb8bba99a71c9c3d44895912a28b46464cd1944623f2667c5f5191a33365f38576999728344c84cc9945e2632663c2a103f133165ec89c6998700e41d588b313d224f2660c1b70df21a2a5c8cb91134132de1c6838b196d32fe231869a997b06dc37c8cbb8e7a1a2a462c8c5142e238263bc4ff18ed32e61878c5298630c3c6184cb78eaa00c24d3ca17134d32d61b782ea99670c3c15b83fc916f26b4444c039111222da658c3d90f3e18fa657c355066932b6297863e9957274c5178964995314bc24c4ca786f62072652c0f3068d328e3a8803099430e1440d49039126240a64fc76b105523fe50688fe993b261c5eb4c9b8bf220ca64cc4490d11325e3a887d698db1d546364c9596de247a649c7610cba1a6a648c65d0d3d323e32e87610d6e1a72646c5f5105d322e3158c898f2220f2643c47b0d55321660489ae990731cc4674c8185160102446c88d136531fe37487f498fb115c34d4c7b98e6251263cc5f90c7e31de280882a98eb0c4c3fc4c7394462472638c6c50fd131be4b389c994462722636c757006131ae50888d593722352606cb650ec23032634c7010fe9319e4468a0a98cb244c46cca1711b1318e5058a0d128d31863838c1098bf20bc284882c98bb0d2440d48af8072038445788db9432236a62dc7290d6e2f5262acc55123531662bb85071055315e3b3882a98ab2254516882e98a70adc2024c518c2213542e34c4f86f60d02480c44b0061223e4478900989b1f7c48d8a2f13f1312e3ad803098931bc4623c31d0fed31165048c4394462882620c591187f21ac3fa4c3d9812246a61dc58d0ff530e618987f6986f16543fa4c35876a2dea619c5f1105d30c615b8406985f308c16d4c2d940e1f9a615c34b066524964498924985316445ee4c2786fe2072612c895145a20b2611c91d1117222c610ca090fcd307e1c38030983b302c3f34c1b8fd22824511891d05bd30664488988939b217c3fc49878ad227344fb8986982f262460ac9b91245260e5118982982730244b24c11862e1fea607cba9124130364168c0b940e30265178a2c980f2f645034c05976a1fa2601ca0b141a27ca600c88501c12ffe230869a97fb25ac4fb8a0e97f721f4482822697f316743fa48f7940a23da5fbc333125722544954bf5912a281c3f44bf3909a205a5f8c6f7089213025f7c6e30fe925b6448896c97db1d1440c4beb8b421fd25f4c4670aee142434d4be7932228345194be5862621a43fb4be3916225865028960910300e444088ae97c317f4233857691032204483822697bf21642c786190cb12ece3f4890b97662472442c8df110a242c1134bdd90ce1fd25edc2bf06aa0b6a5ecca2f13a52f5e218867c97ab197433d4bd390a22f462d587f8979f0bc45e6c383070200c25e5c68d0d1613d43a9803097931a3434584f508992f1e28e8bbc978b08d43924bc383a21bc43584bc18efe01025dfc7750e492ef614780409777213c41e4bb989de205a5dbc3bd077601025dac9c91767288c5044bb1949a019c54349d993ee27625d7c3bd0c5a21125d6c3b306812eae21586789753223c4e64ba78c52189c0204ba58d1e1a2437e81ba974722544c685769703001c0cf8b80974315845cfc55f001d2e761bf8b7c97370dfc1be803097331c7c392826109de00c25cbc0ed16f92e563c78b938f1a01025c8ca1911c52e3e4578b8d8052228e44088a2971721f40318b8990f6001a5c3c4d70e452e1603180691707001c5c0c02910f6285c4504b7f8d9619ea5bec74d0e9600c25bdc36f06812de63948b7786be204a5bac43115c52dce003803910fe28644574b71915e00e25b7c88d14492db64fc8a2f140d2dae20b871c96d3156c2ae800e96cf07443584b658d7e1f925b1c6cb0fc92d860d482ee96bf2a9c5528b5d8d7e1f8a5adca8b0d7e2a325a8cb51169d2d6617d8a9696a32d440db8b57952e2d561828a5c96a72be435f8afa96a30bd41758b4f952e0bec53c4b4d969a2cc459c86b7167d2d365a68b2d0d7e2cba5a6c6b90d962cda5a5c10f0061) (q (ReplayFast.packedGroup 6 0x286433349bd943227824d0ca19134125ce50c8972920f286448348ed943223b245fca19117d26e650b89bc921f285c48742c9942e0b2249cca171271241650b890491e7285c479494f941a253a4cdca2313f522ce51188b29333288c4cd492d944624b248cca2f123125365178998809b25340264933929a24ca46bc94d11ad22ae4dc88aa933b26e44ce499593722652285c9f70a15104e4fb841284f727dc13d424d93ee0932405ca1b101526f650a880a92ef287440547df94061f7a4a8ca010fbd253e4fe87de923327e43ef491193fe1f7a333c9bf0ccd243e4de86669177270c33348b99382199a45ac9c50ccd142e4bb850a8827254420948b3929e104a164c919059109ee488827a849b243c126404d91760132455c8b9009900e645a8038914f22cc01c4029915600a2452c8a50051221e4538028800f221c00348839106001a74ec6bf0d6a1b1c53881b70d8a2ba474dc4490d19359636a8d64998b19746624e998fce2c9a690c6c11a4137be32e8dee9063201c4184e37864238da1e1c6e50785311e37e8c469c5b0c847164d738d7a35ca74bc7ff16ed3a563ff882c9d271bec6b54e3384a238ca748c313196938861878e209d1f1bf43fd487b8cba198c3328007034621ec50b88ea9d1b054c17c83d49d1700bc1cc4e898036033a743c4d50e453a160c481dc9d070dd440d4e8188fe1aca73fc6570ca205ac2da4e7d89aa1c7273dc165080d39e628f85110fa939de3e785130fad39d624587a49ce713543c4871c990b350c642863e944328843f34e718bda194a737c01b01a139b60e184570d6139ae60e8d429cd30b6c48fca0d123d282e5068a0b0fcd399e0da868a9ccb04342004e638e8e1c742768688944328845044e618a8a195a72fc05d015939763a087430061396e116833e915b22b401c4e59899a1c7272bc61910813956291863e8873125c24c84090871394e2fd882e9ca301941b382dc9c9f042416e4e4d81de0d02454c029135622a2725c5ff0aed392667289f281df03bc0074e478b9a2bca325c64b0fad39163e784f30fa936062978d811a85390e09b84049c8316643fc4e3f8ffe204a71ec65d15ed38ee44c887f90fe001a4acc9ab12b138e615188a38052228c48a4957940a255a4aaca1912a938de38385ad0ff9264650689910af138d6028810f010d38ce0c581be9c63006c0634e2f9afe1e9a716c01b0b5a033a715c19103860862510ca231442204a714c787108926364c687e296cf2d9c5b44e278a82194a6bbc5f11aed389611a833e9c4710fc3444e21836e32d270fc2930386085a70dc4571c3505be098810d02dd387660387e29c37148c25c4e198f4e064414982169c2f1c0c3fb4e158dfa1fda709c729102535f63948e0c93a735f44e94e118e0e1fea707c86d0a8e1f524c6ca07145e26342bc4e0d8f4e204c62189f09c17111c3444e09868e0cfc0888b98994700e445688968ea71d4c6514e07807222b4489495d942e2572702c78715f1380e33d867f0cbe10d2700c6cf1ab137fe4168dfd87422a5a1e1c4790d610f061e1803b078137ee36284630fc635742be4df98c1220ba6fbc7db0fba37144164c2f8fb630ba6fac5f30c7e37ce27e85769be300b4017838e9bdf1ae43f28c070d3d37b617782eb022e020a4fdc9fb0fbd37ae2188ae09bd306ac3454c6f98de12526f3c785077620fa6f2c2ad0f0a1f526f1c28b03ad37862ca8c689bbf0afc54a4ddd876e0102607c19d181e35ca456ca171159303e60782da998b1a6c66286789ac71f7c6b1857693cf285c4f34ddb8072024445989e91195376615f82da9baf211c41e4dd5909e1fd26a1c7ff1a85374e15087ac9ba31adc33c4dcf85ce1a324c2ca0d130937363c3883c8aeb15d424b49cb941a272a468ca0d11a137166e28a349b97214c3fc4dc990d231fa6e3ca2512d328344b44dc593b21a6a6e1cbfd0925348632e87291a4137063af871e9b7f0c6c1fe4dbd87360f626ddc8490efa20f26bbc8051aed36e62318db78aee1a6c6dac9d913252fd65fa89d29b67302c4154a2d945a20ba6d8c6cb0fc536be0e886ac9b5b31143f24dab8ebe1c726d4c6e30d59369e51a87ab13eb27dc4fa4da588c6368e29784929b431bdc64c4c15836e1b9c34649899312305416e4d9f874220b26ceca090fd1366e3b084631b3333344154563801200342b14d978dee1f5a6cac6e70d1122c645880389b27118c2bd4d91988a1f8a6c7c6e10d1128b65fa8a2c9b1b10342634d8b86021f9a4dbc9b9136d3626393868a935f33244d74d878d6a1f8a445c88b144136165ec8a1e9b0728ac49282da9b031e946bfca2d1afb28bc4f74d7b80fa03426bcc7610d7e35de673882a9aeb0e6c41f4325864a01f41944d73833a2f526b8c1e10f4d35be393867897c72f8c01c4d6d88f61bbc2ca84be9ad716543fd4d6980ce0b7a6b3ca3313af28344eb4d65833a0b6c6078bd69ac7263c51189fa911b22345054d61833a0b8a6afc2a103ed35766648a069ab71b743f44891912226526acc2a10f4d355e2b080f49aab115c25d4d538ebe20f26a8c3491039353e18b87f69a9b052c31f4d4b99e219ea6a4cbb50cf52db63ef8b6d0fd1351e0a98cac9a8b212440b494b94720f54449c8931295350e2fa882a96df2dbc4e54d418a5e1e9269fc52f0f5934f635c87e29a77) (ReplayFast.packedGroup 6 0x3e5e3a4868e9f2b004c24c4f938dc21a2a7c8c74516693e3e395852d0f492ece0ce86d3176637627c6c19d0cfd3c5e1968aab1e2e3e2e2a98b009e2f154c5328f170bea3e262ac8af09e6f09cc4574f07923e3c1a78bc2bf0b723c5c57b875b15920e841a582f71e6e20ba7c3cf8306693e163ba86aa865b0cb45504f83926628e27c0cb230ec22c927bcc7450d1d0cb61968f789eff177c2ed8b8c9efb0bfc7abc2bf1ead3dee2e58b8c9ef32a7c7bbc5c915353dd63fc8a971ee70c7c51f4f7195a21b8c5694f6f80ce28ea516c3a1060a28b2196c55106593db639c802913c93dae2f88a9e9ed316343fa4f678dba2b927b2c1c7038a2dca6d9cdb30fc93d8e69581e907a53d8634686891ebf097c0dd4f5d9a2e15227adca731e762cfa7acc2a107a53d5e1a88f5583320b6a7a9c1f903ee05e40e64f5192ba254a7a7c2a113c13d365d18a069e9710840c8868c9e93075c006818917913d1e6cd8ae29e8b172457d432d865a3d0e79e8aaa9e83224c51c4f3f9b362bb279ec745102d3cee15082f707a53ce618f87fc9e6f28cc5188a39123e24b444982dd066a3a341ea80fb008e0474070806d11822372798ca3110553cbe28e84809e271d3c40b4efb8dc61aaa772c06d17f622f2196c32d1545225614b87aa865b3bac2b28edf1e263b941968b1d16522a445a28b0f14ea2d2462a819d1e5d0cb676f8f13065a3ce4588432d9dbe3c4c44a8a9314b62a1c5478a850da63bec3f18d771412281c4cc899b1992302416282c70aee15e4417850702560e9c19688b10b7e10344414f2987520e9c5c74c5585fe1f9a44acf291dbe3c4c62a88951e6e29a262acb4714ee3cc44fc890b19e5225662a8a731e223bc453087e7074222545034c558aca067462a8f1115ae0bfc3f38f2f9412281c6398cc9181215dc2bc8f2f105d3ca676f8f131e513b9676f8f131dca2c445878f3994ce2a0c62a8f1115953b967898ee5163e29a45428b1d1e6f31547888acc9e571ba43fb4f2996563ca45354ee59e263cac7728a789df71f7432f86611e2229f41d08c8d146628c451a8ccb125a27d477d85769e6b03745c14efb9036205c1a487270e7e0cd41998a8d01b6037470088830a0e09cc4584ee59e260afc7728a7714ea3bec4cd8a31105e0e847888a609df70afc2b2865f0cc23c4453083a1069632345198a311472247c4968893066a3a3406b80dd147621f42d288bd0ff201b417a82dc9dcb3c4c77282bf1df6266c518882f15593bee2e585cf033a197c3308f351692323462a8a3315b23c5448f8ccb14ae15e417e808b1df6376279acf351e6227e417b834b18e6205c4a2873f07a60a845a14f358cc2197c0ce82bf191a28cc518891f199624b42bc881b06920b846ec8335008a0bf406d887f118e024278ac5a51e293cce46088a49e5f04ac1d3882b0a0e229c45688c3057e173c2e588a106a20b846ec804505fa01b2772caab1dca31cc4fc8f2f1e633c4456d4f2f9e2237f2772ca31155a0cac7888ee49e5b1bbc3fa4f2b96562ca45358a871e5331547888ace9e4f307c40c4f259bbe266a791c65d0f0e2af2790c5ef153d3c7e48d89f89e3b2bdc59085c916293c6e21b8007800e256a702c65d1c093c6615f899a9e2f31547888ac89e2b0c7c3fc4ef99df2037a789c80710122c7a788c81710363c3e1c48b7c9e1b0e9c6ed4f0b933628c2784c5c915413c1e62e8dd8918b047c06b80dd02aa23140484f0582aa221c4734f038e4e205a780c65d13353bfe54285ef15053bf658085c9163d3bee1a88b8298ab0e8462a89f89df3236c5b84ef795022a1c77ac5c915093bce63c85db171d3bc6778830505f6296a778ca6105fe29f2777ca3318ce1f9c776ca5d05fe29e2775ca9b1dd32a84773c5c9153d3b967718eba93f30d2c4fc4ee3900e201455b4ee1900e3aea76fcedf1dc22c4c2ff8b049dc317c42fa8b029dbf2cac58885ef163d08a611487209dbb18ac76dc62d00813b66288851b097d3b5e11a8e089dab14b42948b8e9da701fc1c182ec9da329741848a3e9d9f0c2400981f89d9b2cac2e68b1e9d971d4c0188ec988961a3a763c289051a063a762c1d50d653b0e11a8e5d0e3d3b0672e871c9d7f1bac3554ebd8a36121a75dca951d7337f44174eb78a5e004c24b4eb58a3e1e54759c03b0c613ac63da87bf0e393abe40187ff15893ab622284b89d5710f425c4ea98282027a753c6cf0db22cc2752ca5d060628fa751ca7315822a3c50b8b309d432c842e68b149d3f0a140204d119546280c53c4c939606173458249c3945e270c4098355181f2a1c2e68a84945f20044018ab694470aec50ec25b1437093c38f4a1980fa032a500c0091401285e1aa88030e52280c64a8812942b1c7412a875c941b1c7c34789c583162712502c6d90fc9280e0ce8bda940301dc4ffc2ef05da09740de49fd8b4227ee37787fa93f30afc17b819d05b527de2d089e98df61fea12ac71d04aa1c924f0c15306060f6a4e2c2510375270e55c85cd156d27060cd8bd4937f1af460749ab90ca34424a0c6b7192500a64a08028800f2504003489f9282227a01cc9ab007125f64d5897c91d326ac474489d9356227245dc9e91175229e4f488a6910f27a444348b9940a22e2441ca05110524a6502892891df281447748c9940a2322460ca051181226e502889a8ccf))) (q (q (ReplayFast.packedGroup 6 0xcac7578b2706aa0afc3f38a09140e24b460483350b7a20ba4e1cb1306aa0cac5938bb316423fdc74d89251456284c4e187e50e4e1ad436e8c9915c53a6e1aa8b2717662c845898ff71bb2064481e8a2518ce1f9435a86dd1d362b8a81ec3551eae2c9c5d98b13074e0ea419589c309d217645c688a916e2278c30187370db21d9c6d95033925a40ca7fbc5d315e90a6e7fb829b2007173454f4a0b9636308c5059002a0772be43b08afa9c8f17747234125824a012407050398256048405850378cba1af433e5035824e402a819c047067240be1388226a00b0afc1aa902f164e2fdc5128a1f123e24ac60482dd066a20b44178c5f01fa011c8028129115d2fde15f8355102613a45fb89a301fe042419a82dd2063247c497502f857e0d54816902f143e24ac6048335025220ba817c2bf06aa204c2748bf71416268c49780ff0669320e15f8355102613a481789a3020a04247288c830165268e2f48887134540be0cc8f57048a24740fc502d91160d545d982bf1026282c49788bb0212308c16e48bb89d20afc1aa85e9133e26944d188d900523d5c11f891b124a0ce450980e10fca000400186c7117624627e3c2bf1412281c639892d18123764199882d04923f1a815c5b9057e0d5481785b9057e0d5440985e117ee40ac816502f944a287c48f892b181237647ab82dd066a0ccc416882f0326011c13985fb180140b64178a331462247c4968dd9066a0ccc4508193201624140198226a05717e42fd82bf06aa204c2f08bf7171a22a45b889e3205620b45198a31123e24b48058334a0570afc1aa82730ed20ccc39b892f123e280a5fbc2bf17ed3cce799806ca0532bf417f90278fce0afc1aa8a09140e31cc4968c090bc60cd441785e10bf6402a11ec17b047a089a72fc3a1074e0ea415f8355204e1f9c5048a071422310c639892d181223542f188131bb20b742f0824900ba397c5c68887114222a44158b7111be24144f1876701c21cdc19c8197044d409e1aa87e71412281c5088c4318e630244db85e3102637642f082491fa140965b78812a04701142bc4fd1971a3f445b85021914e405c461800100d93fde7fb9018a03f0664170501d8a4a18fa80dc193044d3f462fc8c770bc23c16782863e9cbf0e9c1d482bf0bf217d431c88a716e2237c4658b8d047e0ce40708fd11cbd40662a98a9aa02f3e6c5b84fbd9f7a319c3f3855315f9405649188d5015d3ef62dc8fbd200724bc2f085e3074e0ea415f83551bb23d5c80581931152400c19c500787420e9c1d49006a02737647ab901183262e0a807c0490af1401e3f38a0918e63d5c5c68b710bf2401a806c1cd03e1402e15f8f5705ba221c02388df01c1401e51989b311c6401c5b8500998463df2803cc7702aa18fa802c2bf06aa1da43b68273164a2c8c19986e9125e24cc48f8a2b1bb2280c40981911b122c82801c90d044d400615f8a25143e247c4a7892b066a0ccc0c38227004606640708fff80c60b827fcc2bf06aa3ff462f8a331462247c4968fa11eae0cd42f28ff911b222827fec2bf06aa229c45688df1ffa204c2f285e711422fde7ab823f17ee246a7fec2bf144a287c48f892b1ff20cd27fdca6b057e0d5459382ff1d3228245038c43125a30244098333105a1c9c6e0c2231b8122167fc819311093fe615f8fa105ba018c0704ff785363fd62ee8aa09fe727644884ff188be3fb262cc60718b13fbe28385769fdb181c6668c9e9fd73c342bc4fe99c822a727f3c2ff057e0d545048c4318e624b44098f7d1bb23e8416e84e90326018c45088d9120a03847f2c22706713f8e17f8aa885370a6c53c4fe188662e3a7efc73f102d3f76546876115153f6e3758c869fb3198432f887e9faf19840e64fd58bea15e214dc29b15413f4e3a2868a85370a6c5554fd18092024a7e7c18d046d3c361d48f0c9e2f0b64695432d8fce28246398f571f4228444db8a071812201c16c83a9074e3bca14dcf17065a0a6c4038aac85370a6c5564fcd86963ea27e5c5ad1f5d3eee21885689de73eec0aa8ef283df0afc3f38a0918e60b7c03380631eae3e845038c09141e223c496882d105e17ec2fc8fc104da09cc13b81ef067607c407086dd11ba226c00b466b8ad22464330865d0cd607343b7829d03e13f26136827703e13f1e1398b8e916b266c2b4840b11690b663f38a07181220bc2fc85fb105a28246398fa1125a260c0cc8193033a0afc2ed8f7f11522dc44cd876d04e622d4205833305b215a27e2c40b13353f0e06983349f833dfc5b84fbf98ce24ba7dec92514261f9c5544fbb9efe238a14dca5d05360bdc7888a9685373c4414d85f51e0f156454e429b94ba0a6c7838a331d713ee6218867e9f6f16547964fb598123aea14dcf110536067475c85f5102e1d142ac8b069f672b447d6868a9f631d845694fad95a23dc437a876115a90a6e788829b07523eb214dc5b91472224c518892d14660a6c54b4faf8df61fd2720c31f1c812fee5fd88a09f5b28e44498fa5152d3eae2d68f2c8537247c7d082bf07420d2c1e98dd905ba0cd419982950536064c0318c009f53019c7468c7b05b93e9e115871e9f4b0d2c7d1c14d07a93e8615f83531f1701a416e4f17865a3c5c4038f8a9f3f04dc2014f9d802607da7afc68d0d1206247af4f9b91b6241c1138339008e03827ccc73d1f25) (ReplayFast.packedGroup 6 0x204c3b385e50bce414a841c72f0f4911661d383a906aa0afc17e8ee51ca22f6c16e9049134622940c9805d0a4e220c22c906aa0e7317c4168193025209cc44041ef83de41cc83d5081943e30244169001857e287c495833304e600e4453890d11be400283fc2fd1a3541f664a82dca0f7177454d50358bae3e6a196cbdb206a0cb26e2c76b08c2371464f50798002011c72f8226a0ef0a7439887a6a0eb1ad43fd507383de41c62a99002a0a71cc47944bfb8ed22fea816c8a9033a3f364f187369d3333244b248858dc61fea14dc2f91f9907be52e81ef05363a644428aaaa05716643fd5029863e27ea813c52f0ec21e92600c6ef190d221640382bf10be216c4428c01204e0e841a582f705420f4c4a389451286247c4968c0905ba37647ab8335105e20b462f80fd032604a42f88769202d409e564901f8b922b32600cafb0b922c62442c5b9180228cc5188a39125a224c4429027152d27ee2d689faa00b103c2354885923e201c15f8afb15aa0e841a582f71f4a0f4c6ec833506663d5c14a8884980316e440382bf154e3ae42fd8a9707420d2c17b82a1105a0f4c3b48947128a247c4968f5705ba376419a8333008e03f40c98c009d73201c75c4e998aa63a645554ee585fa34bc7ab8b8c9d3315940f7829b10be216c74c9005146628c451c891f11263b9480f902787423cee1a58f3aa03f217c54b4ee5925a201c15f8ad507420d2c17b83d507a60b746ec833506663d5c0a88295008e3b92802c807200a0e847b5882ea00b0a6c0f7885f100e0cac56685f11d753fee1d0882e9d330a6c0f7885f1d3228e44499069152d3f1e0a58b8e9f7b130434484bd09e63a6e287854c9d330bf442d885f1bfa201c15f882f105a317c2f885fb159a2c641a5906920a61da44a388a7123e237c69782dd00ba038219dc0470675397e15f8351203d07be0f78aa894171cf434449c390fe41220f7c1ef100e282c53582ff138616e472f8af51d323fec1d483a71fcd270e40389c31d35397e2b282ff100e16e480283a92059282e7768c1d03de282c72f85cd14d1397e40385b91cbe20bc62f85fb0fce201c2f183551412310c40985e11f8d282e0f785dd100e282c7de85cd20513ef64038e470bba3ef2505c1ef100e41c42f8902b1416409a815c5e30aca201c7de902aa0e31594403882f1f7a1734505506f8d1e41b64e287229ddf271434541ef83de3bbc5544ee583263b92835cb8d11422dc443e8767098a142a834c3a11d1b0d2c7464f6386963d8a833c52f020a18fa0f7c1ef1541416e11183329f1302c402e80929a670d2469941ef83de2aa2263c4c70b7d3dee4cc85be83df07bc5554e4f802612520f7ca5d03de3dec14d82ff20b63e2414d8f7b1c9d41960aa9063914e239a830c4e10c7d416e82d8e4ea08f1b740099046a0b70bfc6c58a0918e634bc4e49009100e20ac41787970db21d9c43b855320b5417e045887f1336103c2bb505d89861c7282dd049171a172c27284db09d23e3460f866b1629415e60f866a8103043c02880809f131b643f28a09142231cc4db8f7d100e20ac3b3882f07420e9c1d48f889c9f201c727882e9f13229c45a88e71f11414e15f834b1d1a0cd44968944a037154c2a88edea01b2a5c4318aa6a00f2df440e4f7b83de17c479bc553153d3c5e001846e9c9f2a9c4318dfc916b0afc727432da0360ce20f7c1ef15410b663728c86849b0afc16e83350666018c0948f3683df0a6c12681ef05b229a42e48a6485b3201c41783a110560b6417e832d15fe2bf45798ac91b16218c8048a0915f631cc3b38d2f1ef64122196c5c91636177c2ed88b485b3201c41783a110560b6457f8afd15e62b2417f886315f61b643b387e5209228246398f7d0b9e3dea16cc807105e17242ef85db16360bfc62a8c67200d07be2f885f914d22bcc58d82d903dd093614d8f1714ba201c41783a1074e0ea4415832d05fa093457f8afd1592362c804886314122bec4e48c730db21d9c6978b71171a136c27484e5183e19ac7c68af68cd71d1440e424d85fa201c41783a1074e0ea441585b9057e177c2ed8067116a2d1456b8863167e1d9c3b08b71116200e446d8f7f11ee27ac1a88199053a3d5c490891b1246223c4958c190cd60ce412680e10f320004806466b8ebe088c38f87450cd62cc245ac06705fa201c41783a707520afc6c590091412260c63982df033a064c82988a9193e22d2196c807105e0e841d383a910560afc1968aff15fa2b2417f886315f61b643b387e5114e282450888e718e626dc7be8f891c9f0d4c7274f8982aa3b5431f432d8bbe2aa4403882f07420e9c1d4900906593c5e52e85f51e2e415c7c4505989d22e3282bc5f505b215645864f17953616e455485f903df40247bf904903dd0b662fc85fb20a60e9c16c41ef85fe31545048c73100e3c5c0f7505583260b7a697c2bf06a634ba7e6c2bf1f990b6603382fd100e0afc6c58a0918e60b6416f5053a0123f02828c1c3141e2764350504f86723bce111871e865b315450889b71de507be17f8807065a07ba826c2ff0fce242c7d0500985fe40226ffc8071bfd412e1ab8813047e0cca44ac769112941261d483a716e1411e63b8507092d411639a89c0a0870ccc19b82c701c141062758548a07f221c473811f02a940f68018aa085370a6c5504e9b9626)) (q (ReplayFast.packedGroup 6 0x201c4988a331462319c4968a0515fa179c4cec5e5065924c6403882b0ece0e9c1d48bdb03263d5c8248931131e28245028feb15f924c615f835505ba24b445a8f9a88b30d5440382bf123624944958c09145620bc4158813215e1d7c3b387270e5e3ca407f904e88230d5440382bf0c6a0cac16e805b0aa610444178a331462319c621892d140a204c19983351d462c6c45a85d70e4e088c06e85712026253c2aa844b0cc61c8c38f8b390f121362208c2bf06aa0b7402d8bdb03263d5c2b28807065610445198a31146a319c5028ea3163622d42eb85711142221c224890511862bac819845900d910461d38bdb03263d5c15f835505ba159450b880710561d843b390bd2162412445f8907044e436419c892f1262253c4ce8667082216fa86cc0dd01ae01b2858cbdb03263d5c15f835505ba22d485850bd900e20ac3b38bdb03263d5c15f835505ba394485882bf1ca21d9c7ab85d71e5142c61d383a9100e2c6c5029049141224b47cd50a385fe201c36e87e5140e332460485771056118c22f90a286a70d4c52e501785320f4a68dc2f91a353efe42e85710cb6195428884f10fea12b42a5435386a6201c15f908d217a3efc80b8b4115b20e841a582f72161405e2f682bf0656217455390d90b5616742c885a721ba405c5658af114920d2c17b90b918f641fa86ec817103637c4130838f022204542e386570a1a152a85cc3a12171436642e832b0bda436286dc2f50ff1405e40382bf0c12181c2ff8acd07420d2c17b90b9128e25144a1891f125a30246ec82dd1eae0cd47b1819301fa405a86cc655102e206c08a8261071d435e43590d582d61952869c80716e241246d350c380ce3eea45bc8b70c1542f685e90c2a1a3004c03382fd057e2614468891f129e15a405782df1a5e3d5c216840b01164042867c41b0a2a1202861d0c3154d432e32a865b0a22152a861ca9721830bdc86550bd86a642347dfcfbf1555305e60b85689f7f21ac7884353900e0afc1a98a7514e629c485e8a611de20e841a58c1d105e3d8c4168c5f0ebe1d8453790c114da1d14777871f14c6088c36b83331f7e1f92860c34b057e2d8c5048c73125a34ac1998335032e067c86450bd86a642f453a50bf92f214c285ed08d217721947884fb58c36185c020435386a642f48608807057e3ed2858d0bb21713df65d489109ec7201c1d38f5b8ed220b2625c759189531764b68922945b047c0ac435386a6423485e90c1145a2d0456c8f7d0742318c85c4a2da18228b485890bf1bfa3d6a516d0c1145a2cfc8658ad6945b43044038a2d219628145038c0910561d7c3b08ad31dde31745684a2da182201c56a83a1145a20bc5198a39123e3d8a85ec3531e222aaa859c53120e700a44bf4bed88661cac7c649ab97da0e244d54c5d98ba2eca1a9c807057e42341a990b321823ed67da907321862b5c1d090bca187281450988931bfa430a866c5d1171943260948880a0e7430440382bf167e2b5457483a106961b743f28a09140e31cc4968c091eae41cc6954fb5a182201c19590c921962b5c5028fb5140d432e40383a121723d0441750c9900e2cfc56a8ae90dba28b2863c4d10a95431663b8505092d15d669780131eae201c3048607218a20b43b488a716e2239c77281590a5615d405850c590523ca429587a509ce3e521a9d08d06a642cc43890b11bfa430485f8f5b924a31cc50989451eb5430617f82f715ad42fe8588dfd100e43043af8761217e284c44990c3a1722a5a860c82d146628e463388931eb728147ad50bf940a2b5c59c89f91dde2cc285ecf5b069642ee4a389451286247c4968c091eae3764839c33520e60cca85cc34b1eb142d64fc8b14a163201c15f8635167e2b5417f83a1069642d485887e51412281c5098c73125a302444982dd066a0ccc62f882d07aa0404094827320c542c659f8ad5074242c285acb3f05fe2b541a58bb3165e0afc85a87e5141231cc16e907f00b62bec85bc59b19bd42d659f90b198aa2cfc17f8a09142631cc7b1c8931ec53f5e0c0822686a7201c1a9882f146628e448f8c6711263df44328f5b05fe1f9417f86d91ec53d6e56b834b1eb53d8e59f8f6315a90d4e1d083531466319c7be886515ae3bc45028ad49efb2d145a082ff14090d4e1d083a70752122440382bf10561d7c8598ad915ae3bc456a86d90ec21d9c3f28ad3209222c45048a0f1dde226c47b89c918e6223c5688f7d033a2ecc1a98f2921621cac00b867b1fae07d2859c865155542c60ce872b05be19ec02e8fd89b4f1da414b8da69f8f14bc2f0863f0bc63f1a857c357215b1cc44094d71991e1ca46b88bd4a15709b413b81f6a15322b4458891311ee42947a950a78492204a852c2a7048a0d5c40950a3874e0ea468c4da79b4e20b2850c30302a60f6284fc72d0f4d427633281c50d393bbe3a286e51dde1c7a84dc41709da113a84cc955171a066c701508da11a29e284bc4630925425644d88a49d333a6424950938a5a139c3d2509188b615da847c26b03ed42360f78aaca0c7418c0ab508b830e089a844c91f05b907be0f78aa0a10f0ea41d388ad12f217942f38f2920ee1cc414e86db0a621ea27ffc19d1ffe3f627f5c2bf06aa41fc2f285e71e52397c0318feaa10b16b44f4432d915224341aa82bf0659414e1aa8807123624946048a2b1056) (ReplayFast.packedGroup 6 0x2f6c16e8193008e089c019900b1106174c578909115b906060c082fd148e29243338a4483030afc1aa8181144a287c48f8c09153641fc22c8a488303201c1aa88130e5e42bc50b818103ca174c3cc41eb91ae265a0f2c807148e2b744528f290db6004c4ab87670a4e20ac609843883c70d5440382bf14a62bec5858ae905fa41fc03390d10026248448d892312322894519888f19923064417882b0aee15a41d483a707421a5c283848d215101861aa8807057e18d455390c100c220bc5198a31146a261448f89d7188624b44fa8813215e0ccc19a87270e5e1ca407f888711522e3445081e311be24344bd81e50ba607ac0f9822700661da4137894f01c2000c031890f0d861a848698531091615a20f9c187129d07ae01a803720f203820f2d0c101fe22844eb8807057e18d426289a30d861d8484e81e483c7247c15f835505ba2f6c0c9819101fe23fc31a888711522e34461890d12f6089c01980370ed20a5c137900b0ba643640f186b50f5607dc009853083c71a2c3fa886b15a1018655381e300c2201c50f8c0910561d9c15f8355144a247c4e583a707522dc40f5819d0d9e1ca47ff867a83d7078c4038a1f181220ac3b0832d21821312030c807143e302441587670ec20cb417e83a7075243041aa84c50e5228944e586cf033a19ec32f8f8d123e0afc1708a1f129a24ac51389f516e2018445f897321b21394263406193961b3c0ce867b0cbe19847c6891f057e0b8447f8b71116225547ec88f700c207348108027053a10d43d6849103e5078e19682f5074e43041aa8807057e204c857872f0e52078c2ec8931115222843b3890d105641d42628a331462275c496909d044e0ce40f2c0dd10fa198c4a741e3900e0d5440987290e5e42bc19683a7075207ac2f38f9b20a6221c45488df121a201c3b3882b146a27d4518892d1466275c17a90c1057e41d4262909d044e0ce4070806305c2078c0f286a109fa1eaa0f5d0c105ea201c15f86351346042407f9075098a1d844158a331462247c4eb892d05c2427419c81eb1101131617e82f5098a3dd20f5c1e503c607ac17a90c1100e1d9c4158a33146a275c4fa87ab09fa1a8486d84c58ff621ac7b8432d874e0ea41aa8807057e0cb45128a1f123e24ac6048bdb05ba3d5c41581930ece2dc44838227067203f481a8b8c865b201c1aa88130e5e42bc1d382bf03023ca444388a511521d9c46188f7121a20ac5198a31146a23fc48f8ccb125a2f6c16e832d032640cc2e9888300da13144a7840f0cc6142c0e687a10f4607dc052857b11772a6c45cc55115391e661aa8807102642bc0c0872f074e3e6c8298767065a3e0c4154181874e0ea440382bf116a03fc490891b111e24ac604833910561d9c3ce87991102064c0c081f088230d4c45d8410844b42041aa8807057e204c85785e70bca1ca444388a5171a237c5b88f63146628c4665894f125a0ccc19a822501c20494001857b08c622e264acc951fd5397e302860306aa201c15f90af0b7a175c2ec8335171a24cc5b88a391ec5371e1aa8807057e3fe48058f871ec5369e1aa8807057e24ac60483351ec6317c0948ffc917742f445d8aa897f71ca43d248bb86aa201c15f82ff140a28245038c4318e624b46048813215e0b6c7b188b50e5e064c45d833317f620b245dc8b5057e0d5440388a1065a24142de8fe488472824621880706aa204c2748c7305fe22d44968bb307520e9c79486031fce22ea208c35306aa201c15f908d0c6a104485e906b084620bc5198a3111fe247c6658c67188624b440990af06660cd4393872f01fe2e3445088c711b2369c17e8a550b262c348278991824a15e2211d06b08460bf452a85a90b26167c5758b0d15fa199e22c8a331462332c621857708be3faa22cd053100e20ac3b38e5f1fd6018c5128f0d1321108e8358355100e0afc22c8bdb05ba064c333859b0b16167c5758b0d14aa1b6c00984230ece149c22f882b1826125a211c3a70752201c82484231161199e1aa82bf15fa199c83f8b0d0b262952211c3550b36167c5758a550db6017477288830e5e14ac21188131b8e3e52835c80705fe281422c8a07181220bc835882aa17b0d544038b3f05fe2ecc62a90091412310c6398813116a42c62748fcd91523f327f1c3a70752201c62a8ea38ba63f9a208c35306aa201c15f908d0c6a2a9c20890b1105e28cc51888ff123e319c621892d102642bc19983350e4e1cbc7f18da781fe0afc1aa880706562f6c16e8a050322064c7518b8d1142221c4bd890511861a2c11386b5006600dc14b8da704de402c29881f70ba6004c86c50b19fc60e9c1aa880708b23d5c8588a331462319c621892d140a204c58688b50e5e0cb42e9855115f942c622c880710562aa4835c7671eae0d544038a051412310c40988b50e5e3ca2208d08d06a61044553504f9996036c06e894f0122061c2bf840f10f93fae40390af1f35397e72f8f9b8bce179479444119fc61042498c5d70bb23ca2208c355100e0afc22c8f570822199c4178a331462332c633892d140a0cd457e85e70bca174c450857911b20492333c9310cce28cc6338f9a8ccf2f6c0c98f57142e199c7cdca050ba62bf2333c80710561d9c82489070ec20e9c1d482bf06aa0b745048a0f1886266c4098667081e22d42eb879b206641aa498c3a71eae)))) (q (q (ReplayFast.packedGroup 6 0x201c6ad8a0920124134639892d091931767f184c69323222c3e3d08d08b221b42a38355100e204c393865b02d6007450b4799898e0d5422c8797211a1e643e381f518ba167c57e82ff1321317652a8a4f17670bfc5d941f586aa0e841d3863505fa26442cd858b03ea280c7ab8b3115ca2c1c4ce8c548f8f1e5c31a87c715362aa42cf859b0b1631548048a451492267621190a28f8f201c15f863505fa317457e8c552012108c5048a07133a31cc6648c090b1e2f6c4158af103261f1a62ec6350b362564554497d8eea1ab24acc2fd0cd20d543cb880718aa40245048a0f140e310c639896b1812204c6978bdb0e4e13a40c88f931102004c36e8959105643141aa8c551412310c403881309d2402479449598dba004c823873713c625644be8535087122064038ae71e52060464f47999bfa1164846886d098e0d541cd879911022a8c62e8bb3155122068468459098e0d541d083a70f2e0bf44c88881190607d617e8355100e0afc490891b124a223c4958a2b1426204c2748c9515d62cc4009819d0daa1cd40fa81f9214a244c48a8905171a03fc7eb8338992b0d545d98d5b15c9320e1aa82fd132218d45018f5716622b946ad84230aa2428c583499195fa2ecc57b48818a8e21b4328865b02d2058c2a985510c66147c28b8ec08f331164846886d098e0e6c4c88a9b11022a6462e8aa91ab62824639879898bb0bd417f840102d629523ccc39b0f3221b43cb8bdb0322154c2a8868b182605ac20187cb0cb5304e52a8a4b149217fc85148818a8e21b4440801d02d6196a4c8c991124a284c62a8aa897ef14fc67a4bf18d8e1f9250bc86d0a8e1bdc25f865b0fae1f3428e816313870abc0204991a11a116417e84c706aa0e6c15f86351ca22f6c7ab82dd0322064c02e8991133a154c3cc8f93133a0bf41aa88070aa21a2c35a89c3143e281c40987e509d22bac59c8b0d1fe23ca24e1c2fd100e0afc6648c091232285c0098bf713862fc25fbc807161a2c243f28663084621fc64f9048938717fc2bb845b08be270a5f8c2fd100e2c6c6d68c82942f2b845738adf0cc62f844e1499d85fa201c57e8add0dba004c3f38a09141e281c2118c4312d630244158c83208e24c24c8c6f71975131e22c908d098e2aac6fe88671e2125362258d8e926717fc583490f8a8a196a3ccc86d0ea605a43cc44c7874211642638b450eae2b5a263c459211a0bfc1d084c71766243c55544c78692131a487c861102e1d5c3a78ad0898f131c55548cb856a1f4a440c54717e11f1e40385790aee417c28390488f33100c3e3865a8ccf05ac20044c790c2206a22cc06114b9104611e833286a7019c6c5832d92160b72137c76708be3662112c6cb14d907ce0bf81a283cf1b5c3f141e38af235743f3406186a6423431a841100c22a9c0f181f30b5616742c885a7057e0d5440381e705fa291c5248a45065a18242ff822483cf079c1aa82bf1196174c2f285e7123641fc52486091b8d079e0f388810f3107ce26382f505ee0bf43338355100e0afc0f9819d0d9e1ca44098a25143e272c48f892b181219ec19a8f6318be04a47ff8b7083e7131c17a82f705fa199c1aa8807057e07cc50f892b18120cd44168c5f025216f480041f3898e0bdc17a82fd0cce0d5440382bf0c6a42bc72f85e50bce221c0148b8d1142237c4bf84590c12181c5b88769052e3d8c5198a31146a275c4a7892d13ea0ccc19a81f304de0384001890f0d861eac35084630a61116622c8a968ccf0d5440382bf0c6a22045188f63105a317c333819d0d9e1ca44098a25143e272c48f892b0cf60b841998335030e197c094804716e5199e51f8667153522061aa8807057e310c4968813215e397c19a872f0f4303fc4d1466783ca3eb43fd44c7898e0d5440382bf0f42199c26388cb1286246c85c88809197174c6d34881898e179c4038a170bca0d5440987270ba60afc83f8bdb0322371c40381290c120cd44998a39105a11647d947a1900e00d401b86031ff11e664a290b88aeb06446c444c786aa201c15f8635098e15d4333ca25143e247c4958c0917b63d5c19983351ec6064c8644575900e397c5fb44c7900e180c62f8cd717ed078e553806106aa0afc31a882903c616ac2ce85910b4e131c17e8a47065a3fac51389f5210d131e15f83550742079c1968c95098d142e03380ae898f3d5c7cd432d8c0e141427f8d0b14921b6c009907f18ba125a0f3c807148e2bc456e85ff0db6004c6418a25144e287c468891f12d227d4604857483c7018455381e703c60cb2262c06311050cb61d38807065a289450f892b123e3d5c7d0848d8ba62672196cfeb0ba6181c0f6cf07153d079e03081e703c70bf451f85ed03c5079e030882907420e9c1d48aa706aa201c15f863515360cb45128a1f123e30245ed82dd0aa62a7c30185ff209222b445388e1119612347728e510e5e05640f381ec891b37fc22cca3f10d63fa20f6c8d11f11079e0f681e71c190cb654d83a706aa201c15f8635102642bc3978181116a03fc48d892b067222e43039049120e089c0c3891883cb21ac78a41e3a1ae37f20c0c9a30c063ca2030c355100e0afc03085ab0b3a16442d381e3030220bc5198a31123e332c621892d102642bc19983350e5e03fc44388df03ca0bf45238a490ba626420f2c2bf06aa03fc454890d114a) (q (ReplayFast.packedGroup 6 0x1ecc32b49878daa10c44c38c16a257169c3fa512986b6067c171512788c644962f7857689bb137426451238d7a118c2188e4ea227004c889512186960afc4df511f8c0a20ba032c36700ca0b8a88ec607193d446e146883e982f067460b87dd17ad4466213865f0cf9445e2ff8578a22b054c056511388ba1252888c3a3221f0e945c7510d900a17fc417510b8bde15e2884c8530fed441e42f87f6a20b147c38e51038f1a189c42251018242048c41750ff908a1ed44204e0d85420d7c70650fd9006204a87dc2c3133543e60b18652a1eb09d487a50f7830605e416d50f584d20f4a879c4fd0a691e8e3d183daa1e30dec1784c7f90ce31fa877c2a121db14bc3d54f5586b63d52875c35b05b643a612083d2809b018c02650e786b60b72872c8ef0345438e282869aa1c308cc39250df851e0f1286ec23307760d1a86dc35f07a540460cc90109f170d747c54c638fce318c1ea4c958c0e325286ccd5d1a39435e37887faa1a720bc62f88b6a1a317cc80e50c98e060c8a862c7f90fea1bf419150c190d21c043fe4c17833a305a83ed07d102531de63b8530a17b1ccc2728f8ca15b0d9485650b99aba15ea33ac9510fbe266c60c8925141215a416f86750fd124d6443893498bb16ac62e50a992c211aa852c31f17a50da6443893506d1428e48c8a06a1330dbc19f508785060aea7d2c39f1f49420640383a91ca50d4e180835299371d9c64d50798ece181c419507587b2040c1e9506b909620f282fc10b20a704141ea504f8ece17e4415426f8c0e09ba826c613108140d6432881aa0670d5451050219b22204a80ac2330e3d367e4038d9ea017159c16f4fdb8eea3f6a804c16b08094006369819d1a9335243f24fff8112051c0634c7590d631d27fec65f0cc221f260bc431182e0b7a7fcc3210ff13fc615081f09fd71ffc3b08e0c9fd3118c00986b500ce248448d892312d6332446a84971a3a341429185ed028e3f9e32b87ed0ca53f9680a82de9fc71cfc38e4e9b897a3a6c2604fd78dde12027dfc43308562e0a770c5f51dc13ece3a4874700613eb618c8f9b80fa0bb27c4c34905e13e1e6da869e995732ac24b4f83883a143c2434f7d88ca119c5b94f7587160e34018498980ce26242b44f57882a121a786c5470cb53b961a08253068d3aa63d28ea398061f9273ac1b70d15397e15086d90f5539461af82f7033a362227dc6cf0e520a845188a35188627d427d87ac9b8f38044f8c9c913e136b6298909912f5053e1b1814f07b513ee394881306c20d8c1a78da709c200d427d84fd0a0213fc4d188a11c0223644f989f1199626642df80df009215fa6d3c81306c60d846ccc4e1216536264e5891f0cf635c63ee82da9ab720c46bf8e009a17205c40d82611a1600c427986510cb60fb4697c13702d9342e08a81171f7d33d62188f7d0cf132ee0db8c558e921d1c17582ef1827045c0184bb38cc20b044a74b81832e2e0250bc3650e6a204a4e9c6610582266a245c7ff0e52197435b8761142e20b4415812f13a6122c34d8cc513aa275c27289c9188627cc5ea88130f4a042c12388a118ee22b2245c7610ffe285c41689d310561adc32e8729091627cc4f889cb18862f5433c881309ca042c123888089171ffc3b08a1710561414245882d13a604bc35b87290f4a22b44bc84e10c6e14c250bc7610d6e19743ff8729146628c451a89cb13ae310c4fa8bd50cf2323c6b888130f4e091c0bc84e504d2042c5c688a9122a23c41518e970341122e3b086b70cba1ffc394848b105628cc51a89cb13ea39d433c448b89161d8435b865d0ffe1ca44f989f113de272c6218c0917aa19e4409882d048e10bc08589d311032e34440448b8ec21adc32e87ff0e521e943d3852b091619e44e38ba91812289c416881313a6220408582431719274e3b086b70e5209d41358c8f13a61e9a4cec3111969264642c8e5692b304e404d48818a0a1f1e0978b708f33116c2bd44c780ba123616182dc88471bfc00d84bc83eb1b4c3f24181898e11643cb908d0f3212342118aa91fc607d40c04423865620341c8886d15520e9c1d48797100e31542118ea30303315480486350f8e06042c9859f15e2267456e41818f8e31545048c43100e0d5440984e918e60bfc45a90090c6a291c522858b0302428c52447c78b52166c5234423900e0d5462a8a091886204c39382bf140e302480482ff0c6a0d4c4ac85470dee1f343af842310551236263835517662a8c55484c70f321f1c24682ff065620344c883908f8f0bfc50b8459211a131c3cc87c700422a6c4408a2518ce304a62ec16b01a1220617f832b101a0e4444089251426304e6ad8a989103201c1aa881309d21c9c17f886d0f2e0afc31a8bdb1eae0b7445a819100b63e4c2a985510aae1a2c35a87e5140e30244408c1302d6195475480c88f8f0cac406839106aa0afc3e38a25123e0b7402d8cdf1535285e22c908d0656131c4068799072221b41aa83a1074e0ea415f863501420bf400e8c5d06a6019c83f891b1246249466488d51456285c2e985e715d62c6c682814702b2195447085ed0c1e22b45868c9588be15da62ecc5d1551320e3018c9e98bb1164846832b098e20343cc83910c6a2564050801d05fa222c50bc35508b2201c84688130e4e285a5d9cbb315511e663cc8c5d1551123654c82ff074e) (ReplayFast.packedGroup 6 0xc744349136a5a7145420d84d8a5a31bc435652cf83563b1a966c793108949fe09c927ea59719543e18652a593197469152c78dc21ab2962c6d10862124a961c6e50d594b060768344a4c71c1493152bf803646da95ec86d23594aee1b0829f07a54ae60b58658a56f12dc25d92b5803616ca959c61d0f0620f2958c7050fad4abe1dc8ddca55b050c32b52ab8e4e148c3e652a9864239ba953c50d20814a9604a800ea547058c02052a18a96194294fc9f50f4d4a768468a7aa537122c5465299849e0ae2323c64702d239743e95297829a3b5294acd9f19ae4792949c1d104394a4628d8c80a51f0614113457f8c1220bc095857ea51b479466b8ffaa517151c2d38650a51310c423186bb19894a1e55d819d14bd34466888a5ca50b0bdc52e5283827e0efa940cabf0e522aea93fc05501e9368e36684311b4549f635d86b715d1374632e8dd09c8f391c57a85d3162549ee4b48492a22b1434275854c82e7019c17c911482e305c40b981130036033293cc2230e4949de31592758f1a20f2939c78f107d3a6635b8463086214bc74c8d1ca4e3121c937c4bd097e13c4229526d8536295a935c281043d49a6428883ca4cf108425e526580360882931c01b043d460e1468040982f0d7c60b418185960602030c1df00c13b861e48ee088b3208422c41ef859607ba7e8c7ff1fa1305e1b391828303077c0c040619042018236ac6d5182d11661658458a097200c82541ef904207ba800c2ff20013fee4038ffaa2430bdc8904f5585ee3d524a6c75112992fb63678beca15f200c85749c18d7a2702767c6dd1d9d48fe401923ea08b1af48224c83900a320a930c7870d65422e11f908a9f9f0a147e752098a2a48228aac18b22a9256602a8958a4bf12f428784c099a33344020525d96923f54587525b83761a3a92cc7d91055495e00481b11bd9495620c85510899494e63381e6a4a317d4231849317462592698c14d1a61493e42f8816a49b017416f52039eb6480a20fc41f09b1492e3b28fc0a4932e343e35033900640ca923c80306aa41f2922c5f9193d490e03e9241862a0bba91fc355102548f60db830f05d548ee0c481d6926b062c0de436d926a0db263ecc7d097148e602d82f2a46f08d438f523580fa0bc2919c009010d48c618a85a300fa39ba71dc01500c638ea917c77710ae0ed441f522d83961a7a915c009031237b2914c66102f219ea4f6c9ed0ee5489e3b68e9504ea485a912c5712447155422752219c82026a90fc6d500260c0c0a982a10a5e18fc4d989b511fe25a44fa81f91f2a19dc69f521d848a092c1ed521b84860a9280ec5f92039486644c8016a42f197434e52158692484e0c882eaa4230c140fa520f8e5a2282906c73f1039482e110821f031206fa904c41b0905481e42d8fdea40b3dfc44c52038ed21eaa900c59f1af547fe13b8b70a3fb17fc68e51fb8bb2175c5c651f9905e47de0958578a3eb1d7c1cd8e94a2d30a648b451f38e620a7c3d351f18dc61fda8f7c3610e6228828f6c06705c547ae04686090af13fbe2848fee98b333246048c58a3d306c417851e78db6331e0098303198d33862108ce0a3cb200c1a78812a3c713fc28487a4a3c306445ea51df85420f6a8eec8e102ad476e36c8d58a3b31b4421891ce8f471e8c31f51d784923db28eac24507a5474e425881aa3a31c9c3ce881d06920f4a8e7c7e3176a19f28e6c73f1a69472e0798344a39331cc1b3810905c5471e86c87e2a38b41cc29951c392f614ca8e0c34905c546fe3608d40a37b359c4165055858241528ddccc9192946e62108688a36f033c068804f013d46d625f8f57098146ce01c91b191f2072a8d7c34f152946b615b87cea3570dec19f51a99472224c1e951a78016020a8d2c2350e45467e17782eb022e467a8d1c2eb06f30ddc1bc8030a3430bbc175868b0d1a045c27a919f84c200c28cec6b5233732ec34549ed911227b28ccc5f5105615dc283846aa32f08cc19f828f0e3d46560a180409eb709ac7ad4c118de230428c9c317063200728c8c6710e6d463e00e84ba940b0a845028c030f4d3be62df812701fe3be28c6c81b102e0dfc636518b96fa0e3440d51899396247c6b8867ca30f151c2cd8650a30b074c3564d398e6634e28c1c35506ca0eac49c88a0a30311d4358517f909a322c8bc917d808218b48bdc3b9108145e64268793076e20fa8bbc863056e1f5a8bac82d18be44041368b70a2e7151c436865aa2e319c46b8516f80ee01fc07b4f8389823e0c25e516d80a602125c4c431171145ae17780531bd945a614f8b8ea25f067c8975167881215da8b2c81d06920f6a8b1c06702a644a40598f7f113200628b0c4f5089d457e40285ff1055457642f8f10a2b713b426c5159822203d28abcc6716b9455612882368f8f13fc3e3515385da0bc418b81bca2a318241d28832a29f212c40b4b81886610ac5c0514b8cba45148a19149229545362bd85050af1450e5ea89c12285452e7b28b7103e209145c65149838e3f2434e5147811a15e409180aca28b066c8a1c195170545062b4819d227e10ac16f82e30fba0b0c085867b1106092c452513f832e0b0416f513d8e0244aa89dc5a71e59337666e8568a273019c4c351378e061ff289ac70317b944ce3c59014a2631e1c41f50f380263e548798494a25f285c1b28c2ea25b))) (q (q (ReplayFast.packedGroup 6 0x1152a1bc02d005e0e52a1ac49f082a1142a15c35f144129562a98a54a7e30a845684a55a7e2003452a942b0d0a2edca19804101e2050c2e384d1046a113438f86e50dee1e52a19c28b284b08bc0c75421a6ae1f929edca6724222b2a52ad3f1284a12b424f84b3095e108435a942b0d0a1b9437f84470df61bdca10942d00824f6c0a1942d008204ec09a813f0736162452a87950e3e08ac01883c1282e502ca1893e3146626146339433211a503c5605433979a0bac08c82f500b61fac2b48afca8633abc4038ac2a7c720bc41693fd0ec24ffa52ad42d008204d409f83b903b6063c115871b006220f443c881d1eea0d2408b8a7901924f8c4c18c7328622bf46968a54a863377c77882dd147e019c54d542f95822acc1a98a40a85b0a3c143871ea8574fc41c9942300820a3c38e542990da1f4aa13d1e515b550960068451089a1a142769421a842508e0a1813b0b8d50860208c81050e063aa0fc10f01e934ee5888b3d1a762bba9f8c55327e132be15f8caea7e313549f8541d94de2af45698f3b1515506e66e87e2a8332c8c55e8ad315163a345285415957e2b545468b250536294a9f8d3f1007e00f4a0a83c6a82f307c40e5415a7e200f400680090c4e504407a802d089a127c256878d0a41504e9f38af6a823189c2e3540f9dda1f927cdc3111f35503677887eaa8174fd45a454098fc62ce2a02d4051675501e15c88730fa5501659185dd15f1500e18b934ca8032d2458785f516514fa69f48b06a7ff2c8c2fa8b08a7fb2d0c58585f516494fee7a0934ea7f32cdc2318ae8a7ef076c0c753f596564fce2ee8b00a7e313548d253ef961a17d459353ed99ce20ba9f5c81d102e0dd443b53e98bea2c829f3c5dd16414f9617582f1062a020a9f1ca0927c31f8c55453df8bba2b3a9eec37f00614f6e30a81350ca54f6625593d789e211329eac4e113454f4e3128040a7a300c49e7c4d11d814f3638f87411cba4b061bc92c0a7970a2c1e253c98272015404f53c79676174c58b53c588c6124c4b68950a78700b40178396a78303447478020a77f21b495c4bf58d722fd490b53bd836e0c3c17953bb860231c2487c86d121d4ee6278865aa76f0adc376821ea76b1f4c3e6827d049e1be415c536180622f349b053b383524a4a67cc54719f14ec637c919aa75f0b1c48c538b83a24e2a9d6c6ab0d661b9c0eb53ab8f0e321a9d4c1ab17913a8e36b830505423a8a9d3c1b305e54e9604c8040875f24fc1d75297a52e0f62751cea31a7d3cd637386ac81af035c79a53a3860a3d629d0c43111754e7e1c984baa73b212465b539b8052279439d53998e4e45929cbc61d20d54e561558216a7270a6c52853078f224c1a9c8c5d315b14e3e1af83d4a71b460c358538b8dce1ac223ec47d0d654e262a5865aa70f0a043e94bbd8a3e050c5de53858f1201029c1c7d50f9a096c15c538191de22929bfc4d725b54df623f8040a6f704540b64093808a024a9bcc6d914dd4dde00e84be84af087c10e825705794dd63c68844a6e704549b8c54b0ca531ae01581bc815f0c2400987eb18d602ba9b7c25705754db62878480a6d706c417753698f221e4c0205367804216bc066464d80420334063864d0b5d4d9615687d0a6c70ee441f50b9a1721f8a9b0c07905d941661af87ff128e289451990db07aa3a5c1229175020a41629afc72526bb09547e7535b8ac2003a63dc3d318f60b6a6f0c8691bc10df61be8e5aa6b3212c72b5357947e0c1c54b4d2f8cb634bc32853558db23aa2883c6ef220d4d4e0d5868ca6a32c2c3b08b08a69f0a84850534d83520baa65bc81b196e205a797c6ad1e5e1ac29a5c7271a8147ee0d8868e926320245048a07188630248fd89310ece180c4154931a15e24c28fdca0718123d8c5048c43215e20244178c5f0c0a47ec5b853498a3e187c3c78040a68f007425c5345846201029a1c1430c3a37729a0c84d1e214cfe35986ad0dca120299ec793107d3b2699e838b071a3b2299ed3332677312c40e5339846a0d1a99bc7c90ca94cd61a2813b01ed4cce03f82f0a6630dcc1b88030a65f1a3c225932d97362072995c81b102e0dfc6254ec98062312c7645329978a1c7c5ce826109de1d72993c4210ae14c9611a800ea64721248c6432585d60c94178532190c2463298fca67060a2b2a98ec5ff1b714c6e2318d62a63320b462f8d18a3ab092c8ea50e9848e43a298bc7790ef6010298ac77900814c4e9898a6d0d8e2cb2989c6b90da629ba988cb330da629d2987d0a30fcd4c3616d82df0cfa041c27388a4a6171ae40cf8bd504960b6a984c6eb0efe4c1e23c86aea60b197435c8678a60715542ab930185de06a400752ff822a3e6a97ec2fb16c9035645280d511614bee12e81bea5f3044407b52f785f2131a97ac87f171a0b047aa519b836e466a979c6191cae20f41de8bc70b124bc62ae809aa5df307488652ed80f20c4417652eb96fa1c7a896c37f06fa0cf401884d10b8d1ec63d8912ca33b06dc8ce452588c2149424b52e9851a075a973c00b0012114c01781be9acf20cc6b39216a5cb2e84971d2e31692200458f52e38ffe201458e52e196821ffc5a152df963620145a34d498fb21b2c6a452dd8fd22aa296dc7230e3a0a2411b509f853e427a96cc287046d462e8c58816a5af097c01852d593b626542fa8d1ca26f) (ReplayFast.packedGroup 6 0x515aa73d4dd268a003aa6ec71f2306520287cc61521f152cea67940b0fc652945038c09286252cc9f183050742297aa59d4310fd6281c60493e3294a0e84a54d4f5158552965648dc3a7be2b625afc333024e038243dc87b0f721a1452a910316be1c742e0884496bf539c020487b8f7221ec8a785590ac2351452a84210d6a18a400788451c52370c5548b5f141e25ac84b8aa69b8700ec3428dc2a1ff198c8094ca98f5609143d2487b8f721a1452a94ed007618a487f8e290aa615642b08841108a003c3af8ca910b2370c43d51df95a6477c537502f867240bc19a487b8f721a1421086b5089a1c44a2f802d286e077c39185c727ca088c0698aa929462d7c5a88a09141e24b44ec887b15862cec5878aed294a1f6465f487b941e27644fa8a09125a31cca518a9b283652a455394b3156229ec55e8aaf197e018c1af91f310f635c2a59c803294952a655a9073150532a601d87b90d0a21e46548dc38dfe111c9fb871b0456171c073803099531ee434284210d6a1134388945f005a1c8c2e3927f0446034c0988ca9168a2d045948b3b161e370c5764ca98b5e52a43f18a09141e24b44b58ca929465374a7a9073900652ca654c30f20e6495c02d80cf2836004456e8afb19522bd2a7bc4630d4153d655c85dd156543fe3148a5521fd53b62a994eca9e70d7c5574dc38fc614bc2318dc2a12f2a645508a9d0a5e425a97ad2f516e139960888e64a9e3043420154ef9532347455250979532425c55254ed8f721a1452a94350c26158442294e701ea171c28c804081eb03d4016810d089a12bc2568652a9d71f8c5038cc91fea53a657c8af11a3a2b72a73cec717415396033941aa9bb2a04a1cc5dd150d50d65558e9f9fea2a6a63bcb050bba2bc25f9d45f101f535c02047b98f72203c2a98561102e2074229845128720e4c1a4802d095e12cca6e803d007631dc38e8bf310ee1e541c283ef07ea1bcc04380d129464234a178a7a97e75374407855307261c8c2b0800f04461c74a1c8453005a11442578c7702ee136c40e8349286a1ee452a84210d6a18a474f8bf30b8e1c2c6f880d303be0b2c55487e314122724a7294e90fba539aa72c7e31412272455d8ab915662afc79185df29c953a63f18a09125a272419c87d929cf2a6ca708aa7154653968e786790e5a538e9c081a0a9c30424a0d54dfa1461f8a9f8d3f114d953762a98453005e00b41c985610e3a1c8ca6c92daa98f0104762800e865b0cb43f24e059552381450394209c0b302454a8eb91559203e3dc8a550842154c2b0845308a250e41c9802d005e136c25784b30e3a1c8ca6b92db29b2203c63bc615298d203e01e9155044615842a986b518ee1c2c3ca94cf0c5221042e3887901a604c409c880f010e020c18780ce901f1f8c5048983019241cca5194d1101e504c702865d29b717745915073861e0bba63bc75f091215642a986b50f0e502c55494310fc628245078a071392310c4fa8c0910562a8c9fe8aab0e521e9433f88130c6e31dc085824720e5536607a93450a3e171aa56caf7295a2bfaa6bc71d05121c8aa6ac301147d534e5528761154d534657f8a911a5a295a407c7e3141224b44e494130cf24a04408880f0671533ea548b44a99b069c0c754cb80761e52a64c729247d3a7e7148e73226218a441b92611d3e1c7aa63c5c70ca604c407a54c583660baaa61caa32983122c55354bf89162b52a56cafb09162be23dcd4ad0f7152f64968330a95b154c7ef83931d614b767ba947a8f73295421086b50aa615642b0845308a20e4c01786eb0e0a1c743918eb125b61ddc3dc877903164d1496e8615293d4b763af94ad281650c496e94bd080a057c6f654bd85ea1d7c5548db329772a74a5cc5f515414b76a1b82f105d6016c17a92dd1582506c55952dd9bfe4b7451954b782c645caa56d08d15822aec52f928714f62af417f94aca96b2a5419c835514f152ce1aa8338809f013c00754b1a68a1c7aa57c22b0e4552b63f28bb5206d52ae3e9827d253152a659385dd15f9507ea0f82f0a94f347457654a5867251d455554a39bbe29e2a50cb5914f1527e25784ad0ca1527655d83a115a1526e56183a115b152660ce8a90a92f0c4c1765495850e0a0413154938ffe2aaaa48c0f3001d523e3bb871ea91b50b4116871f0e4613543ca548ba34a003aa44c13f00815156a2a8b10a90f217c3ad548594ee2a4c83f8a58a8d700f4a355483979a4ef21f2c3e507ce1962a40c18f001d51fe5598b0108b22a02a3ec84d0eb54ae642c92b89d0f08ac7438040a8f7423454a54798aae003aa3bd42d077d51d61aa834f14f951ce7788ea515ad51c64018a94a5bb319c96e546f979a0bb29c3c28f270d51b643488caa8d700fc1e3546990be3902a33c43f001d51961bc82f0a8c71c04377879494ab29545d05461a8be5184226543b96622d1c5a2943b1671518601792daa8bf13b420b844ca8bb2af43b08abea8b71f8ca2ccac1168e1164547545795862d2422c8a90a8ab2ad422c8a82a8a70afc1a58334a8a34234562544f86960d4aa26c03f077d512e33c8aa2a50f4a1c53d4cc588c63312a24c077001d511e55f92471519511620a8480a8870c541764b5996b22aa2a20c5dd157150fe43187d2a83f0144a0f405580aa2564a0f80d0a87b2dbc8f2543b89162cfaa1cc4ad09e2)) (q (ReplayFast.packedGroup 6 0x2c3aaa2c7611549550e39e844eaa83310c5bb553f95da54b656e85dd15c5113e07a952d0d1e157ca9f866b06fe00c4268844eaa7f0974335553d8df21ed44e2871eaa5b54b42af8561291613542e28ba1046a4ce438f942d0f2954ee8d28235031e135438f828d0f2954e607a868eaa6f195c25a8654aa5b54b45565535a7a213443db84f6a6c30c449b0552d955203d4a9695338d1e06c45d0552daa56549c37b86f901ea1ad42ac952caa630e6c3af951aaa5b1f8ca96868eaa5f1d7c7d3552d938a1c7c3af951b073601040788346aa37281c6048a0f13b220b474a87d92a3554ae3bd9014a77f164c9df552987660102a93c4d50ef21c72a0fc3b1283d54964658030873309741cc552382661952a90cdfd1559547e1bc9366aa3b197465f551b961e2bb465f8b3aaa334cc41a1551788061fbc1fe551585120a1435953d3829a2dc2728ce511449188631093d2aa1f1844a87551386de0c4c19f827d07fd507e1578402a4933d6c1219248a2b34564a0f5337a66e194aa88ca81033a299207ac55f01e9543e30a8040aa13146c28f86b2aa0307540205499a93229d273fc86d1cfd2956a6e8afa81eb158400780f514aa46942e29338a9fb0dbc7cd54f98ebe36caa78c041039e12caa6cd133008151069138b8ea86f03c430a85c6a84b016ca0d44b3a84a0102228c71d29ae1e52227c561291503d607a94f1288212cc40b881d10ba217c2288df1089e1c1ca3d44518aa612cca2080f5103a0e347ba84ed071653c4a1b84509d6700fc759546389162aea259c553096550dea6b871d25b61c8c2b09463007a5362259c4b301ea510422887070e025422259c0f52882114438384b3095e114c0178393286e0c4ca7e94f905d553f618994d70e4615642b091552a0237b2a1bc02f005a50dca7c94fcaa1b2a9c52e8f3b152d542e22c8a94aa1353c4a83ca792a0b2a5422c8aacaa072f3417554418aa603d437d86e30dea53c4a205501862633641fa91b716a2033aa7fc5ab18e953f62b09366a9e353c407a8847102d53ee5968a6f15a627e454554f18aa653c2a7cc1bd03161c8aa78ca5501ea4134a1a54ed98ee2c3aa6ecb410bba2c92a6dd4db16754d9e17882eb0632020a826c851209936964498f3a97e7120c2c44b918ec2367a43dce8715251ee659d8b0f16822ca46d28aec832751d4a798a7a81eb2aa45c88e730f721b9c370887b01ea205c40e819306921ad4a6e8877282e0e141c3838907de13b422592db17e6423400494a316a229ec043855926ce50baa6ec81d0692205c43294dd08963dd455694eb9de251843f28a1311262a5422c8a7d14b60e849d154dda8be1c743af8aad0fc652e65038c09296b37fc54a4b918f7221ec07a8817103a064c5c886f929f5507601c866523614b764038ffb18a220aa5c8c817103a064c38888611d6213b496e41938692203421086b50b7212bc25684490dca1bfc22386f71eea307c43b855928b218d4778947f0fca284c449819328c22e443b0940b28392e46a308ef10fca284c4498a071812283c4fa8a09130652cc52f8ab514f62abc69694e10542454472f83db09c2055c5c885eaa9671164738cd9f14f9064e77887e51426224c5038cc9141231cca3f8ac516862cf453b8b1115262b6c79d941b1bb20a841cf839d00c6064c1ed8f7d028e39c42bb47cb8f961012a57cab107422b1aa4fc10507b52ff63f18bfd1f2936066c08ab8a8c32afc22c8a8ca8172af41d08ad296a305045a853efa7de2d1a5a8c1390b8d1936a69882a81eb154c3dc80f50dc21bdc43d86b528be1134a30871d0e463ac42788779268a203c2ac940b15562aa4a7594b918ed03d643d87b914aa1ad432680f50dca1b9c739855316a1516e3c58040a20b046401850f9952a3a1e22c8a7896a3517c226946117e61c7439194af09e21d7c843822316a23a1c4378403026e04c42e34e878ab243e430a81630b6a171c1fe80d30622528ca2d945714123abc49694b496a321c4407940b15522d443f28a07181252946cf8a94901f18542e381310cad03d643d94fb0c9a21ec3dc868514aa1bfc223880f01ea21bca59856126b6527c01f84d5220a3a1c38e872329b2171c15d94f0a96700f401d87951446100c0ad80311f4e4d6a07ac80f095a12bc87c87b908921a142b0935b293e135430880f50b8d203e3dc84490dfe21ec35a880f2965527e9a294dc901f21ec438949f0c2a18442e0880ea4ff4d140c7510589aa44127d8cab90bea2ad2628cfb115a9193643d87b90d6a53b462886e50dce193493f844b179a51ea93fd45f0e3a1d7c2ac940b15562aa43f18a0718122a846a18c768c9b39cc326856508962f34a2d945728b228247768c4324fd096612c8396a4ff0d24a5186350b7253e4084832d14f11936210945f089a2fcc01684f10c2a058c87c85c70ab2195c2da927f07de193402d8aa928362a6a628c87b18a253ee2a99440a9f33abc40984e913461cc455354f590562ab2a20d45f089a518438e872329ae00b400494d9007a1e52628d4ed10f61ee425784ad288243e462854e78cca3df2628c6850ac2456462894e6a9db1ee4a1b94ed0dca53d2a76d43729da53d62a9844ca9db21ec43887b90d6a112437f94ed29671564a5954ed895a12bca4f865b022a0e5412985c10e45510622486ff088e2f34a3f908d2882) (ReplayFast.packedGroup 6 0x1f92122c3050eae2a5a02fc05f153502b63ab8ac880bf1ad450789d92b12197450489c91422235444791cd0e7e12243cb956d0046009c4e0819b048a40dc0fc842b13c256442fa85f90bf6452c45688b1112e258400b846900be1a6c41186391336012c05649e1941227244e0865d141e284c449888f101a4c348ea89e12b1e2a1aab6d1cd2ad956463ab8aceab1f0e846538ab885930b245524fc99f923a54135827503e156363a080f52b090b261648a5c9f471cd41b08e3e85931ad43f182c91f4655faac5cff515553e8e5558a0913924114ab486b5141e2764ac4958b1f462bd2ac5ca0913924114ab6c6b51542283c4ec95890bf255b27d1c5f90bf613167d18b7085931ad43f1844f0e1e55fc32e8a09139255e426282cb05922aaaac4c1c70eda485aac0c39b29360de419f8e25068208b40de8b4b05e155ce509889314122724ab954d389d219e2164c5472b0a2a6c5049569140e302435a8a0f13b2489c4e490450ffe18d42f685b92b0620b462f875f2ae2560488088cb05920c1454b42c98bda232c5048a0f13b2284c44982c929a62b2a465c54710da56243a188caab1300c40b49536aad708b401854d3a9a62a5a164c9c9208a1ad432e84890bce0f641ea8b8d11420d3c4af956b13360b2400184690d3e0784408867aab0b1d04abe50539426224c1b19052aad3272439984e52609131635a865d141e276450489c9111e31cc3cb958515222bfca4c82ff098a4c3480091490cfa1dac56c84e70856534cab48609161d561635a8a9b0ffe281c60485b90c6a28244e490452b06317c32e9567141e276491384892ae2561c54194d31de25612ac3c65d14122724ab39045141e27640ce85e70cfa2e34452842b12be55ac87d8882ab0b319ca698a9720b229e2ac1c65d14122724ab38a071812283c4ec9227105204bc34d85052b0355c445b557f889e2a8aabec4d109ed55ee0148b8d12fe2dc429991010c7d55e635a84211ade03d27d1c5e317190db65c6836d1f462dc249ac251126955de2bc930f0256012c2bb80391efa24fc16283aaaaeb179c8875573a3aa27024f0c3050bf617e41d1956d116227040cd82450496226c0fc89e1002d55c63048b712adf179c5c6556d8bf63f02ab5c005038a11a434f556788661ccc33c556590da33e60b58cf893bf0bfc39c89df13c622a403490551a3e0b7a262c19d05fe1f9450489c90cfa10ac50789d918e6400484e95650fb64c2c262530d833a0bfc3f28a09139219f4215900109ce283c4ec888f2292284c4498a07181231cc986876b2ad20e948ea95670e721f6c4f18f8b115155a617f88ad13be1ce4011930b0586452aab3d1d50e72277c4f188ad115244041ae83d4a61b067417f87e51412272433e842b141e27646399001213a55943ed8f55098b4c3426282deaacb0bfc3f28a0f13b21a6c34e8a07181228246d9882d0a0a04bc87d8f64aac704c4ab0c10d02d9556e2a3858f0ca1534e43685470b1e183c3284da588e6003a506c54500611d6e18283071475113e6d28a0d2a96534c3ad88650e8a113c34794eb28a206d40d592db09a2505aa69cda5168e2cf4506954b15b6534c5a18745089e1a3c562819129d62a4c97e951b921634aaa75d55b0cd53696506954b29a6546c3a2855f0d1e53ac59c8b3f0ec2557c5608a731b4a42ecab0908c9b4b2b0459f874515ae20746cf83a12ab628e46d28a8ea9d7552c50687450d1e157ca75955f83564d6aa75d54b141a1d1434794d32a361ad4a75955f2ac30e14335555fa17651eaa75c745103a0d24aad94eaaabb3df434d555b84ba1d140d88f7509a24b6aaaccab32aa7367c5644e719ce229eaa9ecaa714ba4e8c54b551b941a1d1422754d3941a552c3a7844f29a61a3c0dc81b125b619ac2688f74a9a72834aa5874f0d1e54f440b4a0d941a2ab266dc5e70bca2282506ca0d155132ee0db8cbb0d1d2836aa98cdb141a552c35a951b0dfe2a54a6987e298ab1a0c62a54d3a8622aaca698a071812283c4ec89f51412310c416882b14ba2a9c55283a720ee4274aac8e3f0f4a478c1ac84e11e5155665528aa70e4e1cbc2af868f037206c496d800f09a2010c01880f9114a220444195578cc61a6aaaac2431101554e66d8a0d2a361bfc87c551b941a1c440ef8cdb28621ad4a8d87e30ab22a9c5528a99153a366c3b08607283955365048c4318ce0d5491f8727125d546e66d8a94941b2ab4aa58a0d0e7a1a3c0dc8cdb03624b6c26b935a941b28345544dc1911225fcaa6492f925e28cc1998dc11059283666d873d0df2552c35a8a0ca83b118c50789d92a3632fc35083a707525072aa8c355057e0ccaaa7c2ff061228f2847c1c7211d2836a18940f140e302454a8a0d105a29740c08a78941b1d7c506554d892a125c26f8534aa971a0407a4cdb889e1d1c7d98cdb01da550e1bc954899b7113c7d987472a86336c37f8aa901da1ad4a078a071812552c55680ed10e2551c2f685c725c2156438a8719022a3824a9b839b28021ffc9f14cdb955203b435a8cdb2a974cc4aa4c5610abe4c941a252e18b8e1c641a24cdb955a52843f28a071812283c4ec887101da336c38a871909aa152caa385ed0aa64b82aa3d4930c994b863f280ed0ab238241a2839b022a546c32b94050ec2295266dc5c70ab217b432687d925c21ffc59d8aed19b6))))) (q (q (q (ReplayFast.packedGroup 6 0x16d403c9240aae310c432e9569244e181c8e79305049255c2abdc0410ef652c2a97c86d18613e9e5c3844f00be3e9c599952f0aa6113cabad413166554be55d82390f2e1ad42a98af70fc628245038c43181254bc544923f0bce17947e6552f8aa62aec2af957b2a5e2b427d3c553286a2e1c02f8fa728621ad459d8ac30cba1f8c5038c092aea2a44ac0c2bf123155d6561855f2af62b64a97c5611b3e54bc0074fa7970e017caba85610bda157c159958110da003c7d395270f6e1dec9518656ab030e4400781a70456098aabac6b52af655d43f1557b83660acc015802f061e21b45e6956d05e655de2b08082aaeb281c6048a0f13b2157c35a8561001e08ac7d394cd0ebe070c74a9217281555ce00a8498aadb0c6c0b58406970f17b4227805f0e0a1ad45c387271cba154c07687e314122724621956b2a922ccaab5c7271c7e0d24970554996762bb49648afeaa6303b49709407822a195a5c3c553089e2e1c599805f0e0a03d435a87e3280e504aa49c4d12349501e5038c091666157ca7c9407292600c2a03c22d2a612e1e35a8b870fc6281c604855f0ab25004a0395318e3e1c8c3af85c51d2a0e6c1a35529a582134439152c1a58200c25c3cb871549524e2b080ed001e1564a944b8781ea53e402f87050d6a524c5c380310abe158407685590fc6003ca94c235267254c438f4b87a9f208b41598b872a52158400781a71f4e063c3af81c329422fd2a94d33104c6472c0d3800ea92703d4a4994f98a8a5612a49d493041a08548d1530d86ee0acc986549386f24c3401880ed2a91501e11a935aa61b08b40d98262a51f4164908c3a32ae9483648f90588a6700a45c6897f0a6535363b584670d3514ce5b885331a99017e02f8aa8984f0ec4a944b6fa08a2dbc7d140ad939224b482288a9171a24345b88129066e4a3c19a4091a662563a02fc553154a017c227870f012202b455149df97364832465d08d157502b639f80f5119612243cb86b5239a02b45328a6b0fc6281c5088c09136e277c3ed85db261a296c613875714c1309e3f18a0918e6272439f880d0f2e177c17d930b1152278c39c930517aa2e040318d5105b9277e535882b193e1db42ed85df279e55ec846823914be309c01840ada39a1cfc07a88cb101a1e5c35a94070fb6277c9868a812a2202b432e9001060a484450489c918e60b6c7aa903706ba139c7b6530d8e7e4f3a4efcaa10fb61cfc3cb87e31412272463985db261a277a9eec4fd0d35277e4068797279e3c9c32e8ef114fa4c2c0ce900113be473a986c65d101a4c349ee54079536232c24494070fc6281c604882b0eda1f8c5048a11139231cc4db949291971cfc4655493993e1cfc3cb95910bb6177c9e7957b1382066c12590370ace524c793c8631e4d524e77882e314f9501e32e873f101a1e5c98688cb27bb4f3c53c437dab1e0df49ee53cf9eea2072048c44f01222a8a1b6c06702ad024652e809100be113c38784890f2e1ad41b68aff15ea1ffc3f18a09141e281c50889c92ad2276460489b70bc64114ac48c9f2af5452e64f8f29105d27862f18f2886db524c1b649df8856277a1b6c6b50fc6017c5038c0910561d7c9e7805f089e452c17f836d01221c3c35a8aab140e3024417839b193e283c4ec95890cba282466484890bba2b3c54389e12ad615e42bb8ab9133604ac02582c51ef9452e35a805f1b661d7c8a593cf805a4f3a8a5c6b5089e1c3c244805f01220db46e1865d0fca281c6648db30eda1dac604882f2aee2aac4f0ca07181220bc1cd8a09139255a482295870bba2a1cab588c9957213162f38f2886db024432e805f089e1c3c35a92111412283c50389c91886276460495792b120db457f8af50ffe3e8cab48c9f105e0e94262436da422283c4ec95890cba0c141e4879711921ffc550930d1522177c2ed836d2b021d04465c4d10a8613da1b6ca0718123fec5098893106655cc3b5836c91930f244399211060a1e5c6d989e10ebe00bc3a084d10a86501c3e9827d0e41024632e805f089e1c3c35a85472b1a452c17a83050612232430786150c22565c0488ce710da151c415882f0ebe0e6cacc816913861012048c7e3159601045048a0718b209946048cc90af2266c417812b012123266c38a0718122aac3ff85472b1a20ac3af88cb152d0246458804b119202428a5c44f0e1e151cac6805f09121ad4a7c860f0c2a18448a595972ada2a6aaccce5d2a4955ae5e6956b16f5565ea1887ff15b2010443693312b2b1dec15783b10c8e100aab6c7e5141e2764ac4865d140e33246048db3193e20bc3af839b2aee2b2c020886d055e191c2018b0f2b0e2f34541514b8f2e2a6c3f2949313c30f2432e8a091392281c604882f229641144f054f9889e1ad438785472b1a017cab6959515fe2b243ff94f911955656a4986b50fca283c4ec95890cba281c6648c090a8e56346d98c9f105e1d7c4658ad92b2a55dc5655595940e3024417839b193e1ad42a3958d091215ccac38ebb14fa564e1bc958f868255ae19f80ed2ad555b654d83c90d6a19743f28a091392151cac687972ada41144f09572aadb1ad43f285472b1a1e5ca49914b8792283c4ec95890cba28245038c09193e20bc16489e1ab024c3454842c9aad255d202fc44f0e1e55fc164805f154909163ab8ad280bf297435a824500be) (q (ReplayFast.packedGroup 6 0x281c604873f0c422acc7fd8f271591188639f93cf0fc6281c604882b0ebe39f43f18a07181220ac3b6875f193e20bc32e8a09221e152408d8b7129b61884a5782b7287d475e35a87e31412281c4e48cc923ae1564a7451d790c22a8435a865d101a1e5c2ed8a991a462f5c2ef91d6aa7f1cfc07a882f07360df43e4c4d109ee1f2440b48618e7e2184a7c8b9b103d50767fd941c848b3fec12242d385a6506a887c5490fc6281c604882f10561db43af8c9f0cba28244e4910f2092536c3108a98a9b7279c4cd510f9562010469191d9055a0924a1f910ea883157c2b094399dae003a887cab915662abc2ed85df221d3b06554844f0592017c7608aa2a83b1d5c56853e786960bec1e94ec18aa6156476091cd27fd3b0635a87e3141e276450489c9101a1c143cb865d239a278476088231542547457893d18862476469185db29c2475a760c65d239a1ad43f18a090e7e205c40e899b0f6a3ac438f84d104a64f3c018837f13ce17d45c3cab5057e2a0a4f3cab9057e2a1a4f0cadf0bea2b8a39cc4e923ad18863f18a09139219748ec8d2304923dfa262ca7b1ff629f222ec555001d0b262a982c915511156218865d1392310c5eb9567142e179c0cb88a1114a25c4264899b0586220c22e88b285931154227805f0e0a1e5c35a87390c420b2455194310c4219742628ac315220afca6f44c58cba50c44f38dc5098a2acc54087e3057e0d545048a07188631cc496956918123e9c41790491e52241c08480ff05c2065c81744c58cba50c46e2843123b21f8c5048a071392260cab48c091a4620bc39a89e1098a29ea4f3cab115ba1f8c5048a07188655a46048fa70bce452a310cae7165a2be459d8a8b0ffe1f8c5048a0f140e310c4b58c09142e179c415882f04f2179445089e70ede141c28092c485931c1435a82c915ca2ccc3ff87e31412281c6218c09199220ac417875f07363b5c68e8b070ac2003c26b8ec10e3a1c9407682330c4255aa164c7050f2e1ad432e82c915da2bfc5c38a91086247640cf941c85931c1435a82c90fc62824503953f15361ffc4c1865d086247644f0943885931ffc38286b529f21f8c5048a0f140e27646049227193e20ac4178a990ebe2a6c1cd89c913061ffc32e843123b2348c12487270592278453e82b7266221b4a14871f080614fc11992a293c32464464c2d30ad11ce622a844f00be1c143cb86b527a250c44648b3b16662bb457f8b87158619746e291d90fc609245038c09105e0e6ca4d904913c226f459485db0e7123269e8943108aa113c02f86b527ce232457c87e3140e3024417839b28162784a6d53e78d6a2bdc3f18a07181220bc1cd949d27ce2786a7c954891934f44a1884550d6a1974aa68dc528821f8c5048a07188655a4604882f11922bd45598fa713c1232641795691392197469187350bba2322a20d54d27a250c422a805f0d6a53e4a20803101f2339c32e8dc5105620bc3b6839b2a9255c45598ffb159155c632e87e314122724ab48d230e6a3ca4ab8544199ce08e4a18865d1b8a20ac417876d07365104ab88ffb15921f8c5049569098955c65598aaf0fc60b24504544185665102aa6d3d12862115402f87050d6a2ac4a9f94f919ce3fec4178ac70736552615b830f10da2f341ff54f98a8a5632a20c30f070221b41ff53d1889e017c38287970d6a4f4459d8b3315da2bfc5c3865d08624764124941da9c213a47b653d180be4b2422a87ff0d6a1f8c5038c09105620bc3af839b2b2600b49e8445588aa2aa2986d21704ea20b2964c74326193e9e39a83571c7d33c687b81ca970f33c4aa444558bda017c382844f1f4e1efc3e08e5d08aa154c5998af7283a4f9a22acfa70e8239743a187c10f7e1c9c5c3844f00be1c1435a855301f217b422a941d0fc628244e48a071812283c4ec8c432b0e52a471f83572a7e510459192c915e951062fc85fb0bba1784a208af8a83b194432b81670ab216d27d3c553170e113cab88abb1666017c3828ae5165a3e9c07a94310bda077c35a8af70fc655ec54482bf06aa0d4ca098a4f29f200c40b393370b262c1c303954d10525072abdd571170e3e9c9bf85ed00be113cabd855927d155ee07a94f900624d6c38281a92af6057499b85592b0955c67d380f500be1c1435a85532ae2561e57f8aed167619748ec87e314122724aa4824908621e5cac38b290bb653847b6558795fe2bb459d865d23b209243cb94f9006213a407c8f6caae31ad4ab887e2ab07059c0185571970e3e9c9bf943100be1c140ef86b52b0e55c4a548561140e302450789d91412310c007957b0236560c2fc85e30bba178457c8a81244e22b4ac7ca171141560e5048c430b722c8c57a958f057e285cac1954caae34dfc07a94f90062158407c8635140e302450789d914121ad4ac885592ae20afc48c95978cba2a92ab8c9c9151629fc5409571150556465038c09141e27645048c430b722acc53d8abd001e285cab492272af62284ac1811b18be22b2ac3cfa7170e017cac385610d6a1c141658a0926fe077cac785f50ab253b2abdd5272af5563e4e48b2315c62bd4007865d2ad210c40bb8d2317ae1cd40d088f129c222a291cc19124714dfe006937eab0f15842f6855f01ea53e401887050ab2003cac387b50f6e194432b81670b69561ea9381a90e0a52c40ae93372b0b) (ReplayFast.packedGroup 6 0x2aa402f8aa486d7227c4ad405f8d6a113c02f870b0e121224a6d837d125e1c9c0ef8b7d01f239c41b58d3d0ec2282450784df139227d44ec8bd5260a1e9c8498c8f032e067c13488a923610dae5c8805f089e1c2438581df29b60df4322892f0e4e2df407c8e710cba1ad45298d8b1412272498285530e4e294c6a5819f1b162824639830116fa03e44068afb2a3610cc5c0832b173a22a4263881b126e21dc1e4836a9723017c22787090e16077ca6d837d0c8a24bc3938b7d01f239c424486b50c6a3c3c69e84df8ec2282450789c913ea27645ea93050f4a25040cf84df17213c3e31a880d0d6a16e452983010fca28244e48bd5260a154c0cf95709ce3197435a8a8d1fba39c454387e31a96282450789c913ea27643d38f8f191e090491494e29ce3122435a86351ce2154c5404e718cba1f8c6a58a09141e27244fa89d9260a1e9c3d28941086609045c8c4fd216524be07a864506fa536c227805f0e121ad44978a8b14a20c043f28a091426224c7878b91282e39c2787cc73130656142a98af91a5a4cb455e82bf297219cc6b44e7196462b4c43b9069103e2e6c55e492f81ea113c02f8709125e2e4626895792af924be35a844f00be1c2438581df29b60df432280f50ab2505c49795851e6124be798865d0aa61f8c5048a0f140e319c4ec8c09103a0d245cd8b91125e1d846478e711e1e2abc55a942f22a235343ed94e89e1f0afc787492f925e2a32a8dca8d14a62bec55f830100ce201c15f86749e6321dc40b4f0f86a6554a70cc22d239531f640394b91e6119165548aa52a36113c02f870b0e12536c322831b00361ad463e84b5095e1f8c50789f513b2323c0e18e190e4e2074abe8c1e9c331d8470c8fc298fb113c02f870929b6191463e8c1f1e1e134407a84f72af314dc2284c7daa36113c02f870b0e12006cabc872718f955e640e94daaa37017c55354b9900e3c62851c097001d1916554837d29b61ad42dc86450692428cabc8727173a154cac3844f00be1c24385837d0d6a546c69e876100361ad450789f513b21e9c64794b91c3d55e602f957910ee205ca6d54b98ec21ad417a94b90fc955e6851864506920df4a6d86b50b7255e43938b9d0aa65644ac35579889e017c38490a30c8a0d241be94db0d6a16e407a95851736154cabc958795a62a2c57c940b157a0bec40382bf0fca0cb45048a0700d231cc4968c091b3e20bc62f824caaf31f8c3b094b8a14719141be94db089e017c38486b5166e2b54546865d05f61f945048a0718ce272460495792b0e21dc40b8b9d2145561e2d4892f102a2df45ce8167157e19542f692dc925f2b54ac28b9b125e2afa322d4db00be191443b881aaa3706447e18ad315162af4a8d87e29f8719746a5464586fa536c227805f0e121c2c35a9587200e059c40e87270c8a56445698a8b28162af417d834b057e201c3f2832d1412016c4968fc302315646227805f0e1216a4385801b18fb1ad43f187610d6a282450789c913ea27643d2852318f919160b385a900361ad407692e10c1e185440d8645236e0bd43f28a09141e27244ec8aa518fb1ad432e87612af231f2ac3c80d0d6a16e459b8ad5151a197417d87e51412281c4e48c73125a302480380f9103a1c9c33d9305033e561c55f880707420d2c6cf92dd18be09342a98afaab0f059c07c86350b7203b408c807b2ae32bec21989a4a4272b4c17d8a8aa1472cdc5468abf0cba1f8c40382bf214524be40383a106960afc497437d9552536c1be8385206a113c02f870b061e1c2424486b51c0a2074393855924261f8c5038cc9181228244e48d4b17aa1f6432f8b3716464ffc5848a51209e20ac8cc91eb0ed22f8a702c30f070a006c40e8b7d00f2059408c80d11c62165c9e4437da9b6017cab8844f00be1c2c38494db2b22561c1be8e052b3706a45d04e058d6a38142f6838d8abe00b49e7838d05d60bc41048075021e566600785c70e32063a1bec02d279e0e3401580ed06fa4b0497082872a1d5646ac6958796fa03d4ac3881cab1b16a418a807902ce39baac3d18b1eea2054ac2c5412af955fe40e94432af701e45be557190ee462aab5cc431026091c08584e51aae268aaa6cc431026179c4cd8361114a05f447781a0a9b7536c5564d579886204c12385e706d2355c450553f89162c92a9ac5230f55536eabf94db15494e560e79394a9b7536c55549a5805226942f554e9905a266c13a81832365536e02f94c0a87f08d40c7541d822604541764b919482290c5c88a52a80f2bec2458afea7a32c2c2458b0ea0831f4c8208720a75f218c40f840702ca31b28ebc1692a5d443e4508f9fa75e21f2793c74129253b060de818b2a51355e215899b058e0b1443e405f80be2ab2430c46511651f263e0940718d91ebe0a18f9e8c430a1c1a044cb8996188427b4647855e1dec32347399aae171a310c7af0a4108a672e877b04510b2618781b3042d091644c957280bf2aa476082c900be113c35a82450c422aec3f18a0718125072310c73f01ea277c016802f2a69091638286b50c422b9c39c8abd19ce091239cc80d0f2e1ad44308b230fc6282450389c9181254fc39c855315f11ce63ec93d08c43154c32e880d0e0a1e5c35a91d70c42201c5588ab30fc610c48ec8a0929c2272439c8d228c431c148eb86b50e7e03d48e687c90fc6))) (q (q (ReplayFast.packedGroup 6 0x35407d83d49017208455d8f2314f6202c7924e7194f21f643f28a0918e6284c4498a0f13b224b44e4832d1cfa2a6c1ce8063154a557454e489f835e017c9a0805f035e154c3df87090d6a157c2b0883d108a227c6a48b7d001e06a41c64d49a79e134438e489f8fc62824496839b0912077c40688210b72528ca508d49257639c43938b7d102a03e4887889e9ce3207438f834920b535263f18a090736156440688210b72202c738872716fa20546a44e718b72208440687e31412202ca51892d0736207438f942d1ce20d246f8822304a64b6408d8331006205dc07c8a9701ab1f643f18a0918e6284c4498a071992283c4ec8ddd07a643a4a088a8b151a2a1c5408a8303420a642ed8be901a950463f18a13112643a43ec8a0913920cb402380e111ba237c4778887034649e627294d2a21f03e43f18a13112628244e48a0724f21f7416282bf13ce2a24540867b0cf2176c874842b221d49e6496899b24f24fde544865d1515352607c88210b72352444fcad515a22b4c5648acf113e29f26a4c7db0fc6282407c8a13112624b44e485610abe49e45448a8d150e2a040078d490bb605dc87488a511de4fda93cc34b07aa0cb40a3805b0232034c2e29279066139c640e871f1ce24d141298236a7ef2a2454581a117a945ee552917b15454aee55d8abd22f719749874e7d8fb60d2c9f38e7d04ce0cc273ecddd14f243a43ed87d927ce0d2c1ea832d066204040bd8227121a242448288a911de244c0d182a50e5619e42198a9a9bbb34ac53c480b98e627243ed8abb157a2ae45598a7b155e202c17d85db26163e2c4434d57807a5132104c85922f506be02f92bb0f1e37746ab87bf04121c4473e85532a9601042af8561001e569434781b10abe1584007878f0ebe1ad4347819122aa06bc39184d10b8a00c40ae953710b220e4778940d072205145048a0f023231cc4fa805b22da02e432994a30a460b7c5468a5b1cbe29f295dcd5704124fdc95d8aaaa7ef552c01d954d0d063ecc073855f0b8e158438c93f7001d4aee02f8ddd1aae1efc10487111cfa552c35a883d108a21641cd955319021c9c341855f257615848ac9598a57750345048a131886224c8498abf14be29ec557835f274539f63c684d5282139c63c68e7c84132aac02f8ddd1aae552c37f855f0f7e154c738856104121e3c020800f0356569434742098ac2017c6ee8d572a961bfc2af87bf0aa639c435a956b108a554c39386830fc6282462192bb2846003c38c818f041231548498a94a57732041df8287290139c62af954b0d6a00f401f84f90f1a1354aa685610ab220f439285c70e7221143938683090a216411180d301f20e6c8ac85210a4639c456187e315222b6415f8a09069652f2738c7e31412283c5038a13188627d4664889321262af455f8ab115662ad47388a7b155e1eb46c985e5025a0bec95d8299171d4d1e2d993468e371c6c0c755a59f66567638a80e70b8d32ee1878cbaaad74abc4224d87836a3e5a6abcaab00be1efc3848d871bba1c2c35a959d0f1a1f8c2a981df0d6a355c3c7804102c654da6abc6350b72355cab555a38cba2462acec05f1b0e20f26eecddd1555561626a8a149bbb154c74f4d879556017c6c388590f7e1ad46ee956b966e2cb45698abd0e5236448f25471a29a18321cacb9904a60e526abcaa3141251c462189c91aad377602f8d8710b2154c3df870b03be1ad46ee87e2a87304d409f80ce9bbb18d450494711546310c4e485b91aaf19746ee8aa70e52316c98291e5247e13946ab8ac89bbb310c55f8aaf16f2197462189c9157e4a0462d881328724c126c3caab0f7e56142a9805f2b3a1e3c6c38a0f13ea282462189c90ebe21e41e486b50b725014020811b2952200c52a9413215e19743948c5b1bba48fc98286450f4a55ac0858ed4ab431ca4553546f861e51baacec7bf2b0a017cace8844ab3f0ac41fe559da55e21e2ac8c3b90081504629d803d0a42504439c84a9021a194aac3cabf23ca2b52ac2c03d0f7e017c3c684d5142a560601687389a8b1d3c6a2557982620102ab8c135077d55464019550aaa750b4aa6c71f22aa1a3aa8dc73f1a89035647780d4a9d30d3c4018c43125a479419987271de51efe3df8aa8a9b70bfc501543989ca091c08583692a9a268aa17cae5165a3474583522dab0229fa738cabd156a3474558495f95f22bc4a8e8adc925f159c33e47bf80be1ddc73887bf12be24ba8d8c613172305a432b495f80be2e4441e862712bd43f618d8404925f017c73887bf125e397407690dd0eee2e9c41e4f0f877650e2497ce710f7e017c3bb8f0f0aa639c439f8727125e1ad43f18a09188652a45559093a8ea43f2632c0e118ca0a92738c5531ce13cc63bb883c9e1f184c41e4e7180be351402f87771ce220f430994349ce3017c42a9434925f154c4974ddd9026200ca5446238c4620f25c8c3b90c52210a4bbd36312bf377441f492f80be24bc9ce9434926f01cc007492f80be1ddc30988551079227e32e87e31412283c5098d4b139227d44ec8197033e4c141be843308560b0c5c68029133623d448a895f12ee191415187a70f5a1d8c76a80d9009a023c234922c8c8b27644fa8765242e09a43d3405f80be2ab2227c3510482376202fc44f00be2a8a1bec65d06f9137e5ce881a86fb2f545c0867880bf) (ReplayFast.packedGroup 6 0x3541ca86fd0df602b435a8e7d10f6377454d8aad22f65154a85804890f7528c43d8a9528fe354ca2a487b90f629ea6eec86b0b564352024ceaf14f62a4c7ee8a5b14fa29fca3a920d07424a542318a33146237dc398872f0bce332c4eb894f125a22942bd909d0cc60cd402488829aa70d5422c948515de29dc7f48a58998b3fcc65f43958aa615643ef80ad072a2aac55180d5152a528c55387290cba1c1c4018919138e29e46b98a5c872b0e5406a80ad0d6a16e46628b4116662bfc5768b0f0f7218d44288d530e153316551839501aa1f7c05686b5249639c43948ddd156a2acc5588431295249a46624ddd9bba2a6a738ce7114aa49a63af9268a4970e54916c92f01a939c632e8abf16162ba454688032a3a0afc7f94ddd8e5219748498803144a287c4e58d2124590e5606a924b0e0e1f7c05686b50b7215641ca86351ce2528c35a8aa71d5e2a8c32e848b0e522c0467a8aee872b37741ca93f4a4971f7c0569506a41b1d84a59517ba8c22d0a891c28b03b9443e5a087611691387e70f8454a14b2cbc3b08b349f2f00f4a654f738cba2a8a738cb4116662bfc5768b49161e1d843854ddd96661ee457f4d819556122c55147df8aa61f7a405c1b91f2d1f7e5558d8101aa1f7caa58e9f209a214441e878f0abe37741df95a5101537761e490a51ce1202e405868e995732ac34d450d8a1a13ac2a54d818ab22aac05687df1b022ab406a954b2a663ecc553855f0e4e2a543b086fb1bba4a54738ca9726b60c4c92b4ddd863216ac03c8167278136063ef80ad155a035437d8eaf154e1d84aa586b52a661c9ca968ddd1b022ad26eec7270ec24a5462a8313159637f46678ace901706c49ad47df8ab21f7c555470b8862547466289d50e5a1cac38547df9546202c06a80ad0d6a39c43838ddd10a220f43af878f0f1a3c7c55387291b0a3c9455a87df15613c9654c87291a4210c45d48cc5144e47945654d858e522acc564895f1b0a479278fc2090081387e553872909162c045778e1f15b539c640580ad01aa1c342d38ddd209a214463a883d0f1e0efc09a95369bbb02b464e445588aa2b1264ed4c115591ee65948b0f0cba2d0457684311d321ee42f985f712ce25944e48bd917ae19e4a8e82492495202e555880b015a035435a8c9d0e0e52a45569413062e24bc63b8ddd14aa2a5c39491e5144a272c6908a989c3f50f46904ddd95ea2bec56e8ac90a5e1ca423191e5144a289c4e5896913ae27d462d8497192234fc0c880111c3d327654a8aa3100602b440580d50d6a1974556892f15362a9c3948a9723ca28944e595670cba272c33c842b129e0b1c52e8aa10bbe450a497c85310821efe3df883c901702b4a614455a8c62afa1cad413280e122ca6e40ad954a035466a8aad1556154c06a8ddd01aa1c0474f85590dea3354a1887030d6a11541ca80ad156a297c5598ab1155e29ec943846308622dbc17b835f1fda46242f2928e815b19743818701015a298c563922d1e3e29fa056c703101651d432e88670d6a10c449794a3015a4f142d585230ca124be5338acb15060bdc15f8d64901729945408ac913f20bdc1d0920c872b2a5406a87031d3e1c042ac8cd52862115435a8a99153a37f432e886719aa50c454d880b0ebe0e5452e87cb88c637f432e8a3f2246259c4b2896f152e27246048bd91992224c7528b6f1a72417c2bf8e70872b0c642d58f25072a059c32a44558cba0354380855929f21c0c01086b50b721f2c55a8a5f15662ac42318fed125e29ec22a8967131e448c2bd8a4101123dcc0b585ab019d24be1898bcd19391f2e32e80d50e021564a7c87030d6a443c3e58a6315ba48b453f89c712360afc1aa819d125e0b823e5d4a30f962a74056c65d0e061ad42318a9b08623fb48bd8919015a26046968a5a8f97219c380870300420c7c0b585ab019e19648db813f0f954aee17e8d64815b10c432e86b52246259c4b289c917b2332469c86792a3a562468e85e7102220a4056517b947a28ec15f819d1232271c5eb510f86262f347928a98a0b705ac2d580cf236e04fc2004f258cba2a6c64ec43105da0bac02d819119393c8e0c4800e999f118c6674e718cba56247388461171d39f684694a89ce31a6c3b58b8e9bbb1bd45514d8782a602ca385c9830e15227e5128e3e8e171c2c2b4480ba37a32fa3efc43119891efe3c692ae8e1704244d2438d8a8a2f3219bc8930fbd035606a8aa886632afc52f8d59155d0cbe625881d0d1e09741c741af85b629e206ac1af0f7e0354385805f28fa1d14aa5868f032253ac35a940d152a2a5c5048c731bb903560d780d52a961d146c3868f26fe557a06ac1af0f7e017c38480d5109654dc835878d0f1e55e42e3826b8e2a453a06ac1af00be4d0402f889f0f1e1e343af87bf035e1ad42af85530ab215843f18a09141e281c49689f513b2332406a8a950082046c00781a9071a2df49f280f5279e0d24268957d0b8e1c8c29180d304462a8413587db0fba0cdc5538a9b152e32a41ce832e84d71f8c5038cc9141e27644fa8a09125a0ce419887d915362a9c3d58ca904d60cbe54e8aa517d23f0206ac6b500be06bc44f878d0f1e154c2ac87e3141215842af87bf03be20342dc880b2942010400780d5103a56745be40d582ee046ca51875f0b720d248bd8a970fc6284c4498e71065e)) (q (ReplayFast.packedGroup 6 0x4dda906c5ad255112ae4349137056e12ac3eb498993122aaa670cce1282937f62d5941293132a5454b8049010650d44c4920d289a518c5568aa51bfa0bd475285ab0ff552062328a9c9bfb0d3c6fe8aa714ba1d8415091a91b3d518e18b919aa89b01243e59406a823019c4c2891f1a5a3d2c1714989a8225134a1a8083152a2a5c53c8a9b28ea528c0248989155a116451f85ab24595136a1a920d010550f632b95610b8d483602488510fea169c826883d051e0efcad286890d16517c9065411a86a504404154158e7a1a24345945f20d9504602487cb2821504e19087fc9b0b0e846c2541190ce1fdc3fa85ab19c20c8aa06c34b057e054c17c829b1a360e7c1ce891b124631cc66489b7128a37d41ed8b71053e3dfaa03c73d0d121a2ca2f81b903624b6a670c73d0d121a2ca2f81b503564b6a4c4c06705f226246709246a51306c45e45287a8be49b6a6b920c9fe717747f951b19d5e3c9479c85dd13ce3fcea3a8acf150e4a1c5954f398bba2932792caf515e22b245808a81148e0e8478fd0691e82323270fc3192109354e19090848107020c5554c9d8cba3fca3e5c5a72789020e2ac8aa301062a9222ac86b0b563ce2041d43508aa020c4358aa709162ab4826883d076e3c7c28c85132362354a22acaa30f96020ca1a8049193a2af49408455156a214441e875f25122ac42d38abd1aca115264ecaa5193a020ca1a8f2510a2387a792cc9d0f96020c553848b0d6e2ab441e875f1e49327664e8aa49b0b0d3c15f90889acb21443fa4c9da86a169c0418d6510a232726b2c0490fe933fead090928f97020ca1a804915662be457b8afb280e2b2440186b70cba1ca4580834f10a220f4409875f144a289c6c289cb13ae27d42d386790d361e9421084570a4612da041d4350092219c93682f51536020c9458313063a0c7c6208aa329461f2c67f8a7b14be290489c8ab099ff197467f8adf150635945334cff90064a723e5ca8b14de294489c8ae6810750d44338049010616443fa4083952a2a94551943524da33fc54e865d10062a6c43380490f960c64a51899b13aa4f1404147cb9006219c0248dd50f964f1643385470ca133fea1a926d1536012454e88670b4e200c2d58cd50f972ab494e94a3062e2a6452e8cff0f9544e617e9138a6ff4aec53352ab80ce0d5415f88031232260450f891b1a5a48fc33b82e08c970adc10f822103124bec0df840704be192a94ec65d13362754041c08315314a1e1d090889fe73fcc041526da86a012443387f68f43412c3d083348f732cec5a086b70b3216b43dc526996522c84591953f165549465a4940118f9493ea038af6a1130be4033908920b1492e7fd8ba9a97228c2488c5dd1555020e32e8911175210c435d951d278a19e43af92aa80a301440878082a45b0c843fd520da2aa1c8a84bcb4915b2526c9364d6586aa35926adce35018d07163648a6c8093154c02440d5956a2bc45828acb05362922024c04901aa07146eb884710820a3c6ad8fff877e04ec4238dd7102e1c542e34f1985422a8c0ce8c7a9ce3505457d4d5ba45a0712683c8472315206612f8818838b035402481c51a0e344e42e8f3c9a0f012406a81c50ab2203ea4386f50dfa1bec35a880f22f64444a288761211a2ad452f8ab115722abc23185f50a5e0a8465bcba313de1eaa407d54b0e8a54ca3e4c81b1a263dd20e2c0d5009232dc0e2885d1036205c3e48261101e37c41c78111022a171c32b84d52a6e152a407c81b1a0e307c5dc84f3101e1ce20e2c559196e012406a86b5038a1c1c3818aa5294627e4551915d1ab527e655f8b43166e2cbc403865d2419071665b804901aa425c38089f9222245740e249f993f22cda6b3cad115762a2459a8af71642293c1d0829a92bf26144b48ccb136e15a47ff84988e1719743b08d6712be1c2c738924b086214bc9288ab5100e367c78c8a309ce32a0c7388a7e8e172b8c3858b04a4972ac44f08c7c92bf2b745788af525aa257a888d08d157927c622c8b3486631e5c32e924b22ba4a748469451156a297c9438ab9155e1d842fa8db708ca119c8888349103a1c9c19889f11ae5444615082f70bea1d842ef85db249e26fc63d872d2221493e3ed82c3058220ac4418a33114a1cb46c4524b8f2e51fa906cb0b27fa4fe46b149f9996e012406a90970e022afc5a18b2f151a29c4403865d057e24644e3891b1ae627e4393924f15a9425e06a8049240e1c3265bc04901aa1ad465b87070ab239f45524fff9faa18fc02d80111ffd32de65b8aa49fd3217440d88171eea13bc279880f2b0139f673e918b22ba21746ad8abb15ca2cd49f48b07100e366a6adcaad0ec23fa455a8ab11ab62ae27f4c7611bfe28cc4eb895f153225a421890969cfb0e545534e718bea3a626eed57d279d359e3b08ac715962b3c6add2d52a39354ea118738996f035402483950ab2462c8ae885d154e071654a8aa1152e297455181c5155a2a743efc7610bea356a0e2caa3153a1ad4396872b0cba2ab454d88070ec237f46cf85f51ace36dc51981c508ca332c4a78fd50096177c5c1439590b632da056c6fd08b101265528553015a0e5402487df286a0354aa586fd209a214441e878d051e1bec78f83bf2b4a04d434789c50e4613442a5865690f70bf451f40498ab2154c06a83950dfa1f7c05694570fbe) (ReplayFast.packedGroup 6 0x2bd4580908d1e4a0e848208ccf15b949463148627286a211c0208f7324971d143c7942d107d035655294d701aa2a5454d924b1a1217b48ae92510bba2c94a698b2aa4a3443c928524b8c52189c42980411e330edc9394d6f863e16b48604d098eae50d206aca9529ae35bc54d8e9f0bda0b2c2dc80d51baa423478c904128262c2c588924b1a11504e5d48b2b16862bbc74c8b352497203c94350418b5a006c3838ed90c62050409b8e2c97532ea496e4f1985964ddca09876128290356a6b8d6f15363a7c2f686270c52035454e8a971e322aac4238fcb20823a1c54c84631b6e1d7c41f874528ed3c665558847154e492c15f804114ba544c78c524b9c6e2a845518e9915310356a6b8e9f0c52189c6b78a9b212e211c165924b01aa0104a89c39b24e5492e54b924b154d537617c8a3ea49728fca068aa0a12f2ca456c8b0f1682503452b5041864238526b7ca9529ae3a7c2f68d6f240e375656c924b169135d684b8b289adf3a7c6b78f13155535bea6b8e9f153635d46ea85ed1d3e2a6c3138629109e3f7c587804116662bb43c284310d76347441f898f05020a1c4e48d6f208135d642786290c4e3f7c6ba4fa99236332468e4d75857e2ca456c8a5700820d2c7d487851ae93c4e42d8f129bab1c042d68dd4a29b13cc2a64c258e061f3a1fbc3f70fad26b615881b524c91ea62d481610ca91a56223803089ff1994331865d10063094398829f215e28945138a1f199627d449586950af615dc27f89ad0ec24a5227fc50909fe1ea24d6c12d0c1a26a44d688db111204941ce94528d2b1a5434b91f2984b200c1a582bf0bca542c8a6891b074230928a6c80306960afca8588871142246c48f88df120a21f44958cc9144a40bc092900f229a5372a85c8a1114a21f4477806305ba0b8417b81a2a9bb0d2c401881309d20afca6e81292a0f0e7ca2954dd8c1a26a44d68b8d11120e7482554d781062aa2a69c76118f953067bf94bd8e5a067c5ea508986be422278cc34b1e31450e35e9142a7c720849f14a05860a2812685c85d1a154bb61c192eca95f1aeca8e404d85860132311c7870c4644c4645883d0c5a52baa59c78710a220f4309861d107e050ca57cc810d6601041438725285a13bc969516385f2458a126c50904993c6617b8f188c9721b43254fa985f23ea2502c6cf1409060641081809a1716746854fed88ce3fb2322c6b70c89015609c8054815f1b740575329846a4ca29e0d08527814a2e434928aa44f1ae491351138d92444a030c2cb00c1072633281c88c8f1924323544d8c2a5692a18c3b12a25506635e9588986720146195247857e491a770c32b1dc108a601582289e1f1e3c78742098c3e0822164c2b1059141ce15f9072995f200c65753938ae622e282ac2ff20a941ae309906a935721944d552a9904250c28adc41722b5499618d92649fff1eac31d83d883931d940e4869c9fd31d9487a869c9c771d8c5b849f987461db4419495f808e40ba198d4af15c62b1c53f829b1489020e95480830092257c2ac833092bf457442e8fe91036205c6f88b7d022204543fa85c70cae169c26a854a86633ffc041915d2552203402485b929820cc494389f91c76506455e8af916462c24a0593ff15ce2cb440393930a5e4f8c3668431063228cc4af8a36a8334aa4041915d1ffe530419885b90092203494389f922ba38ec73eca990d8239f29c9d2a9010645747ff94c1066238ec0249287272538ee55f8b37100e52ca4fcd419014227e4684870b157a2be45918a8b28164ffc5738b2d100e01849f1852f08621b34519898512d2332c5d985690932424471d470b9a121d8438593e915ca2a246cd8abb0fb231f2385d27d0e1527e64fc8a8ca50f1d1434491c1a50e1a2a198c0490662513402480830662532c24494c11ffe457495491c1152a4e4e55291c3aa422a6c54e87611bfe28e44498a33146a2a5c5508ccb100e17d47ea85db0bbe15dc2328a3f02a647ac0458aa30cba1adc4a782c51efa220c14c8645114a092c1eb51c1964a2afc59b8afb16162b5452993fd165e201c32e81531ff628cc51b8ccb129e26dc2ed8577058a0b1c31f8df508ca21fc8e14331a9823ffc04192a900920cc446594bd28f5232e3a286890d160644210915d29a6470440388cb1e4a31447ee876107424e4c59151c195662abc5208a7b00ce0be4696898b124a470433548cb8e8a1a24210915d100e3c946ff8a33130a29e46968a3e86633ffc04192a90092535ca5e88cb22f6444435b8330a9af53047ff808322ba4aa4a0cd4191acd505640382bf282a2b3c56585f518f95066a518a95100e54849f18a331472253c449865d2831534ea098abea89b0c64a2654cb8e8a53ac34554c19ffe2ab2a5ec321289952ce5928abf16162b5457483a1199d51362d687fa9a132c24684870b160d27e655f82bf13f150567858d9ea8272b541d08e70a6ef2c4452c8a9315b62caca068b42a553481c04151a18fae39dc2a44fff8106211c6eb8841051e45747ff40d581aa2a0a041c55901053d5e3648a749d0f3a1c36486c114e13a1e57486c314c526263df81b70442087415581dc810701244c48083286a21ac61c47bf83624682041c989010650d47ab87bf152a21ac5568c471d0d1efe43587bf20993d5e02484ab88aa1cf467095270d12169c2a38f570956)))) (q (q (ReplayFast.packedGroup 6 0x50d45538e7d2082470c55644c58bda13125d4d4c3155527c6a1a8847106b462c53c47a1810617b43d09435072a13165498807106a13123d0c84f1fbe562a324d1e527bd12ae54385dd15210fde43682af0e7a1dec3e740d59552001ea6b800707ee2a5430986110c2a17b406a8aa522ba1f743ec865d15362ab425586490f422aac1aa84590dfa2a9c3b0882b1462310c63e88128f4319743ec89f1160d19261658c9d0c92007c1658b33160e2b9452783551a3a263c639907f1aea29b2255c86b0b4e12ac22c80eb863a1c1c3fe40d58fba184c30885ed0596035442e881b102e0d241308df1071e04547ef80eb15f22cf456992dd08b228cc48f8d1b14a216ac71b938881d721743ee865d1f2203ac3d0854b0cb616ac78587450cba1f644f8cb2f1b362b923d0cf9110ba190c3a290a515a220c45198459123e38dc3d040eb8e8a2bda06ac7dd0fb2184c30886150c6a17b42dc80d501d6010459e8ad316760994a05928d105e17942f38a31188624b4825955109ff22a4486908a81d716e42f686350c261f6430882cb0cba03ac4f884ff25ba11645d48a330dfa332c67094a7161d338696e8a3118860b2c8498c7d8e4e1a24a2f845089ff03545888b4315b62d242f384fe93e327c43248ba9a93a2c1c572882f17ce34724f8cb350c931bd467040eb8cba16e42f686350c26035416583910fba184430a85a713e22ab496e8459146628c4383891f188624b45d4864918fa03ac56c834b1a36295c19092be81d70b2c1aa90930e4e1a243458447087e06440da81ab05c200c4007805b01d6046263ec6650cc619743ee8b33293a2b441aa85e720961794a854ba9923e1c1c2d387fd1c6e0bd45d48aab06aa3096a088a3e97532ccc1aa87a093e33dcc39e8c7700810fdea6b80070c26184430a85ed07ee2af459e94b9146227c45d4915d16752ea64358af9157a2cf440382bf1232246c4a88c1906aa2ea464e84ab14a22b9c0338d2d20fe0b742188a6f05ea38545964ba9957a2cf440382bf1232287ca5c8a31166e48fc63e85e7215a20bc27487671e5127c67fd8ad287ef535c00386130c2218542f683f7156a2b1402089f122ba2ad416592a917522ac423194a31ac52ea695484ab157e1d844158a331bbe253a4f8c265158a2acc16585b9155e27c442e8817103609841c780f9022a30945588d1d1326276439f8abf0ec22ea2612c72710ba2b142d386430cb62afc29187610e8a2aec35b87a513e627bc4e589d7181219e4a5e8d4d22a23f824f8caaf04ca2b0c95489f11562118c68e8d631fda263c66582c1058628cc2f2882f074a22245b8897510fe132421288b293e34aa416589f1157e1d844158835906a28ca4f8caaf15864aa41658c770e4e3a5c5128835a946253a1fbd4d7000e184c30885ed07ee457442e8817103609841a482bf059637c41c7811513e22a6c41a854b0cb616ac7858dd5100e2bbc7d48c249e170afc5888acb161629243b08d1b187a20c241ac85d0b4e20d4393880715b61d1459a912114ee390e38387f4906b0afc4cd8a31106a2ab2626c3230ff920d6a908aa70ec220d25d4c6c1197d27c642e8fde8c87169c78643f7a9ae001c1fb8aaa895732743808cee87ef200c16586150c22184c2f68ba9153621ac1fb84ab0c8631344f88dd5160e1bf4a2a49f19c6e1bec4f84c4d8956200c62686fd0e0e3754583464390d61154626831d0ffa190c2d3801f00820aac2028c81043d375615f8d6308c64fe4a698aee989b200c1aa82bf0596116462694848957200c15f89191336287c51885e7247e285c2f2872922962d0a1fbc80305962ea454d82bf193a0fdc54e8951132a347425586f50e022b92255ccef12a22654255942e99df169c2a39137003a46d264ec45502d60c7c2d58d6f1ba90fde1aa82bf07ee1c0c3808c9d1492299c95d8ade993b200c15f8d632556118c52243f78cd20d5415f82cb07ee01045248c9d15be007c325937e993b169c63b913721821c9c6778a6687ef200c43582bf193a24644cd8a1f1462179c91f8a170bca1c9c1fb914b15dd0fde43585a70a8e45cc1fb90c09bab1c0c01091b69aeb1c0c325c31d0c9644da5d4c2bf17522c4456588071e163fea677c2f5137d309656d8d1b14b12ea615f82cb1baa200c4a889191336265450f8a311a3a424c0208727184a31dc5d48aac98ef219c380854719dd30965638ffb15dd1e865688d1b149d1c2e1568c2481ab0afc5648b0115fe0d2c40383a1251a3fec2748a31188624b43d04007a9ae0354552870b22ba52a4a7687d924a21c2c32e8c770596423454d86650cc617b400390411aea4fd42ee8f47164935d63ec8b491e7e2d02003c0071d3e2ca2003c2cb0bba2d245a0910f14ae366c4158a33130a332c2ed94d11faa10dc045800698ef1d5c16595750dea4234434831d056e39e431881431c851c2e54a92511d6619741658d751d6a42343858c77160e2c3c37e8d678e8a3f4c8aa871e8e1749441658d75211a1f64792865d0b723ce44068d6720821c2c37e92868e172cd43858b2e9acf0b2c84693771ace1bf44654f39859642343ec8f250bda3ce482095211fe62c947a38b2a9fe71f642ee8b49199e2bb279cc7dd0596425c7f98f389aeb494432e87d9240e0b2c792908d0e0635d48208ce12ae935d616591b11ae93c965598ac915e2) (q (ReplayFast.packedGroup 6 0x459a21bc8cf119a31cc6649167086e3c6c4ad82c121ce00a2351c01906d6225c44c800508ca198c4798b8d0d460d6c87a81ca82e718ec54d817114661f8406a8173213e249231bc52f0c6d249655688d18bea49646dc41738fc2035431d8a9b02e226cc4f98a3302e6354c54c4637a2d21eaa0b9c1df213e28fc03382f902a618dc4c0898b17b2235c492819902e602cc0458019112e21f433282c10d3a05e46b44637947e054c17c806703be19a431b8993132e276446b819911a118de0ef8669147e019c17c81531a5a176c210907f1bea2e2c4ed88d5016600641b5889922ce3dfc31b8ca927f92e2e3348199086e256c55685f523d627e44444171952e29e4550904117161b0c0b88a5c91a334b405985db06d505c6665904117161b0435a87971b8618ec4688aad0bea3f542bb808908ae2a64190801b0b5a38b421184bf02e2111c01e854c91a32a6c8208b8b0d821b0c6e18ccb11a2261431d8669147e019c17c81531a5a02cc2ed836b2282459a5c5caa1153641046e18ccb0c76452c8a4866922ca26142ef89d7033223fc52e82f7054242742ed90c1002e2e2c2b4419988ca555a00bc8971142005c0cc81f8a183275c48f8669218210dc86e895b05863d540145165999626144eb88d100ce0be40a981731a5a02cc2ed808b2182459468e8d050bea29da8b2c36b213a3c6a8a5cdc31996452431d8a9b1b86452c8b1cf251531452e0ef89d7199623444c28669147e019c17c81531a5a02cc2ed90c106d6452668e91418bea2ab21b5c01906d610da75bc4631d6d43763348f1b213a2972860c46508161a6a852c0ed068d427e5f68910a0ff1bd450550418c762a6c5508fe19222371e7898aa69b872a6c31d87e101aa2fb4ac54d3b877a210268fc42114152fb6423932a8c7729e431d8aa293731adc2fa865d1b6e119423389cb1996275ca5e8bed2982177c7ea9419213a22945b8808f110518ee31d8a96879b28cc4f989b3079a18fa31dca9d0c762a9247ec14d0c7d0f3641983cd0f5518ee5508dc3153641fc7f087e101aa410431d85f50ec2177c74c88fd1c6d18ee69d84890c7523f652e82f70542427a31dc80d065616e453b82f70542427c4a389f311fa17cc2fb863b0eca2dc44dc872d1efd26e635b86371ba518ee15082f70d6e371c3d587270c76459247ec2f70542427c4d9819d0d6e177c47e87650ec626e46b98bed297a1e6c5c693d30c7d26e64e389d11992240c2bb869903e123f62ef82f70542427c4f9819d0cba1adc6e38f8f0f5636dc396852908ca2e3445088991372347c47e898f13aa45240fc857916e2023400b4d1f9336274c68f509f833a1adc4e5898511fe247c5f69141298207e40339218a0832a6c6e1907f2082429484f8d3b8cba1adc5778e991b4617cc2fb896712ca27245ec94c11a7647fca5750a592d22a646d1c4631b45410654d8dc320fe4104556909f8bea1d842ef8e36a12f2724a6041eb82e607ac2bc504189123c940ef9041147d370e6e18aa6a1271d846e3872d0e560a8417b86b70cba272c47f89d70cfa45244a08d4d213a102421a895312b622b443e8029074a0b0c1ae8c7a9b8f371c6b9507f9fc21f8406a884709bf137c40b504191a2247c8b14ff385321e9a7f0cdc31f2237547d4cb3b17522d227c8c7e101aa3d1e73e8f3f976e3c3479cc0411d673acc07990dc9e4b16b4787c70724593c360788f0b8ac24ce45cf4eb38f1e08cc78784d70e4939f626a878d178a2e8271bc65d0d6e36dc23389f31466176c4fc91511c2b22b484f88a09bab49a46ea85dd295937569f992689b871f8406a943510b646326c0c82f10560e6c3af8ed69aeb135c9924d498b4e1bec3fe48618106184c43088cb954a45744654d07a7a22c1a64ed24f160121860418611062621ac30a880f80820abc3bd8647080e2f34a7c8e448f933974a1444ff952a29e440787c909fe2a923e4c85d0f9113fe4308d070106327454d861318ee184455595210bda4b745188a97125a310c3ee904b23ca0d3c2f394e90bca0ccc3ca826509fd218668380830bda3274309861115362a7496e8a33199634745188c4318ee2a9c4cd8a9715562a6416382c523ca179c85786fb0bca1c9c452868908a2220c21084c310c1341e04186110dea501c670c8670b4e151c3fe9193236932760418613155931f62d389e8901f2a9453c87df153a020c309880f18ef200c4038b48901f020c309880f119527c6a5f8ad091972a9c6c08aac901f020c30986110c2a17b4a908aad105e28cc54b80411556332c9468d1d0e4e31dc54c47df90ba462a3d0c1b70f7e12aa262c74529d654e4a6544ab8442087413f81dc81ab2aa406a8a9b22ba562a06acaa5152a131432e80d50f4227c4255880f0fbe2a8a407c0831d6a17b454d8dc30fba54844888b2b16523feca748a308957020c5498a81095642349fb880f250e410446549f18106189c31489f11a0e50d24f8ca81150e4fdc02085dd1522211c92547a18f420e54a1a47a1950212ac78993f6898b2a9454a8a9d1542035404189f1098a50d43d087df901e532a3d0cc7d01aa020c54d87a113e21314a1a8eb515462a9c54b8a5d0fbe1c9c6a447df8fbe2ab263ec0d501062a6c3d089f1098a50d463e831701063acc40781b70f7e077410c82bd04b639d263ec0d501062a6c3d089f1098a) (ReplayFast.packedGroup 6 0x185402082ad003e1a8c51182ad0e064c8443387f50c82276c3ea470b84be06fa105c017010a219c3818dfd003e082c156870b062e087c0e78ba08e17021410582ad0076005c43387031bfa007c35193210e16288e1cd90df27961f5410f85231bed1c2e042820b144603b472e801710ce1dec3854a2394460d1a4edc03b007e0a248c18347067e086c07683988417005c04288670e0637f410583170ac237b40d48b9e8417005c04288670e0637f410583c5008214fc4ed420b802e0214786839b10ce1c0c351932104163974a9885230fee37de17a8aad0d772a745558a9b152e2a9454c8aa314f2416423184310d7649ea105cf0d0abe005c04288670e061a8c99087f71bee082c1018561286e4d6c6ba818e9bef005c1cd88670f9e1d7c5568867153a2aac54d8aa515322a8c3ff929d08c61aec6fb4e8385021f52683c00d1ec11a8e04280170d46185430880410e7a54aa4edc6572ac605b408a83408d47005c04286a313b5288e2b0822f173d276e433907f28be157c22685450ca216aca1e46a3a0fe3c34a2f9422810b005c3f08085000e13fc53c8861002e1f8400384ff14f20c4c43580830c2a1844351801f24ae276c6838a231d060a04a16840702d23eca741c40107fe05a4141827d1f661c7a511c3c70f2a288c1ff4d07979a0e04268874725b5021600b8d0710d63a0c0428f908d47115418f816b0b5646dc37e8020810b005c683886b123a4cc40428e9106263884a1881b926de0bb40188113080d021600b8d0710d6247499886a3188e008482d85c1123a4cc4308856108a202142e18fb302d2046282dc86b063e416a84fc5ab1ff21c343fa509d802e41067c8902b90ba137a7aac85d2655341e00b86a30c2a157c2b085c30b82003c5e290df26711a8e00b8bb90d463e425d2cd0716111a8e351898109aa247461380909303157c2b0948b1302171a351c01717721a8c7c849f193e22b4a351c5610abe1a8c07685c51f66522a351c017123a157c2268f551772171c26a854b174a0e6c9e590df078a08cca168ba10c42063c7d981ab022a194c2d586a29dcb44041ea4ba5a672564c77283470e322e927f0c68d04be1a227aac01717723d547c84fa9826a00f4a1190c70ca53e465568ba915493d5600b8bb91eaa00f401d879501e2157c7c881db1e1a0e6c9ad86a3952e3a9455682350d461c7c1a2818f0e4e0d243418aab184b1ffc71f8a25143e30244168fdd184a2a6a7c8c55f0dfa557c5e44f55802e16ac0b08f549eaf0c847474f55807a24749b84bb990ba206c40b8e8306fe2e6c2798bb90cae1944a1b85ab02d93c9e5a1872916693c6e5458a9315224a6c5444f1380ce0b8275ac02d00561d72716cc5b1669385e18e88691c2d37761d882330685371e0ee821e9b87217c74146218c420d126dcc2ad043d36d603380b29aa712fc25e84f10a99350e3d2852f1541334e18c902a993b2ae457a8acf149a2a1c1a58d1a97db0c848154b8b9d722a524eec65d17aa19f439384211bb9276e37e83170f410cc61988ab093173a1c59b8a6f0db62b9a488c25d038118f69028014802f156454d8aa10c7a005c3ab89108c7b1f8406a8f470c7a005c8ae898b132f2ab4a618aa493173ea431eca9b0c7a2a8248ec91d174118f62ee863c930303b47d9495b863e421248ec747292518f600b94871555005e54e87e101aa005c31e88d7974208d43dc93cd0ef2010407883451e4e0de23dcc77b04664f3231ecf910c7a1f8406a80171742002411a88d710ea24740c787b903b60a2c1468e088f73249418b8ded0f723362492cc9d15f11ee693485dd0f722cca48ec7e101aa005c31e8ba111ae21d49348235032206a40d68ec125821c9c2778bc50ebe3ad42e380f121be38941a482e50fee1ad4555891d1c7e4fca48eca25143e272c6048d43167a2f5459a48d7846a00241bd91ab28060d140768b7d26ce523476048d18ea2382a467c1b1287d233601581b9179518f600b87e101aa18f4a1a489d86321b7a3d1c6fd28c51b7e1bc91a305da06e403c80308d4706c411a953b0e921d1c960463d8e8a329a31dc68f01ea1a2a00bc017153910de36090ec802f005c552417187a60f641a4863d19a6207200bcaa1153617743f080d50c76005c555875f0e8a10dc38e871f28be08b411a8ba4802f18ec3f080d502e228cc00b8acf0d462b646a18f4715b51a8e5678f1317da2b5456d85f510561f6421b8ac70d8236e221bc7450df605ce34484472659005e550863b002e2a6c3f0909f01a9005e53c863b02e605c451989f3002e10dc5568d431eae234221bc4891e26371c743852f11a21eac1508a76802f05c400b8a33086d005e0b98171153618ec00b8dc686d720741a487a2802f005c0f5c6c314b9005e4068a3313e6005c8a089f31366251c2ef8a3f05f2054c0f5863f20c20234294916927321e9a00bc6690142297455682f71ab20a842fa9151105627e42ed87ab0bbe1f6c2948039115a278c39d8f55123a005a0b9ca790c762a6c0b9836b0d823f8221bcaad1a862aaa1b5ca9b0c761f8406a909f02e605c44d98947153618ec8b18a3f02a60be403381df0cd21f841b589811316332446b8df5228e02cc00c8897113a22b44ee86df05320f641d18aac86d7077c33491410bb634b42ef815305f2019c0f5808b086e02cc1b586a31b6a))) (q (q (ReplayFast.packedGroup 6 0x3ea6159822104be1f427abc31523350966200825908093d5636b8ae69e734d5c3f34f0d8dae2b92785c6cd16613b065a086cb16653ade15883fd03fa098a6dfc15f1b7d3a2e36886d314c53a0e0e98f3486ef51941bb8251068938fe20d86aa9c3312043554dfd909e3caa6fbc5a51ead37b66ab83bf190249aa6bac5a118c126be4d7863e996f118c2978cb69adf16947fc4d49a9f62af2680c5a11c852fae37d8bea99df1b0c75b4ce18f164612652c48109fd313642e87f4984b1e2c3924b97800e0cf45cb8629077a38a25e9c00d008212043c98ec4978f0c644fd4b97867a2e5c3138f38972f0cf40038bb9172e2e825dcc3bb25991f2e9f883d28b871ee49668040867b024419e80f102863c2a19ec091000e157c2b08559067a003c3e58630867b170c2ac855f000e184419e8ba0972f1f2c0204a2383ae54224c0c57715391aee28d851f0d550cf6020822f068e1ee414786ef09023b1213fc28304fe1ab2144c28505121ab2048c00701221f2c5d040918d76001c04888670dd23e142af855906791a8e11687430e3d0cf63fa85a7090102460038ba10012003404886ef0ab2120419e864a89671e2ca63433d800e1aec5d080910ab21bbc37186f117721a8c11a800d001203c41a2834926521d7c35384b3031e0cf41bb8ec08123001c35d8bb917421a8c11a87b901e20d141a489810ebe02441cd8a231555276ead08aa289670e6c00384b313b616ac7d449db93b6288e55687ff105a28c45538c431c7e28763948aa28123001c35187b9026a15640068009012251342d3868b0d120624329849b0d61260611a86a30f7203c41a281350ab2003435586ad265212040c4868d0b4e247624d86528d473c3435148d78d521f42430c02d1d15203e5568aab2976431a3e5c4d50f122f123e0c03f007a0f1235dc6bb28691ee627f8c81178e1ab235dc6bb174244b411a881d172e0d123bdc85f18911aee35d80070ac21e2450e46bb8ac2001c786855f001e1a8ea2d8ed68c97516ca634643960e2cd49f4857689ff1ac48c186aa896712045e1800e84271e246684091890202445e440f58a32145435540c58d5a147435840919e461ac2041c31917a5001e00b80070c26020c8268851107a1e345db408590ce1c0c6fe40078ab2005c3f080850122001c27f8a7910d60c4c6a488608123005c0428091018a35bc3808cef0c224a2a062c0911b863e4400b809110d602142d38fae8123005c04285a701221c040628ce10c224f12079c1350cb1031600b808501221c044338547018a1f2c30a90df1d060f12062c017010a169c048870110ce1ff42a38f0d0f9618448da80f3189a031432140f38e02084c020877b0fa9024604880f3002e40ac25980f50c960de43ae802b1c321f02325c4d1286e437c1e282870e4912ce48e80f50e924b041198719286e0f1207ad42d291a54a41e285611aea50da079c0f5012212cc079837b1f2112ce259809089971b0c6ac44b3923a564a07ac091002e02142d38707062e1ff43d1885d1f21024600b90410122005c0428f5501ea2aac556839b0ffe132ca1687271f6603b4259862089971ffc1cd83c5007a185407887951bda1c9c97084b3869231f471f82f5143e28ac6048893105a3f7462890db154e12161508a5c81eb03d401d803f174206aca7840f5802e02441cd8f55010a03d455586fb078a00f430a80f10f2a37b439392e1069231f417a8c25155903d62d3801b064250e41e2803f01e9082e3618e0c81eb169c383801b1bfa0c848da864f236d024684e8017010a1bec7aa820b01ea00ec048420b81ea2e849678ed681eb03d400b4091807e08cc105828d01223294242409181223892242d4671ec1082e1198e088123024425940f59e1a010430884d5130102464e290a50731021600b87e1010a219c0488007010613fc53c86110c2a0c4c40740918416021400b886701220ecc1d880412a1e14fc3bc88d701ea14fc30887d507d2195a048c08501221dec24241c59a0207145724485810a41fc048c0851446021400b820b0122192a07ac53f10ce51b407a855f0cae12140b484cb00610246a7c80908c97005c433950f1e1a010429f88d70f99190643387030c9637f400f420b810a082c3dc8640867b0de419e84ef0b8d03ce1a0833f01da03cc49a9366838b0714596420b8c8202143bd86410416021400b93210d46219c82d85ed21820e6c145828715562ab43ff882f1462310c6fb86bb270d37de55687271c7e0d248e58df6a1bb0d24863c7ff105e335c71f50c18c82021483fc2330e3e429472e505b8c82082c042801726421a8c433944107362ab482d86bb8a461aea82dc8d7270d1aee54b8a79250a1aea6fbc03b007e157c3a1800f038212ca50eced7173d1f0612f951e8c83005c042950f0c8228743e087b7078a04d47f347c1943a005ca878641078a04d47f38085002e190450e83c50f8237b62b094371aea1c7a50ec085144602141058f0d1bda287415c4ded802e37b429f80409bdb005ca8788670fa6235ea988e5c8c83021446b864094473c3498a46418416021400b88670c820c8c3fb49db95fe2ccc5768a9114ea44e452b4641810a005c43385ab0fe9082e042801710ce1c0c6fe801f0416184430a8041055a276c18b87fd043e190414687d493b7021400b932110ce1c0c6fe820b0c22) (ReplayFast.packedGroup 6 0x35442c884b1e7e184c02485530b72156406cc63510422aac54e8a97152a2a9454d8803069e1afc5ae8a09141e281c62189d91992479485781af0bca179c393872912e22a8c06c87dd058e0b145f4887d099211943448421116503664d3890511b224b44cd86630cca21f48178125201e0364a3845c381aa215455380d510aa21644258f3f0c2638a41cd878715562a5c54a834f0b8628245098c4329d2224c8f294a32a7a1c9c3948eb31545170e42c87e70fc6079c35a86cb0b862d3a759c6e71ce903ee08e80fb20c5395e5308309148536ee29887a49b4f0a5c4564b4f85ea01045a7935716aa2a645518161003616a460a87bf019e034421f804e9b47478c6f987a49acf369c6e94cdb82ae0f62502c1b10c75265606a861320d60a3c42047739cae0a3c41e46398e4e2882313c15f21f903562a980d5286917ce3788d4e898b106c24040d58aa6035400386270f0e375a1a9c9950af503562ac80d51551095e9099032835f42bc66d40d58aa60354a1a4171831a075a06ac6271e8e03543c693411aae211206aca9d0c4e3d1c2f9878700920354a3e84c51fa6528c5a781910fce2824639866b069206ba06ad3410c4e546c2f98787169a03547a390190fc6281c6648a0f13b201243af8a9715422a945538a9500822a8c75994af242e197454c81c306a60e7413481c714ba05c417a825726ad05c65098893141e27d40b8435395421f8c55185db02362a9c509889316e222c445688f706a61dcc18286388ee7072c0bb8ba08c730a8450283db0e5a05445c645f39e8e035431391830abe40642f98049090e359c7a3862700924d0406a83bf2846046c1cd951b0aa62d343f18a0f140e284c447896b1992224c54b8aa1154a2a9c54a8aa31d66368c2ed8a990ee62ee45aa8a5d002236ec15081c703ed17ce7a380d50be61d146b3954b2a9917ce80c9183268203547a383bf0abe0e6ca8d8a9715422a9c54a8aa30d961f8c5038a131992224c2ed86390d5a1aac22b85770be648b49288b54a45b046c82f916927ce0f641e98a7902a60d249168a3e8c734064a8d8f4723060e6c9a080d5077e157c5538aa30d961f8c509889315422a5c08d9259090218e43798b54a4b34d0406a8f47077e508c2a983932a3644542af839b24c249449308f47152a4d04a8d85532a1a1c4ca9e8a79268e0d24916525183a24d6a31cc6cb0fc6284c449905f0bb6281c66484570aee17cc8b4863907b148b62b08f23103a55ec17851838c4e2112742ce8524c9425e07083388efb1df442b883ca0eb2c8c69e8b209faf41d494b42578036095a786c1b7062a0baa759c4671d653c2e3d387a509c245a2783c1910c753ace2f985769d4f1b5c36c8a629bdb10c4a0d4225844a2cfc8c18b2e844b3a9c1128a7297a718a459f8b75965e1b4457446298c523c2c57549dd95ea2dd459040d58ab2189c2a980d5000e4b34145855f007e170c7eb9260938321344204773872644545dc92b5096d035606a8f068c531b2c78645f79a7a2a8a06ad01901aa562a1a9c10b1142092c1238d4a81ab189c1a980d526822a5a1a9c78517a5035606a803b007e1e3c31440d5954e09942a985730ee640647598627009203545a6878f15420d4c55287e31426224c507896b079200ec4e085f70be62a5455185db1b462a64422839b1b760bd4182935714ba006c6f649c184ca154c2b98773203203543138aa10fc6281c6648a09142226dc50789f5139201242bc85770bbe115c2328467154653bc32e85db13ba2dc48b48b8d0e5a19e44e087ad0842297429192b693bb0534046808f0c7e28fc29189dd0322451452e8315003633a42554dbba4a22dc21a9c7e31412284c4498a07199231cc5528aa106a617cc2fb8a7916e21f8c504909715450d4e1e4857706a62a525e9c84910792ee688a939e8ee715cc132803f0c4e208434992cd0f2636ec8bc828b050e40642af933f17722b445678ad715aa1b2c3f18a0f140e27d466485db24c2115c24085770bee17cc01c8b7113d61dcc2e1871f25d61bcc39380f914c21e9c14e8b8c9773189c9668bb90abe40646dd8aa1245a2aa42f985f722f215845e95251a0be45068b48b8d069a0f4a5e9c03f0ae61e4c1cd82650076003c3dc8bd30d6a45043f18a1311262a54a9e8b71249f176c925c10b069a2e32916c627259a0a2c3c9803b007e1acc3dc84570d6a15dc4ca8a1127c12e9e37184fe8c4f189c5d34fa58de233821a9c46706a518a63a294b11741189e3c786290c4e157c9ad93450b821c921a9c57929462d3c53c834b06a60b747d290231bb548665ab87e6a40b479455951ff88ae2602130c3ff080a4cc45e68261022a0e5a8e5c361171d470e82d8ae70da22cb2820c52f08be34fc820863e8b8700ec01f85c2a1ab0ad43e747c58f8a43528d8d3130fc9463677887e6a30b1ae455151838da629c28b2ca750e5229c28b1c7291555452e0c89464a2931bfc9a9503396762a2c8198abca28f535453c4fe18dca3f82744c31b1d11450637991849b0f2a8451f8d87152d44b68528aa4a1db2c14a578b20a1cf479454b50db8e4e1c8286ac27d0e3d43062cf90d4a14b1afc3628ae8a13b2cb45728b070d8a32fa83fc2b3036608822bac57517b5416e35c86c515c93d5635f8f54a09b312c018881d04ba1a2a820c14d22d13ebe69e8bb52609)) (q (ReplayFast.packedGroup 6 0x57c29b84ab016918be6d285888a6f33a404b801b06360254066807300fa016c5a88cfb0c62012400b805f0c5e371c15880310a6e1304210844728762d34a0d89249b8f33a404a801b19f60c6c066807d002e017c10f926503122e82674cb5100361bcc23c84bf0a6e00c40d9c1b305624992318c097012a006c18d80cd00fa33ec675462f8636006c15b853d043e499425f818908e2003a164c097012a006c18d80cd00fa33ec1648ed90de61c1c1fdc05f19d50b2600d831b012a3a240af84ab19f60b241fd44ab83524e5402043fb80360c6c04a893701990b262ad80b98c5e01243184097812e025400d831b019a01cc03e8b51095602d620e800e812f006c18d8095019a01cc03e8b510956003c1c28cfb012e00c40d982c90562499437981dd051a0a149754097887612f425c87050a6e453440e409586360fec04b838519ee0bac05a820d012a0ff204bc0b9012b025404c80970636006c6748099012e0c6c2ad800f03524e544ce83c699d30edc02092770ab60f8465cd34d001d2d4618d80790177059473740b9812a026404b80b90636006c05d855b001e06a49ca804108ee12e429b95028177025404c809719720c6c00d80bb016a05945a88041241a10ec00781a927292d4601f9301001a10ec0ee8989859200c205dc0950aa20fec37f84210e0e32e404c87050d6a02e418d801b1cde016c03c80bb0876013c0d493950082127c492941b2875127e3159374812b0c6c04a807d2605025665c83fb0e0e017c35a80b901120c6c00d8095236e05ac05a8cf724f5017e024805e812b0fec65c80b90636006c01e809502be39bc03c8989093e1294243841b027e02ec0a0865316a213dc5be8cea931304fc05d87070d6a02244c4804f087612e42a084f309d62d4493d8cd1870a20724c4c13f0176050438386ff0e0a1ad404484ab1c4e334425c91151311334625586b501120e4c4c4cb5124f512ae0d4838527c90fee65c80b90636006c1fd803d0132057c4c492310956003493844ab81720c6c1fd815f1cde01e404c8cb9003600f48da8139027e013c66884ab097a06cc174841b006213cc1a0926c87f732e405c80890636006c6748e6f249a49740b58c611b8e010423b8ed90a3a027c0048cf7095607740c8821f056e0fec1f488431c59371e05c924d19720c6c00d82ab24ca087c0d4922d012e3692674ccb901720c6c00d807d00e601e405a8ce9009e334425e8473013d33a600681a90f7e33a4020809f08ee49ba668c04f08762f3401882b11b8d32e605c831b00361bcc94e8cb9008211e492684bf00e6144c643809e99731bcc18d801b276602e404a813f02be003c737847500f212fc25e84f101772f34acf803081730c6c00d85ad0b5202e42d1859719721bcc9d99181017600f494d8385179a496488240bb80360c6c65c86f3253a334405c80bb0b2e168c2d485ad008211e49548bcd25564a5c17952ab979a1bcc94e804108f2460404f800b19ee114c20384bb0a7a21ba954ccb90de6006c92c928aa53b074c155821ea20b022404a800f08ea12ec2af854322094a6e05c8cb90de60c6c00d93b301760bcc9288041012a04fc00783fd08ea4a5e0fd86b0a51711e4939c5370975496665c86f30636006c9d99272a3034604a414cd199721bcc05c831b19a20bcc93283dd07e644c28c0c447182944168828e4716662d046d88b4499a332e4379831b00364ecc66882ab03f64602668c6f3043e074c66883b9028238a2668d36919a146069838041012a46040074cb9863602e465c82ec99fb0124675ce4715fe49645944cb999d6012400d831b24ba02ec2cb85a30b5216b4044838525164a5c15b885719fa498c65c83b919014a5e5a6927aa517012435a927ba7c244165038cc91c8e2c3c594910b163933ae00d831b017249742cb85a30b5216b4044927b19d60bcc1c29104a4bb1bfc4c45105969a2494934943b0fc6281c66485dd24b933ae6759104a4f702ec18d801b056e1c1493192650312371c5e68ceb836e06442cb80b90b5216b4044831b003633dc71687050a8633ac93d4e2d969a2e94934943b0fc6282450389c9199215e492e8fd527fa38b459e527b835212ec939c43b24d7015c00752598b922c72882c597279206cc05c80bb179a44126e3cdc724a300fc01d82ab043e32041fe524d8636006c73784bf097a0594278920d979a4e9c0184ceb8636006c906809708ee11cc04c800f19d60102906c31b0036483410f9265031248b60ee803f007648b2906c457011249441fd920d249949460448d4f249b0adc18d8cf71eae2d34a1d90b9174b2e94588522d890e460e005809ea2072c042e98b1ea1fb0254835c15f1c61418e18082c3249940ce3728688a01f06c47a3c55528f13cfe1898ed29bef37dc010807f0632169497f80d09e63217440b4e7d85da468c03f92d6969f2e042b44a1b8dc6031499f4995952a48fc53c4613906e20e40a245c3a3a6453c08b8c4a81ab042c16e40498aa6012400394b301a9012655480d50c26170c93a85c3009203543098f31154d09ae3a18a1b0f9d01262e1804881b306e434540498b72154c06a86131b9a3cfc024826b0ab2036478c8209008109ae06a8613132a210402080d520d609aca1145c381aa21642e1803d007e39f41df910292e313842748ea88b87035442a85c3154e) (ReplayFast.packedGroup 6 0x216e95a8ca710b6211c42f885d06f646ac1a2813b25760bb42a9916e9a8f294459b8b231a8e2b9a95dc3450276464c3f787f119d20f149e5803f229a15542a885530d5a46d48b791610ae14ade3a68ca6a56b0dec40d52ab86f60c64176807916fa329a500c37b05d60bb4500893500fe4cd48d552a986f60c5c94dc74b1cf949ee76c8d52a4e73cbc20e86b0a4e317c47fd526f8c321dca934c72d29c22692933c0131b8141be3a2906ea4cb1b144488d92933f267c27488a10bd209248f64d8d8bfe3be46c68576a4bb0bec82c5259849e086a66ed3bb00ce3372926c5470e0a12fa918c2b70e0a383a916c8050bfe366a907c5a10481483603d816701913ab62a08eaca35f00ac11692eaa303118c96a8940a2fb163c23d8588867b11ec20c926e86632bbc2b2863506620cf42e48ae092d314bc367921f1f2a25bc4b4889313e64d3c41490eea20b3bec97486b0a1fb06dc3439075803a1302075c86b0b4e03aa400c80120d141ae2fa85ef20d32ab4801c049153d33be5528aad0ec217c4402882a8a6f14dc6774fad90a63c6493b917c9b131ffc2fa8d9a913f362444f4fa9947e2a5c53c8a9b1b0a3dae54a8e858ba63a12766c82f10563aec75bc39b0ebe3b5c7a34e85972e2a7a71fc07708b9386671f80f51c31391e7668b489c5b2c1458785cd1605382e8388e9e9c0b2aac6ffcaa11bab01248014c698eea1f421cac48118d20e545558dc7a0e22a826d2c00d1e5d34362188a9898d30e54a1a84818dd2219c6a78481001a343420d87750d5a075c144872497cb2a5c8d78aaa89031ba44338d4f17ca30a43fa85a7090231a2674c345067e04ec86f4b5187360cfc603448189024db401f8b5098d31ba47c24c07aa422a525dccaed08622cca5a8c77f2705235e56c87bb8ba62b22354d24729e641f234acf6b1541190e0d58fd28c6318841e2462f954229e451f8a9720d22a52313d4c50061150e395920e8a6f259466491268953167462644a383123cba21dc19d0d9e1ca46c4424190d231a20f0cbd50f4e48a412081e129c50fee639899b13a60b8c161887d06ba2282164c6f10fed097e22b926684a33eb403e8f75088a15c20fdcd591afe37fa0dfc88912c615e42bb8ddb000611aa0d9c9ad0d29025e00d831b253a06cc2d185970b52025a0d9d4390081025e00b81b300360c6c94e8041027e057c063805b0276050c1dc839b012a02d404b84750d562ee425d875f0b8e108476f81fb130615a454d41b383660ee43dc41b3935a309c0d940978082025c00741b3803606cc18d929d078e057c09f80c7001e01c40df803083f728c44198aac837f111c7d99032836711d421f84ba818300c46258e0a816b014c043409580360c6c94e8017056e4edc932804102be0254015825f04a209740da8eb7080e50e409f85a3018e021c97380b50d52128c7d440b589761eec38f40958036005c15b831b276e49940e8809502be00c40df80971e4611d421f84bb016a189c203813f022e031a05ac7c32065025e18d807121f90256016802f0a8606fc223875311ae12ea00bc31b0036025431882c90de64a749d981b30062005c15b93b724ca025c020815f018e01cc05a84751e45025e2a1928b0efe13d43e84017802e168c31881b300620254164801b06361bcc94e85a9012e01cc87e8041230238c423c928b177213d4060821f03f60dbc7e7872100360b24379831b253a025c03990fd270907ee18d809700e60bb2060c3f105d9025e31881b300620b2418d801b0de64ecc04b80c108ea003a060c631036600c4164831b00361bcc9d9929d012a003c21d906b002e030431881b30062006c16486f3097613cc2d185a9182a2ee4702831b253a16b421d86b107f60ba40fd83fd080e0ee443743fb83660b2418d801b0de64ecc65a92da83670b2437981b285930fec1644471899e1c721fdc3852afd0b2600b85ad0b4616a418d82c900b60fec23882b724c614dc17644718592016c18d80170b5a16a42d1801b24ba0fec2548191169a11c459d8b33168a2bfc32e8567239d11c600d831b24ba005c2d485a308e201246ea4471802e16a42d18e46887710ec020847124e514de164805b095207ec04a831b1c62057c318920d0036497400b85970b520f7c1fa84ab007e0a3405c8e4510863e42254c095063638c417983f124c90b2600b85970b4616a42d6831b00360b2422b84a90946497429b82b724c6070c31788571bca12aa317d4cf0c5e2bdc57c86b91a7a301c648462f8c5e190c83a94050bba1ae45994643940e332432186b9280918be3f18a0f140e276466486431922501229bcceb169a0124492943b174a49a43f18a07199215dc2ee9400859318bc164803f002e168c2d485ad0636006c92e85368c63025418d807902ca38c2317c31b0036497400d803b002e168c2d485ad0a6f0fec25583fb05260adc6758b4d00922494a1d92690fc65014507941b13ea108425d8a550bba148c88787aa89570c6c00d8e85043d02d618d801b20fe02d401842c980360c6c25580170b4616a45d08cea816b006c2a184bb012f10ec0074017812a0c6c00d80cd19f62d44744807d00e6057c04b82c90a6e12ac31780b519d233ac00b805f0c6133a629b80951d12057c00d831b0de64a740204631a36a12f46a984f120fe00c205ac09500360c6c06680731d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f448c587ef24ae2da29e8c6430aa241b63a286891fa64a1ca2f885b20d9190e37e86430e8a3f4c3448441082e4f42a17d42f15f1190e37e855d0c86003aa17cb170b922c8aa0ad1311b9a050c8b780b89a17481c2ce8d0b0ff13e1e2318f871a39504e2ff8a9ea823298c5338d1d14dd502e5518a7914ba2a6c51f91391531501e3178aac977720fc0a1883c8f0b010405c8785177550161dc8402a8072c242ff8b16926724cc58a52a1805a4a82a00d59110814ff60b5886d080d234637b88d0911b079c4468caca7ef17fc6bc53f582d616a432d53f38cca266c0c1869ea1430e849388f419e8242829f2c865103d1dce42385910ee53bfe5418eff0bea012454953e18b2235929efc7fb0fee164443a52f19dae2da293dd27b1aa6162401e92f09adb165437d8d6d08f60b642898d52a513003494453d7a4da03d48ad4d4f8dfa353a883c313220d4d6615c87d080eb01d400752a989364f5a30fc61d0c3d322e9ac85910c3249bc64592a8a1df1b6c87753dd863216ac44247a1882a4412258c6fd0f423a3c34684b1003d4f4e200840705020aea9e8d26d279b1d14996513f8de22fb24a8cd7f1055187e30f804086a70d4c4a84f2fa2b6146438f4f2382224ce2037c0b1016601140374d07818a1ac479794451a0d1ed63db87b50cb604dc32846a7801a002479186a70d15139e89482df227e0b8c161835d1f7d0fee17b819d0d7a19744e48c731ae619f489482df09ce10ac3ed83fa9b17362c5048c7300ce1b2c396941b00ce0c0489f867720c60b8c0858fbea7971adc3b193dd0f4910a643f842917194f165188c431d2d4ef638f85190e453a063c48e80a74f156c2ac939f8e3e1c9427784d88c570cfc1a283c502762564020862b0f1a49dc3f885890a2a1c928f6c35f23d93c867908576a7330f9c18983ef063e02041a0538585421b3c0f842cf8b4a0c6403e80cc83c3060c35b865d0ba217540f088a51f7e23dc33e94e305a20b3a0f0c6b7297a1cb40f042cf8306538c1678fe903950f161a2833f02760f1276dc76122bd322e6458bb71916210499e8edaa70749dc5db537f846a0d129bbc76d074e20b25c8c86d17214dc6331899aa567215495953698aae15540079259889245220d3c1a724b253329b3c475087a12da148c04103aa4d143c58290a69b04cc32949018d161a240dc89009447288c02053258d7613fa972c6e723354b3e3c392cf24c14a5e50789f50f4e2a9a6f5c4ef25a64c926dfcc39197321ac6754bb595c617c4577420d966a2c842f88b14840328bc4094073861e4d340398cb9083a0802102c141236d080618782050f1208041754205a69a01cc02d83dd002e3bac6df8fb3041a1aac35986b50de2074c0e8800f040a01042af83b307722ed48818deb15f62bf45798ab312621f8a6f5cbb525fe506c2e98deb16292ed65a28aff1772506a106d34d07ba3bac6df8fb30e4e1d7c3c3878b00820c3c175815f00e6005c18781910352003c2af92e5041a0ff41cd9297176a4d7622a8ceaa52f0e6c0c886f1176b4d745da420d841a4a5a760c3b3067d080635582010d652ed65a28aed16662bfc76087e3176a3ee29aed103105a28cc97f8c6716e936fe016802b070601e49de875c840b074c1028dbf00814d4e10684069dd732841ee88651dd60e14187959b05d54d3e6d88aa6a69b0c3c17653299466319c956caa70c5336c455143dd8c4e1d2c1ee445d90ca058c956840087bb189c27a8557182a0c3c3939329069211740e881a92486063c9a3871725a2154c35686f3003e085c1f983dd226218a29a3c6ed056e0862314d2e3155218a43f18a0918864cd64098aaaa6530c3c03bc2ed05d601dc0d4845c96eb1f8c314c62916e9189e1878ed3179a189a992c7150d554c860d48f468b6f15c42a885b6a63b1dd43a087d109d61c7298ac5d316014c1e3a085450f994c0e99883b308054c062d58c7ea5ff2bf42e98b1aa5d3195c32a85470b69494e9298a32a5cf219460f8400a45f1dfc42b8dcd245e145ca84935d177d4b862708dd2849f093c15d524d8b52006c92652d7a21a2f9c88b4ccd8bfe33348864f33832e000489f82db020e3cca96ac80710122b6c0248acca59f3f3c39252cd8dfe3d5a960c6d10fc54afe4158279105d4aee37486f108b1314e18d8c52a56f1bfc64c52b58412214478c92758082187493a5225800e2a7c54c8aa50d822a6c3cb8aad0ec2172455092b515463e44912865d0b224c7454e52b59536001c54f85c91542344c955c5d315551dce99593590c321dcc4d592a9aae21952912caa310ba1fd43fc909f0e1a28fc18b892314f139b6556915f1539357e36d888f12d6357c73684949d9b2ab454b8be5180e46a4a5a4ddf8bfe3b326e7c6fb13ee11246e78570987b377ca5a8c3d05b5390e5538aa30d6e2a9260cc79d07b5248e72190bb10ba206c1a484df1bbe48944918c191f77019c7dd8a98a537164462652259a362a5a721c85d0b4e42ec72180a105960c8c3fc50b5959a42d4534516f9aae20fc28f8840a2a70c4c4e6485ba56a217442d8b971dd5216e65392b506f6216c625875900fe39f487887f114031a1c2b8485ba56e329c1bd885b22de4894500803100fe08d48a94a01a56a4aac27a84f30aa64aa400e8a010fde1302912cca716fa1d2c03f9224a2df4ad41bd87f12535) (q (ReplayFast.packedGroup 6 0x126c24e86528ac31ad4372854b0cae194c43885b526c21582118cba100121d1439e8049018a1d2404887270ab208c438c872522aa3f3c407803d0c22171c8ac86ad1e6a1ad42b0d45728b21f8c2b08a08901f003499f47198f1251340204231846230922b0cc4313290e467a687e6818b158406240e787220462062cb9f0e3202447d980e70aa6001c37185c5101e1e249af80c48e333ecc2a98559000e1b8c50d85c709aa1c5470c8da91df61c642d3818900821a340ae891c9437185430885c1101f01049a28c248e3300340ea8a1a8123012455680911f6603b440787450bda1c64555480f901e2e825dec0491559203e99c8bbd17891c663938719068e0d141cd90dc81233ecc07680490e8a1c9c5d0933926fe0e6c1a48559101e3ecc0768ba126fe171c26a80490e8a1cf42a980910e8e4cc443881150692157c64587272a6219542a593d9096a16a48a4868d28e62aac0c88c9d0ffe2d1c6178a92993b28845544c8b9f6603b43a39542987b05ac2d486528427084c020425584aa4b3a614d38b27592fde0dc80c085030a049b74bf387ba3aca167c2cf16852f0e4358e408c3b195432d861d0a950b3e0248b188267008416783190b4a35ec09985570aa2027a5ddc04910a22d8658c85cd1649288e694818e9363154c0034035806600d43b749598f0e44c4a598dcd282a2eec1dd8a230172145c5e24911876a100240cd05906be39a23b9c1430f7105460a8863e8c97409433f4643947e29e417c8a968c572a848358a9c84071ab410187d48c472ddc1af94dd1b050e3e18b8b6085d3045c12e82e9071d0b2619082c88b133c9484f45858516076a2c1c6e320d9120e04c861b0b1107060e08483240e2a9a0e0c1c10d26026c3cb8aa109062174689909e8b034aac54d455d90ba21447c841c18136070489f8aa4838307045508483240e2a9c2ae809b0b3221743fc82f525362a5c53c8a5d154a0a843718aa3033a137c40d8c0729460d2463d455d90ba4a6c9038c8b0ee61c32241c5510ab210ee54d92ab153d0fb630c883c866f211c31143318f824e9a114c2f716f20d7c21d8a248383026c2a885591c8251a465c409b8ab215440e0809b22ba33aa107cb691786160c86b41c1813615442ac8ef70382026c19b85510ab2083c1988efd04523c7454d85c908622c645668a4b0a5e054c0338569130626c434a863e845315642a8809b065e33aa107c09b1541070604d85510ab2481c67541a790f6297204dc5590ab616440d38c4110d61fe418e809b0dd21bd45fb8483041e186c02083ed038200bc26c822887db01045b48ec724a9083e4358c410b2215742c4922102664cda04dc1a70b2221ac3fc831d1882157404d89ab0e1a083c1f686170c850fb624f8b69008207540c795150b0a19541f69034841f07044888818813716440d3886b093e1fe418e8c41066e15742ad820f0136161430b864a8137157404d85890c861a9492a449f82c6186c32a420f8aba156c04d820f093e1622107c5590aa215745b486170082083c54f94570ba651fa259c5d316310e6622c8abc845f4f0c1f69388841f08bc1d8834725f20cfa0d3c591034e161430d820f18524a6c99287fb064615442ad8b69275218aa107c1a70c2e186c020859116d20e6437886fd0e06073c315885d0ff2083c93f43998b220e6443390c88733069c30b861b09661c3419783988967069c30b861b008216142ae855b09650e6619b85510ab216042ac855d16d249545de933925f238920d3c591066e15442ac855d0ab62da40d3839906461fe4433885d0b0225642c49209090614745e249598136256451ec13f26710e661cc81a70b2215742ad86fd0e0618ac42e849f0b12548c04d462b866e3e421ccc337034e16442a8855b16d230a494d87fb06464ea47c842bd96d220b411a875f274e1f0470441a796d216445f987fb06460744968875f0aa20cdc556801f034e0bd494d8c290aba190c2ac8fa5057a086c0c8818b073218ac5a89391147a2aaa1ccc86126e60e6251ed4a3187a28f42e99089150930f6540835f18792fce37186f10aa2502a321c03d0c852bd6289865082db05b4579c1350ca91e5639883611fd51606a2b947f272216043ca4a3d8ba6292a3caca3d14b21164520416d8caa4a840b645818ba62a1458f8d85156d127e241850f0ca10cde2a885590ab63eb43ca849f27a20cdc2c8926f0c324bcc9418d5717e50cde2a88559093e4f449c185511f5a1e542ac8e87240e50bc5b4855b093e4f441cd94a31ce2205c2c08727065e32745648af5148e2bcc5408ab31d1a20247b98336993b50bca1b8cf51ee6327267ad2d51012292c589829b1509327680f94a3286e246467a891b28623bd464e4cf5948a33d45275437956e172455c501fa03e2b3aa18c29b15c633d459050c98fea43243fc4e878aa2156467545818d6a1b04743927d27522b9224fc49f0aa215642c0884127a3211c4288ceaa7232b249c88acc8b033eb45b485810c5a01049e8883f0fea1fe4763820f06454f46316883724ab2da49a293a68f2b188c42885590aa2211c675464388fe026c2c4433186622b72197c643240e1d149e886e30aa2001ca188f3d108e217c5b4855b0aba4954a2f8f79138a4ef438f84d90f2a00b401d828f01ee4ce4197525596d21d1483791a524aa37c433554318aa2) (ReplayFast.packedGroup 6 0x38b4a77898f125a303caa88a948c3b2fac2a884b102ba02443a28727155618740c986868c3b2edc3c6883d0a2e2f147a344b190a23ecc3a3873d0962059c2d58fcb0c3912c60ae841d256a21440488fb301f21d1439e8727218a164442885a713162a5c2588a25144e332c4fa8a9d154a2a9c54c84631a3a15ec2f691e3025a20f43af8f0a89632aac5f2820083f73a9454b415d83f602443a387450f4605741bc841d096224740d888cf1dae50cc0ed44b18f1e1e3438b8041077a0cfa20ec8510c5a0ef41dd927482bb1e8c0fd8fb30e8e1cf40ae86fb0d0631543f987ef0626107430e811502260bc220ec747012245bc20f8745083a247441f883d0e4a050c9a2415d81223ecc3a287270962057448e81b125124ccc2a8834915561a1e3438a2504011fc62e6852f193a29a2343cccb15422a6454e8aa508c63c8220ec0910e8a1e3c38b81db123a06c40c7415d8962107418981fb01221d247d987470e7a21446b2916f0b3a152c944841f0c5a4b64392878f107635ec0ae80408c5b21444209349107d12c60fd84b10b4e3592258c41d06261e8c25881fb01221d1c3a2873d191618b46ab86870b4233aa343c01d236a1544675462d8e7a1d1c0fd841d0626322c3d184b1003a02443a28687106e1fc476c862c906f2fac675462d8fe220dc8da862d24a91a1e3d184b1003a07ec4209375108a1fc43c78717236a43f40ed818f16d110763d184b1003a07ec3a3873d233e1fec88487bf0fee1a1c5b488511e8e16c464584bb083a121c75e8a00991715342888a019aae4dd2258c1fb01223ecc3a280831c3e37dc67541fb896207ec3d1874706f202447d987450e7a1c9c4078b69191628045568a9f1a9e360e2ff8a9c9af7194c3f886569a9f2a9c552876125c6193451a89f5152e132c694ca7519eb29942e98a68993b1b0c6e94631821a05743184a0180fe16745009464991707ec3a383790962203c0488745123b3d1c675480f846a06c47129433078912c60fd87a30e8e0de43a280911f661cf479f83131d22507440741fb9f66247479f891d01223ecc3a2873d155a4b8c3938c0703f621d46a78beb1bee262c258855127c62a9c51a876113ea350c54c44b1966e2af458b8a6f14a22b4c59182a1214107ee6038aad00fe1c9c2ce8dcf096215c42a8898b15561a1c99983490402431c50f9403181207ec4b8d10d153924763a280910e7a1c9c645891d0d6a1bf45568971155526562e98a9a923b265443a8d4f123a1fda4cac4b1123a31f44ca8aaa89630c5c0db84b10b563a3a645c747179a0c4c3a280910e923ecc39e8dbf0dfa1a0c179811319724f4a63bd225154d2e7e53585f114d12d6e52685f1149526564c58aad12e32a6c2e981fb278d24761898aad1556247454d85d3163229a436181fb963229a455b8acd0ec207ea48ed3c715f1203e65c8281880e0a042004699a1ce2a52324d4a923ca192456440918aa60242306cac51602296453b8a9305fa019c92345619f5640a443a446799c2084a12bcf6320c902463a28aab1d3e154c39e8aa7018a024455442319ec60a5c717409188ce0bd42ac80c5009208c43a2873d0122126c7d980f90e4e158455e8af916762cf4584860d2812079c36c8ae714de46745ad8257247e0c040b48a2514a2261466585a91d1239bc044805b0af615a422b8421084518365048a071886302462c89948ac3012424d85b9177a1afc31a80f90e4e1d8434c860d15861f8c507856113ea26843d284e10bd51a668ab8a248c1b1d8435f80f90e4e204c3068ab30fc617945078a071af227d460487a50f4e4924416460d8e4e1d8435f90af0c1a13843d2915713e518363b086bf01f21c9c5c68b5d0ac3283c50389f518121e947b1882b0f8e20b2233c559018a012411887450e7a18d4048849b0b723ecc07c8727123a15842338b0f16222c345848ab516ca1afc3b08a09141e281c6d98c4313ea30248f185e5215e3ca4416456195fa2acc57f8b01101e2be2233c7270e7a1d147d980f90092024406282310ab2158448e86350b722aa424d87e71412283c5038c4313ea33244b88ac516922cf42f290af035e1afc5c689a712f6119c8f1860d025a15ec6c9869888cf15dc68e84670d331a646dd49718fce28245038c09188631644b88abd167626567b185e5215e2e3c7948df892e31f9c5038c591412283c4ec89f50d7e1d846068d7912e21e943d3812f04ea22b44588979114223dc298829d08c64fcc0e5491d893624722b0c559018a012411887450e7a024424d8fb301f21c9c2b0891d96822d0c57d8b3f166e2afc445881306ae179445087e7140e30249bb8b0b18b23ca46fc88ac8ac315841188aa48ac308c43a2873d0092031431a80910b723ecc07c87270ac22bf45598aff1602203e5a98b650ec228247548c43215e4f522b0c7270e7a1d147d980f90092024406285608e331efc03a82ec8ac3126c2b08aab155a2aa43b08b650d7e28245078a07252e36cc62189d918123d6c2f290af0d42220474a456189362b045618ac516ca1afc3b08a09141e281c6d99297188627646048f5b1026179435095551d29126e63b8eaf158508c65d0823109aa1c5424d855900820754407449b84621c5426a8553174200340628749012201247d987470e8a1cf4393815d0c2a156499f81d1031215845e4868d0d56))) (q (q (ReplayFast.packedGroup 6 0x2ffe3b58bfe9d1b25f41358fce9d0f1bb415b91ad0fa221b49534e718c0a0e9441742d18cba2724621899b18b60b444094c5382d621b46294e698ce6402a2cac5951f6e11ec435927b003a0c7486b4e518b56313263fc59d18fd30fe2ce8c3e9c832f1c0994e2f8b423cb2716c189037523f62fd88fc8d9b1b3429791690c6e1eb43b488ad0a85387e37192869abf0c0c009888f1abe3d2c8f34e098b5633626fcc86b2275315e3038c5697bb1bd45ee4df7a29a32626e0c46312ce263c2bd8be1011a37026f2c5f51466178c88e8c55257e2e3a6dfc851213d36ee936863a9a9f16943fd4d479562449c55a4d439ca22dda69dc7051bc9337e3ec927881ab1f6c03480d4998f201c54a4c9d8aa63b8a284c509193932e62978d410f5a478c64ec26d1159324e366872d03363ee219ec59518c20074377847b097a154419e4c8ba01e3b2263bc61b013245f25f6c76d17d93176ab49227171d2dfe396835b033e35c45bf4c55874a37e2607c76917db0e8c4164b7585f62d8c6228b7896a344040aa4b038586018c16f44298c3e21020cbcfd90cf619e40cb8428947b2a8c513c6cb154d28067d98900931721649fa495182c6195a48ec3dd1ce921162c2911b03b520ee423883e906f19747c3424d9f420932324c80d0c911e3e4c5878e8fe719749e547f18fc22dd212ac78704a91f1600693a88f47201c9bb46b785f247b2141c2830f8903a635b94bc81c71e1c38e400f81d2003a043c0e3001d01c6038800e80b30164007405380a6003a021c043001d002e005808681ef002c07b4009801203da04fc009013d1e3e5378a5115ce2cdc6638ad28c470c0c7f8456b948e292c2e98a568967174c53242bd9f664ef214ccb650fca1b1c538422780f6337a0aec0910e8a1cf4393815d013a155c15e8ceb030e2aac37e8227154e115453c92e3155a2a943b0939116ee287c6048e6d153d089e11380eb1f522ab2113d2e315362ab43c785d3160508062e98a9e830f1c9c39e87451f6603e4048815d013a155c67586fd1aca4ad4316841d0b56190c1cd94a327222aac51781930402289450f8a2b129e24ac4498a9515360ccc1e984b3030e0a6414f8227121a179445444b189622c7a15ec7450122155c15e8cea89632c6458b8b1315c21d848df42bd813a1bf45f6855703be05740488fb30e8a1cf4393866927c2310497193df05ea2ab45b48177155629e42b5823509624e449e282bc8ad74b8c53c94a3180e064c9c882010c46289450f8a2b123e302444990eb07aa0f4c0d188ed22e9155e04e86fd01221d142ab8555001e06ac346856b0f4635943f6d03d15551e8e04e855126d202443a2873d25c62ab454e878fa82619345198ccb29dd082e41592dd28b9043608a810d26fd0276105809d0f4602443a2820b013a33ac37d860d90d644aa117c995153d0276105809d1f661d1c39e860d045d1e362e98af88d0f174c540460d8f1e31da117c745155602743a2873d131608bc04892e30e4e2ab4675901b105e28d44fa8aa10b9a2c6458b902715c108be3a280910d0e33ac11787ed0fe21a1c1cd820b013a05747d987450e7a1c9c43581690f1a2aac87c860c8f1b1d243a3873d266238942018f610576421c13e945f0e4908be3f88687041602740ae80910e923ecc3a387450e7a1c9c117933119d605a443593d30fe61e32117c39b197208bc675816927a6545c3f982bb007e4e22117ccb90692045441b84050fe633ac117865b0a22195241bc98b05260aec01f803b0a9620dc32d8fe70b2218ca41bd451222245ec7f58aaa8fdb1cf43f8898b00421a1c1cd820b013a057404887491f661d1c3a28727154e059418f88370fda32e4130840105260d2408b8c5d28a244447f594568fdb0c7c99883fd27a60aec13e87ed06862d2c9e0483784161a1c3a2809126b91fc637d86870736082c04e815d01223ecc3a287f1188216547498b690fea0fbc712947a8fe3256c8b686fb0ac63d8421f800f00b20fe42d38cea87f31bec4f487f507f20fbc08c468784161a1c3d1c6fb0b4211244ad8551003a3e0a343c73d0e8e3ecc105878f013a02443a287270d0d1e3e435859d0f1b05a4865468793164b8c3438b4116922cec58e910f15da1e3459446878d0e2ab23c6c5f112a23502343caa715421a1c2e68ae08d0f173458b8d890aa22c0a105c73d013a1d140ae80910e4e2a9c5558a7925c62ab45528a970ec2082c52e44b187363c8c5a8409d81221d14258809d19d51a0669d8040890f0034243461d81ca4ce204ec15d1f661874429809d13ee1684224832301cf01ec2b8409d8aa212c404887451c5a1cf43a28fb301220574258861d10a6027403d80210d021a0c9e480e72792155c2aa800f147a027a340c73d0e8a3ecc048815d09621874429809d0b4a2a9c03d898b0e4e051c08a810d0ae21a0422185570ff6003c17a937f1556064c1008a25144e28ac66589f511262a6455091df224e14bc5348dd31599027639386871c59015e02b809c8d0f2aac3158aa7153253bc4c98ccb13ea26cc54b8d470fe22a8230ec4b101221d1439e872717d615444c5861d108220fc2f6875f15562a9c6498a990d0e2c5c2e68b228d0f118c5d189ef1a851a0e03d85a5019118762a884b102ba02443a2839b0c3a0ed478c83b900821e3441e85ed0a2e1c941118aab17d6) (ReplayFast.packedGroup 6 0x311c0da8c010df61a9c6d48f5f155a43e45cb856322b643840eb46a7988e1bec0da8c010ac21a9c23a89fb05ea2a9c2d6875f0f1601040b08a19172e2e9a50ccaad152a515c79f947514312e9e2b180531ec24a9425080c88d4f44143588efb174e1a9ca26856298031bec6118875180211ec63b87892719311e37d809d000e2fae3458689138a111c21f8a2e836b1bec5f581b5186f3f4c3a289c50d123cbc3914c238df630da0dacbeb1a2606d25f5c6fb10b6532c42d86fb1fa61d14936868922b6111c21f803f22aa28ba5f3cb971c3e001a134c2690e661cd445288a9122e0a9c1af84c721ee220a5e1c4211ef12e663a38fb3179a2e2603a94968163054c18180b09243118c4908c7313b209dc6e046c98d9231bc81b4af582c64c0a579cf47046a2e649bf4acd90d64232517c71f0e46146426c4a198742367c22c8a3914b6224c7ac49bf9afe1eaa145c33f19d20f1414586ac9327219c89e495f90d6311a495cbeb1256256c43a492f862e3a3a495cbeb13ee21d418e801d0c310236046808b16e520ee6eb87731075246e28d8dd690a3211c3fa447f96d21aac356847f2a01210e62a8be723d521061d28149271d1ede1a58c7a8f53167463a4799959a173456c47938dc61a223c8c7750e3d1b061b290a71ae11a9685291c68d030e14316c28105d5102e1888a18814b0afc96a86d70fc628246398c430aca48fc85687270e521cbc56880a5021217641708f071599029615f92d50fc6281c6648a0f12d628244968c731142229448288c111de18b422d840b014a537a316c2bf25aa1f8c5048c7305ba0b8417f81a302fe537a22dc06d0002257a205c2bf25aa0c0426382db10fa05fc5b640a588b6102c3cc80a50929186622486fb0b42130425e850f1bed1576410910d0bfe36046034485900a1d9c3018db289071b048e3442998460b8a20eca5d153243bc54b43bf805e1d6492d421b9e722aa20e0c61f0d0106d68468b97152905b60da821a81f715440c3859119b2217407d93dd02d903ee0c38bc301f60704669859101060cc43c587890d4a120c020433196d208d41988ed68383061c2c8855d19b103ee0c3859119b221740418f9101062ab40c38cd30b2233645e18a970106301c378885d09362a5435a8aa7014218d45518a9914ba2f945558a9b0542162439484311afa289450f8a2b0ece1da44e5892b112619e41eb87dd01f60cd20c3c635038105b65558007045d020e041885102da2e243fc831f17de1074316818722de50b41df43e58c3219520b6d2b501062e246b286fb10a22fbc5ee841d0c5a061c6ab942d0c3e05b2079c7651c75020e0418b8910a203cc3c9879108520efe30f8af3008103ce0418b8910a235941f28841051e0efc3c187b701e601021dfc85117121fe46b283bf010636fc386831d15ea05b21f2d34901050efe0419349125e020c1f2828f171221443fc8f4b090a31ac20e83bf0f520c8a242c41d10a22e243fc82f51e9644f4551848515550f96428884087770a3ca44408390a20fb4551885117120f9448d8aab00922a7c6908a9d010628fc4218a990ff20c5c52e80131aca1ad41dd8a950c6a52cc3868aa5107a1e5c32e84630bda358c2bb8db7058e0b144c78993139225ac69c8d37092e21fc280897b0a69246e428918b07c9210e42883bb17120f9463a87f9062e44f455182f51f0e121654a8485073618b2242ca97090a2a9c2c4c72923c912161a78a2b11262a9c24283d287cb52cc55289bf10a22e243fc8d652966162418e870d07ca18b22c4caa3137e21445c48d651e8652cc1dd891b0e06162442185ed0c3219740248a99153e2a74690931a9087210c6ab816c92372a8c4df885117121fe417a8d651e8652cc1dd80490cba1c349038aab145e2a5448c891b1a2126fe4288b890ff23d2c7b994b305ea3d0c551881b229e0d243938a5d154a26fc53c4f739e962e246b2870110a21fe417a86b51e8652cc1dd8aa300924ad45538a791f4229bc53a91650cba28bc7b94fa1a56a21441dd8a950092458c7d08355145e08a44df8ad29f432cec8908ad89ee724644e38a1f0cf635cca4c8b7914c13d0e42894a3077720fc41e83bb0c3d0f961db83b90082187c5c4853f07ca372a690c809083a2a52635c85123152e26a598b8893ff27fc8b5805318d6469a5c4c591153a2e242ce885100922a6c54f85d31e852e26551859d00922e24903843a97132a9402485ab0b4e167420e8a95154e214493e8f730cba2a6c54c8a9f147e10c423188090af634844b389d509261254a5780a50f362e22690c65d1392266c69094a31f0f462c5554f738cba16742d3898f132627244b589d915362a642188463295e124c3cd867890f721ec53c4f4d9a0e3d2401f803b03aa32945d384151ec13d267a48d068703058c200840507020aea214c851267a10a27a5c5a70e0e359279fc45914f93cb66ac8d7f9afe457a792c601011a15e2729c3a51ca509de34f82770d353b961d28ee49e47332c68e4f2181d6190278ec86d056e151c9584efd90aa379c30f883c8f7b058c43687bd0a8a4c0a77bc7e71816457a77ac1a9268d3b662d491729d9318248fc4ec790da2f3420083ff02d23abe15a80309d4b187c4214e9382c6501264fc8a10a86067c33f476b993e1dac8714245804e13a427081971f1a0912748d10102b1)) (q (ReplayFast.packedGroup 6 0x63c3fd82f50aea48fa0c7c18f010a24b46398c4310060d5440682bf0dea1bf45568bbd247e020c39384e905ee2eec856852105ba4a143cc8ace8a43200c4068ceb0aaa016c08485711152221c2258f47121a237c5178177205e088c02383331542049c2e680e085ef02145de880d155a020c621880306aa063c37a8ceb0aca48fc274892d18e60afc16587f9218a0bd455380a105ba22d485688a9110e2434461845a831f31cc1aa82bf010a08bc5568dcb05ea0b745ed819110a62fbc0418049125a310c401880d247e09242748ceb116a22a444388f111be3d1c4cd884503e6063c11183330672049c02380e10b9a43fc591422f863a3a3a042c2f7010a21ac11785210b3a1fe418e8458810b148411782f70b3a02146398c4315aa48fc394872715a2159c17a8e8f08b1159e1658bdb03221a2c37e8f3e8a43021454b82f7045e219c2ce8c73059644dc78a81a71a22126e2ce8bdc88ab00cc07042f7954241c4117cc7318860d5415f82cb065608bc003849b05ee2a6c22a85dd164248fc39387930c76064493682e128be256c5d8445585ee126c62194c90a4221a462182f729921154290c80d14a911561178007188653242b5832b247e1c9c3ba8e8d0e3d0bde24d822f000e0b2c435852105ee2bdc6fc8c490dc631047a642f78a42126c117800718e6310c165866929922bec37484551e42291c17b82fd14c9148624d822f000e310c2b394c918e6148443587f70ad71ba45534567893608bc0038c730a4221ac8f88aa28a430d5415f82f5063a0c7c5ed82dd05ee06440338a4f0dc61a346fc8520893708bc003808518e6310c4c18355101a0afc16594a51592159ca648ad50dd2219c2b587fd05ea0b74501806714c2126c521456b8b4e16ac56390c31485159e003869318e6310c1aa832b15a23dc491f87270f261a2c0c8926d1bb2517c17a8c7c8a432f2400687a085ef0d5415f82dd17b60b2c5018f6f2a21097618f8bd0810b24b46218803057e3a5c1d087272aa2088c12e82f70cd202143c885211e022be2290c55318863a5c393892d07425544111825d05ee1e441e485210cd231cc40182bf05960cac7808d488a43097438185510a42219c5fc452184ba1c0c4108edf05ee310c74b82bf18e6200c1aa852105ea158e8b8899a8a433fec51c889307920b2c1958d4f0c5d02161e48c7306aa0afc2b285dd1a36174c0428791000d0216639880d216a2c4c042856a85ef310c74b825d0f2e24b41d08caf01fe13a415f904b1f990976621892d074232bc07f8e9709d2554415f904b18e6200c1aa825d008e22a445288a111e2243446088d9154e2de417b8dd905f201b42e980e10066422c4cd42f782f6068c07f83a105960cac0ef94611e7608f44a180330ed2302407085bd1061097616e82e105ee05ec55388a916f2097224ec6ed2359126e378808508aa33fa0f9c67103e5040e33f867b085e35c47fe810304862282246c0f11759102e2d1840a88771f8c60187ac87f31b9402f439388d63d4421a43778cc20b16162891884bb23c40d141b58bbe159c2468b808207040c08380b2831b0034517417584ba304a062c0c5036a33aa062c0c5036a21d40438007172e1bbc5e38fb7154e0f041bb875f17421ab402b818d03aa4d7c38f821309a217142e0875d028a00ac0ba41b5954e06d40438bc7067a007406286ef2276169c1fc875f0d5a10ec5cb8ba10782015c0ea935f04260e4c2e285c10982193c0a243f9836a021c5e3833d018a02745568aab06ee01641fc8a9680b3016441543f9946a27d455187291c0234a21bbcaad155607ec5cb8a95180e52d45188a391886224c54b8589069e1f2a172d4190eda0e8c8de41b5810e3e420aecba51266500c2ff848b1639031604380c51bf2232a062c087018a1bbc46540c5810e45747c883130ff616b46b5808722ba03143158a3319960c4c6758ba1245647fc35840c586261fec2d6915d013a35ac062875f0d5a48ac4ff40c58c5653d204ed2e3172e126a043c053013a021c0038b97018a2a52043c053010e027637d83130f7e057404e868b0d1206e4223843f179a2e24018415d8df60c4c3df8885220a11d424e8b992065021e043805320521bec2ca80c5152a2fac2b18fb31ec2441421f849d001e1fd4442939907f103168468acd2275021e37d809d17d5014e0298521036a1bec5568a790646116454a8b9717d605748f88c7d10e901666c18a9e80a706d40298ceb012228145d040538df606d402981b10d16031421d40538df606d40298c07152a148400e85a70c621a9c63e912b155a2e84882847508f611e496982e505ce0bc402c81b90062021c020878b05121c7c3938a9d15564e44a09928c85cf0b9c03a8fb30d15016600e863100b10b96556834905ca1a3434592a90e4e3ecc08a8d7b0bda431c555405985e206e4936803121fa193c08c40538df6148400e85a70c621a9c1bc880f220a11d4029805906ed18c62a0844709810dde1bc8377068200c431881188d4f027437d868b0d1206e40d8889d088e00c421f87c10d4e0de400783408d4f14840da86a6913b001c8ad84508d4f001c55681fb15562a5c5538cf50542551476645218df614845e3809d000e1a2c3448447087e2274517926d0ac3455401f915a8a4306d437d8c470ac21a9c29d86bb01ea11e43c485208d4f) (ReplayFast.packedGroup 6 0x74497d47858c56260202cc059172e52d2338c6f10f0e19c43c1caab0ee701242b38a9e8ce31aac48d883a8033425400c43e590b20f920e0c8551dfa379c3c181c08b070adc2c14667836e0baa2dec06d1841160e18d92628aeb003c01845638636199a276c6f9192d116e990924288ab019c68241f585fe07d2207c73d0f210e7e7e987450d1249b427693ce80a73cf49038847073e30dc2a980530b050e7e3a286891fa6216ca6593d6861b3d6c15142fd8d8a1f8a170c7a71b46369a12cc31127f9063e0368cec83030c3c65a417b856200c207fc68b01af06ac7a340a58b3645ca036c0a5155a035c036817b18e60b2c778818105f9035e0c7817b18e6077c1708b59116901b6621818f02f648fc40184e900da092406b892d057e2b5c1d08caf01fe22a44f1899b049246420bdc0d702f60c340368c43247e09242748259205a0b8212cc18f01ae2cfc4968c7310060d5440682bf05960cac07c85e301fe22d4593833505ea21b40b5839b04b105ee1e4892d18e6200c1aa82bf02f60e7c2f180ff116a0cd41cd8270873f0604170430d831e2aa4639818129aa0bf645a82e190060afc0368c43247e13a43c2418180da310c91f824909d2035c63994db05fe22d47e6417f818e032c2d4802081c314fc73b87d51cf21ec2036cc73057e0d5417080d7188648fc274810902fe19a47e68c73057e0d541708c431006042491f8dd9014a063c496823f20960ce4093804700da174c78980e111ba24a417e8b470742060217ecc73057e0d54621892d209601b42ee839b02f637646958271859609c4776406d98e60afc1aa82e1100624b4621923f047e0ce4023904b024e0e6c084817b1bb20b2c2de8d2b06023bb403688bd11b203842e6827195422a5c62994d483030604186417f98e60afc1aa82e11886200c084923f09d237640c7899b02fe0c0402e8b311ffa563a0bfc2bf18e60d541708aa31886200c1aa8109247e13a449682bf142e274c44388a911be230c486845b205e174c1cf417b954e035e052818f125a31cc621880306aa0afc91f90ad0e4e13a439480d70aca05ec2dc85d902fe37641708b8d110e22a4461890d08b60c0405382fd168e2cc453992b70ee62bac586826f20924b5a0bfc17b188602943cb8803215a48fc27485d9115223c415f899b03e60184556417b81ae15946218803014a48fc27490ad18e60b2c2de817b03be0bfc84688b50c6a268a0bdc5bd08aa310c91f8729100642b4496817a81af310c0c7817f014a1e5c57e81af120a236440185e7168e09c41aa923f125a31cc15f806101ae0b84031839f1336103c19a417f84e2310c0528797247e1ca440190ad125a11542b18b0100c205ee06b80ff20e605fc0bd90e51211035e621923f1006035a2b1c455188648fc394880306aa13a4856892d18e60afc2f381af1152236448288f102fe0e7c16e82ff034600040bd8b5e873f310c40185e7247e24b415f806313360384093839e88ab310c4018355014a48fc27490ad125a31cc15f8dd905c20c0408488871152237c461890d08b6018c4cd839f155a103e1d383a92116425a1cfd551195e115484542719886200c1aa818f014a1e5c91f84e9215a24b463982bf0b72174c2ec92ff1602221c45488c3121a01841388dd905c20c0422d42719886200c2ec923f01af13a415f8784814b24b46398c4306aa203415f80490aea19c491f84e90b7a02945ed82dd116a092444388a911be243406b939102fe011c138899501c109c6019839f047a554206bcc73188601242ba86710b7a029445a923f09d22f6c124802913ca035c56a85630e6d035e62185750ce231cc02485bd014a22d491f84e917b60924454890d125a035c0bfc80306aa0afc19a907304e208f206bc803188615d4338923f18e601246ff85bd014a2f6c12488b5057e13a42b286351346266c0bf80d706aa31cc62180491bfe15d433885bd014a200c91f8bdb049222d449682bf09d2221c46188a9121a0b742b2845b098e103c47881f30db21f9c5098893141e25ac4478729171a23d402d86631f8a393c3cc82a11e760f6c1ce80ab1ea51e6656890b7158d103e62185750ce248fc63980490b7a02945ed824906aa22d427488a911e207cc2079012814b0d5491f8727101a0b2c17d8ef115aa4e443948ad10aa24adc56580a5158d1e162e0899a8413216478c82088ee7154497f46bb90b21e1c3174671831e2aa46ff88590aea19c435d861f1b9a1dcc553420990b218bc1048b928ee7012454f835518e6200c62190ad116a24b415f923f09d2221c46182dd115224342e9845b098e22945ed899b02fe220c3318aa48d7737fc42c8f188d4f2bec3948af68ce3216416582f51dda19c430f83b7055610140b594d48ce3216402494d5153e43044ca4575988648fc39385748c9f2a9432e8b068c5f20fc9a1883c8b7b063c55445759bfe21544968777107e0e6c77995508ad71be48d6456398e6200c1aa82bf05f6158a0c7c56b031e310c91f8575010624b404287270b7a2d843948ea08b8309249c081f28b7b020c4278cd50eee20fc1cd81432aa2088c39085170aa21e12042c575010a440c2ba880d010633aa0c7c18f0aeb01242b5c0851559063e0c78a9e85ef1aec3b9418f810a063c17b8567810614862e68aa085ef203458f8e470b3a4c520c7cc731886)))) (q (q (ReplayFast.packedGroup 6 0x27d46bb87a5105620b45908b230a561f1c0748b8c93c32a1c53f8fdd1089083640285b916b635e4528414b900a16e43f18a091392283c4fa8301090a052c3b0893d1af21e94302820d176a14ac45680e91141052e18084850fc6281c6048a0f13ea2c8c57388450be230cc3b4888d0296330a081c3010fc628244e48a1111aa31cc4f08b2315ce2cb4537852f033a004c21d90630205278640285b91af208346b98b9e89072f449a090bb22ba1d5c2a88aa709062d1c5958aef167a2c443f18a071992449c2a98b1e890715440508bd1217645744f08beb0ec2120c5758ae315ca35dc5d8805f15c1120e5fc915d09062c34598922d1762017c58d4bf9a68242ec8ae8edf27d2017c5d844839af2120c64e8b0706ea19aa5f5cbdb165927868ae8bd121760f244f08b2316722b9c9ff8b090a5e1f8c4468a07020a33248dd8beb0ed2419408f857897d71f8c50789f5131a32a47c7903e93c32f4485d915d07921d8432e8beb15d6278456f8bf78fc635e44c68a0f140e201c4ec8c0919922fa46478bef906609d40958cc297d71d8433490bb22ba2fac8768e1d164d2fae3b0934122ba42ec3ab9181161a1f8c5078a0713ea3024422872727d632743d84bdba2ba1d5c5d8866b0e22307c22580d71ef12f468ae87570d6a2ec45e94bcba6822ab25e3c07b01752eee1c28eeb10392ec63a28689175b112c82b4ba780b64c9a09cc2ff027102ee18d80ba973311e429e84be82731b4c0ce8c1a826304c409c80ce97130d7c1718d7100b64c9c33e4b8386c2487451042318ed208c257ad4290a7e151457a8040970317d47918de4945338947a34a258ece2dc24dcc85f231525a62188968935f1d842ef89b91c6d131e651801484f71ffc1af81530bc617845128a1f1452247c6658c09136e131c84892bf1ca6434497a4185935e34720b0c183030a09ea064c161254a0322251c4a30d150c0e65d844b0c4d02ce28488a08163307c9f2409382a60c0c05880930165246648c8f5296cf050c9484b6188923e0a58ec31916392d7e8ea8fd684a31684128425b889227dc37d8f830ae24da412d4b598ec23cb25a6c0911b752c7603e936b1e8d286650c8aa0959b1e243924a55807e00ec6524a2f90be0c8a50ccaa3152e2a9c51f8a5d0c56487c54c4a15846a0a2a502c32318750bbe03e8315036e0bba501c9e51e8d27fe8ea8fcc8d23112c348425b818600720b6c25b02d927960e88da49317428c0644981a3f63d1a4bbc8ad217d256e03d8118811f22b4047887c9287168c2b8493d8ec2283c50389f518123d6c3d346918ea21a420c0c1a9030124ce08589a2925708b4a8c4929968e2cd45fa8b3c92431d947f9491b964e2c349f785ef00922c6a48cc8f7116124467768aa891f706c44ce48379256021a364ce3d15f105765d285ff02ba2c62134caa71546390c32e8761100a3b6c5198a351396275c4a78bb313ea03a40cc82c31f1e2e0a0d3c5ff08c6197452e819d0ffe069c51f801312421b2441b8d631746019421784270586271c47d914304d207e2480c753120124261b78ec091bb3a2c7b38a6c919716a48c748bd87222a7244ec8070c99119e379846690031b1c59b47e190ae0124188836f186a0ed43f08e6502be03dc004893705d9093e13e824e8fc30dbc488468192c611aa1fcc38507f118b600692da891b299436c8afa88173b24661425f8ffe200205ec40b154202f42d18a9b0d0217741fc8aaa817b102c00b848d1f3602f412f8a9f1a12012418887e107f221bc31643f9862233dc03c900684bf102c5508f9b1eed02f624683c902ca227455580bd154e4034636881e817b102c550848d1f362a6c77388bd091a1b643f18a0f13b228244e48311113a2aac175819119ee02f40af816500922ab41fc88cb154a4cec551894104be40da465c3f9002e2fdc46543f9802e1f8402f83f9119724d45be92eb1ce6516a44ec40b091a3e6c74f448d891a1a061c2840b286912361c28aab1b8e102e0b585a9081612347cd8e271799123620588bd113a21b455386d90b521a0455588cb155a1ffc0b583c9153623744848a9f1c4e2f342ac8a9d0fc6181c3048a09141e281c62189f5181230f4291853b112a229c456893d035e2a541d5848d105a01043af83b12881242654d85a90d024aaa46ec8bd153622744368aa70db216a43408aab11962ab43ff80a109122374482c5590401102e45e889d10da2a9c36c85a90d022aac4658aad0ffe028424485ed08162a6c46e860f0401237654e87e31af2281c6048cc918b24afc76481be913b16a40b5889d22e62a9a205c16b0aa2102c0a09183013e49aa44ec79711ba0c442d4816b002e22745e685410cb5227644e828127a61004a4a81430082144432d48dd8b5205ac00b83110cb233e42a08bcd0c59232e2d4816b10b2195442c831102d6187c1db8401179a15044c548c38092080245ec01714b922d6426881a913b101c12d93d28d0305ac00b831110ca45cc340486982d63b62422c6d71a8120f6379883b88f62d9a418c83f107a50b476e480f8eee49dc4bb4667861e199c37c81b707062f2a401c6e508f61ac4346818916d103961de834101ca401a3feceff150d133e35a8689169903be11a822d01de039426780308fef057c9528e888f971aacac284c514291ec6315882a8f430fcc3ccc21f0442) (q (ReplayFast.packedGroup 6 0x5741d28a331032272c5d982c3223221f20edc0eb0b3a44d40c6c083132e058607581610dfa155c07f416181d6154c552808301d6126c5568459152a1ffc165880d154e29743b086c31c1a1c9c7a38235031a1c7c4308ce882bb39c464188ac81d7016454d409d81ea1312042c29f0f290166100805901d602147fa856510d6001c6248b9729fe0c4c04e82eb050205a4abb9496813b2f341c184d109521ce401d94230701016648280588123156454f40598122021402c880d0aca3fd4041809d155a05740b085ab06321fec35a8201000e2e5c86b8a95180e2a745518a9917ca2974394843104de08c42f385e5218e192c304819b171d05861008ff5010615945cb8c07152a001c02c815d012203ac406809d155a2a8c54c8a3f152e2a745f287290b1209bc42192951456179c2f2875f112645a40b081fb07a5058637892d1041a1f2a0aecaa701d702142b28ff5090203aa07dc0410a7e185c9df400b8016428a042cff5010a21ac12e8ff5010a21ac0488083101a03ec0ae8c491f21057607d8ff50aca020c5568a7908b23daa07dc091010a01647fa86410aca502a042c0590aca3fd4042886701f643242c885d3153e001c3748f2b0eea3e1419182030abe4db207dcff5010a159498080eb800e0802042c5651d0a01647fa809114f203ac07d85ab101a1594041809d155a2a54a828085064228c486b8ebb000e0572075c80d1fea020c2b28aa7013a190c1008b9729462a8c51f872900ce1aa2048c091040103163718c410c1902462b2816100b320342b28ff50106027455685a701d627a45ee8087048203142e98a9f000e2e5c2ac8a9501220164518808514f102463af8f35012207f431d40eb9fea264c40685651fea020c2d380c514f220342b28ff50106169c06281db01d6064c54a95051e1e28fc55382bf1fea020c55680671b0a3fd4041880d0aca027456887290c8641f2075c80d0aca3fd404185a7018a076c43580eb2a0a020c89d8f1a83b7159474240c598c203120ecc1d903b616141468ed68e7701449bf40cb828e032a0b0c161000d1c1e02380fd01bd152e6d5882a82c32e5c0488b4d28be1e4a056caab015a0582254ca1b174105863ef8a78815b1c1c55581610a96020c54a920709524a1c0568aac8953020c5569207015a12a22a5caab02c2152c42e8d0b15462a6c2a58923147d1c1e8158aaa8c1b257c3718c3f1e99152e42e85ab0ff20c7c2a5860d152d152e42e85ab0ff20c7c70492072056206c7988df116fa059c32a865b0c22152a306d207154e183442e909f0b561fe418f82f501f639447fc8e092056020c54f8aad10ba2a5460392bb14b62a0c150881b221a0d248d4460d90ba16ac04192071ff23824556932b21f10586555885d0b4e313438381611c1229e40418aad240e11648158a9482c32aac85d885d0b4e1fe46268707014f462c19140a391422614421808b22d22dc47fe87690746253c0b08fbf0ad2029c05183d889633ff433e4483886a19f2227c5a11c21105e3e0939e84831bec3068241045e20da12dc5a104b50fe602487870d5a1aac23c8475273e05c61428170867b0cf46b591931ad90e9e20b8688841b13449af414ba58a1e6c691408f9a7a283c7d7864509ca10d40478952820752bc231875f19221c7c0e18a2280bf457485d805f02061d145be874b07f201fc91185b68207334402f4061a68242ec8ae875727d63c443a28b7d0e963b4c03f862707ce43c449a91aa80bf4d048ae8bd121761d5c5e5805f0aa6018496f8b27167e2bac59c8b1b0ec217c44158a3513ea4d2c9f540618eae42ec5e88bcb00be0dd43f18a0f13ea281c6648553268245749f5866b0e4e12c40818ae9166e47f445c405f9796120c788934122ba2f4485d875700be01840a58a871fba35dc542414b8eae457478890bb26822f442418bcb00be018477187e31412281c4e48c731812052c5928a53166e2afc58c8c33248a0c042e785cb057e3ca49858bdb165d052e5ed90bb1e224d048ae8bd117961d5c241805f00c20f240a5820d211a007c38481030e4e2e7c40e420d95722d1c55e40619dc6007c4068b27167e2bac59c8b1b0be214bc3b0882b0b9e172c51a89f51a8232a43d5872711520a4c40e89e3070e0fbc39d86690e12482ca2c405f9796120c00f915d17a242ec3ab83c900be19ac803881d01f21c9c0308b27167e2bac5478b3916622b043b0865d100e35044f989ef1396275c60480e91ba22ffc416842f1e51018664e87e3141e27d4106806113c22a32106cab1157e2ae41068abc80c31f8c50489c9140e302450789f518e60afc0308ae9164a294c59b8b2f2102491418087a31f5e4c2c456842f114101860308301149a2914528820d8ec22112030cf6300c208347c08ae316422c8c75487a701d214ac71c420d9ec6420482788ad122608343d387ad0ec214bc573420d889e0c320a5cee316262b8458b8b1b150a292c55b852f0ec24eec18080611b66283c5038c0d0bf617e44fa8c09074e22b465487ab12260c3202fcf112682457485d805f17622e7ca3d41038eae42ec7888bcb17a245743f18a0f13ea27843848483003e4d041068103173e052c07c900682972d6c3f18a0718120f240a58f63163d2e7e1c383f307de482a5adcae315ce2d1e3b08d76963f551440287e3141227245038c09141e) (ReplayFast.packedGroup 6 0x28cc51a8a371472332c4db88931faa41842ef8df51dd245a41eb94cb069a492c0518aa284532a6c043822f15561dec54b81e5153a03ac5508007147e3ba45cb940d152907160758aa1000e28fc043822f15561dec54b815303ca18ac37884890a5e18fc4dd889304522a6c2d88c1110a20712117c79703ca021c37880591536280c02c8a9b101a03ac2278d01063a1dcc43a4229810e079437884891405079604381e50ce22ab2107caab00b207be2a88a9a83cb021c2a88a9b00b22aac0f2877b152d0796410808703ca29e418b820e83cb03ac5508007147e0f242a88a9b1dd22e5c54a8c0705350716a038161972e3ba2075c0ad00b22a6c2a880ad010e1bc402c8a9b187e2a5c2ce8c1114f231fc553825f01d62a8c5bc8083155a287c6048a9d0267154c6ef8a9e81d702b402c8a9b0aa2021c37880ad00b22a6c9b48a02810f0fec0438aa1015a020c2ce9135101a3e44117892f02c229e2043c3fb154a03ac18e8e17010e113c5538a9d153204cc0c3d15d155504ce2e68d8920d103ae1fd80eb026634046ba8a79030e0714555418794f2096c54e8aa5240e211c5568553153e173c1344133800e28fc0758a9d0c6a18ac54b8153154a2a640999207154e14bc0c2413387f641c455540eb8aa20fea043c31d07f6163461d87030dfa0c746e589cd1f21001e0c3813314f203ac54b80870fde001c2d289cd155607946e34133810e001c2a98b1d153e07bc72081330e02094455585671f2107be003807d071e3d1a075c3c9030e021c3f780070b4a07bc37e8703089e435c5518aa715322a940758aa10c762aac4238551155a460454e41ef8792061c04387ef000e16940f789f70dea22145538aa501d62a841148847155a1d8420e89ef18120c62114caa107922aac6ea887483df297404386b5030e001c55181ef1556097c6a182290e6a1ccc553884f10ce1ba43808aad15422a941648a98810f001c2d280870ff507be52e8187240e2a8c165928507922a9c1508847033a09743678aad10ba2a8400381ef153214bc2a98551153e2a744df875f0aaa3d1c11a84171dad07be0c387ef14ba2a8c0ce9207154e0a844238aad10ba2a8494280070b4a27ec55281ef063333bc79b41ef8cba1d843678a33146a272c47f89d713ea19f40fc89410f5610840088e1a830f001c2d28f151ade33643fa8a9714ba29e40c38a990e023f2c5538aa304522aac26f81ee8453097c11441ef800e16940c38a991f562a947e58aa319b229e46b78a5d1e2a2a5c54a8f032241061e0f780071e2a169466c8a791ade29743fc82f5152e1fd40c38aab240e2a9c15083190dc62a8c0ce84df04ba1544a0a4319a40e122479e870c830f07bc55080070b4a1fd40c38aa506321bd455384a31b1222e218cc1ef15420c64251cdd515590c6655180070b4a1fd435a8cd914f23c5454b8d6f14ba097c6a187330e6a061c55281ef15420b265c088b8830f097c00385a519b229e46b78a5d1e2a2a5c0c387f483df001c2d28cd914f235bc52e8f15152e1fd405680eb04be061e3748aa70dc608a455140079536016455580ad240e2a84553818706322a8c00387f90b5a166454c862b153a3a6455282c91536016455580ad1542172454f81ef1069001e54d8059015a001c54d8059015a3ba40c38a9b00b227ec54c8aab10be2a5c42383191546481c55380ad172e2a542ac8aad100e2a8454d852f153a3b841378a35146e176c2ef89f5136e23f43664319830e2a6c02c8aab210a2f9c18c43fb95360164190c0ad000f001c774431f886610ac4e483fb01d22e120c3ca9b030e0c6602c80ad1dd1097654b8a79152a301ca5187b6830f2a6c02c8321015a0c640f78a78810f154c3218aab04be16941908a5d063e2a5c18c8a790c822a9c1148aa30c9635940c3825d010d061e1908a5d063229e418f8a970c862aac12f8641154e08a455185a5153e192c0758d65155a15540c38d07153a29540eb855d094628c439395408c971fb4321c5530c960c842d287f5240e21445568aa71ca21a5432187390ebe1d8455286ad02e21c7a39cce510b4a1fd4903831914f20c8452e8851155a2a8c34a8643153e2a9c367819d05ea20741a485511cda28cc48f9189174e0b8a321c81506321694428831f064215447a38643142a51ea325c321063230da0f7c049172e2ab40f78a948c87481c40680ad15421fd43fd885110be0c641908a9714f2190c4d88a9e8c872a745528aa714ba1b0c1508aad0ec232dc54c8cef1e5a28cc3938087154606744d79092810f32640434641a40e2aac02c8a9b0b4a2a7c3fa88670a4118ee02c9071153518365528b5d0bee199c55345ab8eb6395a2d3ca69009229da2c2c79d01e6157e1e9812107b505e68f9869d114a05e487240af945a02ba2abc53f0a8a21b4aa48bcd186204d40b48c81131114061b1949e898b1cbc97044a98f3614048e5881287cb164c0b583e489030c247ce40eb81d602b21c0c2b5260509761138fb281cf039c625423180f63eca106cbbd162d080e37b84490b36151c9b4907484030c6c73d41fd856e55b20edc6b923aa43a47e141c582c2063602c8dc71535058654b80eb954a03ac2a880eb031a16742a98a9f10ce1fe417a81db02c2264c0e28083155a1ffc5518a5d15322a7432e8b6f1a860b940ce85ff1b8a1ccc2ec88a1115a))) (q (q (ReplayFast.packedGroup 6 0x1a3a02ec65d192209dc8d940599096462a029c09d1541001e0498aad0092020c54f8aa1013a024c556808700b2001c42380530b421fe48ae80a680a7481c5538093155a211c0418aa100922a7c02e805900a62a940438a5d000e28fc54c870d0a6e3da454e409380ba01640498aab015a481c553809b0b1a1684103409b812602b45558821010e026c8a98dc328f5026e02980931556481c55380ad1542208404d8a9f19de28e44498a3513ea2a943b0808714ba017455186bd000e28fc54b8d591a663d3a04dc55300b1024e02c855300a62a9402e8007147e01640498551153a097c0438a5d15462a5c1728b6f153e175c2ec8fed10862e3a049c18d00a62a9402e880d1752219c89e8a9900b218d4551848b010e297435e80070f5229e42a98a9f0aa2069c54e405d80b201745558093154e126c6e34093800e021c02980590126026c54c80a3153a2ab4552922d1e6d028e2a880588137007437d85a10aa22d82049c78300bb01640298aa5000e021c00e8a5d147e203490380ad154e2a840498a9900ba012454f85371171024e40680ad240e186202ec05d101a02b45509207154e2a642978007147e021c52e801300a62a9455687610d861f64655832f08c62a7202ec80d015a2a649038aa7155a01640298aa50aa22a743158d9a80b32a6c02c832100a7021c52e8007147e014c04d8a9701462a640628aa700ba1b8c55180931536016455580ad038a2a82049c55100a5017602981ef02660314553808714ba001c51f80a31532004c04d8a9700a615cc02e811b00b22aac056885b15422a5409e88d31292024c7a7924f118d04f60518a99018a2a9c02c80ad154214bc0038a3f01362a5c0438a5d05421b6c00989f5111e25ac6af8d3f23ce126433b8aa282670314553808714ba001c51f80a31532004c04d81fb152e014c53c832318761fec54d859100ce361c89c88d31abe2a8a062c09b00a6021c00392070dd22aac02c8395140a2a6a051c09b00a6021c00386ef1ad60c8c1ca80070136021c37780531ad60c8c099833c8137014c003809b0dde37842ca409b80a6026c42f820e8137014c00380a315461b8c61c809a8147014c0518551153601644dc8aaa8147017402980a315422a640438a5d000e28fc53c913904262a6a051c59110d6127a029c05d010e29740038053015a020c02c8aad153631fc2ce8aa703ca058c63a886b1bf230fc32a8a7910f6031435a813d028654145518729033a227c1a487af049e0d0a029c08700a6028c0c68aab108e2562051c05300ba0ee4429913080a7028c0c68aab02c207dc0c3805282c318ac8ae8a9b1542058454b8aad010e29740038a3f152a301c9fd8eb883ef06345558aad014618ac550808714ba001c51f81f710b62a544038207220e2a5c60393fb1d75081e3cb8087000e457450c41f79556028c3cb8087000e03ac0c38a1881d727f45178e2e8147028c550409d8b9a2aaa02ec0eb00ba2a6c02c818680bb03ac04e808700ba27f4717831307de0f9c4298a791452541202ec56501d60274553808714ba001c51f8a9900261b6c1038a7910f6061c0fb8aa30e5206741148aa1010615445568a9d113e0d941b3822f085e22847a3817700ba109c43e405d8586022c02e8fe4845f021c52e86db033a1ca45508083155a227c1b38365000e28fc0098f8d138e273c4e88c0912da240c7ca81f927aa1e7c736422981d6084e838818683ef154404e8aa71532081c07580c5154214bc0038a3f0dc6061c12f808714ba21ec53c86db002618ac68381c31ebe10842218499194a259c4b7896b09f2310c48189b5215a07dc14b8fc6840f03ac0c380eb0f52371a075c09d01d602b402c8a9b0aa207960998a99015a016454d8083155a097c55381e50dc62a8c3948553000e28fc54e808714ba1b6c0098a97054207ec3498a9f1bbe3cb4137884314661da447f891883cb001c51f8a9d010602b402c8a9b155a097c0438a5d152e0a840fd81e5153e377c2ff8a33146a28e447f8ccb1abe224c8f3911721222a8c0a7808b0bae45120f2c0ad00b24062099c0ad00b22a6c2ce8083155a097c31a8a97154e001c0438a5d091215444fe8a9d0646373c55184fb026503ae04e8aa7010e297454b82a1000e28fc550818d155603ac54d81e50dde15444fe85a110a22a741918aad10b62a546038f411dc107960758a9b013a021c02980070aa22862075c053154602740c68aab15422a5c553808714ba001c51f80eb153228640e2c969066e2ab2075c6ef042600fc3c5827f05121ee427f82910e4a1c7c23a935b1bd5014e3718087031a014c555409d810e001c90386e917822aac02c8a9b18fe25f47c28171072a07141918c3b13fa18ac54e8a99013a436c07541c58dd225f40b88f851b92483c2c6809d177d03ae903808714ba001c43d8a791556016454d8c7f1542097c51f8a9706462ddc6fe827b1559021e0758aa1010e028e55392070c762aaa043c007147e03ac55081e5153a18ac04386f10f2e08bc555877b038a2a64051844f1a0235d42d0884714f22ab41148553153e2014233803d040e115c7258ccb1e8e28cc6c042079aa6081c3584229955a2a5c54a8c07100e3c7a051c0eb1542001c51f8087045e2aac3bd8a9702a6079454e862b0de22a6c1148a790be6216c4238a95180e2ab44038ee11086) (ReplayFast.packedGroup 6 0x2442112c0070449160600389288aeb001c48d456d800e16da267c007099d159e00392e88ac3001c5e9455d800e39fa192c0070649156600393ea8aa7001c2d74329800e0ca229bc00710e114b60038a728a3f001c5934513800e2b5a27fc00710ed13ee00385b2864f001c19344ed800e2cfa273c00710dd134e0038872893f001c5a2449b800e2baa227c007161910e600385b4886b001c57e442f800e2a3a213c0070e21107e0038b38883b001c384441b800e2cc21ebc0070e250f46003870e826f119409b819887732c8c2e68b3a850f4b0454c40a3954634f45524049aa36028c024809d153d028e0518aa084cf099c42b80a30eee1df49179363017104de13b877081471ddc0518855107d028e0e080a30eee21541eb8d57154a044e0248dcd0286187c640828724c2309420d939e8147001c55483b9230a1ddc1dc885507ae0e6c9598bb71fbe028c0248a9f083a044c2cd85808227001c1fd854710aa196c3288d2f026e4dec30f81131a764e1c19487271546097c20f8a0907a227248f082f2883f1a4c8d8441d8a8e21542d4865b0ca2059c30f83f99cba4e1a1f6c705003616a48da40a387da012454f841d000e028c050825f15462aa454b8be5152a2a6454e865d20b61fa4631846316da284c1fc92651bde048c16388930bfa43d46ed441d800e012454f80a329422aac5548b57082f174c22d8a9a8147028c1fdc00726ae2aa2051c00704be2a745518aa9152e2f9454a8a3f1532028c32e905b18c6118c5078a0707f22db49328123015237bc4b589d906ee17f4163805d1a6e3d921fcca071532332468e8a9c87af21543bb862e87a32824a518f0115450ee63bb83d110aa18bc1e888550eee1cf41dc93b50a7e1c740248545083d0f463bb873d07a248dc7a383d1264633f21e8c7770e7a1c7402483b907ae1bdc37086b507860f4454f87e3140e332454c8aa1154a449c54e43d78e7a1a2c2b08a0a87a31cf43bb8831109238121e1c00715510ee639e948e81df1c7c077871c875f4df49d640fd800e44c407e8e28872b215432b425f84be2aaa1c7c5a316c10d96404880720d10a069a98280868705c46f18342869b147c2898652868f2e5486f433d86f239f219bce59006104e636887d90bbe176c691843123b20924a72819d1efe3db444c852f2ae5041e0ce900102720b6c08385428667054493c88a0865f43ec7be423b874245d41e888db171a08ec82141f98db207e2191c67328350c86330824729c50c7603e94428633139421a4317849228246398a071f16568c9cd41798b8205e2189c2c311050bde0ce8fc885933b54782429b909a45e46449400852f1a74350866308d10a26218865d0d72079c29791d91f5e283c0ce819f12d612646c5863c84ff09d4661427b8e3a4a9c3e842738a5a420a134c36f05e20bb418781bc808b011443f426790ae203a12ecb7d102a4cca12dcfa718b9094617d87e51426224c5048c7300460d747c5806908520b04161941b08621094082887d07b623ac15081a2848b0bec3f28a0f12d6282463989c916fe10c4a72941b00c609144d242418842506a118d4e100d219dc273422fa2aa3e4a114c67d033e269210dd1290ad2139421588a111060b0c7c5421386f2112c4c0420f8d8a10e2103d1e91e8d07ee02890f083ef167c32984eb234a3d1a058c86d1cc202c20f4c2b709d907962a386f70f9903be119822d01de010426684d30ae905ee4328c1f25ce0ffc0b4817a838b0adc18783fe835f091c1218ece834f05ac2cf890f179a3e6a0b0cf63115a06ba09ac65d0ed6317208ec2b727f903f630f8878808f0d2c15f8947128a247c49682dd0666514c1398129008e03f4457410186960afc17d8a33146228e448f8c67125a224c69582dd0fca0ccca2983d521d60f4c0f4810104ce04740238c6481d71eac3d3824909c62e32073c9130549030e5038cc9141e27d47f791e31be63aa205fcea51d262e4a05bcb1500922cd2035c56929c201aa041c7e7140e1ffc62c85e5171d0206a518aa9153629e451f8a97289e2a5203dc44900f615c49b484491fc21b9434681a71c5a4b0c3588c990e8a1684488859b0ebe115c1fc85510aa64b8c80d8aad105628cc6658c670aee1f9c586407ba6d211247f086e50d1a069c71692c3193215b404084490ea61ecc03d9074810315b49b484490dca1a340d389c50322326404180e70eb203ac00e80811d36244409a83471356170ca518a7900b6516416f890b2319020e2b693690dca112464c808302c23ef2041c56d0dca069c9b48c99038a020c12089f70646030c05f80b70d063eca0e2c4491fc24da4372868d034e38b4961908700b60f0c2a98f4719321c9c4888135038a4b8c3a38fb3052205d403d81130c3a0c9ca51945707fa1aa453c41c58dca0fe209ac56d26d211247f086e50d1a069c71692c30786326417b87b9026a13040b0c231003904d609a813b0776016c3af8911138a1c9c2918d170f6615340ba8655068a184ca5183c1206a515ca2c944726aa29dc0b08a5e834f11247a381b10d190636187919a830f06ac373929282c3116452d413d82824d32099c3ab198624fc80e88e916a1035e48e82ef26ad031615b931d0c4d02b615b83ff186246b409a8bc0814f00e41d740a3800e086a04dcca91719024e35586ad08ea0744a3c408781ae)) (q (ReplayFast.packedGroup 6 0x4da42c880950e9e50d204ad369012a15ac4319434827b16442c683c3228e025417a87050b06006c15b8221031238cc385871e812b160c38282b7051a12ac3bf8094819b01b454a40cba53a1b6a029c3c3228e014c05cd3410b21014e801805300e3163400d83c30b220bd40b585a9017201c406880cb0a8205ec0668aad10b21b0c20082b1022e4cc41cb40cd878601c429d80b90196163400d85910b5233ec0b582f5104204f40ba883d01322a9402082ab019905d6410813d078602e42c6859105ea032c038854102f616a400d816b01a233ec0ba81dd1f221bfc2d6821d0356013a0eec6f30d6105d62c6801b0b520bd42c8816b236e2a741e180b9154e01c467d808908ae129410e90b90b6e1afc0d58aa508ea1fda09ec58d0b220bd41e180b9019601c42a0817b0a76006c2d48cfb02d605d40208099040204f424381dc8403163400d85910b5233ec1e180710a760bd40b580b9019615040bd81750082034402d82010de6074425e87f7084210f421f8a9b0b6e506a100c58d003616442d48cfb078601c417a816b0172032c2a0817b02ea2a9c068805b154a07747c886bf24b2108c1208a9a82eb006c01d81d3039e46dc7c88281214501c68a380b90196163400d85910b5233ec0b582f502ea2ab4038820100760aac0e981cf236e101455290a310ca2ea4140c4730b59080600d85a919f605ac61e81411f6a46da09ec5a902d6006c41e81d108ea1fdc8db40718b52006c0b58cfb00e22a9441e813d236d05d68a38591076e187c95c40718b52006c0b580d1019a0ac40ba8ba90dfe18c425f821d098200c40d5841500e105d6432865a819b087c20286ff10ca2ea2065c5a905ea163400d859102d6034467d813f236e20f455280cb02ea2f7c25f84b9187a2ab437f86171f6a2ea464082ab10ca4ee406641758b1a164417a85410a76010495782ab155a3204066c21f042e1bfc0ba8ba910ca0a02065c58d003616a417a859102d633ec09f91b7107a2a9423984770b0e428c0208c81255e0aac9ca8aad043e06ac2528ba910ca196205cd1470b1a16443679565249a2d9c2c140b590c60adc8bb875518da307c100409fa28e18d42c8809f02be163401e854f00360bd488a854d01720504063802d016902e654d91470ae602e49e4871281732a6c17a8721018d027e31a911515362a9c8a382f50ae6027c05c8511019a154c54c85c9200614945568e350bea032c44640cd8172144454d85230c6a4454553809f0b1a451c00d80cd1366319c5ae87e30d962a8c39c8aa4819b2a6c17a85c920062ab42fa863f028e356c29240b9953618d488a809f0b1a451c2c882f50ae615342a78041017200bc00d82ab050a482c25a80cd0e4338d4389c5c90a490a1631a85910b1a010415591470a9e006c8a6911505ea1bfc10f828d050a1c8204fc573013e1c4a39cc58d228e006c17a81870e2717243464711900a457c95f8ec923323fbc5f1470f85960bfc29642c5858a3e7a28ec4bf0a3a46d2386c16317811466436853f0a322e44a9241e990da07a2384c86d0c2a058c04885668e0714fc30886568e0303c41a04327864e100237ed41f00811bee2a38d968deb1be443682b702c6325c98146f1979a15149df46ef85da0bc40db8328855b1b9c3c081d3055a1abc3e885af0d111b8e3738e668c6f3a9c53886dd15d1127e5878391093d0cce67080fc863305c493041138f0e212c9cb81132261075e0b881d70e3e1c94006874b0a2e1362113c5cb0dc5054636b87eb142226dc656814d0a5e054480185cb1426224c5038cc9141e27d4410912508be410431b89ed04f24742079c7650ec61ae407988ad12aa0c64982872d0f360cca101c203044e1d4c6d046e98d121a3c37f89c48dc7173c8b446dba5160102367d14718a616321dbc58d10b20edc15586c385ea40248a346c196aa0f0a271c7a709c61eaa34fc6d11bd90c360b38652800304b434f8277236600046ed42a9861a0aa235ec2c11e6502b637680ac8d5b1b0c5ac46a9900e1ec2352c7dd1cd1035e37380d684a31b5c12840efa46e03ba319ce83185116e62dc8632801316e400440f78b7203da26cc5b909b11a56a488a9e81db03b454f40f181e22a7a2e2c5c5153d18963128a9e8c2b185454f46118c222a7a307c60f153d135626a8a9e89af135c54f44d189a22a7a346cba1153d1a0e4028d8c815b0c3c05643ef87de1e8233ec7d90d8119de24486a4812f1bcc04b40c58e0a03120aec80502b90be617c88408ce70bec5bf4671a13a106a325d53d0785120636e84808c870c2468146418d723f0a204c07b16c10e4e20483928c7b1b745fe427185f609c225bc8cb096d18ee4028e7083671bfc0d940958de60252317d3db089d18662d18bc68c271544501460d8dd62e622f9c8591d25089e2d182268b8f1bfc4d645c38b363ab22e0c59f241907ce12481f281b31d2406c45b7947a0f0a2dac049155916ce909841e8b634c4424f443596a610d22d7c415255114b6776852c8b5b10fc21145a583ce22345048a071422178c2f08c43181226dc85692bf22023f42292c5c7153d026e297815511c6239444d80150a4a126483284e50eca026a2d0d0d905f9167635f869c8b33201c41745958fa21f3415784d2837b183479c4081806201d45e7946f0379001e00380808b23001ca50458d800e) (ReplayFast.packedGroup 6 0x401d8aa70dda2a9432e803d154209c40b58071155a02c412f83c310da05ac02985ed0cae14fc61394a329bd014e02983c2816321b460f838906ea31b42a2946b270e46540584071a28e16440b583b70c3e4abc29f8394807b00f43ab8590807700041a4800b15320f0c55186d114f20c042c681df0b221e5c20e869300762a840f3852f1412283c5038c4312d6302408b837529462a541b280710ae645fc556904f21023d8c45688b1112e258400a8499092e3f142374071952a0d941e1800b153229e455081e7142226dc5038cc9181228244cc83010b220f2454e862b195a419c0388aad2006449488588c508ae16fc261825480e3413c8408256807704c401d405387364fb201dcaa300160f0c54c86d10692014a000c34900162a641e18aa30076030455380710b220dd4a518a9506ca2a9432e800b15320f0c3688a790b22000454e80e115420a2402f8a9a81c3164443280e080032a940058a99078629e4180858d03be118c4cd8cc51ac60d4c4ea8763000103861e191470b2205ac2c983e50caa2ab42f688071af10306551803b154a19740058a9907861b448a385910792163417a8797056e030480680b5183e0e1c2918e4524161d7c0088cab08c62a742a88a9b086212644b3896513922f645eb8e2b0d3903062c68591056e002c54c83c30da229e48a38aab007a2a84138816b10da0384613818f152900f655586351c1500ee55183c3228e16342c882f5018200ec0b5815f02ca0fd41ef83f1154205ec5e0849d1c8a31b4130403b81822a8c01d8aa1007a05ec2c68591056e0d240058a9907864b045048c430366468460f872704be4cd20d9c58d0b220adc98e417b80162a641e180110da2163455381e70a5e283c4b5817a807b002c54c83c300221b442c692c11412283c4b5803d154e14bc0bdc4990862184c54d403d8b220fcc53c8863155601b454a931d266100ee1e1858d0b220bd401e82ab03a6086497d803b02f61b0a01dc03b007e1ee20bdc5910b1a0aac01d803f07c20a4201ec34900162a641e18aa30da216440bd886510da097c555803d154d05ee060801100162a641e18aa30da229e48a3858d0b2205ec36782b701c2309c0208a950286195c86085230a8a2a6c60f843115561264036896682f70f0c553834900162a6455186d10fc628246218131022f097c7098aaa81830d24551858d0b220bd494e83ef0f320a4c15b82b107e22a9c04b83890182074410e8e33022e2a84098d0bb0b21045e1e18aa700162a64368811681831644551834907862a9c04b83750712002c54c86d1046e0304550811783ce14bc50789f50f561d7c97540c18b222a8c1a483c3154e025c1ba8a952946307c0058a990da2451c17a80c1153a045c2cf8a9b0262195c14d852309d613cc556868d1b5626fa098c00b15320f0c3688a790bda187c55688070d3e537c9f6826f00c63f648244117819e081432a40c19f6a02ee2c98654812f002c54c83c300e31b44029c25f155600f6394902080170f0c8a3858d0b220bd400d800b00a62a943798071007a0fc43cc40718786451c038858d00a62a94379800b0b22171c03d9435012b0e24060405380160f0c04a8aa7228e01c45508053155a163400d85910d7e1d840bd8aa30dfe06cc54d8b5d1aee281c60480970d52177454a83751555025e8a3858d0036164417a85970262025c08b80ba826302640af9439026218940a241b38b461544204417b8d260f0c334865d1f220dd4a518a95100e05d635f94de80170f0c8a3800b00e2032e55085511536027e2e48090812f1afc8a385970b1a006c2c882f50dfe06cc211925f08ae0104155821f20a22d72005c5910786451c005816502be163400d82f5012e171c37f81b30062032c04f40978786451c038862b153a1644005816502be051c04a8aa71542014c556858d00360f2417a8aa30b6e36c45078a071422276460489b70c7e148c2948097154a1bcc94e804108f2401c25f85a32869025e1e186930ec2323c44e8bef1319002e1e18095154e451c0388053155a16441e48097154a1afc3b0817b154619740058a9d0c562fda005c1750786451c2c6801b0b220bd42cb8e8901a21544919800a82f7025c0ba83c3228e163400d859105ea1bfc0d99251013e165c744925f2749027e2c686ff078602545538053155a2a943b086bf228e01c4550801b153a18ac1c78d79013e1f646aa8db6812f05d404a80530786451c0388aa10b1a006c2c882f50de620f454e803d0b8e06cc0c3807b00624a2c060809f09ce025c200403d8786451c038858d107a02545538aa31b62281c664803d08ae1e1201ec3c3228e163441e86f3012a01c400d82f502f6168c8db803d1aa505ee02983c3228e01c42c6883d012a2a9c5508aad154636c45038cc90b6e2a74379801b05ea2a6c04f81dd1fa905d61e18095154e451c0388aa100a62ab42c6801b0b220bd430c8a9b02ea2a8c2db8db1140e33240bd86f3107a2a743c2809f1faa115c0eec4bb01121084a128e3082f7014c1e1914700e22a842c88095154e2ab45518db1142226dc5038c09141e27644fa8a09139216dc07c8a7906020f245528cef0ec203a46478f8f01222a74315898d106604ac13a82c882eb0f0c8a38071154216442c68619153617743358aaa827b135438e40958786451c038858d027a))))) (q (q (q (ReplayFast.packedGroup 6 0x26e3b482a2809f03b401ed37f0d1900ee00d8e6f1d12061c02784750b59002e3e2868c800300ec55385b5013618d400580b10b1a000401d8aa70df2164415b803d0ebe09ea01ec0b100162a641e1809b007a2aac2c6800100762a9c37c8591056e29e417a80e101720e6c74a8a331462319c03682fd152a2a9461383b317821f44287863281c302c40058a990786026c31a803d155620842c6800100762a9c37c8591056e451c0a3815f01c23a545198a3718ce26dc17e8aa51782048467187d10c563952070c3c3228e16440af81470162002c54c809b0c6a00f4555825f104200ec553800114f20c041e4858d01c201041328121154a0bf45048a07142201b460489b70bc604cc2fd882a8243010437c8bc1055a16544a6854881c302c404d8635007a2aac2c6800100762a9c37c8591056e0384552877f19c61f4454e862b0a463212070c0b100162a641e1809b00762a9c3628d770ef204f205ccaab04be0adc53c83fd017218d41e1882b146628c474f8c6700da0bf454a8aa5129a4cc205cc635155618ac05ac5511d3d02c601d8aa70e7a000204dc3c3007a2aac2c6800100762a9c2c882b714f2451c17a8aa104e221b49fe81e907364cc454a806d14623a543af873d0ad500f6410858d000200ec55386f90b220adc00583c314f2451c1e482f5201a1d3c05a8e77007a2a84138816b01624ff201ec6351eb900ee000800b15320f0c53c83010b220f243cb803b007a2a840f38a071812026c556809d15561d1405c85990ab22a5205cc3c300162a6401d803d1542026c55681e7140e302461980910c5502761e181e7140e302450889b71412310c3ff80870bc642b474a85fb0ed217847e8409b807a2a8480180b9013900f61e191470b2205ac0058a990dae000453c82f501362ab41db89ab15561f8c30f88591412283c03689f5152a0ed420084051d4a0a4c01e875f2a69026e01d800b00021634098825f1556026c74a882f0ebe1d8455286e701c22a742ff811793ca1a32070cf3503a22da204dc3c30016494c54c403b8002164401d89ab000200ec0058a9907861b5c53c83010b1a077c2c883c91542079c2978a0f140e28444fa896b181226dc0708cad020a04840aa809b11ca2a9444d86e7002a12643a291b881c32a841cd83c90bda01c44e08aac8077002c54c83c30dae29e4180858d03be16441e4825f155600ec55081e70a5e283c50389f51812021c03884a2810f0f0c2e685a520d100ee1e18aab04be0e6c0058a990dae29e48a3859107920bd40b5803b0fc628245038c4300da30246648a95010e100442c8aad10564afc3b38e25198604ac34685d3222e22ea043caab04be00042c6859106924cc44098727010e2a6c2e9900309a2152c5564087a662112c043403b8786002c54c86d70fc604bc1e191470b2205ac555825f073629e41e482f51412310c03690ad152a00ec55683ad2006216449d85d908022e3426d93308077097c5558a791412310c8568a07181201b4097858d03be16441e4803b1eb60aa41d58939122500ee4148821155629e4504806d152a283c4fa812f0bda0f0c8a3859102d60e6c0058a990dae0f2417a87a70f561c9c2938cc304ca09d401d83fd266207dc54d85d301831344029d1a50d1900ee2918aab14f228240368a95140e302450789d90786451c2c8816b00162a6436b803d00762a943508463153a164c329403d87e6195a01dce25007601043c480ef068100ee726855b1cda1c02000c00b15320f0c53c91470b220bd455186d1000200ec5538053155a00f40b580c1073610041fe88650526097c555872901c2079c08b8a0f10524a7a08bcaab0e52097c1e186d103ce10ec5048a07142214ac4e48c431812045c95f82d705aa0b341b38c170cf62284093812b11563ff2060c3c3228e164401e816b00762a9c0298aad0002002c54c8aa30da2163417a80c110ca55b414982ab103e1c9c21d852308ba195c02085ed0c2220149f640c18786014c556800b15322a8c368825f27da0f0c551800b15321b446738053155a0304304860503d903061e1803b154e014c556825f14f2002c54c8aa315560384368858d03be16441e48e49018103861e186d11b22285a060c82d0ed2317c456891316e21ca436882a90f5a14ac5c68367204100f61e1803b154e014c556800100162a6455186d114f20c042c681df0b220bd455081e71412283c5038c4313ea302404b803d04be2aac41787290bc2285c2f185fb1972228204bc39b012d00f640683c300162a6401d8aa714f22a840f38a071812283c4b58a09139214bc0298aad00022a8c3688301228e16340ef8c9b007a18ac2fd8551153610c409c8499105a00543b48ca2807b0f0c0f38a07181230cc4068a11136e283c4b58a0913921b4465693ed0b32051c09c8a95153600f4803409783ce28444db8a071812283c4fa852f0da20f240388cad028e041409083fd052610ec3d5872d0e561da416440718bf617e441388290f5632a47ad8e070551014e000859100a622d45554053a0060f0c01d8aa700022a8c8a38a790b220bd440685cd154205ac42c8401076a025c1aa8a94807b03b44ad403b8b220f0c8a382f50002163415b93fd15424ebc55585cd0786451c2c68591056e0bd400093af27fa3cdca1a400180162a641e18aa30da229e48a3858d0b22) (q (ReplayFast.packedGroup 6 0x28246178f7a82a71d140a8d2371e8d05361608312820747f458240f582a6089c1ed40db9012036ca83408f873a405a025c3c31546023c0c494a301ea164402580491c861f94504959705ae400a07ac189011e012c16a85910fce281c6648aa10aaa1e1c02490031e8e22e4892845704aa0cd49308d271d8a05c40eb92eb1c5200b46ab84d881e7145426c408f87862a8c02582d5117206242c887e7140e3324801808f224a2a82047c1891e8e0b540258103091222e42c887e7141227244cc8a07199203d49918e4314f2400c5538a970fce284c4498a11136e281c6648a0f13b227d45048c73139212240bb85650ce62a842f7910b154a19745f080f308ca3e3c0478727029a207469883491fd103d611a90030aca1a4c3c392eb1dae48dc5e2837f176e1c9c261937f09f203d406986b5154217bc89285bf0b961f641c9944a82073d1c2a8804b2646062453c900305aa158408185130836147c22784ed0aea126c0c2841f0f0e0cd48678bc482073d1c11a82d50aa2012c99185610312400c2c888b90fca28245078a0713922764664835d1542449422b8335050e0544563810315a5054680185ef264605421aed003164a449422b93f9066b49843c381d107ae1aaa06ec5ef01b90536393836a81e71f9c5038cc90aee11945098893142226dc50489c901e608140a68cb0855b0d742a141858a5e449c231865d030a263c6db85cb13921d943b180e91a61054654c80dd8cee0542025caad0096062416a83c31e6e201480d85910559012e55682d520360cac06e848903120f0c79b88051e8e05dc2c888b90fce282450389991812332462c92bf105e20ac7648e4b0af22dc4458800310fe2584025846b0d2e266a164c2d51541000e001840d1df103760c482d505922ab42a88f37100a0374289849b085e113c20d8a950a3e0e848469271199a333c5188a3508be107c49685cf13ea184ca2985cb0dda036c36684ec81bb037479b42c9955a0f0c16a8f4720363cdc40281890b220b2206ec59101ba2014156cc1d1d7503762c888050be2279c5678b2115722a1c156838906961f945048a07142624b46048893066a4f9c1ea80dd22ea3f64a5c438b84ea16021c4cb210da22b8a1aac5f115410ab61568ace86a742444e9808c82f705ec0789316869b1584672432184e244344028c0d16110b568e683c305aa453c0c491d3200600040898745173a0c7672194a30fca28245528aa30cba0b5e4cd880915290b561e182b1955a062400082d5180e0ac216ac189059b000479b8f47117220142ff82c9983a3602158cf3725de22e2137c75f183a52d2132cd811e8d097640288b91e8e17fc6c04241858e21fa0c4ca97078609040c48f751916097412b8265273a15849c9826f0fd6281c5508aa7153a332480185ef1532449c0a8426f84de453a132c3c3048206247ba825d272609945658257158e322c56886d10fd6281c604837b155e4b5456d8f370bfe3aea156cb2b07422ae2132c18907864e4c156837b0482301c1328f36855b06247ba825d2726095c03e8c8b07160dec1a482410b3e116c1378f470ae234d484d83d7180e1c74391875f1f9e36942288aad069a52d40a3894a8557022c34142a396860e8455f429b9492443452c42938fd6281c664848515de2c4422f85fd0aed09c65a1910d161509760c483490786090412e9003273a09c42a88a97154228fc5538f3902a6281c5088a13199226dc44983db153a3c946fa822684e3016412ec25d03120dec1e18f37155a301c79c8a07181230cc550426584e21f9a12ec18906f6301c64583c30482473479b88b9155a44345198aa318ce2d8c553418984ca01f4645825d063a06249ce822505e206442d183c3048220742b8872708420a461448aa283130974132807d05e2064418e8c8b0b46462c1e182412726207480385711e8e22e479b87270e7e10840c484ff044a0a240b38ad1166a2cbc53681190d5a3cb49e48b2d0ebe170425086b2851b13643924289980a19fa142d15f105617c45824271940e30241408aac84bb0a14138828523a6400c335881d0e7e1584393918b078609049c987eb1412283c50389c913b233247a388b904ba116c0c5818903220f5c9398289050e17bc892864128224fe45738ea315a50a265718b2102062c8a143cae5160e449c5964271a3a6401c03f881d0cd609c2142c66b103a462c39f84ff04de09961328f4684df01f42cf826f0ae10a06619910d160909ee5908faf1645095e03e825684e315b4137c41922c10996803807f05e20bb40d4832884c3038c3c38e1884af11144a1424187f6116c10e42219042301c31582410442281c54e8aa1152a3024770424195a22b1c55786d1100e4fb2110c287154508763608b570a2508660b5859f121d081609791f6840320142f88db283ef36542259416821b14fc7618bc5021a145c32b41e9801a3b0c5e2802d09b105b603f8eb30dce30542258443006251240e8816c83bb05a41f487c88367134439141ab81de2dea0c7c36f01c244cc6138701008105ee076817b1d861a520c3ce870e3905ee26b871c82cb06ac0aac1d1287d04f60b58131184e04e41b8959e8273014c26893310267013c018413189aa014a093c0370c1504863b48a2481c31e2409e40b981721c7201dc16b0b5200ea05cc4d1006102c633c83210cfd) (ReplayFast.packedGroup 6 0x22b445888f912f20bec01294e10a6210ac3d28e5f0cde266c0c1814d191e2a2a0c1c183039508a60d093291cda04ca083cb63141231cc4e488ad020e46cc91482ad21ed0686553832b00d612243b087670ed206841558229160e2cb42c880dd0fce20142ff8a09140e0e444cc8c090c764434001c88900061a02114c7670ec2122431a880d0d9636c45048a07142627246398c0911260a7c3ec88051046209406e8b091fba16cc82f86730722337c11488a5085642a214fc6cb0ed21d9c3b0829f16123f742d987e318aa018c50488ad0a8631cc118429f8d961da43b387610656122406e863b024225cc54e81bf8c761f8c88685ff1412281c4cc8cc9037d086e5329511270906865518aa7055604cc03584890c6a329c3658b7d19ce03e41bd87690ece18ec45681a105ea0c1c1768079147d06863658b63141e27d42e8824482670dec6538133200e1c5c07683448267329c3a68132832f10ec6e9829f034101a62158b7280c71b2c3f18a09139231cc3398a071812260c3b4876713a6315409088b1115a086c0348063032d095656593f715a509164bc824484a30dec1988b69046a33a207ac9c91306266c4648bd680d701ac1e140dd81ea037430a8611235e095405c4189a3f62da20a5c4d1279d03ae32e94af08c6052a035caad00d62a5a022ccc9212215e434f8377008901ae0358c07059206243a2806b07362a9c0a982d5100a0e8c1d2863500962a6c54c81e7140e30244158603114e2dc445688e7194e079c5098893141e27d436b85d1000229e412888a122d203ac1ad831285ab1d7c97842c983121d140358aa705922824503899918123324603804b07460e841d2815305aa39b2189c3db06da10a216ac1530e8a0e6c3af87610ece048476b871d01de46bc4b9945f189e3de4344866b03762e6c37384db08e22c240218682831301ac5538313180e062415585610fe228245078a07139227d44ec8c090ae60e8c1d28635101a2a8c54c84310632183c16a80f510562a9445b865d17fd0c4e0358c07154e01ac0c4875f066106262b083a3074a012c3f881890556281c50789f5062503763c5878904c20372189c31315310c6640285d1105653843018e1486272a8c54e84312376538445682fb8a863c2a155c04b1535098630a804083131fc45038cc9141227242b08767105204844568189153506fe2e881bf055615e20c4caa3153a2a64218869f29c2408c2a1818880d72a9c025806b0e8a098417d8a3318ce0b2217dcd9f105a20140a98a948593079c3f187e70d6a18dc17d8e7514fd09863a2875f0e3a1c7ca2f8f7903162da43a2875f0e3e1c74a2f8f790cd60d2434486b503161d843f18a071426302444993a30d1a44345848d9514cd01ae553806b04c22b940f38a0f140e27646048d9f105a20cc55d87d9100a17b407a80910ce10986553806b04c215841648635101a1f8c5048a0f140e284c4e489f51812224c6cf882d100a337c54a82d515be41e48a8831301f2417c5be82fb194e29fa189cf0b22d21cb416bd0b30f550b5666f87d9086249a4691426180962bdc13082c985920d3451942c9905a2014048426180962b7457881e7141e281c4ec8c09295e5564419915f15f217b407ac26101bb1e2c3c4804101e214942688715265901ae553804b1536037455187f1140e30240358a07181203d2158cb631426224c2e885d5228109162a1823d8a6245a43d6406b8ece1da445889611136048445f88ad0ae61d842b08635101a08f4182830705f6005454c93a103ce2824507898312d6125478b806a847b15cc2b08a9916c6284c4498a0913922684218823d0ba253845c6854321d23ee206ec04b154e2a6c2b0824501ba2a8a143ca95100e315206ec7e3140e3024504892d13922a6454e8a95100e0372122caa30fc6281c604875f048a18ec130d1af026509561bf80ed0c420102122c7e31426224c5038c09141227243b487670c6a048454c824505ea00041bd82ed00b61a7a122c9a1115a203412a905f221a1a7c12285430bd629e402d8fb909b6452a12ac431134222b411e85d129c245a45c68c9f0a860f4c64980b0847b10c48698cdf29c217aa0c4cfd91a4502e65be80b8826706242688b9b0265089e11a8e4c83132f1434641538e8a207402984d1173503d631d809081bb10c462f8c0f0dae3154a70941b00722dc44568543121a3ee4691823d0fba0cec7ec40db8a62397a069cbaf246e0eba025c3c3152e06241588a7910420b542c8804b01a6036c224807b1a8a1d147bc92b70dd2133c0c8871f0fca1d7c5ca8a09141e284c08d8c7313ea223c4498d2b157a2ae455f8a5f0542132c72f81f10a52071c0538b5e81b7034c0c482b114f2164402582c902a6089c7aa87e5140e332412a85511eaa1f945048c731426224c5038cc9125a012480182610696202469580db011e0cb40c88fd31ef2109c21081df01ba2b9c56f85ef224a408ca73899a81bb1f945098893141e25ac801852f01ba12642498b0908c203d426342619a8e2af212aca7920060afc2a88abd1562449c5c3422780961d14158855103af1e1c38f80e304c2433c3738318830b14549d64153856203960248aa681bb037480140d380964cac0c482b114f2400c2c882c90e8a054c5ca88391e8e22e499780e5046a1c8c99c8cf30bde06441a484c301a6))) (q (q (ReplayFast.packedGroup 6 0x2a941d18a79248a22c455186b90cba3f044cd819f022a0532094c73f105a1d7c094412d8006048c2c887e71426224c5038c09141224b4053873f0f2e1a4c3ba871f044604b46038cc7152e528ca5a81331ca64c641368a9527ce29e2099cab918562a1a096c0a70e7e1dd4094d2370d19048e0538129198e048c0538129154a17dc5038c091d76000c55085f503d904a639f8ca68247029c39f877502963f8a08ac42b239d029e05383c2822340040e540a7800613fc79e80a681d31d1438f871d138a517c7bc40a7952e4ca4551811101d20aac553800309fe2ab48c586cb0fc6282463989c918ce029c41983cd0bbe29e41d283a30ce63b52053c6cb0fc6283c4fa8f8f0b22282408a8827014e29e208ac5fb0bf21f8c5098893141e27d42ef91691ffd044655382ab255a28245088a13136e224c5518c7313922ab43b4876701d21b2c088859114f2029c3398823104a337c6988cb08223000c27f918a820f40145d540e980062a82053c9c918e619cc6078e53209e3f02035c205014e09e41c54063857e0d2c2088d2a809b019c97b8b4f085100ce1828bf08007473400140258c5e2c1a003ca990da22a8a001c3c30066000c012806b180e0134031800722f62ab40008cc714f230341cc400780c600cc035802500061d142c7804b0dfe37a440e8fd30d1237c4174843f209a0454003801b1315018e0358025000600cc0268c07073e1bfc10e8aad154e331c6068aa4809b1d1416c86e510061e247e9855b0122111c26c926c806700940358745009a329c0198f97068e018c0a9866b17360dfc22383bf00124ce206ecf650b39018e3a286ff02e5015e77b8b0a80070094035800300020fec966821c80070f0c5568c1d0006331c1e08c07004a1d1403594b51d761d7c2f6871d0e3e015c19086e51fa6398c1d39155007e136202bc7450e3e1c7440e84d109aa094c7ba80310d1a1ba408a81112962062c0a28fd300ae12b4257830c8007000c55640338e8a1c7c01986e8800701340128153100a000c12a8ad4800700940a9832b00d61224553800315390136012874500d640cc019c4472799000e40287e70bfe35e45048a07072226646048c5918aa20bc6078002804b0f0c54b8025060a00cc5518aa700d6012c55680010d822a6c031883d16fa2a9404887610cba201465394b5152a28cc51a8a391396275c4a789f51126323c16381e0804b2a5c556802500d600cc0258aa701ba1f945038c09180e52d455180dd0fca281c6048cc718be024431d812115360ac454a4025955a00cc048806b01ba2a9c244863501d22a8c02587e5140e30244028a091392303c242863b115a25e445888f7141e27644fa9545154a2a6c32e8c8f009a00944cd40e9954601ac019883d04a211ec55380dd00961f945038c090122201460784850c7622b44bc8a0f111e27d45048573091218d4074875f105629e41568a9a81d31acc0e181710e3e4bac39380f9047a174410d40dd8d6a390c41d822481b7055c90e40b987b2486c1ea404d915a0134013824480672ab401983c280c70fecac686c0806700cc0318cc701725274994882c804b060c01280da817302e4a5a406395462a5c01980631c864d443f18a071812012c81d87e31412281c6638287041617fc3039545157e2cdc1bb876d0cba2dc44cd8973058e3df443f842b116613747d7406380662a7403180b99466319c9a74063944e0a1c3498cc700d6122402580630bfe44347fd92bf05462acc3b3812112e606fa031c04b050e331c55387670ed222b405c82cb0b222d8c5048c731536018c118854281730a1c0358aa7024223b43b487670ebe122431a82ab0fc6282450789c913ea03a406e80f90172164206ec8ad12f2150c11e843309c2037433f40b996fa02e401793ce81d32a9c155828700d6122431a87e31426224c50789f5141227243b48767115a25e409088ed180e417c8e8823d0866138414480dd8cf219840cb40d589c60b5a026cb71115a2e342a184331ba100ce1e1832b0c6a012c406803315922b545688acb0d961f8c5048a0f140e272463989d918123324026915f01ba04cc569859114fa19740748bf51a9a041c06a8cdf1349041e4168ec904fd013656a86cb0fc6281c6648c09065631443b3876901ba2014205910c8067203455381a1055608a40198b07151216443f38a09141e281c63989f513b230248af915101ba390c596804d0fb203546a68f0b09d24e6c1ad8249185d01363f38a0f13b206645038c0922a227d45048c7318b2303c5b888b1029a537c7c586651e1621fc58184e9062d00ce11482ab03422a9c03584890c6a1b2c6d88a09141e281c50989c918e627d44ec8c09053e2a0c2c882c90fb21f6c4028f8b01ba2c2434d8bf5006600dc3f9850509fa150c4198e5f0f5623cc1e58cf080672fd44ec86cb0d36224c0838033074a20cc094812d024601341ec837d0542150c479895d03960014234410797ea041c4fc86450c16269c2a141078d96041a164c9c90d9620ac4168c0f13a60e941568b090c9e2fd43b591b3033a0c7c81b42ad939231cc33986cb0d2603742428b71111222c44b1846d055a1f747c590cc855b266c0a6842b0b7622ca14fcc0918e62724365806b091218d48af80dd053e1f6c66f85910c6a203453c86731f16269214fcc0922a21b2c62c8c0f0072) (ReplayFast.packedGroup 6 0x201400a804b00061d142a88bb10d6a503c5038c09050a1d7c38f89c5175a3de20a2c09f002904ce180850a822b000c60f838707e606cc2688fcf24da085a02fcaa70006017c030c3850cd6005202fc0610096423402f81531529017e00a874500be0184025908d1da21f9c5038c09100a04542f8882b0ebe03a47778cee822b012c2ac8ab880bf00546458061002a012c001874517621ad42a8940f140e302408a805f08921ba438f875f1e6e20141424115802a000c5d886b50096503c5038c090dca3cdc3a28805050a1d7c083c71f0e3a05c486786b280c3005408a804b00c2000400a80a70fce281c60481070222054c0c58a94822320142f88d791549041e04f874500061b9c371810702a64a1c04ac0950cd5041e0018805050a1d7c7319056813f1d1400192b703ee017a030c01500c2027c35f8aa4813f029c00a8061000229e404f8191008b00043f38a0718120114a518cef02a501163f38a0918e6005402282da813f00542a887451ef23f4c37f945f0e3a1d7c100809080c31d143738de916d101161a4866a802b2a9c5518003008a027c18880bd070a1b2c03080a1014e04443f881071412283c50389c912d6302400a411180060e147cd4015a09e2a5454d8a991ec64204218852f16e222b424c8897002a324c7bf41078fb2201c5598ab123b248e434f40a780962a8204fc04b00c200045b18a09140e30246398aa1013e2a541b28a7915363d8c840904f1f820d440cf8dd8813f012c03080451542000c1e480a1193a154479b800116c6281c604904f0d963324a5185f1257e35e454a8a9d2102392c45894df0b9e25848029065111901860308aa6812f14bc0384061954601140308097014e000204bc32b00962a840838097013d041e5b18a071992302436580030792201424285f118664afc661812b22162a742a88f76814f000c976899d16fa24d484c93bd184d027e5be8558812f000c1ba804e80c3000c1ba804500c255fc00040618096054c4028003008a0c6c0ef86cb06ea0cac05083c916c6281c6048cc9090a2a8467785f118664afc04b8cc3153204ac41e910b153901165538aa30096044411280611da22d8c5048a07139230246648a9515420d947b19081209e22b44588b7112c2029c54d809f0c5622f454e85df1af201148cc8543020d029e0258aa102223b445b18a071812018454a8365209e42047b18b71115a28fc50489c9044a15443158a9d1e6e33242e7910b0a860ddc045808d22ce0512030c06100960d540a9406182a6012c0538153000601840888225281e281c604880504c904b67928cc282232a9c0258189025a18a45038c09141e276408881df032e2a842fc85fb1c862a544038f63116223dc5518aa50ec2197490b818302e904b65538111031218a45038c09152a065c44e4111825a012c00087e7140e3024088848903122a840998aa7152a3d8c40386a92102413c3b088b112c218ac00087e7140e33246048a0913062a6c53c8a3f153a34b48b391988267012c0c481110122528c00087e7140e30242448805154217c4099814b154d04ce326882b0ebe04ca0c4c12d00962a6c784815282671bcc643411180961fc45038c09031204440998aa7152a1aa43b0819727fe2272099c1330121065e5dd80028267000c0c48385009604b43f88a07181220145dd881d0c9a1c9c2f889dd04f504460018189061e0e14025812d0fe2281c604801f022233dc0288ca116f60e6c1f581971dd604cc140818e832f1074891821e8317201c354889d10524f8a0c4c12d0fe228244c18a9b02e72a8c53c8fbb147d054e0018375009e401a099cb691c4a07447408c26825b3cdc099812d2652000c2a88c9d00960a14140882917761932096c133193a04b4244804b0002528c553855102971f9c5038cc918120a14140876110522a8455185b7153a1c4432f94de8267000c03082cc825b04b42a88132828b3f6433c4133809600043f38a07199230245048561026632745538f3700020a14140829304f220a45508aa314f228fc54c8a9d06a6442a099c04b1e6e20141428eb7050104b60018bbb00bd04a6aa7852c822b000c1c2923c80770c6c01d40df84ea120202bcb0b0bfe015c977839103c609e4283812b1a31012e85d80038006012c80185c90555012e550800300961d148a7405981be16fa025c0590006012c053900282272e1416f866d064501661e1811300b2000c2c8900300920c7442584de8227044c001411186f64dfc0d481fa80c71e1c0718eb30e3e05c493092c328be062486740598556000c02c8f092005016602c800380c6000c02580a79e122a6a031c0a70e7e018c088811500062a5484686f91bd21a32091c775258d045639f918b073e052c758406380c60f0a088c0a70e7e03044ef80a680c72ab40018123025a04446038a970b222a8466387e7140e3024504892d18e652d47298c5f154a1db45b88a95120e018c53c4111952e04b40258003024616443f38a0918e627240538797101a04543ec87db154204a44128aa5074629e454d8aa30bbe4c2c2ed86b917ea2e347b6922911ea0442094c0031542029c39f812d024616443f38a131126282463989c90f2e20341558aa5154629e42ed81db0bbe3db498286411aa206d208ac0a7025a012c00181230b221f9c5038c0914122a847298a9b0252)) (q (ReplayFast.packedGroup 6 0x2b64561949b057e0d2c0808d9f1ff6317c02393e703160f54136850912260a94011802721d640c411d40598e4e1dd438f871d00b21bac95394aa80b31c7c13587cf04fa0ae2021c7750e3e1bac2a381970fa20a0c94c4035806a3cdc00a4035954600d42da8b42806b1f9c03081cb14f2282450381c3154e148400a855100da26646218693002a00d454c819f153900d602586ed142e176460486930a8e166c9b3803516ee07c456540358d261ccc454888713d6237c6c1804b10564afc75d8d81006a1dbc021850300b1070e03081cb0a42070c55341f583e22c2a0e1c0150dda070c30941f18096332460485ff22be316476492bf1a3107b637687270eea4af20e5caa303962ab20e6c81105b5072e0258a79002a073403081ed044a1b4c46e81cb036a50ac53041ed80961a4c2b287e51412281c2e68c4316ee00145358a6114e21a4c0da8a63033e22e20f1c86d2b2a3ed2002c04b0bb21f9450489c90bae310c50b88a512ae22a448b88f916ee281c6048a0f111e31cc00241cd94f200542b281cd00c2078c3698a5c83c7012c39987350d261f945048a0718ce31cc4cc806d181217645c688a111b2078c1af90590c760e8c5b886031b66140c52e804b1ac21c1c2df41e38e6a1ccc3f28a090bb222944ab88a9122e23e45038c09141e223c63989c9000a29820e6ca790d2600542b283c9039a018452e81e18e6a1f9450485d90e6622a448b88a512ae23e45038c09141e223c63989c90009073600185b1044a1b4c46e81b5039717345354005833a3f2415381f1039a001435e86611d9e120a0e1c0a50e1a48c2022c1690089068600981a0837f012c3948b631412310c409810b140e30243658485126217342eb81bf06d22284607863b115906fe5b18a0f111e27d450489c90d96091c14e867f0f5a07e42488dac836b1bac2cd8869296e00745e0860d1386383a0d0ca1111aa281c6048b8d114a238c460815300dd067e0258cc9181244348af8ec9192a09e468c41978a8e1bac3e6418b80963b9200ac0150785062621b8296802b005454d40379d2a04bc01b82750d42118c2e9860a8307012c01b8f5b01a904d6025813482a7012c748401580020054551411380961f9c50789f5140e31646cc88950229005653c801500c216dc3f38a0918e6310c89781530fba044a0a9c04b02a61f9a089c6610cbe17940894015802a05ee74f8060802b00541e1417580961db498641738bb2024200ac015153503d602589d3244e310c50b956900da26642ff85d9221a228462e8ef910fa10342bf406586ce0424196405d80961ae43f18a0f13b2281c60492270ed628246218a17199231cca6f89d31d920b0c7be8c5d0af601746ed819d05fe019200ac049002903a60768e5d02f5027e3f18a090bca281c6648d9308c6283c4ec8c731886179c18094e50116109443e808d114219f413b4015802a2a8a026c04b29be0b0c16087e314120cbc6ed90b8802b013453c8015238603d404f87e30cba470c50480e90096274a04fc04b15ce10c43f1809f1412198432f8c430d3e179450b8b8481eb000c8e18aed17722cec32e809f8fc6282402580f4802b01340a58a79002a0184556804b02e601343f28a09141e281c62189d313b2302450b85e7013e2a94ab49227115223e40e58def08ae493452e41738b221c3cab2924d0b062d9c62941539412274c074401594f20134000801502971ae45524015802a0182088c58f0a8e556c32d86471f69005602587e31412310c50b89d301d2197400a8a5081d3012c3f18a091886285c2f394df05863efc16991ce809b0f0c024804d1535027e02586d3033a07d450489c9188631cc4e98a170bce42f458188a11f7e12c2026ca7900020134074809f028a23743f48a09120a000c0258c7313922ccc5768bb913a604420a2c7750dda36bc5b44111800629d4a4c86d51f1a2f5c88c8d7109d2092c5c240e9954603a40308a7900021dd40268aad00961f9c5048c43142e319c50380a710da04440fe849d069218e2088c04b0fce282462185e7142e281c6048a0f111e272446e89d30bca044408a8a6715be06744c391191709045602587e7140e33246048ec90105044617b8a5c81d3018453c8aa3009600043f385d31412281c63380951886285c55680a7953a012c2f28c59251e2a5a04fcc770dd62f0423f404d809a0f0a022c3730089013654d8aa314f200040308a3f013e1f9c50485e718e6260c0268a96813f00043f38a091306174c0b9809590da1dd437585471c1e4c1c13582af006205a45c8870304c101860018aaa802b1f9c5048c731306019c2b486a5002901361af804c80bf49745574015809600542f382c105863efa025c00304bd005603386748007000c3ab8014808b309c2014015878600549a08002802b2ab40018061154e005402281530002027c02f804b28f6000c18d809502a61d1440b92870fce283c4b58a99154214bc05381150cd5029e35a801104222f0c24c409f808a0054001809f0cd6307c22584d120dd01160258045164a05147a24045828a011400a80a701d204443a286e51dde40cc7e98789088e10fc4e284d90e4503a631b80e90ebe35da022c0150006017c02280958b8e1bfc04a4045814e17c400080150e8a051440287e7140e3024415875f0e3a517c7bc8d95032201147ee4145828a) (ReplayFast.packedGroup 6 0x1a32092c1251559064e54985bd158904961e18f3706ba0ddc0c980610c6a1e5c3f38a09141e281c496896b13b23024664835b15022a2c53d8a8314fe179c3d185e508c60a0c1918d930d8a229c5b88889022a0c4c46f897f06ae049429a8293092608fc21282410439064e1bb8f3706ba1e5c1be819304a2094c1228137059a1f9c1a5810114123fec6cf8c73125a09320c9c19306b62a045458a7d14f62a0c1d087e720a60a4c5038a131812224c3d191d502290df6162837b90da1bdc2a3836702c6185432b43779e6e0b14334879706ee01840c9837b150229f453d83a10fce414c50982930bca224c4ff437b86b601821bbca791e6e0184162835d06ea0ddc35a87e5019b033450443778e7a4704505437590da183caad436d8d8e1b14531436b8c2a4c5a1b3c73d04010d9620789c51f3101b6122806d15650d76550835d15361774030435d86ba0f0a0ddc73d04da06ec12f435d955a0d748468a950fce281c6048f4720360ba20ddc2e907361d7c35180ef03763b2c1b9834086bb0b1407fc6f90e7a03fa1adc5bd15290cde351833686ab05ac10c9331006217049e4895a814b166c2a380a5296e21a48c38169003a16e428d8e5d1d5621b42cd91870a8e0294a5b88691d7a05a498b801d0b8654921a1c3430d663a0423e937d184e3932162c0050785012e02582c4810f012c04340038006127a1a9c04b0b490d4602593ec81fb000c07e40478096011a1a6c04b095104060258100868f012c62b433b809624f219cc0031d690cd60258b828667012c1bb42a980960aa2198c04b1acd0cbe025876a865b012c922432380963b22172c04b05c90c860258e52863f012c5f6431d8096315218cc04b181d0c5e02593708627012c9f9430d80964afa180c00311ad0bfe0258d7885f7000c5f242f980062e9217bc00312490ba60258d8085b3012c7cf42d78006551a16ac00329510b4e0258db285a3000ca6842cd8006526a164c04b26310afe025904e8573012c98742b180963be2156c04b23dd0aae0258c58854b012c7ad42a38096440214fc04b21590a5e025911c8527012c510428780962dda142c04b208d0a0e0258fec849b012c12642818096317a13fc04b133509f60258c8c84f7012c63c427980963032136c04b105509ae025882c84cb000c29b425f809620ba12ac00309a5094e0018ad884a3000c548424b8006295a122c00315fd08f60018b408477000c59d423180062ca2114c0031691088e0018aec843f000c587421d80960ce210dc0030eb9085e025881283c3000c53a413780062b0a095c00301362cca011c04b18863a5c274806d133231cc5038a1318ce3024664889324ba447462a8bed16e222b44b989a1137a238439b8023243a09242f4815720c61a0a00ac86d042d00165518003006a001400a90030772018435c80050256005453c8dd504362c92095c049002b00d402e806103c2005455640e78096266c5f481370299005602580050d721f9450489c90cba310c1089569140e302450789d90ed62a842f181350bf64404417812b01ce154400a40e7942226dc3cb863f238a37ec54e4005806a2a9435c8d9d00c2001401a8a79154a012c0738aa6800b012401a800500b9086e02587e51412039e39482d0800b018400a800503c22ab410d8f368173012c35c87e5140e302450789d902ea2824ab4865d1392310c1088a131126039c88083a520a6228c05c40e780961ae432e876b02ea039c09a421b8d721f945038c09141e276432e8175141255a44e48c43042207f454b419d8fce03d60f88a06800b2ab40f0800500c2005479b804b0d7219743f28a091392310c1088a071812283c4ec876b19920adc436820b14f2176407a8c5d02364c5c54e8a95033a085e80a8af48423012c39a8813048e19ea105c6b90fca08165038c09141e276450485d903c7012c6218fa70d7219743b5956918ba3ca488f41e1806a2a920cec58b1cba05a41b981e3259505ce2cd9231296e4c5a002caad006a018453c800500bb000c7c84005809600d48d88a091886285c9898a131126281c6648c09141e276400a8005154a01740ce8a6102e60d7c0c58134833b162c63989c9033a2e2454b405d809619743b581750f2e310c50b8205033a07842cf91c9026a017456582f91491017632e805c840b012c6218a1714ce298462a8c5d01cf22b4073850083c331cc4e4819d17120784565420190da4c5c3e687cf0a7e270a002c04b23624c4c5078a071812001432e89d90ed622e45048a071992302450789d903c33cdc07ac04b0cba266c16180f4800b0f243cb856514de3cdc0f0800483fb1f945038c0902ba1764450412d825a44320fdd0d5006107de43681108387012c1638ec91efa22245b88e4b12ea21fc2648412806b2a8c025803514f2400c0e1806116ea173455086bb152d072e00186f308ce0ef419941c381ca00d601a8aac832f012c9014035802a3cdc01a852100c1026e2e68b20806b2a8c02580350f2e026c2b0806114f21f94504806d140e33246048485002a2dd445c804b0bfe443410292bf1985026e00a856514f200d431a848900c22a8c365804b0fca282462190ad0bb2283c4fa89c9090a2dd439485d711522e34452891712f6255c2988e0317f61eb40ce809a81c30384a6c405f980e1f9c5048c6700da017a013c0030096)))) (q (q (q (ReplayFast.packedGroup 6 0x2e3449d80fe812f04940028097155904961da8990812f077c5b28a091886176414f8a071812283c4ec89f518e61afc2eb832b0cd20f243b08279090a09b42f686051986025c0cb816b0b26148c32940978d7e28fc66181c904ea025c331859c82070a7c2f2956e820304bc49d89a9024e0eaa066c0cd14f103fe35f876104f20b4c30283ab032e071c0c1908f091e1a82066c0db154a03345b2404f863604f47d98373009d039e30483a90b3100a60148060812f22a445288f101fd00a65508a790792039c04b8dd501b62ab48468029154903fe0d19063110503d62e98afa805304a43b08e6b0252000c0f582990ec209e45048a0f140e0b4c62189f513b230242fd85f9053e178c13980291985039e0308aa10792039c0508dd5155a2a8453c858d01b62a943b08e6b0b1a000c0f582990ec209e45048a0f140e28441698c4313ea276460489b70bf617e42f1829f04e63f44014c029054a09d44b1818881cf018404bcaa11baa01845508aad0002077c1e4800301ce44b406d8aa50fce281c6048a0f13ea09e417f80971531039e000800526d241ea06dcaa700070004001404d82062b8a023cab51f62168455840398bc6420409a40278ba6011a001c049155a00e402680030d26009c3cb83c301571f9c07a806d81fe087a023c06d150100e6162800306ca0b14001807b0dc2184a011c75303f500561cd826a80070f0c013835d0c6a0b143348797002a01340018047015600e43dd85d30f1a008c58040ab95262a2c53f81011505011e0928228807319a43cb8047167a2b6c5888aef06be1b1423182fd052628245078a070bae17646218c7313b233245f08d1d0c0202ac4588b7100722e344f5867d01cd02ae13b867d1f99011e3cb8047033a2c22023c0470aca18d4334879700470d7c3f382931412283c5038a1301b6175c2ec8c7312d630244498c83063e05744a989791142008c29a8249243a2b7c17180ab041d036e5048a071426310c60488930bb20a1c31d831f02ba175c47080db1141011e5698acb02022b1a001c04d002a009c1ae82c50406011c1018003262a08a2001c1310476094c10f85ff25de0a0c00181d307460e9423286971162053415c413184061e3410187bb0ba6080c31a86690f2e0df2033c99500c10136013804500c1011e3438250807f499c00981c721561a8200acaad0262009c1ae82c5002a0944545803f1506040453f8147009900fe12893930d0d0056098802706ba011c01f8125002a1f9c5038cc900ce047e3c680ff23fa174c56e40ff8ba62bc2033c2c50dea1f9c5038c090042019c37a816310da06ec08f8d2480cf058c436821907020d5200ac027008e00fc092899502620d7416280ff058a1f9c5038c090e7a4c5c0dd80150e3a17b42668518807f04c41ae803f0c36019c16286f502c621b432b811f8766058c436854526620c9a033c61b02c621b405d403f808e0f24098802706ba18d41628669032608ec1119393048a31c45048a1118e623542ea803f0496019c66e8425026e078422a801320aa04cc08f815902d20534472403f81f600fc00a4193804e01169c98994802b4c5c4368041055e01143a98014808f0d7401382c50a8e1bdc10181930476011c10f85ff0e7a3c740f086c70fd2282450389831746115c25b842110d20b420e9c7e7181609b20c9c35d058a080c0988027009a1e340a3c35d028e0b1437a85d3040621b45788a650bfe1cf436381e50ebe0b4a0a3c16310da151c0a3416998e2284446a8a0918e6019c66e8d6905ba10b41238b8d1152238c478815908aa068a0a3c61b0b1e1962098c131078504de37c8366826301841ad8a78824b08ec10f822302031b1444891fc80bf2af455a8ab123fa357417e404d8dee0d9a023c58f0a8e21b48b9865102d23ed43a982af0df5009e1e182c5009a0d74013809100be0b14023868d0e7a0594021405f8dc21a3479b8d1500bd027e0e98db880bf002c7a440479e6e027c384886d0dc22f04023816900bd027e04886e102d621a402380f10c2a157429287bd1c31011e43686e11782011c02fc7530f9a1f3c2a28eae808f21b41b987030df9009e01381930451009e53c804d0d260d743cb809f0122017c129821f026e0b3401381011ff6367c18e8281008e4f9c14a82c880bf0d74026805f013f0b14370840f0e7a0fdc117404d8786049479b82c5009a2c041148a93047e2b6c1af85e50fce0a4c50985e711261c9c33487970262014ca958fcd09a2010411c91d500620e6c30e868c809b29e4120812501d2013411d8ad30fce319c10e404d86ba0b14092824101223cdc030873d026254ac02086150c6a19a43cb837f049a1f9c5048a0f140e284c62189d91126179c1c2804d08720ddc1a586c7013e0a1c2f28fcd266e051c19a409f958e2b2c521846305560c4c04f43858df2002a126c66906fe1e5c37b824d0fce01341a5437f8c6a1e5c564837d95e2008c3f343778fce282462185e7140e30246398a6714c228ec155831d06be0a1c18f88ad133d01363f380a11412281c5098c4318e6302444985e7152e0d7c143831f0316297454e84e91f9a1b1c155867d0099093637b873d026209343f3834b81d2282463389830696087692e839b04390d2e5218d1f1a5909362a383ec8047008c5044241824a0b1411fc73d01d204c4613821da672) (ReplayFast.packedGroup 6 0x164400180fd00da027400286d90dae2ab461090030076000c00080270ba629940e58adc800b000c05580fd00021644002803b0fca282462182870e4e029c80180270f0e038c8998064814f01b4556409d81ea0b3a036c0010b22308404e80fd00da00046218591053e1f9c5038c67014e2a6a04ec0fd01b6033404e80d30dae2bbc4618adc81a7033401d80fd015600042c880050fca282462182870e4e2ab480180270f0e44cc069409d819a00042c880050076027455640cd81b6040406680de8203036c01d80df0db220f452e40df81b6037c04840fd807600042c8800500f6040c0668101007615440008591000a01ec05587e51412310c07e8286820304045564103820215440008591000a00ec03d80ab06be000c5a180fd052504060008591000a00ec03d80db019a036c06f8f3681fb1c9c0eb40df81560d7c00085910fca28245038a130bb2310c6048893053e062c06ec319012d01b6055835f000216440018afb16161f9c2f285dd052628245038a1318ce179c6398c090556224c82c818b251e0e8c036406581fa48dc0c28bb680770f0c030803b00ca03064ca900280cb018455280db007629e4055835f00021644002866920061afc97e85d71412283c50985cd0bb2310c63989f513b2224c14f8287171a229403888e30aa2019418b82db02f20a8480883db0abe4bdc0ab40658fba0534a40869a80770f0c5568001152e036c0308a79007618d4552835f000216443b086bf25fa021413c806505a6282450783a30bca179c6218c7313ea27644528b8d11020a1c47787c70d36397c0f98d7080cb00042c886bf25fa02145048a0f140e284c62189d91812224c032872f050d02ae0008a9680e330642c28105171901b619a8249115a1adc8ee406586be062c18c87610d7e07f403289a305421402032c1fd134601943ee82c10b3a0cbc8d9403b8786018474f8003155a00042c88a790aa200ec3f38a07154230242fa82d6809f0c6454b403b80062c2c00085910fce2824621829f140e30245828acb0bc60c6419080d4806b0dc472d40298e8e0302005cddd068500061e1800100e21aec014400180c2000400540138fce284446a8a0f111e282462186d9024a004c08281090c8500662f38a9a8027281c60483470026040400c8b8d140e3024507888f02422dc474a82a501bd00663f38a1111aa182406e400b94f22ab401d800b005200d407f80710c6a036c00c80030c6e04a201dca79155a002c07f80db0076000c31b87e51412310c14f8a071992302450789f508b200a454e8a9514ba3cdc54d85e50646040c2f3812111423a54170839b0e4e038409c80f1005e24aa01dc0db00e2002c014803501fe18d400cc48900f61f9c5048c43053e2a7452e8a9b0db2179c089400b94f22ab401d8029006a03fc001800b003201ec0978aa6803300a4005869300da1f9c2ff8a09140e02ac54d8c43181233241558103061a0c8c5b8400b805200d437380191e6e002a00cc02900e200d406d81df0c6a0f24244807b0fce28245038a111886302446a829f1536040c2f285e711c600640a98db5147d00ee53c8aad005203fc01a80710076049c027812f819a04a63f285d71412281c54e8c431812332414f85d91cda0c8c5c68120809f00a401a80710b7a013c54a412780521a4c0018b0b0fce281c0f88003005200d42de8abf009e01c2092c731053a085c1238ece820314ac272863c81ff011404840dda0720d42038c07100c1027637293aa810f17347fb40719bfe000405a8003155a00a401a87e71412283c5038a11188627d460489b700e22a1c54687fd0bc60c342ee8a8100f629fc36b8cad054603543988217048634fa038c0b500520f240388aa10fce281c6048a09188600d4556907b00f6036c14f82bf010e28444db8a07181218ac54c830d1f8d021e5228a490bea0d4a038c029155a0f2405080711542000c3f38a09140e302450789f5188600d483d807b010d01c63f38aad014202740ef83c901b6281c6048a0f13ea2a6436b8070813b2a84014803500f641ea043c63701b62a8452e8a990a5e021c04e8895025e0a7c2f180d5857e2dc42f08b8c819b1b5c54c4097890a175c5c7407195422a64297808700e20272014c061000200a201bc7310f4e090c10b402994f22a9401b8029019a0f2431a80db000a19a4195809704122ab204bcb651412310c2ec86bf0bae0a7c5038c09141e276444789f518e61d8413c848504da04bc5c688a912762dc4478833b039209d407f859d03461f740e64037a0062ab401b80db16ca025c0668005005209e43b08a0f13b228246398c43065619a431a83c91e6e03545038c090ec209b40978a0f13b21afc08085e700ca2bc43ee82c3052e066406e4101940e30243b0826d025e2824621829f141e27644fa810102062e34578872f052e0cec66141018ec209b4097893b02020eac13a94f70305035614f86bf14ca299c2f385e50332035201bd00301b6033401480371559035645488a511e2053415c8665170a068c16f403796ca09e45038c090ec209b409781df1412310c14f8a0f13b227d435f832b0c6a0f2479b8a9b0206245449d89a902020aa41d58607006e179c06a4097954a00a4066812501220cac06d86350792025c5568b651412310c2ec829f0bae2d945038c09141e276444789f514ba)) (q (ReplayFast.packedGroup 6 0x196000877507ba061a025d2ed0001010e006804b0086000480186e50f0e036473192c30d563f3c23c84750519010e0218065180e024c3f38a131126041617d864a81270004032800d0096049c759404b820a400c03280430126012c3f3409380020414006878700860194049822515461f945048c431e8e568410b8349064a24d40d6871f0e4a13bc10d41058fce04140328128820b010c940813d020a28245038c43004504f60828043027a0242082c00100ca301c0218f370aa2053422d822515461f945048a07188630240828270829b019460380431e72281c604814d04e1052e0fa8b4280cb0034032900302731aec29040938de61e1c04940658086003409c806500f604f2032c1390086019409ec1030fcd0196000813900ca010c00683dd0279019609c806502961f9a0a6ca9512622ab20a5c04302074c540558102828f2ab42e68ab912622c92032c1390086003403d8065027b08943f2809b955a02360558a9480cb04e4006808d00021bcc31384450a823d1c03284f703a21c6c6d7408d801a01ec0218551011a2a9c365809a82733cdc02187e7140e28246218091026f2a54011c023155904ce1a38161153504c6000868d035245aa046c7e51412310c5568aa7143a085c0858a950fca281c6048a0918862a748578f6301ce0354550405780ae2d0a021c08d0086049e393812880e33e241494043801a049c046804300e104be4668000824f049c393808d02530bec14941138602174c90240c98002151c37585a9062a006c92693b30c1a11d408989370191049e0388547001a1bac63482b30eea1c7c7e7897c82272f049b2804081fb1bac3ba8daf1e8d0336a138ac4811b00340468070815321b40b186150acd02560cd8368811f0004918870d2a5d023604489950129022600081b507ba3c72038c04900e202243f38a071812301c2da8aa104fa2a72038c0711d3d02267ed800c80e30004006807b1fb602f43f38a11140e30246648a95153a28fc4db8a0f111e282462183c90f2e12243498aad15422a8c3158fa70d5217842f1830d0a662e3413d850711ea24542be82a7018a02a452e86d31ea5003600680608097282462185d306022acc57b858915f5003602580c10019012e025800d200603f4093912d0fca28245078a071426310c4ec8cc91126022455385d70aa22a9454a90af15322a5c8f2834f00e2023c51f8a9d197e364c0cc8be10cca0232044c0010096049c89687e5140e332408980cd05de109c0108a990aa22a745528d930112170450041278002044c06684490b3615c44c0807f1f65044e02580fd1c861f94504810998862a8c55381058e521a62068c0010b3e01f4188816b01a2116c01040fd801a0824066c0611bfe0032034c001089201f44a1404b8092003200cc46317c2006201fd3b1000100ce05e800080333c9401f400d80c22ab401980fd001a2af459b89310fcd0036000803301fa003400c8669009601a40668e9d010b174c21a4069957e1afc13c85d7010a0e8c0fe404b955e2b544988b6480672ab4552800d003201a40008a970f2e19a465e804b00662972034c105001a301c00c8109152a0004334873d197a368405d80688213003454b404b8742012a082c0fd0207174c55940fd955a2a9407e800d180e09e455340fd955a3cdc006801904de037e000873d0e3a1a340d891fb0d161bdca2f40db997a0002066c3a100d10036030800d155900ae000816b0622164c067400d952a003406d802a814f00042258747130100ae54a80ff001a3cdc3f38a09140e310c011cc09153a2a6c07382ab02c22a9a006c0ff001a14844ca800100321f9c5038c091cda1d7c011838300fe081a011c00110da00ac22580230d0a15bc5e7402b80021d4c4c0400d801a0334000400d8002006407f80df01fa3cdc006873d005a00ac05391fb0d19003600087530d1a00348fd945f089a13c438e836b0ab90406480800081fb037c1bd801881bf000407f87e5140e302400c8a950d521d7c06f873d0e3a1c7c268868d1e6e47ec11580a681bf000400c86f70e7a1a2c0d8868c81b702ac3f340d3900229c2066c0190cce29743638aa481770db457386dd14dd02ae4988aa6814f517c316844c80db0c0c00040378ec200da034c2790fca012e5048a130096310c44991e523aa42c2025c3a120a5006600c8060804f272413f8c0919920ccc35c865d13b23534163832324f21e8c03481c280332a8c5568aa50096009c32e86b90fca28245078a071392310c4ec8c0904220cbc54a8a9d01ce006462e404b954a3cdc1058a94804f2a8c5568aa500c2009c54a8c070aa21ae454d80a7152d009e5518aad154a009c2a8848b152a2a6c55386350d721f9450495690416012c3078a07141e25ac24581f70156007c51f80b30d72197454c843123b229740ca911300da43ca059c00110da0adc2ab8951013902ae307886d02d602ea013caa3155a2a943f38a071812283c4ec8a09188627242a8865d0d72084401382d4814f0d3c3f28a09140e284c82985e5188630244498fa71ff6367c0c580b307a5027639393170fa501b616c897880971ae43f28a09139219746218211140e085c9828359126610ac02588a080cb4c84000403b82962a8a01ccc431f4e009e01c8aa0800b0b2c000c0010785000e2f383190229000653c80610002) (ReplayFast.packedGroup 6 0x2f401080cb10da05ac2c9804c80e31dfc29c87d080ab009c00682f516d2011600081d11de900e601386930f2e04dc3f140278002003401c8b57155a011402a8cbd01462a545528a9d15462a6c5048a0f140e1974013405580aa0002031c001001a01561fd845b16ad011607f806080870c14532403980c200040068039008a010c02a8ed1155a02f40d380bb00bf1f8c5038cc9023d01560008043008a00e4436800d05ea3b4455680bd02d6008405d804b808e4ff42028bcd073615146928350808f00040d382af008e01541c6855c808f184413040438002011401c8667008e2ab45528aa30d72012c0b9804280971ae402f82050fc5011e0008667056e00e4436800d05ea018c55680710096151c3828047014502360008bcd2a9254bca35828f2545012e00080390cce018c038886d2386007c3f185571412310c10b8349009654ba038c001056e21b43938f1d003e155c05986150139018e0008045007221b400682f5017a069c629811d07062f342a2855d0c2a0fe41e340479412281c6218c09042e0d240234045800200e4436800d05ea011476880bd0b2605ac010804d819e026407d82af009a101a023c7d523ea0ffa022c045008d01364878bcc808f00e400682f50c1e011c1ba801f0166000401c801f0aae199c8e1886d0fc6282462182170692195c025c1c502c60f1c14781dc808f0004378811c80871f8c5048a0f140e276460485d30bb22acc57b81e315f100e6000800d016a010c7688aad017a012c00080b5008600e40068ed1017a02ec3f18aad152a281c60486a90ebe3cdc06f4039800200345568ed1017a02ec3f18a0718122a9450789d914122a5401c8aa28087000405a81df0cce010c5568001017a470c3f180471541010e0218a94808f00040028a0718122a9419683c9001a028405e80470f46420445689270615012e05d87e3140e33242e6804d1645010e00081bd155a28245078a0713b230245508c430bc642045528aa3065a096a011c6f71c45004e29e87790fa10036030802300960034009900300861f9c5048c4300c6044a021c88b0085016e08b80008087000402d8013001a012c021807101c63ecc03f809a80b7000400680130096010c3938eb301c5004e009808d0fce040c021804b002602343f38a0718122824621802304ca041402d8217019a0d240008091296a2e2c3af85ed02121c742928fb3021e47a4346410980021344286945f0cae1944405958308710416000804b001a1c9c759808d0fce284c44980230209016e011888b0c91004e000805b0096010c006810900e218dc3f28a091886085c1a48013022f01f410340138086008c084805b001a012c03886370fca282462195871e6e15440098931284d01c600086e7036e280403f80708213000402d80230096010c00687271d6618dc3f28a13112604166038104812f18ec04b405b8002012c00686e1025e2534018807f00b6222c04dc001042e0d24103405b800200340258f370f2e1c9c7c981b116d2045c3f340238136003435d808d00b61f9c0818022805705ac30785930056194c28685248047042402d808d009600343a4874701221f9c5048a071886048c0948023002504a69b0800082470004373818c8213000402d808d0096010c0068eb30c6e1f940818001011a010c025800d1d6618dc3f28a07154e2824621805b01222a545568c09153a039c09940af810e400a031c72700c6000204dc17b00b7016c00686bb0002012c0068043011a2fcc31b87e901363cda009c043158a2afc5588a5f1482004c55a405b8002010c046804b001a2fcc31b83c90fca28245088c4311aa3cdc08487270b9a085c2ec85d714d62ae4571834906ae221c47382070002016c03e8a4d015e190a084c0010212010c025800d17e6038e07187870e3e15440b890cf24c104260008f3700860234025800d17e618dc3f28147011b012c046800c818f2b7436e8a6481270004370818c811b1b84097840f1f9e048a02ac00110da0c4412c816b055e0ad43818401008204fc30a80c70aba01e4506404b8086012c2b087e514120234084404b811a012c02a80490b6a301c6168c0912e10236006804b0272024c0258aad0086158404687e4812700040258043001a1a4c3cb826700aa024c3a08e5d179a04a409e800123ae021a049c055001a099c3cb804b00861a4c0948093027b23743f48137940e174c56e8b01033e2bc2094c043001a019446e805504ce1e5c02587e5022f281c556800d0d26041e0f88a9c80b32c14571819f16550156022804b8122400c02580430ac21f945038a0918863cdc09b402b80020c442c9816b00aa00aa025c0012006010c00687970096045c46e87e51412310c79b80590122041c3938e5d042e0d2409e8aad065210e4094941d0bda4b2a09ec00102ce01e408c82f10b8a24d45df41078122003408b8043020d0166801825500b2192208bc00d00861bb40488116824f1bb408b404ba006024479b8127027a3974025804311ba2ab402184390f2e04a42f68e9f10da343a09ec0910086003409381078eea041a094c0430fd2281c54a8c09141e25ac006869304be0b4c1868a9914ba28fc1d482851a31049e0008043001a3cdc18786ed056e4c745e680930e86049c00f93b727663f3c5df84d70101049e00082b704b23a7a049c775030d))) (q (q (ReplayFast.packedGroup 6 0x2089c2ef0001042684c8000820b47a400041038dbe000207dc719000103a6484800081b3036400040e785ce0002071cc350001037e500800081af512400040d5926e0002037c00500dd03461ee8000819f3acc00040cd8c4e0002065c33d0001032600294e2818b3d5c00040bd919e000205ac00506d102ce96480008163490400040aba8ca0002054c3250001028e92b8000813f0de4000409da346000204dce210001026660a8000812b32cc000407f80fe000203ec07d000101e603c800081272dec000408f800a0692046c2f100010226176800080eb0dbc000407383720002036c1b70001019e0d4800080bf0c3c000403f862a0002016c061000e00b4010803f132a000403e894d06f2081a01fc021000e00b401f8995009b00040ec88cf1e8d00fe0008315007d012e000873d2a5603649ac4047801a2a5a016c061005a00ce4ca8020805b0004019802d000e01f42cf85711e8e426c20c9161234900ce010899500660034010804b008e2ab2025c033001a001c375800100fa095c1bc9465126a0a2a023cb572362281c604825d000d010e98985d30602175c5328af7006e2be45b782e503f900f653286d315ed00ce0308021082e0002016c52100410056346800101d20052010c001000e03a43468015846a4dfc1bc874103650036000800706de0c4400686df11f63c34176802d126e005480187e1186a0ed407b909902be093c1fe401580c20004188800706de00341768f0d0dbe23ec49b94fd0066008401e816b017a18dc3f18a071812174c5808001005a001c1b782eb1f66465c238936f0ebe00541fe403d8a420082019c001001a0c4400386df06de0bb447d893708823c34a7e87510066363c05d8021010e05ac436941f08020ecc07d805f15590086000800d000e23ec346400d80c22a8c000800d0042001c05e94fd15361fc45048a99044a179c00289c90bca10c41e4800706562a9c39480391f720254058402180c2000400394fd06de008480183b5010e21642b140218002001ca7e8a9b0ba60034003805d00020dbc039818e801b01840008007007a0c44a7e836f00660084006816b10da0964a0f840115360ecc07d85d3008d00f60308001000e0dbca7e8311023a00360438001000e0dbc074803c800f003402183fb008600345ab800100960bbc00380672005012e021800d16ae010c03080072006012c2db8aa715461ca40318d910225010e00680431da201840039003132a000405e80d10099010e03080430182001a021c06d000e010c35d80748087012c7218aa500c22a9c551865d0e52003403082f5008501d6030804d9bfe001a025c049000d010e0008039242a352a00bc3490071001e0068017000e2d5a01bc0431591006e56a830514e1001e00b800d07f6000400682f500364b9400b8061000e2a9c2db8aa30e520bec01c401b8002005c5568007154e017455292cd0ec22a6492994b4802f003400b801b1da100ae35f9378804f29941848a468037000400d8017000e2a545568061017a2a9c0bd8a9b1532079c5048a07006e310c604802b153a0aac013402b804200aa01bc0ab00c1009e07381608037005c0068ed1001a0bd400b80330042006c000816b2401006e0308007002e00cc31b87e3140e30245048c43155a2a5455085e321022a9c7b190af01a9005e1e4800703be01d431a801700362ab40308a9b152a2a9c0918aa3255a009c39486cb141e281c24480390bce17944fa8c0906ae3d8c71c8b8d0f4e10ec4bd87670a61009e0028aa7153601842b08aa3255a1ca450480390bce17944e48d0d0161006e0008017000e003417a80d700c22a8c55387290d9600e41a48076802f077c1e48007004e005c00d912d00c22ab45528a9b0fc628245078a07188627d460482d7152a179c3d18aa70ec200dc2f2826b171a38e43e387aa8037006c00040398fc6311410b4027800e01b402e401b8dfe063200bc05d000f000400682f5004e005c5ab92e5001a005c013801b00962d5c1fd806100c601340038039024d018e22d8000809b0004ac68e5d0191006e000800d002e01845568b57004e006c025862b00c608845c58eb314621c9c6218648809700340a28b56803700040068b570dda01841fd82f5107a116c00d862b013e4ecc83f8b8b046e28c462186490e4e1e4200bc001004e003417a804d002e3b4405e8075034e05ac02586e1025e1efc044877f178202342a287511b1e15742208141126e05fa046c00102d63b1c01883bb00f205fa044c6e110da02242a287510f99022600086e1025e4d82025c001009a003400b8ed1017a01d40d3816b10da0084556806105ea237401c804a80eb0184022ce0b1541005e000804d004e003417a86ed056e0114436801700c201d400f85570faa1f5c5e0808d07ba058c21c890e80eb07b4047923101120d243af8bc1042e01d40544017800221b415b86ed002e069c629811d179a15147228bc102861572022c027008a0184550806520f501d666b8e6c808b0004013804d001a0bd405e805509f61dd43768093008a11d47c2404580020adc376931d179a011475f897d094e07fc3e882f300ea3972049c001056e1bb498e8bcd01264edc04f907f0c1a3f3c020803102b630c404c84750e3e114c3e184c0813312fc3e1879080ab0314000404d8002003417a80551da2) (ReplayFast.packedGroup 6 0x3cdc01b803f00d218d419485d7003201ac3a080ca8033006418f81fd1f462c1c8fe8ae48033000c53b8a5916220064577406b8b36151c7a39237262e1ed428e4069806e003400185ab236228245038c09141e27644e485cd0bb22c145908a6b16560c74822813480c700342a88007002e155402f8041262e3cdc2e68aa110da02941e88201021a4c1c3a1808080bf01d407483b3044d01168228076801b011480185d3001a2a6a022c05d00be00340ef87970042174c0018a4715922c0457b804515f1017e001800d00b72a6c02f85d30261013e001805f0261005e1d88233021100360069003009e154400b81df0006012479c83fb141e281c4fa8cc90bae176402d8a4f165e2cb45688b071e4a0ab44908be1171d016e0018f39141227246219597200617642eb867b042203240bb8f46801b0174027855103be000c3cb8f37006e0feca108a07001a00fa027c007000301d402f8000808f1f8c50489c90b9a04ac5ea8b22802f28740728017154d011618380b8802f000c022801707f500de3f18a0f140e27646048cc9006d011679b81df0fca283c50389d9181233242a88017007e00dc006c00d155900fe58481f1167900de001800706562b6c5218ad115962b4c641802d82ea04b200bc0070166045c09c8126802305bc04a400d81722a8a001c061005a000c00686b50022005c06280f50db212ca00bc00d005a16da008c00d005a018c11280690c6d00360018995002e000c07f8045001a00b4003807d00c6167c5ab87e51412283c621888f0ae2085c7a38421069204f402d8191126a0a241a2833f165e4fc453693c9027607e400480110b8100a60028a64802f001c393801700522654001402980fa0096099811e802f000c003802d002e00943938f2700360562012c1290e621c9c0018017001a00a401280b70bfe040c0678b5705a62a6c3b485e7012d00a600180ff001a001c0318b570fca281c6048a9d0bfe0ba47a3402580060034180401b8f0e0542001c045001a00b4003803f00061ad4112863724322824621801b0e4e085c1a480371f65006e344868b088e01cc04f80370061000e8018aad000e0114006803f16ae006c79b92191412310c10b8349006e04a431a8a0f13ea00942f2810b0006284c4498a07181200a41b08b8d14ba476c1508767008e0482014c32b016a08e40148030806f03b403c8167023100960858ac914ca13141b089a2803704a400180451e6e003401f92191426224c5ab80072006005c31a80a10e4e1cbc3988a9b00362b6c2d385e7054200a40708887013e046c07888e70682055c6de401b801a3cdc01f8b57243204a454d8731140e302405b85e7009e0452001d0030252000c00d8aac800703fc79b802d001a00fc90c8a0718122d5c80186a71e4e1ca43988ad100062c1a00dc037003600fc01287e30072281c6048cc90556042c2f283230106009400687e3140e332460483231412179401c810b0556283c4fa89c9008a18d4003832b15a2298405a8c93053a41dc21d876912ed009607f800d160e2b2c012931f14ce0a845048a0f140e284c2f285e7188627d460488931f46476c6e983190ece0d34023d21105460f6201bc01b007e011479b90030c6a0034564803714ca2bdc58087e71412283c62189f5042e3e8c2628932803700fc0228f37200603fc31a800d005a02845a18ad515f629c400d8b0b0fc6179401c8a071426179c1b08c090556224c08a888724220c7414a80dc807f00b400b803f023a16dc80180b1025201ac55680b70fc600e45038c0919920aac08585e50646020c02340b781fe2a72035cf371535005e0358a9b0ba6400c556802d00d6003400b9219025229745ab8a0f13ea034c0ad82ad18a241da035c045000e01f42cf806b00b615c4225809e80d701142cf807d002e034c089800d16ae46c42b88a090842310c10b8349027a0644148401780c6265403580d30226005a035d003026e011403181df01a6044c07f8635001a00b417c82f70fc600e45048a0f139227d44b589d9021601ac06180b715b6083407587f306c20f3c6cc87ac8187003401680d30fc6179408980390216281c6648c0913e20aac19180838632472a035c00d005a034c80180ff05f21f8c50485e5022600e40858a131126281c66489c9000e0cac0618083016e2b6c106806b0cba316c0ed82b902fa0322041c0d30226003401680390fc6042c5038cc9181227c4191831906c2020a09bc0d3022603fc006802d16862b5459b8b0b0fc600e45048a0f140e0d241b0836313b2302409b831d026a2cba069c02d01a6390a089c113132a044c00680b124322d5c80181290e622ab40adc0ff140e3024006802d05ae2a6c54e85e70c12013c0414129805a2a9a089c0b10206013400340b182061c9c003803f022602c2081c02d13b503764738cda81a744b4094802a802f005c09b402b8056034a04bc7e5140e302404b40d58c760372058c06d0252040c06a80b082b300b40a9ca1d01e9053639380e081ab1a3ca2f8441234a0352016c0490059001600281be80ef00140d0400180ee00020a3ccc1000105160c78000828706ac000414182da000209fc6ef000102060408000827b48d400041399c7e000209bcf0d000104ce109800082534b34000412784d20002056c0ad0001047e1038000823b4b9400041178302)) (q (ReplayFast.packedGroup 6 0x1e0068009000a001c014801680070034004800500021ad4001800700f618dc4a68027013e02240128328801b00240008225001a002c01e400d8012000411288dd000a000c00e80071e6e00642904009800a000435a800900da0264006800f08322f22007c009000a026421f800700da0014067809909ea02ac08e80010d6a0594073400d800e01b400280cf013213d4055800300f6007c0a04009801216dc000400981b600cc79b800d0aa2000c0048797000a1a4c00085b51e72281c0f88aa30da22b7a006c0fd0009002600880058002001c00480052006003c11d86bf0d8e08f40f0800d048a17240e08230801f0014000800f009200aa007c0052006000400780850012001c04d8014800b0024000800504761afc363823d01b60782002c001000a003c21a85d30012006c003400f801e002400080130176005e00086b50006001c06c873d11a2008c04f8031065203ea009c0db0011003e0008009000e026c05d802b00ea1ad400b80d903b21cf446880bd004600c407d805f001e010404983e3002500160028014804f01fc0804015802a0022002c005001300ec000c061001203040138001002b000c003802d027e01fc05380df1f6600c4039822d002a098c10a80a8805b029c04f4027800200b4003809b00120ed40848027049e01d400b802f10b202fa017c0af001100b60038009076a00b2013c0490011009600380750dc22534097803100fe047a004c06100120004012800307f50096003800301363b42004caad000200240138693000e00bc01a8025006e015c20786e101b61dd40b88a0b009616bc35740378f761f945038c090bb200da012c0010fca00240178035140e302454b85d9004a2a9c01bc2ad01a9009600386e10e7a037c03f8024806b000c0038f37006a0ca4051868c806b0594346402f801200844ca80090042000401387e5140e001c1e480030b9a00a455385d702463024507888f1412310c2b2807b005a0e6c14d910d14ce2b7c09285d900ed00b603a8a288043008400340298246103c370873d0eea05c450581450e3a1abc7318b6b01e5009e003800316d215440b280a3017a08d40ea832901d2010403a82bd26fe043c0824009955a00243f28a071812000400380ff0036360c16b401b8d1a02f411a81d9039e006c04d809f0789006e3a381b28013002c0044015805e01cc04e400d80da1be40a386910ea601fc055400980121f945038cc9181228244cc8001000e036c0f7804d0e7a000c0038af91602291c5648af1063e0a5c00a800706563bdc97791170bfe1d7c045905d05610026004800b800e174c00a400995360004002c00701360132000c061000a03040004005800e000400680052006006c3c38f4706723b5c57983bd001100160248001800a002c0018001005a174c0138b0115ee00a457d402d800a000c0008007005a0ca401a803906921a3439d8088806b0034003814d01e21c9c029868d09a2027c9bf402d800e0034010c0750d1a08d49bf8e250b8a2b346134005800a000c00580010fc60fec5038c090042054c5538a970ba600e42ec836101aa2c02010c007001a1a340338154800b000c02d80018aca3cdc0008aad00162a9c55180031da2001452e40019e6e001c2a8800b000600840008f3907f628245038c431812176410b8aa7152e0d8406a8aac8043002c00686930fc6281c50e814a8017002c01940198eea166c7a3860d03d1002e0058f37001a15443cb8693000616d4a108107140d002e00680190fc6281c3cb8693000e002c00a85d3160207c4578400b804200343ba800300321f8c507888f0792001c0488fdb010e174c56e8635004e2c045238a6500161c9c72e803901f2175c0d78076801701d407792370015008600c8a9b0ba6013a008c00700ea000c37680cd056e034403880ad184e21b400883408033001c03a8797001a1a4c0018775002e1a8c00c8ed10fca281c2a880210e823974065807f011a049c79b923b1c4a07a42e6930907ce043402c40218d46050c91b8c27024e01fc19b401980aa0192006c0210032400c0068003005a00d42d591b11412283c50889c9188627d44ec88d502a6085c2e685d70bb2174c1808afb148e2bdc57c8a6506c21fcc6e88dd30c8a2e34452833109222dc4460814900dd00d6003800300ea038c1da8051006a3894093402d80420064801800d0aca1f8c5048a0f1392310c447802d006e085c2eb85d9069202a40c88aa30006001c195803f06c222944ab8bd51c0612243c7403f94c22b4c82280b4806f0034001802d0b561f8c5098893140e332450789d9111e008400c90030aa200dc5278a6d165a2b445978b0727e20ab42eb8f2517c2053c5c788a50392071c477808f0c4500de01095a0805b00343f18a0918860084003801920060cac1e4807501c60ed400b8e25006a049c15d8b4b00fe035c26d80f70be62a9c50e8217008e176412380b48043012400cc05d001a006401b8021005a0f2401f402d8006001c19587e30ba6283c5038a4716022bdc3648af915e227646048cc91a9a00b201bc019001a00dc010803f80864c5201bc00d003202441e480030ba6021c2e685d70bb2291c0138b0115ee2be4532886d236204445048add1392011200cc797000e000c006801d00c616ac8d88a09141e281c621888f12d627646048cc90aa2) (ReplayFast.packedGroup 1 0x3c300c200042e98003000a00d400640038002174c01080048003001c0018009091a0002003c0070016000c00480c70001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h46 h53 h58 h59 h64 h91 h105 h113 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u117 := (R (R (R Z4072 u27 27) u53 53) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3111 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z3840,Z981,Z981⟩,Z1636,Z2395⟩,⟨⟨(R Z468 u66 66),Z3320,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1144 71),Z4052,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1794 u67 67),Z2579⟩,⟨⟨(R u6 Z644 6),Z3512,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,Z4122,Z1391,Z1391⟩,(R u7 Z1968 7),Z2690⟩,⟨⟨(R u1 Z804 1),Z3707,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,(R u105 Z2197 105),Z2839⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3211,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z3874,Z1003,Z1003⟩,Z1693,Z2419⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,⟨Z1181,(R (R Z4069 u27 27) u91 91),Z1181,Z1181⟩,Z1829,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3568,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1421,Z4140,Z1421,Z1421⟩,Z2005,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z866 u2 2),Z3743,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1538,Z2263,Z2871⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3260 u123 123) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2466⟩,⟨⟨Z566,Z3415,Z566,Z566⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1851,Z2653⟩,⟨⟨(R u71 Z730 71),Z3613,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4163,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2048,(R u117 Z2782 117)⟩,⟨⟨(R Z897 u66 66),Z3769,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1582 u91 91),(R u105 Z2313 105),Z2897⟩⟩,⟨⟨⟨Z427,Z3304,Z427,Z427⟩,⟨(R u70 Z1103 70),Z4035,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3469,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4104,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u46 (R u6 Z1920 6) 46),Z2674⟩,⟨⟨Z772,Z3645,Z772,Z772⟩,Z1496,(R u121 (R u105 Z2109 105) 121),Z2811⟩,⟨⟨Z952,Z3811,Z952,Z952⟩,Z1617,(R u46 Z2343 46),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3124 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z3859,Z986,Z986⟩,(R u1 Z1644 1),Z2401⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3521,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨Z1395,Z4126,Z1395,Z1395⟩,(R u7 Z1978 7),Z2694⟩,⟨⟨(R u65 Z821 65),Z3713,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,(R Z2221 u123 123),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3231,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u117 Z1034 117),Z3878,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1699,Z2424⟩,⟨⟨Z532,Z3378,Z532,Z532⟩,⟨(R Z1189 u8 8),(R (R Z4074 u27 27) u91 91),(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1833,Z2639⟩,⟨⟨(R u7 Z701 7),Z3583,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1426 u91 91),Z4145,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2019,Z2764⟩,⟨⟨Z873,Z3752,Z873,Z873⟩,Z1550,Z2267,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3292,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4022,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2471⟩,⟨⟨Z575,Z3425,Z575,Z575⟩,⟨(R Z1237 u27 27),Z4091,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R (R Z1876 u5 5) u53 53),Z2657⟩,⟨⟨Z745,Z3617,Z745,Z745⟩,⟨Z1481,Z4167,Z1481,Z1481⟩,(R Z2059 u72 72),(R u117 Z2786 117)⟩,⟨⟨Z911,Z3776,Z911,Z911⟩,Z1587,(R u46 Z2330 46),Z2902⟩⟩,⟨⟨⟨Z440,Z3308,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4039,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1768 u3 3),Z2541⟩,⟨⟨Z612,Z3473,Z612,Z612⟩,⟨Z1312,Z4109,Z1312,Z1312⟩,(R u46 (R u6 Z1925 6) 46),Z2678⟩,⟨⟨Z781,Z3654,Z781,Z781⟩,Z1502,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2815⟩,⟨⟨Z964,Z3823,Z964,Z964⟩,Z1621,(R u46 Z2351 46),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u46 Z3178 46),Z141,Z141⟩,⟨Z993,Z3863,Z993,Z993⟩,(R u1 Z1659 1),Z2410⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3337,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1158,Z4061,Z1158,Z1158⟩,Z1812,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3540,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1413,Z4131,Z1413,Z1413⟩,(R u71 Z1993 71),Z2698⟩,⟨⟨Z845,Z3719,Z845,Z845⟩,Z1529,Z2255,Z2849⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3235 u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u117 Z1043 117),Z3882,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1707,Z2433⟩,⟨⟨(R Z552 u44 44),Z3385,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1200,Z4078,Z1200,Z1200⟩,Z1840,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3595,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1449,Z4150,Z1449,Z1449⟩,(R Z2033 u8 8),Z2768⟩,⟨⟨Z880,Z3759,Z880,Z880⟩,Z1562,Z2271,Z2887⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3296,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u66 66),(R Z2482 u110 110)⟩,⟨⟨Z579,Z3434,Z579,Z579⟩,⟨Z1274,Z4095,Z1274,Z1274⟩,(R u117 Z1886 117),Z2661⟩,⟨⟨Z755,Z3627,Z755,Z755⟩,Z1486,(R u121 (R u105 Z2093 105) 121),Z2791⟩,⟨⟨Z928,Z3783,Z928,Z928⟩,Z1601,(R u46 Z2334 46),Z2908⟩⟩,⟨⟨⟨Z448,Z3312,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4044,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2548⟩,⟨⟨Z622,Z3495,Z622,Z622⟩,⟨(R (R Z1320 u89 89) u122 122),Z4113,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R Z789 u72 72),Z3661,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1509,(R (R Z2169 u110 110) u122 122),(R Z2830 u53 53)⟩,⟨⟨Z973,Z3827,Z973,Z973⟩,Z1627,Z2385,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z3206 u122 122) u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z999,Z3868,Z999,Z999⟩,(R u105 (R u65 Z1675 65) 105),Z2414⟩,⟨⟨Z507,Z3352,Z507,Z507⟩,⟨Z1172,(R (R Z4065 u27 27) u91 91),Z1172,Z1172⟩,(R Z1825 u44 44),Z2613⟩,⟨⟨(R Z682 u110 110),Z3553,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1417,Z4136,Z1417,Z1417⟩,(R u71 Z2000 71),(R u117 Z2736 117)⟩,⟨⟨Z856,Z3733,Z856,Z856⟩,Z1533,Z2259,Z2860⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3246,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1057,Z3886,Z1057,Z1057⟩,(R Z1718 u2 2),(R u46 Z2439 46)⟩,⟨⟨Z557,Z3408,Z557,Z557⟩,⟨(R Z1210 u72 72),Z4082,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1847,Z2649⟩,⟨⟨(R u71 Z723 71),Z3606,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1453,Z4155,Z1453,Z1453⟩,Z2040,(R Z2777 u53 53)⟩,⟨⟨Z889,Z3763,Z889,Z889⟩,Z1570,Z2276,Z2892⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3300,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1097 70),Z4031,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1747,Z2486⟩,⟨⟨Z592,Z3441,Z592,Z592⟩,⟨Z1286,Z4100,Z1286,Z1286⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨(R Z763 u8 8),Z3639,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1491,(R u121 (R u105 Z2102 105) 121),Z2796⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3789,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1612 u64 64),(R u46 Z2339 46),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z459,Z3316,Z459,Z459⟩,⟨(R u7 Z1130 7),(R (R Z4048 u27 27) u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,(R Z2562 u58 58)⟩,⟨⟨Z633,Z3505,Z633,Z633⟩,⟨Z1387,Z4117,Z1387,Z1387⟩,Z1958,Z2686⟩,⟨⟨(R u1 Z795 1),Z3689,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u117 Z2835 117)⟩,⟨⟨Z977,Z3833,Z977,Z977⟩,Z1632,Z2390,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3112 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z3841,Z982,Z982⟩,Z1637,Z2396⟩,⟨⟨(R Z469 u66 66),Z3321,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1146 71),Z4053,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u67 67),Z2580⟩,⟨⟨(R u6 Z647 6),Z3515,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1392,Z4123,Z1392,Z1392⟩,(R u7 Z1974 7),Z2691⟩,⟨⟨(R u1 Z806 1),Z3708,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,(R u105 Z2198 105),Z2840⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3225,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3875,Z1004,Z1004⟩,Z1694,Z2420⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,⟨(R Z1184 u8 8),(R (R Z4070 u27 27) u91 91),(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1830,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3569,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1422 u91 91),Z4141,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2011,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z868 u2 2),Z3746,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1543,Z2264,Z2875⟩⟩,⟨⟨⟨Z368,(R Z3261 u125 125),Z368,Z368⟩,⟨(R u6 Z1071 6),Z4019,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2468⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,⟨(R u57 Z1226 57),Z4088,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2654⟩,⟨⟨(R u71 Z732 71),Z3614,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1478 u125 125),Z4164,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2049,(R u117 Z2783 117)⟩,⟨⟨Z898,Z3771,Z898,Z898⟩,(R Z1583 u91 91),(R u105 Z2315 105),Z2899⟩⟩,⟨⟨⟨Z431,Z3305,Z431,Z431⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,Z1754,(R u57 Z2502 57)⟩,⟨⟨Z607,Z3470,Z607,Z607⟩,⟨(R Z1295 u58 58),Z4105,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),Z2675⟩,⟨⟨Z775,Z3651,Z775,Z775⟩,Z1497,(R u105 Z2112 105),Z2812⟩,⟨⟨Z953,Z3816,Z953,Z953⟩,Z1618,(R u46 Z2345 46),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3129 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z3860,Z988,Z988⟩,(R u1 Z1650 1),Z2404⟩,⟨⟨Z478,Z3331,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3522,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨(R Z1396 u27 27),Z4128,(R Z1396 u27 27),(R Z1396 u27 27)⟩,Z1979,Z2695⟩,⟨⟨(R u65 Z824 65),Z3715,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2250,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3232 u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1037 117),Z3879,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1701,Z2425⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,⟨Z1194,(R (R Z4075 u27 27) u91 91),Z1194,Z1194⟩,Z1836,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3589,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1428,Z4146,Z1428,Z1428⟩,Z2023,Z2765⟩,⟨⟨Z875,Z3756,Z875,Z875⟩,(R Z1555 u27 27),Z2268,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3293,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4023,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2479⟩,⟨⟨Z576,Z3427,Z576,Z576⟩,⟨Z1269,Z4092,Z1269,Z1269⟩,Z1880,Z2658⟩,⟨⟨Z746,Z3619,Z746,Z746⟩,Z1482,(R Z2060 u72 72),(R u117 Z2787 117)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3778,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1589,(R u46 Z2331 46),Z2904⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3309,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1118 7),Z4040,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1769 u3 3),Z2544⟩,⟨⟨Z613,Z3488,Z613,Z613⟩,⟨(R (R Z1317 u89 89) u122 122),Z4110,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2679⟩,⟨⟨Z784,Z3656,Z784,Z784⟩,Z1505,(R u105 Z2145 105),Z2823⟩,⟨⟨Z966,Z3824,Z966,Z966⟩,Z1622,(R u46 Z2353 46),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z3180 u58 58) u64 64),Z161,Z161⟩,⟨Z994,Z3864,Z994,Z994⟩,(R Z1661 u41 41),Z2411⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3339,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1163,Z4062,Z1163,Z1163⟩,(R Z1820 u44 44),Z2594⟩,⟨⟨(R u70 Z670 70),Z3545,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1414,Z4132,Z1414,Z1414⟩,(R u71 Z1994 71),Z2699⟩,⟨⟨Z847,Z3721,Z847,Z847⟩,Z1530,Z2256,Z2850⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3236 u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u117 Z1045 117),Z3883,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1710,Z2434⟩,⟨⟨(R Z553 u44 44),Z3386,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1202,Z4079,Z1202,Z1202⟩,Z1841,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3596,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1450,Z4151,Z1450,Z1450⟩,(R Z2034 u8 8),Z2770⟩,⟨⟨Z882,Z3760,Z882,Z882⟩,Z1563,Z2272,Z2888⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3297,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1091 70),Z4028,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u66 66),(R Z2483 u110 110)⟩,⟨⟨Z580,Z3436,Z580,Z580⟩,⟨Z1277,Z4096,Z1277,Z1277⟩,(R u117 Z1890 117),Z2662⟩,⟨⟨Z758,Z3632,Z758,Z758⟩,Z1487,(R u121 (R u105 Z2096 105) 121),Z2792⟩,⟨⟨Z931,Z3784,Z931,Z931⟩,(R Z1609 u64 64),(R u46 Z2335 46),Z2909⟩⟩,⟨⟨⟨Z450,Z3313,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4045,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,Z2551⟩,⟨⟨Z625,Z3498,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4114,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),Z2683⟩,⟨⟨(R Z790 u72 72),Z3663,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1510,Z2170,(R Z2832 u53 53)⟩,⟨⟨Z974,Z3828,Z974,Z974⟩,Z1628,Z2387,Z3098⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z3207 u110 110) u122 122) u125 125),Z187,Z187⟩,⟨Z1000,Z3870,Z1000,Z1000⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3353,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1174,(R (R Z4066 u27 27) u91 91),Z1174,Z1174⟩,Z1826,(R Z2615 u59 59)⟩,⟨⟨Z686,Z3563,Z686,Z686⟩,⟨Z1418,Z4137,Z1418,Z1418⟩,(R u71 Z2002 71),(R u117 Z2742 117)⟩,⟨⟨Z858,Z3735,Z858,Z858⟩,Z1534,Z2260,Z2862⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3257,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4015,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2444⟩,⟨⟨Z560,Z3410,Z560,Z560⟩,⟨(R Z1212 u72 72),Z4083,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1848,Z2650⟩,⟨⟨(R u71 Z726 71),Z3608,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1454,Z4156,Z1454,Z1454⟩,Z2042,(R Z2778 u53 53)⟩,⟨⟨(R Z892 u66 66),Z3764,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1575,(R u46 Z2278 46),Z2893⟩⟩,⟨⟨⟨Z421,Z3301,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4032,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,(R Z2487 u110 110)⟩,⟨⟨Z596,Z3443,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4101,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2666⟩,⟨⟨Z768,Z3641,Z768,Z768⟩,Z1492,(R u121 (R u105 Z2104 105) 121),Z2797⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3791,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1613 u64 64),(R u46 Z2340 46),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z460,Z3317,Z460,Z460⟩,⟨Z1132,Z4049,Z1132,Z1132⟩,Z1780,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3508,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1388,Z4119,Z1388,Z1388⟩,(R u7 Z1962 7),Z2687⟩,⟨⟨(R u1 Z798 1),Z3690,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u117 Z2836 117)⟩,⟨⟨Z978,Z3835,Z978,Z978⟩,Z1633,Z2392,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3117 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z984,Z3854,Z984,Z984⟩,Z1638,Z2398⟩,⟨⟨(R Z471 u66 66),Z3324,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1796 u67 67),Z2583⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3517,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨Z1393,Z4124,Z1393,Z1393⟩,(R u7 Z1976 7),Z2692⟩,⟨⟨(R u1 Z809 1),Z3710,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1520,(R u105 Z2207 105),Z2841⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3226,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1015,Z3876,Z1015,Z1015⟩,Z1695,Z2421⟩,⟨⟨Z529,Z3375,Z529,Z529⟩,⟨(R Z1186 u8 8),(R (R Z4071 u27 27) u91 91),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1831,Z2626⟩,⟨⟨(R u7 Z697 7),Z3570,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1423 u91 91),Z4143,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2016,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z870 u2 2),Z3749,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1544,Z2265,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3263 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4020,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2469⟩,⟨⟨Z570,Z3422,Z570,Z570⟩,⟨(R u57 Z1234 57),Z4089,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1863,Z2655⟩,⟨⟨Z735,Z3615,Z735,Z735⟩,⟨(R (R Z1479 u89 89) u125 125),Z4165,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2051,(R u117 Z2784 117)⟩,⟨⟨Z902,Z3773,Z902,Z902⟩,(R Z1585 u91 91),(R u105 Z2320 105),Z2900⟩⟩,⟨⟨⟨Z433,Z3306,Z433,Z433⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1760,(R u57 Z2503 57)⟩,⟨⟨Z609,Z3471,Z609,Z609⟩,⟨Z1306,Z4106,Z1306,Z1306⟩,(R u46 (R u6 Z1923 6) 46),Z2676⟩,⟨⟨Z777,Z3652,Z777,Z777⟩,Z1499,Z2117,Z2813⟩,⟨⟨Z962,Z3817,Z962,Z962⟩,Z1619,(R u46 Z2346 46),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z3861,Z990,Z990⟩,(R u1 Z1653 1),Z2406⟩,⟨⟨Z481,Z3333,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4059,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1802,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3524,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1400 u27 27),Z4129,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z1988 71),Z2696⟩,⟨⟨(R u65 Z830 65),Z3716,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2252,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3233 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1039 117),Z3880,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1704,Z2427⟩,⟨⟨(R Z550 u44 44),Z3382,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1196,(R (R Z4076 u27 27) u91 91),Z1196,Z1196⟩,Z1837,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3591,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1440,Z4147,Z1440,Z1440⟩,Z2025,Z2766⟩,⟨⟨Z876,Z3757,Z876,Z876⟩,(R Z1557 u27 27),Z2269,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3294,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1079,Z4024,Z1079,Z1079⟩,(R Z1741 u66 66),Z2480⟩,⟨⟨Z577,Z3432,Z577,Z577⟩,⟨Z1270,Z4093,Z1270,Z1270⟩,(R u117 Z1881 117),Z2659⟩,⟨⟨Z749,Z3620,Z749,Z749⟩,Z1483,(R Z2061 u72 72),(R u117 Z2788 117)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3780,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1595,(R u46 Z2332 46),Z2906⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3310,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1120 7),Z4041,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1771 u3 3),Z2545⟩,⟨⟨Z616,Z3489,Z616,Z616⟩,⟨(R (R Z1318 u89 89) u122 122),Z4111,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R Z786 u72 72),Z3658,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1506,(R u105 Z2147 105),Z2824⟩,⟨⟨Z967,Z3825,Z967,Z967⟩,Z1625,Z2382,Z3095⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3199,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z995,Z3865,Z995,Z995⟩,(R u65 Z1670 65),Z2412⟩,⟨⟨Z501,Z3341,Z501,Z501⟩,⟨Z1168,(R (R Z4063 u27 27) u91 91),Z1168,Z1168⟩,(R Z1823 u44 44),Z2597⟩,⟨⟨(R u70 Z673 70),Z3546,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1415,Z4133,Z1415,Z1415⟩,(R u71 Z1997 71),(R u117 Z2729 117)⟩,⟨⟨Z849,Z3722,Z849,Z849⟩,Z1531,Z2257,Z2857⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3237 u59 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u117 Z1048 117),Z3884,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R Z1715 u2 2),Z2435⟩,⟨⟨Z554,Z3388,Z554,Z554⟩,⟨Z1204,Z4080,Z1204,Z1204⟩,Z1842,Z2647⟩,⟨⟨(R u71 Z720 71),Z3602,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1451,Z4152,Z1451,Z1451⟩,(R Z2035 u8 8),Z2771⟩,⟨⟨Z884,Z3761,Z884,Z884⟩,Z1564,Z2273,Z2890⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3298,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4029,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u66 66),(R Z2484 u110 110)⟩,⟨⟨Z583,Z3437,Z583,Z583⟩,⟨Z1280,Z4098,Z1280,Z1280⟩,(R u117 Z1892 117),Z2663⟩,⟨⟨(R Z760 u8 8),Z3633,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1488,(R u121 (R u105 Z2098 105) 121),Z2793⟩,⟨⟨Z937,Z3786,Z937,Z937⟩,(R Z1610 u64 64),(R u46 Z2336 46),Z2910⟩⟩,⟨⟨⟨Z453,Z3314,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4046,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2557⟩,⟨⟨(R Z627 u69 69),Z3500,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4115,Z1375,Z1375⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨(R Z791 u72 72),Z3670,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1511,Z2188,(R u117 Z2833 117)⟩,⟨⟨Z975,Z3829,Z975,Z975⟩,Z1629,Z2388,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z3872,Z1001,Z1001⟩,(R u105 (R u65 Z1681 65) 105),Z2416⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3357,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1176,(R (R Z4067 u27 27) u91 91),Z1176,Z1176⟩,Z1827,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3564,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1419,Z4138,Z1419,Z1419⟩,(R u71 Z2003 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z860,Z3739,Z860,Z860⟩,Z1536,Z2261,Z2863⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3258 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4016,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,(R u46 Z2450 46)⟩,⟨⟨Z564,Z3412,Z564,Z564⟩,⟨(R Z1213 u72 72),Z4084,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1849,Z2651⟩,⟨⟨(R u71 Z727 71),Z3610,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1457,Z4157,Z1457,Z1457⟩,Z2043,(R u117 Z2780 117)⟩,⟨⟨(R Z894 u66 66),Z3765,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,(R u46 Z2280 46),Z2895⟩⟩,⟨⟨⟨Z424,Z3302,Z424,Z424⟩,⟨(R u70 Z1100 70),(R (R Z4033 u27 27) u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R u57 Z2490 57)⟩,⟨⟨Z599,Z3445,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4102,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),Z2667⟩,⟨⟨Z769,Z3642,Z769,Z769⟩,Z1493,(R u121 (R u105 Z2106 105) 121),Z2805⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3799,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1615,(R u46 Z2341 46),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z463,Z3318,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4050,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3509,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,Z4120,Z1389,Z1389⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R u1 Z800 1),Z3694,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R (R Z2195 u44 44) u59 59),Z2837⟩,⟨⟨Z979,Z3837,Z979,Z979⟩,Z1634,Z2393,(R Z3104 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3118 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z985,Z3858,Z985,Z985⟩,Z1639,Z2399⟩,⟨⟨(R Z472 u66 66),Z3327,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1150 71),Z4055,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u67 67),Z2586⟩,⟨⟨(R u6 Z650 6),Z3519,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4125,Z1394,Z1394⟩,(R u7 Z1977 7),Z2693⟩,⟨⟨(R u1 Z811 1),Z3712,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1522,Z2214,(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3227,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3877,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1696,Z2422⟩,⟨⟨Z530,Z3376,Z530,Z530⟩,⟨(R Z1187 u8 8),(R (R Z4073 u27 27) u91 91),(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1832,Z2627⟩,⟨⟨(R u7 Z700 7),Z3581,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1425 u91 91),Z4144,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2017,Z2753⟩,⟨⟨Z872,Z3750,Z872,Z872⟩,Z1549,Z2266,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3291,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2470⟩,⟨⟨Z574,Z3424,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4090,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1875 u5 5) u53 53),Z2656⟩,⟨⟨Z739,Z3616,Z739,Z739⟩,⟨(R (R Z1480 u89 89) u125 125),Z4166,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2054,(R u117 Z2785 117)⟩,⟨⟨Z905,Z3775,Z905,Z905⟩,(R Z1586 u91 91),(R (R Z2326 u110 110) u125 125),Z2901⟩⟩,⟨⟨⟨Z437,Z3307,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4038,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,(R Z2511 u53 53)⟩,⟨⟨Z610,Z3472,Z610,Z610⟩,⟨Z1309,Z4107,Z1309,Z1309⟩,(R u6 Z1924 6),Z2677⟩,⟨⟨Z778,Z3653,Z778,Z778⟩,Z1500,(R u46 Z2135 46),Z2814⟩,⟨⟨Z963,Z3818,Z963,Z963⟩,Z1620,(R u46 Z2348 46),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u46 Z3166 46),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z992,Z3862,Z992,Z992⟩,(R u1 Z1656 1),Z2409⟩,⟨⟨Z487,Z3335,Z487,Z487⟩,⟨(R u71 Z1156 71),Z4060,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3531,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1412,Z4130,Z1412,Z1412⟩,(R u71 Z1991 71),Z2697⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3718,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2254,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3234 u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z3881,Z1041,Z1041⟩,Z1705,Z2430⟩,⟨⟨(R Z551 u44 44),Z3384,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1198,Z4077,Z1198,Z1198⟩,Z1839,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z706 7),Z3593,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1444,Z4149,Z1444,Z1444⟩,Z2028,Z2767⟩,⟨⟨Z878,Z3758,Z878,Z878⟩,(R Z1560 u27 27),Z2270,Z2886⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3295,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u66 66),Z2481⟩,⟨⟨Z578,Z3433,Z578,Z578⟩,⟨Z1271,Z4094,Z1271,Z1271⟩,(R u117 Z1884 117),Z2660⟩,⟨⟨Z751,Z3623,Z751,Z751⟩,Z1485,(R Z2062 u72 72),Z2790⟩,⟨⟨Z925,Z3782,Z925,Z925⟩,Z1598,(R u46 Z2333 46),Z2907⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3311,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1122 7),Z4042,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1772 u3 3),Z2547⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,⟨(R (R Z1319 u89 89) u122 122),Z4112,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨(R Z787 u72 72),Z3660,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1508,(R u105 Z2152 105),(R Z2829 u53 53)⟩,⟨⟨Z972,Z3826,Z972,Z972⟩,Z1626,Z2383,Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z998,Z3866,Z998,Z998⟩,(R u65 Z1673 65),Z2413⟩,⟨⟨Z504,Z3351,Z504,Z504⟩,⟨Z1170,(R (R Z4064 u27 27) u91 91),Z1170,Z1170⟩,(R Z1824 u44 44),Z2606⟩,⟨⟨(R u70 Z676 70),Z3550,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z4134,Z1416,Z1416⟩,(R u71 Z1999 71),(R u117 Z2730 117)⟩,⟨⟨Z854,Z3724,Z854,Z854⟩,Z1532,Z2258,Z2859⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3245,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z3885,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1716 u2 2),(R u46 Z2437 46)⟩,⟨⟨Z556,Z3390,Z556,Z556⟩,⟨Z1207,Z4081,Z1207,Z1207⟩,Z1846,Z2648⟩,⟨⟨(R u71 Z721 71),Z3603,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1452,Z4154,Z1452,Z1452⟩,Z2038,(R Z2776 u53 53)⟩,⟨⟨Z886,Z3762,Z886,Z886⟩,Z1569,Z2274,Z2891⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3299,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R Z2485 u110 110)⟩,⟨⟨Z590,Z3439,Z590,Z590⟩,⟨Z1281,Z4099,Z1281,Z1281⟩,(R u117 Z1895 117),Z2664⟩,⟨⟨(R Z761 u8 8),Z3635,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1490,(R u121 (R u105 Z2100 105) 121),Z2794⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3787,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1611 u64 64),(R u46 Z2337 46),Z2911⟩⟩,⟨⟨⟨Z457,Z3315,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4047,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2560⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1386,Z4116,Z1386,Z1386⟩,(R Z1952 u110 110),Z2685⟩,⟨⟨Z792,Z3684,Z792,Z792⟩,Z1512,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u117 Z2834 117)⟩,⟨⟨Z976,Z3830,Z976,Z976⟩,Z1630,Z2389,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3210 u110 110) u122 122),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z3873,Z1002,Z1002⟩,(R u105 (R u65 Z1684 65) 105),Z2418⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3359,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1178,(R (R Z4068 u27 27) u91 91),Z1178,Z1178⟩,Z1828,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3566,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1420,Z4139,Z1420,Z1420⟩,(R u71 Z2004 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z863,Z3742,Z863,Z863⟩,Z1537,Z2262,Z2869⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3259 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),(R (R Z4017 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z565,Z3413,Z565,Z565⟩,⟨(R u57 Z1223 57),Z4086,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1850,Z2652⟩,⟨⟨(R u71 Z729 71),Z3611,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4162,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2045,(R u117 Z2781 117)⟩,⟨⟨(R Z896 u66 66),Z3767,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1581 u91 91),(R Z2302 u41 41),Z2896⟩⟩,⟨⟨⟨Z425,Z3303,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4034,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3446,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4103,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),Z2673⟩,⟨⟨Z771,Z3644,Z771,Z771⟩,Z1494,(R u121 (R u105 Z2107 105) 121),Z2806⟩,⟨⟨Z951,Z3810,Z951,Z951⟩,Z1616,(R u46 Z2342 46),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z466,Z3319,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4051,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,(R Z2567 u58 58)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3510,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1390,Z4121,Z1390,Z1390⟩,(R u7 Z1967 7),Z2689⟩,⟨⟨(R u1 Z802 1),Z3696,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,(R (R Z2196 u41 41) u59 59),Z2838⟩,⟨⟨Z980,Z3839,Z980,Z980⟩,Z1635,Z2394,(R u57 Z3106 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
