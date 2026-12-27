import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1867876) (lf 548899) (lf 548899)) (lf 16711622825) (lf 136904298930389) (lf 140203773485287)) (node (lf 4093878293) (lf 1441184869865881632) (lf 9298167940976811344076) (lf 210015244501054)) (node (lf 1324114368627269666) (lf 1477224663142137864) (lf 15772459235) (lf 3195179)) (node (lf 7315234853) (lf 7449731147) (lf 13355938164705535475786) (lf 3408231))) (node (node (node (lf 1679517) (lf 119860189937736) (lf 1679517) (lf 1679517)) (lf 103916399583387) (lf 122610379350219) (lf 1657385143260282928)) (node (lf 14966595743) (lf 14161633475) (lf 123710025195727) (lf 141304224751841)) (node (lf 31339370061863) (lf 8560262142083443753096) (lf 130307766132963) (lf 3227973)) (node (lf 7449485359) (lf 53331750412361) (lf 1071986469458493610) (lf 3506545))) (node (node (node (lf 5704491029) (lf 123159932829786) (lf 5704491029) (lf 5704491029)) (lf 8389107757) (lf 53332555817037) (lf 25233924152)) (node (lf 2885984291) (lf 125908377182403) (lf 53332555735073) (lf 3547567)) (node (lf 8560081976655523119240) (lf 981897982156300482) (lf 1612349146651181094) (lf 3342673)) (node (lf 8781505959783715651750) (lf 696403) (lf 8389500973) (lf 3219847))) (node (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 12819325087) (lf 123709890978005) (lf 1711436585126035516)) (node (lf 55528357437477) (lf 6912860231) (lf 8302034753247350751392) (lf 3490073)) (node (lf 129204361715875) (lf 14832738507) (lf 128108608659657) (lf 3162463)) (node (lf 1466515) (lf 119311307530437) (lf 7449960551) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 2064508) (lf 1597603) (lf 1597603)) (lf 34638710399019) (lf 136354476007636) (lf 140203773485231)) (node (lf 10537361557) (lf 6644342851) (lf 9298167940976408625308) (lf 141304358887647)) (node (lf 11745435815) (lf 128107668906183) (lf 15504007363) (lf 3359035)) (node (lf 15906218155) (lf 14027448523) (lf 13355938164155175485482) (lf 3539303))) (node (node (node (lf 18120032302) (lf 128656283091016) (lf 18120032302) (lf 18120032302)) (lf 102816351084699) (lf 121510733373595) (lf 811059)) (node (lf 999903581619609754) (lf 46734143692867) (lf 140202833862815) (lf 141304157634784)) (node (lf 10920724719606218129416) (lf 58829979607107) (lf 130307766132933) (lf 3342663)) (node (lf 7449468967) (lf 6510223437) (lf 7315742821) (lf 3424627))) (node (node (node (lf 14228357269) (lf 136354072559706) (lf 14228357269) (lf 14228357269)) (lf 139100906021021) (lf 68725718605909) (lf 141303956054201)) (node (lf 11208532131) (lf 125908377247941) (lf 1585320401323032608) (lf 3195149)) (node (lf 1400875) (lf 5436448843) (lf 128108608643239) (lf 3473749)) (node (lf 3288703017) (lf 6107586627) (lf 130307900350669) (lf 3441021))) (node (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 17114325167) (lf 121510733455565) (lf 141304224653501)) (node (lf 125905424130211) (lf 127007486189767) (lf 9445746396616225063072) (lf 3178789)) (node (lf 1053937981860438178) (lf 15906513101) (lf 128108608430249) (lf 3408225)) (node (lf 12819308711) (lf 119311307415701) (lf 8523735143) (lf 123156577386536)))) (node (node (node (node (lf 145140367032329) (lf 123157785346106) (lf 145140367032329) (lf 145140367032329)) (lf 32439015923739) (lf 52233044189259) (lf 1144045712696983726)) (node (lf 12684894365) (lf 97322144410151951708749891) (lf 69825498701915) (lf 140754603065566)) (node (lf 127005338427555) (lf 119310502109321) (lf 8634112179769926238370) (lf 3162431)) (node (lf 12684992677) (lf 13893198023) (lf 130307900334283) (lf 3457387))) (node (node (node (lf 13825851550) (lf 119860995244116) (lf 13825851550) (lf 13825851550)) (lf 846779546229620890) (lf 120410684874907) (lf 1859763)) (node (lf 6509830173) (lf 55531042054213) (lf 1008928926708908190) (lf 3219847)) (node (lf 128104984289447) (lf 129206509478091) (lf 1062977070778040516) (lf 3457353)) (node (lf 12819243183) (lf 123709085573325) (lf 68726792478821) (lf 3375481))) (node (node (node (lf 1261038684136964104) (lf 126458870415456) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 138551150084252) (lf 53332555767885) (lf 140754200232120)) (node (lf 11476983971) (lf 1026937276964839618) (lf 141302345490649) (lf 3326221)) (node (lf 10994520702001000833058) (lf 5436448837) (lf 127008828350631) (lf 3424599)) (node (lf 97318524526761) (lf 14698569923) (lf 139104127590605) (lf 3359103))) (node (node (node (lf 981886983818403986) (lf 139653681234026) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358177) (lf 139103053766813) (lf 140754468831420)) (node (lf 125355601207458) (lf 126457663258823) (lf 6778806339) (lf 3227943)) (node (lf 1417261) (lf 8707854109071898132676) (lf 136904835670185) (lf 3514795)) (node (lf 12349489318) (lf 990910679573217428) (lf 8523735087) (lf 136350717116456)))) (node (node (node (node (lf 630813) (lf 136351925076026) (lf 630813) (lf 630813)) (lf 105016045559987) (lf 12765570287955624935450) (lf 7449976913)) (node (lf 14832607389) (lf 15235326147) (lf 6376087631) (lf 140203706269886)) (node (lf 1384489) (lf 7969930299079227113608) (lf 1603340847750594628) (lf 3506497)) (node (lf 1433647) (lf 16040714439) (lf 131407411765419) (lf 3408241))) (node (node (node (lf 12013756563) (lf 128657088397396) (lf 12013756563) (lf 12013756563)) (lf 4094124061) (lf 990912328639266970) (lf 3080313)) (node (lf 15033704606) (lf 117111478853827) (lf 1843297) (lf 3416479)) (node (lf 101716168319113) (lf 120410416439491) (lf 1062977070777794724) (lf 3244363)) (node (lf 16040452267) (lf 123159329751244) (lf 8389501029) (lf 3473785))) (node (node (node (lf 155037179543579) (lf 139653010145376) (lf 155037179543579) (lf 155037179543579)) (lf 8523341871) (lf 68725987057693) (lf 68726792364093)) (node (lf 15235113123) (lf 6912811079) (lf 141302345474265) (lf 3293455)) (node (lf 102815948431523) (lf 7315497029) (lf 1044962122311188646) (lf 3440987)) (node (lf 1466419) (lf 51132995625029) (lf 1067481769849749676) (lf 3473791))) (node (node (lf 6241361947) (lf 4094107681) (lf 139103322218701) (lf 2089087)) (node (lf 56627600613411) (lf 44535120437257) (lf 6913024035) (lf 3457321)) (node (lf 3288703013) (lf 6376005711) (lf 1117020816129196200) (lf 3424613)) (node (lf 466985) (lf 6376022087) (lf 69826438324303) (lf 1638472))))) (node (node (node (node (node (lf 17314627618) (lf 1884262) (lf 17314627618) (lf 17314627618)) (lf 16644513960) (lf 136903762026697) (lf 131407411994831)) (node (lf 6241361941) (lf 1597507) (lf 8265136760400524181660) (lf 1720444884026638398)) (node (lf 96218610196643) (lf 114912455614661) (lf 15369789635) (lf 3244331)) (node (lf 11879686315) (lf 6375989319) (lf 13355938164705535475754) (lf 3424615))) (node (node (node (lf 1679533) (lf 123158724870216) (lf 1679533) (lf 1679533)) (lf 105015911276715) (lf 122610379350171) (lf 202317522141232)) (node (lf 12819095707) (lf 15235375299) (lf 140202833862875) (lf 141304291885304)) (node (lf 10920724719606218145828) (lf 1663051) (lf 128108474425541) (lf 3342661)) (node (lf 3154468903) (lf 6510223439) (lf 1062978719843958954) (lf 3539313))) (node (node (node (lf 117108525670547) (lf 125358956118106) (lf 117108525670547) (lf 117108525670547)) (lf 8389107741) (lf 68725987057755) (lf 25233924152)) (node (lf 3422855203) (lf 117111747322053) (lf 1585320401457348688) (lf 3383707)) (node (lf 8560118005452542083208) (lf 1053955576194228418) (lf 1612345298024710182) (lf 3375445)) (node (lf 1450033) (lf 6107603027) (lf 68726792429645) (lf 3375485))) (node (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 17114325179) (lf 123709890977997) (lf 1711436585126035516)) (node (lf 1315075283132653602) (lf 12027736546106405347394) (lf 9445746397716005191840) (lf 3162395)) (node (lf 129205167055019) (lf 15906480331) (lf 128108608659625) (lf 3318163)) (node (lf 12550824099) (lf 119311307530389) (lf 8523735147) (lf 109962437656616)))) (node (node (node (node (lf 13020446866) (lf 2080894) (lf 13020446866) (lf 13020446866)) (lf 33539064487979) (lf 136354006204616) (lf 140203773452495)) (node (lf 12684861595) (lf 5033746499) (lf 1826911) (lf 141304358887615)) (node (lf 127005338443943) (lf 119310502125705) (lf 15504007331) (lf 3391803)) (node (lf 11879686309) (lf 14027448519) (lf 131407546245347) (lf 3359083))) (node (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (lf 855787295844221098) (lf 122610245066955) (lf 679987)) (node (lf 1318945) (lf 55531042021443) (lf 140202699612367) (lf 3162371)) (node (lf 101716168335525) (lf 12175256455500821782594) (lf 130307766132901) (lf 3375433)) (node (lf 7449600047) (lf 6510223433) (lf 8389501035) (lf 3473779))) (node (node (node (lf 270357) (lf 138553095848026) (lf 270357) (lf 270357)) (lf 103916332482716) (lf 51133398294557) (lf 136904835801273)) (node (lf 11476967587) (lf 954875284611965122) (lf 123710025212121) (lf 3244301)) (node (lf 58827831877675) (lf 5167996997) (lf 131407277777095) (lf 3490133)) (node (lf 3288703017) (lf 14698586323) (lf 130307900350637) (lf 3473789))) (node (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 17114325151) (lf 139103053766869) (lf 141304224522429)) (node (lf 125905692565667) (lf 127007486173379) (lf 1859683) (lf 3195173)) (node (lf 1053944579064430763) (lf 14832738501) (lf 136904835899593) (lf 3440993)) (node (lf 12819259559) (lf 121510330671253) (lf 7449927759) (lf 125355600674856)))) (node (node (node (node (lf 1376393) (lf 125356808634426) (lf 1376393) (lf 1376393)) (lf 11584834534455804051498) (lf 52233044189211) (lf 1076488969238724782)) (node (lf 14832378013) (lf 13356277955) (lf 6510338127) (lf 140754603065534)) (node (lf 15503515811) (lf 128106595131529) (lf 1876069) (lf 3350935)) (node (lf 15906218149) (lf 14966972619) (lf 130307900137643) (lf 3285391))) (node (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 855786745484361882) (lf 999920078253867210) (lf 1728691)) (node (lf 794657) (lf 55531042086981) (lf 1144037465621479582) (lf 3227907)) (node (lf 128105521160359) (lf 120410282221763) (lf 1062977070778040484) (lf 3490121)) (node (lf 16040468655) (lf 123709085573321) (lf 59930565189709) (lf 3408249))) (node (node (node (lf 1269787) (lf 128657893703776) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 68725987057749) (lf 136904768684216)) (node (lf 12013854883) (lf 1026937276964864197) (lf 123710025179297) (lf 3162383)) (node (lf 10994736874783114616866) (lf 6241787981) (lf 131407143297191) (lf 3473751)) (node (lf 11879694508) (lf 14698569875) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 4228325425) (lf 123709890928845) (lf 140754468700348)) (node (lf 125355869642914) (lf 126457663250626) (lf 6778806307) (lf 3309863)) (node (lf 3288703019) (lf 1695823) (lf 1117020816129425608) (lf 3539297)) (node (lf 12752191654) (lf 972894631594852500) (lf 69826438324327) (lf 138549740404776)))) (node (node (node (node (lf 630829) (lf 138550948364346) (lf 630829) (lf 630829)) (lf 105016045559979) (lf 12765561280206010400794) (lf 7449976881)) (node (lf 8117414157133615939732) (lf 13624729795) (lf 8523604059) (lf 141304359002361)) (node (lf 26940786663461) (lf 8560226109437932765320) (lf 1603340847750594596) (lf 3522881)) (node (lf 3288719403) (lf 16040845519) (lf 129207851638955) (lf 3441009))) (node (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (lf 8389107771) (lf 999919527894007962) (lf 25233924152)) (node (lf 15033704604) (lf 125907571876035) (lf 53332690051153) (lf 3449251)) (node (lf 128105521160357) (lf 129206509461699) (lf 1892455) (lf 3342667)) (node (lf 12819226791) (lf 123159329751240) (lf 7315693645) (lf 3506553))) (node (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705583) (lf 68725718556749) (lf 208915598770268)) (node (lf 8338730055520019054755) (lf 5302181955) (lf 141302345441489) (lf 3326223)) (node (lf 129204227498147) (lf 7315628109) (lf 1071984270166769830) (lf 3490139)) (node (lf 3959840803) (lf 1531274456545771588) (lf 1135037413930401964) (lf 3506559))) (node (node (lf 2214830101) (lf 1441185969646010416) (lf 139103322218653) (lf 69826438225983)) (node (lf 56628003282983) (lf 1477224663142154308) (lf 7181459523) (lf 3506473)) (node (lf 4094042157) (lf 7449747535) (lf 1117020815994978472) (lf 3457381)) (node (lf 8120639529) (lf 778311) (lf 69826438291535) (lf 1736788))))) (node (node (node (node (node (lf 1335443) (lf 1917034) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 136904298930377) (lf 131407411994799)) (node (lf 6241624093) (lf 4765294659) (lf 9298167940976811344028) (lf 1720444884026638398)) (node (lf 11342766243) (lf 119310502125765) (lf 15369789603) (lf 3309867)) (node (lf 11611234469) (lf 7449731143) (lf 13355938164705535279146) (lf 3457383))) (node (node (node (lf 13691617436) (lf 125357748158536) (lf 13691617436) (lf 13691617436)) (lf 105015911276699) (lf 121510733439179) (lf 202317387923504)) (node (lf 14966579355) (lf 8338874188302428700867) (lf 123710025195679) (lf 141304291885280)) (node (lf 10920688686960707141640) (lf 58829979623499) (lf 128108474425509) (lf 3162439)) (node (lf 4228243499) (lf 53331750395977) (lf 1071985919098699946) (lf 3359091))) (node (node (node (lf 10470203538) (lf 126458467762266) (lf 10470203538) (lf 10470203538)) (lf 11658900734477227884572) (lf 53332555816989) (lf 141303956185305)) (node (lf 2886000675) (lf 125907840344261) (lf 1585320401457348640) (lf 3178761)) (node (lf 8560118009301034123400) (lf 1053962173263995074) (lf 1612349146650951718) (lf 3391829)) (node (lf 3288719401) (lf 745555) (lf 68726792429613) (lf 3391869))) (node (node (node (lf 102815008776339) (lf 128658296356966) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866543) (lf 139103322218715) (lf 1711436585126035516)) (node (lf 1315106069726666786) (lf 113812943986883) (lf 9445746397716005126304) (lf 3195163)) (node (lf 129205167022243) (lf 14027432133) (lf 136904835915977) (lf 3342687)) (node (lf 12550824083) (lf 121510330785989) (lf 7449960527) (lf 116559507521576)))) (node (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (lf 33539064487963) (lf 136354476007624) (lf 140203773452463)) (node (lf 14832345243) (lf 6644359235) (lf 6510338139) (lf 141304358756543)) (node (lf 15503532199) (lf 128107132035269) (lf 15772442819) (lf 3277117)) (node (lf 12685025453) (lf 14966989007) (lf 131407546245323) (lf 3391851))) (node (node (node (lf 1695903) (lf 138551887888456) (lf 1695903) (lf 1695903)) (lf 855787295844221082) (lf 122610245066907) (lf 203416228479026)) (node (lf 270365) (lf 46734412161093) (lf 140202699612319) (lf 3187075)) (node (lf 92919941079177) (lf 12175328513094859710530) (lf 128108474179749) (lf 3408201)) (node (lf 91277957943850287122169894) (lf 12396644407632502292552) (lf 7315742797) (lf 3506547))) (node (node (node (lf 172041) (lf 139652607492186) (lf 172041) (lf 172041)) (lf 138551150198956) (lf 68725718605901) (lf 140754200363224)) (node (lf 12013838499) (lf 1026932878649893058) (lf 123710025212113) (lf 3260685)) (node (lf 58827831894059) (lf 6241755211) (lf 131407277777063) (lf 3359063)) (node (lf 401453) (lf 14295916739) (lf 139104127639757) (lf 3506557))) (node (node (node (lf 837756402579759250) (lf 136355146301546) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196232862) (lf 121510733455517) (lf 139104127525053)) (node (lf 125905692598437) (lf 113263121064130) (lf 6913040483) (lf 3309861)) (node (lf 1053944578930204834) (lf 15906480325) (lf 136904835899561) (lf 3473761)) (node (lf 104465954128038) (lf 990910679573217476) (lf 7449927727) (lf 126455112319016)))) (node (node (node (node (lf 1638537) (lf 126456320278586) (lf 1638537) (lf 1638537)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 1144045712696787118)) (node (lf 12684861589) (lf 13624713411) (lf 8523620447) (lf 140754602934462)) (node (lf 15503581351) (lf 128107668971721) (lf 59930162520133) (lf 3408193)) (node (lf 15906349229) (lf 16040714443) (lf 131407411962059) (lf 3309935))) (node (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (lf 1548349) (lf 999920078253867162) (lf 15168323762)) (node (lf 123705863954589) (lf 11953868503918762827842) (lf 1144037465621381278) (lf 3326211)) (node (lf 101716705222821) (lf 129206375243971) (lf 1044961022799544484) (lf 3162443)) (node (lf 11745452199) (lf 123709085556937) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (lf 4228341807) (lf 53332555767837) (lf 1153058409375531192)) (node (lf 15235080355) (lf 1630279) (lf 141302345490641) (lf 3211535)) (node (lf 102816082665643) (lf 7315529805) (lf 1071984270166999238) (lf 3359067)) (node (lf 11879694504) (lf 981901281160872082) (lf 1135037413930598604) (lf 3408255))) (node (node (node (lf 2214830107) (lf 139654620758136) (lf 2214830107) (lf 2214830107)) (lf 4228325409) (lf 139103322218709) (lf 1153060608667254972)) (node (lf 125355869667493) (lf 1646665) (lf 7181492323) (lf 3326247)) (node (lf 3020251173) (lf 5436465227) (lf 1117020816129425576) (lf 3375461)) (node (lf 12752142502) (lf 990909030104334484) (lf 61030076833871) (lf 139649252048936)))) (node (node (node (node (lf 147339658756124) (lf 139650460008506) (lf 147339658756124) (lf 147339658756124)) (lf 105016045559963) (lf 12765570287405265141786) (lf 202317522370640)) (node (lf 10805829787) (lf 14161600707) (lf 8523604047) (lf 141304359002337)) (node (lf 31338833174565) (lf 8560262138234951729288) (lf 1603336999258325028) (lf 3424579)) (node (lf 3288719399) (lf 8781650092566125297862) (lf 1071986469458690250) (lf 3457393))) (node (node (node (lf 945853788618653843) (lf 138552693194836) (lf 945853788618653843) (lf 945853788618653843)) (lf 68723570860077) (lf 1810525) (lf 25233924152)) (node (lf 1335331) (lf 117111747289283) (lf 53332690051105) (lf 3482023)) (node (lf 128105521225897) (lf 129207314800843) (lf 61029808136231) (lf 3178833)) (node (lf 16040452263) (lf 123159329734856) (lf 7315693613) (lf 3539321))) (node (node (node (lf 120407194837147) (lf 128658162139236) (lf 120407194837147) (lf 120407194837147)) (lf 1432213954964701230) (lf 68725718556701) (lf 208915598770236)) (node (lf 1351717) (lf 56630151012419) (lf 141302345441441) (lf 3408153)) (node (lf 129205167038635) (lf 14027432139) (lf 1071983720075411622) (lf 3195229)) (node (lf 1532083) (lf 1531274456545771540) (lf 1135037413527748780) (lf 3539327))) (node (node (lf 4093911069) (lf 1441185969646010400) (lf 139103053717709) (lf 210015244632158)) (node (lf 56628003266595) (lf 1477220814650114056) (lf 7181459491) (lf 3522857)) (node (lf 7315267629) (lf 5302214727) (lf 1925227) (lf 3506533)) (node (lf 991289) (lf 188022797254726) (lf 69826438291503) (lf 1785946))))) (node (node (node (node (node (lf 1597587) (lf 2031736) (lf 1597587) (lf 1597587)) (lf 34638710399027) (lf 123159866671304) (lf 140203773485263)) (node (lf 10805813403) (lf 5033730115) (lf 9298167940976811278492) (lf 1720444884026638398)) (node (lf 127004935774371) (lf 128106595147973) (lf 15772475619) (lf 3440943)) (node (lf 12684992683) (lf 7449862223) (lf 13355929156955920744490) (lf 3506535))) (node (node (node (lf 647215) (lf 126457259802696) (lf 647215) (lf 647215)) (lf 105015911211163) (lf 121510733439131) (lf 811091)) (node (lf 14966841503) (lf 1613893) (lf 140202833862863) (lf 141304291852512)) (node (lf 10920724719606218145800) (lf 58829979639883) (lf 130307497681093) (lf 3227975)) (node (lf 4228243495) (lf 5436448841) (lf 1941613) (lf 3391859))) (node (node (node (lf 14228299922) (lf 128657491050586) (lf 14228299922) (lf 14228299922)) (lf 139100906021037) (lf 51133398294605) (lf 141303956185273)) (node (lf 3422871587) (lf 125908377215173) (lf 1585320401457250336) (lf 3178765)) (node (lf 8560118009301034107016) (lf 1679437) (lf 131407277777123) (lf 3424597)) (node (lf 401455) (lf 680003) (lf 139104127639781) (lf 3416479))) (node (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866527) (lf 123709890977949) (lf 141304224653533)) (node (lf 95119098552483) (lf 127007083520195) (lf 9445746397715736690848) (lf 3277083)) (node (lf 837765199746654370) (lf 14832771277) (lf 136904835915945) (lf 3375457)) (node (lf 12416606375) (lf 121510599237829) (lf 7449960495) (lf 119858042454056)))) (node (node (node (node (lf 4899282953) (lf 116560715481146) (lf 4899282953) (lf 4899282953)) (lf 34638576115755) (lf 1794139) (lf 1144045712696983758)) (node (lf 10805813397) (lf 6644392003) (lf 53332690034767) (lf 140203773386943)) (node (lf 11745419427) (lf 128107668906181) (lf 15772442787) (lf 3309885)) (node (lf 15906250925) (lf 16040730831) (lf 131407546245291) (lf 3441003))) (node (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (lf 855787295844155546) (lf 122610245001371) (lf 1859795)) (node (lf 6509830173) (lf 55530505183301) (lf 1144037465621479630) (lf 3195139)) (node (lf 128104447402149) (lf 120410416455883) (lf 130307497435301) (lf 3424585)) (node (lf 11879702695) (lf 114912858317001) (lf 7315742765) (lf 3252619))) (node (node (node (lf 270345) (lf 125359358771296) (lf 270345) (lf 270345)) (lf 138551150198940) (lf 68725718605853) (lf 140754200363192)) (node (lf 15235063971) (lf 1026937276696404162) (lf 141302345490653) (lf 3293453)) (node (lf 58827831861283) (lf 7315497035) (lf 128108608413863) (lf 3408215)) (node (lf 401449) (lf 14295916691) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 981871590655615122) (lf 138554169589866) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358201) (lf 139103053766861) (lf 140754468831452)) (node (lf 94569275629730) (lf 126457260597442) (lf 7181475939) (lf 3211559)) (node (lf 1053944579064422562) (lf 15906611405) (lf 128108474212521) (lf 3490145)) (node (lf 12752191666) (lf 8117540287063797563540) (lf 8523735119) (lf 128654135607336)))) (node (node (node (node (lf 368669) (lf 128655343566906) (lf 368669) (lf 368669)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 1144045712428351662)) (node (lf 14832345237) (lf 14161584323) (lf 69825498701903) (lf 1153061708313116862)) (node (lf 1035923583082487970) (lf 8560262142083443769540) (lf 59930162274341) (lf 3440961)) (node (lf 8707709976289488486564) (lf 14966972615) (lf 131407411962027) (lf 3375473))) (node (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (lf 4094124077) (lf 999920078253801626) (lf 2039929)) (node (lf 10805821596) (lf 11953940561512800755778) (lf 1144036915530023070) (lf 3350935)) (node (lf 128104984289445) (lf 129207314784459) (lf 1062975421309026468) (lf 3195211)) (node (lf 12819226795) (lf 114912791199944) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 155035032059931) (lf 138553498501216) (lf 155035032059931) (lf 155035032059931)) (lf 8523341883) (lf 68725987057741) (lf 2072701)) (node (lf 12013887651) (lf 5302198343) (lf 141302345490593) (lf 3244303)) (node (lf 129204361732267) (lf 6241755205) (lf 1071984270166999206) (lf 3391835)) (node (lf 11879678120) (lf 1744981) (lf 1135037413930598572) (lf 3441023))) (node (node (node (lf 1946378261) (lf 139654889193596) (lf 1946378261) (lf 1946378261)) (lf 4228259873) (lf 123709890928797) (lf 139104060407996)) (node (lf 1368103) (lf 44535120453701) (lf 6913024067) (lf 3424553)) (node (lf 4094009387) (lf 5436465223) (lf 1049465172316979368) (lf 3391845)) (node (lf 1515577) (lf 990910679573102740) (lf 61030076833839) (lf 1523770)))) (node (node (node (node (lf 1417373) (lf 116561655005256) (lf 1417373) (lf 1417373)) (lf 103916399648923) (lf 122610379350227) (lf 202317522370608)) (node (lf 12819112095) (lf 15235342531) (lf 12913288357932669026382) (lf 141304358969569)) (node (lf 22542605918217) (lf 8560262142083443769480) (lf 1603340847750348836) (lf 3178821)) (node (lf 4228259887) (lf 1712209) (lf 1071986469458690218) (lf 3482023))) (node (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 53332555817045) (lf 25233924152)) (node (lf 2617548835) (lf 125907840311491) (lf 53332689952801) (lf 3514795)) (node (lf 6789194545579406164104) (lf 129207314768067) (lf 1612349146651181126) (lf 3211601)) (node (lf 16040583343) (lf 1728595) (lf 8389501005) (lf 3187075))) (node (node (node (lf 102814874558611) (lf 136354743648356) (lf 102814874558611) (lf 102814874558611)) (lf 12819325103) (lf 105181121531399715726917660) (lf 208915598639164)) (node (lf 55528088969251) (lf 6912794691) (lf 9445746397716005191888) (lf 3424537)) (node (lf 102816082649251) (lf 13758980293) (lf 136904835916005) (lf 3342685)) (node (lf 1466531) (lf 1531270608053633044) (lf 1957999) (lf 1376296))) (node (node (lf 6241394717) (lf 1441185969377509408) (lf 139103053717661) (lf 210015244632126)) (node (lf 1324083581899038754) (lf 1477224663142154248) (lf 15504023779) (lf 3162411)) (node (lf 4094009381) (lf 6375989323) (lf 61030211084363) (lf 3359079)) (node (lf 8120639529) (lf 123709622493385) (lf 110621361574202983892762670) (lf 1835104))))))
set_option maxRecDepth 524288 in
private def p2314781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fa52dc94f09891ed63da864294b313243b7c7710edd295e2d5865a9407001c0358a0294ab077431a4a5391ca160a332c92b0cc9152e298854b054929462dc8518949f25ec3b3492d925a18fa526c5e90cf9292e31d85b91381292647d87c2948f1874522c7d114871f4c3cb4a41930219f251fc9430f9128f6262865f147724a43b44a398bc213d429f4a37946e09fa35fc6bf0edd28d61298a350c3d28de1298a358bbe1a4a138c271098928ce51386349463265c33e4a2f8b4e1462516ca2b0f6a18e2515c3ab098528a63eb87838f6e1e0a4dcc9b90c7d1d36283859c8d870b641d583fd0e9a1b0c3b384c28d7f27c435f87a0944f00140038510944b1d3c3e387a6916b0f0416c82b107fa22d41ed4a2389fe18d24a5c1fd016618f426287b592961ed235cc6b914431da450fc0b30989249e4bd87b08e8b249c3a24a1d839e187a50dc4530cb528661e083da942f0eac50ac48d0985284e0678634942308044d54a0f8bc619f2506c2d50635282e12986808da708040f846ad8d5a1b4c01446c7803a0cac39a86c6910318b4440863e9413044c2ae4a0782261562502c4650ce525c605989708eef18f43d986b90eee146a501c343087528061e083dc93ff266428d471b8a2218d2360c6c10e3527f62f9853e8d771aec3bc851a93f7178c33f49f9839e049a4fbc5e3139127d608d861e9107220c3bc49f3875618724f8c3ab0c4927be2f9854093db07fc32149eb839e0a024f4c3c70d55279e245843293cb15340fa49e3887a0a9c1fa49e18b4e19da4efc5b10cb916ce27785b3056614624eec69b0cdd276e27789d98b5214624ebc0b10dab1b5401449d582fe05e414049d392de0bea4e8c5890b060d3c195489b91361dfa358c0b3098d1abe35886ae939f03dc2a049cd84c607d24e5c0dd0b4e23e24e4c4950cf9271e1e189c5887e0f6a4e1c6c70039270644287b4937f0ac428c49bd85b20ff24ddc5b10cb526e63dd874b07b926de2d589b58cb626ce3e286b913631ecc31c477b856214643bd83da935f052c0a78417082a0154194832511411a0e12b86828e6b1efc39a424f852a0d7c168424d849e007c12649ad879610d24d5c10d028926a61b483650a61269e0888556934b23641a049a386d60b2a4d0c36b05a1267e27f8534933b003c02848b188e222c24cdc2e90aa926664688638932f1f5c4cac9410c711cc63cf87309327169c2984991891a13124c7c475058e0fda4c6c91f0f65262e0c88024824b03dc09249898a0e1552343c7750bd21b0c3e88686930f03dc0f849858d861d341fe49838cb6260648a87c292ff12544aa897d91fe0ff23a8c7b70ea125ee3e9874c92f323ec3ba497789ea25d616c853e92e7140431a4947839e04a23b0c379128d1b6e3df87608d6f00a435b86da92e30eac263496f8efe1f4c395496d80d610ea4b5c7450f8e1da24b4c5fb0cf9259e03582328dfb1b0437e46f78f6e1bda4b2c9150ee9258e163853092c3220c3a3495f8bd22576276853e92b713b42a1495989da17a42a04957821a155a464c1dd1191255624a868092a7182c34849518cfa253e48a8766929b06ec018494b8d761daa4a4c2d50a7d251e1bd867c928b1f1c3bb46e18ee21b824a1c63b12831aec3da46e38f7e1b8a49fc7b50f6e1c5a372c7c10dc924f62dc88f8927718f448b868092730ff41c2867c926f17bc33e493583ba07ba499c7b9119e150237cc23b0cbd1af635e86f892630cf421d492f8ba60092496c65f12571ecc494c7c70f8924861e58920924f1ae4492c7b30c79248e19f843a9243118421a474b8d7e1d2a3bdc77b0f3e1d22396c72d123f1f1c3a2491d8bd2246e32189198cfe245e3d889158fa61f42489c53f122323ec3d8490f91a218fa486c7b50f6e1e6a485c90b0fa11bc63d786f08e131b0c384490b8d861ec431f46fb8e661bea484c55f0c99241e2f7867e8e671afc39949058b8e19c2481c4030c99240617083fd070e14fa47fc7510f6e1f5a393c7af0e4d23f61e2849905c20ff247dc7d30efd23e6276851a91ef0264243836106de168a46cc36111b123d60cd815091e714d4299836d059523c61cc88e291df18341cc803091db05942d248eb89de16a42c148e9820e159c2ac48e789de16c42c048e58f861e2e3e9878a91c706fc01848e186c6062401248df81ee036a46ec15f0465236e2f0885091b30d8c33748d78c66087c21a48d582aa08ba469c5050c6923463bb87c70f65233e3cf87849113222400148cd813208b2465c06b08692326131822c918f0b541ce48c585561462461c6bd0ef5230615883da916b22d43a648bf84c61a5a45ec2630d3122ee0ee822c9173141c31a46af8d5e000a45bc6b90e8a0f7245ac6c30e8522ce07b81f4916311bc01248af8492224a456c59f0b4a0654455c363004922a634d8694914f037406d46d58daa1b2600e86b10d9122962f085408d571ab435580029147143419f85a29143000c00e86ab0f7e1b1a44bc029075a225c369489f83ba08aa44ec69b0d25226e36188998f6218e244bc7bf0e792256131822a9127173c2e6802491230cf42558432911f18c443e488d8562208a172c2e511170ce4152488980521abc3e086d4910f1b5401448858cb6220e35d87c891031e943e987b090ff0a6414a859c90fb04342ac487b83fa18f243cc0890049) (ReplayFast.packedGroup 6 0x17a44284bc788aa11443644bc5819614da5e1c6ad0e3d2f062f98a8b951618ea1d2c441074a130a5dfc5350a622ef60c980ee820304a409380bf02012eee392871e9773073c3b149a58b8e26945dbcacf0cdd2ed61d58828934b174c28086710322061c29b859f0b460b041ca89a4976725ac1ed4985930a1ec25d8c76f098525462f4895114552ebe15380dd133d2eb628085c70cde19c4298836b175702642414ba9880e19325d3c6c10fb92e9627a8a5e9747157c2b58826974313d42f987570faa19f25cfc0c9140e155c5cec39905d92e6e27f855f0aa92e663ab89b0972f13fc2984b9584b61b525c9c63103dd2e460e7827a971f09544444b8d88062e2e2b2864c971303ec07c888889fb13f45c3c2b700061c8a5c2c71d0f1626bc2c14b7996f2015a5c1c07500ad2e060ef811696ff0b8c001872896fb114415983da96f70cb4359873896f31b944434b7789e622225bac1fb0fbd2dce12b8680909b213424a849b1081213642c848d10992dc60ab85a096df0e341cb831e96db08ec13d4b6b82ca2b925b4c3a907461b525b3c1ff001e04a25b2c1b9037a036a5b1c1110ab92d86017839316bf16943b8816696bb0e341dd4b5b872e0bca4f7c4f513dd2d664298443108d2d3e5a78b5790e216c44314b5590e221ac5a9c5e10b012d46052806c969f21c45a58862969b2af42d88518969713bc28c4b438a021edc5a14aab87562aaa259c39b0c2e00ac25a44af896600b42574b49879a143431a4b478a12155246dc8db10a52d162d585b910b92d0e1e5850105820cfc1fa859d0ee210e42e488789683002406b83410b492cfe59e848707d92cf61f9809707d91ede23487b696770a5415e87c08fa7196c2dc88008f8f008403647c18b3a1dc42ee47bf8a6e1d76065875c8f6f1084236877100491ebe1e5833f066e108416683ec8f5b100c2b286528f57077c3d4c1e100151e9e19f82a48f4b100c3c9c56b0ca51dc62ce81890b491d8e05981f905011d760c280ee8e27038447c401d8e260072001c71300051bd638986f480531d8c01446b58f261ad2359c7af0d651d6e3e0875c8e6f1f0439b47018f821c02375c7c10dd51c463df87108dff1efc37f46d98f6e1b62148c7b705211d5e3e387a68eab1f1c3ab470b8f8e1c2a368c7d30da11c763e987548e0f1dc43ad462d8f5a18b236cc7a90c591b463d2862c8d9b1eac31642918e3a0a420d6c707035900a636c8028803b1b4400e46cb8d96007235ac6cd0039000e35a80028d671acc00148ed8a1e23b24bcc4ed12f1152e284854a946700e45194a0387a6280a58fc501163d2c0e2f0897695ab158456a4aa783be2a9a474c50b11d123d60c28b0282e705cc47a4ab986be2ae259cc56d0ca52cde0ee8ae2966b02642448b3380460942598c33d08652cbe19e85a2965b102c26f4b2b948a19fa594c33d0b392c9e19e85070c0616723cfc33d07391e463cf87908f8b1f1431e4b2581ee0b542ac4b238f6224545074b2183ca08b23c6c7c70f192c7e2e4859d06be14c23e2c7c50f652c76046822c963702941164b1982ba08aa58bc3310b392c560c481688d2f122c34b46cf803a1d8c3674b1389360f141fe4b118c4e1462587c63304592c362d5865c9617110c4184a478756291c4e4479d8f3a1e7c3b64b09941e2c1e4c08a568e431ebc3904b058b5220e2581c0cb01e52c0606980d104552bfe522861e95fb110c32d4afb9302197257cc2350f8b1f1c3e2865c95ef180434c4af58be619f2579c16504552bc62d5883895df03dc09f4aed8ada193a521c61d0eff290c3bf4aeb878a20c2574c61f0cba2b9e494879895cb08cc115808b1159175e2e3859e8bab175401185d6946700ec51947258f7e1c92571c10d03d92b86010801f0bb12b7e1e5846b0ce626b456ec433032a2b6e0458ad991b2009256bc48d0ff92b5627f82e90ab12b4e3e4876b08b2197c03e84c4940f142c50347858c521e1433f4ad184c223c2567c47f08fa009223cc47908f60092566c37707f92b2e010802304952b26053826c958f0eac2f085ab0c392b1611d88168ef713b43bd47a78f4e18b2561c263155123061e188c0958309ac34a4abf886a10dc1508342957b13b427788649577022c21c4ab9852a0d0a4bcc53f12f21462512c62d144a0ff255bc6a90d212ad617d872d07b5012e02584c495671314558c04b14012abe34d86908d731ae43e24885839e18923bcc519110a1de2556c3ab05b214fc3bf87d30e562aae00782fe955307740fa4aa7822607d2552c5b9154925864b083da8e8f1edc3a34aa585622a8e1ed88850e8d29fe30e8a7f0f312a863008690953f1edc3bc4a9d85aa25f254dc75107f91b7e3db86de8f0b1e143ec4a998b72257c524865a8e5f1edc3974a978b3608ca54ac5e10a7d2a4e0f0806c952313b42dc89be94ff1f1c53f4a8f81661322546c5e914611d4e46787529517245c33e4a89816609fa543ca290cf92a162dc89b49507157c2ab4a8193661be253fc7c50cb529f6292863494f7073c3114a798c4629de3cf879c94eb0b64539c3ab05f529c61538a6f8c7226341ed4a6d892228c2535c67d0fa31f443e98767143d29a612b867e94cf0b644ae4a658bd20b64531c97d0cf90f56002800907a91b5e36b802894c30b64489c9130c71297e16c8a5d87fa1d4c3c2c79f0f0a)) (q (ReplayFast.packedGroup 6 0x35561e2848d07f907260e480e10245354e66d83fc9a3f045c0de8d1e9aa317cc33f4d4f838e2da267ec0b30f9a1dbc67e4d4d89361a026a5c453143132c62b38cb09a9310cc6a3c39b0b39351630384ab0d31350e0d881d29a8306f40fa4d3f8376045a57cc4eb0a8208ac57c87809a7b06f408b4d3b839e09ec32e89290e2934e608a81f49a6f178c5344d358d3a1a4a699c1a7033a09ea60cc501183134c615488a09a5f027c05b4d2d8892197a695c3c308920f72694c1cf1a4f0eac3114d2582f209ea691c163046534861c1853e9a3f06d42cf4d1d82c609941194d1b82d208c268cc63f127e09f268bc927137934562b386528743124c1d04d13837208ca688c1b502d1343e2358d0d87960fd2685c4910d02105c129870d80a608b235ac6b50e19342622d865a8347068c356432b850e0caa683c1f7027d341613f807d04f5340e34e86909a030d441a98a1880f7340413e807f00f62802680c08501022802531c49d14c533fe251869499fb0eac2644cfb82c6167a67cc0a7014a08ba67bc1cf024533d62f48ae899e7139432284e08d870f043614cf183ce155a677c54d03e507ae0f5855c99db155c2ae856505d933ae6398a2a99d309a43494ce78ae2194a672c2b31801338e36887c299c30e4c21c4cdf8b96172401247538ea6150a66ec29d07160bca66dc2df05c2222266cc6710cde14cc04c898a99af091c1248acf004a0db43374cd5957611ac339866f048e09241b68024999f06446674cd389160ff2668c29305e5333e0458250999b06241184ccb845a061c1194cc98c3a331e486863a998b02742704cad89d618bc6568518998713bc2f18519143a33064a28798997b090c05682809977197432d824304820d4c3a04ca788ea19bc3398195194e00941b480a189be13a405080b6994f024404a8ca695330d2c15a46cd8d9a14624fac5b909da17a44fa867f197632f429f897915321e043c18357128a24a43cd88f90cba1874042817f13861d843564cbd8bd227d433f8cbb0cfa13b42dc8cc10f361e6454f892911f2146432d865d06ae02140bf8cbc998317a44fa867d07060b6433f8cbb09da16e430e86ad0e7a330428c88c30f96196c1a984bb075933061c18351092a0eb24fac5e909da16e43eb87d50fb22a7c3c1892914ee23e428c895913ea196c32e817f017e0d5c0428cbf8d9e1bb40714cbd8d9232ca65dc5e90b72069c0cf895919731dfc30f4cb78a1232d6285800a99670e0c4434cb1821a08040a148a589ea2292657c52b0a5a0dc25afc63116bd32b615383ec94c717bc16b8a62995716e430e4b9588ba116c5ca4ca98f861c7420a498587822612316c74b0c59329e350847507ee13a4271838d06ca193418683b6994b0e241db4ca3812232860ca824a993f0c1c14982cc993b0f2c23083f099370a6c1c882ec99331e0c63fc75118fd325e33e8a0f0bd2219264ac73d0759324e4ed8c9192ca283a366c8c30d99323e53b861c991b096c645c5f10cfd24be2e8892e99130ac44ed4c87855a0bea642c4f50ead1d061d6801d0e81263e1ff898e99070ffc23083cb180532065ba863a98ff0b6463ec53f0c4e0ff263dcc1718f2270c22b85bf0cb531e622c823f0cbd30860ef8c2098ef1314558c747156127d64ac85b913ea23e263ac74715671dbc5594c739476196a638c80b0ffe12543ef81cf04ae1ffc34087dd0d822a260fc8a8898df16f430f40f989f203e42a04c6d852a31ae1af82cc98d330741fa4c6782a6084a632c6c10ec5314662882fa98c70ea41ac861c98c313fc2bc4c5f89da21aa62ecc1d0869316e1e5846b07e1316629985370ad60b2a62bc3cb10990f1e1e383fc98ab072c2e0861e98a729dc3104c5192f61caa627c3c50ead31361e083fc989707840f7428d851a0b8a624c71d0ecd311e1c583b8988b2d4421c4c438806300a613cc27086531060c3859e987f14dc61ec75d0b4530ee275854098730ea42614c3787a630d60f08634985b11146164c33874e16b430e4c3183be30be287863493c308d44f04c2d80aa105a615c00f05f930a660e8438984f029421c4c25898e0d4c2624c23822a1572610c10f03d9307e42d898910b9307604480330089306e2e386769833171c29b4c17847a170432e4c158086026a609c63d0f6624a437c4b0b88a62c2a608c9810d01303e2f48836981b069c0cf81269817124c4434c098be6219a1d0c3a1098d301e3188556980b0b1c29c4c03858e0fb2373c2c107d9016635a86e700b124e624e893892fb12744be89689803270c15586aa97ff141c2ae4bfd89de20125fdc5e910052fe62f1880497ef01040284bf58d822e425f9c6730ce2174c4584bf18e6e221a5f7c38507f92fb627984f10d5d2fae2f1885297d312545264be78a0214ca5f2c0d102cd2f8e2f1886c834306840d4812297c30ac428f4bdf8bc621725eec50f02b6167a5edc3c10db12f660078126977b14d429880c917792f5e02c821697ab1c044434bd38a02172c29b4301801e0c025e8c1e100792f3e2dd83a90c392f365ba894295bb19cc3378add08692b7e4498670957711ac339866f032a0f2c56f8abb0b8e1744012808b012a10e41fa8bcb87262ae255dc46b0ce619bc0ca83cb15be2aec04a802511b210e40198b50957706541e5846b07e20fd4201836d059a009414a8aba9793) (ReplayFast.packedGroup 6 0x5641154ee98d261a540dc8ee7873600c2772c3c111013b8e174855a9dc311b423480249baf13bc6eb4edf8a0614140054edd89563b6e25680309db31a4c76bccc303e93b5627184e706ce0eda769c45313753b462b28da29d9f224c2cf4b1b814e2c6a766c3f107ea0ffc166447388e611dc0124ecb8bd2385670a89589d9311a421c4ec78b4616740dc81669d8b181c761c26b006131be0e68c6e9d8316742d0850f1d7f06dc0b34ebd858e300c2988535167a0dbc0c9802497d3233c3ec8be89d7712545324eb987220a6c1a04eb780120cec0b44eb5866e0094233805d08693ace2b385569d630794757c1e300153ab630686989d57023c05b4ea98b562012753c5610aad083610684169d4b17cc4024ea3814e028c21a4ea1929e255274fc23b1a593a760fb81f09d3709ac74cc26900613a5e27a85809d2b09040e6827a9d27102418b4e91812e00f2747c2d514b93a360338e8b954e002a744ca770c3d3a1e04e80b69d0b29a44c08df09d071f24740c747143139fe2f989c89cfb0e5c25a4e7b822a155a0cdca411375030622989bb0f961e444758a770f922a7c2d884ef0ef2146c30e861f055603041d1819b111139e635586e89cef06441154e759be239ce4c08b729ce324a46f84e6f867e0bb2736c2b112f11dee1e0877a9cd70d841a14e6987821fea733c43b086602340364e65803e1222731c5b9102529ce1588a729cc31fec4018e5f95221fe272ec4ed0a3136466c8880290832c2c41984491081396e1ae843b086602341b3848886bb0e241ae83b89cb3093c21d8433011a0dac2444e57821207b272ac09504a1394e100823301a2045a727c2691c9d394630386909c9f18243494c5187820b6415883ab18a226f2726c1bf0c25330e0de8030969b2c2c32d46118b52330a307c57d16991216307802f0c21120624080210909392e2dc8ae896770a6459d4b418c622d026d3c4ef1b4d2d861cd8b6093fb13d44fe4b638a162d8a6d2c50f1b4939263008bfe95330a1c54c489583ba22525f2c1b517c936de2938db69ae7032c6b94e47863a0e2c190499b933600c2722c26b03e924b6229892c9c8718546cc4e4189ee0b7c29f4e3f858e0fd271ec4f7114130ae16c8c2a9c77125416c82fb18fa1caa71cc1e30c6938de48f8a189c6b13e43554dc3875617846e14e33877e18d2718c1dd04c607b2717c005008938b624b893698eb1f2463a87cc9c571b246b84e29887a26d2091c17f02f6048a713c6390f6224545f44e2583ba25ca711c55f0ca536ee2768dba9c4329dc44246b58d6a09124a4c94906312c4648f89451621387e08281ec9c3b18e43d9892914352c4658883da9c370ac422987789c3313cc05f851a9c2f13bc2d489fe9c2b28a43424e138c9207ba28bc00f03f202cc0e783ab098e1dac3b686f70e5e29dc09483010a2e27c26dec6391b7a1ec2708c4ed0a81383e07a80da9c1b16f44e14b2b8bc62cac50e4e0b828e051406480f29c130f2c52a4b3b85822cea703c2530cfd38161e08a6e9c07090c22e865e9c03116c15683da9b1b071c6c64dff8b82073430f4b8183de2e040f94dfd8be219f26fdc3d10c691d9635b8765093d37e612085c10f8937de2e0865d02f6187a5f7c38717dd24e64bd89151271232e1e988ca9beb03e427b86b2928f003c0fc89469be71f5c3ea874712520f6c4c9c65b054e264a6f8c23b0cb937be1bc83870c3937b619f8432946b28d413d41338aba1554099857a9bd70fd46f4c0070089379e4cb867e9bcb080c0f74de3853e0bca6f0c69d0ce5377e0fa813303dd377631c88d10a39226e44d8b029bb710341f94dd980d608c26ebc5b10a35345e1e28d170c71375620683ec8ef316e43bc4dd3933214626e8c453154716ac5514dc39b8618726e7c4490cb537364bd8d549b97114c52b4dc985320b426e3c06b08713716179831e9b871e6c3c18b029b832b1c22987991252295a6dfc3ab0562187466085189b7b24544e4497985b225e26ddc45305621de26dcc2990599297e1e08a5e9b6f0a646c24db5922a24da6d9c3cd0dcd36c617685549b5f0c7c66883209b5b00a46d5c6f301fd36a6100864e9b4f16a42c04c6b90fe31aa69fc1f11a7e07ba6d2c1650b45322e24a867d07fa0e14171419f833e322a11fc65b0cbe16fc11f89c298fb23ec4bd8c7c9b47004c18d4da1839e1904486861e9b3f141429b4d9d86de026401243c987921aca6cdc2470ce12de620e841500f22de251fc10b0aad12f651f865f097a346249fc93f0c7936662ab855505ce044c0054d978c7623444ed4ce1879633844d64d95875211446b54455816211542624cdd8c6607c2023c32119ba0c7201bc037008d364e3fc82d914ba36462f088049b1f0c3c4d14d8d839a1b521e3c285078d362e38f82b69b130264046822e9b0f35e41fa4d8586da0b325d2cc8f0f712a562f08ba493a713d416c89d31529360e24d867c973313bc5cc4d81808a0fd26bfcd7907e135f61af83409af706340e94d79812a01126bbc08b00d935d64cb86809ae706140b34d7186f2221a6b7c1f703e535b60e78a889ad712542614d698d3a19ba6b3c0e101be22826b2c405171526364c683de9ac728fc32d4cfb8a0e181467d4d618c021a4a6afc6430f7a1b044f545c58b8a090432e4d5d8936283a6adc6a11ab310143264d5785b2))) (q (q (ReplayFast.packedGroup 6 0x338410e867700c6089c13182a71f5a122c1c984a11b4a3ed42b882c3004a284c7cd4fb59f663e867d0882c9f672af45a28faf192e1f5c54f87831f63146442e885b160620927d7c859105e21c44358b4f19822b1a7d6c1d3079633840318009000a10cc19782cd061e3eae02283f09f5321dc24a88569f4f3e944fa8f869f4b12544284f9b805e3e560ea819683a704c413180091f2a14142b582cb03a60d7c2508da51c720efc7cd4fa38a8a0b644144ba7974e35b27cdc48b0ad615b42af8f9a9f4321dc437885710d23e7e5f48b029f37094c7cd86810fae1f743a886c107fa200c16c88231ada1f8a7cdc82f10e22a544354f958262098c0f1800904a60a9c168824f059e008c1b28da5060e15942b88f2b091612847ca862f157a38cc7cb867701ea086c06d80f710163e6c7cec85d150e216a7cdcecb0fda3e6630888649f2f21dc437886110ae16a428c896513ed3e5621c821d0cee3de64048e33900632b640589f5100104c60f181310a0a14b46568ce1058e089c78080da995b04c4282826303c6094c1538cad072e0e4c250839b1b4a3df47bc8e331f253de62828a08995b04c4282826304a60a9c7bc81d3061e0c1c18685611e560cf471c83bf195a3e4e7c9887710e621bc42b8639122e27da7c9cdd10c721ecc3d8891f122a3dc433f895511b53dc642c8d4b107d3746436883b1ba221527b5c45314dd3cae6d284850739074e296850504c6078c00482cb1ee20d7c6d28437090a089c2a680da8263098c00481d319c23dac197842f07120b341878131195b3cac26f413184c6074c1e58ce1044e08747b58009065e0b340318025061e0cf433b81e3054e3e342ba80e7032e04c440380db101218e45a287b31f2225145a78cad1f0d3e2624a88549ed7074c670821d0cee018c11383cb04c6078c12982a71b4a10cc24584a11f120b0c0128f6b1efd3e463d987b1128a3e3e48a8c97169d3dae5a2848b04a63e3c06e8f6b169e147c6ba885e9f1f065c0e18f6b169e1a043eb87d9128229dc31c8be30c3d3e3628586349f1315cc2bd850b020e036c06e8f891ed62d145a7851f10ba20944278f838bc6291a7b5c775118624543dc863910da27ec43a41d384c6002415382d1049e0b3c01080231b4a0c4c1838f830c5e3dac245842d09420e6c0e98f7d8d4e19ba0e9cf7f1efa078c0178b45141215d408282510462032c0e98abd957a20027b5c2a704c6093c00482cf05a2008c1898f830c5e36940f184371ed6089c24285690a9a383a7c5c6a309bd3e26439886f1c2e21827c3c495109d3e0e6d2843308721284113821d1f0219dc2458f7f0aea122c7be8f8901ba200c7c38abd1bba3e0a7c4c48b1efa00bc0828b4503c6036c27581d29f0b114c42741d383a604fc0fb8f851f0f217c431826f109d3e1628c88c30f72200c3218f8393ea21d27c0c50b1c713dfe43b886f192621827bec835107e324c41c4f7b94de2a8c4364f799ef20cbc77e4f79886e087433b4f779006201c402889b0ff13dd63ff8809100e20143fd8f7388a626da7b8c52d0a0a078c00482cb06be0d9421b839d044e0bbc7b7c54f01b53db605b84e09ed710cc1e582d1059e0d94183839c9e570cbc0f18009000a3da421a8227043a018c33b86a30ad615c431a80cf1e553da61e582d10ad63bf43514f67849200927b2c4a5013e13827b1c36505951b362d484ef0d993d86434844910893d7e70889110c753d760f282329bdb0f446f64f5b8f1a1e022fbc0fb0bee15027acc3cb19c22ae421c4f5788d60f2c5f9866f0b8e24bc045809519c210e455c83f49eab13fc2b180e911e53d4e0fd81cf198f331c4f84f518aba156c27f857a9e9f13fc2b1855680ab01544504b9183f62e427a6c24f06353bfe27f8efe9e9709ac25486989e9313fc2b08ebc9e8f02940ee82331636061c0b44f4583be002a7a1c1b503e93d0608481f4967b0fcc59e80449e7f04240f94f3b89a23cea79ec56905ce223a79dc4cf07d93ce62538d029dc7182c77148e38736029c4714bf7815a2fda453c149114d3cde19f8ec69e6b08ec2d58f33839e2ba2798c7b91d1316ac7444f2f84722da2796c283065924fe3548694828b24fc6b64143828a050c0c581d29d6b181c34c4c87804a0b241f64a5b822a09a40f64a25894a3ad213cc3c1144909d66808c8684e304340f8426f892a114c13a865f04de18fc3d887bb122a1dbc138895484df1254137827914b6255213ac453092a1f243e187cd128224543b7863f12aa09d42624f2b805e00b4012806f067a07542ea81969e4f3c9c21a4f29879626b4793c43300c60cdc0124f2583fa02cc68c4f238c5e16943b88be49e430f4478fc3d300153c7610080129633091c58c4de188ea378278dc571080608043294bb399ba04140054a15887e0ac45d98a149e33061c0b54f1784d23ab278ac0e90a692a1e2f98a8713dd2e762ab8b9d0ab13c4e10585829e23004c18c4f0f82c200c2786c4751ad13c2e0c486709e1313d44404f0781a205ac0178b651e0b15742ab856105d93c0e30686929e03044c08285789dff15844cd43e58c5e14dc16483e51dfb19dc77dc2491df3091c0124ef78ce619bc124892e8baf18bc2eb4ef5864a1b52779c247159d3bc627789df0b62294a777c62f0c161a641cb855c9a4b05fc6924eed80de009405182471dd7) (ReplayFast.packedGroup 6 0x3b4c129880b1aea201a81dd0331da609b40178ab90262403281cc87510da20ac4338d5105b228a44fe50378b5621c2769ced3206b12ac74d5033805a2ae47ed503190061fe43ff88051b821fea817cc7110393b4e4ec852302623c8431a8435086600e481649d993b23b4c0988f5900d608941e586350532002a816c29500153b4e4ec8ffd07963b4c7ac866f1fc2316c1878c6d08661a34268902ba00a09b27d7cfaf10ed3a967528802a05332643eb50259fc2400620683f09da73b4c4ec8ffd04a609b40df81bb204a122c0179027054e3dfc8148abd200140a6153855d09d64002813c3071f7d40964ec83cb005e408e55c84329f7f0a4c1764ed393b23d640518ed309563a627b2c30f08193b4e4ec8f5901463f841e5843306be0a547b249d98262093c4ec8fbf1da5407e25080309f7f407c1e88fbea04303c40cb501f849e407678f8439202b01ac0054ed3a02a27640988ed303ba40741e882990c69407616785650a22406e7908a549da7098c1278fdb04a60a9c80d8ed30061406e46590198866405e1e8800aa02b097c4ec501390e22d3c435882f0eea23ec58149d9826227641278fdb04da093c01890118956403679084329f2f218443784ef1f2d386e431883f10e220bc43b885909de386a13cc2d904f13b4e24584a111a21a043eb87d5128224a431c883b10be21b44398ed310a9276612781311e4210e4806802b0f8e27642b28a33201f35dc33b49d9849e04c4790900d0866403c24581bb037e094c1539013157a266434087d7153e250431c885f13b221b24ccc87513324042809c9650aba284c6e4501190c6276c438500f8d1a19ba806c13120193f860198fe0a01b093c7908439086609a401587c7091600bc12982a7201a15942b88abd1bba1a043eb8a9f2002402a806c24f08721f1c18784331fde1a8c25a84e91f7b021c05b4dd1907621cc1e08dd096af2af45ab86810fae1f5454f892920162d147de500b90c227644375009968a1972803c02b200b00bc25a4dbb910637c25abc863107e20bc43b886b16ae36ec42c5003932e3fc25a7cb4f10ed1f1e16782d3000e1f1a7f7c30d06ca0b4a4b2c30705260b3a098cfef026225947fe8b6ca0032d1440586810fae2a7c7fcc51910013fbe09889651ffa00c40db894d1ff214142968fee9fff20b4437889b10d13ff605380a313593fee1768b629fe72d147f988609ff33fe42878fec9ff300ac4b283cb001200147ac806d1fc200847b2cfd905992596098800912ca3d94282852d1fea3fe40188069014e10dc55c833702ca0b2c2cf85610c2d3fe60f181bb1fef057c06d4ff584ca099c0184f6592ca04c41278f65014e2db27f9c5a910dd3f963178fbf8cee087421c4f65886e01a45b6c25f00612596004800512ca18bc29182d1049e0084622843292cb04c47f2830d061e0a9c4b2852d0ac215bc2b58fbf15723fb40188f65014e3fb401880a3086a0efc3198e9b0c2e167c068825303e21a9c0fb866f1ed63fc43eb87dd12821b0432187f1103221cc0e78b6c9fe31a0433f85e91f493fb60df81b70b3d3efe7df8fed014e00c44a681b71fdf077c06d4fed886e0174018894d036e036c319843292cb04c47f2830700120a9c168824f1fb600847df8023006206fc2ce8e9b16c625942b880f49fd708ec5864ddd8fea21dc431886b103a21c40e785e10476392a4b2c96514272b2c33b496581ba094c55e89651bba284a4b2c96510e93fa62d58e749427284c4314fe78d8235b27f2c009059e0b2c282852d00420d7c7dfcfbf1fb7029c05184369f7f0014018894d00da06dc21c863301b504c60988fbf1fb60c3c01683cb000a33847f083f09fbb3f747f1cc71103a204c4fa88149fc302240364fdb9f7e3f847ed4f9f8ada3e7a7f0c3cb1f813e7e638880d103a205440b8f9f10213f7e40187ff10162fa47e94fdd98e2206a7edc02d02623efc0048005059a00840368ce09fb30c3c1f84fd790c2276c43749d38756274a563c77f158d3f5658188169fa7200c4028b030ff13f362ae80d30c693f0628281df0c693efe098802f005a00247df85050a5a3f04197833d072a0e241c98c5905960c3c2b0856f04da094c7e684e11ad2346605588091a32206411d8fd29a332dd43fb823b1a313f4e43387f110da21cc7e8c1cf0bc216ac574498d931a18e27e6cab70cee077c78c80db01ee3f347e7cc81100d3f363dc88cf100622944024fcb89ea15027e4c83909ea20da7bdc4531ef53f06098802f005a3f041364fc79f2631c47e2c3c1101d3f0e0ef800905963c0406d802302d53f067df852d0a0a04c4017802d0012001412982a709563eec219805300da0efc3198021003e022c043867718b20b2c1878307061a15842b784e1073a177c303816b01b603dc7e0887310ae1fcc5ba81449f83374464087b30e161ee446788030a8218a427a8ac5042a205a7dfc131005e00b4004800505a2093c010806d1f7609b27dec5190cb63e167c288349f7712ac21b4fb98c8e07c27dbc85d10b620947dac2d913f93026307880492cb21b442f886710e635444b2860e91a321d443b863911a22d3a509cabd14263eb46ee8c0910d93eb642e85f310b53dae43a8877107e3dac42c4f9b8c72219a509c67f0fae2a7c4a0851d03a718e442f413183c6074c1e588d303c604c40e983cb1f1a)) (q (ReplayFast.packedGroup 6 0xa9c13683cb084a268c2d1856f1e42056c0128467211509b6098909108c209b2842c4210b3a0e6c30b426d8d1e2cbc3438523026242641f58fed210a09b284cc2a7134615bc845c43d1dcd1a3e59786870a4604c4347908aa12f424c62c468f88421a3c2ce508b82622cbc83a908aa1270f2c838507587a241d2845cb2f0d0e148c7f6813120e21094762859ca0eb001c19f9074965f1a1c098843d054e2cbc15d82c12126157c8455095a05e1a043ed876f18e22044515880ca1271a1c59782c1212304c4827c43d054e413a847c46700492cbe0988687165e107c68c508d8c72201a843d0871ba141e650c883c965f04c4597800707a241e2845c7fb14321d0c47d8fd2a1130f045514f2590723c9441f508793663f1c82dca571009413e4038e050ff53f1e702883c9e4b354441b4b2f965e1a1c6c7c3cb1a33148c8384bd190de20b45818868965f1a1c296852302620dac12989a31b1e3164183830d0ac215bc5978bd108ca3462773c80718e234be4078fc514dd34664058ff10fae25047e74c3581b6002a5e8c253054e3f1c23386a31a5e139a597c36b18b22cbc232843d054e41c41298bd08e8b1d1450c4bd1877e201c53788330fca05160fe8144965f0dac62c8b2f20e210941298e9b073a1a2c68c84e6965f10f41538dd104a61eac31a83bf14de3c94407823b10791a1e0988687209e029c2108c35165e3b9c43f4b2f8d0e04c48278421186a029c82d8ee1165e0fac211841f17a1420e0539081895600c282dc36b13423724004905aa09f1a1c0988ddd209e0f2c1f58ee105724204842908717ba420c136508598624212843c1bf04d92cbe0ad80310a1e2cba842c0a317a32f44005508182621a1c6ee830d06d6327c84050839fda30d40058631085200f2840c26b04d240d43cf8030a0fb13b43bc50358c0e00c2815c6f9102537761b5907d05a51a1e098868708c240d46ee80a7205537766ee8687079640d4839826ca0fb0f2c636907d059941fe086855c9bbb04c434383cb005e2ae46ee907d800e41d283bc6471a7d3776098868708c20dac64f90351dc211ac21e82a7059a41dc2b88565157a06c40db82531bba3fc41268fe30fae065c4308a9f01ba147283bc1bb037e41f44d85035a06a41da83ec4eb0aba2af283bc687079604c483b800720f30a5483a50778d0e0f2c0988ee108d611841b582cd04d241dc83c85710aca07543d586350a220364067907b849a065a4d8d06b136227667f989d8a0f341c455b860b072a289c83a4f258c721ecc494865f1e4a215a83bd073006141d649d843aa0e700b40518ab9087541c63d58634a0d7217c3bc88728d0f04c412789a1000e0f4449d868720d610ea837c02f04d941ae81a80a704da029c2329004a0c320d4702885ea0af1df4461874b0f723ff631c8a1910751a1e098836b05a6268412782a71ffa415c245843d04a641842b885651bba2af4835900b0d0e21a2835cff304a63eb27ccc7ed1f32216a830c48b1efe122c21e82531fe6196c6088998a0af04c4827c24f1342001c49d83d108753eb655e865b0f921f0c54f8915169e14647d6867e9ffb001c49d83d1206a10ea4ecc9451252196c805493b811a028c03641318262276449d90570a463fb483082c11ffa413c1e589ad044a25ca834cc1b048e092410d802506be168a830c9d920ae148c7f6893b026241a4053904d20c2419615d800aa0c341a4053893b13b2415c2918fed1da6419282bd0571ffa24ec834906b209a2764098906120db0ae4005506198da238c830506b84be24ea834c93b13b204c4833cded20bf232c005505792762764098824f1fb6371c82b905f20cb3b9c83050638aca185a830c59d0b4218bc1138438a0bf06fc43f800aa0af10cc21b862f044e168a49dc9d91276148c7f6813120ae4176053905b96c200c282cc0a70061415e4ec893b0a463fb40988ded2032002c598c3d3166200c280cc0a31fb3002c1e984349d833b4c80c82ca927724ec09889d91d823ff4136813113b23b047fe893b079622440184c6b879610cc21a8c6d1fc23f6249dc13113b23b047fe83cb005e06fc0db81b11fda30d443f8c6b0c620cdc005830f061a0fc47f08043135a122c13484b5127615c407880a10d423fa249dc1bb04a607c40fb88071276202a82ac85f10ea414e43989f510cd3b061278fdb186a00c4790843316c20e6c6e480231d8140660118ec6986b06fc5b88ec093b3276461a852320320f2c7ac82250c6941465148d50a0973c8431a4cb9839e17842d58cb8a03304c44ec9019186940ce465902d0865406680c903304be412c15d904f8016413601883931b8d412e29181dd1bf6412a7b8cf7110ed412e769901ca09307746fd4dc787a6371a80cc8cb205a4062823c871105e226c43550458c7240e2615c8290fde30ac43250438cbe114c58688389b8321c443b883f105e21ac6e088589ee721dc438883f10ea3dcc42c503b97f2202a769c35f052a0b2a6bac5e91029244648888a4986b40cc4ec852302623b4c136802f1e422ae46ba86770872022c61a806c9aeb04c479089d90a4635d41608c3500153fa6021824d032e00926bad03b09163b4c4ec82531aea157c2b588091fd240f434090418fae40fe3c18fd29fd320e44078fe9107d40f6438882f10d60b641e084f50bc229726bad03b0916) (q (ReplayFast.packedGroup 6 0x8401185690c1a2a4c0eb8b630d0d074e09881d314a218bc1e582d1049e008c2d18ec701a242da871c4a521c543268648436a0ab114c4284c5f80da3c3c1cd843694a329447d68c5f094a42a421a830f061a331262fc1d314a2389c09890e50916128488085730aea00c41878c5f0c623d0262fc0311f5a0a9c881824f006241541f891050bbe06f462f8d6f0c7544168818337219a167c0ab90c4a20716740dc85a2a203074c52890e509423eb44cc90e70af60c3c16190ef8062141c30290cd0b3e055c86283f0a1cb29447d6843318d6093a713cfad094642a42198435061e0c3412784e1013a31aa528c1d3054e43948738e2721de294287fc6311bbd294682a848b0c721ecc3d88945122a294487dcb730fed317e3d987b1128a245433e8a5190c6317c528500593420b441278021004610e46138b51000a12cc80250f78b4200bc0b350ef83a6439487385730262389c183830d0f3e43bc25690f71dc210840188b718c122dc287bc1d321ca439c2b9830f060e0c343cf8e27095a04c487782c307e243dc87d8024a1fb040c06d50fb826200c430490f983a2055c08481c0a1ef010c018860921e3433400550ef895a2684168824f004210e454990d09c4f074c87290e721e215cc72c82c3061e42fc21e905521de21a442b8e2710ed039e07380daa1eb00ac30b90bca17f10cc19e83f118d642fc879c02b0c2d43c6098893ea1df18e43d989290fa543b630481570b3d43ae033800aa1d3217c439907d10cd439e2b48b270a0e266463682cd215216747648605014a00c2872c1d3026215ec2ba830721aa438657b8507164e358425686891c92167c0da8030a1ab31c43fb49998a0e2c9c4d082d1049e008c2d18c271e1e3b1a0e9c131054e3fcc4cc83cb07a6268416882cf1fde093c010830f21c215a455e90d521c6122c25181d2a1c710dc270809d00d943567f990d4a1c30f4c1e5857521c22d3c25284a100623c8408890b6969f3fcc5a750e19fe610dc036809d09c22d3a86dcb4b100943467a080309ff33fcc31c87b3128a3fe27c8c60d021615727bdc69921ae10ca704cff3054e093c21984a3169f37444ed86390f6625147eb8f850a322d2c31388391ef6214a4ccc131054e434487089991c123d6486c80a5061e0b342b98021169d3a1e3518e8709c9266686d82a705a20b3c7f7824f00420c3c2b4843313321a8c050499989163dfc6e88f910c71074e4cc8ea50cfa1f5c54f89410a32074a86dc2a721b6438621e836b059a15a486fcabd1361436e86d8e0921a6128c1878edd0ae6183486ec6a90d25436e7f982a713420b3c127856908662af425190d59ba226c431c87b3128a402c28c8f84a1a304c4153857b061e435486890d9087a3eb463888091026205c2778778a1b338247ac90b107e1435e1ca8ab8a1ab15ec1878131054e4344869843d136213ac83850d39c123d641f884ad1fc143462ba89a105a2093c0108439184e2d3e5498b4ea19f129485750058b4240140b350cd8a1e3c3c2cf50cb8a1e056c2d150bd80ba019c85e8024a193019c0fa80d10015431e5ba8a8aa18b0094861c0430015430621990b1087142fe21a8879006642f65ee800aa177093c0188f430b4142e643489bd105942de31981f4a16b214c8528954a1673d6462d90b1814a3f825a7c6350a9207d24ddc86310e221dc5a78883137542be187830d09bd42b62198e09049d42ae12b8812a15331b4166836b0865429e12b881aa14b095c40b50a38c66043c0fa50a188d626827d6c461134138262198c6b005a2ae24b6c85f106a3e14702492d907224b4429468782da07042a4863484db40ac32f89bb158904c61368f930261088e250839c82631a1c136813106d638244b685230a5a157c2b68c5907963b84111909692db3824098836b0d0e09b464f82d1059a0f2c770830d0aca05747d690970a1e25b484fc33d20c709845b6496d8b4206fc831839b12da002a7d6c26504ce1e7c0184e0982620dac343826d1f5a148c2968e0918b1088e13281d5044618d27d6c13106d61a1c136843d054e0b44166846108d615941318abd1fe6094c4ec87d51fe23eb443b46878d0e3e4c13641b1836e06c40cb5089907621b484488729a37097c0ee8d1aa0c310ec0468488a0af0a9c4edd05720c220d44ed8838a0c3415c8308e0513b621b2835c85f10da13bc835509d928a42663cc861ea1033fcc82b851920c1414e13290809f270f44792c29914a926de0ae85a28d0f09b4098843d04a63c94230846b1dc21a1c84c90530a460b1c2b190971f26400c4db505382623c94343836b21320b342b4905294a3218c5288876a0a711ac23082531016400c829885e936f21c443a89b710ed42660988f2508d609b421e9098a0e7029c83950998796077484c909b8a4618d284cc1dd054e15d431a84eb0a0e26c27c9c86d1056219c4398a5714922c0a3cfc4ab0c0e1e7a792c13104da0dac15389a11346148c2b0856f0d0e3e4c23380251e4a425e7f6815d2123167c2d1833d0c2d3c9621e8253100e2dd431d87b1122a38147924f9393420a9c52a83bf07a610947c9908b9b4a002a7c9c2531f2641764588b2f848e1a3e3538bf28d0f098c1364223844608640cb426d82620dac34385230a5a2cbc7f6868f212e09b2347c00920ba41d2136c68f165e1a1c291813106d6) (ReplayFast.packedGroup 6 0x446253ac86910ae29d441651198cbe439e11d87f6a127416c5e84bcd854e201c21e86391f8e1ecc48f90e682af01640e9852d0a4604c41538461134615bc0ab8461107621cc40c843d1d061be20abc36b08ce0094153824d087a11847e3815702b7416c5e687c882af43b40ea819702b6347c3d581f480b3074c02c81570cee44642919093223504060078100a2372b2c1654dab805213e46d551198ac215bc403880b17f6445e5ba863b0f62245488aca690fed444e12b880ca1eb01fc1404d6f886e35bc03645f38f661ec448f89150cfa3dcc2f98869106e352c4284f7390de214c6a58838925b24b44374ca58d0232948524d6f87a610ca652c5f322112cb62d5861e84df3a94545415783a604c402c81571ee609bc59685631ade0b248678ea522220f2c31c87b1122a3b0433e848b21ea32942194d6f9da60b2c1b290cf1d4a0bbc24291111462122c1ce91010866122c0188a8b021235ba880c3d321652cb60e981310a4601640ab8f7304de424c15386a3165a37448808638965b0b2c1b28579222600c42508b2ca2272a9c08a800b03c207d2137c05902ae074c153830f061a0b1c2b0856f0d4609bc26f848b10163a9433e87d712824232888c81904ae40e2887c81b1022114c4074f6ba16e3daa886c40b09c1442e12b8818a213095c40a4f7382ae00b455c805903a604c47b983cb184d441e3dc873106013e267c48874a2031ec448a8fc31015433e8238874a16f0f0441f4fc3a16a178c7604f73805a2ae4015852d0a463dcc2b78fc300160f4c6134f738f5600b455c802b0a5a148c15390b71f86002c033843703de122c25281f71ba2190c7b987b1122a283c85a50b78d460a9c2b090cf04df09bc6e84ec194d227244084e3b894a10dc04e84e49a930cf46a44c359e1e30d20abc157216e074c29181311d81055e0ab90b700b20a9c71d4d47867a351a71dd101105621544338875075617a471d51019016400c864c2570fed055e85b81d30a4604c40ab8ec1a1262a9c760415780b21a8c85b824d03a614b4291857918be0f2c1648e3d1e0e0edc86483e921ea134c0189103085e026c012815703a2065a87ac6a3135a13940438e86a1930fc475584e8a16f01640e98523054e0c3c18682c70ade435435184df094a12843fd87ab100e2dd41e0898d007e202c2458a8b0bbe1674866842b085e409601e800a98bf3b4c1658ec10b3a168c8818021000a317c01686169ee3022c5494f079c7a129487a84349c7b0cf42508432986b167c6618c3484df18e43d9891f1ee218e43d8891504de3fc40fd82570fc109be32187b1122a3fc412b881b102209bc4074d5f998607ca68cc435087212ac55c405980b23462528c85112ea208a10ac7f90ffe29d4401405980b219dc09883d3042a29446bb90b717031a6486b843694a3074c29181311a8a29442ce842b0d3108560e983cb0c66148c09884ad1e0e2bdc86481310ade00ac1018b8082fb188c0be861c82a72ee43f2405983a614b42918131081e409401584ad1e0e15f457b8d190c660f2c1e986950d32002c2ef80bd0d524404187830d0ade0b1427081d5220e02ac05a80db004a03dc0b8819703de08d40fb805910e6357c3f9405980b21fc4433883b039e2ba414085bf0e2e1c543c189290a82380c71e40598c721ef4360805913d61f8202cc6390f7a1b043dc88cf0f661c2c49487c50cbe0d6c02c81530a82151431482e1042e085403c81a517a9054e4f587ec80f3085c10a81a502a5016603c8058a20f16640ad843700ba0092880c1d30a4604c4864ced32192168a396c3ab05b2352c39682faa1cf1fec85dcd4b0ffd3c1e256802b005a14b42918ab9086618cc1e583d30d32002c30985610a9a0b2c06d80231e0d409609890bb07964094251910121cd4416018806121da0092880c3cb11221a64877c6090061439e2518f7aa04b409409886a90d2a1a4c3048edca04b074c85d82c7079640947ac50bb826242ec25190e70c660f4c34c90ef086e3b5e1ca8ed6a1df01b4010808705960c3c18684e0a1cf42ec2518433086a3b4c187830d21cb3ef427050bb826234641e9893f216f12ac859c00b214600c2856c837137a207a7b2c63316ca3c8268ccd1903a5389e8818030998b26340418a6e98bb187c343c1cf0fd5074e0e98687079642847b24a51998642da4ccc03116c6002a343c1d321421a1c6138c6d061e0c3433789990d4e129466284349333074c8508687184e093c636830f18b612b462e468783a64284098868714a2389c4cc86770cde31ac268848b094232748608095066e31b40128313031a06440c390b30aea42b42ef8cc3027e07dc4038a8b101542ce0e990a113321a1c5288c6b0cde134464e90c1066e128487749998d0e29440e990a102620b441278999004210cc21c85751526401625090d094a31a1c0e990a1026229442b98575061e401433b8c5b0cde31ac04a86a704961a240c390ada1fe3b3a802d0a105a2093c010843308722a4c80284ab0062182485d4a518d0e074c8508131164e2664873857b18d60c1c87084b48d0f074c85090ad0d0e29447b2ca1305a1294685984d10cdd1a1e0e990a1215a1a1c2b9830f21660b441278021087228cc03646878d0e074c8508f7c8d0f074c85090ad026212ac55c843921821a1c7b28c5a8d0f409c16882cf0062))))) (q (q (q (ReplayFast.packedGroup 6 0x4c415385751106002c8458485169e42fc11180311222057c08181370381220e1e5824f07a6422c1e582d1004600841538b811e3e2af41e58883122212ac4038ff31eda374c4b648838c6623d4128822a88170f2c05582d1004625941278fef059e01642b480f5110619dc2058f7d217e0f4c317800b1f2a12847b7488381560f2c1688023059e15a407a830f12ca093c7f783d300b204c41538e3b21160f4c319862f0016220c7ca83cb169e12847c54e3b8156102e1e582d100460b3c2b480f512ca093c1e9805902624384777800a815702ac18783cb081502ae1e9800b01563fdc1e5856105960d94769852d00b204c46d28eef1c760f2c7ba4f6fa25218cc3178437073a08847b751298c6618bc2a6839b01b6088421b4eef8c6618bc5c0912916023bbc7d94ff787a6002c02c86770796158416583651da614b41e986330c5e04c46d291291efa42fc7fb84a1086e088406d854f0a9a088a894c6330c5e41dc11980db085a153434c40ab87a602ac00583cb1da601646d28f76925b1e342c149118c6618bc89445f38c720c1e3dc88cf1fa502ae1e58059058a3bf4296852300b204c4183830d0ade02ac1e9800b0c660a9c4888f6b100624b46d28dd11ed218e424585f29ed310dc795806917b924b61538f6b0c660c8c218912d045a08cc5b582350292374475286390f6624b43c684f50b112446319893f085610b46d2822d20ee08ca055c3d300160b142b7830d0c6614b42918059026202ac48884a1094a10b446e803092230c3402c8f6909bd02ae31984a309c21a64055912d1b4a10dc031802502b208ac06d823501ee44bc439886910de244431c512f900e2dd431d87b30f7a24a43608b0d13d727ac3f7512d8c66435c218912b82ca08ca894c03102063eca893c5e1143944762298838a1332af47f9885b10c21fac42e8f850bc2073c4ec9098970301a42568b8093bf075c08781c09107142c016802b00d2185411980d10ab9183e307888313bd24b643687ef03f624b24b6c96d10c143de28890e381aa07d285fc069094a10da83bc22102be2e047dd8edaa0ab20dc4328ea19d422a8a81eca4916193fde2968523204e3e5271dc52d0d46148c02c8dc709be38ec25090271f2a29527d9cff700613e564cc8f6500613b26034803097bb00c40af810f01b5023e2ce91030c2d016602c85470b2e023c850866f0cee191432386a115960b4416683cb18b643642b88565012a42fc01284b317ba33fe3d58d3e811f165c02c8cff011e159463682cd06d63c1c3258c6d00420dac0e9813103dd023e0478cff0796165c2a38ec918da0b34010802306d63e527d3cfaf1f423e9c7d94f95886610e461384b316a212d400290f714653c1e1e590c107e13b2602c85710a8e023c2cb8fdc9b1f27d4409408f80b233fc1e585971f5a100464e808f0aca1662610c11503d9023e02c8cff080232742cb8fad0796023c2cccc6d2181023e02c830d19fe100464e85971f5a04c42cc8043011e13a42708647094212940188c21001516662cb805919fe100464e8fad1812151c2cb80590ae233fc161830d1f5a0f2c0988f071c7a00c4200859920e230843188d3e99ff165c2a38059059e15c42b28fdd00b2165c167830f05a200841278fef134204c42cc81d303dd317e81e883e8b2f363c2cb4c09879643047ac8ab9005a3f823d4c64703dd165e02c856b0abe14b42918547026231644d18c5f0b2d166632380a08b2f0d942b58ed31346148c01081d30c6a074c2af84850ad60f4c7cf82ef0446415487190b28a8f016409887a90b2e157c2b28c6d059a0b3c010836b0796074c860863507e2151c2cc47a980b21a6c55d866f0ce20dac4d088b10322148c62c45978262016467f8f950b2e0f2c63682cd215200841b58ec9095a12ac8608b5100620fc451986090b3319143494597901201642b8813119fe3e5412683cb054e41dc21e8ee10b32093488c87c9153e165c60488008b2f2dc486581d5022e03c40cb87a90c6a07b42cb86470d25166621085990d3203c486b8595019a18d283bc571061e0f2c86c83f12182447431a85950a1e41dc3494f959b1e33fa2ccc4210d32435c30485991f29447601a8f4499ff04c402c82a7223a33fc83ed127106a20f483e8836a24f20247419118a13b2af47f98ea1224e114c3f9886f2016073c2f0909ca24f215c42787e911b608ec88fc1cf1c954476153813100b2055c2b5852313463b4c2968c590042074c31a83bf223a447a396c80d1036204440a872d101d447e88f83db0ff5447e3a487470e621f2488f51259d4220da88ec059026233fe67f87faa0ab192c0f74ea1a0aa21a267fc1570ffe114c40441d38c6610e46138a9282af1a7c67f405983a601640ab8523054e201c2359071087a0efc53787fa82af01640e981570ac2268c2309125223a20ac42a83ab10ea206421e825710aa3a846b5511d83a6055c02c8563087a4472892c1d302ae01642b089a308c204c435486951ce71a4c25684ab0c1a00c2697ce730df1055e0ab8059087a34bc43388750bd221cc40c91218df226045344d2f80b210f40e982a71a5e268c2309120a24717a453451218c721ecc3dc89290e62447e88c8a749a5f10f415382c71a5d44765ba863b0f6624a488c88089a5f3f1c5e6ca811a5d055e02c81d302ae363c5e6511b9252) (ReplayFast.packedGroup 6 0x30d640491190f921f0c4a089150c7219f443a4b23815604c402c836b083e2c8c1688eb121352c8e2118ee10413040c7b48cca8207078c0ac8232815702ac00383d1052a0a6410481030865082633b8439184e18d410f8d76820702ac14a829902062c8c1e8800702620a9c61a820902ae36fc6af82b90ae2159483e910f213a1fea6e9ca1d0fe5357e68c8b51004212b425582d321a619143258d5f0d2536fe0ab82a705760b042af860e8f8f410c58688528c1f40c44414209986a02ac14a82990206082459142799fe636fa104c27904120a541e882a71ba61f1c2b2848b0c1e3be464b47c780561f1a6e9c2790576122c2af8c5f16af122c396d041192d09e6104802b005e12d416083d11dd5082624582a71f2a3dbc7d98f970ae2159c70d8abd1d4a325c6e9872d1dde2d5c3ea820704121e3447582789f2f0a9c7d98f971f0615947f14fb38abe0aec7cf4f6f9f2a0b0415c8f6e9f073fcc8178c71100a20347c188109f570e6c30a4f6f854e3dbc86a4f95894212940184dbf90de20b441e88611b7e215a7c9d11d10a53dbe2b38fa69df33fcc3eb8a9f21b62002622c02118893bae20090d88f8f1f1c21c4279904a20d413c885a964702ac14a83d1164610ca715c3b72219382630f861d033e05ec7154dd1a14a44244f788cf0f7232048854b2381560a541e88007186a2c8c21c8c27201d329648a897b194a20bc43590b713792c8e61a80ab05320a541e88131184e040c59184ab094600c43548f031ba215cc15c8e089ba30a9c15d82c11ba218e43d9891f12523dcc3968feb11052c8e05582950532040c591460f903a21dc11d860e9647122c405908d16462012652cca50cf9297e52f883a9c4f18346114dbf89de178c6df4bdd90da217c2d48bdc9aff19dc15e8ef89a933e442bd4c91835e065a61acf9301552f76436885f19222d2a5a7c3c11379040e1e88c271a92389a055c0ab00b22f7408188cb086604dc8548d7f049d040e5ee8b4f020602ac02c81311796371c21c821f1dd619bc3238635186a002a795c8631f6e2fa44274eef90ca21c441488531d4a2fa44ba4eeb80b22f740558b4f179610e410f80631b8e426c7758b3305a13bae7758d7f861e35fa775cb330599374e55e860f1d4a19f43eb87d5153e24a4804900a986b03540f64bdd969e02ac02c813117ba40cc77781e31dd52f766e981e30456036452a4b4f815601645a78bdd119610cc21a8f2711ae01a40c8833d0016143c61a4bdd826201647ca901d026201647ca80ab152e2f725a7c05902622bcc82f813100b22bcc7b7901c82072d3c05580590262040c7ca8fab1e562a5c80e4fab826201645a781031f2a40745a7813100b2040c7b78f959b4a10bc71d4a978c6210bc54b4f8f8c6207d2579c1e315e53cae795835f1f173cac2178e3b1ed208cc0ae8025012a40927bac08f1edf10bc1168f6983ca002a795c4391d4308842d14e3b83c644aa081cb4f0156016409888cb086610d4793833d02ba040c71d8eaf045538ee46b806921a1040e71d81030ae938ee5a7805901563c9c0ae8131113e235c4b9460f90c621c43078876969f0164055813102063a8471d8f2b1ed22f2c21c80630ae6309c5a7857503c640147be4f6d820a07b409d80da969f122c0f182a71efe3db48048235045605640af802500620b0c2508b4e9edb1f243e18a9f1f1d3da62198435049e018c2b9830f000a3eaa795c059015634640348e3b03c63a8408181310aea3dec25590d09e3f21b4439860f10bd3bbe219843506be018c0124ebb83c63c043d44ea180b202ac2918e391c77016405590331ba72f2c80e4dc180d208ca5eec00b1703079431a41038156040c02c8aff8a0e2952529c3971413142c5044103815601640818f5900d63e040054965941e178c57f440b872e0e6c2ae4103881602ac02c82a705a20b3c1278965004615a46e38c27086603d4081800b14a627760f189dc94a712847be8b4e93bb142c7d981110061040e25589dd0c62040a4eec00b0a163ecc2a6899892db091c33b47a982b2036a205c059015604de2918a5482073abc31a40ab80b20f2c1e9840b049e422c055863302621ea41e580ab020604dc20582d100460b3c2b880f5004225941278fef07a618cc02c8131001609441168069170104de05583cb08160b3c2b882d10046008408180590262277407a83d30c6618bc09b800a88170f2c05583d300b215ac769908b015618cc098840b0f531ea4337440b8c5e02ac1e5852d18b20d940118021020615ac1778ed300b204c41538f1f12da12141e58633077e294c6e08fa11d4a415471d840b1ba601a41168233046a2f7271dc8291d76214a6e9cb81046a0efc1e58fa11b823a94319862f08163da4216823317bb052447a4b818c6618bc1168b01085a3cac7d94a538c6618bc85f822317b925b629686330c5e04de09b864704a22c0471848f58b56294c586488394ea25bc5e8440b9f9213d47508868826f1a5434984ab16ca184a081c55f0aca0b3a055c059079602ac12783d32116102c055857500b2040c1e58965049e3fbc1e981310016220c7be8485217e088c488803111ea04dc09781c0910718cc1e980ab08160164081800b0aea19dc1e5824f0c5e04c483b888301b604ec7184883820a15d2081c40b079602ac167830f12ca093c7f783d300b2)) (q (ReplayFast.packedGroup 6 0x7040e1861e842b060c0ad80ab087a0a9c10a8dbf179a43a210ac0ab06d6060c0ad82d107a2066c72c8467004a093c6e4843d054e26dc55e908082b7066c09882150a5a22a4055852d08ca056c2cb82bb03360f4423882950876001c036802d0a46023c7ef452d842a056c2cb829507a2060c0cd80ab06d604c4296815720c114b6055836b033614b40ad859707a20a5410a856d0012001c291843b011a01b4012802d0056023c0b781d520f508560ad85970576060c055843d054e29d4232821510ce20ec415885505b20eac1e08ab4842b18e43dc8731042929d60ad8183015610f41538dbf179a201a4b7cbcd1b7d056e29685230306066c055836b026225bc0ad856b18b2055c34a8ed307a21a6c830415b826202ac0ad88b11646066c081842914e92c8e3198427199529d653a82bb14f3066c21d806b1d5e426a53ac0ab0a46060c1b59049059525de41983ab103d25be2968523030602ac1b5896f209231624b7c0ab02b6151e4588465165d056e0cd80ab06d604c40ad802500c60264116863303c60794816843a82b704c405585230a8e0aec104856f030610f41538dbf02b6201a2a3c1830a463b4c4db8f7688db3f2c7d14183833602ac21e8131054e0f2c2368ee108d611844bb8a790d2a1a6432385df16462e8c2a38007052a0ae421d857700da00b40158613114600540c18185027e03dc5e0882d10d22184533896f14e92f0640088031c22446c3c04ba392ee066c055836b164629e409886950c8e3b841e58b7105723bac0358eaf03dd2dc66dc8a5494f3066c0558b2308c211ac23683cb087a0a9c53c8059000e0a5414c82b9087601b4016808f157a3e843bc8f2a94f3066c055836b1646327c230846b1dc20f2c09882a714f212147d38103061a0ae4035842900d2002c1ce81e302b200c4115810f031a070253ccee114f205744514b2387962c8a44cc48505de0e7401847099d82226210bc65f0f8624543848ec1042e20724bbc0ab08d610f409882a712ee15cc15c805921be29e677082090c62143c80a8cca92ef02ac77083cb033604c4291852d058e0b0402c8ebb202a040a104c9b70852082244cc23b10391d2e61a8f890c721ecc3d88929122a44647608876820710ec0818ccb03ca40b2316c4951781183e2af856505a5107e0c385a283372264055841f091610f409882a70336055c30788b108d61a6c3388693048e061c2ef854711460a64739863503b21d2c55e87fb14320f04316474b8ad61d2c53c87f912ee1e1c3b78a2b0ffd29e65d18851106e28ac4b58a188efb29e43b6474b9052214c43286c31071183e0cd84ad095604c444c8157015610841b5843d054e2dc43078dc905a615c42b280312206426455e8ff30a321df4461874b0f96416c83c460f815604c444c819b02ae2dc425684ab08420a9c291855f0ad600c4881860e96e3066c2559027095a2264055836b1dce2dc42b28db91c4e00c25b8c19b1dce02ac7708899095a12ac09881570846108421e82a71dd6151c15c803116e23fcc55e848b13b21da43c090930f922a7c28c88251456213a591c2c1026e01620cdc8990156108c1b58131033622c4232846b16460b4c2b88eeb21a92c8e055819b08ca22c46af8299200e11ac44c848b087a0a9c2af856d0ad6421462f8ea5164619f43eb872f0f06317c7529095185644244bb9112964702ac0cd8f7f1161066e44c80ab06d604c46528f6f200e066c1688dc905a6122400485710aca007c84281691b123e5a0cdcf6f0156329444c841f1dc2357c15c819b0ace2c8c7928f8296473dbc0558ee11abe0ae444c819b0ace3294245843d10fe228c2ef815d096712cc42c8863105e145c3fa44b39d821f543ed89290ede2c8c2598a2b105912ce32d8d2f1cc5066e7b780ab1dc2357c15c8ca5091610f415384b31f5a2af47d08faf1dde3a940cd8f2b9e56216a6afc0ab084604c46af4fad8156108443f85a102ba01627b7cca5113202ac210848b06d610f41538fad08c20a647ca82d3220615944dd8abd192e27643ea4ca5913202ac210841f06d6148c2af856d0ad63294259859d1dce0b2c7928f969dcf02ac211813105823b846afc20900b1329644c856b0abe148c0558421091610f423084a1011e317c64b87d70faa1e0c49490929923061c0e04b2390ae34bc40849d3932e325a44cc0ab1ede357c21e82a713b602ac7d9846511623dbc6af8b2305320a4c245843d02620a9c29682bb113212ac256803113a61834781855d0cd606d464849d393a6215441d88670d8620aa4e9ce051072207c41989d3106d226659182bb01563ecc2328f6f1abe122c21e8131054e3f1c773856318be329444c91109f8f22c42118eea91ab091c46a4fb39ede357c055843d054e421c15380ab087a3dbc6df8d5f21122f34055836b08ce00947bfc42302623baa7b7cd5f16460a6414980ab087a0a9c16082b908d615cc2bd848b11a23da67c88edc97bb252c42b48d19fe623447bf89b517b93bae0ee8cca9abf2c8c14c8009015610841b582a710fe228c6a391030bbe3e5401884ad1abe3bac763801f030e12240478f6905a615a47b5c43d054e3b9a7b4c6a712093bae256848b087a05744588f6b0cfa1f5c3a389411ff936fe7e388729abf2c8c05584210532440c6a38031095a21fc2ef88a3091610f4770846b02ba) (q (ReplayFast.packedGroup 6 0x7742d38899100e202403185a70d1e08d444fc9b30cb922660ee8063013208b4129889f10ce21d4439882b0bd2226244fc2cd2006202a347c2310b261a3a44cc43d059a196c42a87cb0756323a347cdc7087218cc1e8823102ca002a2c2c5930461151e7d48c96851f16142c1828f0d8d04c604781310ade433c34785db00420d8c1b7836904a2151c5ab81dd086e10cc03483d1044e3d0444c468f831206542a3c1dd0456433c1298ea5136904c62d3880b1d4a04c42ed802106c60dbc1b4880716ea2a2c24584371d0e2dd431d8a8b0f6624a47d48cc920b612ec3ff4131901604c40c48195113d089677089ac8413082441642198686371a104c81f08a6208a09dd04d119504be11283390875023e02c808f025e140429b8421027622c460d8249004a0cdc6e3908a827714040c890970412306a097c12f0a0a140c005806b0c62023c2a38f7d0cee232c12384a1094a2db44ec412f825e04ec2b790ce825f023c097863104323b7c43688670d1e1194465848b09421294543803101ee097c0fa4219811e1a3c10c812f0c5e023c23286770492091c01290ff1fca3a8c1978b6c843304bc04780590af20864347d05d1ef9086628286311d4a119433b8249048e320401287b1076a24541b88219091610bc342825313b108664658ede825f3a9404780590a6e04bc433886d09ea04ec2b780e901da20ac458866f1efa19dc124802511a2002c1e988cb1e76122c52f413b811e016429b84850af204ec7be88b103221a3a09dc75d08ca19dc124824703ae009407783b501920dc41979063136104be04780590a6e29e4076812f027622c433b81f3043207c2468c3d111a20ccc26a8cae94f3023c02c85371d4a12142bc875d14f203ac06488b11efa19dc1248b7503ae009431d83b50f620dc448a832f1c0e26c253cc53701de064453ac67717e6119435349d9846634440fa49bb843a07d24d8c1e304660704764460f83ca37622cbc1dd046110861e8860e811f165c28089b11a8e023c7f69058811f351c047833f085e10ac21083371c763e2c7ba49b18b2e14044d883d107a6422c19e84311e42059471d859f1fda185a4d8c0590b2e26c4280860f13b2422c4dd8337067a0594075859f1e4e009430b8fed1b1127660f2806b1152232c21d9097066e3a4401249bb80b2183c00549b18a0214da307c33f054a16741cc808e8b2f202c307856f0b2e26c4318862f1d4a26ec439886d1dbe22a44658253087a2c1c33f49bb8c6218bc7528edf1152094c6f349b58cfe1f5c4a090449363122c64b87d70f06250431c886710562c0c436459783ba165a4b7c3d111a310d42198063066600922cbc60f0b2e03a4825460f9d4a04c430784eb0c5e18c42828edf00d622a41198ccb045a122c0a48169046a06d4468887311ea21b2468ca8b03ee07b2454c06b1196332c116843b1dc20b3404c8361091121fe281800a8e9708ac384c0630155183e30781318262201a307c5970c1e03bc0f1875d0456333c11946cd87963b846c046a3859a0c52307c75d0322201c098889e85cb0b94005459780b214da18ac4e5062a138a098c253026114b61668f268a4718cc11944b3922a19fa166c463211d093e73b80ee842f11841f6419b99963b820c1c339006104de0118e64826332043d8891502073a9433f40ab8322094202cc15b00b2066c09880ab0d2a1a643238cee8157056c02c85650ace02ac1b5860f0796157c636819b0876040c1668db90c6a0764029846108d610f409b887f1146177c0a484b31f52085c38487d51252196c2dc902a826f159c2b2855f1f05040e0ad805901560dac30783cb0abe15945b8405982b6066c055843d02620a9c0818af700b211ac0c189da80b304c40ad819b02062bdc34c90d70c161a5475680ab087a016409b824f08c21aa2127c2a712de41aa09bc215026e268202cc13102b6066c0818af70d32435c3058ead015610f4153824f00b20b044b79088849f158410a89a3026f0f2c09b421587a204de01880690875040e0ad80ab020611ac1b5818305a615a42328f6b0156040c23588b106d610f41538137049e37242914137826202ac08188b1164604da081c19b01560dac21e81830206016400383d1052a10ec046806d013a085443f85df0a5a11843a5452d9fde0b4c72c830f0d46139a10ac43d054e415c230852c820702ac0cd8131042a0f2c7708103042a0f2c0ad819b0156060c2308ee1087a0a9c21d806b0b2e0a6465a4597936e14b64d886290c4e41ac4dd88d11f0e1b34542886e85a32a7c3b54215830602ac1b5819b087a0a9c1278dc905a20f4472c8dbf08ce00944db906b1fe626d20c1c19b015604c429683cb1dc20b0402c8183020710a408141838a5a0b0402c83cb14f1056e0cd8131042a165c45482150b2e060c055836b02b60b4c2b8846521aa060c055836b02b60b441e88dc914a9165e0c1852da09e02aa291c9b713b50856055836b0306056c16883d1033604c410a852302ae3962291c523030602ac1b5815b05a608542b882d107a20024003830f1fde093c0cd81311cb210ec233806d0056027408b84e70c8e07ca291c18301560dac0ad82d3042a15c416883d11fde37241278c9f033610f409882a71cb210ec2338069004a26dc242839d006205542428ff3157a26ec4ec8ea51f321e043cc854101ee) (ReplayFast.packedGroup 6 0x9b42198fa9864618e43d989291f4e197411d88149f4f24a43c6865d16a62b12136c43d04d93e8e7d085d500b215cc01686a907df0f2c230892107fe3f841f74fa1811e0cf4303802d1f463e947d087c09f4b00841b78d6e9f470cf404786070b3a3e863178891087a18e43d989290fa620227ccc461156d3e5e1338f93801622a61e988a89f1702740184f83961e26b27bfc36108753df64d68d0d01463f827bac50502dd3dbe2808fed1dd7167c6b985369bbb0cf47754c6b9bba31aa7b5c1db11413ca60ee8ed89abf357c412419b8846066a72ec007068538b67c9886e9abf216c5a78834996720dc533881e84db26cc13645b184da443c7c28f930b6237c261ac26516d6002a588c7b3125228c66f887f693ff31ac4f3c3cb086a3f841fa47a787a21e9a4e9c063119126564678a770bda38440ce861e8f1f26543c7408f811e202a189d0c11a19023e04783131001237e7c3867c86270c4c403475f912611c41fcc8af0ce50c4e401875f07f2274c1898ea511bd1d061f887411ce5252660e83f091bf13b446f4741983a3d62189c08f0aea15cc3af83f90b4e0464449807309da2fec18987ff0c7227fc3d987b9128a29dc467861f179e25640bc8e19197d0c4e17a84b90e821fec1ff82170626252443d474189da18e44ff87b30f72251453b88cf1cba187c30e895f056605e41bb874093a7169c207843d08d622c423285cf10063a943ff88050ff618e43d987b90f6225143c68b1114ee233c48a85b31b4e187c4af8c971c5a0cac0cf873719650fe60478a31157a0fe44018ea511bf20142d489ff0c7203743d987b913ce1e34467862f0c660f441e988eb12b2002c0a488de87f328c40478abd0ebe15d423289d31d4a046431c87b30f721ec4467891512be0fe44ac4a319006023c2b9857502321d7c02c8f6b18690fe61fc8a30986b357c61a8f7c9abf3df427682170c721ecc3dc87b1119e245433b8efb0bd225645348fc51abe3ca27b5c75f011e15d408c84ed08ca18e43dc88cf0f6224543d986a71e6617a44ac895f07f243ea7b3c35d07720e3c2ce43f987060fe47944f3782ba183a799c46f1df619c24e9cfa513a5279e3d987b10f1a24546d38a0f0646279a09fc105027d3cae237866e929317a43d987b9128a29dc467861d073e13b42f4815b129130d61da8c349dd71dc46a8475f9dd6202a00ec01d0ebe117a5d9c3d107a62eca794c67f0eae069c792c0c71b593bbe0b280da9dd7023c401880113ea2022773c9f510793b1e1558d668f53078c3d44ec183c608c2688c1b704592f066888bc09d7705541154e899eb23432743ca27170139de4cb8a689c3f077c70f4e7387960fb2732cbdb0f91398e770822508660cdc43c8d0c9c0f00242868f369bb30f2c6ea4dd18a1a0cfc3b84dc983ca00f26dfc62f084a26da6c0c069199608925b5c50f03c62daa454c1e5115130ae12c8c2a9abf17ec170853e9aa33b847944d4786ee14fa652cca516323d9a652c22d0456018c65247a78a1a1e9a688c0fb0bfa3842677c83d056636fc667c35b0a3132960ae8024993f22c47934c9584b219fa61ac33706e128be1ac865a842f0f2c1ff821682b70a9c517815a9857380c36a4bcd8bee2f0607c8cda94eb02747de4a6194d2073c74487d888430ddc44b408f811e202a098c2a91711023e403868f026229842e385010a6e10840478a7501d203b476388b1066e306c012808b132e2fec33e848b1fb129d6347813114c2171c2808537011e171c280875d0b3e177c88b4a6194c2023c40c8ea504ae29a43ec87dd14ee1b0453a856f207129d609887f1039e187c2d38a75046a2e8e0fc827a972b29a44074b6d90a62ed430e4a6196da15bc81f87d716da023c08190a5221213d42b791131d4a29825b6c08f026215e45b685a71d4a32043dc87b114ee245430f8a69039e1f825b6c2f51d4a2dd453a88051902431c11a87b90f621ef453b88cf122a1b040818a691ba244240d387e109ea14fc0e78a7b0706187c14083550d5a12fc64a4b0f879631a248dc02d094a2afa047c131011e24bc124847100c6171c48d856f03ba08b41299039132e040c5878c96923704c4047892f0492018c2e38ea50b4e246c433886d09ea0774118822d0292094c2c18d510f221f6248dcea503ba08b45ba825312352c3e2458253161e10d2098c13110152d5e22e845b13852cbe21d808d19bd04c60988806950b40f45814a5f84763cca48cc5e9214e19fa12dcdef07061e6c3c189fc826304c448c856f0fee31c464187fb101242343d987b114be0f04494825b1272305c3568b95047d234668f88d1021e424248cc63914be04c42bc8a850f62245448c8ab597f619f248cc1190cf6200c48c87f8950b04644068639102a29e62f487b90f62233c48a867f0cfa0b644ba849d0a8a13e40d38dac9233127448c4a5f8f6224545fd867e93b308947708c68936b203440a889b102d246616c87b9119e24644ba854504b636aa468c0d11a3d22663f78fb50fc51a3e294815a8263023c2d3813119be172c03181dd113215bc468868f046a2764433887510e626d43f849d999021ecc49489d90cba21da4ecc7b914ee1ecc494865d10d21fcc0e785e90c3d2346031843d01320b34116825311a23f3a4dac1cf19e9234640587b1122a1ecc494865b10063ea42f486849133)))) (q (q (ReplayFast.packedGroup 6 0x11c406788a3805a001c19c806d0875033e1368209011e1a4433588b10f5618d428880d9019e065c0e186390f7a1b040fe869904a617de13f80b30ffd09b6104808f04da15d42e385f708ca35a22fbc20904da15d42e38501011e1a3c29b875d0b46228c594857906ba17dc1e58fe49ed7306c21a8191011600922fbc20904da15d428085c70d1e14dc3ae88a320e109b6104826d0d1e171c2808fb50a6e22c470380e91836092c0458fd884db0824047857304da1a7423283151a06181c3048f8b086e16346b4426d811e082413685f71ed618cc7bac6071eea224c2c6843700ba022c868868b0ce53dd6337868b1bbd3dae1e983d1116210942e790cb001517de13685f71bda10cc2ca90708bef023c13686070bee300674d86948bef09b47d782090c721ee4467808f0d1622c42e780590bbe43fc31a81df03c2200c005853f05aa1e9a136c08f041209b42fb8c010d31333e1ab8cce98033dac129862f04d209ac7ba85a711261fdc7bb80730c721ef436087b3123e25141df8fb30c52076c3ff88010ff6146c28c8b7d1a4a30027d9c3bf0eae3ebe40084ed10053dde0fb8bb29eeb19dc2cf8b291e1e061c0b34f6b8c5e22c421287708d47200440180e311f117de04782090c721ef436087b304da1a642fb88911d3517de129891f087a22c43fb81fd02e2200440187ff0ff613b41e08a1900f63b945be842185563daa136c3cb08d610d44ff8ded0866017419b88932179082610484b90d4609b42bc82f51eea21a43f9886f0bc213d40fd81cf0c761ee453b88cf14f6187c51c85f706aa10827bac26d0d461fdc64087b312523aa46f84e299f1e18d429b81df1526007c0774ddb87320e54152800a97a700b4015861284db09b4351856f1eed1a8e0478f750c12082413685011bb615e4714868f00622f4c3518f6f99be16342338f6e8d470f441e9800b0c12140429b8d7301d6168c19b8431004a02d4351868b01512f4e28086351dd6172c5e9818511461eaa7d1c25317213dd6047820904da14046ed85791c523eca588cb11190138a6303833d0dea0b347d74b298c0e2ca26edc26d0ade0824280868f011e3ed41668ded1c52376c434882d0c720b643dc88cf1f66177c3048545006203dc775863307a6002c07480db0b1e14da775c2cd144a10ca6edc08f041209b4280868f1f6a0b346f68e291bb60f4c77586090062002c074853719be16347b7c05d086d3bae047826d0d1e3bac34c4ddb811e0824136868f1f6a15bc1668ddb1c5210cc21a8337076e0094043910c9dd718e43d989291ede169c5184e298d1e00bc3038e290b4e2024731cb110c71376e3478c831cc615e2104cf75011e08243548fac9a0f1e34494905b179b10f48928e2d086616ac7754209841215e47d18f750bbe09b4347802d071e0e647f1868f13ce18e43d987b91252233c68388690fe621bc51c84f51799341e21e905a84133e8c136856f04123dd47d18ddb0c2606cc0de802b04da15bc34789e7087a3b840768ff710d2215c4168bd107560b643c388cf0e661ee417f8643001a341a7fbc6391fdf1ecc7f5c92920b5376e136856f1f46376c104c6390f661ee449488cf17a2082482d4ddb9eea0e54016826d0ade1a3c1e5843b1fc2376a7f2c2f31fc710247884fa39fc609b47d1856f1eea023c30486070d1e00c4280826b165e18cc1e883d305e6002c204801306320ee42e48537019207d2597c5010c6a1eac6f68137165d3f3e7e790709fc709b43478fd79f9e0f2c28090709f9f0f2c59785cb17a63f1e0c288a29f47023c136868f0af23dd4304860705e21e9c018826b1f452cbe19f8ded165e381a731c3cb1cc63ed60768bd29eeb2adc0474eeb86462d4a104c209224a2c0c7164e298a023baa677d0cd220a002a5a9c4f516a51bd619e877087df2f4c29b8f75032d09b604785750ae604641368e2907de3ed4434886109da1a4431c87b30f7225143c68cef0de93ed6047857304da38a47da8fad005a181c1ca8ff30c721ecc494865b087a0c547dd8fbd810e35ba7dac08f04da1a421f7c461124242bc18a809d07dd38a613685750232023c714886910c2215c31c87b30f7225143c68a77156e177c5e786f59f5a218427688cf0bbe384420783730c0e3fcc4378fd7132a38642c080ff0dea0caa7d6c695037e3b0a7d0c33d0f8138a6136808f0d2a1a440df8e290c721ecc76289290b6138a6047826d0d2a1a440df8ec30796181c1ca8ff31c5210ca136c26d10113a667a58e9884db023c354826d0aea3eb47d08ff30c722af47d687b312523e9c82d8323087a10cc3198fb31c9a184c01590d09f673d2c74c86989f5b216c40a85b91f5326cc6f84fa1811e15d47d0868b0c721ecc3dc89451252233c7d4902b087a37b47d14fa98bbe13b40ad853f05aa1e9c7d1c7ab1bbd3e86047826d1d361a62463c3d122010a2614482850a7d09b62ba8119081e0dcc7d08abd1fe63e8c46385df0c721ecc3dc89450f1a233c136886910c221bc7eb88a511d626546778da70656031407f86f58dea1cea136c5751f42023c46383950d1600bc016826d1f5a40446b7862f0c66007c0b58f6c918f023c2b986a907663e847f98abd118e09b47d48faf876600b41ce8fbb1ade0c2404384e0918f21a4430886f0c7217843d987b90f1a233c6d38a390646231a7d6cff3157a) (ReplayFast.packedGroup 6 0x10ec1e890a118a2192c18c4c51813a033c00e8aaf0bbe1a6c1f786951c9a0e54521846f15e22af44018c5118d72004632c5a910092bc65198af098a324ec21d8cdd01ee15043c1879b1f1d2fa63038e9a965726841e888a295e3001c1e98fe50875290e34d86950cde2b845214ae9832619c200ec0cf013a007457486a108ca2814292866f0b8e24bc577c08b01222afc21b838909c92ba6067801d158f15b42b5831595e240bc2f48c710fc2203440882d9092a0eac0e78c7d0f2e188a00ec0cf013a0c541008aef019e0c542b8801d15d2216a00ec0cf062a15c4401809d0cae103c40585e91656007456387f8803b00744114b2b90662fa46594315819e02742bb90d50d4211945028315194619ba578cc7110292bbe350846517662b72574c82510c642ac41a884f078225fa563c49518a1290e7ed8d6e93ff16a459547859c421f2a04ec09d100514865f6851882b71ffc3fc8fd3158e201204ec809019e0274347815b0ada3f5c6c8893082b7033c04e815b0ada1484404869f0d22177c3c28930927b2bc46dd49318fee1f7c79a88048f0b1a7c1f745219012033c04e856d06190fbe34a86911c9e3b12186c7f70fbe1fec3ff823b08a6073c37c8c650f9d056e067809d0ad61a3c0ad83cb12f20fbc7cf415b9012033c04e856b0ada1fec1e087f710162fec3ef87f92246095c742912105b21f5c3c285c10b7e11743c186d91bea1b2a04ec8091002033c6c785210ae202747ee87f7019e16e4276857108060f2c6f887c90f962a7c53b815b07e61f7c50e85df1b221a6413589311d3502762308217061a33cc490809d13fd14864048801019e363c63f85210aed24c67f089308a4308042dc8ae9127a203440883ab0a42290c53345218796177c2f086910d32205c322826904d600c4635833d0a4124f62dc8df10f922a7c49e80dd0f9629dc3c1872f0b7213b43ff87f9075627c416c82ff0386150c0068aee98ff033c6c78c7f10c220b443b84ed05b2257c3c08be9128a215c0ad897898ff363c0678ae91cbe20944318f871fb2213c4e48be918fe1f5a72fc9f510152ba61e5846112f227fc6368c2695231fdc11d85b909da37c457487c9153e1e0c49e854102361f7a524c5df1f4620042ef8a490b722a44736880c9b1f202440087fb0fee16e42768df10f921f2c54f8519055626543c184ed0ea20f0436c81db0d5e24044434a918b7237c43e48a9f1cbd068e6c78a91106a209443183c1034532b665688088427084c4314f8b9f1621827fec5e910ed3f662f488629f9f00b48794fa390c220f400e882c9f1720b443b85e90039398673088009f0b0dbc2ee4f6d8f4e228c1784f2b97a61a62725cea50bc221c2714c6a50ca125e61e5846108020fb200ec3c10562299c4bc87810b7a16ec00e4213907e20bc158901283470b6453185e9102642ac11d8e8514d244843c285c10b7e1f5c3ea845d0f061c2c4e185450346084a524c5b9101e32cc5248df0952316e44fa883f152220ba6ddca5f0fc9363e6c7881c952336ec5484b0790ba213c7c28b0713ed276e064800a92ff0b644bf401d923e0f6c00e83de91cb23946f8452b879611ac56e45258ba23caa00ec0830039148629283f287df14047e7426d83b6336a073c10501ce3c6478542099bda43ac21a40cf819e201a0b5c1c70bda392a067c209011e09b435180cf0d1e0fbc31785211e42199c45885df07a218cc31c87b914ee3f540108fe5086e022c5f986770d16169c2958f6502d63db47c746678ba603ac29b4521811e0fbc34c82530d22082413686a3019e1a3c31c87b90f7a29dc36089db0a423e2c2d387df1006449c402452187a60f4431788b10cce14dc075800a841f083c77243ef84da14845e9808f07de10cc1ca8cc304121a8c0678add0d1610d44ed868f0bbe32043dc8a771c52169c7c7ca1d0fbd14967f0843a87df023c104826d0d46033c347852117a6229c4ed8b7507de18d40ec8805100613d47ec43ef93b6023c104826d0d46033c34785211162174c64087bd0d8214941f781bf037a3e3a1f7c7df0a0a075408b83ef1f1e08d47d145f7839e17da7f2c39506853f5649786770a6e29f60c8824a8a43276c1048a7d011e09b435180cf08663ddc7da86990306094c3d588d30c6a34fc0fb86430f7a1b042908f8b8cee08d45c887de93b7023c104826d0d46276c0674e798166214a549c8151faa203253ec20904da023c35180cf0d1e276c45885d308e23ddc7da86910062075433588a307de1eac53e49db8ade17ca453c46b13cd1a8e34e84651a062f4c35183d3140a1a546bb89db1c991a8e232869d15b9033e2ba826d0412023c06783d307a218cc31786a30bbe229a4edc395086d229e31c87b30f1a2014400800b11d6385c08288a68d470f2c35186390f661e347f2843706463e2a351c119087a22c40b889db1b221a8a067c26d019e2f4c2ba82091cf210d421983951c9a184c7a08f711fc62a4a73cc0cf0bbe15d408c826d041210f423588b102e2276c351c6390f72233c3d98945100a200440187fb1c220aac70b85a9017e39e435140cf84da082404780cf086a3f967bb8a331aee01b47f1cae10ced033e104808f019e199c34840cf811e3ed40674fd99dca1fea7dac2690d31033e04780cf1f673ddc0184f8b900220146c88da69eef09ac34c40cf8412)) (q (ReplayFast.packedGroup 6 0x33c25184a1094a122c40187fb0062202c0cc8257158e18a427a84f91f5e20146e4880917f608ec6978e750d06170422d845d0faa270c38586ff18cd2b1e06784a31016129425080310332200c24587fb078243ec3eb87510db209b41fe499388a6247c49489931a95027604e8806930f22c421a497f84d607ba2c4cbfb1391027640187f70b1213d44bf87fb013a3ebc4028ac7130e1f1a4bfc0cf091612ac25684f509d61fec3ff8faf100a00c40cc897f10121a6c6e2497f89f2189c11d84530cbe354c3e4458990061fdc3fd80cf0b12122c4bf880b0ffe1f7c12b8ba721f525fe2c480cf200e2b241008e1f0782122c40587ff04ae43ec4bf87d70fb61fe43a8876f0ae20ff416a80b303e607bc26380f70c6207841cf8ecb0016200415d831b025a14d22c4c0cf0b120f0424584ab095a1a6c3ff80311c9e36444028d931c421f7c0e78a5d05c20b7c71a8bf3046a1d8c38b87831712229271ac8010b5217841e08a5d143a0b7c3cd87a1153e1dbc2d9851b08aa359a2c4c809019e12b4255848b07821ffc018823b08a6066432f85890f92076c6a9c7511aa538866d482011beb1a3479f8030813b202c3ff880908a602726e4c4650d42171c3374dc58b8e18247f686929b77178441c4da98ae236a26dac369077136863ea8a689b3b17a47424d078796341a11fcc17047d29862f18a609b1f171c8344071800a01c26bec1fb1b41329e3508ca69967029c6594d7383c239124d2cf5713492be63188af88bef07fc2fb4d07a1b20fb2679c06b1b9128561e08a1482b714ec0ad40719dda01c2671c49d1b69329e2008ca692fb0b844be4b0f88d62c3a66ec50b1f9932ce0158f46995b12947b742e59e420b92604c3eb1811328e053901898ff00247aa4bad934a2eb261ac6091869314629d8e4a987b41d46f64be9814e414a5f3c4ff1d4d199e282866697b7128c6814bcd88d639ca597c62f1ec92cae1cb82ec869700bc75b432b86960caa10fc21f1ee12bc614a8d7c95df06546ce40fd8d92270c44380fd0d550ade63182b6952305e40c089d5097e1892547c5c717cd03f62f680fd0a81290e2f68d330a811a3e2f588868bfb09642fe86848b13338c88c40cf803a033c2c4868f0d421194502866f1596224c04580910c9a10dc272840512770cf41db468f8d1e24ec00e8a428f8f14042e385310f8e14ca521c4070ca6080418a493b819e162400e893b130f14042e38531058a3d9c2e385010a620b1466c8533057630dc4ed8f450c6a337478e82010c921d7418f85d70732334249dca8f0d1e200c40090d504021fdc2f484ed0ff61ffc24a825712763b2c0ec89868fa318bc1e888f28b131fdc52180cf0d422a3c34787fb0fa216244018a0189ea20122c4cea504ae3fc43ea87d7100616241008c708b131e343a883c118e21b645d987ff03b62014219849506460ff45008588951f1a3c4054a49949219dc045824a94930d8c2ec47d18d1e033c52186a1087a202c75287ff222a12543e8493b927629a2521c68f019e0074521864f04024352521c465140a19bc0ca8acb15de092a500c14d19b51a3e067869b07de033c34d8695155e09ac478801d0c9e3c74100864d0d463934203838f06360a9c500868f087a1a6c34a82530ff61ffc3ef8d6d1d021c5a500caaf072a290c2388b2a92630d8c29844f789ee38d2186c36b0a61033e067880885230eb431140cf8fee0c3400e80cf1262140461b88030ff6202c2f483c114d23a1489087d70b4e16fc2e0843d08ba14c429989c31bda0a9c00580bd01961aac2d182df09ee0c8c14849319016364440285ab1d090c36186869f003a193c10081570d222fa42ef893092c33b4c61e430d861a202247ac3ab151d0c3618688028cab101c329430d803a1954203865304020c323e3ced30f23440c6b985a28cab195400e87f718e21a946d446558fee033c00e823b0ff61e4431783bf07a60f443e3865513b6337478e83ef0c92011c162852f1ece2ca46e246558a6a0a9c32a84530ffd1f1e00e87c70f921d1c85d82a70a6a14c40c985db06c60dbc7d28fdb1e551e46597823b1a0e1f1c3b487c90f961d1c3c88bcd0ffe20146c880b3140213d447a814d029613240208b688cab258488c41a3812602a2067c8091002200c32a80cf14921a7c0d14a498346033c25c840f14921a4232ac803019e101432a869f1959195600e8655040232b434885df15212b7616a839f062d033e40487ff10063ebc3fd845322321f243c187510e8e033c3fb862b0476076c4008d4b02d62404556c2ab1111033e22980ce92772f6c3eb466d90ae213c42889f510b1039e7738834813b027440440cf9cca446204ec4951a5d0076067809d003a0f2c55d846b0c8a0fc44d683ed011201644498c08803b0274067801d01ce1a3c232866c8d1f1a6c2928bf30d2a2abc56e866f07a2171c4978fe51c9a022c7dd466d819e039c2b5801d013a1a6c5f9856d0d1e2abc2ef88b10cda064429b84eb10061f7c3fc8aad0ffd039e00e8c51019e027434d8aaf01ce2b7433786730c662b2c0ca8f750bb1039e067809d0d361a541358aaf037e11bc4588c7f1c9a2bc41ca893b087618bc31980e71e4131fe0df903498fb200c3fd88010ef61fe2628c01d013a033c557869b0aee1a5413588f100260fbc7268395071e290c2378af11276) (q (ReplayFast.packedGroup 6 0x1340738dbf880a339a647c77d1c95317e83282e498770b341a18c3a92cf07944b3452588ca149261dc15f044230ea384cafb0d01148e0aa852308690506015802f0372330c119822b0e1205025aac009177d0556465815f02aa25bc005472d9152231c43f40e7809a117402680e709421cb421182cd03ba418c66548ab8a02057466f85a28e5b039c24588ab0e5904760ee8201023a25340f748ab83ba013407384a10dfe418c4558a970a1e4072396c72d18bd149635085250ce522ae02680e7094a12840ee8a55186e1bfc7b84223832622ac29842139eb61602073c40f009a12e47a28b5501ce3d9c7a38dbf090a3fcc1098e6107a20f4c0058e6d191e10c42138222991f07747ba823284470f4417783d31d4a077421b80632166088c1cf83b1004a056411582352012323c3e54e619b7e01347a28b5504263984736c2531edd398652a8dbf16aa3a1c0268f450426077420784b901ce3d9c73090e3001539867528ff3054610cc21e865b0f921f2c3c18a771b8a28747db89f50fd936fe0ee840f009a12e47a28b5501ce3d9c37f8d9f0c5e0f4c00581651b7e094c831833d211616942d385df1cc221ac4178e6d10c5398633f87d7153e39826dfc3d3001638ec57980630862392c8454d9f83ba1bfc617800b00d622a484f843a96ab01346cf82cd08c607745aa862f07a2109c790815901d608c45778c5896ab3e2c129804d1e8a36fc71c8a5509d6140c005806b08760c8c820810310d620bc4388877206e2d547ad8b029f1701346cf82cd1e8a22a4591887e9b3f36fc6cf825310163dbe75290410cfd367e7b78dbf090a3d1c1e882ef0c66232c0268f8b00c610c479090b304460ec401282cb02b203ac11581951b3d3e2e31982331e423dd60af8d529edf232c43fce3910fe29526dfc04d1e8a14047b78467059a337c6df89b7212e38e419f8f929edf232c6f68f6f1eea018c2188cdf21153dd67b78ded11963d1c21b833d1ee3418c8594f6f9bda232c71c800a832714d40c985309ecf3e2c4344f659eaa01a44548e3b00153d56015802d04293d1e034802b04c2354a7a2c6a108ca28146ca82491df60da446c84e5217e02da79ac021003e1772799c1bd0b493cae1b785da9c73141471c4d119a2208c2617c1e3185d0d9618f831d06ca0ee2776c84f104632244294ee7901a34a43f04ce78402339a762c169045d3ade04b804895db08045764e6b887639ac21a4e7990a639e45da84c6929f213c42e882501660eac4a74ea788660e7423783bc9d033a044324e8590a620a428b87ee9caf077412f8e5693fb41444fe4e818fda39ce2d48a1c9ccb19dc1b88efa929f131c4a78af4857f14c433b82bf1df5397e23888b1125e03b429948d1832203d2144c16511a236942cf8289067a06fc30b4e53832603d2725c19504a11d7e3af8d949c6b03044db4d4b867a30ee790843893d739e44f54ba795ce28725c3c835107e20e44ff87e494b327fc3f449cf9d4a1a124e4ce210061039e07388368f4712b47cb477d8042007c2ed47138a6e016429940c1885208ba026c8030182013438985e10c6e02742ef88050a0207741318c37174d1c4e02685fd97f6202a026c04d0ffd12ee6658168809b18dc04e80c10bfa1e8c25d804d0f921e6c3fd87df10122874229905b0b4e140461a8b291c6917f602687d71392202a25dc7fb009a1f240608637013a12ec3d1880908a61c4c82d44bb809a1f5c0608637013a202c73f871310090f7e1008b38851307740f6417d978e12ec0be404d8ff6030431b809d0512202c3ff8513139e1f7c3c180f9039e1d441e0849507fa0b7c17089bd0dee1d1c05981f90efa2e245c38127009a0f7a144c7fb018218dc04e87470f4620243ff8d4b08a61e0c3978513051217f43ef80f901662964555c2d915552966355871f170e0adc1d48a590f4117f63c182011c6217f407b8c3a939f1e0c2fe84eb139d2f0625682670d292ece419881f158736344f8477d87521df461249cf939e047252ec45908ae36323d1c69b17e614962928efa8e2714042fec20117662952060c637013a030440187fb0ffe20047d7880b07822fec24a8a5d0e261dac22a85fc8e271e0c4ac80f7023a2f043ef40af815e131213bc7d70f361dac13b84c68dbf16f436a42778d0a09dc311411d83ba1b4a060c0c10c6e027434d8d950b4e1d7c55e811d10ba216c42785e11b86209472587eb143a1e6c3c1811f9586150208ec0c10c6e027434d8d950ebe2af42d38657040a20146c888030ff61ffc72987df1f1e073c3cd87a3153e1b7c3c186c10a3616cc3898e11023e04743b18bf70d69394e4018d911cda36a43fc4ac381ee2b0a513ca27186d392e34d8da89c8b071c30f4d959e6619ba060c637013a200c3fd87ff100220244fa880b018230d46ca8e359c6a00c2060c8051b22030271ac2671c6934767fa8e35006230d661a81e500d6347271ac0691c76388601584ad1f2e085619f8214986b18240b18c350a1a0cfc2d24d958956351419e860711da3c84808843b026e3e1411385a08bfb13b41e08a5d05c21dac3cd87d71b2a17f4637c6ad18de270a6fdc1371f09371610081ee9aa707740f78e5303e9319e0f781f50402045a5d3cb6b0dfe002a563c6810cfa094c2ef8b6a8dff14346fd445d88ba1fda341c4050f25039e073883e88bb) (ReplayFast.packedGroup 6 0x122167c0a11e8a0134790845d0a5a007c16780499eaa002c0248cf2859f29d445482cf0016172c19f80310c0a1f023a4c06b1406232a259cb35157e04be0108b3281430134498802f025e18bc284850b0a0e002c03588cb08760d8405082d3826e12240b480990c1d0286498812f0c5e01342858509001601ac21d8391072a0d7427f88cb13420d8421e85070c6200bc0508efb0c1e2c546ca803d0a923ee201ec2530ab6043401e8ed1007e202c5c383c1170e0f743a18749122a230c16984b317be0ac463290da896712cc3a14a59867a2e024c5c1e31f1a013213ccff31c3609e432d87c3122a19fc4c58680825f2be409789310142094c026811302aa03042b3855f0aca2cbc1df8b811fe6386c5c38279160e31fc716845314b131fe32d87c90f861d1c48a83db05620b4a5c0c60311d92cbe0f18433087604dc1138e0e95f30284097804d03c618d449881130182055457c821d084e3ee43394af9886e078c23788b11df6222e0ac8230825f02844988f21111618d4097800a94073dfc5014a758e5a253447885569263418c05048e9837e1852445c3d31701148e1748ed085cb0bac44542d3904627dc4144155872a0e4450440a1809a028431885090a16002c03588a91196332c45840a182aa00bc01680a1009a0b4c2b282e913360e3c291893111520b9400488e913423b42172cf211cb20b92498c9310a450b4e0aa80a1009a148c53a82d31152386c13c8b0715f20bac0058eb11f1a109c59a822c95f30284169804d14ea386c13c8ff3087a196c3e58a77115200bc0168af907a2060c72c82a495f33ac40058635084e08b41198235029203442ae85df1de22db2169c04d005e00b423788b105a62c8c31a81e303ca3ac46ed82eb03063a9a53acb2714ea37ea4c5c4951221148e0aa88d70a451ea608987a891af00bc01683d1030610ca3a5c1130181148e4658e8b0099055602688d7115232dc46b88a9014201340aa8dfb0a46159416783bb05ce3ac4005863518fe109c68986148a47028446b81551bf622a4291874b20920bb23a5c04d20923ac4005863515f2109c46e86148a470134167cf6519f600c20aac8d71152013464f82cf0aca0eec1738eb1001618d463f8615165e148c0aa874a877715642aa81bd0c290b3e16782ed05360f4421942cf8776235c0508c9f0baa22a4824804d1d62002c167863515f218542918155165e018c218822b06e2262a64fc8a9009a3d946f6800b18bf2dac5f5c6050061235e02688d70a0e2fac2378a03196d2fae02688cb196d235e49888d692df178c41c491197d6216246bc96f0142013446588d718be1594488863307a2002c63f861502aa2cbc115824701e931fe2ab811101a237040184c5f809a235c465896f01420eec52a863307a20bb4167800b15f218542918b2f0862394c7324af98aba26640688dc094eb11bc77d88b108e2224c0ae8e3492df25bc02649118c6a10cc21a89111d61235e46b8633194a173419b86771d4210da46bc635193e235c4fec5cf0ced25be1008b3692c320d44318f871899244614d80690e5b15646618554814301342af84ff01421a94454872d018224440898c5e8e5b013405086a5122222a42af84ff0e5a36640158f650c292446026840712111f461e8800920650afe27f82ed122223ca050c04d0abe13fc050802d005e03043af82bf05d23bfc1c787d112623b4446582c518be3bec58047d189fe397c083900c857f13fc49882be8ebf0e541c88554857f232c21983d113b61f42060c55707321562050c04d0abe13fc05089610182157c27f82bf1162064c59182bb1d6218d215fc68300c624bc29880cf0ced03063af85c7151e0afc335875d0182168a4b0c4ff1cbe0afc341806900c600c449780e70a6238e481942bf8b8e306c29880cf858a3bea050c04d0abe13fc0508961019e0afa4b0c04d09fe24c66d788b0857f13fc465868300c624bc2998531057e3efc488c9db0ab11a0e21b8abf06be24c2067c5c7151e258429840a1809a157c27f8c7f1cbe232c005896f0ba60afa026c0a1009a128c067826302ad14be1008e5688bb008c2318f2681430134050845c8a4b13d42c1428986660dc2073c02b005e3c84074891081431494129804d01ce1014130825f19ce0284297803109420a2457c880a8513098412f803103ba094c37f8d9f067a0a2431783d31e4207a484581651ca6036a297c04d01ce02842028ce70026149412f826104a615ac34181e90a5e27f4405801302061f544948ea90cb610f401884a107660c7c270839114ea10da4fec86910ee21bc01883b3063e0b544fe452f83ba14044b986ff186e011c280803100160cf40b280db0a5e369257ccff31d4a2be2144cd9f067a18bc79088ed0512177c2d3880b15f319fc43fc7d914ee3e3a292c525009a039c43f80a11cc2202c7528e611fe600ac01781dd118e07d452a80f7036a2be2730c02b005e07740b186ff046601ac8598c2f0015028620286a108ca19cc1248efb076a028257cc80915f2200a43fc40519ce077443f8f47006212841d98d5303ea018c53a81171602094427080d51b5f2c8c52a487f9f2a3d12292c04d01ce10142b585251cc2004c326887f005e00ac6d784d50e5921fe02680e70a4a3d1c43f901f115121fe7a3840510fe354c4638a75084e10b41d984e09cc3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf23c9c4030f2615ac1638f1d1c8e2d8a3cfc15b080606fc34d83cb18be0a9c15c8c7f18120fc421e8809157a1e7a63fc26314aa077487b4c5f944e056c20183cb167930ee00e88bd14aa38c406a8d3c82b7056c0df869b10110bc661d8c5e82b70bc40ad8501186e0f2c61881bf18fe1a245a1800a98ff06fc1e58501186e30c434d89c918ca3f5a178c15b037e1a7c178820118fe122c3ff88010ff2145c3ef4c7f837e0f2c618820101e219242cd82a7215237b421e89499f5e1e7e3bc88008b3725241e581bf0d36272412683f3167a307461b843b0b2a16442cd8699032e09a40ea42f182b60f2c61881bf0d361e7c255868918760bc463f8b3b19fd31fe3d38cfe8f3f056c0df83cb0d36272463f86530f3e0f2c85483e71bd91e7e0df83cb0d36272434f89d90046007c1de8f6d05de1e7c74d87ab03dd31fe2bb8c3b003927261318c35185e35144e44c658582002a62fc9d901da051c0c7853893b30f2c4ec415b837e1a7c0ad493584c624d261dc4ab095a37d252ec3cb186a30bc52e8bdf00612fae14990a897bf0f2c2558607067a377421d850d202929760168e2087430eac3b487990742132452e89f0970f140475e494987960894770894896c70f2c2018c43058e3af42348de307720c5a527ca4f098d06fe0df877f9c9e1dfc34a8d451db51dfe727826b210640d434841bf837e12ac34a8263037e12ac29583cb0d220e5421984610bbe0074326864f080608040ad87f3105a215c5e8877f1a5106fe0df86131db61a420dfcb63037d2e066db805896c70f2c23089790946408a0dfc1bf19d12c1e66a8bcc837f00ac0df83cb160e2cbc5b18403120619342ea805916792d8e01581bf160e2cbc0ad8808966b0b045df864b16792cce6bc822e965f0f2c235867319aa361a583cb07186d2c8e1e58d191a19056e0ad8802960f18c476c4af98956254a481c56b120529662ea8058947f181451f4a038c063e824eec2ed0e590b2e4798bbf01de008c16548f1821a1b4a3d1c6a10c9912ce3af829b0e590b4e2b3810d04023acc2ac88f103e509e62d385311fe5055e30285a4827710ec219808d11450126026803d009200b4256826700d22f0457b81570d3604ec0f184b3045904ee0348267095a00ac01687a307a210d425981371d89012601e804d0092077413184d904f2001c03582d312ce08b42558ee900621a6c61a813a89b3098c5534279807a098c0ee804d04f21364255803114b6191c7814279807a013413c84ab0062183400581150a12155a4c5c00900620bb43068b6291d316a46448cc111091ea60858bbe8c1f183400582e7168d1366026855f00920b4c65b804905a6013401e84cb006200f4026860b1e42002c1728aaf1cb10b4e026803d099600141e9806b119600c421d860b067a0cbc55782d289970994756438d8d0e09ea0a9c15310650bae32d8aa50f9e208c7f387e284f300f40268cb70016028453a8ead0061028630582eb0aa9012601e8157009a128c34f89531fe900f60268049014214242858507007a01a405384ba843304542ad413b825e2cd410c403d809a028401e838d196e0124803813b014218c402685070aca13fc65b806b0a16012480381b304a610f42a482791162091c3078b151f7236521c6c04d0142141c28486310092128465b806b006234440358031071a097c0978967199630ea1c6c6a108ca3bec0a0c8d91b8d00f602481411cfa050402680a109fe141c28585090c6218bc02484cb005e0e341cd800b00d604ec0d9843d134200f20a0c04d0142141c2858509009212840a082ed0997132c4a688e90ab5132e26580310ab6002c0da896689973eac0dc89670015050602680490142050425085070a16142431884050c9a1a84005803100d6371c688812f068512ee015800b03ca06ca213c3ab14fd0b3e1cb839b0aa902860508049009a295431983d1085a406c167802b014e08cc71d80d10c2a33b2167c03102be08cc53a81bf0aca3fea0d9c4bb046506be0d981af0aad05660da81b90aad050626584cf0c990286024804d081629540898f208093013402485070c5e02843a48cb6814302847a2804d0092141c27f8ff30a161424317800b00d622a4465843b04a610f41ca839102b2159c81d8141044f196c40441418f8624543e58a771fe605020acc55b03d2193c26c865282732c8c1664049809a0284024901b059e05644c5855f03c604e47a2811302aa10dc5538253044e036c06e903b1012202c33f87d7153e20046eb880482b3078c166842702b208c40c887a89317406c026874b00910b3e4c5901a828319fc50e87f48273296419e86030dea3c8416684328093406c004804d0272159417680490282277401586151411050680d8009009a04e42b282ed009203242ae88e9154d04e680d81e30092013409c814113ba00ac0348615046203442ab414183c60324065855711d208aa09cc04d0142406c004804907760bb420286531e8a0b3c00483bb05da001409c88d113ba00ac721413983c6041c759861503662d94474813902810b3e05084051e8a323c299853101d602ac18182cd01221382024c04d014201247a29063059d117618184e0859f3d9462f40499e420134167855f01423d1422e852d0092280c5f589309407232c79b803115de33ea498c00b067e1f02024c52d003e) (ReplayFast.packedGroup 6 0x1ecc3dc8945119e3ec2114cb0310b9063e349815b1eb2018c5e58dc7054e04ec0df84a3079618d47578d7f04523b7415e85a70bb2063c0e080f7062e109e415886d10aa370c4334317957a18e43d987b9128a233c28c885b114a21720adc13b02b6128c354415b894604ec0ad41bf8796109c0df8461094624844488ded15ee028c176894d1c9106fe2138469062e132c21381bf062e2bdc61e86010a0e0f2c4488f7d05da14a42aa4317884e0f2c45c86010a0e12ac25687b7062e2d0c17689990a5200d46864469884e06fc1e5846915ee30f48548af71efa132e30086910276183a234c4ab095a262c21385070c021edc76e81bf02760f2c23482ed0996001c19f8c45126111a66a4872c884f0f2c52c842708d2279c230852b044610ca4f3c9e708d213fc1e58635084e296411184331dc2064c16087aa844713fc3af8ab90a621df411149e788d213fc2138a5902760f2c23584331bb21d7c55c48e58d3209a408680310722156a213ca590276239421e846b08c2279c2ef8427158a21b42d58872958b18e43d9892920b62022213cb3d0c72109a4f3c13b156d23962348529079613fc31a8a59037e10d401c89e71a1a017402245298a520162234c13b11ca10f423584611fe62b142ef84690c722cf63d987b9125229dc32d885713e620b2562c13b14b223942358f9891cf183455b48e5827629640df83cb08660c8c6368b3d0a563fcc5d285df11ce1ecc31c886d10be21cc40c88e51b4d239e494878d1782402456288e710012f064378da710c12e967be86988a571a742954b3d879629642198c6d0276375252cc13b0946122c52c8317174a1e4e21e846b16790bc6306810b0aae0bc42ad4317895612b44c584ff062e0b043c94ba58276128c0df83cb16770854604900094b304ec24584a314b210f42358b3b105621b442a8873145616ac6394b3b9fee2cea59ecff3167a20ac42a8ceb10e52cf631c87b31252196c59dc857145a20b252cc4ab095a29640184b2b8b522c8e5d2863894b3128c0df813b14b213fc2068d0694b3183425584ad094604ec1e58b2b0c6a29641768b23133129661e58a58965706fc595813b09560f2c2bd85d51f220164176829b06252cae25584ad1316128c0df813b079618d42658f910af629640058b23806a00e459144cb87962cac149829b2182343a172c50905ca00c20dfc4cb079606fc59ac4ff14a929661608dd4837f12ac0df813b0af629648138b811ed1296625684ab006204ec25183cb04ca3c0c3078dd48e931ffc4f887f88c1f11ac35441bf837e132a050c5090141132e26588bd04c607743058d81006111a67f98427905621542138872862f12b425584ff032614d439680ef1dba23bc0858f4e837f12b425580310c1a04540df8556842b04ec2518dd882b710345e6413b8276056c2b283cb0f5a0854283860119e222e210ac15b02761eb42b28215062e182c77181e90d310c5e10a813b02b60f2c20185650c9a1a7c3d68469057239ac18b80671e2e00c218bc403079615944a48316842b04ec0ad83cb08061594326869b042a1a7c3d684ab0d1211a415c860f0016142c7c680d30aad183e20183cb0aca1eb47a4846918120fc421e82a703ee30dc78d84eb1012416c3e786c10fee08ec3ef81cf05021de4059884e88d3100c1e583ed08d20ee478e8320842b04ec201815b0aca193434f83cb1f02085430787490c1622f23a4c3cb0e920c5e83683cb07da11a400583b905ce0c5a307c2150796056c7c0813b0806159432684ab095a1a34018860f03ca01ac0cd8f5907d908560ad83cb117230bc61a81e517be002c76e82148f2712ac25689dc8ee30a6c5a342f18a120bb20f3c4c5098602c45b441bf8ab61424595416f9f1e3fac3cc413b82b60f2c4a4813b0a0e180445c8c3714aa002c19f8b5f0ee2393c770869b16760c4a09dc3cb02b625240df8201027613fc61b8b35001504ee0df815b079605bc63682f1027612ac2568fbf03ce11a478380310c9227220f3cdb91c4e3b7209dcc6d17d642a4284813b1d3618d434a81e70c8e1562178cc6d0796056c4a48a550a1236e4234901c82df08040ad82f102de192457c89c91db6166c0ad416f8796056c4a480f1179a0fb41f98b3d08d230740f0816f095612b401883e784d234e20b7c007079639ac017816f03aa17547f442f182b6098c0ee82f10c922be45e08c3a85e30f2c5e683ed167a066c45441bf8796056c4a48015037e13fc2af8c370016193c16082f1177d06fe1e5815b126a25240df8c6d18121e4c1f38433184e404462f8fbf0c9e1cb43468b928f27194c62d8a58837f056c49a8015037e1e4c25584ad18be193c3468689006204546038c2098bf12b42558645187700c44e4c2691e051e4e1e5815b12923c5c3c9864f0d3617540a181d5049a1e7c4ec494983be3e323cfc16f2041050e08681428f27056c322859b95f230020dfc15b0796194c59e81e1186e15240f8415b837e1a6c34f83cb02b6100c3c9879f1392191c78e859b054e2d8c448843d129220225b1ccd106c9166e4e48f1d037e191c34f815b0f263c6c1e5879f186203c42018b3d0b360c740038b5a939306fc34d869f02b61e4c1e58f1b0f3e30c44e484030ca630ec3468b63057201640058c370b223c1c21e8809054e2522625c84f0d0e1d8c3f54b639896)) (q (ReplayFast.packedGroup 6 0x85403642178042007c3e085dd067e43c20c1c56f1e29042625684ab00da056c09d83cb08d62f34687818321820cfc08482170a023f5404a8c1a842f22fc1ae8575186204d431a85950b2219dc337809504961a3487c8030826b00d400541099172180401a800b0062266418489a680db056c1e5806d08c2128c1ff89210866042455c802d07664392084c06d042e056a036c13b100e056c3d482c7026a042409d83cb00da0c3c55b8a2717a6435c733430f80da056c3d482b9021204ec1e588e7156e182c0188e6b20e63a32036c15b0f520b1c09a8109079611ac21a843315722924016801f00da28cc3d483cb021211ac21990d702b604d46048c5b061e0c142ad8f7b04a604345ba863f0f7a1b042fbc5f70fbd1ea609d880702123e0c235843d15891a262b084ff0325140e55b860b07df00c4135893e857b2f4c051869883cf0ccc00541b984ca3aea09ac13508d6042409d815f84c624fa09ac3cb021210d403184331196220c86b88bc821304ec40381091dc205c4235843d095a12ac2458031033218e43d987bb12521dbc82d81e710ad04260af815b058e34341e58c1d08720c8c08481350372202440182bd100906e60af8edd021204ec354815b058e09944d881b90d2504d62b0822282130f2c0af815b058e343460e8439095a12ac09d8f570d1a1a2452c87a907de0d0c28186351006201476e81350212178427a80f716ea24cc32143ef8ba2284a09ac3cb058e343460e84390c6200d47ea83ef003e0d0c004816d03e60704101813d026a14d23d4c561133e2f9c06487a894b312b4255803102b6057c7ab868d058e26c40da8a5903ca07d252cc15f02b60b1c6868c1d1af223224d8c96713611ea62b084ff17ce1ea477f415f8276057c40349e78aae18c44b6c26903e91c7e0f28f4282bf12b4255815f0061084e49481be82bf057c306815b0d12084c2ef82f507ae103c55e896d0c723fe43d987b906ae233c401853f050a0ad438f873513ce0df419549e78f1a3fcc2c088049363343460e8b32842711ac3378673042606542ec415f82be11ac7f9843d091618e43d989290cb62f724d3ccb7134d25b67f989318c721ecc494822682bf12b4255815f006122fe14d8b5a8e3709a47a046cd85ce0a920afc15f0d9a1c6c7ac8039027609a40f78f4104051c6e09d8007000a12ac1e58d0d218200d41a1836314261c6c453c6a913911b360af84ad02b60f2c36682a7057230247ac800b07e22d446bb830515c2337433b8abd1ff11b3609d8d0d11060254570867704d243722bac5751b450fbe01082c31105057e25684ab02be00c20dfc805161a20220afc15f04ca04ec86e415f82be09940ad86771df6091c12482c30d9a07947a1896682bf17545708265095a12ac0ad81bf04260d0c77d8dc702be002a109c3cb05860d8c5878438837f001c15c86cd161e23520adc8a702b6084c1f784611bda24840df83cb117e00744988eeb00ce172c234800a9263056c1e583ef08c2224487783ef0796084c23084331242229c0ad8891066e37b42808cef19be23860308fc1001522fe10983ef02b611841e58891124230d476448a784260fbc1e5815b08c237b48548f828f5f14040c9452b94ce213a1f7c2130f5e14ac09d86a907de056a295c1bf042600740ad83cb08d610d4219852b066e01741048067004a224c2348c6d1107011468647af82b6084c6a887af1106181c68e48838276056c1098d510f5e1aa445f47af88d6173c4b647938d5a31ea295c3cb08d6229c6f690a905923dac54742138276084c251815b042b12ac25686a91c9e00c2109c15b030611ac251813b04260cdc2068bcd18b61ebc2808c1b0a520254213421388d610347834183986a3b720adc3cb02b6060c2308433064614ac0df813b042a20ac436886710e613d42f085ab04262c0a17dc5ab113d08560ad81830a5608541e5846108660c8c0df88051ffe200c15ec4f50c721ecc7548fa6842b0f2c0ad818308c22484219806903ba22f41318ed6830706fc09d8183042a060c0df813b1056219c4368855075611ac1e582d916061e1c39982fb054e37520c1c1bf030611ac21e82bc88d31414075853283070f2c0ad84330276060c23490d7156d060e09d81831bb230242068c5a884f24bc0128677032214ca0c1c15b0276109c1e584350866232c031806903063abc3c98883043a18d433b8db71ba9220e1158efb065e00c23c9c22111c219da213c13b0796056c219802f157237520afc1e30062057c7fa822a82b704ec25181bf02b610f42358215057b18e43d987b91252233c849415b8276128c1e5815b1675085643688730b56109a0adc15b094604ec1e58e391bb22f2c160901c82b7128c245813b0f26056c25184ad037e04ec10a82a71eb2183c15e47b795c2328215ecabd0579183e5198d771fc62d42234c13b1bb1056e09d84a309161e4c09d81bf17d2128c0ad86311dba085415382990a22057c115823508d2220c78f86390f6624a48044469837e2fa40ad86311dba085414c851102be08ac06a8db9004612b42558cd70d1226c486881d6862f21b442f85a9084d056e09d81bf17d22af4251815b0bbe1a2410a82a7031e3fcc21386390f661ee44a28a770a322db442d889b1049063e66b867282b704ec0df8abd09461a4c0ad82a7031e0af67f984270c72) (ReplayFast.packedGroup 6 0x1ec44bd87b914ee247c1e0807b06ea1b24216c5e717de221a1bac5a91656353c30f42f181ce04f445e826303ba182c0188069154e06ca15bc50b020e0302144c2b113190746419888d109d04f6036813d085a01320bdc7f914e6200209ec06d051210b40bd8867013a30d4132813c82f7039c187806d01ce0a2421682b7081e05ec1ba81991f6a177c0e883c10c721ecc3dc891f125229dc25588531ee6205c63c82f118c6305c24944ab8f1a24a427a8dcb0b5632145868f131021074643781d110350dd618783750f9225047cd417b906620f4187817a8927124c36a42b78512039c15b437590a221a46e58864856f099449f417b907220dc31c85ab0bc21ecc3dc89290f1a29dc4678a5720862d4c30f861d1c82115c22c817b06ea1b1a144c42d01ce0a2400e82b7095600ac01786090a02171c58f90cd21da381c6778f21130d12ae036842d043e0a2404e8199100612ac40281d18c721ee446784f503a228e2255c06d085a027431c87b9119e039c00e8a93102e229451c80f705aa09a47da802b005e01b40fa88c703c2399c1ae90d71d250ade073830f056d108e2118886856f201410f83c100da10b4144809d0c721ee44678abd0f6225ec207880312021ecc4a281990bc2229401486b70de61cec25588130b5238646be80fe82fb1adc4438723056e05f47024573943a29ec2d78b6885130994015802f0512039c7da44ab8bc218e43d987b90f1a233c51c8e4113a2053c66d442f86ba3d32085c6390f72233c085442d81ce3c5a211c07b07cf3634364823704f50c2611b86c8842f13fc78241bb8abe13fc39640e79dba039c184806d009a06ec6b0869b0a0e182461a84ad0956045461185570abe159432382ed186e296c19f8dd1042e440c7c281d2837701b402685070c1212b425581bb036e29d472485a50aca39ba178c45305e10c2610f830907ce039c036848b186a027418b82690c721eec3b787bd0d821ffc40182e1084607dc79f8b74884711540cc8887129602cc2288bc71b1a08dc14043e781ce30d43fb4317930a18e2184c8070c72087c07387b112f6141c304848b189a0b54611413d90da21cc41d88551b9624a409e42f18f661eec48f8ab285a33b1c6eb421984761ecc3d8894112521c2c4bd8ad31be216dc2da89c305a21d5c1fe81db04310b46371862b13d2053c5eb426d8f6624a440487ff08a6446210cc2df0d55075e4c2863e81cf039c0eb806d009a183410c41d7900a039c036804d0956012410f860d03ae159408a89e683af075c136869b139109b63fc8ff304da0b44644880085a3230c4a287cb0f3237c43ff89f1039e1fca136c81110261f841d588e8843f01b43fd42198abe13fc73d41d78ace0bc20e8c3c10c721ecc136875682db0b5c56140e781ce201a09ec7810215039e073806d0ff60f0431c87b30f72233c4028d9110063f2c27a80f70eae07644b6410b914a03dc55440e7900e1834073806d021604545f3410b8c721ecc3fd880510020f04277875703b20f9a073c06d01ce042c2f9809c821701b4245810b087a05b445388b1027a13fc3068e7a827b13fc2e9860d0a52158c29b81910eba062c5f9868d027905b60b686390f6625142658a2d0ff105b6415886d10aa217c41d8a2b05a23222085c8a7095612b44c58f210c1a039c0b6810b0d1a06ec0e0856309fe2fcc7a88635043e0bb414d8438838319cc3db866e82db183425584ad13160bc40b684ff0aaa3efc5df416d895612b44c58f210c1a039c0b686350a120bb410c416d895612b44c58f210c1a0454184410b895612b44c5860d01ce042c294856309fe3f5400f816d03ae04f608a81c0821712ac256898b1e421834073857b02160c2409e810b0c6a32dc284867715960d0c21c806104960744648413d8af6042c306813d038206240b6413d8af604f452d43098c621574176829b000e10e40e98d771fc5039e25684ab04ca039c144ccc31551039e132831709561a4c354842301ce0a24184800700d607944b38dc7068634641b18e870a721c6c3ae430984ca1a4c3548423062e0c2452a44239162108c46a43178c6610b446e8f2086130a2476f85f3062d0a26073826509560a24003896705da06d42ad428981ce32dc73d40e784ca437425684ab0512262c0f185730af2039c469428984ca2d7418480591dfa0dc4144842f00161c7c7ae4591903e2c0c41b457590a220cc5a7882289973bb4419430984ca1a4c334830900d62c82184c2650d2619a479089d3125e15cc10accb714a9082636482551815056e0308c14827704140fa410f821a3b8a084c269021e077c0fa406d8212128c1e5806d08c2056c4908c8308660cdc6f68c1d1d9904261048215021201b409d83cb061215d455b43098276082410a830900d9082610a8109000a01b41e5846b04122cc4187c6091f69085608484ab095a00c413481e10276379408484ab095a00c40f0871a8213056c036810905720f2c3d441098b2201b408482150796132c18785758c0e00c4033843b0b2a30da265c06d021208542658ee10aea00743d78215079601b4084813b099611ac21e85910bbe177416a87a70f5330c400545dda11a1ecc3dc8929119e200c29f84ed0fa621822c8c13b042a11ac0848ab68aeb01b410a846b14b90c3e036846b02760c263048ab6842b3e0c084c13b0212))) (q (q (ReplayFast.packedGroup 6 0x28120b7c11f01422be4018411f803a128c34a846501463f6c46c891a800721bc43485e109ea01b441e840f0c720f0448987b30f721ec43de82e105be1e3446786c10a82047c001881a823f21bc43485e109ea18e43dc88cf023d04f600e869d1011039e7f98861137e20b2050c01d0946028413486948143007434e80a1100e20240738804826f13e445040e78b56398a050c01d09463ed40de82691551019e2568ac0803b01b4073813d003a01340338601026e2e6c22b806d009a0ba4050413780da0074024813d01ce0134033823f0a0e2bdc22b826b067a2c9c7d28a0280cf01b400e804d00ce157c27f813d03ce30dc6cc860b037604dc135816e837713fc2af899b11de06ea0f3c067003a079c050c06d009a13fc2af80a1018223cc61b89da83cf01b400e804d00ce157c09e8031026e0f441e982be826f01b400e804d047e019c2af822309fe039c219843b026e3cac02e830d0049019e10c80e715820074036804d055e1a2c033816f954e3c82033c2af0d16019c11f801d043201b402680e71cb2396c016816f03ce3a3473541e785ce23c4768416f8f563cf41738ed080cf007410c802d00da0134157868b00ce18cc1e883d300160bb40b741a3927a20f20b7c113140e191c0f64067855e1a2c00e8219005a08fc0368049009a04f40738e5902de10f421a8c2700ce0a6c176416f80da08fc0738e59003a08640168049009a04f40b780671cd610ec21a833303461222033c5d500ce01745538cb7049a002c15281e7004a0e84172c567111e23c20b7c01d0bbe01b411f8ff3009a154c0f9820102de2022157c21901ce3dda10cc219003a01b4026813d01ce09b64a98030843309b411f801d00da013409e80e70d1608642b2899b006218bc0878e591cb6148a10cc06d003a04f402682190c5e18cc1e883d30062002c0898fb901810866036801d027a09b4345823f009a039c72c82e5055e10f4219821902aa3a6a157c23f1fe601b4175883d12ee0abc53f42eb80da0074026813d047e039c72c82e51cb609b434582eb1412086401887ab073a002c19784291d22122210cc5d500da012421a84330062002c1978061004a086412683a0843301b4026856704310e860ea879e85d701b400e8049047e013409e80e71cb20b94136825305da0e443d58e6707420bac40043a1803a01b402681f10aa230da175cff3040220241e082ea855f3fcc419883d107220d440f905b09de17943e589290ef229dc1d082af01622eca136c01d00da013409e80e70d32182c018423f81ce007434d869504d601b400e804d01ce1a6c4a984bc82f701a4735410b904e34a43f6401d900e042c073801d02f6181c55b4209982e2d5c11f417b81ce04f41f7801d821600740bd85010b8e2ca20bdc10b04120074036817b0ff61fdc07387ff0c72200c4008faf03fa0f043d9891f16fa1ef436087b9119e181c34c825306e601ec13685a70b7a2ca43178891087a286415580fc84db0f043d9891f16fa1ef436087b9132a108a0bdc06d0216007430380e704120cf434c85070dea169475f8a0905aa0ba431c87b90e621fec0bd87fe803b042c073820900da04f422b801d08b209b428085c70f8e14c41628cd90d1601b422b8501003a1fec2e387c70a620b141538e05087a306c213803100ba0244054426d827a3b0c08580e7027a18e410f87b9119e11642ef84ab04da20043d585df1166384225ec13d006109b631c87b9119e0f0422b826d05aa3ebc29f44ab81ce04f422b880288b3039c09e8fb288af3b0c57b426d9bda1e9c21e8a708413042c09e80e70412082e1318d451eca00c2104c10b027a039c13181dd1a8a2c64652803111620cdc034843682bf10d43418437157e18cc294836303662f14119410b8216039c036820908ae057c04e42098c720824105810b04d9115e08584aa84331a6413582b711ca4042104c10b041601b42078833107a20e440784ab106e3f24540845708b207f411d863f0f8a08642db8209097912ae09e80e70a05082e08580e702bd05f665d861c8217201c0be810b1006039c09e84ab043e20142078373078218e43d887b30f1a1ef436084f50bc21ee446788a51c821fdc001c6d103b62e3c0ed86af00061bbc39d89d1029a082c5c880fe8957184c7d9410b900a05f4131810b100510860c2816886eb07342d7861e85e3187c30e8d011b19083e133869882fb201c0fe880500da18fc3de86c1041e0bc4073813d06ea00b413584ab0d32177c3fd85f70c7e1ef436087bb0ede1ee453b87b30a261fdc3ff87df04aa0f042b98a7b0b2a2da43ab8d29074605f21bac63f0f7a1b043dc8a770f66247c01883730c161a6477f825306561fec3fb87ff0ff21f7c7a98d290b5a179c211432b821a3d3a107c1fd00da0bc4073813d081e0dd4018826b0d32177c3fb87fb041e201431f87b30f1a10844008d971656369c47583a3065605345f844218842213a107c26b100a1a642ef820e82fb115427d817c841f18fc3d9878d100213bc10788ea86eb01b4073860b0d32094c1ba87fa884318fc3d9891f0f7a1b0403d894509de385c6cb85b31dca349421043758ffe20141ba88008b2b16bc0e5861e8ae7073c1298255040e1a6414085df016215ca255c4ff0ac6397c341805d092724bc509842686eb18fc3de86c11c2e34943d989450b66) (ReplayFast.packedGroup 6 0x166a474c4a90061239e004850b1739239651d8a1691bb100c5c348d781d214d41f083de91ab2bc41ca859e918f14046178973177e07946324559818215645ce8fbf16a9230e5128c26873300145038d9907321852460c6a10cdd22fe654865a916b15a4100864f0ca6101435248b38bd6351c30e48a98c5e167c1ca85a2914f167c2d2836306811ce61c885a48e07097c69142ab805a41ba0b9c4ed05560acc3c183c312b217a44af86d90cfa031c3ea87550f1a10541be86b30e061ce419685a912ca23ac4d781728a3b031c27684470896046c6728cbf0a39046e2de811a912320b441289f5104d184e68d822c8beb209c2fa885a88b3012424084590cd61a6c21e884d10160c343ff87fd016613140ee86128d87094c59b452d8bd2360a22cc52d08b210f43618da904022bb4411821f109e22d442846c39b521b0c2b38ba88d8714b422c8049087a224442288270756285436148918a5a116421e87f9116a1b0e57686c310b5223e0f183d51f1914b629684591b5225dc40f8833087a20dc024883109861dac3a88d5688b3122c0be8458911b1ffc47a87f88dcf100442183f10dce430a176c2ed10d1222e1e18d2b07b638040208d3091070f44491488182ca3b02430c9b51031217e1e783cd001618bc1638182908711cc643472d859e1cb2310c79d0c41206e2aa8ddb07751f062ab80c10c291ede02e84388f5f20ec22488488f3f0d4c442477f9c261de63298f1d16dd137e1ff8c028127024c26f410f84d209ac08780308e77000c39d859f0b3a3afc0118eb88e77000c2e485cb1d723afc2d243139dc20c4a397c56f12c51cae1d5844314fd11ee01884a71ca1088e111892f08f6092433947238d7a1cc44fc8b2505f91c7e28085c70cde14c4388c36b19b11bd6339847b15bd1b6e1e284168d8f10fc50f46ab90b21a8e438886b1b8620ba345c85112e2209a332c46b0079184e3b487670eaa245468545f796de0d922faca2b12d623022f9cb9d053a15622eec5b915f916d641285a9105116ce5828834870725a42fd83830a89166e2e38501187d0a9615282228b2b0f1424d8b7907fa0a2c1964573912619da152c8af054914b6100821e8a470f1424d8a648a07378423a81951ad113de23a83f089cf0ffc23a8c02897b007c0ae8ece89631a4434984a71d3112b641f845310ed02de26f84e70127024c05b44ab8cca18e220fc3270bea160214acaef0132143429b836b052a107c012437f86fe0cb2251cbb10fb50a461488aaa893f073c1d5800f016613243b5876d0dee1cbc53b89f905fe14f4693448988023272184c01f090d08e611c830888b30124426445790ee12444254429822607c2211c771196a1d7c6d843ef892a255447f8c4c874342dc001830d87822baa176c8771ffa19f2175cccb1caa08b2168c1e311150abe2dd8e0c854b19cc2e7847885231cac147c97b1aad02be22280ae823723e430f8e1902f2046c65f425d906a210c21f884e847f21044258857087e20f2111c6710cde091c23c421f8ace193a10cc75f0685083e5f28f32841712c400184b484130dbc241408f8006023a0e2c1c504aa2a220f3c4ff0ac214c20ddc38f0736139a0b7c401027b1a94327413789fe157c060821680db035c3188b410b3e0d8c2d2402781a618cc31880c10aae18142c68c27006100767e38e068007000c00e84a30d3e1a44036804d15f23eb2001c80700061dfc0018027027a04dc31c87b3125237c437c85a7087a2ca43178890826f000c01387f7067a181c00e84a311da3c84296843b1ba24052013c01d0946000c187869d03ce01b42078027027a04dc10f816f03b218a431581bb03ee25fc01841bb847618ec3d987b90f621ef449488cf12f61b0460b815f1c06290c48086d482df07f410f863b0f6624a41e081bb041104de00e84a30416200a013c30f041612e4407881b1f8a205401880271e9618e42ef87b30f721ec43de891f125229dc467897b0d8237fc0fe807b026e18a40af890112ea1b246c6873f052104de31c87b9119e390453b8dff0f7a1b043d9891f00f618e43d9892902be04dc44040278cf2094c34c85df0c721ee453b8dff0f6225ec3d9892902be380c4e186c90e221b6c39f825d004e071c0b7829084172bdc134845683cf00742518c35041506ee27b8756823f073c5d140a18b5616cc1688b4a80cf29dc1cf88848007201c0dd801d0946047c03380030d22028421e8ff681430e3c1ca802d003a128c7dd8fbd09c9019e050811f00ce00c20ddc11f003a128c0bec2630d29047e4028003023e07f403685ab0f8a18fc6fc824304761ecc3dc87b1101e3f144948a7712f6057c4e1817d0bca37bc566861c82fb363435685e71659047e08f880482df127c5a7415f8b7e342208fc11f03ee24d208fc0030b5601b400e84b9023e0dcc0b7817d0946103c31f8df90f8a1ecc11a824312521e3452b843d08b6235c758815f0bbe1a2c1158149051d05f641b85ab0bc2226c31c87b30f7224a453b817c82df047c305815f803a128c45e41399976221208fc01d0142128c08f8613041e00c208fc0a1000600c432b801d0946099c4548cb700d207744648a55046606cc11a813901a2057c7188ff303ee1f12001c13d023e000c00e84a30b35047e00e84a302de1a8c08f80a100620074251869508ca2f6c1ca8fbb043a)) (q (ReplayFast.packedGroup 6 0x164c0ee8935046512ce03181dd0e0600c458d8261013208cc2c987b71b8e405a1c9c39320c5025e66f8063012e38ec4408099213e10da04bccdf00c6220c833800b012e0f4c6794493878224e2234c0310c06266a21dc62b07b90f66313865b07b214621ddc4f90db10b4e39282e2857f18c40f880d51a7d0ade27184e9094e0eda155c9cb01b508660f28247115e2eda0f2c67308fe2b7a0e9c39311d906360538a74807b00f42bb414787963b841f683f11eb20b0c43c413d880638a2079c0b1098d00f6079803d0072175409e857100b2000c01c89790cda3fcc3518ea5148e224209ec2010072000c09e803d0802194a079c03d01a7085420180150ace034a022c567040232c402289aa81a708040868cb11356239c022c18b01e500f601e804d03c223c201ec04d196e159c00182d312ae00b401586148073051c069846f08e222c4022804d000600f42af84ff0ba614c42348f210c6a0634790800300720a4c45183ba80733c8410c800b007210ea0c6c2cf07760a4c3d54147808a01340a382fd031a0764478418d8006011401e87f701a611940018045007a095c3fd83c1031a1f544b38756828f034c2328146831b27ec85a40d383a61a8406983d3008a0134001803d03ca10e46138433007201840c6840721aa08561008d14831b000c2b2818d04162b243bf41e583a61a840018045007a034c003804d03ca3f941a1839121aa159c086855a83cb0d8c50941d381a6011402681d309fe30da0e9c045000600f40e040d3808a013465b8003007a074c2af8493008a01340e9855f196e034c0f2874b008a034c0e9804d03ca157c65b82150d06017453a8aa6842b034c022804d196e074c0f28009042a157c15f8003200e0e6210ac04d0abe1a846b282be83cb157c65b8f210872309c219808b059e2fcc350820a83a701140268cb701a6000c01e81c10d42074c5708677011610dc21c83d1200e002c7d5897f21a9074e0018045007a0704350804d196e034c86a8045009a159c001803d03a618d40c68f21056e041c30a8eb2831b000c01590071add034e022804d000600f40c6867703ca2b2c06941e5831a011402685671182051a0c6c045009a000c1b180d30ace157c2ec81950ce61a840a3c0450006050601e90d481a7034c3b88cb50431034e1ca86151fca00ac65b84b2808b000c1e5846b008a2aec35080d3179a343c322840321820c8c0a086770b4e051c49785d30086276424590071f56108c3558ea5192e1f543ed878d0ede39e474b868a828f11ac1e5804501a6343c86081410cee0d8c60e81470cc905060698bcd008a343c55d86450cd2050429c846b0796430460e86651596051e6708e5c8283025453e40d3808a2aec2358c091eb2316c3228649080600540a082c901a60794334808b0496109c0c8818d08d218c40a38d3e83cb11ac7ac82c1079619dc470892e828301146048c5b080611ac7ac83cb18da309c219860f08d60f2c0228c0918b6100c636843315761a84613820b00060aac324864517260b3a069c46b07960b0416484ff173a109c31a80d300d70184005404582821a84022885300060f2c3a0840303ca0854465404582821a8423583cb000601ac6878f83183a401c67084b51d4607940228d790cca007c1178e3902d10796235800503c919960228d791fc501ae0a087410806191433286a108d60f2c00182a71eb2018c03580690e5a31b4219848b200e082c7d58397129e325c3ed876f0fa1253e7c08b4700151f463458c93129d1d0623587d08ccb11ac1e5874100060504350885908d60f2c3228403105e02cc4da886b1f0219924dac00302821a8442c83ab08d6370c58185a70b521e1c33b88630ede3bec12384c70592122c4ec48cb90e221944148bb51d4a125440dcc9904ed1f461e587408e5b0b244978efc8ccb079400585090cca0a4c81687d1184e1cb2332c00b0a120f2c0018d0f10360a6c61441e58796000c03581e51196338480384b51d4606ca0a0c0030cca01243398efb02822cba4d8c69b134d26be77b8acf0ba6366a4d3c1dd04c605f4349839b17a63b624ccc6a10445263607a88d115d106ee40289ff1001024e0dd838f0125027e04f8ed4916f439c3ef911f10011b765fb844b116e1b724c5c5c1048233d24c3c1f90fbd127e3ef87ff093e1fe24c2c60721dd25fe0838eb292cb2594400497789222bd24b6c8370a4a20e2193c3271de925ae2838d610c022a84053820b14a62d823a9c2d90ea626f2499c671159624ca4b3cbfd10011d2634980a70d211c46388866e8d77073c3a446118b5228743cd894113da1e5c48a88070fee1aec3fe8967054e184235dc9ff04b216a450e87990f1a23ac6d38327110e1c0435d80e101be05424b3c679007a25e44fb87fe92cb1fe464487fa8d7713bc2d48a1d0d761e6a4afc4f90eae031c2a149538fc234dc3f7493f84aa08dc79746bf8d7e23d249eca170f3a34a2104c673041219c2251c4a316e5166e56b849505fb000c405413185fa04c44fc42958b360a5249ac0a7041524ce3378bab0ce1248e28280ee923711e46b449138ce219cc2e9847892030c0c7b148e9894e23a247fc3d51c7123e634d86950d262f4c477c39b041520fe202869f103e148c41f45cd8d3e193214ac5010b8e24143378099004a064414a8c588b37173433788d906d6) (q (ReplayFast.packedGroup 6 0x2e02f800a80cb0194005403b8076002a037c3cf001500ce019800a800f001c0374005800a01ba0d1c837101e36ec0d143538fce11243f2431789c622a2049c69d0126340a18ac3c3088e0ab45374303948a27ca176c85f09bd05862e3816710e6009c425886919be01cc2d3885703c21aa418181fd10f6252c3dc87b10f7a110453b891512f61b040b088fd1b1a28dc30f42cb805e00ac105830e82cf009c2e385a70a020174043816705960bb4434884b107a21dc7fe849b1b061f5c3a88b4f105a10141ef42ed8ada2bb41ef82ed106e20fc41842ed861a1ff44058449093637cc55a42cb8b4e171c013805d010e059c34f8aec82cf08fc0b3883d106220cc32d848d0d71059e0b382278b361ffa0f0c84b091a215a0b3c23f044e08fc63a87fe82c3115c176408780ba021c0adc40107bd021e02e815b0a02295404380270b8e169c3ff87fd078a12340b381610ff1059e3b587690ea224a451890b882c312341d58a17098e110c181415b80ba15b428083cf079a235c00540878ada217c46e405d83c205840ad85c70b92337c02e81e102ce009c2d38501010e0b2c4348ffd123229146e942cb8a02172466f802700ba07840ad808702ce169c165849b0ff90b2e8738afb03a719f45b98d74810f100423b81dd14aa2d241e7800b010e074c27083b707120e3c47641d382ca0774165808b00b608ac25b88e303a50b2e71d839309d1021e04880871101056e2e3805d03c2059c01385a70a021a944818315109a077452a8b49079e002c56387d914ee056a0f0c1670b8e009c02e85a703c221a44258ffd1ba6085e3cb89151b0507860b380270b4e1ff45fd87df0ff62e9c6e7416780ba202a0acc2cb052e2efa02ec5c7004e056410b848119be14040b383530ad60c5c5df82bb0016078431a8037007634fc3248e4f022e07d46b98263017201721a9c167042e0564203431395ce27c20b3c159042e171c013823f0026059c4018987093d059e0138217062e0c4c0b3431787aa3f020b3c56b02b2172c2808bbf16c600bc3038b6102ce1a642d2873b06ba0c7a189c56b042e0564013850104c623fc5df8b630ef23ad2181c0b310ad085e0ac8161004e085c3ff42cd80b638ea10bc7fd10061f7c14887f8841f110c3ff41618ad6100c1638013008e23720adc6bb0fbd056634f8137813a0446727826b08f5027634f80978d2a1a4c30488e880c33d8441b4043951a21a2013c501004e0f2c2e58097026e00d661b87a8804f010c40380970fee000c0138c710b8e009c001803500c2101c2e38003116a00d2030c6a51211010e2e380270b4e20243ff8e1d0ff500d62e38027012e00d440487f70006202c3ff88030c722a343d987b1092e24a448a8c8d0f2500d601a8027012e027201ac0030b8e009c04b85cb19be169c7708137041e200c001880b0bd20f2c62180350fb229dc3ff89f30ff100d61e5867d091623844d640278b960b3401385c719be025c09b8035001601840218921193a134c126815a806b077c66f85cb059a009c1e58e3d006a05840188501022205620b0c2cd118500d62c987b71e1d009e0138003006a171c04b85a7041e009c00180350b8e025c66f8073042e205441b886910d63e6c3d987b1125224542498160842f169c10b8003103a3ea443b42179366085c31c87b1122a246210bc5e900e6169c32e8217101e18e40af87b90f622a3453b89151c11085e2d3865b0bd2305c10b83531645085e2f480730b4e1b2431c87b90f6229dc48a861d191a35c433e420f90e621d440c8d9d10cd0586646815f182e1b520acc0270b8e025c2d388091622201a088c0e921f900d601a8161067a16340ac803102220c4a0acc1610b1a0cf40ac80350012009c2e582cd19be172428080b5094a085c064820f11e6267c2aa8303060a1382107c5611c5505860ac8035004e172c166809719be14040b0820f0b4a2f94189802d094210dc043855d1dfe0e2c88643138012085a107c603195a00c20b0c16102ad056601a85cb059a337c28083cb1c7a05643db84aa82b3172c16683cb1c7a00d40048a250b1a00c40888216806b172c166809719be140401a83cb190638f409b800b00c2010c21c8d0d144a14a44ee413787960cfc1608312806b009c2e582cd012e140401a800b1bda0cfc7ca848b041e181409b82d5100e0c5c3fd41378f4e14a42ad40358a0230da013c5cb059a025c66f85c70a02009c002800707a6018421a8e3d0dce1294026855f13ba18d46b2803509ae0176126809a804f172c1668501004e002c1e88ded067e3e54373804d0abe05640ab4027826e172c166809719be1724280887900ba1224026855f004e18d421884ab0c063c8c06041378b960b3466f85011f820f2c026855f096610dc19e858d08462a0c5cd8137080a0324018899f016a1172259c4a5094210ac255c0311e1e055a09bc009022204da04bc5cb19be018c04b804907963b8425a84890dce010c6bc8880812f025c66f8063095612942508031095b077438144ab900e12d427180030b8e025c2458cdf0b4e174c259870910b212b425544b380c608d4440848b00c6000c2d384b31016352c340843d1305183e21e8d628ba7337c03182530ba608d445d45d389c6169c44f44e99c76238c47644b5812e337c03185cb0969138e2e38808896b0f2c770843919c2) (ReplayFast.packedGroup 6 0x2abc0c6889c824b100c7a482c700be03244cf40a1a076364413685df0602177c1368d91031607845fc83a12076000c11f80a110ae214c41188330fd216ac52b8aa3039e1f243e582a703a21bdc53b84ff110a14d42ab82f901ba04920f0c4070429028611f80a103c220e4423886f154a285c175885c83c308fc0f087e50fce1fcc4728dca83c30eac0e781f91096078450b87690eda1d5453b84150afe22120fcc5ab05210286414881f0fc6208441685e70bca2a8c24685ab1b9622fc3e487cd06520c9454f876f08aa1ab40508d8a831740ec0018d9104da177c00a818b06020bfc41188290fc6208441685e70166073c0fc848d078a16ac22184c50ed21dcc49487550d82198420a8cbd04820c9a17fc7ff05fe40ea180caaf113a1a6c13480a70c9e00c40f483970ab50bfe2ef826d1b2200540c587df0756364413685df039e003c0fc83b305fe18bc18087a10e3222145448ff304a62272180c1f9001e02cc1d586e10e661dbc028830111ea00fc4f142ff85fe15521d9c4ff17360bfe2ab82d501ee0bfa0c5ccb10bf6043410089ab0c6207b40c58d4286330e5c5574313905223d442942ff85fe1bec4fc42eb89da1da2152c4951ad6131430c8ab10f92286a136cbf9101609b42b38d9084db09b46c8855f100109b613685df054a144c557869b113a098c2458061038210f43fc8e850fbe16a40e786bf0ffd09b61368003207509b61368061207509b6136855f1fe6159c15282eb10de217441487ef108e214c2ee83ab0f090bae136855f1fe6159c15287ff05d61fcc3f383b30fc50bae175880908861ff2175c1cf10121fe4148c31314ad09b67528291000609b2148cc5110d509b617582a5063209b4752829110d62194422806111b6110c4728a56852315b42f0884718a2018446d85e10fde0a4418c42eb854a00f47f9831904da3a94175886b108a018446d83b395fa110c67e42eb8bc2314403082eb11b50c6641385e110510bae42e8b590976211a152c5651b2109b643485e110dd09960ee86ff079629546189067202a12b421c8ce10062328c54b423d8d420a92114c55f172d053e10086a5043d04de2f18da6826318cc1f640b7983a0baa04ec52d14522562049c56912ad012e246804a80c31a7c09b80b7013a01842e6856d0fbe027403085cd0ad61fe4402813104521a7c030809d1212202454a811f0916024c34a413199722c0a05bc69f00c202744848802813f17b4347409d813a053c030869f016e1834305866311d200c4016809e816f027434f80610ca217341008576813b053c2ef880100c21a7c00180b7091623a4304860d157a19446df809d0fee1ff4401880518d604c41e281c1087a13345c287750a320a9c78e8e8f063102de0a7823d00c21a7c5c580b7026e024e0308e4d17a6024a05bc0610d3e08f41328ff504ce0ecc05b42658d3e01846df8b8b026e04c211ec69f0d2908a6001830d194e0f1442541a38b7237c2098c131101105ae349869104ca23a20a7c69f096104c66c888b6823f3ce43a48ce90061027634f826302fa12a4336406180c2027434f826904d623a413640618d061004202869f026e018408f8aed038210f46358c7c823f027413488e90d3e1a442ef826b00620dcc09b8401080a1fec40187f91402261c16c89750f0e1e243ef87330dfa003c0984061813a09a413580310d3e04dc34182530802101425c80610fee19e41d080030346202408f892904763a7c5868846823f1c5411d823d023e1fb2073c5ab224d01861b987f70cf20e840018aed157a3fcc073874f0f0201845e88d5f0b2237c43e487c3153e14641588821104e20a422485e11709039e7f98abd0fee251473880e710790186001878117a208ec0a78827106e0184332414f847619e41148825105205ac51c85e11de21b5c16f814f0d6508a655e82d90452299c6dd85430c4e1d92341c263013916462c888388cdb129c794423d8ffa20147e987fb0ff208f43c0409d8cda027420084050d3e1a5424586790742201427a8d928cdb200c331c69f08ad08f6224891f125232140ed888b047a16dc331466590b62d141588e830cc5189e5a284490ef5115e78184568c2b1fdc40488010b7237c43fb87df0f9e1b048738257039e261c13d45fb8ace255a2e9c50714aa017c6d281550b97418c5534217842e28722a1c543035214fa02cc05912f10e461cb8391086507ae31881ea8b63190448b8d828b2701bc138455d898613141aa89d68a9325a42fd8d208a531a945c5401d804e00d400e853289d323c427481df002a0112276c4ff132511de42f8ebc806b141c01a40ef819203ba0b6c97b075612546718c4d04ee05b42f8847689d301bc47844d783f2003c27f86bd0e462ebc4a344d3893a24da1dcc2c71b6a0ee44b185390046248a25dccfd0bb912d6248843f078614b43eb874702e60f6a255c7910e25127e2b58d5a8903043403781f488f70f0c53744778d5a0aba22dc63f0f6624a422d8a2f0e8911762f88c9482231a7404bc111012d115e4748694884716ac2f1872a883f295c3e189151ab90bde17b83da87a7152408983d180be18d208dc01b0235010602086dc879f195c2d8415980be056215ec4ed1165023e05282bc807b00f404743b789ea107a1c9c06509750e26300874c86bb372401c406f9e7a1eaa02fc3cd00dd))))) (q (q (q (ReplayFast.packedGroup 6 0x24426b84b309ca24ec21b44b39e42141c25944d788720cfc01a435d80c21a841ae87fd10161fdc12b85231a9a2bb440187d90fbe157c26b45719b06202a11ec06110121a846538999047a08fc405880512ca1ac43ba87df11f6080410f8fd282971e2c36885810b06076c19483250296228211fc809080a1e8c2b887df101208fc3598804847f10143d185710d421944030880b047a08fa359c4050f4615ac030880b0d63178c2be81bb1002095c30846ab8bbe262405044478566111c50c444b8faa1d543eb874708960f7403b84168d4737f4443404591e2077c022469f89d20132331cf1d0cc5170e20185c28d23032408b426794be1f7a015c02b04ce06ca347c0030ff91a362278d66855718cc3178a6705b2177c4ad859f01ee0aaa345ca1d13e61f8a295c8230a562142147c28f0f610b465fd8d8280e311f4567846b1df601c416846838c5e0fc2336c44f0d91199e5a98bc3153119962dc8d3a8bb717bc44345c983ba141c2e983d10b9e044c0b28e0e863b10c43fb4193832614c4190831d1352176a18ec53106420c742e48c4684d71404043826a8cc70074330c56b0806011a127c75d049d0176280805d04d5193e0598a3c831b2a840c68d608c4f293c4de4295934a0a52310c02f0056082a304c4ff173e14ca2fdcc2d189202ba2fbcb890ea517ce24584371099179639386d68bc3077c0f845dd8ad6011a2e6c2bf0c690e2e78e8047858e0c74190838b1bc6011c75e45c3858e310c2b5804710be004a181c30312ed16c602f83f48b2317a410b430980460c22255c0270955163e3008b5e8aff141c30185a48ab720043ef87f90ffa124428b41af885e41c20a1c4ff142206bc0a141b183623aea2abc621098d15461fb83f3159e199c02f453f8a121b32292c10d173910be02f8113085d041e02f810711cd12ee29b8c610a710d363cd8ac284b743ec405419d8f6a28aa0bbc39f0d610316062812189ea17a412d867d0fae1f543c1878d0a7e0df45a940c58f1e067436b86f1110e17a45a9852502ee1f243e58783128229dc4f7863b0c3e031409080fe82ef197432d808502ee0d34364419d89ea17a40ce87d913f6067c0d284bb165906762f48a77119e187c0ce89ee8a8702845f145298bbe0cac752434390be38fa0cdc1dd033600c2075c34301d60f2c7aa833f0a1a309c770815d136e065467c434381d600240348225805607740cdc261036505ee5a2865a81d701a4075822503ba098466540eb82f607741e580a7033603ac613417b87960774016817b014e066c6138343004201a41c98f591c5e0fd2075c069045a332c19b8e3b01d60092277ce391c4a0e4a276c3cb1c4a3d62254c1f103de03dc25444cd90aa3e242468003109112ee49687988793107420c83c9088a1b2a258c3c50ff90a565d6856d052912a61298e14893f1f9c3f685230fc5125674d81ec85c71ca41714335878610fc4dc41f9809a100435081f880b705940ae806500b60cd4012447b805a078218cc5dd1049062e2aa8319031510c60ee88f0885f18bc2f944258d3a1c440f343f980160092098c7ab057204c21e7c2b907d90ece2ef85b0872f0e5c227844d0d9d0e5e32f865b0486170c367432da20e27b2193c2a707ed0636167818c86030b041f0907085ff0ae46f483f285fb169c6b14287850e0cb2148c639121a1892136c5310326176a134c501004e1c4a12ac43f08f509361718bbb056906b627981db0da105363de86c11282071c69982550bce05340d641d189de1b3c36587050d660a1c6d385870bce05420b3c3f90cdd03ae7908099012a1edc19f902480fb01f40408050816b0024287826c803b261c0a0880b003a02d402488090ff61ff475488051aba26046e740b590162fe43fb8809047609a200ec1410ad614040b3804d0092009c00e824d0e26079c01b8f210eba03ac3c882c5140e167c0128431084a0c14302809b0a5202d423441678282202c0b387f710121fec3fe8449093634ba0b3c1410a0215ac52a81dd07aa0a445df85a702ce337c15382bb001612b42348261046608b42c7823501222e6c05482d509160c3417e88090ffa11240e842fd907a197454d87c88523140429982910a610bae423844910710a463ae82c5057609b20a0c80b0ad605041748bf9093e0a443ff87fb087e1ff2174c501151e171c3ae853111aa168a148c84d14d61ffa0a0c35d028107163b587730ea21b046aa81c519b509ae52a81dd1692017c0b2826d115209aa051c0a3000909b62cf85a3072a0d02135c12f03c108fe6ac856b0aca1fdc0fb88030bd208fc134c25714d21f745fa87de847f08d437a825703761f7a0fccb0700990786831822a824b1a9448140a197f2019c030880a80cf02846c881e10cae019c45a806701423644136810f040201bc571406783c202846c88bf904da177c03387ef0fea1fa42d580030fce123422180b3098a1da449485dd169a1fac0928be680cf2fe417e8bf91016078432b80a11b2209b42ef801303f2098c134826b00623bfc1748ee31fe607a43d6864f079e10bc34687cb00ce0e720fccd910142177c136801303c21a4c34c81f90c6207d45c985510c9217da0fcc5df0aaa155c73d899b05ce044c3d58cb30c6a439c02f884122321f3c3608bb90ffd07866c8826d0bbe40ec180880883a3313471b874e8317) (ReplayFast.packedGroup 6 0x374567847f00e2091c1e886710a220624118847b000d037601c865703f226c4426880b192e0774337818f0b4e2b8409f80dc8a5714ac1ad85811016195c0fc840f07ee21342bb85e90bde17c45e4885b088a1b7a2bbc7f9100640a433e452b8b02070c405865703f210f4207832707ee21340ee8bfb0cfa1f5c3ec878314ee187429583ab0d162094413820109510fde21885c8864f103c2db83f70cee092412380a103ba195c0fc87d70fb221fc3c18a770a5e2db44268d7b0402202c00a80d31c1615dc7db8645064e324a2dbc0a103ba202c32b81f9081e2b8442683f70fae1f6443f878314ee2db40698fb719260a9c06e43f7814215c20e1c80b0cae07e421e840f02ce19bc0c780a10b4e2b8442681dd027e070c12983f70b6321fc6c143f781a608042bb8e1f0b61070e050880b01ba1a1209fc403171a15dc1fb40dd8fb229dc050861f03861f5c3c18a9f1016005443f80d304022af42bb8fb70a360fd406e813f00bd160634d817c8aef38bc6f4855d8a220f421e7cacf079d15462f38e448a8b130c1fe83770ab914b6165852c885316dc0bf87c480e311fc03841df81160012036c6010a1e22e466e80d70e7201b2052c1df085100ae052802a8a5b045c4e643f98f6224543dc88cf07f113b627f8a550ac610ba1fcc5e909a60b644ba8dab0a890d5e1ab832c879f017c1e784ec81db15bc076434b82c61404572405b82c6057402d803106620d2c1fc452391d21aa223bc56f0a0211da22dc1dd1a8105ae34e811102d6269c34a860d11d10f8e3d8897b0f7229dc5f78def159a33220f1c63f0f6224e422d86d481df078c777406f89fe064c077806f0c690ee624589d91099064e2b084ff058e064c0ef8bbe832713fc31a80ef8c66148c077885f0026064c20182028643249c6aa4193858e1a242b084ff0aa20fdc239819281df18cc2b084ff12c6217c1638689133e03bc5f383e30a462b541e5805f002638bc190839f077214b465382028a5b177c2d3877d0c02202c3fe87df1b06073c62987d88a4707c416386890ac2267c08680ee872b168c2cf8fcf072a330a276c05f07da0fc416190c4831b141c0c644e993c22ee21c2c32911110de61db8666809f07ec5858641039e1ee43de8a770d820e1c276804f04f63a5432c86c9143a221439f837b09d20eb2027c1fb039e19043de86c109da1ee453b83870d7a2c2c1c28c5514f61b24027873f1ae20de40d384870759013e0fd81cf0c821ef436087b914ee13b41c28a1d0cb20a041c386bd18aa270c53d87b112f60c341fe8377009e303435644ed848643d21c2c1fb0c821ee453b8385070f16fc3cf4385835607ec32087b112f61ee453b87b3125212cc44285c113861ab41c38385061a0ff2274c1fb0c821ee435e87b31252073c25981a9090d12ce30c837b0cba128e35682411385121e0ff8bd8880b113c226852d0bd21f5c3ea87831252390407c8c1711410c761d584a28553169c1548c1d1ac6190421e87b309be24a402f865d1c5e08d4440877c85530ffc163860f07ed08a605b83f104520fca076c0ed180908a61b58487011a2332109c40107be018433187a4816b0594579812f0169053e200846112f20f2c2768db31c724052022c1cd1315009e013814f00c2202c1eb8657008a084c0248614842710143fc87fd004e11241e18aa5100101162028015004e053c0308657008a3de2020c9651009009e01387fd080a053c030880b0082157c3fc85231005010601387fd008211240a7840500c2202c3fc85230936200c697831c8083009c3fe8449078610140a780611016261c3fc87df001e126c0208d2f04261d0c3e18a190cb60a9c15485a7045214c440184eb12fa17da109c49b122a1c7449c86a3082e1b9402b402787ae01240a790e70fee10140138061101602846d08657042510161eb814f00c210142598ce7003912ce32b83d7029e018420284b30fee202c8738f79100215942dc82570ca639d40fb849b0cca1ff434f87de89af08547bc44b3829e018432b8f7903ba053c030880b07ae01243fe84490786195c3e987c3122a1c7424d8d4d1b06112c20a841704a6177c283832300a616741168f351c95114e57981650147028c118435d89860e7c5068c4c863302c46c6414f8632053c11380030ffa0f0c3ff8453144208d400187fd0eaa105c02988c921cd0c6611387ff08a6193a0a7c7ff07ae114c113814f009a1ff4186835d1c6612cc3ea831912521d540ee865f082e08d438644b3844e053c55a880a86bb053c32b8f790ffe114c405865707ae089c0a782531fe212ac1ae801c89571f6c3b78a2b0ff10c663ea892907ae053c026830d0ffe114c3fb905b18e214042b68df2854b07a432a414f89561ffc40585650abe089c1eb865708a6053c30a80490ffa0c643e9867d0f9a1dbc15244ab87ae1ffc2298227029e195c352864d080e007463a87d2829f195c0a74027809a13fc024802680ef01dc02b431988a61f543ed89290ede28ac18c444b814229040bd435d8d4a2bb2013c02709563b4c114423f8aee25ac0e0423d9bd236120fcc809047e08f465387f900c2202c3fb82570d421fec1ae880105620f0453181f90ffa126c2918d4d0896324c40187d70fba20143a386c10dea13a42238235130e363413d41f98d4211940fc8039140a230456588930116)) (q (ReplayFast.packedGroup 6 0x8432b8f790042195c00e826b0cae00dc40580210ffa007409286a515da012402e88650846209a02ec80b0ffa01242488443192e1f6c3b7831310161ff40248491192e1f6453b80e7093d012642988510fd216ac2c84021806e00740ee802100de157c21788f112e6202c3fe806700ba110c5ac87e90b56085a010c01d01a60084405403790161ff400e8401006e02ac10a802180920082055c01d0cae100410a880b00de157c27f8e23085e231c0508559022a044c0f48bbd058202ac1f8843d00b902ae60e80b9218602ac29940b9962a323c11740ab8eba02ac117405d8172107c3f74037803a100432b880b0ffa00dc1ef8bfb0fbe017405ccea9042d00de01b8800813702ec30b4049803a169c2e98b44806f144c00e84010cae135c40585130cae3de42dc85130043195c3fe801d03ba18dc2d885430ba622e479a805f1c96114a00ec19b0cae07e43ff87fb0042047402487fd006e26c4401843f101605cc00e84b5100100de010865703f201240ee803701361a6c13186930b0200ac477409b8282202a01bc049111d0086024865703f204743fe8295004200dc04d80b901f22274405884d0026030207cc11d0026195c0fc80490ffa098c405884d0183200c2f481590ff502e605c82630bfa030205cc65703f201240ee889d101621345fd87fd0cfa1f5c0fa875101ee357c04e88028137012404d8037052a04740ee85df0176045c05c81f50183195c0fc811d00920c343fe825304c6202c42686850fae1f643a88a771abe15d485684b5021502e608e8049013600dc05d811700420a540ee801301722aa431a826115a200c41c7831f06360a5c4d08d3f0c92059a05dc25f08b502e62c5850d023a0084009865703f2177c024809b006e0a543fe81171552094c130826315a200c4405884d071e1a1418d87d70fba0a9c4d087470d8219dc3ff8235138e054a04dc3d5186100de32b81f90042077445c850700920f5401b80c1095e0a54405809b0176180c08e801303de07d42a983650c92059c05c8efb06ce0dac76840bb83ba39ec2aa899b05ce019411680a9049202ea060c5070c02062a04dc65703f2012408e87fd0cf2213404d80c104ba1ffc21f87e50a2e207a060ca1f0ffd026e3b587670ea22454589867d05aa1aaa01bc5070042195c0fc826104be29d423482a50181008607c81dd117200840b3865703f215942838049080e194401b80b913ca026a05ccb1d0411026e77d88af11b2167201bc049061a195c0fc87fd04a6098412f826303d200c4405884d0c06353454e8bfe8043159402483d50a0e0c3432b81f90ffa077434d86471016213425781f103de15342a7825304c2253425e8037017235343ea87550042224c58b80248043008412483bd073a0c8c1508415007610f404d40f9823a03e410d8647057d086e07c850d0a1e18bc08e865703f201240b38eb702ce0774812808d11262b7c241821d044223640fa85a108b6045a07cc295023a0124186865703f21ff40ee863507aa34fc3238167087a086c129826104be098c018880b109a3fc43eb87d50fb21d443aa8a771006105c58982df01f1086e0ee81f51a3e045c44981631b1103e63fd82a30bd20dcc2be805305d2086c07c8415087a19dc2d3821685d322a4457823081f31e0c3fd80f905471fac25a87e881f303e450e834f16f50a5632b81f9023a01240ee88ff052a0ba428085c70c8e157c68f81f082e712444a887f882c3091c6bd8e0a823b066c185865703f21164218829f009221340b98167054619143fe87fb0786202c297820103ba1b4c0f780f704a609847f8811d01721f5c3ea87470f061d5440181610622224c457835d07ba105c01f805301350d764ac825c862319dc1238efb1af6382c1d78331062239920b0c65702c10c2e0cd865703f2101c151416182c214046c785308547066c32b81f908b210c414f87fb0092202c10081dd1672339c42687fd04021b4c0f780f704a63fc43eb87511abe15d421f8ecb0be90a7e34d81671361066e40480270ff505ce0ee880b0cae07e4242817307be15b447f884d095e0c3464b829f033620e441b86d301ee2a1a0cdc7db0ede1f543aa87d70ea21d1c29787fd087e105c20a83db098612ac0298323054e0e7c0cd835d06160e7214fc65703f21ffa0b9c657014207e408c87fd10160a7c427885110a620cc42683c315ea2a1c6498ba10fae1f640b98a9f14ee147214fc0a10ffa202c248829f106a20e441b85b315ea0c0c64987d50fb226543c68378853f202c3fe8491014219f43eb87db0ede202c21f849118ed050601381dd03f21ff40a08565109a23c401380a103f2004c0acc7ff087e360c3eb87db0e8e1d443b78a19054e0d720a0c3d7004e20240a08027014207e41eb87fd109a360c3eb8a9f099610fc255414183ba13fc2af863511e2050447f815883db2af401c865703f226c4426880b192e1f543c687d914ee03740ee813f0aba028c11a87dd0d8202840a480d1043607b40fb8201189623ac4f540a3814200e40ee865703f219dc2d380a30292160c50e8b6d1e361fba051c0a3045504fe00483cd07a20a646f540dd8072195c0fc89b1109a202c06e8c970faa1d54257848503ba10f4335847f08fa01c402f83d10a220a7c151813f1a22066c1ce83bd08060bfa09fc7fd00a61b6a06ec03903ba) (q (ReplayFast.packedGroup 6 0xe60e78061101600143fb81f90476095c3fe8d4d0fba1b0413d81f71c462fec4018405224100d64c380050fee07e4030880b006a1ff411d82570936353473a87dd0b721b041c64035800a00d420083cb193a11842cc8978806b00d40fc8061101600143fb90e7006e1eb40fb87df1002095c332403783f2195c0308f78806b01bc109402b81961082010cbd502a100761f68b3f06de0d842ce400583ba00740028003079600845a48265006a25cc2358f788043001400e81dd0072008405b802b19963b84744402b800a00e440481dd003a0f2c31a802b004202dc24482270006202c03181f501aa405409f843d0895008601080050072202401581dd003a0f2c001880b01d6094c12f8031006e018c60e8489044e01241f8813f1a1a0e443259015054e281c77c89ce806f00e440480031016338421e8461044e00f2015c02b000a077400e83cb0c6a000c0a784ff1fbd00ae0108f1d000a077400e83cb0c6a100c01584ff0bb900ae01b8005003a00ac0ee83cb21c618d201bc00500722024001801d0806051c00f802b1c5e12240ee83cb0c6a1a0c21e817b0f8624544058253044e1a02015c021003a100c00283cb028e007c17f8f1d03ba18d40758511202a1594665825f0062409467083eb1c8d00860028039003a000c01087a50806194c2ea80590279008600e800503ba0f2c31a8037004200ac27f82be806f10044bc8b810ca500ae00280391012089c0ee801d079618d4001880b01d600ac2858509202a00dc129825f00623384024c43d007b30440bd403783ba30840d9402b804200140ee801d07961732010c0050072000c00e8f1b040200840b78652804315b42b3803c800b077401082631b8a0084131801d03ba00dc00280490d3622742c08acf04320e6c0158247037200c2024c01d000a017c01b802100c20c24033826303ba22540fa81b5022e22e40b44005806e00841318061003a0774038830900ba012403388c9011e023400240678132094202ecaf30a1e059447b40378042098c01b805d00ce2bcc71d808b1c9602d2033c01d0042077402e806100be22e4296405d80ba008400e81dd07a2017c01b826300c207bc05b822907ea192414c817d0d260e4c477405d8042098c0ee804903ea04245808d530116023c002404989b2008201bc26300c2007434d889d0b020a7c10c88ef154e32ca010c01d03ba0084404803707a2012402e83f70a12019c03a8c1d010e19dc118822d0312346a043c0490042202400e805d01a6019c01b805f010e0fb40c787fd07ee028440589871b061f7436081f9046a091c4f58c4b079e16a419340878042007402e804901a6202c0fc87ff0806156a03ac01d03ba0f4402f868307ea4094201818f1b6e192433b821d03dd019e01088090092007402e83f7014207e43ff8acf02e210f440587fd040a12441e28d830fb61c1c20a84170ede1314261807517060d2437189c280bb012401b8021101207e43fe880b003a077442680870432017421e866b159e057458c823104a6014c7f887d50eaa1b6a02ec01d004220240ee80370092021c5a4806707a2017c02e85730cee430c6db83f480bb007402e8021101200dc024806703ba021c10c86450c92005469f852f02c1021e00e81dd07a2144406e813f04923f8a02ec0490042202400e81dd006e0f4402f8087003a0174010880903f212bc01b804900ce1ff4405852b03ba14bc033809c80bb008440481f9006e0124033801d00be1ff440581dd01e2026c02e8acf095e0fc42958c1d095a027663382531fe21f6c3b7888c813700740ee83d100be021e288829901ba0fb2033c01d03ba0f4402f8f1b080603c41e7801f00ba0bfc288405d848e173c0ae819703620752024c01d03ba00dc1e884ff00921e94201856b0715012601081dd003a00dc02f897307a213fc0fc8fde806f008440481f9003a07740048071006e012428288d318ae019c2e1805d010e059418b809b0bad021e40481f90142202c64b87d70f061f7436087d914ee021c429885109ea2942043c10b0d1613a444c406780de157c0d74049806e00740108809001207e43fe880b00920fdc2858f810142315c3ff8067035e19f42f080b30fb6191c3b781c30989019e00e8021101201247c0850b07ee15941cc825f2145012601b804900bb08042f04049806e00740ee8021101201c40fc880b0ffa081403387ff0922012442d805d0fd9019e04e88d113fa03d202ec0a10c222192024c0370042202440587fd00ce0124468809d010e1f543ec8a770f1a07e400e83d700ba1fac3f485e90fde16a409085510606199c649409d8a1e03ba024c7d914ee1f543c6801d03ba01c433b80490b9e143c07a80ee810f07744dd4067958e325a02ec03700ba143c44088d101dd017601088091016077464b87d50fb21e3453b8049049201741198253037501760f6801c80932af400e81dd00e219dc57080a2806f008440481f90ffa202c00e81dd01ee044c06a80d1020a18d41df8c57006e012456383950faa1f642d388af0eaa29dc579888103d2014c20e83230b4a177c40184a918b9012640580a1192e3e743ec809d14ee3a0201bc02103f200740ee880901aa18d425780d10192044c03880091dee00dc2e183e5090a0bbc33485d103c20ef41a2839c806f00740ee80870a020f440b283948043) (ReplayFast.packedGroup 6 0x247c34780fb054e286421e84491ad2202207dc5310a6e15bc3ae40b38a020b1c23b87be815f1fe401c88031a2e1a3a028c4491381003601c88030d1e07f400687f9051e190a027c319099100fe1d584c7074a0c62006c039097207f4401868f0246003401f804f0fbe073c11383c50c861ee43d887bb14ee1af44bd876f024e04a46aa80fb0a7a29ec50e81810a8a11145b4404f8d1e050c01c81fd0ade02cc32187b10f7625ec3b784b9044e355456e84c6807f048c006868f007212e40fe80af0c861eec370876f0166014401f804f132210f41a141238d1e00e40a181fd0c8602bc2b787bb0ede1ec44bd84b9044e355416a8177063502be01c84b903fa190c3de86c10f761dbc3d8897b0f721af4401868f0fbe073c1138d5511fa0b7c05981450ec6252c05784c7184a24fc5c4844302461ad20a1c039054e0b1c12a87fa8283259c627413f8c7e00e209ec6390f66247c68041358c3e0d54311411b8f3605b200bc017023503162d580c48267098c0b5412b803e22aa092c40f096d001e20780068243103c1ea411f881e0d0208ec4390ff9045e21987fc822b10d43fe410fa02a1ff2035c06b0ff9042e19c87fc821311c43fe406380c61ff2034c0690ff903f621587fc81f311ac3fe40f586661ff2078c46f0ff903be25287fc81d712843fe40e788ce1ff206ec4650ff9035623187fc81a711843fe40d1867a1ff2066c32f0ff9030619f87fc81770cdc3fe40b99e421ff205bc3cb0ff902d60048608815707fc4ce404780de011a053c2850499028e0ee81e0814315a4087409d8a0a060a04dc507147d016e0b2805a811f1a7408f408d85262402043c4370ff9000e5ba81f7122a25ec00183fd05aa07cc13881dd03d6096c3058e9a80072dd40fb84b10006202c12d86c30d01010e0218048800b00142664075800a12ea038c00510c101b600290ce80cf00147804061800a04ca02ec00504050166002885480ab0014353404f800a1022026c00510d901260028872807b0014415403b800a103201bc0050af100d6002857a8067083c404402d856229ba015c0030a0e2a8405388e9129a06dc72481570536229a00ac26303ba07d40168b01112a23240da8b150056005408b84ff0c6a14dc14b803a802b00140ee826303ea00b45808895036a2c54015814903de07dc404810d1bbe14e400a88070bbe00dc16383070c7d00b60ee826303ea00b406881b5044206ca016c1dd04c608cc0458e4b005a00cc0ee826303ea153408a8014806700140ee8263005a377c119808b046a07bc0fb81f51012000c0478579006a001c08b803b005e06f476c88bd0d52133c26f804c805b07741318233011608d40f781f703ea03dc404802d0e3604340958251002a14e42ef82a7006603b4002803d10da219c542882a807b18fc3d987b91252233c586846d10c900ce0018679074200cc31f87b31252197c58682ea8067001443687af154620ea016c00503ba098c119808b046a07bc0fb81f51012000c0168049011e00d40038cc31db2093c01988bd0416133c26885330d0600f443687f11fa2219a026c03d007101260ee8263154e13fc1278532805b098c0ee8003005a00bc01a81170c1613fc16788bc807b19043d989290cbe013c1a94039800a201a01bc63f0f6620143c6892900061ff482d84490b5625b201ac22b03be08ca013c1dd04c60d2c00ac0050d26148c34c4013800a35842918af6800b004c0248035000a1fdc3fd8227004e0f04404801500061ff434d843f006e169c01c87df039e00f44b580a1100a24f450f80b30ed61db43b385570e8e29dc5c283a907b639cc27d84fc807b004c3fd80271012005434d804900061ff421f80370b4e00e43ef80050fee0f0401a82271006287c3b581c503b60eea01cc20115da36a410f8c7c802b00d411380130ff6012400287f71016095c5b98c7107de1f6c16a876f05ca013436387fc8027012401a80131e36005401e82270ff20eac01c880b17f6206a01cc049075600d41138003096200e201ec0131006005678d80150402159c0a180d2803b015402e401380b2012405987df003a200c2cd8987002600143fb80030ffa00f425885fb0cc220047d780610e2e1c6437b87510f061dbc47e8d55184a0b7c07e8b89039101860e78049006a00143fb8d6d0ec6094c11a823b10121a6c0f288f8803b007402cc0050fee00d4638401d8092000c3fe801d171a064c34d8809088600143e987cf0d82439c0308048803b019c2af8035000a0074317863300be0f4c2f0864712d601c411f898d159e036c0c38f0a803b019c2af8003006a001402c85070596180445c806d12d6163c34d864518da007202cc049006a0014038869b047e10f42cd805880e3028400287f710123fcc133406780e21a6c0334071885e000c3fe8049000a063432680671292123403881c1087a01660508049006a0162038c4ff06022efa033c0030ffa012401a80051012439c1138443143e1dcc360806197721f7a02ec3c90882106202cc0590f3a287a02cc68b0b6a0eac31186870b523a12024c0350ffd00f601a87ff1006000c3fe87f9091a0f141d580398166189a01bc035000a24ca01ac1f9004e1fec01a803901a600da01cc15b006b10040fc8061101600143fb80350fbe2984402850100720f2c64e846104d236cc31a80cd0269)))) (q (q (ReplayFast.packedGroup 6 0x5c3ff819911d222f2000c68f007218e43dc86bd14ee005c3ff800d039e072467b8127007e0004015880914960e1c34640018d1e00e431c87b914ee144c00b87ff100a259c73980010bbe023a01fc0390c721ec44bd87b914ee005c3ff800d0d1e13c4000802b100a365c73983c70bbe122c6814001878a00e431c87b914ee1ecc49489451012292c2dc83870892113c1f188850a320be4000402b8c021a7479c802b1ac1005e006853b00721a3c0fe8017007e1fe40258801009e15a432087df0f661ee43d887bb14ee1af44bd876f0b360f146aa82d51732201472480f719ee037c02b84f10ead015e6aa83c500ae03cc4428a7b055e2fbc16940579aaa0e8c5bf404f807207f4492804b002e1a3c0a0800d007207f434785070c0204fc2aa87b105aa3732025c68f001a00e401f87f900de1fec0fe863d087e1eec3b7859b143d00fe01c81fd0d1e190c3dd876f091a25c200ecfef0c79005e01c81fd0d1e04fc3dd876f002e1fec21f803900960cd200bc00d007207f409f87b3002e180428387b112f60764347863500be355416a8a08802f201400b862b007207f4006853b0d1e247c00e804f0b4e16b42d7859b007e1fe403781e70ff60a9c4e2403f80720eac0ce8639088a1ee43d887bb0d9229dc4bd876f007e10b4311404f809e12e401c82271295013e006801700721a3c2208445087e1fec03787f90c7225041a6401d8f1a251440286290072200463586411b2e146c3dc87b10f7629dc4bd876f0aa200742208445087e013c2c384110166029c6aa404f82ea1b5200ec0390c821ee453b85510f7a1b043dd876f128a18a428d80c31b2e1e343aa862b003a1b5c44387210e022ab402784150b0e2a440a8404f864a2a641d5804f198d00761c2878d0eaa18ac31485870422106a00bc03903fa005c00e89430eb1005e0068017100200e4347843f0ff601bc3fc863905ae0c8200ec01710021a3c247862b007207f40068a2d082a1fe41be806f03ae1fea00bc3a30d1e123c3158629007207f432087b30f7225143aa8a77002e1ddc31288850c3a030c0e68381082a333c09440178d1e00e40fe86410f661ec44bd87550a26123c315800d0b4e31ac2dd85bd07120c8c20a841d088a0abc371805703b6007416d8d54801b00e4401800d100202bc32087b9119e005c2f5812312b9005e05f862b03b2025c3ff8017001a200401c80af0c821ef436087b914ee1ecc3aa891f128a01e432b857d10063ebc3478065013e1ddc4ca85190c4a0a9c1cf8351016209fc14089d504a6081c11a87f70d6a2c64115822d00e61114040802500b6224c21d837108fa1fea058c351098212fc44384150e6e0a1a04fc065017e025c3ff800d100200e405786410f7a1b043dc88cf14ee1ecc3aa80790cae200c7d7868f0b7616f409780b10d921b3c38780b10c56221c04f8a430c46091426084bf041904be00b800d100216f42dd85a7017e076404b87ff007202bc32087bd0d821ecc48f80790cae1a3c13f828104a6081c11a87f70d6a2c6422280810cee10ec56787fa80cb02fc0068801007202bc4018faf038e073c032861b1e4a3d7a032c1cf038e073401c877701860192094c445197d02ce1d5803f01e602ca091c2e1100502fe0068039015e19043d98faf189e1a3a059c6ad055e27c204bc017022201e601c81fd001a200440485b90072200c347864114961ecc3dc844d089e24a453b88cf132a197415e84a280031b2c3908139056a000465f4017801a1a3c05788050072200c4008faf1b2231ac3208f5f0eee1ecc3dc80bf128a1e3453b8995002e0edc50e806581c6014635686e8806721ec01c4015901210f4224803305da1fea006c123001a1fdc00a8501001a1fdc091880900a200e4347826303ba009c303898503fa18ec3d987b912521d5453b8dff00ca1fec5a484ef00be2bcc166812f04a2337c08f89b680cb098c2be868f078611246968e0302be08d44e188c915e61cd40298065082e106c141837e801b048c40480390d1e00343fd84491501003609188090d1e00e400687ff047604a44028097015e304c227844d100618ec3d98929182e1b3c3828df10b4e1ee4467870b087a0c3c02883c501661fe468b82d912ea104c4af862900f102ce28083ff058e11dc26f8131016614dc34888a900ba125204bc00d0ffe048c404823b0252201401c809710061a3c24584a709a2133c26a8db31a2e0bcc3fc82c708ee3c42094c80905f600e2091c051001a1ffc401868f0d3a088c48987f70222201409185a7125e2bbc0398143078a13d401c889b02521fe41768c80828713d434787f700721fec1e1887b0253052c3d841238ffe0444402868f0d3a088c3fb8913046a00e47868d690ff610f40fe83c30c76053478487b30f72076c48f8a77119e229451c812301fe1bbc35782dd1b59048e0e78a7b026a0ddc17b889680a300343ff85df1b221404028869d0b8e246c620890480a300e4057863b0f6624a402840af83fa00e2028c80900a2122c40185ed0bd6177c3478887015e22f43fb40af9be2305c37c835b0cd901460578d910bbe00343ff80390d1e01441ff86390ff61ecc4948111004e20248738d2c80a302bc6c885df001a1ffc01c868f0246169c2e384e300a21fec23b8b7505522c42028c0510c71048e28080390b3e02cc3fd86390f66) (ReplayFast.packedGroup 6 0x3b34003807481ef31b46dc85a2814f3bec0ee80a7199a19da00fcc1d003e02541238e2f079d007e2b98881003e0f3a06dc475016e0fb427b8c1d01b5027605b809c81e72b8411e409f822e307404f40f1816e01240318c6d01db3cec08a40e9816e025404580db07e9039e05b811501b63cea059c0b708ea3bec05988d919ae31a408e40e5983a0452010c02111d501c6036825700e102b613d80ad04f90386487851e81bf05542bf40db823a2f2c08a40d592aa202a069c811122229a2068cd4d1aba4292064cea51b0501d60858074817f04142f040a589da017c02e80a4815b02b46c640b3816e02cc60e811d022a0d7c79d40b3816e0fc41fa84d106be045a058c491151502be3378ef30ce1029e2ec8025159e0fc404a867681430ae429f408981f202dc2b98c1b0112027e63683f4813b19bc3398195022e2b6c08a409b818214342ce402788ee009a04bd1031b4a00c405c80ef022d015e068812b1b4a015a040c5f10bb501e62ce80bb0049015e02b80b901a201d607581168093018c08e4047878a360c6fe8c8b17de1792021c0550ce5009e057804310be01bc2738039004e200c402880b0c5a1ffa021c06f10be00040238343101630740218631009200e44058ea50c7e1ec448a8c970916360c08a404983ee00e431c87b103de24541298102808701bc0238343183a000442f84df101615bc163872f04f209b41b185f3192e010c3eb87d5128224a432d863900b2110c08e40478ade217c04b8ebd00020124023807500f221dc03a80d300de0004024807910d2126c546407580de000402482c700ea18fc076808080f30004024843d08e60bf40764049887a0134024880b00f22c2424d80d2808f07dc04b86310ade011c21e81f1025a30142d38930812f10f4000806f058e0ffc405807900ea03b431c808190161ec448a83b9192d01d621e880b00f2169c03a887a80f301340248005161101d640587b30f6224a448a865b0a8d01ce0ee823300d2043c018809d13bd019653d80fe801313fc089840b00121eac0aa8a5502420374043867704423bec06d83b1195d013e06e804e80b7043c08a405781aa039c0124051845a18cc08a404f8172045a025c10d0f8100fe77b867101e23bea010c1a5004100ce05b8a548057017c1f2801d819203a402e81f0802f0c8c08b4015822e42c408e40138366188408a40039e32036a000c00d002e1ffc0008509003a00547a580030b4e0e2414d833b184600c2001c027002a000c01c8c810f6624a4404800d1be2197401587f7046a004c0b18894802b000c01c87df004e32043dc8a770f6624a44048b750d1e201400a8ea91ac6179c226844f09662212013c01d002e023c3ff401d8006005c3ff800d0bbe1834300860b11d2201400a869d180100563ef81cf007220247988c80800700e40fe80390002003400a82e70ff21a3c1e2829b05260a7416a80030c0220142ef8119007e190c40087b30f721ec44948a7712f630cc1fe84990a96169c30f8d8d00e624bc4048243037d005600a800d0002142443e4015801a046401c8563100207f401f4003801a0004284907f001a000428480170ffe00e4001869d101218e43d9892912ae003408c85630a9e200401f81a303ee38c43fb40038072003408c80150ac6153c4008639009600fc3d987b1000624a40158696802b0034000850912ad000600680011002009c00a86010655005601987b3125200044008027009e0054404800d0ac61a3c82d81bf0892439c3fd81dd020e288a00ac809001a158c01c868f01420054028801d0136004a028c1f70b25013e01380170ffe003434e804f0142115a027c00d00022004013856309fe1492013c04f0b4e00e45ba80011002005c3ff800d0d1e19043d9892900a201bc3fd805710123aa474f8601004e1fda02bc56109fe1092028c04f0b4e000440080170ffe014434e89131e1a35a448d89a3032201d2028c0390fbe2dd432087bd0d82013c2d3800d0002200427f80170ffe1a3c4048ea90c020e242cf875d00a2047c1af807480a318042538eb504a62e4401390e6809f00e45ba864112560004400804f0fbe073c01c8b75002e1ffc006868f0c821ee453b86bd143a22141bd83a700a2202432d865d0892113c87382410ff61b3c0ee8a230dda017c05e80e503421b52028c7bd0d821ee453b869d122608d451a404f80721f7c5ba800d09fe005c3ff868f0ff201bc2b086410ff61ecc3dc87b1078624a453b897b143a22142ef837b0aaa013c16a8cd31a05013e65d88088057005c3ff800d04c63a6c3fb860b0055000601c800d000207dc5ba87ab04e100ae79c8df1101100060158001007d00ae015804b8a26005c3ff800d18d616e4025402b807e013c34783c5007218e43dc8a770f6624a44a280170ffe28741f188851c32177c0d4802b21b60d44028808f1011014634788050f1a24a401c8a4b0346113c0e8402b802e1ffc006853b0d1e19e42be802b0bfe20241cb8794809f00e431c87b3128a144c00b87ff001a16f4070851b12ce37e4025c02b101100fe34783c5007218e43de86c10f7229dc28980170ffe00fc4028c6b1c2e2e641f185510186014407184291a4a0dd440482530bbe34d201fc68f078a00e431c87b31252005c3ff800d0c0200ac4048a4b1bf2068c2dc844d089e1fdc1f186c9110e)) (q (ReplayFast.packedGroup 6 0x8b4029800b1e5a1072011c2b1198a008a01ec80f106e0774283802b16260b5403081ee805b0024001802d1bce171c28085df0b3e16747698c19030a11e406586390f622454340848b1a9a14042e3809b007602e40358114805b00b46f3402581ba141c01784bd004900be3028603006201a404380bb0b1a3bf2016c00300121fec2f785e90bbe18e43d987b90f621ef448f8731122a1b04016882510b6141c6a6802b01ba204c0408b73091600d464d804f022e1694791802f01ae3a7201ac85b0afa307c5ff810d006900b600480030ff617c42f785e90bbe12e432b8081007a07f435686390f7a1b043d889150f66247c4a283c11a9a01ec157802d101a0f9c1598520805b1d6c37587bd0d821ee453b87b3128a00b44df8be108be13cc69283a700832214071403d83fa1ab431c87bd0d821ec448a87b3123e25146a6807b00560abc2758507137e209a01dc89300f100ae25e81dd004a03bc075803102c6097c572402581ba00ac05d80c11df600940028063110100ae476804e803b14042e3805701ba008404b80bb1df500260018009003a01344388829102e20e485286390f621ef448a86c10cfe1174483802b0a521fbc0fd81cf1722341411b86d5055a04f4196402f80f60fec13a83e68057013431c87b1122a1ecc4a2885d0562241c22e83c1198a221c3568023855e2fb44df401d803a202a010c0dd0ced007601c80090c721ec448a90c913f5002601c86390f72233c00e80091fa5007631c87b1122a008a009c92f0cd2018c02840098026000c59a80b9002a02d400485ca802b2cd405c81dd01ba088c497866900c608b483180eb02aa021a009c003007218e43d989450081001e50789fb0bc637bc01040058172016a001c0390002000c0fe8005101601544d289af000e095c009899701a9004e48580d2800f204440b85e301622a2c07c848b01390016000880b0006001401c8c5700be18cc0fe80130c7e31c43d889150d02094c09d4005807207f4003863f0f62245400a800303fa18fc00387b1122a089c002801d0d0200ac5269108805722e43d580c1014100760018fc2800f202c0018205000e315c01c8013816e017c05e83bf03fa18fc3d987b10eaa24544bd89391bfa2c4c443801f0d5d001e4058039000e000c0fe800505ea18fc3d889151a9a360c3ff801d0c7e1ec44bd89150f661d541028012803f0a2c5bc4013835619ec4028e7f0bf20f14023832916f1001e001800503fa001c31f87b1122a0774505801d01f2007c77d824905860fd460e8e2f0025007e07c8042803b015410c400781f2010c1238efb05860ee2002c005000e202c01c80b700be07f431f87b1122a25ec6c18d4d1626177c88982d505b228248844007901600e4001800500be315c0fe863f0f622454563802e800b000c4058007087a03e400e801f007a1fdc02c800506390076003847d159e000c01d80551df602bc0c4801d16e20fca00ecc1d0b2d001e001803b00aa0fc41f6866f01e6224c04a81e4800711d40038de10266140c6b4808f0d3a044456580250bb20254048802b131e017c319862f15960adc1f0801d0a6a2d94033800280570fd4160852720e1007e0fe863f0f62245400ac49b04b5001e01c8007002a017c05b802b0c821ec448a897b0115001e00a805f016e11d400383ff0262202c01586410f62245424d8ac70056007c137402b83ee02fc5ba401f8c5e044c0f8805d0ad2012c12f8aa6802b00e4003801508ea0ffc098880b005601b445c849b003d01b64cb80d0805713dc60e847501b6045445c848b003f265c0e9401588ea0ffc27b84e707da0b0c00f8c1d014d001e01c8015016e001c03880b70c66029401585c700d9005603a801500e3202c43d87b1122a001c23a80d11b06171c60d85010bbe16742cf8c9b030e2f945ff81d30cf6353200ac00700e2140423a8075134a0054060907080e301d400380a3208e41040388102814711d427f907105823f541fa80e9183a039c3394075800e2cd423a807500da171c60d82471df60924164884301520fd2036d041019201b203ac9af08ea02cc60d867701ce018c49740078c721ec448a897b00ea001c05b805f0117202c6c18b130936177c16a8a0903a5022624d81d2800f202c03a8007011218e43d8897b122a1ecc6a68b130116444c16c91088117245445c850720e2076414183c51a9a126c49c8757215637f45bb408988ea02240458acb0496224c0c3866f01ee0fd479d80e48117025404583f518da0472044c47503ca0054636808901d9005600a811709a20fc203ac0070c721ec448a87b9119e1ecc4a28075015a18bc02f81650146092445685df0ae1028e0b28af30146094c06f8d4d105e218c155886a815b001c03a86390f62245457f809e8153086423a84dd09b6134433b8efb183a0fa42568e65066200c413080a8813f0b444054075843211d405980f10ae5001e31c87b1122a001c01180da800f001c04f80b700e9027e31c87b1122a0344405407588ea0704268809f01cd001e31c87bd0d821ec448a8475005e001c33b8023016500be05b802390163574402400795c2077423a8007046a02cc3348efb031e0d1c1b483f5183a38bc1128eab09ca049401783730366094c0fe80ac800f0774003802306da0fd460e8e2f0c25001e0ee8025031208c4051847b183a) (q (ReplayFast.packedGroup 6 0x57c6154005801a00e4405800b03fa00144018bfb0ff61904022891d04b21ecc3dc87b1125229dc467891502be380c61586cb0ec215241c186f100290016005800f0026200c00881fb16ea001431c8a790ff100460098803018a2014320891d0f62095c48a87f703ba027c05b8972801f00e40fe880b0c7e1ec448a85890ffd002632087bb0dc21ee435e87b31252005c007800900fa197c03f8083015500263d8891509a6004436487b1122a1ee435e8081110e19fc0cf8008802f17040e5865d02fe2d9a008c5bf074e0d5c6b1400789fe00ca002c3ff004d000e001880b1002202400385b91496190421e87b30f6224a43c689150cba08d40428017016e439c00280111009005e00187b1122a1ee453b87b31252202422685c508ba1b2400b4007800e00e200bc88701021d8465540078ff6001c400401589f20192003c0070002004e0018f78800f00040fe8003101216e4525864108921ecc3dc87b1128a24a43c68a77122a37c432e83d90fee08d4003801195fe02e4579816501be418a003c0071015002e00188088013069c2434007900a40ec6358e170c3e05e40034005941e04dc24580168007000401c800500aa002400180110bbe07f432087b1122a202c3ff80b114d2002c3fb40118b8e19bc48280990a02167c2ce818715b1000e002880b0ffe36f400180051016004c0fe87ff0c821ec448a8c0f0bd2004442d40138012001402a880b0006141c00980150e3e07f42b085630c8231c43dc8a770032177c536800b1dcd00662e3859f0b3a1d747698c18802b265c002880b002a004c01688df101618e44a080190c721ee453b8bcf0f761dbc2cd868508aa09646374019892e0e8c13b4015802600b4004800500aa202c00181fd0a0e177c31c87b112f614ec0088f8712c22dcc16a8813141200d425e81dd05ea006405c803b0212092403180490b0a19d2008c6390f761dbc2f885ef0b3600442de801c802318e43dd876f0f66166c22a87b112f625144a085f10bde1ab435b80110e52006c1e08c4d02360054645401d8b7618644eb84c6802b0a344624013800a1ffa008c4551386114461c4009801200e2005cef7007e04244974009800a202c0fe903b044e2a2a002c03903fa00e4405800b001200140088013002a18fc3d889150111005628085c70ac2079c54782c505761e443af811e8027004400580050012000c009863f0f6224545fd9114802703742e38023004214042b081e7151e109c15d879101221eac45c80b901fa281c182808d09c100460058005001200741d9801e800b0014008890b01a1004600280030012004425c83c10c7e1ecc3dc87b10f1a29dc46789150926117435688870e7a1c0439b80131d4a040c53490a5221213d47848e410a820dd44e880c702a1004e40282f50bc627ec129848112a6073c53d8135075900464b7890b17290016102800905ea00b400c800900160044242863f0f62245400880dd0446325c081848b04a6004c01082471df60ed4162837101ea0334002807301b203ea008c0150021008e1da82c50061007e28085c7097a167c23c80fb019e306a00cc3c30c7e126c54687b30f62075c3aa89150926117400f40118042033c0f3400b901600e40058009004600ac001899705ea12e45ca867d0cfe127412c86ad0c721b1439e87b30f721eec48f8a770dc200f400c83ad14f6188c008827317ed008e00580230012000c01288351fb2216c28388132156177c040885b0c721ef4360802904722e4404987ea805318e43d9891f10b600a409e829101261a1a012c00b03fa00b431c87bd0d821ee453b87b3123e1ec41e085f10bde1ab404087f704ae06b4012807b055d002e01c800b100100a61ac835b1431002e016802f004618e43d987b90f6229dc467891500120bd425c8d83001600a2018c0bb06e100a648a83c1123e124c22e80290d5a1bcc39e803d003233141d6861d14f614543ab803112b2200a018c0c701fd00be102802300120bd42f485ef0be200b4017885b078207f4005863f09361ecc0eb8755003f1adc00f82e2805f2fec2f885ef040a15f400580810e6e18e43d987b1123e1d544bd8042805b000c3fd402b9cee204a012c6eb00f60f9c00d82b31a0201040704023800612e40048c6b00720bd481d87fb078218e43d987b9123e29dc30f861d038e34040fe8022800f385c5cc80c3000d008e1f188968013002401c400b8a0e0374012802301de03ac25e803b0062092403181dd1a2100264058009001600b412c8257000618e43d987b90f621d5435e891512f600ac3e3880d19c61b5c378802f0a760fe408c8036805f20542b187e103f6073c080402b84b2095c00e8d83003a14042be85df0bde020425e873708f2306c77d83470b29002e016800904b2095c12980030c721ee43d888cf122a25ec005802b0ff21ec43d9891f0f7229dc0238800804718143018023005d011e15883c119c63314356803d855e0bc2015c003103e20d45ca8a671b0600f441b80250c0a180c011c0ef0061002e31c87b112f61ecc3aa891f128a094c2ef85e90bde19ec04086ad0dca1cdc01e802b0016204c4068fc5004500ae275850710b6209c15889bf07823314157400b84a615f4015800b104a010e223859480170f0c0ee8b6b062a002c2ce83231936107401a80770511002e2be8893115e) (ReplayFast.packedGroup 2 0xe40fe80050002000c405800b000e1f7c006806f00121fe2006c001101619043d8891508ba1ecc494800b0ff639a47018df903c5001e00086410f6224543dc8a770f6624a400280030002202c269800b000a0cac2ef867f1bee360c88a80070ff6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314781 : (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) p2314781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h26 h32 h43 h44 h52 h56 h58 h59 h61 h64 h90 h91 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4056 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z1410 91),Z2261,Z2843⟩,⟨(R u6 Z650 6),(R (R u32 Z1613 32) u64 64),Z2376,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R (R Z924 u3 3) u27 27),(R (R Z1825 u44 44) u52 52),(R u121 Z2519 121),Z3519⟩,⟨(R u6 Z1076 6),(R u7 Z1974 7),(R Z2721 u61 61),Z3786⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4104,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1462,Z2304,(R (R u56 Z2883 56) u64 64)⟩,⟨(R u71 Z721 71),(R u65 Z1684 65),Z2410,Z3302⟩,⟨Z956,Z1851,Z2568,Z3635⟩,⟨(R u7 Z1120 7),Z2016,(R Z2750 u125 125),Z3831⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4132,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u32 Z1496 32),Z2331,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨(R u1 Z798 1),Z1727,Z2450,Z3339⟩,⟨Z1000,(R Z1900 u69 69),(R (R Z2616 u52 52) u59 59),Z3696⟩,⟨Z1158,(R u57 (R u43 Z2067 43) 57),(R u56 Z2768 56),Z3868⟩⟩,⟨⟨⟨Z613,Z4151,Z613,Z613⟩,(R u91 Z1572 91),Z2356,(R (R Z3182 u61 61) u64 64)⟩,⟨Z858,(R u43 Z1763 43),Z2483,Z3437⟩,⟨Z1043,(R u70 Z1940 70),Z2676,Z3750⟩,⟨(R u121 (R u91 Z1258 91) 121),Z2145,(R u56 Z2807 56),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4061 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1430,(R (R Z2272 u76 76) u107 107),Z2847⟩,⟨(R u70 Z664 70),(R u1 Z1650 1),Z2381,Z3245⟩,⟨(R u91 Z929 91),Z1833,(R u121 Z2528 121),Z3589⟩,⟨(R u70 Z1093 70),(R u71 Z1988 71),(R Z2726 u61 61),Z3792⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z4108,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,Z1471,Z2311,(R u57 Z2927 57)⟩,⟨(R Z735 u75 75),Z1695,Z2418,(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z977 u52 52),Z1869,Z2579,Z3651⟩,⟨(R u7 Z1129 7),(R u56 Z2025 56),(R u56 Z2754 56),Z3837⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u76 76) u90 90),Z4137,(R (R (R Z473 u66 66) u76 76) u90 90),(R (R (R Z473 u66 66) u76 76) u90 90)⟩,Z1517,Z2335,Z3097⟩,⟨(R u65 Z821 65),Z1736,(R (R Z2461 u44 44) u64 64),Z3373⟩,⟨Z1004,(R u6 Z1909 6),Z2624,Z3712⟩,⟨(R u32 Z1174 32),(R u57 Z2081 57),Z2785,Z3876⟩⟩,⟨⟨⟨Z622,Z4156,Z622,Z622⟩,(R u91 Z1578 91),Z2360,Z3199⟩,⟨Z875,Z1778,Z2487,Z3488⟩,⟨(R Z1053 u69 69),(R u70 Z1947 70),Z2683,Z3759⟩,⟨(R u91 Z1353 91),Z2158,(R u56 Z2811 56),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4082,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1445,Z2278,(R Z2854 u120 120)⟩,⟨(R u70 Z673 70),Z1661,Z2385,(R (R Z3258 u123 123) u125 125)⟩,⟨Z937,Z1840,Z2537,Z3606⟩,⟨(R u70 Z1100 70),(R u71 Z1997 71),Z2732,Z3806⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4114,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1479 u125 125),Z2320,(R u121 Z2943 121)⟩,⟨(R u32 Z755 32),Z1707,(R Z2430 u107 107),Z3320⟩,⟨Z984,Z1881,(R Z2588 u122 122),Z3656⟩,⟨(R u71 Z1144 71),Z2039,Z2758,Z3858⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z4141,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R (R Z1533 u90 90) u96 96),Z2340,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z830 65),(R Z1744 u66 66),Z2467,Z3380⟩,⟨(R Z1025 u5 5),(R u6 Z1918 6),Z2636,Z3719⟩,⟨Z1190,(R u121 Z2107 121),Z2796,Z3880⟩⟩,⟨⟨⟨(R Z631 u69 69),Z4161,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1590 32),Z2365,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z895 u66 66) u90 90),(R (R Z1797 u67 67) u107 107),(R u57 Z2496 57),Z3501⟩,⟨Z1057,Z1952,Z2693,Z3763⟩,⟨(R (R u91 (R Z1372 u75 75) 91) u123 123),(R Z2166 u122 122),(R u56 Z2815 56),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4087,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1455,(R Z2300 u61 61),(R u56 Z2862 56)⟩,⟨(R u70 Z679 70),(R u65 Z1676 65),(R u43 Z2393 43),(R (R Z3263 u123 123) u125 125)⟩,⟨Z951,Z1847,(R (R Z2562 u52 52) u58 58),Z3618⟩,⟨Z1110,(R u71 Z2003 71),Z2742,Z3827⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4118,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1484 32),(R Z2327 u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R (R (R Z790 u72 72) u76 76) u96 96),Z1721,Z2435,Z3331⟩,⟨Z991,Z1889,(R Z2593 u122 122),Z3665⟩,⟨(R u71 Z1152 71),(R (R Z2061 u72 72) u120 120),(R u56 Z2764 56),Z3862⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4146,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R u32 Z1543 32),Z2345,Z3178⟩,⟨(R u65 Z837 65),(R u43 Z1754 43),Z2473,Z3388⟩,⟨Z1035,(R u6 Z1924 6),(R Z2644 u123 123),Z3737⟩,⟨Z1216,Z2122,(R Z2802 u120 120),Z3884⟩⟩,⟨⟨(R u6 Z642 6),(R u32 Z1599 32),Z2369,Z3211⟩,⟨Z902,Z1812,(R u57 Z2503 57),Z3512⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),(R Z2698 u120 120),Z3778⟩,⟨(R u32 (R u12 Z1392 12) 32),(R u43 Z2181 43),Z2820,(R (R Z4051 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R Z4057 u26 26) u90 90),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R (R (R Z1427 u76 76) u90 90) u96 96),Z2263,Z2844⟩,⟨(R u6 Z651 6),Z1640,Z2377,(R (R Z3235 u61 61) u64 64)⟩,⟨Z925,Z1826,(R u121 Z2522 121),Z3521⟩,⟨(R u70 Z1086 70),(R u7 Z1976 7),(R Z2722 u61 61),Z3787⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4105,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1465,Z2306,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨(R u71 Z726 71),(R u65 Z1685 65),Z2411,(R (R Z3312 u96 96) u120 120)⟩,⟨(R Z973 u52 52),Z1852,Z2570,Z3641⟩,⟨(R u7 Z1122 7),(R u56 Z2019 56),(R Z2751 u125 125),Z3832⟩⟩,⟨⟨⟨Z454,Z4133,Z454,Z454⟩,(R u32 Z1497 32),Z2332,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u1 Z800 1),Z1730,(R (R Z2456 u44 44) u64 64),Z3341⟩,⟨Z1001,(R Z1901 u69 69),(R (R Z2618 u52 52) u59 59),Z3707⟩,⟨Z1163,(R u57 Z2070 57),Z2770,Z3873⟩⟩,⟨⟨⟨Z616,Z4152,Z616,Z616⟩,(R u91 Z1573 91),Z2357,(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z866 u2 2) u26 26),(R Z1769 u3 3),Z2484,Z3441⟩,⟨Z1045,(R u70 Z1941 70),Z2677,Z3756⟩,⟨(R u121 Z1260 121),Z2147,(R u56 Z2808 56),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4062 u26 26) u90 90),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1433,(R (R Z2273 u76 76) u107 107),Z2849⟩,⟨(R u70 Z667 70),(R u1 Z1653 1),Z2382,Z3246⟩,⟨Z931,Z1834,(R u121 Z2529 121),Z3591⟩,⟨(R u70 Z1095 70),(R u71 Z1991 71),Z2727,Z3801⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4110,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1476 u125 125),Z2313,(R u57 Z2928 57)⟩,⟨Z739,Z1701,Z2422,Z3317⟩,⟨Z979,(R Z1874 u5 5),Z2580,Z3652⟩,⟨(R u7 Z1130 7),(R u56 Z2028 56),(R u56 Z2755 56),Z3839⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z4138,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R (R Z1528 u90 90) u96 96),Z2336,Z3098⟩,⟨(R u65 Z824 65),(R Z1741 u66 66),Z2462,Z3375⟩,⟨Z1013,(R u6 Z1912 6),Z2626,Z3713⟩,⟨(R u56 Z1176 56),(R u121 Z2096 121),Z2786,Z3877⟩⟩,⟨⟨⟨Z625,Z4157,Z625,Z625⟩,(R u91 Z1579 91),Z2361,Z3200⟩,⟨Z878,Z1784,Z2488,Z3489⟩,⟨(R Z1054 u69 69),(R u70 Z1949 70),Z2687,Z3760⟩,⟨(R u91 Z1359 91),Z2161,(R u56 Z2812 56),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4083,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1450 u61 61),Z2280,(R Z2855 u120 120)⟩,⟨(R u70 Z674 70),(R u65 Z1670 65),(R u43 Z2387 43),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u91 Z939 91),Z1841,Z2541,Z3613⟩,⟨(R u70 Z1102 70),(R u71 Z1999 71),Z2736,Z3823⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4115,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1480 u125 125),(R Z2323 u125 125),(R u121 Z2944 121)⟩,⟨(R u32 (R u12 Z758 12) 32),Z1710,(R Z2431 u107 107),Z3321⟩,⟨Z986,Z1883,(R Z2589 u122 122),Z3658⟩,⟨(R u71 Z1146 71),Z2042,Z2759,Z3859⟩⟩,⟨⟨⟨Z580,Z4142,Z580,Z580⟩,Z1534,Z2341,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u65 Z832 65),(R Z1745 u66 66),Z2468,Z3382⟩,⟨(R Z1027 u5 5),(R u6 Z1920 6),Z2639,Z3721⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u121 Z2109 121),Z2797,Z3881⟩⟩,⟨⟨⟨Z633,Z4165,Z633,Z633⟩,(R u32 Z1592 32),Z2366,(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z896 u66 66) u90 90),(R (R Z1798 u67 67) u107 107),(R u57 Z2497 57),Z3505⟩,⟨(R u6 Z1060 6),Z1958,(R Z2694 u120 120),Z3764⟩,⟨(R (R u91 (R Z1373 u75 75) 91) u123 123),(R Z2167 u122 122),Z2817,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4088,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1456,(R Z2301 u61 61),(R u56 Z2863 56)⟩,⟨Z682,(R u65 Z1679 65),(R u43 Z2394 43),Z3291⟩,⟨Z952,Z1848,(R (R Z2563 u52 52) u58 58),Z3619⟩,⟨(R u7 Z1113 7),(R u71 Z2004 71),Z2745,Z3828⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4120,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1485 32),(R Z2328 u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),Z1722,Z2437,Z3333⟩,⟨Z992,Z1890,Z2594,Z3670⟩,⟨(R u71 Z1153 71),(R (R Z2062 u72 72) u120 120),(R u56 Z2765 56),Z3863⟩⟩,⟨⟨⟨Z609,Z4147,Z609,Z609⟩,Z1549,Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z840,(R u43 Z1757 43),Z2478,Z3390⟩,⟨Z1037,(R u6 Z1925 6),(R Z2645 u123 123),Z3739⟩,⟨(R u57 Z1234 57),(R (R Z2138 u44 44) u58 58),(R Z2803 u120 120),Z3885⟩⟩,⟨⟨(R u6 Z644 6),(R (R u32 Z1609 32) u64 64),Z2371,Z3231⟩,⟨Z905,(R (R Z1820 u44 44) u52 52),(R u57 Z2505 57),Z3514⟩,⟨(R u6 Z1071 6),(R u7 Z1968 7),(R Z2699 u120 120),Z3780⟩,⟨(R u32 Z1393 32),(R u43 (R u11 Z2188 11) 43),Z2823,(R (R Z4052 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4058 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1428,Z2266,Z2845⟩,⟨(R u6 Z653 6),(R u1 Z1644 1),Z2378,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u91 Z926 91),Z1827,(R u121 Z2523 121),Z3524⟩,⟨(R u70 Z1089 70),(R u7 Z1977 7),(R Z2724 u61 61),Z3789⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4106,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1466,Z2307,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨(R u71 Z727 71),Z1687,Z2412,(R (R Z3314 u96 96) u120 120)⟩,⟨(R Z974 u52 52),Z1860,Z2571,Z3642⟩,⟨(R u7 Z1124 7),Z2022,(R Z2752 u125 125),Z3833⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u76 76) u90 90),Z4134,(R (R (R Z468 u66 66) u76 76) u90 90),(R (R (R Z468 u66 66) u76 76) u90 90)⟩,(R Z1506 u26 26),Z2333,Z3095⟩,⟨(R u1 Z804 1),Z1731,(R (R Z2458 u44 44) u64 64),Z3351⟩,⟨Z1002,(R Z1903 u69 69),(R (R Z2619 u52 52) u59 59),Z3708⟩,⟨(R u32 Z1168 32),(R u57 (R u43 Z2076 43) 57),Z2771,Z3874⟩⟩,⟨⟨⟨Z618,Z4153,Z618,Z618⟩,Z1575,Z2358,(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R Z870 u2 2) u26 26),Z1773,Z2485,Z3443⟩,⟨Z1048,(R u70 Z1944 70),Z2681,Z3757⟩,⟨(R u121 Z1261 121),Z2148,(R u56 Z2809 56),Z4037⟩⟩⟩,⟨⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z1434,(R (R Z2274 u76 76) u107 107),Z2850⟩,⟨(R u70 Z668 70),(R u1 Z1656 1),(R u43 Z2383 43),Z3247⟩,⟨(R u91 Z933 91),Z1837,(R u121 Z2531 121),Z3602⟩,⟨(R u70 Z1097 70),(R u71 Z1993 71),Z2729,Z3803⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4111,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1477 u125 125),Z2315,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u32 (R u12 Z751 12) 32),Z1704,Z2424,Z3318⟩,⟨Z980,(R Z1875 u5 5),Z2583,Z3653⟩,⟨Z1132,(R Z2033 u8 8),(R u56 Z2756 56),Z3840⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z4139,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R (R Z1529 u90 90) u96 96),Z2337,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u65 Z826 65),(R Z1742 u66 66),Z2463,Z3376⟩,⟨Z1019,(R u6 Z1914 6),Z2627,Z3716⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u121 Z2098 121),Z2787,Z3878⟩⟩,⟨⟨⟨(R Z627 u69 69),Z4159,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1584 u96 96),Z2362,Z3204⟩,⟨Z884,(R (R Z1794 u67 67) u107 107),(R u57 Z2490 57),Z3495⟩,⟨(R Z1055 u69 69),(R u70 Z1950 70),Z2688,Z3761⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z2164 u122 122),(R u56 Z2813 56),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4084,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1451 u61 61),(R Z2297 u61 61),(R Z2856 u120 120)⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),(R u43 Z2388 43),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u91 Z942 91),Z1842,Z2547,Z3615⟩,⟨(R u70 Z1103 70),(R u71 Z2000 71),Z2738,Z3824⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4116,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1481,(R Z2325 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z769,(R Z1715 u2 2),(R Z2433 u107 107),Z3327⟩,⟨Z988,Z1884,(R Z2591 u122 122),Z3661⟩,⟨(R u71 Z1148 71),Z2048,Z2761,Z3860⟩⟩,⟨⟨⟨Z590,Z4144,Z590,Z590⟩,(R u32 Z1536 32),Z2342,(R Z3104 u122 122)⟩,⟨(R u65 Z834 65),Z1746,Z2469,Z3384⟩,⟨Z1032,(R u6 Z1921 6),(R Z2641 u123 123),Z3733⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R Z2112 u107 107),(R Z2800 u120 120),Z3882⟩⟩,⟨⟨⟨(R u6 Z635 6),Z4166,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1593 32),Z2367,(R Z3208 u125 125)⟩,⟨(R (R Z897 u66 66) u90 90),Z1799,(R u57 Z2499 57),Z3506⟩,⟨(R u6 Z1063 6),(R u7 Z1962 7),(R Z2695 u120 120),Z3775⟩,⟨(R (R u91 (R Z1374 u75 75) 91) u123 123),(R Z2168 u122 122),Z2818,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4089,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1457,(R Z2302 u61 61),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨(R u71 Z714 71),(R u65 Z1681 65),(R u43 Z2399 43),Z3293⟩,⟨Z953,Z1849,(R (R Z2565 u52 52) u58 58),Z3625⟩,⟨(R u7 Z1116 7),Z2005,(R Z2747 u125 125),Z3829⟩⟩,⟨⟨⟨(R Z417 u75 75),Z4121,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1490,Z2329,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z792,Z1724,Z2439,Z3335⟩,⟨Z995,Z1892,Z2613,Z3689⟩,⟨(R u71 Z1155 71),(R (R Z2063 u72 72) u120 120),(R u56 Z2766 56),Z3864⟩⟩,⟨⟨⟨Z610,Z4148,Z610,Z610⟩,(R (R Z1560 u15 15) u27 27),Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z845,Z1758,Z2480,Z3433⟩,⟨Z1039,(R u70 Z1935 70),(R Z2646 u123 123),Z3743⟩,⟨(R u121 (R u91 Z1255 91) 121),(R (R Z2140 u44 44) u58 58),(R Z2805 u120 120),Z3886⟩⟩,⟨⟨(R u6 Z647 6),(R (R u32 Z1610 32) u64 64),Z2372,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z911,(R (R Z1823 u44 44) u52 52),(R u57 Z2506 57),Z3515⟩,⟨(R u6 Z1073 6),(R u7 Z1971 7),Z2700,Z3782⟩,⟨(R u32 (R u12 Z1394 12) 32),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2824,(R (R Z4054 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4060 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1429,(R (R Z2271 u76 76) u107 107),Z2846⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),Z2379,(R (R Z3237 u59 59) u61 61)⟩,⟨Z928,Z1828,(R u121 Z2525 121),Z3539⟩,⟨(R u70 Z1091 70),(R u7 Z1978 7),(R Z2725 u61 61),Z3791⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4107,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1468,Z2309,(R u57 Z2926 57)⟩,⟨(R u71 Z732 71),Z1693,Z2416,(R (R Z3315 u96 96) u120 120)⟩,⟨(R Z976 u52 52),Z1866,Z2573,Z3645⟩,⟨(R u7 Z1127 7),(R u56 Z2023 56),Z2753,Z3835⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u76 76) u90 90),Z4135,(R (R (R Z471 u66 66) u76 76) u90 90),(R (R (R Z471 u66 66) u76 76) u90 90)⟩,Z1516,Z2334,Z3096⟩,⟨(R u1 Z806 1),Z1733,(R (R Z2460 u44 44) u64 64),Z3372⟩,⟨Z1003,Z1905,Z2621,Z3710⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u57 (R u43 Z2078 43) 57),Z2784,Z3875⟩⟩,⟨⟨⟨Z619,Z4155,Z619,Z619⟩,Z1576,Z2359,Z3198⟩,⟨Z872,Z1775,Z2486,Z3446⟩,⟨(R Z1051 u69 69),(R u70 Z1946 70),Z2682,Z3758⟩,⟨(R u91 Z1350 91),Z2154,(R u56 Z2810 56),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4079,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1439,Z2276,(R Z2853 u120 120)⟩,⟨(R u70 Z670 70),(R u1 Z1659 1),Z2384,Z3257⟩,⟨(R u91 Z935 91),Z1839,(R u121 Z2532 121),Z3603⟩,⟨(R u70 Z1099 70),(R u71 Z1994 71),Z2730,Z3805⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4112,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1478 u125 125),Z2317,(R u121 Z2942 121)⟩,⟨(R u12 Z752 12),Z1705,(R Z2429 u107 107),Z3319⟩,⟨Z981,Z1880,Z2586,Z3654⟩,⟨(R u71 Z1142 71),Z2038,(R u56 Z2757 56),Z3854⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),Z4140,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R (R Z1530 u90 90) u96 96),Z2339,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u65 Z828 65),(R Z1743 u66 66),Z2464,Z3378⟩,⟨Z1022,(R u6 Z1915 6),Z2630,Z3718⟩,⟨(R u56 (R u32 Z1181 32) 56),(R u121 Z2100 121),Z2788,Z3879⟩⟩,⟨⟨⟨(R Z628 u69 69),Z4160,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1588 32),Z2363,(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z892 u66 66) u90 90),(R (R Z1796 u67 67) u107 107),(R u57 Z2493 57),Z3500⟩,⟨(R Z1056 u69 69),(R u70 Z1951 70),Z2689,Z3762⟩,⟨(R (R u91 (R Z1371 u75 75) 91) u123 123),Z2165,(R u56 Z2814 56),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4085,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R Z2857 u120 120)⟩,⟨(R u70 Z677 70),(R u65 Z1675 65),Z2390,(R Z3261 u125 125)⟩,⟨(R Z947 u67 67),Z1846,Z2560,Z3616⟩,⟨Z1105,(R u71 Z2002 71),Z2739,Z3826⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4117,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1483 32),(R Z2326 u125 125),Z3052⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),(R Z1716 u2 2),(R Z2434 u107 107),Z3328⟩,⟨Z990,Z1886,(R Z2592 u122 122),Z3663⟩,⟨(R u71 Z1150 71),(R (R Z2060 u72 72) u120 120),Z2762,Z3861⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z4145,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u32 Z1538 32),Z2343,Z3158⟩,⟨(R u65 Z835 65),(R u43 Z1751 43),Z2471,Z3385⟩,⟨Z1034,(R u6 Z1923 6),(R Z2642 u123 123),Z3735⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),Z2117,(R Z2801 u120 120),Z3883⟩⟩,⟨⟨⟨(R u6 Z638 6),Z4167,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1595 32),Z2368,(R (R Z3209 u122 122) u125 125)⟩,⟨Z898,Z1800,(R u57 Z2502 57),Z3510⟩,⟨(R u6 Z1065 6),(R u7 Z1965 7),(R Z2696 u120 120),Z3776⟩,⟨Z1375,(R Z2169 u122 122),Z2819,(R (R Z4049 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4102,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1460,Z2303,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨(R u71 Z720 71),(R u65 Z1682 65),(R Z2406 u15 15),Z3296⟩,⟨Z954,Z1850,(R (R Z2567 u52 52) u58 58),Z3632⟩,⟨(R u7 Z1118 7),Z2011,(R Z2748 u125 125),Z3830⟩⟩,⟨⟨⟨Z421,Z4122,Z421,Z421⟩,Z1491,Z2330,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u1 Z795 1),Z1725,Z2444,Z3337⟩,⟨Z998,Z1895,(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨(R u71 Z1156 71),Z2064,(R u56 Z2767 56),Z3866⟩⟩,⟨⟨⟨Z612,Z4150,Z612,Z612⟩,(R u91 Z1571 91),Z2353,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z849,(R u43 Z1760 43),Z2482,Z3434⟩,⟨Z1041,(R u70 Z1938 70),Z2675,Z3749⟩,⟨(R u121 (R u91 Z1257 91) 121),(R (R Z2141 u44 44) u58 58),Z2806,(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨(R u6 Z648 6),(R (R u32 Z1612 32) u64 64),Z2374,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z919 u3 3) u27 27),(R (R Z1824 u44 44) u52 52),(R u121 Z2516 121),Z3517⟩,⟨(R u6 Z1074 6),(R u7 Z1973 7),Z2703,Z3784⟩,⟨(R u12 Z1395 12),Z2260,Z2832,(R (R Z4055 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314781 ok2314781)
