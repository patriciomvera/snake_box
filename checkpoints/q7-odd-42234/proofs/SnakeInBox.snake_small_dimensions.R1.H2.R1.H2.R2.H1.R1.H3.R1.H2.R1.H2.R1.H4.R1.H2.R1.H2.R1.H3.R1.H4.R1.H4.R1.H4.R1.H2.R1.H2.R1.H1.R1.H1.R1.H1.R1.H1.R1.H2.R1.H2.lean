import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2170925 : Store4 := (node (node (node (node (node (lf 286739) (lf 3691405331) (lf 5973385241) (lf 3309867)) (node (lf 18143619768341) (lf 34088820293658) (lf 468429893160960036) (lf 116560312827956)) (node (lf 12013854883) (lf 1613893) (lf 130857655943338) (lf 128658162139236)) (node (lf 129205167038635) (lf 13758980293) (lf 16510501042) (lf 129205167038635))) (node (node (lf 368669) (lf 30789882757140) (lf 14698569931) (lf 3244363)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 131407143297191) (lf 131953610063926)) (node (lf 125905692565667) (lf 125908377247941) (lf 62129856897071) (lf 125905692565667)) (node (lf 1450157) (lf 16040730831) (lf 140203706269886) (lf 1450157))) (node (node (lf 1812127763) (lf 1515577) (lf 69825364451407) (lf 3187075)) (node (lf 6375596055) (lf 106115691372719) (lf 62129454227497) (lf 125357211287616)) (node (lf 10846928735012546469922) (lf 3837319128084159971336) (lf 132507192058031) (lf 10846928735012546469922)) (node (lf 16040468655) (lf 132505178595529) (lf 3244301) (lf 16040468655))) (node (node (lf 46732801187861) (lf 3825541145) (lf 53332220182560) (lf 100066832859176)) (node (lf 53330676293661) (lf 35738289111072) (lf 132506789159081) (lf 128657088397396)) (node (lf 128104447402149) (lf 58829979639883) (lf 508967238281003056) (lf 128104447402149)) (node (lf 132503030849709) (lf 981901281160872082) (lf 3277079) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 12282405043) (lf 119311307448473) (lf 3227955)) (node (lf 101715094462601) (lf 1581243) (lf 15571132580) (lf 126455917625396)) (node (lf 29139809902627) (lf 46734412161093) (lf 59930565189709) (lf 131956831289446)) (node (lf 1053937981860438178) (lf 1679557) (lf 139654554501302) (lf 1053937981860438178))) (node (node (lf 1679533) (lf 1499191) (lf 1794261) (lf 3277139)) (node (lf 119857371898002) (lf 69823350956079) (lf 1108013067185733798) (lf 116560715481146)) (node (lf 125906229502117) (lf 1630279) (lf 61030076833871) (lf 125906229502117)) (node (lf 3288719399) (lf 14966972615) (lf 3195139) (lf 3288719399))) (node (node (lf 10403111059) (lf 35737953558569) (lf 140202833862863) (lf 100065759117336)) (node (lf 12819112095) (lf 140200686117023) (lf 7584161865) (lf 139650862661696)) (node (lf 100617059377319) (lf 128106595147913) (lf 131407411994831) (lf 100617059377319)) (node (lf 12819226791) (lf 1728595) (lf 3162383) (lf 12819226791))) (node (node (lf 117110136283283) (lf 106115288719513) (lf 6778806307) (lf 116559507521576)) (node (lf 106113677910169) (lf 1597507) (lf 1080992019110232232) (lf 1835104)) (node (lf 8560081976655523119240) (lf 129207314784459) (lf 132507124957392) (lf 8560081976655523119240)) (node (lf 132503030833321) (lf 48384216547348) (lf 3178785) (lf 132503030833321)))) (node (node (node (lf 1122313) (lf 12282388643) (lf 52232909905995) (lf 3178821)) (node (lf 7969822186296669536392) (lf 1581237) (lf 61029808365607) (lf 102266795671606)) (node (lf 55528357437477) (lf 11953868503918762827842) (lf 13429734148749316948012) (lf 139654083887216)) (node (lf 3020251173) (lf 7449747535) (lf 8523726910) (lf 3020251173))) (node (node (lf 1695903) (lf 252231819058266134) (lf 1745101) (lf 3178861)) (node (lf 2214830101) (lf 69823216705591) (lf 7047274597) (lf 126456320278586)) (node (lf 1368103) (lf 1468216364308684866) (lf 69826438291535) (lf 1368103)) (node (lf 4228243499) (lf 62128917192783) (lf 3293443) (lf 4228243499))) (node (node (lf 1220629) (lf 35737953542169) (lf 1008928926708908190) (lf 1245208)) (node (lf 14966579355) (lf 140200551866527) (lf 128108608659657) (lf 125357748158536)) (node (lf 127005875298467) (lf 8560262142083443769540) (lf 140203773452495) (lf 127005875298467)) (node (lf 62126769446959) (lf 6107586627) (lf 3293455) (lf 62126769446959))) (node (node (lf 1252017190694215698) (lf 864792845495992488) (lf 7181459523) (lf 126455112319016)) (node (lf 2885984291) (lf 6644342851) (lf 495455339820105802) (lf 1966192)) (node (lf 1400875) (lf 1053955576194228418) (lf 132506722107568) (lf 1400875)) (node (lf 1080961229026328744) (lf 14564368595) (lf 3162407) (lf 1080961229026328744)))) (node (node (node (lf 110512261243017) (lf 6863008549520194945170) (lf 50033282596890) (lf 3211591)) (node (lf 50031738724379) (lf 1564735) (lf 495453140528414758) (lf 123157516910646)) (node (lf 10773348923201055662114) (lf 125908377182403) (lf 62129856929871) (lf 10773348923201055662114)) (node (lf 11879686315) (lf 7449862223) (lf 140203773386943) (lf 11879686315))) (node (node (lf 1543675923) (lf 9076653869361651925142) (lf 69825498701915) (lf 3285391)) (node (lf 4228128799) (lf 69823216672799) (lf 62129454243881) (lf 109964048269376)) (node (lf 56628540153895) (lf 127007486173379) (lf 132507192090855) (lf 56628540153895)) (node (lf 7449600047) (lf 62128917192777) (lf 3211529) (lf 7449600047))) (node (node (lf 46732801122323) (lf 3825639449) (lf 53332622901328) (lf 128653061865496)) (node (lf 8191210140627843104918) (lf 9371810785588751483038) (lf 128108608430249) (lf 1736788)) (node (lf 1384489) (lf 8560262142083443769480) (lf 9372026984762097385646) (lf 1384489)) (node (lf 62126769446953) (lf 14295916739) (lf 3227925) (lf 62126769446953))) (node (node (lf 100615985488019) (lf 34638576115755) (lf 55531981545509) (lf 100067638165556)) (node (lf 6644097059) (lf 13624713411) (lf 495454789460115498) (lf 128657893703776)) (node (lf 10994520702001000833058) (lf 5436448837) (lf 6577340466) (lf 10994520702001000833058)) (node (lf 3557187619) (lf 53332287332425) (lf 3162411) (lf 3557187619))))) (node (node (node (node (lf 548883) (lf 3959840803) (lf 6510288969) (lf 3178801)) (node (lf 18143619751945) (lf 32438948806682) (lf 486444291670442020) (lf 1474612)) (node (lf 12013887651) (lf 55530236715075) (lf 62129722712165) (lf 131956697071716)) (node (lf 129205167055019) (lf 1679563) (lf 17114783975) (lf 129205167055019))) (node (node (lf 630813) (lf 252230719546621972) (lf 999919527894007962) (lf 3342667)) (node (lf 120409073901723) (lf 35738356211759) (lf 1108016365787996358) (lf 139650191573046)) (node (lf 125906229436579) (lf 954875284611965122) (lf 69826572574799) (lf 125906229436579)) (node (lf 1417381) (lf 13893198023) (lf 1148553160883421374) (lf 1417381))) (node (node (lf 10134659219) (lf 35737953558581) (lf 69825364451359) (lf 3219847)) (node (lf 6375858207) (lf 106115691372703) (lf 7047258185) (lf 126456722931776)) (node (lf 10847144907794660253730) (lf 3837319128084159954952) (lf 140203907735759) (lf 10847144907794660253730)) (node (lf 11745452199) (lf 132505178579145) (lf 3260685) (lf 11745452199))) (node (node (lf 10182836931263069331474) (lf 101717107974313) (lf 6913040483) (lf 102265856147496)) (node (lf 53330676293657) (lf 292768064398032928) (lf 1080992019110461640) (lf 131955623329876)) (node (lf 128105521160357) (lf 58829979607107) (lf 508967238280806448) (lf 128105521160357)) (node (lf 106114751783081) (lf 1744981) (lf 3195163) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 12148170915) (lf 123159866671304) (lf 3277119)) (node (lf 119309428007063) (lf 1532085) (lf 127558718357668) (lf 128654940913716)) (node (lf 55528088969251) (lf 55530505183301) (lf 59930565189677) (lf 139653412798566)) (node (lf 1053944579064430763) (lf 1695823) (lf 2089087) (lf 1053944579064430763))) (node (node (lf 1671340) (lf 34638307680295) (lf 1794253) (lf 3277151)) (node (lf 119859250970779) (lf 69823350956063) (lf 1108016365720617126) (lf 1523770)) (node (lf 810742502202319010) (lf 56629748359235) (lf 61030076833839) (lf 810742502202319010)) (node (lf 4228259887) (lf 16040714439) (lf 3219847) (lf 4228259887))) (node (node (lf 12013723795) (lf 4362543159) (lf 140202833862815) (lf 102264782405656)) (node (lf 14966595743) (lf 105015911309471) (lf 7584161833) (lf 116561655005256)) (node (lf 127005338443943) (lf 128107132035269) (lf 131407411994799) (lf 127005338443943)) (node (lf 16040452263) (lf 6107603027) (lf 3211535) (lf 16040452263))) (node (node (lf 117110136316053) (lf 101717107875993) (lf 7181492323) (lf 1376296)) (node (lf 123708011454617) (lf 4765294659) (lf 1080992018976014504) (lf 1867876)) (node (lf 8560118005452542083208) (lf 129207314800843) (lf 132507124957360) (lf 8560118005452542083208)) (node (lf 132504104607917) (lf 396363501956268052) (lf 3277089) (lf 132504104607917)))) (node (node (node (lf 145138219417609) (lf 12282388627) (lf 52232909905947) (lf 3227973)) (node (lf 7969822190145161576584) (lf 1581229) (lf 56631493189671) (lf 105565330604086)) (node (lf 55528894308389) (lf 11953940561512800755778) (lf 1957999) (lf 55528894308389)) (node (lf 3288703013) (lf 7449731147) (lf 8523595838) (lf 3288703013))) (node (node (lf 1695919) (lf 105015777091735) (lf 123159933780172) (lf 3195245)) (node (lf 1302559) (lf 69823216705583) (lf 57731273498665) (lf 128655343566906)) (node (lf 30239321546787) (lf 113812943986883) (lf 69826438291503) (lf 30239321546787)) (node (lf 7449468971) (lf 53331750395977) (lf 3326211) (lf 7449468971))) (node (node (lf 29138736029715) (lf 4362543157) (lf 1144037465621381278) (lf 123155503644696)) (node (lf 12819095703) (lf 140200551833775) (lf 128108608659625) (lf 126457259802696)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 140203773452463) (lf 127005875364007)) (node (lf 35737416605737) (lf 6107586579) (lf 3326223) (lf 35737416605737))) (node (node (lf 87421443301523) (lf 833265998702641304) (lf 7181459491) (lf 128654135607336)) (node (lf 3422855203) (lf 5033746499) (lf 495455339820105770) (lf 2080894)) (node (lf 58827831877675) (lf 1679437) (lf 811091) (lf 58827831877675)) (node (lf 1466419) (lf 14295916741) (lf 3211559) (lf 1466419)))) (node (node (node (lf 11275534473) (lf 1482805) (lf 14967070931) (lf 3227975)) (node (lf 50031738740763) (lf 35738356244535) (lf 468430992672604198) (lf 125356540198966)) (node (lf 95119098552483) (lf 117111747322053) (lf 62129856929839) (lf 95119098552483)) (node (lf 11611234469) (lf 14027448523) (lf 140204243271902) (lf 11611234469))) (node (node (lf 1812111379) (lf 9076626847213796245654) (lf 53332690034719) (lf 3309935)) (node (lf 6375612447) (lf 96111964126363120197550110) (lf 7047274569) (lf 116561118134336)) (node (lf 56628003266595) (lf 113263121064130) (lf 140203907735787) (lf 56628003266595)) (node (lf 4058562945784431853606) (lf 12396644407632502292552) (lf 3227913) (lf 4058562945784431853606))) (node (node (lf 29139004497941) (lf 35737953443865) (lf 53332622901280) (lf 131951596797976)) (node (lf 1318945) (lf 1581121) (lf 132506789388489) (lf 123159530176596)) (node (lf 3837174995301750325284) (lf 8560262142083443753096) (lf 1974385) (lf 3837174995301750325284)) (node (lf 11215908654132681343016) (lf 14295916691) (lf 3277077) (lf 11215908654132681343016))) (node (node (lf 86871620378770) (lf 34638576115739) (lf 59930162274341) (lf 102266661453876)) (node (lf 11208532131) (lf 14161584323) (lf 15973834954) (lf 131956428636256)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 2023635) (lf 10994736874783114616866)) (node (lf 3557187603) (lf 6510288981) (lf 3195179) (lf 3557187603))))) (node (node (node (node (lf 548899) (lf 3959840787) (lf 53332287234073) (lf 3244337)) (node (lf 3246879176145877778452) (lf 12550824107) (lf 486445941139210276) (lf 123157382692916)) (node (lf 801734203301724323) (lf 46734412128323) (lf 62129722712141) (lf 139653278580836)) (node (lf 129205167022243) (lf 14027432133) (lf 17114783927) (lf 129205167022243))) (node (node (lf 630829) (lf 30789882642452) (lf 15101288661) (lf 3178833)) (node (lf 120409073868947) (lf 35738356211743) (lf 1108016365787996326) (lf 105565599039546)) (node (lf 125905692598437) (lf 1026937276964839618) (lf 69826572574767) (lf 125905692598437)) (node (lf 1433647) (lf 14966972619) (lf 3162371) (lf 1433647))) (node (node (lf 10403094675) (lf 31339772813337) (lf 12913153249393756454942) (lf 92369177608216)) (node (lf 10805829787) (lf 140200686117047) (lf 7047258153) (lf 128655746220096)) (node (lf 100616656707747) (lf 114912455614661) (lf 140203907735727) (lf 100616656707747)) (node (lf 12819226795) (lf 1008921229322191048) (lf 3293453) (lf 12819226795))) (node (node (lf 10182981046451145187346) (lf 101717107974297) (lf 7181475939) (lf 105564391079976)) (node (lf 10625612834976808796184) (lf 35737886392352) (lf 1080992019110461608) (lf 139652204838996)) (node (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 508967238012370992) (lf 6789194545579406164104)) (node (lf 132503030849705) (lf 46734814781461) (lf 3244315) (lf 132503030849705)))) (node (node (node (lf 1597603) (lf 12148170899) (lf 123159866671256) (lf 3309887)) (node (lf 6789122479188201341064) (lf 1532077) (lf 15369535652) (lf 131953475846196)) (node (lf 55528894275619) (lf 55531042054213) (lf 62129722662989) (lf 131957099724906)) (node (lf 1417261) (lf 5436465223) (lf 69826438225983) (lf 1417261))) (node (node (lf 148439304618014) (lf 279253966913945638) (lf 1843413) (lf 3318163)) (node (lf 2214830107) (lf 34638576148527) (lf 1908841) (lf 123157785346106)) (node (lf 1026915284316102818) (lf 56630151028807) (lf 69826438324303) (lf 1026915284316102818)) (node (lf 7449485359) (lf 16040845519) (lf 3227907) (lf 7449485359))) (node (node (lf 14161207443) (lf 3825655849) (lf 140202699612367) (lf 105563317338136)) (node (lf 10671579287) (lf 140200551866551) (lf 7047028777) (lf 1638472)) (node (lf 127005875314855) (lf 128107668906181) (lf 140203773485263) (lf 127005875314855)) (node (lf 16040583343) (lf 5704933443) (lf 3244303) (lf 16040583343))) (node (node (lf 116560313360530) (lf 101716973658265) (lf 6913024067) (lf 123156577386536)) (node (lf 123158188531870) (lf 5033730115) (lf 1925227) (lf 1884262)) (node (lf 8560118009301034123400) (lf 129207314768067) (lf 1085498367650955440) (lf 8560118009301034123400)) (node (lf 132504104607913) (lf 46734747664404) (lf 3178789) (lf 132504104607913)))) (node (node (node (lf 145140366901257) (lf 12550824099) (lf 51683154083914) (lf 3342661)) (node (lf 7969822190145161560200) (lf 1482925) (lf 61029808136231) (lf 116560447045686)) (node (lf 55528894341157) (lf 117111478853827) (lf 62129856929895) (lf 55528894341157)) (node (lf 7315267629) (lf 6375989319) (lf 69826371108926) (lf 7315267629))) (node (node (lf 13825851550) (lf 7010591510958326464662) (lf 1826911) (lf 3309933)) (node (lf 2214846491) (lf 69823216705567) (lf 7584161895) (lf 131953878499386)) (node (lf 56627600613411) (lf 127007083520195) (lf 110620845065368920025317422) (lf 56627600613411)) (node (lf 4228243495) (lf 62127843418185) (lf 3350935) (lf 4228243495))) (node (node (lf 46730922074131) (lf 31339638497305) (lf 1843297) (lf 125354526933016)) (node (lf 14966579351) (lf 140200551833759) (lf 132506789404873) (lf 128656283091016)) (node (lf 819750800968704162) (lf 8560226109437932765320) (lf 8855513644349823500462) (lf 819750800968704162)) (node (lf 62125695672361) (lf 12470404363979179180050) (lf 3178773) (lf 62125695672361))) (node (node (lf 100615582834835) (lf 864792845361676440) (lf 106993846205060452603936802) (lf 131952670539816)) (node (lf 2886000675) (lf 5570617411) (lf 495455339819909162) (lf 125359358771296)) (node (lf 58827831894059) (lf 5167996997) (lf 811059) (lf 58827831894059)) (node (lf 3691421747) (lf 972894631594852500) (lf 3227943) (lf 3691421747)))) (node (node (node (lf 13423018121) (lf 29140480991253) (lf 14967070923) (lf 3342663)) (node (lf 50031738707987) (lf 35738356244527) (lf 495452590436827174) (lf 126456051843126)) (node (lf 125905424130211) (lf 125907840344261) (lf 69826572574823) (lf 125905424130211)) (node (lf 1417387) (lf 14027448519) (lf 140204243271870) (lf 1417387))) (node (node (lf 3422724115) (lf 9076653869361651826838) (lf 69825498701903) (lf 3342703)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 7047274537) (lf 1572928)) (node (lf 56628540137507) (lf 1646665) (lf 140203907735783) (lf 56628540137507)) (node (lf 11879702695) (lf 12396716465226540220488) (lf 3178765) (lf 11879702695))) (node (node (lf 46731190542357) (lf 4362543145) (lf 53332622835744) (lf 139648178307096)) (node (lf 53330676293663) (lf 35738356162593) (lf 132506789388457) (lf 125358553464916)) (node (lf 3837174995301750308872) (lf 1663051) (lf 62129856946225) (lf 3837174995301750308872)) (node (lf 11216124826914795126824) (lf 14698569923) (lf 3211543) (lf 11216124826914795126824))) (node (node (lf 100066162565266) (lf 32439015923739) (lf 486445941139456068) (lf 105565196386356)) (node (lf 11476967587) (lf 13624729795) (lf 15973834922) (lf 139653010145376)) (node (lf 102815948431523) (lf 7315497029) (lf 2023603) (lf 102815948431523)) (node (lf 3959873587) (lf 53332287332377) (lf 3244331) (lf 3959873587))))) (node (node (node (node (lf 141841429446674) (lf 92484965266054652776169490) (lf 6510288921) (lf 3195187)) (node (lf 3246879176145877762056) (lf 855786745484361882) (lf 15571132612) (lf 125356405981236)) (node (lf 1351717) (lf 55531042021443) (lf 62129722712109) (lf 128658296356966)) (node (lf 837765199746654370) (lf 1712333) (lf 16577781943) (lf 837765199746654370))) (node (node (lf 147339658756124) (lf 828761849185206420) (lf 1843419) (lf 3244369)) (node (lf 102265185853586) (lf 69823350956087) (lf 1071984270166769830) (lf 109963645616186)) (node (lf 125906229469349) (lf 1026937276964864197) (lf 69826438324327) (lf 125906229469349)) (node (lf 3288719403) (lf 16040714443) (lf 3187075) (lf 3288719403))) (node (node (lf 12013707411) (lf 3825655861) (lf 140202833862875) (lf 98966247473176)) (node (lf 10805829783) (lf 140200686117039) (lf 57731139051561) (lf 131954281152576)) (node (lf 127004935774371) (lf 128107668906183) (lf 140203773485287) (lf 127004935774371)) (node (lf 16040452267) (lf 1080987069898670284) (lf 3326221) (lf 16040452267))) (node (node (lf 117108257235091) (lf 106115288719529) (lf 6778806339) (lf 109962437656616)) (node (lf 10625756950164884652056) (lf 869299194036617376) (lf 1049465172316979368) (lf 1785946)) (node (lf 8560118009301034123428) (lf 12175328513094859710530) (lf 508966138500743216) (lf 8560118009301034123428)) (node (lf 106114751766697) (lf 48384216547396) (lf 3277083) (lf 106114751766697)))) (node (node (node (lf 13020446866) (lf 12550856883) (lf 1794139) (lf 3350935)) (node (lf 7969714099905612644488) (lf 12953493677) (lf 1892455) (lf 139650057355316)) (node (lf 29140078370853) (lf 55531042086981) (lf 62129722662957) (lf 139653681234026)) (node (lf 3288703019) (lf 6376005711) (lf 8523726942) (lf 3288703019))) (node (node (lf 1433759) (lf 279253966913945622) (lf 1843405) (lf 3309923)) (node (lf 1946378261) (lf 34638576148511) (lf 62129454243941) (lf 125356808634426)) (node (lf 1026919682631049378) (lf 56630151012419) (lf 69826438324271) (lf 1026919682631049378)) (node (lf 3154468903) (lf 53331750412365) (lf 3260675) (lf 3154468903))) (node (node (lf 7748434236364146507923) (lf 35737953542185) (lf 140202699612319) (lf 116558433779736)) (node (lf 12819095707) (lf 140200551866543) (lf 132506789404901) (lf 123158724870216)) (node (lf 100617059360931) (lf 128106595131529) (lf 140203773485231) (lf 100617059360931)) (node (lf 1450033) (lf 5704933395) (lf 3260687) (lf 1450033))) (node (node (lf 1237015) (lf 106115288604825) (lf 6913024035) (lf 125355600674856)) (node (lf 2617548835) (lf 5570601027) (lf 61030076801067) (lf 1917034)) (node (lf 8560118009301034107016) (lf 981897982156300482) (lf 132507124760752) (lf 8560118009301034107016)) (node (lf 864788446912544936) (lf 48384216432660) (lf 3227941) (lf 864788446912544936)))) (node (node (node (lf 145140367032329) (lf 12550824083) (lf 51683154083866) (lf 3162439)) (node (lf 1269787) (lf 105565599989932) (lf 495453140528414790) (lf 1490998)) (node (lf 10773132750418941878306) (lf 125907571876035) (lf 69826572574827) (lf 10773132750418941878306)) (node (lf 7315234853) (lf 7449731143) (lf 140204310257855) (lf 7315234853))) (node (node (lf 1204243) (lf 9076653869361651925158) (lf 53332690034767) (lf 3342701)) (node (lf 2214846487) (lf 69823216672815) (lf 62129454243913) (lf 139650460008506)) (node (lf 56628003282983) (lf 127007486189767) (lf 110621361574202983892762670) (lf 56628003282983)) (node (lf 7449468967) (lf 62128917192781) (lf 3178761) (lf 7449468967))) (node (node (lf 46731190509587) (lf 3825639465) (lf 53332689952801) (lf 126454038577176)) (node (lf 14966841503) (lf 7084410014100092207262) (lf 132506789404841) (lf 131954818023496)) (node (lf 1035923583082487970) (lf 8560262138234951729288) (lf 9372026984762365821102) (lf 1035923583082487970)) (node (lf 62126769446957) (lf 14698586323) (lf 3195157) (lf 62126769446957))) (node (node (lf 100615985504407) (lf 1531963) (lf 1876069) (lf 139649252048936)) (node (lf 3422871587) (lf 13356277955) (lf 486447590205374506) (lf 126458870415456)) (node (lf 58827831861283) (lf 7315497035) (lf 679987) (lf 58827831861283)) (node (lf 3959857203) (lf 1777753) (lf 3309863) (lf 3959857203)))) (node (node (node (lf 13423149193) (lf 30789882757156) (lf 14967070875) (lf 3195211)) (node (lf 10404224882845128286226) (lf 35738356244511) (lf 131407277777063) (lf 128655075131446)) (node (lf 99517413499043) (lf 125908377215173) (lf 62129856897103) (lf 99517413499043)) (node (lf 11879686309) (lf 14966989007) (lf 140204243140798) (lf 11879686309))) (node (node (lf 5570207763) (lf 9076653868811560468630) (lf 69825498701855) (lf 3252619)) (node (lf 4228112407) (lf 106115691405495) (lf 7584161893) (lf 123158187999296)) (node (lf 56628540203047) (lf 3837319128084159971396) (lf 132507192058063) (lf 56628540203047)) (node (lf 12819243183) (lf 114912858317001) (lf 3195149) (lf 12819243183))) (node (node (lf 46732801155093) (lf 4362543129) (lf 436900846807679008) (lf 98967321215016)) (node (lf 35736342732825) (lf 35738289111088) (lf 128108474212521) (lf 126458065109076)) (node (lf 97318121824421) (lf 58829979623499) (lf 508967238281003088) (lf 97318121824421)) (node (lf 11216124835161333661736) (lf 14698569875) (lf 3227927) (lf 11216124835161333661736))) (node (node (lf 1253401) (lf 34088820293674) (lf 486445941139456036) (lf 109963242962996)) (node (lf 11476983971) (lf 945866985711370435) (lf 15772237994) (lf 126459138850916)) (node (lf 129204227498147) (lf 14027432139) (lf 1728691) (lf 129204227498147)) (node (lf 3691405347) (lf 5973385289) (lf 3260715) (lf 3691405347))))))
set_option maxRecDepth 524288 in
private def p2170925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8440ab488981ca16cc2f54887861e0f9a442c4630af1220e2bc84630dd902b61e5845908b60e442e185eb01ca02b420b488191020974129865e9103199412b867c90ff0a8435e487d8de61ba421c86e690f70e7c1d4835890f30edc1d885be90ef00ac190848c830b061427e43a5874a13ea41ec6b310021a7a3e9c46b0fa51e5e41e879690eb0a841588692907b164c400883c8fdf145427847978d4a1e8c348464387b21602320c0d500f518fe37484070ca10d1e25284ab068e13aa30fc0fd0c3d18e60898770825b089c0d1812c8c6707dc12787ee8c5f0a6c12482de8c5b0844109800e8c53038c12d82e48c3f066c095460f83fa0a6c12487508c1304443b54607895e1e5a013c60f004d001e3078006805b18b401645b18c5a16c22e1c6390b8516ce31c85b28b5f18e42d745c78c7e171a2d6c63f0b5917be31f85ee8bbf18fc2ef45d98c7e17622ddc63f0b75081e32182068bf7190c31945f98c86187a2f8c6430bf5175e32185d68ba319042fc45cf8c8217c223ac62f08e90f5631483d4840f181c10345c78c12081a016c5d10059170e2e7802c804f171c01345c18b82009a2d9c5c3004d001e2d980068b6316c400345af8b5e001a2d6c5ad000d20d62318834893b11ac24e4847895e211a3c1c5830f0521ce2c38872908b161c42247a98b0e1e023b3c5850f51063e0c78766904b0e0441245a588c611b423780070232169432085ec90e7083c422487181c60944170486f8032024a436c5170b2121ae1b584fa90d315ac1d0857090cf0adc2c84865824a00aa431c39b06fe0f12430c4fb0702121a2e4c5c90059217e0dc81b70459217621f85928b8b009c31685c490b715cc23e485981960b9a42bc4390fbd215623186dc8b5316a400346138c7e184a429c5470b45214609e846f0931213e21c8802909b0c74243484b83b6212601685c90c05185e3208616908f118c28e8498908b053411b484389821f92420c1fd05620a0241fc7330b2220f61508692847b0e0c0154235847a15f411a47938b0e1e4a3ecc5870fb120ee19d839d075615b2165c2cb0ec120e6218802a885f10bc015483780520a5a41ac4b1093520ce0fe8831853608b2417c11d091120b62a282cf0b3920ae0fb81f50d2120a6005800d1029209e23184650e0d172632085c8904b0be41b8482383b2159a410c4af08f9207e0ec82e2903b11ac29387f2903707d4123822e9033044c11148178a7a201240ac2190b01204e0a384a4902310e42c7448b824e134c245480f86020f9a1f0c2a10b210026004800d07c12036232847e9017134c24345cd8b9a00b2404c4cf090d201e2398578900b160c2cd48038a4e163a400c2b10b251ffe28a846b092d1ff61dc840308b11fee0fa821e8fc30ca43f047f9880e1fa23bbc3310eee00b23fbc51d0b1d1fd602f82228fe704e424c47f187f20ee422c47ef8226087a3f6c4010f751fae0fa85788fd3038c22d47e7822608923dec4650f791f960ec85608fc70c341f347e18a26125a3efc5170b1d1f76232850308fd1f6e261876c8fb3054425447d78a4e125a3cfc30d0f3d1f561dc85668fa7149c24c430b861611f23e8c2050af11f3e1e683cf0e751f3614d822e8f971194284830f08f91f262328503097e11f23e3c0070be616a632185a88f8b03842dfc5bf00591f0e0fa822e86ef13e4279837706c91f0629387a480b7016c11047bf84a61dc23dec5030c7516f62de80268c77130c31d474183f6169e2d387408f77017c1f447b980be088231dc30d08f914d601685350ba218b431d47b785f20e0419247b588621df23d9c267046d1ec6217877c8f5f0e0c1b747ad87120c8a3d5c38906490a4e14987488f530b142cf4541866e128a29fc5410a7d1e9e0d1802a8f4b0a9c2c847a3854e164a305c02d0576173c31c860a8ba70a842c94391871e0e422dac02d0b6a174a3d0c57707d51e7e1dc83428f3b14c42c7479b887a16523ccc31f090d1e5e28e8463092d1e56231849a8f27053425247918aa2166a3c7c5330b211e360e4803487230e442c7449d8a4e12723c5c1fd04591e262c983990b21172e01680a10b96178e32185e28f0f11ac24c4785864200aa3c1c53d0b391e0610485808eff10e42c9477d852600aa3bdc51d0b211de619684968beb18fc2fa47778b9a186e31f861a8eeb11ac2bc47738a4e16422ffc5e70c7217fa3b8c1f7043d1dbe1c4802a8edb0c34240476b88c611fa147c28f00551da61e585788ecf069c0bc476187561d823b2c553075600d23b1c4650a0613ca29fc53f00691d860e680348ebf119427c475d8a86166a3adc65300be1a123acc05107d11d5e083821e8eab087c3a9c10709191d4609c822c8e9f160c2c0474d80b20fa239cc007022a1ce23a5c3df07ba003a3a4c42b00551d1e10a8745842e003a2dfc5cb0b57009c2d585be8e87145424c47418b4a001a39fc36d09fd1cf6030873b800e1ce601385a50c8216f239bc4bf08fd1cd62be87248e670ac42c84731827a04fc397c007005a16a432185ca8e5b172c016472b83fa15e2394c2f909f51c9e13580928e4b05342544723824e122a390c689096a1a3238fc69304ba198238ec6df096a1b8a38dc6e908061b3238cc7190d26094c33c4719848e092c33e47178e2e1bfc25a87028e2f12c425f87088e2b1b64389c3fb0dd1) (ReplayFast.packedGroup 6 0x160c4db49df8a0613c23f1c3ff0fc5269e11d89a7047118f62da863c90ff06ac43f49dd8afa0a1c4edc19d005522d61e888b493b3080c2bc49d7851a10ba4eac14b0949274e164859e858f154c163859c93a307b42b849cf8b221e2405d81ad0e5926761ff899c8c83013432049cd83ea090c11649cb8a2a1a2a4e4c6f1114a1af246ac65f0d1219e433e860f0cf518ae376862b0d550d361a687ac810f075c2df401780be038c4dc808711aa16e400b49c78812023a4e2c38106dd0a160ce82848337066c0c349c383ce05924e0c2470ff526fe2c184aa937703d40a14739861e0c1c39c487388c626ec43989bd137d21ce3b5860910e526fe457872d02b606542d549bd826e23ac24c49bb822221ce085873a857f099c15f8872937304340fc8222898f017c26349b78a8e167240cc4d70f25131e2638113103215d43b649b5865220d24d9c1d110f126c6166859c935f0aac2df49ad88de16b24d5c3ad09f502ee05c80bb0b2526a616685a2934f07240ab49a583f615e24d0c1b51341268e07b80ef043d26860d482de933f08041e78578871f11841c783bc933b0c3431d857307d5266e18383e6933307644cbc3b90ac926563e381429327087c4c8c19305bd263e07082e0931b10e43d147cd83ea090c3e649219242004a4c5c5ef023126261ca8496930f060c1678286930b090c14d82e09307164c3c4844493030a9c3bd497f81ca1cb24bec155095525ee29685c885730ae411780c10b2525e601d809e92530bb41b244c1898224a246dc29f11b5217615a885c8f37148c3cd497780c20fa24bac56505ba11824b9c523087a163a142c285030d25c60e8885f0ac10b060a482c1046925be08a821e92db0adc42f859092d70a9c116496988f20faa4b3c4c5022611fa4b2c4490eb9258e45d85ed022d258623384690b4d257e0ec815a8c5f076431740c7812a024406380ec92bb0c3c183873a92b7032c076480d822a20324acc29500551dbe14a876e92af1e9c2444955833a0a1a4a9c1af01ea05e24a8c1270911253e0ec84cb0ac9253623f894b8aea087a4a4c2650c7d0c461ba83108e73043439c494788d207e42bc49458b56250e1ca80c30e59250611781b50461014e02981fb04411e163c283f48e8711ac3a1493f88821e7249ec539094924ee49d80ac86430c84404493b85421ec435e49398882163a49bc3cb082d07ae0f5856e926b09fc078819102f524ce25f866e810b017c04241f1834207c2498c09d01320192497c1d105bd24b612887b892570bf41d1833a9253044c3ee49278b1e1f7c28e87068213042433549258c4a0eea084c1090f6202b2461c2b310ff14942c847d788d61f5a084c257124a21fc08441b386120f9a084c25703ee1b1c15088c30f7e0884140827f0f12164408480bd007602bc0d9802d0b861cb42d486010bce05ec45980a0924b095c43f85d30d8d21fe43f88a90d79096e12d80e305c5248e237813509312446268891109f924862dd85c0923f038c032491d876e0df42af491b81c2116a48cc03900e1245e09888468bb31764032491584ae19aa489c48d0c3e13fa488c61f0911243e1ef82130b0124361508870876b0ed4282855e842308442c0490b8132105a484c153095518ae09c878a8b9707dc110828104fe016405e85ca888b170c3158444920f0424111490584b21ee202dc1f700b5240e15a82b30e59228e0fe88a29203038c17048ff8dbe147437148fd88c612cc24048fb8ee2230c084873a8003000400283d491cb10f447240ad815a1a0a47cc68d0a3a1a2202ec05d010d015e1fd85c90e5a03941f483e7061e0c1c2de80570b5123de2fc872c91eb11a423385a8815b02b437448f38a4e1be2478c0c1045d23be37d85170df123563dd80e5879a0f3c2d440ad91aa02b407286f291db1b2414d86a281cb19ac12b829301c923ae0d681b702b50c161fd830485e30bc42bc48e98b9216f418783ee860b17242e685bd060a1d342d640e581ca1af23a6c3cf0e990c161e6830507cd238e04b828081cb039421f843d0542238c2c848e7845e217c2ef807091c70a840fb840f11c503960fb8593056a0acc15083fb11b2116c47387b901c9239e2f485c911cb0e4422c48e391b20884140827f00b2172a242c30d0909238628e86c28bff02842ff817a91bf119437748dd82fe13f246dc0dd05c123660fb88d780c2088246ac8d10159234e267848891a310a436c48cf8a1a0edc2af48cd88ca142427945cb8366172a465c5d90b9923260d1812a918f1bdc28e86fa918b095c461c1f7114d2306111857307ca120245fc51d0e6522f61e587ba91770f341e785a691730ee420284588f770ff43dd48b78ba619f245ac3d30b59133626686d0916711c4458c3d10af122be09b81350e5d22b608387be91570ecc22c48a983b20b7a453c10f043d22760ec86288f5f1ebc41c487d8e1a0ee436a47af8346067424684fd09fe0c641d387ae815b2274379871510fa1b6437386830dd20f2c1f484170b26017c04d80ac914b076412782de91470ac411748a187560cea44ec89d0de5227e26581d90fa9227643e859305421ed435e489b8a0e16f244cc39d0789225e2328578912b01942d785da9127027439d463984ae18e2448c313000f001c30a488f83ee15e2446c5ad0bc902b615982a10159177e2ef85cc9117)) (q (ReplayFast.packedGroup 6 0x106c14c84470b2e11342c082930ede256c03e82130096011c13888d5011a192203ec299146a01f413888d5155e1922327c6a90dca04243404045808a0f7417c8ada812b098c5624045885207ac14c84ad0f5a0d341a784d109be136c0228ab70de501161c48301084e1c5404a82930c9e209456b82d7008a00cc563464f8e2a0c04327882587920f9c37086e30dbe19a455e86948c9f2b5c14c80ed05ae00cc412842312b228a45404095884e1c541c4830105aa0b142c280ed0e220f7c04a895900d9025614c809507920f9c37186db0cd2193c12d86ba95a7099456241eb83d62b7420e8ad315a92b762148adc809f013c0074ae1910208ca56fc14d095507ae21481ea95af00c40678ac7904a108a55dc5850e2318b42c041eb86021edc55d87ab00160f7456b842315be035c21a8749158e00d416c83ad03d61c42563c0d7084e2b1a56fc0d70b32113401a81bf0ade2a8240ac95910292b763d583dd0f6e2b6e0058ad988462b5e06780a695ab035c1d2803495a7073427d4ad18eea1ac2415c38105f20c8a315c82b0d0508ce34b862b0cd50256047823301292b3e05686b6959b07dc4824acb80660b5a564c08f04e92b1e0198452958b08241134a2d945a19ea561c24704412b0617b833a957f012403d434b86960e141e243f987f21ba255ec1390e851c4614c8710808b01140534abb86960e141934ab9859e0b4401a47118b261c1438787c90e212ade53a8590950323540478649905622041108a810c92017c34a87510cd1192632287510c912ad60e68ab3838a13f2558c1f7050104062c184ab02021602557c06d01212a0637b86c315021a22556c6e108d61b7a3f9c46b0fe52aae05686aa95531dcc3764aa7904e1c0423586fe95472a8c37d4aa588ca1202551c6f50f921be2550c6eb0de22a7e3e486ee953b1ba436c83fd0ca11e462c1879095371a3434587c90d0d2a661c28322952f00ac54ac36909f5033606980cd050d2a4e066804900f92a462588a02855f136c3cc42ad855a0abc396452b826e14ac24c476d83da135c0b6439b861a1f2c3b6874d07de0e6c1f34a8f87961b9a490c0e101c6248215ec60d05792a3626984a49127026444948a984ba22a2545c6e90d9a0ee44a7418981a2083c143819d03112a263fe86d2950f15142ce4a8585aa00d239ac4d9066a1cd253ec26b14f92a0e224859a8f731ee432b4a8190e2195a042c401010929fe16a8079047d290e2a88a4294fb0b5406fc0770469017606f805c94f717bc2e048458412098c422483b83de20ea53cc123044d173e1fd83e8835f03bc0d781910b9d0836106820b001d25ee297897a8b9f050c2e7811894ef196412f86c494eb1bc4539c51d0dd9096e0ec825a9143129445084a89273148c49c4a718dda1dd43774a6f90ae1bba536c4c10cd529ae3418a69852a20e2441c7bf0d79047608e86eb149e1aac1ed83d9001e15fc1e48839052a1a0c0ce81a3020a07dc31c866b028e220a533c2a10efd296e3bf86e8823b293c35583db07b2003c52d81230d060474083866b04ae1dc2532c29b0d79298e25584a509a20cea530c5530b39297e454866a94bb0a8413f4a5b87e6123252cc44b0069295e29386ec93d31bbc4f4869694ab17ac0734a5389a21502528c51309f9293e1468838949b112401a4a4b85161a0a524c66b04ba1af2124c5910f1214d2099c24903fe04cc4b54a47851a00aa522c3cd079e1cc2521c337094d290623184b108f928862ce8a1f047d08ee2c3823b095228842524595854e16520c3c4ff09f6071c0c34a3f8856256251ec3a305fa0dba51dc5530b4528a60668a289473133c2524a3789a212922e7c5cf0bd9185e30b8330946b0b5416980349467075c16f49798832105405e897883c307842b7407380e6003a518c15309490e4e2c9858f082a06e41c98534945f0e0c1b84a2d8d5e044c3314a2b814e108a514c049014d289e2318a269043118c41049cb8d1a272c3444a27892e12cc257867487370f34086873c86ff0e6c1bf83c694470b4c5114a258a9a166a511c54f0b392886069876082df00640b74a1f839600d249dc21b127504262c5810893bf086c4ef480d8a16203249dc15912751e8620087a08fe712f43f94109843604224efc58b01591ee60fb87b8914f11944ef424f849e229a50ec3f9115518262598608874b0eb41d249bf8a8e26fa160c26705810c461768310850b040c142419b81fa066a1cec357073a0d6a2a0c5410069286e095848c94330ac43c547fb84861fea3e2c0dd0f89285e2c2820f059a08da50ac1f70ee9284e21e879c94230a9c4e64a0f85fa13ea197c32f092d077617082e503560772506c4b10ed5216e42d83e6846307d41184a0185fa0cea31ec469140114de31e85369417140c2af47c78f8e05023d9c2c50f651f7625f87dc94130dec2304a07887e281615585929407118c24c408581c6097c0424a0181de11fa043c1d1010d27fe4a78012911708e4445823493fb03fc14349fb87ba1602433c52510cd273e4e782e093f3099c42249f785521e3a4fac0f70af127ce28b83e08e4b134c39249f183b20b924f7c5170f4927b626587e48f4309643dc805f0f4127ae0ca82de8abb157416f49e983ea1dd2483c1f9120d279e04a8093008601f24f2c5870b01278e01685f7028127860f6856a936f) (ReplayFast.packedGroup 6 0x250c2e681790be2186c1f082f5000615e20bcc0c3072a04e409b802d0b9a183430d82bb05ea09e42bc4003800600940bc88cc85eb0e5417a833084f3081413c88af05e61d7a001c5f90be2000a2e2c1e10dd5081e0f08aa70ab612b410387010e0e1a2c339896702261204214837d0dc20c1c28486c50b8a231414486b28b8b095c28886310c6a171403089070e82088a284c11304ae1204183896706fa26f428485310e7e0aac38f473f84ae17243188511004225bc0fd88728e3f27ac28886310b9202ec17045098226095c2408307137a248c24b84990b1e16441ca80c3128622bc07289a4840f081c376436580a20892103c29303c212b421487d30ee606d4293858f0fae0e544408aa7081e1bac284865f0cfa1a044a1881d12460a843e585f10bf203942bc8003840e000c1b284f109f2142c4a94509836a030c1ca880d0a12199433485c9005a0a9c3e585bd0bee01844dc81408a1320340da83951276259c0898943090214242f885f905d6254c1b2875e864b1ac429386b283c31bcc036848d064a01b439f848d0e3e07844aa87b1160525563a2861f09fa144c57f48758d520f8435d47f3872a111238fc06d03c21c7c39f848d0e8b04a4091818706d2256239fc1e10526295a38fc42703c22c0203ac075001d162635886630d661fcc348426184ae0984323441d8ea6088a1efc7510b210dae226875c864f187c27e41e1808a12340f08325824a1d220f0c045091a0784090874883c3123414588c882af049424640a7808a1232025c58f0a4e1bba022c04b03c2011403685830b3d012e03684290712029c19384d9084e07ac02540a7884e01b40f5838909a6012a036c42900da0e2419281e10e92011418080a702ae0dac5504157864e0c94256841d0b3e138438f40a7885201b43db8389064a0f740f0842300160c040f580a70062055c5868aa082af10a4036838903d6109c19384e1009501b63a481eb07be0dac03681eb07be01140f082f907ba108c00580a702ae00bc01885550b41055e25684dd083a1c7c2cf406d83d60f7c00582f907ba078421180a700620e243be806d161a2bea036c429084e07ac1ef831708160e2400682f900160f740f08423014e00bc3be80c51452011426e801f02ae01b426e85890f022aaa2c4c389102901b62c4823512b201b4564472990ea23b238fc5a10b0a144c223c66b0dda1bbc34b81390f0d107e36d83b90d95107629d872886d7067439f4215833a13fa0f0c1e106d60c0455081e1084e085421a831706971bc437487fd0d9907860f0874908520dac20f8389008a10720f0c4270e921134227834b006a15140f0441d886a107419384d5051a0a4c579441d886a133c1498af312aa083c587441b8e3e1bba1b5c215083a1ca41b58ac50a2600d4227895a842b01141ef8389083e277420d844682fb05f43a2895482fb08540be828694c3160c5304825904a1aba484c58712112bce57986f2961f1bbc379871f8b1e164c2938b0e849b1c7c125824d0cc90e7e1cf83ad0add2c560fa89049627044c4e04b1187520eb42554b0f8d860a9c34e49f18e1a1b144f88672952f14ec54b4b0d89f62b142ac4b0b8c1e19e2584c6b70e1619dc364860f0d452c1e37f86710d8618cc3444abb939219aa1fcc6cd07f21b621efc7ab08521eb426f83df084e1dbc55543df8f5610a43d684df09a2109c180871505261d2421486ab052a22041ef8abb04650f7e1e483df08420f9c00786df0d0205fc50a86e0960b14741f04b0385222aaa580c4dd15552aa635582a115512bfe355810907c219f257ec2b10d2d2bee3798a578dde295c4d54af98d4e0a8435c4af7836a111257ac58f14ae1bba579c58f0dde164c2938aec95e31ad4084868c95df1acc084868a8e23161c38848ed91da1ada576c6b105421b0a575c6f10dde145c4d5c6bd07c21aaa320c6bd07c219042c8436b86d626aa574c68f04a61b22470c8e10d8d256e21a895a95cf1af4572c2a10d550a0e35686f70d0a285437c41b18aca06542af417b85060a040d8817a95c719ac37889f10d792b8644082338d561a5c35e829b04652b763558a650d2d2b6e37c87430ded2b66562803494f729ec08b4ad78d8e0a6c3504ad5833a13f2021c043001d2b1e0fe8696958b13ec0e384fe957f046c0b24ab58a9e00d2557c9c7012209bc07648538b06214a540c035029208dc11f826b157d27963a8858e93b71a94320c2a70d2105fe0bf84fe80d301a4007457b8afe15ec11f823704ca19024adc58f0de5237e35782a10d81235635982a10d891eae21487aa904b0a6c36047518ea2147428b87068ea31c24293870c8c93083c4f24599830213fa223c7470b01109646f86ea869f2aa43774045808a07ae1468748808b011455a81eb15aa011a0f5c1eb084a16620f5c34f03d6109c2234599869e07ac21484478f5a137c51f8aaa869f01141a7841d0b3213ea1a7c045008e10a41a7404787ba011a1a7c04503d62ad43d684d109be28fc223842109f61534542834f0b2f0b2401a444795760a4c1a7c29915c10d364ed84fe811b09343a8407d8b0a1e02023c00b06da2b62022c047008a035c1c4842708a600cc3be82d8808f011c006800b008a106c2cb844d0b0228d43b78218808f10a402281eb07121eb41a6834f09a2137c023842700972564555404781ae))) (q (q (ReplayFast.packedGroup 6 0x1ab435486b30cf6140c1fd874d11ae05c22cac58505aa168a1f7c003006216541f745c58d5e1ac435a86ad0d521acc33d851507f6140c3ee81a910b60434548874d060e1f1a203c7bf080e1a220abc06d02ae1d2205ac2930e920a543a4818d000617142a684ed081e17ec31587190d562b74140827f0d06087c11080f1007602bc35e82df05c2069c05a85fe8bf7161451a859e8baf2a544ac45cb8d0e1a2408b876a8b8b2b543a44595800616262c2859a8a231af412986828a1300c4017855489cf1ad433188a90d49138e2a6886a88fb162435886b50a2a1aca069c46b0fdd024e06480d30125019e033806d0e9211160d1848c880f2c2c32f4067852607ac033439b8a16182215dc5851351019e21380030736138415d844d089e019c2c28749052a2b82033c749052a1aac583840700ce1baa203c65f0cfa00d43078a8705a619e21b5c6330cd1019e0fb80670cd50d3e319867285770e6c27080030e920a54440834f00060aec553836a87f31d742c283f8873710a4256871505762a9c3a4818d052a1bac36c86ef0d060e6c36643f9806200cc2a183ef85ae16821b5c749052a0dac2cd859f0a8a0fe41e483ef0af10fe62158035019e0b5421183710016003440a43ef946a18aa1dec2d30b390df62c28a22869f161411942bb800607860f08029152d0786015853b15a906a62908a03035215820c8c0590e7105e6286819080071bcc0f080030dd505c6231876b0e7211f2001c6ed02e228fc0f0800309c60cf42728159095a10ac3be8463084e10a40f583bd069e1474423860706fa05e415d437d8dd21af448686aa85ff0dfc1e383a109f505e61ca86850cf610fc461873305fe0df20b8c2930dda1af40f0800309ca05642718171154e0cf425681790ddd0f560d181a102c90ece0fb822100c20f842c987890b9509e630b85bc82e328fc0f0800309c6139425684290e92109c0c683b3051a06841de83d504d605c413c43d5803205941de8171122e1b0c1f086b082e305c41dec7090d8e1a3437186b508c6094c15081f7004615e408680e5139e020a13cc83f0d621ab435286a90d22280c15388510b2a04fc13c41718a26238428e88f909fa1ac40b881f714b90ece0d1874884f31e6c13c417982f2200a1c6c21d09010df62c88579036a03dc4f1434f8c961934582865a861f0f3c031430391761f442d3410b83f616b2001c0030de5019e0898257043d012e0838224804723042bc400383c21bac3768023009612b40f0800309c2008c5538159081e1b341a7858d02161bba011c0670006078437584e1095a1d24214828d0b260a4c0118aec85bb06140074023884e0fe43a4818d09da156c2c785930f3a14cc1498af905ba174c48186bf0d76175c2fd802285bb1ab435486a5143a246c4d7406783c2000c03386ea8107094c16f40678852138404180670dd9085635581f70d05044635681f70d09019e213804509c212b43a4806708420852041c4270e35019e16e846303d610ac03380830b22125c50180c3036a0e54088830d0fb60f9c077897e822304443be86ba81071d24276840f0a2616341cc853311ba0c3c21f8749031a118c2ad840f0b8616d439685db0c6e008c354800f006e28fc34081f70af20f54181832b08fa0cfc1d985108047118c18687db0c760f9c1f78511079e039401183b3141204341a1808300c50c3e35686db088a0c3405e83e70aee0a0216ec1eb09da1b3c16e86ca85ff16d430e82f485bb1a9c215874905ba16443be8af885bb063421f843d08c6156c29985b50e5a187431b89590cfe07dc2bc82f501ca1e54077863d09020df428842bb916e19ea0c0c18109f9081e10e83ea83230fbc1f380610f9d042e3e987d70ee606d41ca89430656030c2e685f10bf217d41bb80f502820ac44a9850b032211fa033c36d05fe1f8427d405780260d0a001c42900050086033800e80070084001842b084e164c10380ad148e1ac2001c02103c2000c273842b00ae164c1498a4711bd015e19e855b095a109c02b86690cda0fec33684630b1e1e74299810a80af109c2568056832b0e3424b40578856015c0ca82930d7506562e98a470d51015e19e80570b1e14cc0ca40578b1e14cc02b41958f3a118c2ad871f07f6042e22d84590176172431283bd061e0dec23e40578b261e7423184ed067a156c15585090c6a0fec2e485b704ba1d2422d87f9031a0b7400a80570216057209ac22500be039a010c1e10006139c2e286ed0cd6008412e82930d79008601086d882230a840f586a880ab038c2038a0908c20de45204021895a18c4213833d0ab604d401080250c1204440ca88fd02ba0c1c15d871f087a10fc1fd88730b920f3c2db801500aa0fa238fc2930d7d0aee304846309da14244f582bb0c6b18d43424135884e04d231ac2a105161ab209ac4ad067a1ba43188463087a10fc13c81350b9918c609b8533140518363f98496826b186c09a400380061bba15dc25d087e10f42c682a9124609e42e68609022206542dd815d0c52005213cc43f00ad04d600281350662126a001c0030dd9081e149828b15d9000e10381e1154e139c19e84ad0a4e1714001858f052619940bcc52715221f5c3b987c1072a0aa4061802d0b9a17dc30d814105ea27d2001c80304362a9c19e840f0fa61f5c3b980c3072a04d409c81370a4e) (ReplayFast.packedGroup 6 0x1a0c03686eb08c6125c2ae876b104226444778a7a869707f414d824b0ff6088446d899300720c142d2851f092d053e169858504120d2c48789fb029e003a1aec01f0a9e2acc4db801e83cb22a4335415382a620c434d86790c6619820a9c663145a257a00fc29302a60d74033801f03d610a436c86ab0d7a1bb42a28a3f077a1a0c34b862b0536241404686510cd600643df89cd03ca0f1a1dec58507790dae352888f0cf9007e51f81eb02a60d7403385450ad607940df8a870b0a182400f435d82a60d742678583089a113c2548a8686bb28fc2c1815306d624b4416840b0d560d74375434f869e1a2a205c1e50a8a15aa1b5c58302a6226c457801f05a62a1a00fc42906d623ec3158271003e0d7434389050ca9007e00f84290816113c07689e691f71acc35788e18d4e28b423287da86d71aec35486dd06d61a02457c5831059226e26b88ae82a728fc0a9427992360ee450e82dd065a09e2326c3cd1176039430c889b0c9a0cc244dc3b9143a06c42de434b8af601f213cc8cd08bd054e3788429086a0d2c19e815304f21c540f586d90dda1ba437786ab0d061af42358253142a0f3c1e6891b0cb6116426f83b711f619aa44ac505113509e638a87170de21a0c37786d90dd61f2440687cb060e1bb437485950d7a1ffc505891b076209e20a9c8950aa6160c1a588e1146e04c40a9862b0e321a5c1168a650d55238637885530b061a0c37788e114da1baa4bec4bf0dd50d2e21a834a92c72854376441f883e1b8a25dc4bb0da6132438447498e921b6a4adc019138d25560a68a42927700640b4492d89aa019a33ac4c50ce924a623186ea922f1614487490d86362562437c26f10dd241e18f88fd89a2121a477c37908b1238626c89d491bb153c2d0426584ca08e225dc4b509761b5a090c1210911201625a8804919b037404348c18b0a084245bc5150ddd201626486d28da3151c402464389921b42211c5830062190a067c5830062033c16a83fd0846003417e897c915f160c2a989d4912b0b3c53048738986131433344c18d821b1433284c10cf921ae1db87c490d318cc33546438b46033c1fe842305fa128a263c551098d0866005800d0432190a2a5c44d0f2114062a58500908f0b3c38f478d87520eb425144a1894215b2254c4a90f1a1d84252483f8d0e07d434d481d91de1bf2254c4a9143e128a1d1c3a70746128a40ac4a5075612a23f9c31d148d1fbe23584f2897312e43f247c3834207ba0c8c1910dbd091612287f4878f04c40838168870b0d641ab8385078d04662f681188e931bd437d86cf0f7a1be23a2c5030ec61dac0b989630af112de35389990cc50ff65178422802f0ff400b424384861f0a1f7c749024a12221b6c6c507de27c2100c2010b590b7625b8996842f0ee40438564830707442b040a58306085c05289868307153c0c182dd06da1402318c58f0a260612036c7450c6201b4246421381c60384031407b842601ea3f0c6c1125a19523eac2430ff6088408688948fa707dc49686330c891f460f3812502dd0a7e14f8ab08ae30f0c2b847c7910e1ecc4bb85aa8f67143c08a876a8f2b00643ca47af88aa277a0c4c0d703111ca610987288f3710a43d74251852a10ba00bc251002d1e562048aae8e83161451041a9895e06a239fc4c90fa906260178188827711bc09d452b88d614aa16ec54f05b9112e22589d28e53161453f47258b0a1eca38fc58314751b2e13b87288cdb161c392420b841629e21bac37512510b1e2c182c68cbf0be44e2416f84de05ba32dc7bf020e094c46d81f7096a088403080590c6e0cbc24486ea8c9b0ec422c432f896a25bc0b8810d0a1a0c142de851f065e169a31ec0dd08b504ee290813b093118de29089a1093118d628f872c8b97121c2e584888c631d14244461783420f162b888690789182621589568bff0e2424345cb90561716562819b09fd131e1b885a284ab09542634589870e15c223ec66d10e21912210c66b09821bba1aec66b0d7a18cc34141918dc2149c372417f9452108a0abc749084205fa077c0610321000e21380ef00da000c3a58749016b0484246400382ae02d41ae8513095a111c3a482950006161421380ef00da0a4c0ab88810b0212340f98107043e1a0a203c29b0d2d055e213815701dd0fbe37c80e30cb10f5e093809486bb1d2414a800300ce02d421380ef00da055c2c48293095a11f42468107080e1b1c36186650d262af436240ef80ce139405a84ad06ba0a4c1eb83c901dd0f963558683154e223a077c1590e92063414a8aa1154e0f94355822901de223c4e5435d85260d7403380b508521d2414a83e587de1aaa1aec22906ba144c03384e502b202d425684290e920634550829501df2a9c2e286ef0de20f9434386890d02280c18387dd0a0603bc2e583030bd90f9655381f7111e1af412983e5044117ee362824b0d3d165637685150de10d7651f835c87df18ac550871907dd0dc60188aca86bb0a4c2148067016a000c256835d06e21c64550862b0bf60fbe3418aa70442223c1f2c3e50db10dc62c282d30b450d7603380b5000612b41f780350b2a1c6435e84290c5617ec21580350166103c2d080cf08460d741b882e90bfe1a1c34589cb114e1a322ffc29905c218ac553822101621bbc447827f050200fc0bb888d014117ee35786b10d6a)) (q (ReplayFast.packedGroup 6 0x10a40f086f101121bb423180030d56017436c408983c21bc435581fd0b06214c2a382c9008e1af41258831026212ac13c84a480cf055c0bf4045950a214a017c697048e1a0a008c29300221614005801f005e1bc42cf875d150900be04b8429003e011400186d90dd21af437786ed0d5605a401740458ab600442c280970016007c21482bb059a083c289855507560e8414586830db21ba435e86ef0dda12d43c38131142e08fc03780850ca209ac044808b0cd62a2c1ac804506a500463778011012e10a436c86970de21af43768a3f00ce092c235868303ea235c0f586ab0c120a6c418888f0dd6264c09e84b10f961f3a008c6ef0ab6025c2148715003e028c00186d90dd21aac34b86bd0b2a1bb40b481fd0536092c25a846b0d0602342238775079a21443ff87430e8a039409886eb0c32049c00881cf05ba15941d883308147156c04b84290e2a002c00f86970dda12d43a1813f01460e2c52586bd0ab6165437684b50dd210a436c815310a2092c0fa88d701820c12051c555014600d2060c0dd054a206c060845a82a7075c28385608147028c16885a308562772082c13f1405025e005801f0b06025c078c59f0f22165a04bc01f102e025c37840a18412079204bc6bd0142054c078809704be094c44080d90c8d03c6050891703d6002c3d483dd001e08240a88123020a0a540c54097812e1bba06cc5830cda05340d78a7d0ec9025e2148153014207ac00f88170b06002c0c980b305aa03c42d1851302ce072434189c90cc62ac423e82e1012e01dc06d80d883931a0c33584cb03b2253c3f281ab06f61aac0fb88d9053a24142d982e510f229520b3c6db0d5219a40b381c88327160c01a85510b460a640d7819283931a044528668835f053454641538142002c00f815304be094c12e81af05aa152c01a41af8482160c2d18551006a06bc1048845047201dc32241af910206bc3234153885202840f5801f0b06002c207854b006a0b542d185130d561b640a981d50df21c040e4868b108a0824339825b0cb2079603b826483ab02cc37481d5097e1f2450588a70ec60ec41ba817511ed075616a81d50d0e211452f41d583ee22943f081af0cdd054e16a80b302a61bba0e4c633159a19cc32c81af829a29f20a9c5830b46144c3748153108a0bf4375866b0a061f920a9c6eb0d0612fc0fb88d702a5028600f88170de2028435e41ab8a0e07542b0416783b2132c14c829d0b460b9428980e1065d02860508167080e03c40f2419395761a0a0b3c1eb0d5503c626983ee819f06bc13f40a1803e205c378842903d6007c40b86d90dde028435e40a583fa225a050c00b003e160c26380350166028410d840f014a144c37584bf0a061f743e48a0b0dd2158442183b1032607442e685b50bde188c08b837501e213d2052c00b003e160c26380350b461bac005801f08ca1ef435586970d9a07f405285790792033a050c429003e160c263800b0db20284289803501661a0c35e87190c56235c0b389930dde1ba44be86eb0a06282c4d9856082cf085c0b384bf02a605c6359829b0d3d059e412869a82a7140c505880d0ac206ac43c40a188521b642c1800b003e103c2d1829905ae02cc05080a509821a0c13882fd0e3218ac0a98131094a12ac1a3834901261bac3e98a6d0d6502962c184d90846204c3a540a18db207243a480a502ce229405041678cfe2a6c1868686814b059c36240a18dde1c6431588d7132602940b880830f7e074413f822110f205dc02c8305014214642f28a0b1315102e166859e87fb13242658666878f142c4c8847e86770bf433a870285fb132c499414f8d520fec356400b803e053c00588dd038a153c27e427986761364317866a829f205c0a742178d5a1a6414d86be839312fc3214171814a2ac433f87bd0d0d059e35c87bd0d81029635387bd0d5d002e052801f0dd21aac005800302cd05a6235865a82cf1bb437786f108521b64235805d85261af432d802f947e1a0a008c0e50c32059c0b4826d00220074328833d00ba0bd4326400b8d5600bc01985830e3e154c14c82d303921a5c00581fd14c610942bc83c911c60ff2052c2cf003e211c052802f00660a240a783c702e2161415d820f0a26287c0e38287142e090437481a5005e00cc37786bd0de22a04571866b01c2037410b84b882e3007c14582890e322344423814f078e1ba41fd80a5034a1bbc34186bd0de21a5c2358595096a07d424b844711ae05c437582fd0d9a0ee413c83b5065a06c44a288f1037d05c625a83fb0a061d340b843c7803e211c376435d8dee12d437d434b90ca12220a7c54500ce053a197c7e5042f253c2838878837f0ed410b414f829e06fc2b542fd89be0fba0a7c5450b41029e04382de8017002c25583dd05fa28aa00fc44f089a00d4149801f03c2007c1ae854f014e12b438b886112ad029e468842906ba1c541e386bd0696053c21a81a50de21bb437486831236094c0fb87bf11b608840838059065e1bac0538488865f118c19743c7803e0294355434b8d7a0d2c3788435034a007c05286ab0a9e1bb437486971236092c14d81fd0f1608bc1198493092a09e41e385d70d050f1e36681fd04961fec11088db0cb600e419784df0dd50d2e21a81a5003e029435586f10d2e1bb437486bd04960a6c0fe860f0f1608bc48d813d0696) (ReplayFast.packedGroup 6 0x46c0b28199001a2a7a063c26b0122031c0f3807482931c5431f871b07ee067c00c826b02da00d40a4816b00560c6c1c3835a833f18fc38d801904d61c541fb809300ee11ec06f80910dda1e6409881450dd6008418a89b506ad05b600c826b077e00ac1ce831502d6051403a84a882d705ac0cf816c877f0c6c1df835a8c1310a438a456989aa14f42b445ef87b2253a2f3c5230e59082e00985bb0b9906fe07080dd037d04a621886171071021603581290416021205ac3f5107202d404245d78ada067c24444a58b0e12921eac14507a9173e2e2848c8b67172449245a58cee299c33145a38a261d440d7c587035d157e42a86de899b21cc266866e87330f2c442404183fa1ccc40082b111460ae41cc88e700822102265c66b09961bc216cc2650571083615882018572260a0ffc3cb0b9d0736106857f00d6157a0e2c1ff040100c601882d9039a07122d0c4ad090e1c5a2cdc4e113c103a6074807310dd166621a829910a5078e0f188fc8b2f0e0c5234595941e18b205bc04d016d079e0f38145157d15f621c89e48703122424385c5070225622b5c19d085d157e18a83f48abb21fc0ed438f871e116a2abc2530d79155649486ec8aa705a42bc40d78f1a035a178c4d713c10bbe17782f08a9f0fec3a683e712ee25722a5c3b1086e1162189c6130625151610188928a1f10ec31e446988d22762280c3b10a32112227ac1e5091a061c26f87ac837707444d0829d0a3605d40dd417982f2216a271c1f30ea9131e2d985c10bce16b41768978874f00841fa400d801a0e9a25cc81f0cd504a60358128874f13f427f83a706dd09061208844844f0c1c2404129844e04a43c242278972089a260c4d90f2512e60bf820c895f143c39b43af886e0ebc22c44ab8052286a1ecc5210c690b3e2ce859b059e0dd21deca8307b20ef401a41b7893606dc24b44a980420242253c8f706cd128626b814d094d12560ff880684c70c6c1fa41bd8b0614f426788d3147206f4131403f807e247a11dc79d0a62262211bc23b046d124e298877888ff110c502447d858e11f207dc0fb0255008e0868023128d03ae075826905cd11f61ba85830f22112c01a41c78b0a071a23dc14d0b0e013411f446d88ca1cda1eec58507b9114e287811512961cda228c52505521642227c43f0176116a05bc4d3016e27e21edc1fb00b2088a011c5730aee008a156c575044a259a0e3c1c706fa0f6a0b7c1fd0b5a16a42e682ad02dd11360a880850b01012625787c68007000c024419588c60652224c4bf141506ce1ff81b2888f12bc3d94011895e0042211c54709f5013639a862c801f01340074037806e003a0d9c3cb0365102e1e5837907cd0a1e1be83a083d7006439341c786fa0b540f5418f8d2e1bb4355866b0c1e1af206bc0d70951009e30886150ba217242d38027031e10ec1e9890a81531bdc47986fc8093083c16680470b3a0eb428485550e82071c14380490151101e2a68ab4880b1bd437c85030df507160e28909140214021d2c9b70da2035c1d2808c858700d403b82c311150fbe45e865087bb25941ee804515090f7654383db86ea167a1ecc59d01ae166a0e5c6b703ee1a3a03cc079001d06f60e581bd0ad50f0e26d884c87570d542ce43a18b0a1d9c2258a4c8383161416287670896167422481c100690e162cc8181074e197a1bfc0d7011901b6145876f00d90d161a28a9886eb112452c43718a120d561d6808c86a30e0c1c4891281bf09ac06f434d801a2282112c7a100be096423d8224832b12bc28f81950abd0d2627e83a709fd00c6018803305b10d1e10e83ec839f0ee40e7424583ea0912197c53305661642195c46d11610bf632e85170cb1055601a815516210b5e36c83ff0d990b4625288150aad0aee2c98afd0d550a4e2c3814d09ae24f213cc0030dcd0956328866b0d9a1b6412a86ea84e31b7425f86e284cb2b1c355426381f6055212dc10d043d090616982d512aa00d211ac58f0372164a10bc4df0f3107ae01a84491449079624381e38712255a0f0c3710b3a0eb42cf41d590f60e120e7c0e3080a11820e4c8ef07cd064e1e5877483170b1411a4187891a0e2417c834c82ff0c64246416f82ea09fa0b4c6f302cf000c54786d882af23b436589da827b194437487e90d7904be0a48724820b0cac196872e81ff07d43b440c181aa023205bc7930cda0b0c3b040a3909a00aa04bc1ed02de068c00c829103da09bc3b6816f028e00ac01483c3025e0c742508354811b114400184528117052c0f1816c810b0f641ed800e80fb15f456f406d891a04a4091823d030d019e05c80b7045d01762698950808f16142054003884e000a022c5450779007e26784a280231484082400b81fe0552001c01109c6004400f81eb00161aac0238767008a1af4001805d00da1224456868280bb10a436c8011003e0784378800b008e011437684b50ece00d416a85850b46144c0f580030d7a1aac37486eb08c6280c24b813106521ca402e862d001e08fc11b806f00ee019c206865106fe1edc04283510d062a2c131866a80bb1bac23187670d7a10a436c81e10de20f7403e865b0d05011e0f586ab0022007c34b81fd00ba0a4c35e824b106204c4023800300da12243418089820e1fea023c58310a6151c0238a6280bb1bac00f801103d61ba400580350d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x160c09f859e83c713440f141bf8a8e09ac4db41458a0e141407081bf0b56051213ec5770aea13dc13e841882770cc430c861d0b5204ec2da423788d614a43bc41eb890e123426f861e80af0ee4201894f0aca0744199832d046e10ec2e685bb08c207ac071891d00ad0cce1dc81b1129e100c1a0833f123a248423042378772117c45581ea833f0a240cf420989aa08242c38236863715841bd856483bf15740ef425b83f2096a18aca7706d9000e2c28002827b18fc09e4311881e10ca004c40f00110c26207836e8157103c05542ff88561b9a17cc4270dcd0ba61b486e6848f1d2c3734189848e0622098c2c502610b9e2c3844c8587094c22942bd84d20b0a15bc4dd0695090626c8240854b161c51842a389be1f42023c767008d0a3e17b8344808f011c0b54275896a12620e6c3d3079607d44e0810d116a18140ee80e101c61f5204fc09f0945070e29d81cd03861df20e6c275039a14ec56a829684eb14ec0e1895884df15e40fa869684d71b44559837484c71a5c12586bc82c715542bc416182c2058c50b42578b0a26c2118c04d046d08be21086ea83e307c41734053929a2034029805b021a1cea0f5c0e1119907a649f807681bb037415582e080cb156c08a810d022607a403281eb02ae1dfc379406580ca15e4231870b15da1dfa032c3cb116a0f441e986050b5216bc2ed822f0d92077411080e301c20192117c4390efe163c576853100ee240c35241eb85261bcc21c877f046a163c46a84650a5a15e445a85cd10ba1aaa0f4c5a50cc9079e129896e8307146c0c140b983b212d431b82e50172038443c85ee81eb050407a800506ed025e01e809683b715cc4b4411b859a16142cf811b0b39073629d8a4703870e0c27d41a9937609fa078c2c70b0603c20bcc30d0806118c25887db022a04340bc419f8efa0e0c18e85ce833306c40ed4197836a182a0c5c2b70f1d0356162818b01aa04c20cac3ff04a601a646b80610aee0fa2021c57903f625741c683ea8043010c4d3802100d209d20c4c1f512d905f62c283bc82e706d44f1416d8aca15840cb837b0b5505ae2c2859f07f228d208dc2cd0b0a083c2a183550182034408d4165860e11e40e2857882971aac44186828293113c472860a828f00b415e40858af2081404241458a361cb209fca6106e904c62c283ab0ecd04b61cf83f8823f161451a839f0eb9046e0c489fd047d03b62f1808e81d3205c29e878309420ea451a40df827e0a8c11640d3854a019c17040b985be02e417240c9849607d41108993103621c42e080390bb1031e0fa8940804b00941d788cf0a1a0edc2b3845908c206b421d80e3109503162b98aad07ce0fa4177830900de11cc2378706817f12c44f589910ed5027e1d18a00812f00e411740938bc6027a048c36712f1023e01d80af013d02162bc84f109e6080c1b1835f02e61cea03bc47f046a1cb2005c1c3001501d617c848680e7169c2f6406f80b21cf2035c811009710a43734019816a0144025848c801b118c3f540078c7e1c5438d83f7023a001c006868300d624341fa400d8d2e07d4123800d0dd60064589866a8033021434b81f5048e0034375807701221bc425f8301003201fc03a80730dda1554240808f020e04c441c806f04de270a048c4e106021a5c0fa8247001a1bac03f80730dda15542588481020e01d40478131127607a441c408f848e12c40fa849b152208b4118885f072e02fc2ef891880e720e426c80190d2e01cc0b5826f00df1af418a86970122256c0378a9304861f3414c808e81231af406d80ed019203144c2808f82fa1aaa039c019062a0c040fa8247001a1bac08e8131028e01cc37887c901261bba039c14b028e136400c8091012e00d435e8073011e036c062804f0e8e26143554093845a08c414c806f0f2a023c07480cb0d7a214c4b586f281230cdc1e08358810b04741fa807780a201d634b81f51585003608e831f07ea014420e40078e2a047431f871b000e01d4341800d055e19ac37587b50d7a18cc013ca4f0d550036003866b004e1af438a811d07ee01dc1fa800d0dd6111441c4077800e19ac01386bd0e361c5431f811d00ea1a0c180831f062a2a8437586330d561eac1c2883880eb0fdc4a48085039a01ac569812d07ea047c18d802a804f1c5408e863f0e360fdc013868300d6098c1474027804e1bac00384cb0e2a0fdc3358257022601d4180894b090101d608e836507e9009e31f8269000e19ac38a811d0e360fdc18f808507ea1a0c0288257091a0a2408382150445003612e863f0e2a014403587e70d05001e38d833d0c7e1c541fb826b0032052427084d909be1bc437686eb000e02cc049807701be0244098814500420ba454888350a3e14843bb4007801a1c5408e83f707ea003438d814909be1bac27084d90dda12b43048715023a18fc38983f700d61a0c013801904d610c441c800703ce0e9a003c6f10dce0cf4174816d0512085408d86ef0eea20843b580d307a604340038310804f014437586e90de21b9c00c833d0d7a03b412981eb088e26e42188839018e01d4174816d104206a40ca81650a2a034c3f788cf0ac2009c188416d8de2140c0b2c6ef02370bfc1a98333147a2b62063c26b07a9003638d814909c21bc426f86eb0c1218fc00c826b0e2a0fdc180831b062a00ac0638021028a) (ReplayFast.packedGroup 6 0x54c4d183d3004900665278a6900ca1a0c2168511002200641fe8037007220140e18279000e1aac3df803f004e041c244848d09d20c040ac86cd07720d0c19f86ed065a073c1054039802200640328a690a8e13f42118583013e24ac26989bf0c3e002c0bf862d05cd00de00c803700c90066032842d01921ba400c88050d9a1bb4010c279116e015a00cca69085a019452780c90d0609e4288801100721614378816b107204a40d181a102fe02ac1cf808d09ba00841f883f3003100863168211004201e4027403994d20194341842d0a22293c06486e904f200441f1862b007204a426e8232819304740088a4f14d20194341851102161d3c0f9848f08ee0324388831909c5032635586970f7e0a6c3c5862f019d00e635a870d0dae0e9c3508403007203241fc88aa821700440328a4f085a042c17b83388217078437840cd841e033411f40b990160c9a032c6bd017229ac008806514d210b4025810b0d6e2b3c26e87bf020e1222085c42d071902e60258065017229a4216801107fa0dd408586f3072e18c4289828d148e21dc43084dd1191042e37686ef109e1bca07dc1f9021502e6534842d0022241c032832111a6041c53580b900961efc26786b70d5a10e42c787970a26161c25284a3113203ea05cc0110642291a032c42d00221bcc3cd8a4f00ca0a841c5836e80cb1ab435986b50a2e01aa01fc09b053d009e14e892e804b16a42d380b90231004637586bd002208a40128a69085a144452780650d0609e40b184ed03861c5c08680270aaa00fa081c4630806015c2908102821b044435686f70df6079c31987bf08c60cac31b888f021a0f4c45a85a90bfa17cc0bd814101360f645484163954e1ba4355803f8d0618e40fb827907c615e40f387bf04420f4c1e8810d116a16bc2ed803f0c0a236c0ee82e1053a17341d8843708b9004600886bc82070ee4185835b081d00fe070803e8023293c534862b004a01943418279020613b40e186f10d561efc0b1810d116a1bb434b85fd00220a6c49a410394d201943418a4f0c5610b428881e7004a09e455383330af2156c1e882330dd21a5c0ac81cc804b009437540d38b6211d2012c065037629a452780250d7a151c2c186830d5618cc08e866b0e9e01f61fb807c806f070c37840258d7a29a45278065004a09e41e883d3091e144434186ab0d2e1efc3198833021a034a012c1bb14d2293c0328583043218ac21685110d061ba408e86bd000e070c3788103006e0092081c74f0a8e040c27e40258af2119c4a384bf03ce13b413c83e312c216c42ea86010d5618e40bd82211126009449840d39342265201cc0d30192125445983af0442090c01c816e83771bac1bf8a69149e019434181bb01d21af443486aa837729a42168a4f00ca1a0c13c85110d7a1ba435582150de2109437787bf11b615e40dd850107990dfe53480650d0610b42888a4f04f2078419986ea83c3160c3c1881703c20dfa199c6bd0dd21aac37886ef0d2e140446d8332881f1f142304377887610dc1bb43ff858607d406f845b08b2152c4354377897e07d4195857907a604ec1bb433383ea1bac25f84250dde0ccc2bc87dd116625c41e9810d0e5d0c2e286830a87fb10b437443f988262ac21fbc5950b010f362e6810d11690196534842d079a293c02583f70d1e2ba40e586b70e0a1bf4032877087ef0f340258a4f085a29a4288868314b6237c1de821500ca087a1dec3bd0d7d0fd640c866a87ab1af43d18696879f200c37643cd885a1bcc527804b10722bac0ce8a51072d0efe3bd86ec86d30da435e40a58dea1ab434c80a50df10ef637e82a10d590eae57286f2874f2b5c35a439d8d861c2437b8671113a195a1cbc58f072b10e4374438d95ce296a1c5c3570de50e163e086f686f72bac37943778e6220d21bac4390de50dbe356881d07c10db637786f113e61aaa1b4c6f306cf1bbc34b89ef0de10d9621c841a813f108c2a3809e86b7118c28f877886b31d44035425388761cb2064c253131e032213dc57704f6105a1abc77f00950b7626e872283bf14942f3402b89f60ba401541998772066416e41b1887e10f42c68565036221fc42481de86a7147425a84970af21fdc1e683cf072a10fc09d434b8d06096432843398b0e1c443d48211119205fa147c66d09a62b04243401f899e161c40c801f0f860a3c2b64323899e161c29f8819003e0a942a08ac1067220ea181c9d906050bee26788d30bfe1e9a0f1c47108e601ba0afc42f034600a40f18583091a0bec19140218c5a008207dc5d70ada057c07d42f78b06134c41781af029a19b4243855105ee1d9451a862d00f208fa17dc2fb10510b462c3814d05a10cc626e848707120ada179c2ff148d0b8e1b98a4685ab164429782d3940e1e2439640058e5a17e4232875f06ee001417987d7093a12cc4f140d185fe1df2055c0d101550b36166836308290b362bc8545126d05163418331058a28d416982cd068a1bc413586ef066228d42a88503028a06bc37541458d0609ac19882c5146a0b4c1668345066e0cc41628585146a154454182d307160b5414c827914a61c6c1fe866b0d7a1ba4366825d03b2143c0a282e2868b03a4096829503dd0cc613583310f060cde37883338dde140c37543318d061ea42c2876f0b3e1674243849f0af509ae0df83a4827f)) (q (ReplayFast.packedGroup 6 0x1842c78a070a2625ec0168683002e13141fa402d85161aaa002c00f072a001200bc7cb01790016067843f087a1af437786eb084a005c376852709621e9424b87870ee627dc1f08943005a00142f885f90bee254c1cd80f4802f004436c86eb001e1af4003843f087a018406e85110d0601a400b83e10b221aac15485cd0b920b8c2de81e70a1615dc07d83070105005e35e85110d06001c21f843d0a2614bc2c685c30bc201dc26184c5002e19ac3a680710486206434b40dd80221b6437586bd00c20a2c35583e10a26037413188191491037621e852f0d7a0a8403b84c3098a1b3433582e101c61944020826d0d2e053410440778f960f1c3e282e080c3018400786f3002201dc036810d0a26037435f867d10220bcc35282970f5e068c27a40dd801e018403b810d0a260794256801100da144407686f30dd2037440883e105e621d435a814f0cf60a5c034818d033a068c1a484f50ab2139c0d2887912e9043627e84fb033a08f2085c43f087a16441a9822b036a07dc30540ed80c2003c3798011019e01dc03681e5095a134426980ad0126144c40882f30d6a12dc352409389fa13ec30f882b091901de35e8077019e027c37886eb0de620440848511012501de067809f0de21bcc29180770a22148c03b80930dd501de0848a0714ce10e40ff893701da01da049c3fb01261a0a084c2ff12b103fe25687930675033e00786e881631aec1fd86be80c301841bd4093897e0b0c2288a0712e6008c396830501ca25da030c277001e1bcc003809f05e60f2c14583e9072e1a0c52d86bd103a16343a680610556239403b8093126d020e2bc82070905003e37986bd001e02c406789d704a213b42ad82f908fe020c4fb893f0e5a17c435582a10d0603de0fb89350f7d020e5768689049216440d68082819f003c05885390ad613f2058c6f3019e003c05889d705f2004435d83cb05f61b0c362846b01ed033e00780b105f6275c06740f784a20daa067caa90ddd032607d85c0817b20342de40bb879625da05ac8e10d6502c612882f913ae027c1e58683084a223c35540ab89fe0c240d18186814f25b4124408983261c2a006c3cb001900e632087890d7a00bc0558535035a0b7a019c6830db2109407f869680631ac4084868880570bac09d400f8de600cc0158031001e00e417c86f101122b9c1df408989a2161c47e8489063a0c5c2e283a3061100e6015800f00620cf422a82f9051602d428986f10d7a00e4146807589be028a007c6bd06da1af4019802b00620cf422a8011013e1bc417c86ef0a2e00e40ac8517079608a423f84510b22163c14c84410b9a17d400786ed08d612d43ba80b10931003e324866d08f6002419a800e8073132c01c866a806700ac0188369014e00cc36486a300ea134426f8b0880eb0e0424480890d1d00ce053815700560da401886410a2613ec27e82f9156e1344244886100ea066c0198308814f029c37940b589fa1fcc0f540a78d7a029c378869713021bb2053c02b00621fcc47e402b80561bca046c58709b20534118402b814e26ac37586bd14ea144c053803100221bc436c802b04ba092c33584c10d2d00ae35582a10a4a148c289802b011a0194200804105be1a5c0ec84c10cd500ae35582a1015602ec26084b8805300ac0148958814f1af4375828b013e029c37886830aae164422882ab097e0be41e589390e5a173405a88f507b6016423c83ec816b0f2c2bc80fb060e0d1c24040b181ee0502053c6f100620a2c04f86eb0a3a1bb425f85250a46147428982f9079611fc0ef802d0bee1a0c2ab8947014e19ac08983db11ea089c2d440a782b213040a18a110d2d021e2b3882303ae045a01bc24b106500c637986bd006e029c01882a10de21aac00882a90556115417c80b10b1e1b3436c8441099206cc2e1872d0bd60a2c3418557032a021c0b6813505c902c6289851d030a13ec0c0882b05161234243812b09a61bb2053c09f00221b3416b86eb061a013c17c409f80221b62018c6f1006e004401885910a2613ec415851d11521bb4405866a806300c42c8408d88aa260a032c3cb00ae029c17080b107d1015e1e5888680631bac01b86f100221b6402b851d0a260194059847f011a1aac37685d30b0e00c405e8ab10d061ea4422824709d605441a640658022019202bc01108aa027c05580570dd502ae34b824b05b1015e16b852500ad027e375851300ca023623f8079830200aa032c2d70a4a115402bc6cd061a260c027c3cb07cd00de37786f3006e1bc435e83ab10d900fe12387808073076449c858f08860c6c4a784510b6500de37980370de21324366403780220a2c01c86d90d061af43a886f10d9a1bbc37683b508d6124c01b40398dde004414582d70de21b643ef851710da291c1b986830d7a1b341b3819502a6114401b8649128a16ac1c883c9068216e43f689fe806f1f7c43680c30a2e11440ca81530b7d00963c181e1146a0f042b440198b062ae42a882ce80231af453480650d06162c21685110022293c00c831f120e0abc012848d042e07ac2d0810709fa144c20380b30f7e1ac435686b50cc607644a7815b076204dc09c814705bd00960088a69085a144403282790d06293c00c82af0de21ba410b8907063e11dc35581f70f7e088402880b508120c54459839d0a2a12d43a1846b0eea) (ReplayFast.packedGroup 6 0x1acc25f850f08d207fc2a5802700a200f40838029141a19cc29b825d11d500f656980950629005636c86bd04f20f2c232857904360cdc114803d08d2081400a850f04fa0d8c1b085a90e5a05d4279851b0de1005613c83cb08d2086c19b84650c76015c37d87c9004e0c1c28c8014807b1ad435684bf08da14040ff804101e600f42e3403984a2001413c8011007e0a2c01c86af0dba015434d4039800a00fc145825104f2004401c86e10d3e1acc02ac3cb03fa15e40f08aa680730944002827908ca086c04f83cb00721a4c39586a48073001413c855b007209e41e58465158e15e201cc3cb0fc61194356869100720fa201fc6eb002209440028279043600fc04f83cb00aa09dc23480a50a96018436285fb02e2143c0324061897e0f2c1f383070a96140c44b81fd040a1a4c2d6804080ab015414586b280ab0044002827904a2086c01f84bf013e0f2c3ee85030f920a2c05286910a02059435280418306143c2e6403f8df61b1c371870d0d420f2c23281ff0fc600e624a899f0af2015c1f380a7060e189c2d7838f0bb6084a01bc17d027e154451a4027897e158413c83cb043627b40eb80270ce600a40838759012900a625f8737090a2a9c12086d4804f1f7444b87c9022e08141838072803f07f4013862f050202744ca4015897e11a423287dd060617b431283bb010d003e3a68036800b003c00887150052003c00a8061000a004400f86e507960f9c1808039090e13745678597122500e637286fd0d1e0f2c1f381ff00b21b24287870501de1efc041803787960f9c1838947111a01da00fc0050022003c030801509da156c374801f005a1aea00fca670ab613b400f86d880531bcc00a8061000a13b42ad800f002200a435d86bf016200b621c83cb089e0e4c0e483e7082a08d449f82ed094d007e21c83cb089e007a014c00f00221c5400a8061000a13b42ad801108fe1b641e58029002a003c14583bd14b500a621c839314ce02f200fc0bd072500560088061000a0054179806d001e1aac05684dd0b960f0c15b40158d7a1bcc00a82a105e61aaa00ac00505e613b404f80cf002a00a4288802d10ba0cbc4c7878905a617c407b8687017e007a016c6af0cf602fc4c784b100461e2450389f7060900a600282f30d560f842898028803f17242ea83fb11d216f44438055061d005604f8061000a00b4179800f003e144400a868907661ac200ac2f3002a1aaa00fc061000a007c37640158a720a4c27d8015015900b600780110e2a1bcc00284ed00c2156c00780110212144401c82f302ae18ac01680370d7e1b04349867d0d4a1b0c231822d111e21745098a44806f144401f862b0c82281c3c480410a661cb405485f1006e03dc2bc8679148a08b203cc4630962284c011897f0af100e60848061000a13b42ad848f00f2055c01c4079800a018429c8078806f118c24880370d3502a634886af0496118c0c58593087a10fc2e680a70af229144b540a78aee266c0e240418d3a1ac412581fd100210fc053403f8d321ab437b824b03fa062c100402d8db61aec34a82a704961aa44808040803f14e4014401585d22562002c00f00221c5401f801500c200140078011003e00b436486e50e1e1bf41e586b707d20f9c287805106022024385846b0eea223c0e5820507ae19dc25e852b06ea1fe420a890b00c60d84465402d803e0054007838c803f007c016870b002a0044372800f0dfa0f2c38786c904ee1dd4287828b0d1e0dd4047c3cb082a01dc1b180fb0bc900b600a8011003e0334372401f84ee0054047801f015200b43628707017b10e40f4847f0bc601de1e58076805b10e4427858f046a1b0c296847f0e5a07fc2f1802c8153007c00a800f0152003c1cb401f801e007c374408f802a003c00886db003e0644408401f802a10e401f8061000a004426788090b1e144c152801e807f003c0088715002a0184002800f002200fc05e86e50e1e1a8c35b83cb03fa1dd4047870a817b055c52d403f802a003c01f870f0d8a1be44c6869e807f0054008803f0dca1a8c1e580cd0e161dd40fa828b0d1d00fe00a800f002200fc0668365017903361e58061000a023e4078808807f1b6c35d898d0d29005600780110e2a1bbc066808f002a11ac002803f0e162aa4361403f80c2161c469803f020e14444a58682819b00542358061000a023c37680cd11a5023e379801508d6001406e808f02ae15d432084ef04fe1aaa047c06105161444047868281bb0374361408f91a6041c4a540158de6023c04f800500c2003c07180ed0a221af455483cf0d061bb419885270ee627dc06182e30dd219ac21e8069097a1cb42e685ab0fae248c2dd801481db1af4047800501c60a2c55440e380c2161c469803f020e052c066c809099e161c324824702a2048407e87d9094a0c8c16580cc811f1bcc04780e2802b093c08781d303f6057431481050029038e35e80dd8d2e1f0437640bd8d7e0e1434c408f813e018400288d3020e033c04786bd0a220f54503843d0d2e1a0c153899f03ea09144738590811f033c02e86bd0d2e19ac153813305aa03942bc828b04c900fe091803e81070dd437e4017802e20342328023117615e40fd895d07d608745524005800a1bca03bc3e9005b023c49b4005800a2bd435e86eb000a033c04f83d5000a1bbc1fd891b0ba6))) (q (q (ReplayFast.packedGroup 6 0x9e400883dd0622046c41b40398d7a002c00286830aae003c13c803d013e0f2c01c40218e0e008434e403d801600143418557007a00ac13c858b03e615d42bb81f503ee07e404f80690a1e0f9c180805500ae152c02181d113420b7c0dc804080af00142c2800f001609e400886b50b02123424381610012232202ac50f0d421a742a58043096a18da020c2750dd900f600580050d06155c0078279002200f435d86bf0796275c35281f7007100f63748005002a071c01e800504f20f2c005868313ae1aac0fb802b14e100f6002800b0d06275c0e386ab03ee00ac2c580110dbe1b840b48774802b1ba401e8014807f0434217854d033a02aa01ec00504f20f2c00789d7001618ac34185570073087c083880f09190056007800504f2275c005862b00561a0c2ab80110dbe1a54354860f1382088414d8669020e13d413f82810f9a025c4c286e102ee026404080148057003c17d86bd005600f4002822904f2002c3418557013e02ec1e5800f0b1600e40ff88bd0a1e016437886ef0ca2152c06c84cb0cd600fc2bc88b308e616b42d38895008100fe0ec81f703f2087402189a102b500f6007800b000a00442a3803d05ee108c488882a8057001413c800b0d06155c015809f079600fc35f86930d8e22f43a683e703ea152c180803d0d8a125445985a9008a014621d806708b501162ee872d00e2031a01fc00504f2002c3418557013e02ec1e5800f08ee00e40ff850f00b20f9c180803d007e1a8434f854b008a22cc2bc84730b52169c396889503a2146c39f8563076e2242022c00504f2002c34185570a960f2c1f381ff00b2143c05d858b0c5607dc0fc808f0086074428d82e508ae158c1718507098d010e1828147146500fe0ff805900421bba01ec00f001600142a380b9091900860fa850f117a0f2c45984950b5216b42ee85e500e21f344a0802100ed00e6374802b800a003c4eb800b006e0096008815e802b0a0404d827f05c20b7c07381a70bd217442d388b301ed003e00a80110e2a00ac00580150a2200143418279004a027c1e580bb001e1b0436188870e9a0f9c01c84630e720c1c36384af0192087a007c6eb013e00540058511004a00ac002868304f2003c01cc005001609e41e581c3104e046c10a8578801f02ec1e58717007207fc287874d07ce1ce43df8017001e079c01e400f87960f9c1838057017603ec00785e50c4210dc04840178176005a01cc3cb007e1bea012c6eb013e0044002802b00160054288868304f200e40e1853d01d2095c01284cd0176005c36284cd016a005c1a7403982ce144434180390d7a151c07f868304f21444378803f858600f605d803d128e010a01cc16704f21bc425f803903fe0f9c07787dd0ddd00e605d80170df100ae0058015000a004401c8715038614443418279007e00ac1e580450d821bd441f869b0e061bfc287854b01be1d342e6832b135a15e2022c02b0796011435f869303fe0f9c0fa80ef043d01161e5804480571c5c36d86bb0d2a1b742af86df0dc600ac081837707fd00fe28881c30d0609e42c5848f007e0f2c36d86bb0d2a1b7413886e300a203844c7859908b501461e883d30aee13b42a58055076e233c22c843b00a1015601585bd04b6169a01fc68304f21b64288803e80a3217c29b4045928e00f42bc81f50d321a84161854e807f09bc37586bd007b15d402b81e7128e119c03781db044500e62128011000a162c0b4800b04de1a0a015c1150ff50056002800b0d0600540e389d70d5607dc01b8aa70b1600442a94015800a002c341858b002200544eb81690d561554447402980160014341858b002205a434b81f514e100662af8578802b001413c8015079606fc00c800b004f18ac00f4015800a0064005862b0b1600440b48011000a06fc00a4019803204fa010c43704a5002e005801104a21c5200fc4250af1005637088970db9002e00a806d0d7a004400282790016007c2c58169013e00e4376801507d201441eb83e705161614128850f0dde1aac3358775097a081401086f1008e011414a843503de04f4096811f014200d2010c6ef000a09e43ff80210a9600aa00fc00b000a00541288477043609e42c58011028a05a4145809f00ba00a437486ab0d7a0f9c37886ef0cd6132c44f88230a96009c205804111660c4a005c00504f2027c1e58015003e002c14583e706021234093818e8017160c2a3842300ba13f400589bf146e24aa00fc6bd051600f40028279013e0f2c00a847707ce0c0400f82dd031d007e34b824b003e1bbc1e582650ee900f635e8005002a094404f828b03c209e424783cb08ee0f9c180848b049a1a5c00fc3cb07d20f9c355829b03fa20cc04b85790de20bbc07c80d303fa22cc24a801e802b1bac01c809f000a09e400a81c304a20a2c01e87170de21aac35e83cb08d2152c1f383070fc6143c37684630af208142d4872d027606da01ec3a5000900e612886e8802b00543754029800a01143c1834514690056377825100720a2c0088005002a027c35e80050022162c0b4816b086a086c13c86ab08ca15e4234805707ce0fa420b841504f608141668307015e026c1b085a90b5e142c042872d0bb606b4031825f05bd005600a86ea804f152c102827d04060d7c1b188910b5a13240204015866e09e42c586d907960054362870d0df2) (ReplayFast.packedGroup 6 0x162c006801d00322a9c00186ab03ee003c2a94019803200740028001001a1d9c2c282c50b3a0eb428986830b160a1c3da837d02d20af400d86f50dba1eec32a401b803e103400d84e5144e0ca40ea8254803f1bdc36f87bb0cad007637880010d060064002800d058a26dc1174019800a000400682c50b0a005c1d081c1089604bc16080eb00f5005e00287670b0a0b142ce801706e2001413382c50ece16142ce83ad06fa030411c828509fe0e0c3be4017800a099c3b3814d01a90036378800f002e0044000800d005e001434182790b16001c0b482890c56006437586970a961d3445e80510dda0124022400d80021a0c13c86f50d321b6c00686f6802f003c0178001000a1a0c13c858b08fa05a4135897d000e007c34d80170d2900063798005052200040314013800a1df410f831d0ea500060098011000a003c00086fb0dc610e400e870d004201741448af080430f2c1fd84390d1a1a8440081f5089e12544598020803b004400086fb001e1b8c1fd84ed005900060088001015a007400780010026016421c802500561fdc00a80308057134448888fd0912152418e83170c3e0c2427f402580a6024a000c00114de015c000c00f0002004c002802500c200ac02c843910221fdc47f87f10da500ae0158004804b004c0028001004a00ae1518074804b016421c8013001e163c28984fb105612344058107005623e2000c6f1000a0a440088001015a00e200ec01515de215c3564001809a004400780430452004c00282db02b2168c01e801d067a02dc00a805b00021c84340868b0d1219ec23587f706a610fc21e82030f0e230c4f14001808207dc00089050cb200fc32b400183ee1b8436f871d07be00943fb82b5056610f42e187870002278a020c6b30d521ac425a846b00821e1a02dc6f906ba1bdc356846b0fee1dec15a82b30c19007601e8013008601342d181590022003c00282db003a016c25d805f002a0f7c49381b1077221f420f867f0d4e1b4c0fb803f88d60d4a01ec013008601340ac8011001e08a40028065016e005401e803f079615f414140658b4608a416d801d00b612ec40886f90d0a1b6c37b87df10da0f2c235893f0f0e110c4478196809b0134031c0d100090136008800f153a010c114800505b6018c056804d087208d40a4859280c7004c03184df091204940514063800a004c02180610022003c02584390fee2a22030c1af016e1524147405f8df21b3c37b877b0b1e030c56d823715ed01762d1858e80b7099c269808b05a1015e008881d072d014e2898810809b0044025ca9d0ca61a1436d805f07960fa2021c0050522003c34b86830ca22c5436c402b805e087c011c0150c55004e378800505221bac011802b0022001402c800f007202b4009815905b6010c37685550d0607dc0bc835280871a044b988c310ba173430d85c90c0612fc47f86df0abe163c303819905ea223a009c159097e09a403f808d000e230c42e89730b9216dc00986d90f3e1b32020c51d0216163a01cc0150d55008e01c80230caa1a1c36e8acd002a1aba011c0110072001401180ad05120104516864f0cc6192c33d82ad0fe9008e008802b0072001400a82670046010c025843f0d561a0c37686d90ca20854461825900f1012e021858f0fee012c47c82590cad012e021858f0fee23e447f87b90d55010e15f86830d561b6456686508047056425f82290ca61a1436d82590046012c04686f7118e118c3bd8a910fee08ec0da80c313c500e63758011002a00e40218aef015a28b43ee40438022005401c805306b2004400a803900a60d5c14c802b000a27e402680430d99014e25f86f90ca6207420286ad0d0a044412c8aa308920bbc1bc805280730d2c00a8011155601641ab8299002a00ac002803902b20b6c35586511186217425f8a730b1e1a0c0d886ed00b6111c43c4039800a27e401c851300d500e62bf858700f900ae37886eb0016004400a802f097e1ba401580390d2219e434a88d9118621744b98023060a04543b840398022005401c80ad145a270433d403980220054017862b0dd200ac0ac84bf12e6219c15c872d0b9a17d402b867b00721aa200bc0170d3d00e60fa802301ca15e401c88f480b300443744057917e28640fe82b1035101560c4807880971bd432986cf0d0a1d6c112899c8057012c00a8011001600bc31580570d2e1aac02a802a80970054008804a80af1a8437d86b500ab0ac41ab404b872e296c2c682ba80870044025839714b6207417e858d11710106130866a807f1d4438e86e10dbe2ab434087f703ee1104221857908221d0c46184f902ee278a01ec6b50cf61acc35886a9096a11ac3fb83cb0af2110422181f90e8605cc1ef403980b2088201bc3cb0db100ae461820c80530f2c00fc1f5003d0056144800480231ec4002400f8f6a0012005c291000b003c00a80050022002c0e387148017005400887150056002c0028683001e162c00880370d5605a44b186ee804b1b7c3ba86e0801f005400887150056003c005800504f220dc01f802b0052002c0078025000900ae00a801113ae1c52010c0770e9a223200ac00500161a0c13c8011005600e40e1803d002a1a4c35d86c30d8a07d40c94015807200f400281c30056002c341855704f2162c008801502d21b643a689e9004100f600281c30016)) (q (ReplayFast.packedGroup 4 0x3400586f30d2e1a0c13c87b5038600a436c400d800e001400181ed04ce1bcc0028047058a21640984007800e0034002800b00c61ed401940078006001c37680050f6200340028291005e1ed400a862b0d561ba434b86830dd61b64400843f00a90036007800d0006005c0028063006e2a9c00a86ab111e0a4434140198ae21df200bc00503da135c00285890ef900360018015000a005c289800d01a1005e008800503da15bc2cd886309f50036001801105260014148800f1022003436d4013870e0f12006c8110dea1bdc0888398800f001429c82f08007001414880018002000c003800d002600143d882c50b0a04c42ce850903ca067c274401380461a0c0068915000e000c0f2801309d100360008003000a1ec400b80230f6a162c0b4800714e200bc00287b50d060a2427a862b0ead001e00080050f621ed43418279058e03c400382c5002e04c406581f104d2012c1f786d8800f1bc400280010f6a1ec416380f1001a006416480068033160c13c803506aa05541d480090201001e00082790d06001400187b50f6203c421a826b0dd2001c22c83b708b60b1c2c1800d003201fc16d859d0a260d5405986d90176222433586ef099606aa00cc435000e09cc37487fd0d9a116c26880db01ae07c2006c00309a60792001c0010d06) (q (ReplayFast.packedGroup 3 0xc00382db08721ebc41e80090d510036000800b002e0054001862b00c61b6c37c83cb0eea1bdc4048301009d002e00287b500c600040018005006e002c14481c3004d002e0078004801310e42c7852d046a1dfc1e581ff029224dc20a844f092a00ec1b1872e8007002c34180050f6a000c00682fb0dd2005c002801500c6001c009877d071212ac00488c0802f001400383510ef9004e009870f0396022437240138f5e0c94408400d800a0a240318013000a000c00682c50f6a1e0c01b83e48027001400181c3001f0a24006caab000f00143d880050006001c26e89d103da00640094007800a1ec400380050006) (ReplayFast.packedGroup 2 0x11000a0a4400287b50e2a1a0c000800b002e001400a80030c56018c0178007001206f401b877d06e60e24006848709b615e433588c504422ab406281e30da9003656886b28013002400680010016005c00a8063000e004c4048301009e1b92004c00d000a002c00a8063002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2170925 : (runProg 6 (evenMask 217) (s2170925,get4 s2170925 0) p2170925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h43 h58 h59 h60 h61 h64 h94 h107 h110 h113 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u78 := (R u110 (R u94 (R u70 Z679 70) 94) 110)
  have u30 := (R u94 Z1481 94)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u62 := (R (R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u126 := (R (R (R Z4130 u43 43) u62 62) u107 107)
  have u128 := (R u126 (R u110 (R u94 Z3200 94) 110) 126)
  have u118 := (R u126 (R u110 (R u94 Z3204 94) 110) 126)
  have good : Claims4 f s2170925 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1232 57),(R u60 Z2239 60),Z3524⟩,⟨Z528,(R (R (R Z1451 u30 30) u61 61) u157 157),(R (R Z2565 u58 58) u178 178),Z4052⟩,⟨(R u65 Z832 65),Z1693,(R (R Z2752 u113 113) u125 125),Z4148⟩,⟨Z1039,(R u70 Z1938 70),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z1039⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1292 u30 30) u58 58) u154 154),(R u110 Z2307 110),Z3665⟩,⟨(R Z602 u5 5),Z1538,Z2639,Z4073⟩,⟨Z878,Z1736,Z2813,Z878⟩,⟨(R u94 (R u70 Z1097 70) 94),(R u71 Z1994 71),(R (R Z3261 u125 125) u128 128),(R u94 (R u70 Z1097 70) 94)⟩⟩,⟨⟨(R u1 Z379 1),Z1375,Z2396,Z3866⟩,⟨(R u7 Z704 7),Z1565,Z2660,Z4095⟩,⟨(R Z919 u3 3),(R Z1824 u164 164),Z2839,(R Z919 u3 3)⟩,⟨(R u71 Z1146 71),Z2043,Z3375,(R u71 Z1146 71)⟩⟩,⟨⟨Z440,(R u60 Z1395 60),(R (R (R Z2461 u46 46) u64 64) u176 176),Z4033⟩,⟨Z755,(R (R (R Z1610 u30 30) u64 64) u160 160),Z2692,Z4118⟩,⟨Z981,Z1866,(R (R Z2881 u64 64) u184 184),Z981⟩,⟨Z1193,(R Z2112 u107 107),Z3427,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1246 121),Z2264,Z3557⟩,⟨Z561,(R u126 (R u94 Z1511 94) 126),(R (R (R Z2589 u113 113) u118 118) u122 122),Z4057⟩,⟨Z847,Z1704,Z2759,Z4154⟩,⟨(R Z1053 u69 69),(R u110 (R u70 Z1949 70) 110),(R (R Z3050 u107 107) u124 124),(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z279 70),Z1322,(R u126 (R u110 Z2361 110) 126),Z3703⟩,⟨(R (R Z628 u69 69) u78 78),Z1543,(R Z2644 u113 113),Z4079⟩,⟨Z889,Z1746,Z2818,Z889⟩,⟨(R u7 Z1116 7),(R u71 Z2002 71),Z3319,(R u7 Z1116 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1380,Z2416,Z4017⟩,⟨(R u71 Z720 71),Z1570,(R u60 Z2664 60),Z4101⟩,⟨Z929,Z1835,Z2844,Z929⟩,⟨(R u71 Z1153 71),Z2064,Z3382,(R u71 Z1153 71)⟩⟩,⟨⟨Z457,Z1407,(R u57 Z2497 57),Z4037⟩,⟨Z771,Z1640,(R Z2698 u124 124),(R (R Z4124 u43 43) u107 107)⟩,⟨Z1000,Z1886,(R (R Z2906 u118 118) u128 128),Z1000⟩,⟨Z1202,(R (R (R Z2140 u46 46) u58 58) u170 170),Z3469,Z1202⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1257 121),Z2287,Z3632⟩,⟨Z577,(R u126 (R u94 Z1520 94) 126),Z2607,Z4063⟩,⟨Z858,(R Z1715 u2 2),(R Z2777 u62 62),Z4164⟩,⟨(R u6 Z1063 6),(R u7 Z1968 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1346 u59 59) u155 155),(R u126 (R u110 Z2372 110) 126),Z3810⟩,⟨(R u6 Z644 6),Z1547,(R u60 Z2649 60),Z4084⟩,⟨Z898,(R (R Z1768 u3 3) u43 43),Z2823,Z898⟩,⟨(R u7 Z1124 7),Z2019,Z3325,(R u7 Z1124 7)⟩⟩,⟨⟨Z421,Z1387,(R Z2430 u107 107),(R (R Z4022 u43 43) u107 107)⟩,⟨(R u71 Z727 71),Z1576,Z2676,Z4106⟩,⟨Z939,Z1846,Z2849,Z939⟩,⟨Z1172,(R u57 Z2081 57),Z3388,Z1172⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R Z1423 u124 124),(R u57 Z2505 57),Z4042⟩,⟨(R u1 Z798 1),(R u1 Z1650 1),(R (R Z2721 u61 61) u181 181),(R (R Z4128 u43 43) u107 107)⟩,⟨Z1004,(R Z1901 u69 69),(R (R Z2911 u118 118) u128 128),Z1004⟩,⟨(R Z1212 u72 72),(R u110 Z2144 110),Z3498,(R Z1212 u72 72)⟩⟩⟩,⟨⟨⟨Z187,Z1263,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3644⟩,⟨Z590,Z1534,(R (R Z2616 u59 59) u179 179),Z4069⟩,⟨(R Z868 u2 2),Z1727,Z2809,(R Z868 u2 2)⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),Z3257,(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1371,Z2385,Z3823⟩,⟨(R u7 Z694 7),Z1553,Z2654,Z4090⟩,⟨Z907,Z1784,Z2833,Z907⟩,⟨(R u7 Z1130 7),Z2028,Z3352,(R u7 Z1130 7)⟩⟩,⟨⟨Z431,(R u60 Z1391 60),(R (R (R Z2456 u46 46) u64 64) u176 176),Z4027⟩,⟨Z735,Z1584,Z2683,(R (R Z4113 u43 43) u107 107)⟩,⟨Z951,Z1850,Z2857,Z951⟩,⟨Z1181,(R u121 Z2098 121),Z3415,Z1181⟩⟩,⟨⟨Z512,Z1439,Z2551,Z4048⟩,⟨(R u1 Z808 1),(R u65 Z1673 65),(R (R Z2726 u61 61) u181 181),Z4142⟩,⟨(R Z1025 u5 5),(R u6 Z1918 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z1025 u5 5)⟩,⟨(R u57 Z1225 57),Z2234,Z3517,(R u57 Z1225 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1234 57),(R u60 Z2240 60),Z3545⟩,⟨Z538,(R (R (R Z1453 u30 30) u61 61) u157 157),(R (R Z2566 u58 58) u178 178),(R (R Z4053 u43 43) u107 107)⟩,⟨(R u65 Z835 65),Z1696,Z2754,Z4149⟩,⟨Z1045,(R u110 (R u70 Z1940 70) 110),(R u121 Z3036 121),Z1045⟩⟩,⟨⟨(R u6 Z262 6),(R (R Z1293 u58 58) u154 154),(R Z2328 u125 125),Z3670⟩,⟨Z622,Z1539,(R Z2641 u113 113),Z4076⟩,⟨Z880,(R Z1741 u66 66),Z2814,Z880⟩,⟨(R u94 (R u70 Z1100 70) 94),(R u71 Z1997 71),(R Z3263 u125 125),(R u94 (R u70 Z1100 70) 94)⟩⟩,⟨⟨(R u65 Z396 65),Z1376,Z2398,Z3868⟩,⟨(R u7 Z706 7),Z1566,(R u60 Z2661 60),Z4096⟩,⟨(R Z921 u3 3),(R Z1825 u164 164),Z2840,(R Z921 u3 3)⟩,⟨(R u71 Z1148 71),Z2049,Z3376,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z442 u2 2),Z1403,(R u57 Z2490 57),Z4034⟩,⟨Z758,(R (R Z1612 u64 64) u160 160),(R Z2694 u124 124),Z4119⟩,⟨Z992,Z1869,(R (R Z2883 u64 64) u184 184),Z992⟩,⟨Z1194,Z2117,Z3443,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1251 121),(R (R Z2270 u107 107) u124 124),Z3610⟩,⟨Z563,(R u126 (R u94 Z1514 94) 126),(R (R Z2591 u113 113) u122 122),Z4058⟩,⟨Z849,Z1705,Z2760,Z4157⟩,⟨(R Z1054 u69 69),Z1958,Z3211,(R Z1054 u69 69)⟩⟩,⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u78 78),Z1333,(R u126 (R u110 Z2363 110) 126),Z3754⟩,⟨(R (R Z630 u69 69) u78 78),Z1544,(R Z2646 u113 113),(R (R Z4080 u43 43) u107 107)⟩,⟨(R Z892 u66 66),Z1749,Z2819,(R Z892 u66 66)⟩,⟨(R u7 Z1118 7),(R u71 Z2003 71),Z3320,(R u7 Z1118 7)⟩⟩,⟨⟨(R u65 Z408 65),(R u60 Z1382 60),Z2418,Z4018⟩,⟨(R u71 Z721 71),Z1572,(R u60 Z2665 60),Z4102⟩,⟨Z931,Z1837,Z2845,Z931⟩,⟨(R u71 Z1155 71),(R u57 Z2070 57),Z3384,(R u71 Z1155 71)⟩⟩,⟨⟨Z463,Z1409,(R u57 Z2499 57),(R (R Z4038 u43 43) u107 107)⟩,⟨Z784,(R u1 Z1644 1),(R Z2699 u124 124),(R (R Z4125 u43 43) u107 107)⟩,⟨Z1001,Z1892,(R (R Z2907 u118 118) u128 128),Z1001⟩,⟨Z1204,(R (R Z2141 u58 58) u170 170),Z3472,Z1204⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u121 Z1258 121),Z2289,Z3635⟩,⟨Z578,(R u126 (R u94 Z1522 94) 126),Z2610,Z4064⟩,⟨Z860,(R Z1716 u2 2),Z2806,Z860⟩,⟨(R u6 Z1069 6),(R u7 Z1974 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z313 71),Z1354,(R u110 (R Z2377 u78 78) 110),Z3811⟩,⟨Z686,Z1549,Z2651,Z4085⟩,⟨Z900,Z1773,Z2824,Z900⟩,⟨(R u7 Z1126 7),Z2022,Z3327,(R u7 Z1126 7)⟩⟩,⟨⟨Z424,(R u60 Z1388 60),(R Z2433 u107 107),Z4024⟩,⟨(R u71 Z729 71),Z1578,Z2677,Z4107⟩,⟨Z942,Z1847,Z2850,Z942⟩,⟨Z1174,(R u57 Z2083 57),Z3390,Z1174⟩⟩,⟨⟨Z501,(R Z1425 u124 124),(R u57 Z2506 57),Z4043⟩,⟨(R u1 Z800 1),(R u1 Z1653 1),(R (R Z2722 u61 61) u181 181),(R (R Z4131 u43 43) u107 107)⟩,⟨Z1013,Z1905,(R u57 Z2926 57),Z1013⟩,⟨Z1216,(R u110 Z2148 110),Z3500,Z1216⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1269,(R u110 Z2303 110),Z3645⟩,⟨Z596,Z1535,(R (R Z2618 u59 59) u179 179),Z4070⟩,⟨Z872,Z1730,Z2810,Z872⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),(R (R Z3258 u125 125) u128 128),(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1372,Z2386,Z3824⟩,⟨(R u7 Z695 7),Z1555,(R u60 Z2655 60),Z4091⟩,⟨Z911,(R (R Z1794 u67 67) u107 107),Z2834,Z911⟩,⟨(R Z1132 u151 151),(R Z2033 u8 8),Z3353,(R Z1132 u151 151)⟩⟩,⟨⟨Z433,Z1392,(R (R (R Z2458 u46 46) u64 64) u176 176),Z4028⟩,⟨Z739,Z1587,Z2685,Z4115⟩,⟨(R Z973 u148 148),Z1851,Z2859,(R Z973 u148 148)⟩,⟨(R Z1184 u8 8),(R u121 Z2100 121),Z3417,(R Z1184 u8 8)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1440,Z2560,Z4049⟩,⟨(R u65 Z821 65),(R u65 Z1675 65),(R (R (R Z2747 u113 113) u118 118) u125 125),Z4143⟩,⟨(R Z1027 u5 5),(R u6 Z1921 6),(R u121 Z2937 121),(R Z1027 u5 5)⟩,⟨(R u57 Z1226 57),(R u60 Z2235 60),Z3519,(R u57 Z1226 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z1235 57),Z2241,Z3547⟩,⟨(R Z550 u140 140),(R u94 Z1459 94),(R (R Z2567 u58 58) u178 178),Z4055⟩,⟨(R Z840 u113 113),Z1698,Z2756,Z4152⟩,⟨Z1048,(R u70 Z1944 70),(R u121 Z3038 121),Z1048⟩⟩,⟨⟨(R u6 Z263 6),(R (R (R Z1295 u30 30) u58 58) u154 154),(R u110 Z2356 110),Z3689⟩,⟨Z625,Z1540,(R Z2642 u113 113),Z4077⟩,⟨Z884,(R Z1744 u66 66),Z2815,Z884⟩,⟨Z1110,(R u71 Z1999 71),Z3317,Z1110⟩⟩,⟨⟨(R u65 Z399 65),Z1378,(R Z2404 u43 43),Z4015⟩,⟨(R u71 Z714 71),Z1567,(R u60 Z2662 60),Z4097⟩,⟨Z926,Z1826,Z2841,Z926⟩,⟨(R u71 Z1150 71),(R Z2059 u72 72),Z3378,(R u71 Z1150 71)⟩⟩,⟨⟨(R Z443 u2 2),Z1404,(R u57 Z2493 57),Z4035⟩,⟨(R Z760 u8 8),(R (R (R Z1613 u30 30) u64 64) u160 160),(R Z2695 u124 124),Z4122⟩,⟨Z998,(R Z1874 u5 5),(R (R Z2884 u64 64) u184 184),Z998⟩,⟨Z1196,Z2126,Z3445,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1252 121),(R (R Z2272 u107 107) u124 124),Z3611⟩,⟨Z574,(R u126 (R u94 Z1516 94) 126),(R (R (R Z2592 u113 113) u118 118) u122 122),Z4059⟩,⟨Z854,Z1707,Z2765,Z4158⟩,⟨Z1057,(R u7 Z1965 7),Z3231,Z1057⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1344 u59 59) u155 155),(R u126 (R u110 Z2367 110) 126),Z3756⟩,⟨(R u6 Z635 6),Z1545,Z2647,Z4082⟩,⟨(R Z894 u66 66),Z1752,Z2820,(R Z894 u66 66)⟩,⟨(R u7 Z1120 7),(R u71 Z2004 71),Z3321,(R u7 Z1120 7)⟩⟩,⟨⟨(R u65 Z409 65),(R u60 Z1384 60),Z2422,Z4019⟩,⟨(R u71 Z723 71),Z1573,(R u60 Z2667 60),(R (R Z4103 u43 43) u107 107)⟩,⟨Z933,Z1839,Z2846,Z933⟩,⟨(R u71 Z1156 71),(R u57 Z2072 57),Z3385,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z472 u66 66) u78 78),Z1415,(R u57 Z2502 57),Z4040⟩,⟨(R (R Z789 u72 72) u78 78),(R u1 Z1647 1),Z2700,(R (R Z4126 u43 43) u107 107)⟩,⟨Z1002,Z1895,(R Z2908 u118 118),Z1002⟩,⟨Z1207,(R (R (R Z2142 u46 46) u58 58) u170 170),Z3488,Z1207⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u121 Z1260 121),(R (R (R Z2297 u46 46) u61 61) u173 173),Z3641⟩,⟨Z579,(R u126 (R u94 Z1525 94) 126),Z2613,Z4066⟩,⟨Z863,Z1721,Z2807,Z863⟩,⟨(R u6 Z1073 6),(R u7 Z1976 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z1073 6)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1369,Z2382,Z3816⟩,⟨(R u7 Z688 7),Z1550,(R u60 Z2652 60),Z4086⟩,⟨Z902,Z1775,Z2829,Z902⟩,⟨(R u7 Z1127 7),Z2023,Z3328,(R u7 Z1127 7)⟩⟩,⟨⟨Z425,Z1389,Z2435,Z4025⟩,⟨(R u71 Z730 71),Z1579,Z2679,Z4108⟩,⟨(R Z945 u67 67),Z1848,Z2855,(R Z945 u67 67)⟩,⟨Z1176,(R Z2086 u43 43),Z3412,Z1176⟩⟩,⟨⟨Z503,(R Z1427 u124 124),Z2511,Z4044⟩,⟨(R u1 Z804 1),(R u1 Z1655 1),(R (R Z2724 u61 61) u181 181),Z4140⟩,⟨Z1019,(R u6 Z1912 6),(R u57 Z2927 57),Z1019⟩,⟨(R u57 Z1220 57),(R Z2167 u122 122),Z3501,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1277,(R u110 Z2304 110),Z3651⟩,⟨Z599,Z1536,(R (R Z2620 u59 59) u179 179),Z4071⟩,⟨Z875,Z1731,Z2811,Z875⟩,⟨(R u94 (R u70 Z1091 70) 94),(R u71 Z1991 71),(R (R Z3259 u125 125) u128 128),(R u94 (R u70 Z1091 70) 94)⟩⟩,⟨⟨(R u1 Z376 1),Z1373,Z2390,Z3825⟩,⟨(R u7 Z701 7),Z1560,(R u60 Z2656 60),(R (R Z4092 u43 43) u107 107)⟩,⟨Z913,Z1799,Z2837,Z913⟩,⟨(R u71 Z1142 71),(R Z2034 u8 8),Z3372,(R u71 Z1142 71)⟩⟩,⟨⟨Z434,(R u60 Z1393 60),(R (R (R Z2459 u46 46) u64 64) u176 176),Z4031⟩,⟨Z749,Z1595,Z2686,Z4116⟩,⟨(R Z977 u148 148),Z1852,Z2863,(R Z977 u148 148)⟩,⟨(R Z1186 u8 8),(R u121 Z2107 121),Z3424,(R Z1186 u8 8)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1445,(R (R Z2562 u58 58) u178 178),Z4050⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R (R (R Z2748 u113 113) u118 118) u125 125),Z4146⟩,⟨Z1035,(R u6 Z1924 6),(R u121 Z2938 121),Z1035⟩,⟨(R u57 Z1229 57),Z2236,Z3521,(R u57 Z1229 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1237,(R u60 Z2242 60),Z3555⟩,⟨(R Z553 u140 140),(R Z1480 u125 125),(R (R (R Z2588 u113 113) u118 118) u122 122),Z4056⟩,⟨Z845,Z1701,Z2757,Z4153⟩,⟨(R Z1051 u69 69),(R u110 (R u70 Z1946 70) 110),(R u121 Z3040 121),(R Z1051 u69 69)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1319 u122 122),(R u126 (R u110 Z2358 110) 126),Z3691⟩,⟨(R (R Z627 u69 69) u78 78),Z1541,(R Z2643 u113 113),Z4078⟩,⟨Z886,(R Z1745 u66 66),Z2817,Z886⟩,⟨(R u7 Z1113 7),(R u71 Z2000 71),Z3318,(R u7 Z1113 7)⟩⟩,⟨⟨(R u65 Z402 65),(R u60 Z1379 60),Z2411,Z4016⟩,⟨(R u71 Z717 71),Z1569,Z2663,Z4098⟩,⟨Z928,Z1833,Z2843,Z928⟩,⟨(R u71 Z1152 71),(R Z2061 u72 72),Z3380,(R u71 Z1152 71)⟩⟩,⟨⟨Z451,Z1406,(R u57 Z2496 57),Z4036⟩,⟨(R Z761 u8 8),(R Z1638 u128 128),(R Z2697 u124 124),(R (R Z4123 u43 43) u107 107)⟩,⟨Z999,(R Z1875 u5 5),(R (R Z2885 u64 64) u184 184),Z999⟩,⟨Z1200,(R (R (R Z2138 u46 46) u58 58) u170 170),Z3446,Z1200⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z1255 121),Z2276,Z3613⟩,⟨Z575,(R u94 Z1518 94),Z2594,Z4062⟩,⟨Z856,Z1710,Z2766,Z4161⟩,⟨(R u6 Z1060 6),(R u7 Z1967 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1345 u59 59) u155 155),(R u126 (R u110 Z2369 110) 126),Z3773⟩,⟨(R u6 Z638 6),Z1546,Z2648,Z4083⟩,⟨(R Z896 u66 66),Z1758,Z2821,(R Z896 u66 66)⟩,⟨(R u7 Z1122 7),Z2013,Z3323,(R u7 Z1122 7)⟩⟩,⟨⟨Z417,Z1386,Z2424,Z4021⟩,⟨(R u71 Z726 71),Z1575,Z2674,Z4105⟩,⟨Z935,Z1841,Z2847,Z935⟩,⟨Z1163,(R u57 Z2074 57),Z3386,Z1163⟩⟩,⟨⟨Z474,Z1418,(R u57 Z2503 57),Z4041⟩,⟨(R u1 Z795 1),(R u1 Z1649 1),Z2713,(R (R Z4127 u43 43) u107 107)⟩,⟨Z1003,(R Z1900 u69 69),(R (R Z2909 u118 118) u128 128),Z1003⟩,⟨(R Z1210 u72 72),(R (R (R Z2143 u46 46) u58 58) u170 170),Z3491,(R Z1210 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u121 Z1261 121),(R (R (R Z2299 u46 46) u61 61) u173 173),Z3642⟩,⟨Z580,(R u94 (R Z1528 u78 78) 94),(R (R Z2615 u59 59) u179 179),(R (R Z4067 u43 43) u107 107)⟩,⟨(R Z866 u2 2),Z1722,Z2808,(R Z866 u2 2)⟩,⟨(R u6 Z1076 6),(R u7 Z1977 7),Z3256,(R u6 Z1076 6)⟩⟩,⟨⟨Z368,Z1370,Z2384,Z3817⟩,⟨(R u7 Z691 7),Z1552,Z2653,Z4089⟩,⟨Z905,Z1778,Z2832,Z905⟩,⟨(R u7 Z1129 7),Z2025,Z3351,(R u7 Z1129 7)⟩⟩,⟨⟨Z428,(R u60 Z1390 60),Z2444,Z4026⟩,⟨(R u71 Z732 71),Z1581,Z2680,Z4109⟩,⟨(R Z947 u67 67),Z1849,Z2856,(R Z947 u67 67)⟩,⟨Z1178,(R u121 Z2096 121),Z3413,Z1178⟩⟩,⟨⟨Z506,Z1428,Z2541,Z4047⟩,⟨(R u1 Z806 1),(R u65 Z1670 65),(R (R Z2725 u61 61) u181 181),Z4141⟩,⟨Z1022,(R u6 Z1915 6),(R u57 Z2928 57),Z1022⟩,⟨(R u57 Z1223 57),Z2223,Z3505,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z1291 u30 30) u58 58) u154 154),(R u110 Z2306 110),Z3663⟩,⟨(R Z601 u5 5),Z1537,Z2627,Z4072⟩,⟨Z876,Z1733,Z2812,Z876⟩,⟨(R u70 Z1095 70),(R u71 Z1993 71),(R (R Z3260 u125 125) u128 128),(R u70 Z1095 70)⟩⟩,⟨⟨(R u1 Z377 1),Z1374,Z2392,Z3854⟩,⟨(R u7 Z703 7),Z1561,(R u60 Z2658 60),Z4094⟩,⟨Z916,(R Z1820 u164 164),Z2838,Z916⟩,⟨(R u71 Z1144 71),Z2038,Z3373,(R u71 Z1144 71)⟩⟩,⟨⟨Z437,(R u60 Z1394 60),(R (R Z2460 u64 64) u176 176),Z4032⟩,⟨Z751,(R (R (R Z1609 u30 30) u64 64) u160 160),Z2689,Z4117⟩,⟨Z978,Z1860,(R (R Z2880 u64 64) u184 184),Z978⟩,⟨(R Z1189 u8 8),(R u121 Z2109 121),Z3425,(R Z1189 u8 8)⟩⟩,⟨⟨Z527,(R (R (R Z1450 u30 30) u61 61) u157 157),(R (R Z2563 u58 58) u178 178),Z4051⟩,⟨(R u65 Z830 65),(R Z1687 u113 113),(R (R (R Z2751 u113 113) u118 118) u125 125),Z4147⟩,⟨Z1037,(R u70 Z1935 70),(R u121 Z2944 121),Z1037⟩,⟨(R u57 Z1231 57),(R u60 Z2237 60),Z3522,(R u57 Z1231 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2170925 ok2170925)
